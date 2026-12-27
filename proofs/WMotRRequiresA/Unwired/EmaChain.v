(* ======================================================================= *)
(* EmaChain.v -- one whole real execute_mario_action for a Mario who must    *)
(* stay put (4874, 536875782, 6450), over FrameSplit.body_shape.             *)
(*   suf_K       the calls after the dispatch keep whatever STAY keeps       *)
(*   loop_cut    the action loop is one call of the cutscene dispatcher      *)
(*   ema_head    any action: STAY up to the interactions.  ema_tail and       *)
(*               tail_hs: from after them to the end                        *)
(*   ema_chain   STAY up to the dispatcher; then what the handler gives (Q)  *)
(*               and FS hold at the end.  He has a floor, so the frame does  *)
(*               not stop at `floor == NULL` before the dispatch             *)
(* Its premises are the spine's (HeightFrame.frame_FS gives them all), and   *)
(* of the memory: his action, x y z, and no wall there (calm).               *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario math_util camera mario_actions_moving object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve.
From SM64.Proofs Require MarioModel.OutParamSurface.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UmiFoot GeoFoot MpiSplit InteractFoot ObjPhase AudioInv ProRows MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import WallOff HoldMore WallStay.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls EmaBits GeoStay MpiStay EmaDisp.
From SM64.Proofs.WMotRRequiresA Require LidHold LidPlat BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require EntryFloor.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Transparent Archi.ptr64.
Module RA := RenderAnim.
Module MF := MarioFoot.
Module CUT := mario_actions_cutscene.

Lemma on_bk {p1 p2 : Prop} : forall ge bm m m', @MF.MFg p1 p2 ge bm m m' -> forall hd s, part_head ge m hd -> on_list m' hd s -> on_list m hd s.
Proof.
  intros ge bm m m' K hd s P. pose proof (fun b o d => MF.mf_node _ _ _ _ K hd b o d P) as C. clear P. unfold MF.same in C. intros O.
  induction O as [ bn on s L | bn on nx s L O IH ].
  - apply ol_here. cbn [Mem.loadv] in *. rewrite <- (C bn on SN_SURF (MF.nd_here _ _ _) (or_intror eq_refl)). exact L.
  - assert (L0 : Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx)
      by (cbn [Mem.loadv] in *; rewrite <- (C bn on SN_NEXT (MF.nd_here _ _ _) (or_introl eq_refl)); exact L).
    apply ol_next with nx; [ exact L0 | ]. apply IH. intros b1 o1 d N1. apply C. exact (MF.nd_next _ _ _ _ _ _ L0 N1).
Qed.
(* no wall there, across the calls: MF keeps the partition lists and their surfaces *)
Lemma etop_mf {p1 p2 : Prop} : forall ge bm m m', @MF.MFg p1 p2 ge bm m m' -> BuddyGeo.etop ge m -> BuddyGeo.etop ge m'.
Proof.
  intros ge bm m m' K. apply (EntryFloor.etop_same ge m m' (MF.node m)).
  - intros b o. exact (MF.nd_here _ _ _).
  - intros b o nx b' o' L Nd. exact (MF.nd_next _ _ _ _ _ _ L Nd).
  - intros bp z S. exact (MF.mf_gl _ _ _ _ K surface_collision._gStaticSurfacePartition bp Mint32 z ltac:(vm_compute; auto 40) S).
  - intros hd b o d P Nd D. exact (MF.mf_node _ _ _ _ K hd b o d P Nd D).
  - intros hd b o ch d P O D1 D2. exact (MF.mf_surf _ _ _ _ K hd b o ch d P O D1 D2).
Qed.
Lemma calm_mf {p1 p2 : Prop} : forall ge bm m m' x b z, @MF.MFg p1 p2 ge bm m m' -> calm ge m x b z -> calm ge m' x b z.
Proof.
  intros ge bm m m' x lb z K (Gr & C). split; [ exact Gr | ]. intros y r Hb Fy Fr Hr c hd s Ec H O.
  assert (H0 : wall_hd ge m c hd).
  { destruct H as (id & bp & I & S & L). exists id, bp. split; [ exact I | split; [ exact S | ] ].
    pose proof (MF.mf_gl _ _ _ _ K id bp Mint32 c (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl I)))) S) as E. unfold MF.same in E. congruence. }
  assert (Ph : part_head ge m hd).
  { pose proof (cell_rg _ _ _ Gr Ec) as R. destruct H0 as (id & bp & I & S & L). exists id, bp, (Ptrofs.repr c). split; [ exact I | split; [ exact S | ] ].
    cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by exact R. exact L. }
  pose proof (on_bk _ _ _ _ K hd s Ph O) as O0.
  intros b o ->. destruct (C y r Hb Fy Fr Hr c hd _ Ec H0 O0 b o eq_refl) as (R & w & Wf & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  rewrite <- Wf. pose proof (Ptrofs.unsigned_range o) as Uo.
  assert (Q : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m' b (u o + d) = CM.load ch m b (u o + d)).
  { intros ch d D1 D2. rewrite !CM.load_eq. pose proof (MF.mf_surf _ _ _ _ K hd b o ch d Ph O0 D1 D2) as E. unfold MF.same in E.
    pose proof (size_chunk_pos ch).
    assert (X : u (Ptrofs.add o (Ptrofs.repr d)) = u o + d).
    { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia. }
    rewrite X in E. exact E. }
  unfold rd_wf. rewrite !Q by (cbn [size_chunk]; lia). reflexivity.
Qed.

(* the pieces of the body, by computation *)
Fixpoint nas (x : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sreturn _ => true
  | Sset y _ => negb (Pos.eqb y x)
  | Scall o _ _ => match o with Some y => negb (Pos.eqb y x) | None => true end
  | Ssequence a b | Sifthenelse _ a b => nas x a && nas x b
  | _ => false end.
Lemma nas_ok : forall ge x e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> nas x s = true -> le' ! x = le ! x.
Proof.
  intros ge x e le m s t le' m' out H. induction H; intros Hs; cbn [nas] in Hs; try discriminate Hs; auto.
  - apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso; [ reflexivity | congruence ].
  - destruct optid as [y|]; cbn [set_opttemp]; [ | reflexivity ].
    apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso; [ reflexivity | congruence ].
  - apply andb_true_iff in Hs as [Ha Hb]. rewrite (IHexec_stmt2 Hb). exact (IHexec_stmt1 Ha).
  - apply andb_true_iff in Hs as [Ha _]. exact (IHexec_stmt Ha).
  - apply andb_true_iff in Hs as [Ha Hb]. apply IHexec_stmt. destruct b; assumption.
Qed.
Lemma pieces_nas : forallb (nas mario._inLoop) [p_s8 EP; p_s9 EP; p_fl EP; p_rs EP; p_u EP; p_h EP; p_mp EP; p_fc EP] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pieces_strt : forallb UmiFoot.strt [p_a0 EP; p_s8 EP; p_s9 EP; p_fl EP; p_rs EP; p_u EP; p_h EP; p_mp EP] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma a0_eq : p_a0 EP = Sset mario._inLoop (Econst_int Int.one tint).
Proof. vm_compute. reflexivity. Qed.
Definition T8 : ident := match p_s8 EP with Sset x _ => x | _ => 1%positive end.
Definition T9 : ident := match p_s9 EP with Sset x _ => x | _ => 1%positive end.
Lemma s89_eq : p_s8 EP = Sset T8 (Evar mario._gMarioState tyMSp)
  /\ p_s9 EP = Sset T9 (Efield (Ederef (Etempvar T8 tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint)
  /\ p_e9 EP = Etempvar T9 tuint.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition ob_call (o : obl) : option ident := match o with OCall f => Some f | _ => None end.
Definition ob_any (o : obl) : option ident := match o with OAny f _ _ => Some f | _ => None end.
Lemma suf_calls_eq : map ob_call (obls_ofw (p_suf EP)) =
  [Some mario._sink_mario_in_quicksand; Some mario._squish_mario_model; Some mario._set_submerged_cam_preset_and_spawn_bubbles;
   Some mario._update_mario_health; Some mario._update_mario_info_for_cam; Some mario._mario_update_hitbox_and_cap_model; None; None].
Proof. vm_compute. reflexivity. Qed.
Lemma suf_any_eq : map ob_any (obls_ofw (p_suf EP)) = [None; None; None; None; None; None; Some mario._play_infinite_stairs_music; None].
Proof. vm_compute. reflexivity. Qed.
Definition cut_case : option ident :=
  match select_switch_case 256 (lb_ls (p_lb EP)) with Some (LScons _ s _) => disp_case s | _ => None end.
Lemma cut_case_eq : cut_case = Some mario._mario_execute_cutscene_action.
Proof. vm_compute. reflexivity. Qed.
Lemma dms :
  (prog_defmap mario.prog) ! mario._sink_mario_in_quicksand = Some (Gfun (Internal mario.f_sink_mario_in_quicksand))
  /\ (prog_defmap mario.prog) ! mario._squish_mario_model = Some (Gfun (Internal mario.f_squish_mario_model))
  /\ (prog_defmap mario.prog) ! mario._set_submerged_cam_preset_and_spawn_bubbles = Some (Gfun (Internal mario.f_set_submerged_cam_preset_and_spawn_bubbles))
  /\ (prog_defmap mario.prog) ! mario._update_mario_health = Some (Gfun (Internal mario.f_update_mario_health))
  /\ (prog_defmap mario.prog) ! mario._update_mario_info_for_cam = Some (Gfun (Internal mario.f_update_mario_info_for_cam))
  /\ (prog_defmap mario.prog) ! mario._mario_update_hitbox_and_cap_model = Some (Gfun (Internal mario.f_mario_update_hitbox_and_cap_model))
  /\ (prog_defmap mario.prog) ! mario._mario_reset_bodystate = Some (Gfun (Internal mario.f_mario_reset_bodystate))
  /\ (prog_defmap mario.prog) ! mario._update_mario_inputs = Some (Gfun (Internal mario.f_update_mario_inputs)).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma dmi :
  (prog_defmap interaction.prog) ! mario._mario_handle_special_floors = Some (Gfun (Internal interaction.f_mario_handle_special_floors))
  /\ (prog_defmap interaction.prog) ! mario._mario_process_interactions = Some (Gfun (Internal interaction.f_mario_process_interactions)).
Proof. vm_compute. split; reflexivity. Qed.
Lemma dmc : (prog_defmap CUT.prog) ! mario._mario_execute_cutscene_action = Some (Gfun (Internal CUT.f_mario_execute_cutscene_action)).
Proof. vm_compute. reflexivity. Qed.

Section CH.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation mem_ok := (mem_ok_lp bm MWF).
Notation evf := (eval_funcall function_entry2 ge).
Notation xs := (exec_stmt function_entry2 ge empty_env).
(* what HeightFrame.frame_FS gives frame_stage *)
Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF (call_gate bm SafeB) (reached_v2 lp).
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
Hypothesis HnsBM : ~ SafeB bm.
Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.
Hypothesis Hrc : seg_call_rows_fr lp bm MWF.
Hypothesis Hrr : slot_rows lp bm MWF.
Hypothesis Hra : seg_any_rows lp bm MWF.
(* what its rows use *)
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.

Definition stay_call (f : ident) : Prop := forall fd, resolves lp f fd -> forall v m t m' vr c, mem_ok m -> fworld lp bm m -> gms_val lp v m ->
  read_cells bm m c -> budget_ok c -> evf m fd [v] t m' vr -> STAY ge bm m m'.
Lemma fun_m : forall id f, (prog_defmap mario.prog) ! id = Some (Gfun (Internal f)) -> forall fd, resolves lp id fd -> fd = Internal f.
Proof. intros id f D fd (b & S & F). exact (ObjPhase.fun_of lp _ _ _ LOm D b fd S F). Qed.
Lemma st_call : forall id f, (prog_defmap mario.prog) ! id = Some (Gfun (Internal f)) -> stays lp bm MWF f -> stay_call id.
Proof. intros id f D S fd R v m t m' vr c A B C E F Ev. rewrite (fun_m id f D fd R) in Ev. exact (S v m t m' vr c A B C E F Ev). Qed.
Lemma suf_calls : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> stay_call f.
Proof.
  intros f I. apply (in_map ob_call) in I. rewrite suf_calls_eq in I. cbn [ob_call In] in I. destruct dms as (D1 & D2 & D3 & D4 & D5 & D6 & _).
  destruct I as [I | [I | [I | [I | [I | [I | [I | [I | []]]]]]]]]; try discriminate I; injection I as <-;
    [ apply (st_call _ _ D1), stay_sink | apply (st_call _ _ D2), stay_squish | apply (st_call _ _ D3), stay_ssc | apply (st_call _ _ D4), stay_health
    | apply (st_call _ _ D5), stay_cam | apply (st_call _ _ D6), stay_hitbox ]; assumption.
Qed.
Lemma cast_ms : forall v v' m, sem_cast v tyMSp tyMSp m = Some v' -> v' = v.
Proof. intros v v' m H. unfold tyMSp, tptr, sem_cast in H. cbn in H. destruct v; try discriminate H; injection H as <-; reflexivity. Qed.

Section FRAME.
Variable c0 : MF.start.
Hypothesis Hb : budget_ok (MF.st_c c0).
Notation FSc := (FS lp bm MWF c0).
Lemma FS_rd : forall m, FSc m -> mem_ok m /\ fworld lp bm m /\ MF.MFq (MF.st_tk c0) ge bm (MF.st_m c0) m /\ exists c, read_cells bm m c /\ budget_ok c.
Proof.
  intros m (A & B & c & C & D & E). split; [ exact A | split; [ exact B | split; [ exact E | ] ] ]. exists c. split; [ exact C | ].
  exact (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved wmotr_cannon wmotr_cannons_proved _ c Hb D).
Qed.

(* ---- 1. the calls after the dispatch ---- *)
Section SUF.
Variable K : mem -> Prop.
Hypothesis Kst : forall m1 m2, K m1 -> STAY ge bm m1 m2 -> K m2.
Definition PK (m : mem) : Prop := FSc m /\ K m.
Lemma obl_K : forall o, In o (obls_ofw (p_suf EP)) -> obl_ok ge mario._gMarioState tyMSp PK o.
Proof using All.
  intros o I.
  assert (Lv : In o ema_live) by (unfold ema_live; do 2 (apply in_or_app; right); exact I).
  assert (Ns : nonspecial o = true) by (pose proof suf_w_nonspecial as N; rewrite forallb_forall in N; exact (N o I)).
  pose proof (obl_FS lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 o Hrc Hra Hb Lv Ns) as O. clear Ns.
  destruct o as [f | f fty al | st]; cbn [obl_ok] in *.
  - intros le bf fd m v v' rt cc t m' vr E C S F T (HF & HK) Ev. split; [ exact (O le bf fd m v v' rt cc t m' vr E C S F T HF Ev) | ].
    apply cast_ms in C. subst v'. destruct (FS_rd m HF) as (Ok & FW & _ & c & Rc & Bc).
    apply (Kst m); [ exact HK | ]. exact (suf_calls f I fd (ex_intro _ bf (conj S F)) v m t m' vr c Ok FW (eval_gms _ _ _ _ E) Rc Bc Ev).
  - intros le bf fd m tyargs tyres cc vargs t m' vr C S F T E (HF & HK) Ev.
    split; [ exact (O le bf fd m tyargs tyres cc vargs t m' vr C S F T E HF Ev) | ].
    apply (in_map ob_any) in I. rewrite suf_any_eq in I. cbn [ob_any In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | [I | []]]]]]]]]; try discriminate I; injection I as <-.
    rewrite (OutParamSurface.resolve_pin_fd lp _ _ _ _ (linked12_LO_sound_init lp H12) ProRows.dm_pism (ex_intro _ bf (conj S F))) in Ev.
    apply (Kst m); [ exact HK | ]. exact (stay_pism lp bm m vargs t m' vr (proj1 (proj2 (FS_rd m HF))) Ev).
  - intros le m t le' m' out (HF & HK) X. split; [ exact (O le m t le' m' out HF X) | ].
    destruct (FS_rd m HF) as ((_ & _ & HM) & FW & _). apply (Kst m); [ exact HK | ].
    assert (Hs : In st ema_blks).
    { unfold ema_blks. apply in_flat_map. exists (OBlk st). split; [ exact (ema_live_incl _ Lv) | left; reflexivity ]. }
    rewrite ema_blks_eq in Hs. destruct Hs as [<- | [<- | []]].
    + exact (stay_flags lp H12 bm MWF Hgms le m t le' m' out HM FW X).
    + exact (stay_status lp H12 bm MWF Hgms le m t le' m' out HM FW X).
Qed.
Lemma clw_snd : forall s l, clw s = Some l -> Forall (obl_ok ge mario._gMarioState tyMSp PK) l -> hs lp PK PK s.
Proof using All.
  induction s; intros ol E F; cbn [clw] in E; try exact (cl_sound ge mario._gMarioState tyMSp PK _ ol E F).
  destruct (dead_guard s1) eqn:Hd.
  - apply (hs_seq lp _ PK); [ | exact (IHs2 ol E F) | intros; assumption ].
    intros le m t le' m' out (HF & HK) X. split; [ exact (guard_hs lp LOm bm MWF Hgms c0 s1 Hd le m t le' m' out HF X) | ].
    destruct (FS_rd m HF) as ((_ & _ & HM) & FW & _). exact (Kst m m' HK (stay_guard lp H12 bm MWF Hgms s1 le m t le' m' out Hd HM FW X)).
  - destruct (cl_head (Ssequence s1 s2)); [ exact (cl_sound ge mario._gMarioState tyMSp PK _ ol E F) | ].
    destruct (ocat_some _ _ _ E) as (x & y & Hx & Hy & ->). apply Forall_app in F. destruct F as (Fx & Fy).
    apply (hs_seq lp _ PK); [ | exact (IHs2 y Hy Fy) | intros; assumption ].
    exact (cl_sound ge mario._gMarioState tyMSp PK _ x Hx Fx).
Qed.
Lemma suf_K : hs lp PK PK (p_suf EP).
Proof using All. apply (clw_snd _ _ suf_clw). apply Forall_forall. exact obl_K. Qed.
End SUF.
End FRAME.

(* ---- 2. the action loop: one call of the cutscene dispatcher ---- *)
Lemma call1 : forall s f le m t le' m' out, gms_call mario._gMarioState tyMSp s = Some f -> xs le m s t le' m' out ->
  exists tv o rt cc fd v t1 vr, s = Ssequence (Sset tv (Evar mario._gMarioState tyMSp)) (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])
    /\ resolves lp f fd /\ gms_val lp v m /\ evf m fd [v] t1 m' vr /\ le' = set_opttemp o vr (PTree.set tv v le) /\ out = Out_normal.
Proof.
  intros s f le m t le' m' out Eg H. destruct (gms_call_spec mario._gMarioState tyMSp s f Eg) as (tv & o & rt & cc & ->).
  apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; apply RA.set_inv in X1 as (v0 & E0 & -> & -> & O); [ clear O | destruct (N O) ].
  inv X2.
  match goal with Hv : eval_expr _ _ _ _ (Evar f _) _ |- _ => destruct (eval_Evar_fun _ _ _ _ _ _ _ _ Hv) as (bf & Hbf & ->) end.
  match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in He; rewrite PTree.gss in He; injection He as <- end.
  match goal with Hc : classify_fun _ = fun_case_f _ _ _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; apply cast_ms in Hc; subst end.
  do 8 eexists. split; [ reflexivity | ]. split; [ exists bf; split; eassumption | ]. split; [ exact (eval_gms _ _ _ _ E0) | ].
  split; [ eassumption | split; reflexivity ].
Qed.
Notation LB := (Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP)).
Lemma iter0 : forall le m t le' m' out, le ! mario._inLoop = Some (Vint Int.zero) -> xs le m LB t le' m' out -> m' = m /\ out = Out_break.
Proof.
  intros le m t le' m' out L H.
  assert (T : forall t1 le1 m1 o1, xs le m (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) t1 le1 m1 o1 -> m1 = m /\ o1 = Out_break).
  { intros t1 le1 m1 o1 X. apply RA.if_inv in X as (v & b & E & B & X). apply RA.ev_temp in E. rewrite L in E. injection E as <-.
    change (Some false = Some b) in B. injection B as <-. inv X. auto. }
  apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & N)]; destruct (T _ _ _ _ X1) as (-> & O); [ discriminate O | auto ].
Qed.
Lemma iter1 : forall a le m t le' m' out, MWF m -> le ! mario._inLoop = Some (Vint Int.one) ->
  Mem.load Mint32 m bm 12 = Some (Vint a) -> Int.unsigned (Int.and a (Int.repr 448)) = 256 -> xs le m LB t le' m' out ->
  out = Out_normal /\ exists t1 vr, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m' vr /\ le' ! mario._inLoop = Some vr.
Proof using H12 Hgms.
  intros a le m t le' m' out HM L La Ga H.
  assert (T : forall t1 le1 m1 o1, xs le m (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) t1 le1 m1 o1 -> m1 = m /\ le1 = le /\ o1 = Out_normal).
  { intros t1 le1 m1 o1 X. apply RA.if_inv in X as (v & b & E & B & X). apply RA.ev_temp in E. rewrite L in E. injection E as <-.
    change (Some true = Some b) in B. injection B as <-. inv X. auto. }
  apply RA.seq_inv in H as [(t1 & le1 & m1 & t2 & X1 & X) | (X1 & N)]; destruct (T _ _ _ _ X1) as (-> & -> & O); [ clear O X1 T | destruct (N O) ].
  rewrite lb_full in X.
  apply RA.seq_inv in X as [(t3 & le3 & m3 & t4 & X1 & X) | (X1 & N)]; apply RA.set_inv in X1 as (v1 & E1 & -> & -> & O); [ clear O | destruct (N O) ].
  apply RA.seq_inv in X as [(t5 & le5 & m5 & t6 & X1 & X) | (X1 & N)]; apply RA.set_inv in X1 as (v2 & E2 & -> & -> & O); [ clear O | destruct (N O) ].
  pose proof (act_of_tmp lp LOm bm MWF Hgms _ _ _ _ _ HM E1 E2) as La2. rewrite La in La2. injection La2 as <-.
  (* the argument is &gMarioStates[0]: the action was just read through it *)
  assert (P1 : v1 = Vptr bm Ptrofs.zero).
  { clear X. pose proof (eval_gms lp _ _ _ E1) as (gb & Hg & Hl).
    apply eval_expr_Efield_load in E2 as (l2 & o2 & bf2 & L2 & D2).
    destruct (lv_field lp LOm _ _ _ _ _ _ _ _ _ _ L2 eq_refl action_fo) as (o0 & B2 & _ & _).
    destruct (ex_agg lp _ _ _ _ _ B2 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0. rewrite PTree.gss in L0. injection L0 as ->.
    destruct (Hgms m HM gb l2 o0 Hg Hl) as [-> ->]. reflexivity. }
  pose proof (eval_gms lp _ _ _ E1) as (gb & Hg & Hl). rewrite P1 in Hl. clear E1 E2.
  pose proof cut_case_eq as CC. unfold cut_case in CC. set (ls := lb_ls (p_lb EP)) in *. clearbody ls.
  inv X.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) ?v |- _ => rename He into E3; rename v into vg3 end.
  match goal with Hw : sem_switch_arg _ _ = Some _ |- _ => rename Hw into Hsw end.
  match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
  apply eval_expr_Ebinop_inv in E3 as (va & vb & Ea & Eb & Sb).
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  apply eval_expr_Econst_int_val in Eb. subst vb. cbn [typeof] in Sb, Hsw.
  destruct (sw_and_448 _ _ _ _ Sb) as (a' & Ea & ->). injection Ea as <-.
  rewrite sw_arg_ui in Hsw. injection Hsw as <-. rewrite Ga in Kx.
  unfold select_switch in Kx.
  destruct (select_switch_case 256 ls) as [[ | k s rest]|]; try discriminate CC.
  cbn [seq_of_labeled_statement] in Kx.
  destruct (disp_case_spec s _ CC) as (tv & o & rt & cc & y & ty & -> & -> & Eg).
  assert (HB : forall le0 t0 le1 m1 o1, xs le0 m (Ssequence (Ssequence (Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
        (Scall (Some y) (Evar mario._mario_execute_cutscene_action (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])) (Sset mario._inLoop (Etempvar y ty))) Sbreak) t0 le1 m1 o1 ->
      o1 = Out_break /\ exists t1 vr, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m1 vr /\ le1 ! mario._inLoop = Some vr).
  { clear Kx. intros le0 t0 le1 m1 o1 X.
    assert (HA : forall t2 le2 m2 o2, xs le0 m (Ssequence (Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
        (Scall (Some y) (Evar mario._mario_execute_cutscene_action (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])) (Sset mario._inLoop (Etempvar y ty))) t2 le2 m2 o2 ->
        o2 = Out_normal /\ exists t1 vr, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m2 vr /\ le2 ! mario._inLoop = Some vr).
    { intros tq leq mq oq Y. apply RA.seq_inv in Y as [(t7 & le7 & m7 & t8 & Y1 & Y2) | (Y1 & N)];
        destruct (call1 _ _ _ _ _ _ _ _ Eg Y1) as (tv' & o' & rt' & cc' & fd & v & t9 & vr & Eq & R & Gv & Ev & Le & O); [ clear O | destruct (N O) ].
      injection Eq as _ <- _ _. subst le7. apply RA.set_inv in Y2 as (v3 & E3 & -> & -> & ->). apply RA.ev_temp in E3. cbn [set_opttemp] in E3. rewrite PTree.gss in E3. injection E3 as <-.
      split; [ reflexivity | ]. exists t9, vr. split; [ | apply PTree.gss ].
      destruct Gv as (gb' & Hg' & Hl'). assert (gb' = gb) as -> by congruence. rewrite Hl in Hl'. injection Hl' as <-.
      destruct R as (bf & S & F). rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_cut lp H12) dmc bf fd S F) in Ev. exact Ev. }
    apply RA.seq_inv in X as [(tq & leq & mq & tr & X1 & X2) | (X1 & N)]; destruct (HA _ _ _ _ X1) as (O & R); [ inv X2; auto | destruct (N O) ]. }
  apply RA.seq_inv in Kx as [(t7 & le7 & m7 & t8 & X1 & _) | (X1 & _)]; destruct (HB _ _ _ _ _ X1) as (O & R); [ discriminate O | ].
  subst. split; [ reflexivity | exact R ].
Qed.
Lemma loop_cut : forall a le m t le' m' out, MWF m -> le ! mario._inLoop = Some (Vint Int.one) ->
  Mem.load Mint32 m bm 12 = Some (Vint a) -> Int.unsigned (Int.and a (Int.repr 448)) = 256 ->
  (forall t1 m1 vr, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m1 vr -> vr = Vint Int.zero) ->
  xs le m (Sloop LB Sskip) t le' m' out -> exists t1, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m' (Vint Int.zero).
Proof using H12 Hgms.
  intros a le m t le' m' out HM L La Ga R H.
  assert (I1 : forall t1 le1 m1 o1, xs le m LB t1 le1 m1 o1 -> o1 = Out_normal /\ le1 ! mario._inLoop = Some (Vint Int.zero)
      /\ exists t2, evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t2 m1 (Vint Int.zero)).
  { intros t1 le1 m1 o1 X. destruct (iter1 a _ _ _ _ _ _ HM L La Ga X) as (O & t2 & vr & Ev & L1). pose proof (R _ _ _ Ev) as Z0. subst vr.
    split; [ exact O | split; [ exact L1 | exists t2; exact Ev ] ]. }
  inv H.
  - match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ ?o1, B : out_break_or_return ?o1 _ |- _ => pose proof (proj1 (I1 _ _ _ _ X)); subst o1; inversion B end.
  - match goal with X : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o1, B : out_break_or_return ?o1 _ |- _ => inv X; inversion B end.
  - match goal with X : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv X end.
    match goal with X : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _, Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      destruct (I1 _ _ _ _ Y) as (_ & L1 & t2 & Ev); clear Y I1; inv X end;
      match goal with X : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => destruct (iter0 _ _ _ _ _ _ L1 X) as (Em & O) end; subst; [ eauto | | ];
      match goal with B : out_normal_or_continue _ |- _ => inversion B end.
Qed.

Lemma fc_on : forall le m t le' m' out, MWF m -> ~ floor_null bm m -> xs le m (p_fc EP) t le' m' out -> m' = m /\ out = Out_normal.
Proof using H12 Hgms.
  intros le m t le' m' out HM Nn H. rewrite pieces_fc in H.
  apply (seq_set_inv lp) in H as (v1 & E1 & H). apply (seq_set_inv lp) in H as (v2 & E2 & H).
  pose proof (floor_of_tmp lp LOm bm MWF Hgms _ _ _ _ _ HM E1 E2) as L. clear E1 E2.
  apply RA.if_inv in H as (vc & b & Ec & Bc & X).
  assert (Eb : b = false).
  { apply eval_expr_Ebinop_inv in Ec as (va & vb & Ea & Eb & Sb). apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
    inv Eb; [ | match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end ].
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_expr_Econst_int_val in He; subst end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end. cbn [typeof] in Sb, Bc.
    destruct v2 as [ | i | | | | bp op ]; try (cbn in Sb; discriminate Sb).
    - change (Some (Val.of_bool (Int.eq i Int.zero)) = Some vc) in Sb. destruct (Int.eq i Int.zero) eqn:Q.
      + apply Int.same_if_eq in Q. subst i. destruct (Nn L).
      + rewrite ?Q in Sb. injection Sb as <-. change (Some false = Some b) in Bc. congruence.
    - change (option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) Ceq (Vptr bp op) (Vint Int.zero)) = Some vc) in Sb.
      unfold Val.cmpu_bool in Sb. change Archi.ptr64 with false in Sb. cbn in Sb.
      match type of Sb with context [if ?c then _ else _] => destruct c; [ | discriminate Sb ] end.
      injection Sb as <-. change (Some false = Some b) in Bc. congruence. }
  subst b. apply RA.skip_inv in X as (-> & _ & ->). split; reflexivity.
Qed.
Lemma stay_facts : forall a, stay_act a -> Int.eq (Int.repr a) Int.zero = false /\ Int.unsigned (Int.and (Int.repr a) (Int.repr 448)) = 256
  /\ cut_grp (Int.repr a) /\ Int.eq (Int.and (Int.repr a) (Int.repr 4096)) Int.zero = false.
Proof. destruct cut_grps as (G1 & G2 & G3). intros a [-> | [-> | ->]]; (split; [ | split; [ | split ] ]); try assumption; vm_compute; reflexivity. Qed.

(* ---- 3. the whole call: up to the interactions, and from there on ---- *)
Notation TAIL := (Ssequence (p_fc EP) (Ssequence (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip) (p_suf EP))).
(* what the calls before mario_process_interactions leave, whatever he does: it runs from m14 to m16, TAIL from m16 *)
Record head (c0 : MF.start) (m m' m14 m16 : mem) (v vr : val) (t : trace) : Prop := {
  hd_fs : FSf lp bm MWF c0 m14;
  hd_in : mpi_in bm m14;
  hd_st : STAY ge bm m m14;
  hd_nn : ~ floor_null bm m14;
  hd_gv : gms_val lp v m14;
  hd_ev : evf m14 (Internal interaction.f_mario_process_interactions) [v] t m16 vr;
  hd_f2 : FSf lp bm MWF c0 m16;
  hd_tl : exists le t1 le1 o1, le ! mario._inLoop = Some (Vint Int.one) /\ xs le m16 TAIL t1 le1 m' o1 }.
Theorem ema_head : forall c m a x y z, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  Mem.load Mint32 m bm 12 = Some (Vint a) -> Pos3 bm m x y z -> LidHold.btw (-8000) 8000 y = true -> calm ge m x y z ->
  forall vargs t m' vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr ->
  a = Int.zero /\ m' = m \/ exists m14 m16 v vr1 t1, head (MF.Frame_start c m) m m' m14 m16 v vr1 t1.
Proof using All.
  intros c m a x y z Hb HF Hsl La P By C vargs t m' vr Hev. set (c0 := MF.Frame_start c m) in *.
  assert (Hb0 : budget_ok (MF.st_c c0)) by exact Hb.
  destruct (ProRows.fc_entry ge m mario.f_execute_mario_action vargs t m' vr eq_refl Hev) as (le & le' & t' & out & _ & X). clear Hev. rewrite body_shape in X.
  pose proof pieces_strt as PS. cbn [forallb] in PS. repeat rewrite andb_true_iff in PS. destruct PS as (S0 & S8 & S9 & Sf & Sr & Su & Sh & Sm & _).
  pose proof pieces_nas as PN. cbn [forallb] in PN. repeat rewrite andb_true_iff in PN. destruct PN as (N8 & N9 & Nf & Nr & Nu & Nh & Nm & Nc & _).
  destruct pieces_calls as (Cu & Ch & Cmp). destruct pieces_cl as (Lfl & Lrs & _). destruct pieces_early as (Efl & Crs).
  pose proof pieces_nonspecial as NS. rewrite !forallb_app in NS. apply andb_true_iff in NS as [NSfl NS]. apply andb_true_iff in NS as [NSrs _].
  assert (Ifl : forall o, In o (obls_of (p_fl EP)) -> In o ema_live) by (intros o Ho; unfold ema_live; apply in_or_app; left; exact Ho).
  assert (Irs : forall o, In o (obls_of (p_rs EP)) -> In o ema_live) by (intros o Ho; unfold ema_live; apply in_or_app; right; apply in_or_app; left; exact Ho).
  assert (Iu : In (OCall mario._update_mario_inputs) ema_obls)
    by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
  assert (Ih : In (OCall mario._mario_handle_special_floors) ema_obls)
    by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; left; reflexivity).
  assert (Imp : In (OCall mario._mario_process_interactions) ema_obls)
    by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; right; left; reflexivity).
  pose proof specials_distinct as (_ & _ & _ & D4 & D5 & _ & _).
  destruct dms as (_ & _ & _ & _ & _ & _ & Dr & Du). destruct dmi as (Dh & Dm).
  (* inLoop = 1 *)
  apply UmiFoot.seq_n in X as (t1 & le1 & m1 & t2 & X1 & X); [ | exact S0 ].
  rewrite a0_eq in X1. apply RA.set_inv in X1 as (v0 & E0 & -> & -> & _). apply RA.ev_const in E0. subst v0.
  assert (L1 : (PTree.set mario._inLoop (Vint Int.one) le) ! mario._inLoop = Some (Vint Int.one)) by apply PTree.gss.
  set (le1 := PTree.set mario._inLoop (Vint Int.one) le) in *. clearbody le1.
  (* the last return *)
  pose proof pieces_pure as PP. repeat rewrite andb_true_iff in PP. destruct PP as (_ & Pr0).
  match type of X with exec_stmt _ _ _ _ _ (Ssequence ?B _) _ _ _ _ => assert (Y : exists t3 le3 o3, xs le1 m B t3 le3 m' o3) end.
  { apply RA.seq_inv in X as [(t3 & le3 & m3 & t4 & X1 & X2) | (X1 & _)]; [ | eauto ].
    rewrite (fs_pure_mem _ _ _ _ _ _ _ _ _ X2 Pr0). eauto. }
  clear X t' le' out. destruct Y as (t3 & le3 & o3 & X).
  (* if (gMarioState->action) *)
  apply UmiFoot.seq_n in X as (t4 & le4 & m4 & t5 & X8 & X); [ | exact S8 ].
  apply UmiFoot.seq_n in X as (t6 & le6 & m6 & t7 & X9 & X); [ | exact S9 ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X8 N8) as K8. pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X9 N9) as K9. rewrite K8, L1 in K9. clear K8 L1.
  destruct s89_eq as (Q8 & Q9 & Qe). rewrite Q8 in X8. rewrite Q9 in X9. rewrite Qe in X.
  apply RA.set_inv in X8 as (v1 & E1 & -> & -> & _). apply RA.set_inv in X9 as (v2 & E2 & -> & -> & _).
  pose proof HF as ((_ & _ & HM) & _).
  pose proof (act_of_tmp lp LOm bm MWF Hgms _ _ _ _ _ HM E1 E2) as L2. rewrite La in L2. injection L2 as <-. clear E1 E2.
  apply RA.if_inv in X as (vc & b & Ec & Bc & X). apply RA.ev_temp in Ec. rewrite PTree.gss in Ec. injection Ec as <-.
  change (Some (negb (Int.eq a Int.zero)) = Some b) in Bc. destruct (Int.eq a Int.zero) eqn:Az; injection Bc as <-; cbn [negb] in X.
  { left. apply RA.skip_inv in X as (-> & _). split; [ exact (Int.same_if_eq _ _ Az) | reflexivity ]. }
  right. rename K9 into L1.
  match type of X with exec_stmt _ _ _ ?L _ _ _ _ _ _ => set (lea := L) in * end. clearbody lea. clear le1.
  (* the flags *)
  apply UmiFoot.seq_n in X as (t8 & le8 & m8 & t9 & X1 & X); [ | exact Sf ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nf) as K1. rewrite L1 in K1.
  pose proof (hs_cl lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 _ Hrc Hra Hb0 Lfl Ifl NSfl _ _ _ _ _ _ HF X1) as F1.
  rewrite Efl in X1. pose proof (stay_flags lp H12 bm MWF Hgms _ _ _ _ _ _ HM (proj1 (proj2 HF)) X1) as Y1.
  pose proof (flags_slots lp LOm bm MWF Hgms m HM (proj1 (proj2 HF)) _ _ _ _ _ X1 Hsl) as Z1. clear X1.
  (* mario_reset_bodystate *)
  apply UmiFoot.seq_n in X as (t10 & le10 & m10 & t11 & X1 & X); [ | exact Sr ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nr) as K2. rewrite K1 in K2.
  pose proof (hs_cl lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 _ Hrc Hra Hb0 Lrs Irs NSrs) as Hr.
  destruct (hs_slots lp bm MWF c0 _ _ (FS lp bm MWF c0) (FS lp bm MWF c0) _ _ Hb0 Crs (proj1 Hrr) (fun _ H0 => conj H0 I) (fun _ H0 => H0) Hr
              _ _ _ _ _ _ (conj F1 Z1) X1) as (F2 & Z2).
  assert (Y2 : STAY ge bm m m10).
  { apply (STAY_trans _ _ _ _ _ Y1). destruct (call1 _ _ _ _ _ _ _ _ Crs X1) as (_ & _ & _ & _ & fd & v & t12 & vr2 & _ & R & Gv & Ev & _).
    destruct (FS_rd c0 Hb0 m8 F1) as (Ok & FW & _ & c1 & Rc & Bc). assert (St : stays lp bm MWF mario.f_mario_reset_bodystate) by (apply stay_reset; assumption).
    exact (st_call _ _ Dr St fd R v _ _ _ _ c1 Ok FW Gv Rc Bc Ev). }
  clear X1 Hr F1 Z1 Y1 m8 K1.
  (* update_mario_inputs *)
  apply UmiFoot.seq_n in X as (t12 & le12 & m12 & t13 & X1 & X); [ | exact Su ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nu) as K1. rewrite K2 in K1.
  assert (HU : hs lp (FS lp bm MWF c0) (FSf lp bm MWF c0) (p_u EP)).
  { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb0 Cu Iu (fun _ => Logic.I) Hrc).
    - intros m0 H0. split; [ exact H0 | ]. split; [ unfold xpre; rewrite D5, D4; exact I | exact I ].
    - intros m0 vr0 H0 Hp. unfold post_of, is_umi in Hp. rewrite Pos.eqb_refl in Hp. exact (conj H0 Hp). }
  assert (XU : forall m0, FS lp bm MWF c0 m0 -> FS lp bm MWF c0 m0 /\ xpre bm mario._update_mario_inputs m0)
    by (intros m0 H0; split; [ exact H0 | unfold xpre; rewrite D5, D4; exact I ]).
  destruct (hs_slots lp bm MWF c0 _ _ (FS lp bm MWF c0) (FSf lp bm MWF c0) _ _ Hb0 Cu (proj1 (proj2 Hrr)) XU (fun _ H0 => proj1 H0) HU
              _ _ _ _ _ _ (conj F2 Z2) X1) as (F3 & Z3). clear HU XU.
  assert (Y3 : STAY ge bm m m12 /\ ~ floor_null bm m12).
  { destruct (call1 _ _ _ _ _ _ _ _ Cu X1) as (_ & _ & _ & _ & fd & v & t14 & vr2 & _ & R & Gv & Ev & _). rewrite (fun_m _ _ Du fd R) in Ev.
    destruct (FS_rd c0 Hb0 m10 F2) as (Ok & FW & Kf & c1 & Rc & Bc).
    assert (P2 : Pos3 bm m10 x y z).
    { destruct P as (Lx & Ly & Lz). unfold Pos3.
      rewrite (sy_bm _ _ _ _ Y2 60 Mfloat32 ltac:(unfold bm_cells; cbn [In]; auto 12)), (sy_bm _ _ _ _ Y2 64 Mfloat32 ltac:(unfold bm_cells; cbn [In]; auto 12)),
        (sy_bm _ _ _ _ Y2 68 Mfloat32 ltac:(unfold bm_cells; cbn [In]; auto 12)). auto. }
    destruct (stay_umi2 lp H12 bm MWF Hgms Hnoa v _ _ _ _ c1 x y z Ok FW Gv Rc Bc P2 By (calm_mf _ _ _ _ _ _ _ Kf C) Ev) as (T & Nn).
    exact (conj (STAY_trans _ _ _ _ _ Y2 T) Nn). }
  destruct Y3 as (Y3 & Nn). clear X1 F2 Z2 Y2 K2.
  (* mario_handle_special_floors *)
  apply UmiFoot.seq_n in X as (t14 & le14 & m14 & t15 & X1 & X); [ | exact Sh ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nh) as K2. rewrite K1 in K2.
  assert (HS : hs lp (FSf lp bm MWF c0) (FSf lp bm MWF c0) (p_h EP)).
  { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb0 Ch Ih (fun _ => Logic.I) Hrc).
    - intros m0 (H0 & H1). split; [ exact H0 | ]. split; [ unfold xpre, is_fk; rewrite Pos.eqb_refl; exact H1 | exact I ].
    - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, orb_true_r in Hp. exact (conj H0 Hp). }
  assert (XH : forall m0, FSf lp bm MWF c0 m0 -> FS lp bm MWF c0 m0 /\ xpre bm mario._mario_handle_special_floors m0)
    by (intros m0 (H0 & H1); split; [ exact H0 | unfold xpre, is_fk; rewrite Pos.eqb_refl; exact H1 ]).
  destruct (hs_slots lp bm MWF c0 _ _ (FSf lp bm MWF c0) (FSf lp bm MWF c0) _ _ Hb0 Ch (proj2 (proj2 Hrr)) XH (fun _ H0 => proj1 H0) HS
              _ _ _ _ _ _ (conj F3 Z3) X1) as (F5 & Z5). clear HS XH.
  assert (Y5 : STAY ge bm m m14 /\ ~ floor_null bm m14).
  { destruct (call1 _ _ _ _ _ _ _ _ Ch X1) as (_ & _ & _ & _ & fd & v & t16 & vr2 & _ & (bf & S & F) & Gv & Ev & _).
    rewrite (InteractFoot.fun_int lp H12 _ _ Dh bf fd S F) in Ev.
    destruct (sf_stay lp H12 bm Hbm v _ _ _ _ (NaSplit.marg_of_gms lp bm MWF Hgms v m12 (proj1 (proj1 F3)) Gv) (proj1 (proj2 (proj1 F3))) Ev) as (T & Lf).
    split; [ exact (STAY_trans _ _ _ _ _ Y3 T) | ]. intros N. apply Nn. unfold floor_null in N |- *. rewrite <- Lf. exact N. }
  destruct Y5 as (Y5 & Nn5). clear X1 F3 Z3 Y3 Nn K1 m12.
  (* mario_process_interactions *)
  apply UmiFoot.seq_n in X as (t16 & le16 & m16 & t17 & X1 & X); [ | exact Sm ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nm) as K1. rewrite K2 in K1.
  assert (HP : hs lp (fun m0 => FSf lp bm MWF c0 m0 /\ mpi_in bm m0) (FSf lp bm MWF c0) (p_mp EP)).
  { apply (hs_call lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ _ _ Hb0 Cmp Imp (fun _ => Logic.I) Hrc).
    - intros m0 ((H0 & H1) & H2). split; [ exact H0 | ].
      split; [ unfold xpre, is_fk; rewrite Pos.eqb_refl, orb_true_r; exact H1 | ]. unfold spre, is_mpi. rewrite Pos.eqb_refl. exact H2.
    - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, !orb_true_r in Hp. exact (conj H0 Hp). }
  pose proof (HP _ _ _ _ _ _ (conj F5 Z5) X1) as F4. clear HP.
  destruct (call1 _ _ _ _ _ _ _ _ Cmp X1) as (_ & _ & _ & _ & fd & v & t18 & vr2 & _ & (bf & S & F) & Gv & Ev & _).
  rewrite (InteractFoot.fun_int lp H12 _ _ Dm bf fd S F) in Ev.
  exists m14, m16, v, vr2, t18. split; try assumption. eauto 8.
Qed.

(* TAIL, any action *)
Lemma tail_hs : forall c0, budget_ok (MF.st_c c0) -> hs lp (FSf lp bm MWF c0) (FS lp bm MWF c0) TAIL.
Proof using All.
  intros c0 Hb. apply (hs_fc lp LOm bm MWF Hgms).
  assert (Isuf : forall o, In o (obls_ofw (p_suf EP)) -> In o ema_live) by (intros o Ho; unfold ema_live; do 2 (apply in_or_app; right); exact Ho).
  apply (hs_seq lp _ (FS lp bm MWF c0)); [ | | intros; assumption ].
  - intros le m0 t0 le' m1 out (HF0 & Hf0) Hx. rewrite pieces_test in Hx.
    exact (proj1 (loop_J lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ le m0 t0 le' m1 out Hb Hrc eq_refl eq_refl (conj HF0 (or_intror Hf0)) Hx)).
  - exact (hs_clw lp LOm bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC c0 _ Hrc Hra Hb suf_clw Isuf suf_w_nonspecial).
Qed.

(* TAIL, for a Mario who must stay put.  Without a floor the frame stops at once *)
Theorem ema_tail : forall c0 a (Q : mem -> Prop) le m16 t le' m' out, budget_ok (MF.st_c c0) -> FSf lp bm MWF c0 m16 ->
  le ! mario._inLoop = Some (Vint Int.one) -> Mem.load Mint32 m16 bm 12 = Some (Vint (Int.repr a)) -> stay_act a ->
  (forall m1 m2, Q m1 -> STAY ge bm m1 m2 -> Q m2) -> (floor_null bm m16 -> Q m16) ->
  (forall t1 m2 vr1 c1, mem_ok m16 -> fworld lp bm m16 -> read_cells bm m16 c1 -> budget_ok c1 -> fresh bm m16 ->
     evf m16 (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m2 vr1 -> vr1 = Vint Int.zero /\ Q m2) ->
  xs le m16 TAIL t le' m' out -> FS lp bm MWF c0 m' /\ Q m'.
Proof using All.
  intros c0 a Q le16 m16 t17 le' m' out Hb0 (F4 & Fr) K1 La4 A Qst Qn HAND X.
  destruct (stay_facts a A) as (_ & Ag & _ & _).
  destruct (FS_rd c0 Hb0 m16 F4) as (Ok & FW & Kf & c1 & Rc & Bc).
  pose proof pieces_pure as PP. repeat rewrite andb_true_iff in PP. destruct PP as ((_ & Pfc) & _).
  pose proof pieces_nas as PN. cbn [forallb] in PN. repeat rewrite andb_true_iff in PN. destruct PN as (_ & _ & _ & _ & _ & _ & _ & Nc & _).
  assert (Dn : floor_null bm m16 \/ ~ floor_null bm m16).
  { unfold floor_null. destruct (Mem.load Mint32 m16 bm FFW_FLOOR) as [w | ]; [ | right; discriminate ].
    destruct (Val.eq w Vnullptr) as [-> | N]; [ left; reflexivity | right; intros E; injection E as E; exact (N E) ]. }
  destruct Dn as [N0 | Nn4].
  { assert (m' = m16) as ->; [ | exact (conj F4 (Qn N0)) ].
    apply RA.seq_inv in X as [(t18 & le18 & m18 & t19 & X1 & _) | (X1 & _)]; [ | exact (fs_pure_mem _ _ _ _ _ _ _ _ _ X1 Pfc) ].
    pose proof (fs_pure_mem _ _ _ _ _ _ _ _ _ X1 Pfc) as E. subst m18.
    destruct (fc_null_returns lp LOm bm MWF Hgms _ _ _ _ _ (proj2 (proj2 Ok)) N0 X1). }
  destruct Fr as [Fr | Fr]; [ destruct (Nn4 Fr) | ].
  assert (HFC : forall t0 le0 m0 o0, xs le16 m16 (p_fc EP) t0 le0 m0 o0 -> m0 = m16 /\ o0 = Out_normal)
    by (intros t0 le0 m0 o0 X1; exact (fc_on _ _ _ _ _ _ (proj2 (proj2 Ok)) Nn4 X1)).
  apply RA.seq_inv in X as [(t18 & le18 & m18 & t19 & X1 & X) | (X1 & N)]; destruct (HFC _ _ _ _ X1) as (-> & O); [ clear O | destruct (N O) ].
  pose proof (nas_ok _ _ _ _ _ _ _ _ _ _ X1 Nc) as K2. rewrite K1 in K2. clear X1 HFC K1.
  rewrite pieces_test in X.
  assert (HL : forall t0 le0 m0 o0, xs le18 m16 (Sloop LB Sskip) t0 le0 m0 o0 -> PK c0 Q m0).
  { intros t0 le0 m0 o0 X1. split.
    - exact (proj1 (loop_J lp LOm bm SafeB MWF Hcall Hgms Hnoa c0 _ _ le18 m16 t0 le0 m0 o0 Hb0 Hrc eq_refl eq_refl (conj F4 (or_intror Fr)) X1)).
    - destruct (loop_cut _ _ _ _ _ _ _ (proj2 (proj2 Ok)) K2 La4 Ag
          (fun t1 m1 vr1 Ev => proj1 (HAND t1 m1 vr1 c1 Ok FW Rc Bc Fr Ev)) X1) as (t20 & Ev).
      exact (proj2 (HAND t20 m0 _ c1 Ok FW Rc Bc Fr Ev)). }
  apply RA.seq_inv in X as [(t20 & le20 & m20 & t21 & X1 & X) | (X1 & _)]; [ | exact (HL _ _ _ _ X1) ].
  exact (suf_K c0 Hb0 Q Qst _ _ _ _ _ _ (HL _ _ _ _ X1) X).
Qed.

Theorem ema_chain : forall c m a x y z (Q : mem -> Prop),
  budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr a)) -> stay_act a ->
  Pos3 bm m x y z -> LidHold.btw (-8000) 8000 y = true -> calm ge m x y z ->
  (forall m1 m2, Q m1 -> STAY ge bm m1 m2 -> Q m2) ->
  (forall m1 t1 m2 vr1 c1, mem_ok m1 -> fworld lp bm m1 -> read_cells bm m1 c1 -> budget_ok c1 -> fresh bm m1 -> STAY ge bm m m1 -> MF.MFw ge bm m m1 ->
     evf m1 (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t1 m2 vr1 -> vr1 = Vint Int.zero /\ Q m2) ->
  forall vargs t m' vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr -> FS lp bm MWF (MF.Frame_start c m) m' /\ Q m'.
Proof using All.
  intros c m a x y z Q Hb HF Hsl La A P By C Qst HAND vargs t m' vr Hev. set (c0 := MF.Frame_start c m) in *.
  assert (Hb0 : budget_ok (MF.st_c c0)) by exact Hb.
  destruct (stay_facts a A) as (Az & _ & _ & Ai).
  destruct (ema_head c m _ x y z Hb HF Hsl La P By C vargs t m' vr Hev) as [(E & _) | (m12 & m16 & v & vr1 & t1 & [F3 Z3 Y3 Nn Gv Ev F4 (le & t2 & le1 & o1 & L1 & X)])].
  { rewrite E, Int.eq_true in Az. discriminate Az. }
  destruct (FS_rd c0 Hb0 m12 (proj1 F3)) as (Ok & FW & _ & c1 & Rc & Bc).
  assert (La3 : Mem.load Mint32 m12 bm 12 = Some (Vint (Int.repr a)))
    by (rewrite (sy_bm _ _ _ _ Y3 12 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)); exact La).
  assert (Ec : c_action c1 = Int.repr a) by (destruct Rc as (R1 & _); change OFS_ACTION with 12 in R1; rewrite La3 in R1; injection R1 as <-; reflexivity).
  destruct (mpi_stay lp H12 bm MWF Hbm (fun m0 v0 => NaSplit.marg_of_gms lp bm MWF Hgms v0 m0) Hwin Hintl v _ _ _ _ c1 Ok FW Gv Z3 (proj2 F3) Rc
              ltac:(rewrite Ec; exact Ai) Ev) as (T & Lf).
  pose proof (STAY_trans _ _ _ _ _ Y3 T) as Y4.
  refine (ema_tail c0 a Q _ _ _ _ _ _ Hb0 F4 L1 _ A Qst _ _ X).
  - rewrite (sy_bm _ _ _ _ Y4 12 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)). exact La.
  - intros N. destruct Nn. unfold floor_null in N |- *. rewrite <- Lf. exact N.
  - intros t3 m2 vr3 c3 Ok3 FW3 Rc3 Bc3 Fr3 Ev3. destruct (FS_rd c0 Hb0 m16 (proj1 F4)) as (_ & _ & Kf & _).
    exact (HAND m16 t3 m2 vr3 c3 Ok3 FW3 Rc3 Bc3 Fr3 Y4 Kf Ev3).
Qed.
End CH.
