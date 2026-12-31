(* ======================================================================= *)
(* MarioCopyOw.v -- stages 2 and 3 of Mario's turn at the real calls        *)
(* (docs/mario-turn-plan.md): execute_mario_action, the raw word            *)
(* (MarioTurn.RAW) and copy_mario_state_to_object, from MarioEnd.CALL.      *)
(*   ema_x     after execute_mario_action, obj_w at the ghost               *)
(*   turn_x    after the copy, the same                                     *)
(* The ghost is the memory the code leaves but for the cells of his script  *)
(* (@460 .. @501), which it has from the frame's last coherent state: see   *)
(* the FOUND note in MarioOwn.v, section EMA.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require Import FrameCalls FrameSplit.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent ObjWorld ObjRing ObjLoop ObjStep SurfXf BhvVM BhvStep ClearKeep CollSlots MarioFoot FfKeepCheck RenderKeep MvClass FrameRun.
From SM64.Proofs.WMotRRequiresA Require ListRel NonTerTurn NonTerWalk MarioRaw MarioCopy MarioTurn MarioEnd CopyHold SlotUpd LidReal FfWorld SqrtIeee NvTab EmaKeep EmaTurn EmaCall.
From SM64.Proofs.WMotRRequiresA Require Import MarioSplice.
From SM64.Proofs.WMotRRequiresA Require MarioRest MarioSurf MarioOwn.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Ltac inl := solve [ repeat (first [ left; reflexivity | right ]) ].

(* ---- 1. the calls ---- *)
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
(* HeightFrame's floors, by its names *)
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.

Definition Xt (m : mem) : Prop := EmaTurn.part_bd G m.

Lemma scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.

Section SYMS.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G object_list_processor._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Notation CALL := (MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt).

Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem) (vs : list val) (t : trace) (vr : val).
Hypothesis C : CALL PB no so k0 rs m0 m.
Hypothesis Ev : eval_funcall function_entry2 G m (Internal mario.f_execute_mario_action) vs t m' vr.
Notation oo := (k0 * ObjWorld.OSZ).

Lemma rk0 : 0 <= k0 < ObjWorld.NSLOT.
Proof using C.
  destruct C as (_ & _ & _ & Q & _). exact (ObjLoop.ring_k _ _ _ _ 0%nat _ (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) ltac:(unfold ObjWorld.NLIST; lia) (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)).
Qed.
(* the frame theorem at the call: as in EmaRow.ema_call *)
Lemma act_frame : MarioFoot.MFw G bm m m' /\ FfWorld.ffw G bm m' /\ CollSlots.used_slot bm m /\ exists y, Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Yok y.
Proof using All.
  destruct C as (HA & H50 & Gl & Q & E & Pt). destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  assert (C0 : mem_ok_lp bm MWF m /\ RenderKeep.phiw lp bm m /\ a_down_real bm m = false /\ CollSlots.coll_slots bm m)
    by exact (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc scr pool bcc k0 Hp Hcc st0 m0 Es0 m Gh).
  destruct C0 as (Ok & Ph & Ad & Cs). pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  assert (S1 : FS lp bm MWF (MarioFoot.Frame_start c m) m') by exact (FrameRun.frame_FS lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf (MarioFoot.Frame_start c m) m m' I Bc S0 Cs vs t vr Ev).
  destruct S1 as (_ & (_ & _ & _ & _ & W & _) & c' & Rc' & Mc & F).
  split; [ exact F | split; [ exact W | split; [ exact (proj2 Cs) | ] ] ].
  destruct Rc' as (_ & _ & _ & Py & _). exists (c_posy c'). split; [ exact Py | exact (y_ok c' (MvClass.mc_budget c c' Bc Mc)) ].
Qed.

(* m2: m' but his raw words; x: m2 with his script's cells from the ghost *)
Definition HOLE : SurfXf.reg := fun b z => b = pool /\ 460 <= z - oo < 502.
Definition RAWS : SurfXf.reg := fun b z => b = pool /\ 160 <= z - oo < 288.
Notation LVC st := (MarioOwn.LVC st).
(* the live words of his real script cells at the call are numbers or script pointers: what the script machine says there (MarioCou) *)
Definition RVK : Prop := forall st0, In st0 BhvVM.vm_tab -> BhvVM.v_s st0 = ObjWorld.MARIOS -> EmaCall.GH lp bm bc oc0 SafeB pool bcc k0 st0 m0 m ->
  forall d, LVC st0 d -> exists v, Mem.load Mint32 m pool (oo + d) = Some v /\ v <> Vundef /\ BhvStep.pvok (BhvStep.scr_b lp) v.
Hypothesis RV : RVK.
Lemma mar_fr : forallb (fun st => implb (Pos.eqb (BhvVM.v_s st) ObjWorld.MARIOS) (forallb (fun f => match f with BhvVM.FAddr s _ => Pos.eqb s ObjWorld.MARIOS | BhvVM.FCount => true end) (BhvVM.v_k st))) BhvVM.vm_tab = true.
Proof using. vm_compute. reflexivity. Qed.
Lemma vo_words : forall g st0, In st0 BhvVM.vm_tab -> BhvVM.v_s st0 = ObjWorld.MARIOS -> BhvStep.Vo lp pool oo g st0 ->
  forall d, LVC st0 d -> exists v, Mem.load Mint32 g pool (oo + d) = Some v /\ v <> Vundef /\ BhvStep.pvok (BhvStep.scr_b lp) v.
Proof using.
  intros g st0 I0 Es ((b & Sb & L1) & L2 & Fr) d Hd.
  assert (Sc : forall b1, Genv.find_symbol G ObjWorld.MARIOS = Some b1 -> BhvStep.scr_b lp b1) by (intros b1 S1; exists ObjWorld.MARIOS; split; [ rewrite <- Es; exact (in_map _ _ _ I0) | exact S1 ]).
  destruct Hd as [-> | [-> | (n & Rn & ->)]].
  - eexists. split; [ exact L1 | split; [ discriminate | ] ]. rewrite Es in Sb. exact (Sc _ Sb).
  - eexists. split; [ exact L2 | split; [ discriminate | exact I ] ].
  - set (l := BhvVM.v_k st0) in *. pose (j := (List.length l - 1 - Z.to_nat n)%nat).
    destruct (nth_error l j) as [f |] eqn:Nj; [ | exfalso; apply nth_error_None in Nj; unfold j in Nj; lia ].
    pose proof (Fr j f Nj) as Ff. replace (oo + ObjWorld.O_STK + 4 * (Z.of_nat (List.length l) - 1 - Z.of_nat j)) with (oo + (468 + 4 * n)) in Ff by (unfold ObjWorld.O_STK, j; lia).
    pose proof (proj1 (forallb_forall _ _) mar_fr st0 I0) as Q. cbv beta in Q. rewrite Es, Pos.eqb_refl in Q. cbn [implb] in Q.
    pose proof (proj1 (forallb_forall _ _) Q f (nth_error_In _ _ Nj)) as Qf. destruct f as [s1 i1 |]; cbn [ObjWorld.frame_ok] in Ff.
    + destruct Ff as (b1 & S1 & L). apply Pos.eqb_eq in Qf. subst s1. eexists. split; [ exact L | split; [ discriminate | exact (Sc _ S1) ] ].
    + destruct Ff as (c & L). eexists. split; [ exact L | split; [ discriminate | exact I ] ].
Qed.
Definition NVx (m2 x : mem) : Prop := Mem.nextblock x = Mem.nextblock m2 /\ BhvStep.nvB (BhvStep.scr_b lp) m2 x /\ BhvStep.nvB (BhvStep.scr_b lp) x m2
  /\ exists st0, In st0 BhvVM.vm_tab /\ BhvVM.v_s st0 = ObjWorld.MARIOS /\ BhvStep.Vo lp pool oo x st0.
Theorem ghost_x : forall m2, SurfXf.fr RAWS m' m2 -> (exists y, Mem.load Mfloat32 m2 pool (oo + 164) = Some (Vsingle y) /\ Yok y) ->
  exists x, SurfXf.fr HOLE m2 x /\ ObjWorld.obj_w G bm x /\ NVx m2 x.
Proof using All.
  intros m2 R2 (y & Ly & Yy). destruct act_frame as (F & W & U & _). pose proof rk0 as Rk0. pose proof C as (HA & H50 & Gl & Q & E & Pt).
  destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & (g & Rg & Hg)).
  pose proof (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA) as N0. pose proof (EmaTurn.N0 lp bm bc oc0 SafeB g (proj1 Hg)) as Ng.
  assert (N1 : Ple (Genv.genv_next G) (Mem.nextblock m')) by exact (Ple_trans _ _ _ N0 (Ple_trans _ _ _ (proj1 (proj1 (proj2 (proj2 (proj2 E))))) (MarioFoot.mf_nb _ _ _ _ (MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ F))))).
  pose proof (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N1) as Vp. pose proof (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) Ng) as Vg.
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr oo))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  pose proof (PollKeep.vm_depth st0 I0) as Dp. pose (len := (8 + 4 * List.length (BhvVM.v_k st0))%nat). pose (x := splice m2 g pool (oo + 460) len).
  assert (InV : forall d, LVC st0 d -> In d MarioEnd.VMC).
  { intros d [-> | [-> | (n & Rn & ->)]]; unfold MarioEnd.VMC; [ inl | inl | ]. assert (X : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia.
    repeat (destruct X as [-> | X]; [ inl | ]). subst n. inl. }
  assert (Cv : forall q, oo + 460 <= q < oo + 460 + Z.of_nat len -> exists d, LVC st0 d /\ oo + d <= q < oo + d + 4).
  { intros q Hq. unfold len in Hq. destruct (Z_lt_le_dec q (oo + 464)); [ exists 460; split; [ left; reflexivity | lia ] | ]. destruct (Z_lt_le_dec q (oo + 468)); [ exists 464; split; [ right; left; reflexivity | lia ] | ].
    pose proof (Z.div_mod (q - oo - 468) 4 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (q - oo - 468) 4 ltac:(lia)) as MB. set (n := (q - oo - 468) / 4) in *.
    exists (468 + 4 * n). split; [ right; right; exists n; split; [ lia | reflexivity ] | lia ]. }
  assert (Lm : forall d, LVC st0 d -> Mem.load Mint32 m2 pool (oo + d) = Mem.load Mint32 m pool (oo + d)).
  { intros d Hd. pose proof (InV d Hd) as Id. assert (Rd : 460 <= d <= 496) by (unfold MarioEnd.VMC in Id; cbn [In] in Id; lia).
    rewrite (SurfXf.fr_load _ _ _ _ _ _ R2 Vp) by (intros i Hi (_ & D); cbn [size_chunk] in Hi; lia).
    apply (EmaKeep.own G bm pool k0 m m' F Rk0 Lo d Mint32). unfold MarioEnd.VMC in Id. cbn [In] in Id. unfold FfKeepCheck.own_cells.
    repeat (destruct Id as [<- | Id]; [ inl | ]). destruct Id. }
  assert (Lx : forall d v, LVC st0 d -> Mem.load Mint32 g pool (oo + d) = Some v -> Mem.load Mint32 x pool (oo + d) = Some v).
  { intros d v Hd L. pose proof Hd as Hd1. apply (spl_ld m2 g pool (oo + 460) len Mint32);
      [ destruct Hd1 as [-> | [-> | (n & Rn & ->)]]; lia | cbn [size_chunk]; unfold len; destruct Hd1 as [-> | [-> | (n & Rn & ->)]]; lia | exact L | ].
    destruct (RV st0 I0 Es0 (ex_intro _ g (conj Rg Hg)) d Hd) as (w & Lw & _). exists w. rewrite (Lm d Hd). exact Lw. }
  assert (Vx : BhvStep.Vo lp pool oo x st0).
  { destruct (proj1 (proj2 Hg)) as ((b & Sb & L1) & L2 & Fr). split; [ exists b; exact (conj Sb (Lx 460 _ (or_introl eq_refl) L1)) | split; [ exact (Lx 464 _ (or_intror (or_introl eq_refl)) L2) | ] ].
    intros n f Hnf. pose proof (proj1 (nth_error_Some (BhvVM.v_k st0) n) ltac:(rewrite Hnf; discriminate)) as D. pose proof (Fr n f Hnf) as Ff.
    assert (Hd : LVC st0 (468 + 4 * (Z.of_nat (List.length (BhvVM.v_k st0)) - 1 - Z.of_nat n))) by (right; right; eexists; split; [ | reflexivity ]; lia).
    replace (oo + ObjWorld.O_STK + 4 * (Z.of_nat (List.length (BhvVM.v_k st0)) - 1 - Z.of_nat n)) with (oo + (468 + 4 * (Z.of_nat (List.length (BhvVM.v_k st0)) - 1 - Z.of_nat n))) in Ff |- * by (unfold ObjWorld.O_STK; lia).
    destruct f; cbn [ObjWorld.frame_ok] in Ff |- *; [ destruct Ff as (b1 & S1 & L); exists b1; exact (conj S1 (Lx _ _ Hd L)) | destruct Ff as (c & L); exists c; exact (Lx _ _ Hd L) ]. }
  assert (Nx : NVx m2 x).
  { split; [ reflexivity | split; [ apply spl_nv | split; [ apply spl_nv' | exact (ex_intro _ st0 (conj I0 (conj Es0 Vx))) ] ]; intros q Hq; destruct (Cv q Hq) as (d & Hd & Bd) ].
    - destruct (vo_words g st0 I0 Es0 (proj1 (proj2 Hg)) d Hd) as (v & L & N & O). exact (word_bytes _ _ _ _ _ L N O q Bd).
    - destruct (RV st0 I0 Es0 (ex_intro _ g (conj Rg Hg)) d Hd) as (v & L & N & O). rewrite <- (Lm d Hd) in L. exact (word_bytes _ _ _ _ _ L N O q Bd). }
  assert (Rh : SurfXf.fr HOLE m2 x) by (refine (SurfXf.fr_impl _ _ _ _ _ (spl_fr m2 g pool (oo + 460) len)); intros b q _ (Eb & D); split; [ exact Eb | unfold len in D; lia ]).
  exists x. split; [ exact Rh | split; [ | exact Nx ] ].
  assert (Rx : SurfXf.fr (MarioOwn.TL pool k0) m' x).
  { apply (SurfXf.fr_trans _ _ m2); [ refine (SurfXf.fr_impl _ _ _ _ _ R2) | refine (SurfXf.fr_impl _ _ _ _ _ Rh) ]; intros b q _ (Eb & D); (split; [ exact Eb | lia ]). }
  assert (V2 : Mem.valid_block m2 pool) by exact (SurfXf.fr_valid _ _ _ _ R2 Vp).
  refine (MarioOwn.ema_ow lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m m' HA Q Rk0 E F U g x st0 Es0 Rg Hg Rx Dp _ Gl Snp W (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H50)))))))) _).
  - exact Lx.
  - exists y. split; [ | exact Yy ]. rewrite <- Ly. apply (SurfXf.fr_load _ _ _ _ _ _ Rh V2). intros i Hi (_ & D). cbn [size_chunk] in Hi. change O_POSY with 164 in Hi. lia.
Qed.

(* stage 2 *)
Theorem ema_x : exists x, SurfXf.fr HOLE m' x /\ ObjWorld.obj_w G bm x /\ NVx m' x.
Proof using All.
  apply ghost_x; [ apply SurfXf.fr_refl | ]. destruct act_frame as (F & _). pose proof rk0 as Rk0. pose proof C as (HA & _ & _ & Q & E & _).
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr oo))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB m0 HA) as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as V1.
  rewrite (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) in V1. injection V1 as <-.
  destruct (ObjWorld.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 (ObjRing.nth_in_concat _ _ _ (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))) as (_ & _ & _ & _ & T).
  destruct (proj1 (MarioRest.runs_true G pool m0 k0 _) (MarioRaw.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) as (b & o & Sb & Lc). destruct (ObjWorld.mario_y_at G pool m0 k0 b o T Sb Lc) as (f & Lf & Yf).
  exists f. split; [ | exact Yf ]. rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 Lo 164 Mfloat32 ltac:(unfold FfKeepCheck.own_cells; inl)). rewrite <- Lf. change O_POSY with 164.
  apply (SurfXf.fr_load _ _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 E)))) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA))).
  intros i Hi [X | (_ & X)]; [ pose proof (Genv.genv_vars_inj G _ _ Hp ltac:(rewrite X; exact Hcc)) as Y; discriminate Y | ].
  cbv beta in X. cbn [size_chunk] in Hi. change ObjWorld.OSZ with ObjWorld.OSZ in X. lia.
Qed.

(* stage 3: MID at m' is MarioEnd.ema_p1's *)
Definition RCW : SurfXf.reg := fun b z => b = pool /\ (160 <= z - oo < 184 \/ 196 <= z - oo < 220 \/ 244 <= z - oo < 248 \/ 276 <= z - oo < 288).
Theorem turn_x : forall le t1 le' m2 out t2 m3 vr3, MarioRaw.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m' ->
  exec_stmt function_entry2 G empty_env le m' MarioTurn.RAW t1 le' m2 out ->
  eval_funcall function_entry2 G m2 (Internal object_list_processor.f_copy_mario_state_to_object) [] t2 m3 vr3 ->
  SurfXf.fr RCW m' m3 /\ exists x, SurfXf.fr HOLE m3 x /\ ObjWorld.obj_w G bm x /\ NVx m3 x.
Proof using All.
  intros le t1 le' m2 out t2 m3 vr3 Mi X1 X2. pose proof rk0 as Rk0. pose proof C as (HA & _ & Gl & _).
  pose proof (MarioEnd.Hcm lp H12) as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0.
  destruct act_frame as (_ & _ & _ & (y & Ly & Yy)). pose proof Mi as ((rs1 & Q1) & _).
  assert (R1 : SurfXf.fr (MarioRaw.RW pool k0) m' m2) by (eapply MarioRaw.raw_fr; eassumption).
  assert (Mi2 : MarioRaw.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m2) by (eapply MarioRaw.mid_raw; eassumption).
  destruct Mi2 as ((rs2 & Q2) & _). pose proof Q2 as [Qh _ _ Qm _ Qw _ _ _ _ Qb _ _]. pose proof Q1 as [_ _ _ _ _ Qw1 _ _ _ _ _ _ _].
  pose proof Qh as ((_ & (v & V & _) & _) & _). destruct (MarioCopy.st_xz lp pool la Hp Hl m2 v V) as (b & Sb & Lx & Lz).
  change object_list_processor._gMarioStates with level_update._gMarioStates in Sb. rewrite Hbm in Sb. injection Sb as <-.
  assert (Ne : forall i j a c, Pos.eqb i j = false -> Genv.find_symbol G i = Some a -> Genv.find_symbol G j = Some c -> a <> c).
  { intros i j a c Nij A B Ec. subst c. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in Nij. discriminate Nij. }
  assert (NN : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ refine (Ne _ _ _ _ _ Hbm Hco); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hmo); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hp); reflexivity |
      split; [ refine (Ne _ _ _ _ _ Hco Hp); reflexivity | refine (Ne _ _ _ _ _ Hmo Hp); reflexivity ] ] ] ]. }
  pose proof (SlotUpd.bw_o _ _ _ _ _ Qb) as Cur.
  assert (Ly2 : Mem.load Mfloat32 m2 bm 64 = Some (Vsingle y)).
  { rewrite <- Ly. apply (SurfXf.fr_load _ _ _ _ _ _ R1 (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) (proj1 Qw1))). intros i _ (Eb & _). exact (proj1 (proj2 (proj2 NN)) Eb). }
  destruct (CopyHold.copy_run G (ClearKeep.cenv_G lp H12) Hcm0 bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia) NN m2 t2 m3 vr3 _ _ Cur Qm Lx Lz X2) as (F & _).
  split; [ apply (SurfXf.fr_trans _ _ m2); [ refine (SurfXf.fr_impl _ _ _ _ _ R1) | refine (SurfXf.fr_impl _ _ _ _ _ F) ]; intros b1 z _ (E1 & D); (split; [ exact E1 | lia ]) | ].
  apply (ghost_x m3).
  - apply (SurfXf.fr_trans _ _ m2); [ refine (SurfXf.fr_impl _ _ _ _ _ R1) | refine (SurfXf.fr_impl _ _ _ _ _ F) ]; intros b1 z _ (E1 & D); (split; [ exact E1 | lia ]).
  - exists y. split; [ | exact Yy ]. exact (CopyHold.copy_run_y G (ClearKeep.cenv_G lp H12) Hcm0 bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia) NN m2 t2 m3 vr3 _ _ _ Cur Qm Lx Ly2 Lz X2).
Qed.
End SYMS.
End ROW.
