(* ======================================================================= *)
(* NonTerTurn.v -- the other objects' turns: NonTerWalk.Hother_turn from      *)
(* ScriptEntry's whole update.                                               *)
(*   keep_h5     a step of OtherKeep.Hk's shape (it changes the running slot, *)
(*               slots it spawned and the evicted one) gives back all of H5: *)
(*               HH, HoldMore.more, bplace, buddy_env, lists_ok              *)
(*   other_turn  Hother_turn for every script ScriptEntry.served names       *)
(*   h5_push     the pole's push (Mario's state x, z) keeps H5 when his       *)
(*               object is neither beside the buddy nor at the entry          *)
(*   pole_turn   Hother_turn for the pole: keep_h5 from the pushed memory     *)
(*   rest_value  no script is left; nonter_all is nonter_hold with Mario's    *)
(*               turn (and the spine's two step rows) as its hypotheses       *)
(* lists_ok uses obj_w AFTER the turn (the spine's step row gives it): the   *)
(* walk says calm or a spawned script, obj_w says live.                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor behavior_script area level_update mario camera save_file surface_load behavior_data object_helpers memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight FpuValue.
From SM64.Proofs.WMotRRequiresA Require PoleNative ObjWorld SpawnOw ObjRing ObjLoop StepFree ObjCensus BhvVM RenderKeep ClearKeep FfWorld CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require LidPlace SavePin HoldMore SurfSame WallOff BuddyPlace BuddyEnv BuddyFit EnvStage EnvUnl ObjLists NonTerWalk OtherKeep MarioStill LidUpd ListRel SpawnWalk ScriptHold ScriptEntry PoleNat PoleHold CollBud.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OL := ObjLists.
Module HM := HoldMore.
Module BP := BuddyPlace.
Module BE := BuddyEnv.
Module NW := NonTerWalk.
Set Default Timeout 60.

(* ---- 0. the scripts done and left ---- *)
Definition left_of (sv l : list ident) : list ident := filter (fun id => negb (OL.mem_i id sv)) l.
Lemma left_or : forall sv l id, In id l -> In id sv \/ In id (left_of sv l).
Proof.
  intros sv l id I. destruct (OL.mem_i id sv) eqn:E; [ left; apply OL.mem_i_in; exact E | right ]. apply filter_In. split; [ exact I | ]. cbv beta. rewrite E. reflexivity.
Qed.
(* the pole's update is PoleHold's *)
Definition poles (L : nat) : list ident := if Nat.eqb L 10 then [ObjWorld.POLES] else [].
Definition rest (L : nat) : list ident := left_of (ScriptEntry.served L ++ poles L) (NW.scripts L).
Lemma rest_or : forall L id, In id (NW.scripts L) -> In id (ScriptEntry.served L ++ poles L) \/ In id (rest L).
Proof. intros L id. unfold rest. exact (left_or (ScriptEntry.served L ++ poles L) (NW.scripts L) id). Qed.
Lemma srv_in : forall (f g : ident -> bool) (n : bool) l id, In id (filter (fun x => f x && (negb n || negb (g x))) l) -> f id = true /\ (g id = true -> n = false).
Proof.
  intros f g n l id I. apply filter_In in I as (_ & I). apply andb_prop in I as (A & B). split; [ exact A | ]. intros E. rewrite E in B. destruct n; [ discriminate B | reflexivity ].
Qed.
(* over variables, every argument given: apply filter_In runs the check *)
Lemma npol_in : forall (p q : ident -> bool) l id, In id (filter (fun x => negb (p x)) (filter q l)) -> In id (filter q l) /\ p id = false.
Proof. intros p q l id I. apply filter_In in I as (I & E). split; [ exact I | apply negb_true_iff; exact E ]. Qed.
Lemma served_both : forall L id, In id (ScriptEntry.served L) -> In id (filter (fun id => ScriptHold.scr_chk id && (negb (Nat.eqb L 12) || negb (ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id)))) (NW.scripts L)) /\ ScriptHold.pol id = false.
Proof. intros L id. unfold ScriptEntry.served. exact (npol_in ScriptHold.pol (fun id => ScriptHold.scr_chk id && (negb (Nat.eqb L 12) || negb (ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id)))) (NW.scripts L) id). Qed.
Lemma served_np : forall L id, In id (ScriptEntry.served L) -> ScriptHold.pol id = false.
Proof. intros L id I. exact (proj2 (served_both L id I)). Qed.
Lemma served_in : forall L id, In id (ScriptEntry.served L) -> ScriptHold.scr_chk id = true /\ (ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id) = true -> Nat.eqb L 12 = false).
Proof. intros L id I. exact (srv_in ScriptHold.scr_chk (fun id => ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id)) (Nat.eqb L 12) (NW.scripts L) id (proj1 (served_both L id I))). Qed.
(* without this the conversion unfolds andb first and runs the check *)
Local Strategy -100 [ScriptHold.scr_chk].
Local Strategy 100 [BhvVM.vm_tab].
Lemma chk_two : forall (a : list BhvVM.vst -> ident -> bool) (b : ident -> bool) t id, a t id && b id = true -> a t id = true /\ b id = true.
Proof. intros a b t id H. exact (andb_prop _ _ H). Qed.
Lemma served_2 : forall L id, In id (ScriptEntry.served L) ->
  ScriptHold.scr_tab BhvVM.vm_tab id = true /\ ScriptHold.scr_oth id = true /\ (ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id) = true -> Nat.eqb L 12 = false).
Proof.
  intros L id I. destruct (served_in L id I) as (A & B). destruct (chk_two ScriptHold.scr_tab ScriptHold.scr_oth BhvVM.vm_tab id A) as (A1 & A2). exact (conj A1 (conj A2 B)).
Qed.

(* all 57 are done *)
Lemma rest_value : rest 10 = []
  /\ rest 6 = []
  /\ rest 8 = []
  /\ rest 12 = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Section TURN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV0 : sqrtf_value.
Hypothesis SS0 : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation H5 := (NW.H5 lp bm bc oc0 SafeB pool la).
Notation FS := (NW.FS lp bm bc oc0 SafeB pool la).
Notation SF := (HoldSame.SF lp).

(* ---- 1. the keep lemma ---- *)
(* what the keep lemma reads of the object world: true in the middle of Mario's turn too, where the slot's own VM cells
   need not be (vm_ok: his first turn pushes the stack before curBhvCommand is written) *)
Record KB (gmo : block) (m : mem) (rs : list (list Z)) : Prop := {
  kb_r : OW.rings m pool la = Some rs;
  kb_nd : NoDup (concat rs);
  kb_m : exists k, In k (nth 0%nat rs []) /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k);
  kb_s : forall k, In k (concat rs) -> exists b o, Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o);
  kb_c : OW.scr_ok G m }.
Lemma kb_of : forall fl gol gmo sdp gdi m rs fs, OW.ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> KB gmo m rs.
Proof.
  intros fl gol gmo sdp gdi m rs fs W. constructor.
  - exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W).
  - exact (NoDup_app_remove_r _ _ (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W))).
  - destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I & L & _). exists km. exact (conj I L).
  - intros k I. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W k I) as (id & b & o & _ & _ & L). exists b, o. exact L.
  - exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
Qed.
(* his cells that are read beside the view: his hitbox *)
Definition DH (d : Z) : Prop := 504 <= d < 512 \/ 140 <= d < 144.
Section KEEP.
Variables (m m' : mem) (k0 : Z) (gmo PB : block) (no so : ptrofs) (rs : list (list Z)) (L0 : nat).
Hypothesis W : KB gmo m rs.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Hypothesis Ik : In k0 (nth L0 rs []).
Hypothesis Ln : In L0 OL.nt_rings.
(* or it is Mario's own slot, whose cells the step keeps (MarioKeep) *)
Hypothesis L4 : (L0 <> 0%nat \/ LidUpd.KDg pool k0 DH m m') /\ L0 <> 4%nat /\ L0 <> 9%nat.
Hypothesis K : OtherKeep.Hk lp pool la PB no so rs k0 m m'.
Hypothesis S : OtherKeep.same_scr pool k0 m m'.
Hypothesis F : SF m m'.
Hypothesis X : ListRel.LSR G k0 m m'.
Hypothesis Vw : forall v, rd_view G m = Some v -> rd_view G m' = Some v.
Hypothesis Gx : SpawnWalk.GFP lp m'.
Hypothesis O' : OW.obj_w G bm m'.
Let Vr : OW.rings m pool la = Some rs := kb_r _ _ _ W.
Lemma ne_k0 : forall i j, i <> L0 -> In j (nth i rs []) -> j <> k0.
Proof.
  intros i j N I ->. exact (CollWalk.nodup_disj rs i L0 k0 (kb_nd _ _ _ W) N I Ik).
Qed.
Lemma nth_rr : forall i id l, (i < OW.NLIST)%nat -> ring_runs G m pool la i id = Some l -> forall j, In j l -> In j (nth i rs []).
Proof. intros i id l Hi E j I. unfold ring_runs in E. rewrite (ObjLoop.rings_nth _ _ _ _ Vr i Hi) in E. injection E as <-. exact (proj1 (proj1 (filter_In _ _ _) I)). Qed.
(* cells of the buddies' and the surface objects' slots; Mario's *)
Lemma c9 : forall i j ch d x, (i = 4 \/ i = 9)%nat -> In j (nth i rs []) -> OtherKeep.rd_c ch d = true ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof.
  intros i j ch d x Hi I D L. apply OtherKeep.rd_cE in D. refine (OtherKeep.hk9 lp pool la PB no so rs k0 m m' i j K Hi I (ne_k0 i j ltac:(lia) I) ch d x _ L). intros z Hz. unfold LidUpd.Dk. lia.
Qed.
Lemma c0 : forall j ch d x, In j (nth 0 rs []) -> 504 <= d -> d + size_chunk ch <= 512 ->
  Mem.load ch m pool (j * OW.OSZ + d) = Some x -> Mem.load ch m' pool (j * OW.OSZ + d) = Some x.
Proof.
  intros j ch d x I D1 D2 L. destruct (Z.eq_dec j k0) as [-> | N].
  - destruct L4 as ([N0 | KO] & _); [ destruct (ne_k0 0%nat k0 ltac:(lia) I eq_refl) | ]. apply (KO ch d x); [ intros z Hz; unfold DH; lia | exact L ].
  - exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' j ch d x K I N ltac:(lia) ltac:(lia) ltac:(right; right; lia) L).
Qed.
Lemma cg : forall ch id z x, OtherKeep.g_ok ch id z = true -> gl G m ch id z = Some x -> gl G m' ch id z = Some x.
Proof. intros ch id z x N H. exact (OtherKeep.hk_gl lp pool la PB no so Gl rs k0 m m' ch id z x K N H). Qed.
Lemma cgb : forall ch id b z x, OtherKeep.g_ok ch id z = true -> Genv.find_symbol G id = Some b -> Mem.load ch m b z = Some x -> Mem.load ch m' b z = Some x.
Proof. intros ch id b z x N Sb H. pose proof (cg ch id z x N) as Q. unfold gl in Q. rewrite Sb, !CM.load_eq in Q. exact (Q H). Qed.
Lemma Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o).
Proof.
  intros j Hj. apply (kb_s _ _ _ W j). destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj).
Qed.
Lemma rr : forall i id l, (i = 4 \/ i = 9)%nat -> ring_runs G m pool la i id = Some l -> ring_runs G m' pool la i id = Some l.
Proof. intros i id l Hi E. rewrite <- E. eapply OtherKeep.ringr_same; eauto using Vc. Qed.
Lemma r9k : forall k, HF.r9 pool la m k -> HF.r9 pool la m' k /\ In k (nth 9 rs []).
Proof.
  intros k (rs1 & R1 & I). rewrite Vr in R1. injection R1 as <-. destruct (OtherKeep.hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs' & R' & E9 & _).
  split; [ exists rs'; split; [ exact R' | rewrite E9; exact I ] | exact I ].
Qed.
Lemma t_S1 : HF.S1 lp pool la m -> HF.S1 lp pool la m'.
Proof.
  intros H s x O Es. destruct (HoldSame.sf_sobj lp m m' s F O) as (O0 & So). rewrite So in Es. destruct (H s x O0 Es) as [-> | (k & Hk & -> & R9 & D)]; [ left; reflexivity | right ].
  exists k. destruct (r9k k R9) as (R9' & I9). split; [ exact Hk | split; [ reflexivity | split; [ exact R9' | ] ] ]. destruct D as [(g & L & T) | (v & l & Rv & I & Q)]; [ left | right ].
  - exists g. split; [ | exact T ]. apply (c9 9%nat k); [ right; reflexivity | exact I9 | vm_compute; reflexivity | exact L ].
  - exists v, l. exact (conj (Vw v Rv) (conj I Q)).
Qed.
Lemma t_miss : forall c hd s x y z r, HM.wall_hd G m' c hd -> on_list m' hd s -> c = HM.C_STRIP \/ c = HM.C_ENTRY ->
  HM.wall_hd G m c hd /\ on_list m hd s /\ (WallOff.smiss m s x y z r -> WallOff.smiss m' s x y z r).
Proof.
  intros c hd s x y z r Wh Ol Hc. pose proof (NW.wcell_part lp m' c hd s Hc Wh Ol) as Op. destruct (NW.k_wall lp m m' F c hd s Wh Ol Op) as (W0 & O0).
  split; [ exact W0 | split; [ exact O0 | exact (NW.k_miss lp m m' F s x y z r Op) ] ].
Qed.
Lemma t_more : HM.more G m -> HM.more G m'.
Proof.
  intros (v & p1 & l1 & bk & Rv & Sp1 & Sl1 & Rb & Bt & (W1 & W2 & W3) & Hy & (bg & b & o & r & h & Sg & Lg & Lr & Br & Lh & Bh) & Hd).
  rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists v, pool, la, bk. split; [ exact (Vw v Rv) | split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 4%nat BUDS bk (or_introl eq_refl) Rb) | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ].
  - intros k I. pose proof (nth_rr 4%nat BUDS bk ltac:(unfold OW.NLIST; lia) Rb k I) as I4. destruct (Bt k I) as ((t & Lt & D) & Dn). split; [ exists t | apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Dn ] ].
    split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Lt ] | ].
    destruct D as [D | (Dt & s & Ls & D)]; [ left; exact D | right; split; [ exact Dt | exists s; split; [ | exact D ] ] ].
    apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact Ls ].
  - assert (Off : forall c at_, c = HM.C_STRIP \/ c = HM.C_ENTRY -> HM.off_at G m c at_ -> HM.off_at G m' c at_).
    { intros c at_ Hc H hd s x y z q Wh Ol A1 A2 A3 A4. destruct (t_miss c hd s x y z q Wh Ol Hc) as (W0 & O0 & T). exact (T (H hd s x y z q W0 O0 A1 A2 A3 A4)). }
    split; [ exact (Off _ _ (or_introl eq_refl) W1) | split; [ intros U N E; exact (Off _ _ (or_intror eq_refl) (W2 U N E)) | ] ].
    intros hd s x y z q Wh Ol A1 A2 A3 A4. destruct (t_miss _ hd s x y z q Wh Ol (or_introl eq_refl)) as (W0 & O0 & T). exact (T (W3 hd s x y z q W0 O0 A1 A2 A3 A4)).
  - intros T. destruct (Hy T) as (bs & y & Sb & Ly & By). exists bs, y. split; [ exact Sb | split; [ | exact By ] ].
    apply (cgb _ level_update._gMarioStates); [ vm_compute; reflexivity | exact Sb | exact Ly ].
  - destruct (kb_m _ _ _ W) as (km & I1 & Lm). rewrite Hmo in Sg. injection Sg as <-. rewrite Lm in Lg. unfold OW.slot_v in Lg. injection Lg as <- <-.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hk.
    exists gmo, pool, (Ptrofs.repr (km * OW.OSZ)), r, h. split; [ exact Hmo | split; [ apply (cgb _ OLP._gMarioObject); [ vm_compute; reflexivity | exact Hmo | exact Lm ] | ] ].
    rewrite Ptrofs.unsigned_repr in * by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia).
    split; [ apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lr ] | split; [ exact Br | split; [ | exact Bh ] ] ].
    apply (c0 km); [ exact I1 | vm_compute; discriminate | vm_compute; discriminate | exact Lh ].
  - intros D. destruct (Hd D) as (N1 & N2 & L & bs & y & Sb & Ly & By). split; [ exact N1 | split; [ exact N2 | split; [ exact L | ] ] ]. exists bs, y. split; [ exact Sb | split; [ | exact By ] ].
    apply (cgb _ level_update._gMarioStates); [ vm_compute; reflexivity | exact Sb | exact Ly ].
Qed.
Lemma t_place : BP.bplace G m -> BP.bplace G m'.
Proof.
  intros (p1 & l1 & lk & bk & Sp1 & Sl1 & R9 & R4 & A & B). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
  exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | split; [ exact (rr 9%nat _ _ (or_intror eq_refl) R9) | split; [ exact (rr 4%nat _ _ (or_introl eq_refl) R4) | split ] ] ] ].
  - intros k I. pose proof (nth_rr 9%nat _ lk ltac:(unfold OW.NLIST; lia) R9 k I) as I9. destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | ].
    apply (c9 9%nat k); [ right; reflexivity | exact I9 | vm_compute; reflexivity | exact L ].
  - intros k I. pose proof (nth_rr 4%nat _ bk ltac:(unfold OW.NLIST; lia) R4 k I) as I4.
    assert (Kf : forall d f, OtherKeep.rd_c Mfloat32 d = true -> BP.ldfl m pool (k * OW.OSZ + d) f -> BP.ldfl m' pool (k * OW.OSZ + d) f)
      by (intros d f D1 H; exact (c9 4%nat k Mfloat32 d _ (or_introl eq_refl) I4 D1 H)).
    assert (Ks : LidPlace.bstill m pool (k * OW.OSZ) -> LidPlace.bstill m' pool (k * OW.OSZ))
      by (intros (f & L & Z); exists f; split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact L ] | exact Z ]).
    destruct (B k I) as (b & w & L & D). exists b, w. split; [ apply (c9 4%nat k); [ left; reflexivity | exact I4 | vm_compute; reflexivity | exact L ] | ].
    destruct D as [(E & X1 & X2 & Xr & X3) | (E & (y & v & Y1 & Y2 & Y3) & X1 & X2 & X3 & Xr & X4)]; [ left | right ]; (split; [ exact E | ]).
    + split; [ apply Kf; [ vm_compute; reflexivity | exact X1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X2 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Xr ] | exact (Ks X3) ] ] ].
    + split; [ exists y, v; split; [ apply Kf; [ vm_compute; reflexivity | exact Y1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Y2 ] | exact Y3 ] ] | ].
      split; [ apply Kf; [ vm_compute; reflexivity | exact X1 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X2 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact X3 ] | split; [ apply Kf; [ vm_compute; reflexivity | exact Xr ] | exact (Ks X4) ] ] ] ].
Qed.
Lemma t_sav : SavePin.sav_pin G m -> SavePin.sav_pin G m'.
Proof. intros (f & L & B). exists f. split; [ apply cg; [ vm_compute; reflexivity | exact L ] | exact B ]. Qed.
(* his y: kept by the others' turns, asked of his own *)
Definition Y4 : Prop := L0 <> 0%nat \/ LidUpd.KDg pool k0 (fun d => 164 <= d < 168) m m'.
Lemma t_pins : Y4 -> (exists v, rd_view G m = Some v) -> forall c, SavePin.pins c G m -> SavePin.pins c G m'.
Proof.
  intros Y (v & V) c. pose proof (Vw v V) as V'. apply SavePin.pins_gl.
  - intros id x [-> | ->] L; (apply cg; [ vm_compute; reflexivity | exact L ]).
  - rewrite (SavePin.view_cut _ _ _ V), (SavePin.view_cut _ _ _ V'). reflexivity.
  - rewrite (SavePin.view_obj _ _ _ V), (SavePin.view_obj _ _ _ V'). reflexivity.
  - intros x L. unfold SavePin.hgt in *. apply cg; [ vm_compute; reflexivity | exact L ].
  - intros x. apply SavePin.hob_mk; [ intros y; apply cg; vm_compute; reflexivity | ].
    intros p k Sp Hk Mo L. rewrite Hp in Sp. injection Sp as <-. unfold gl in Mo. rewrite Hmo, CM.load_eq in Mo.
    destruct (kb_m _ _ _ W) as (km & I1 & Lm). rewrite Lm in Mo. apply SpawnOw.some_inj in Mo.
    pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hkm.
    assert (E : k = km) by (apply (HF.slot_inj pool); [ exact (eq_sym Mo) | exact Hk | exact Hkm ]). subst k.
    destruct (Z.eq_dec km k0) as [Ek | N].
    { subst km. destruct Y as [N0 | KO]; [ destruct (ne_k0 0%nat k0 ltac:(lia) I1 eq_refl) | ]. apply (KO Mfloat32 164); [ intros z Hz; cbn [size_chunk] in Hz; lia | exact L ]. }
    exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' km Mfloat32 164 x K I1 N ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(cbn [size_chunk]; lia) L).
  - exact (SavePin.low_vw G m m' v v V V' (fun X => X) (fun X => X)).
Qed.
Lemma t_env : BE.buddy_env G m -> BE.buddy_env G m'.
Proof.
  intros E. apply (EnvStage.env_mk lp); [ | exact (t_sav (BE.be_file _ _ E)) ]. constructor.
  - intros bp bs Sb Ss. apply (cgb _ mario._gMarioState); [ vm_compute; reflexivity | exact Sb | exact (BE.be_ptr _ _ E bp bs Sb Ss) ].
  - exact (EnvStage.sf_flr lp m m' F (BE.be_flr _ _ E)).
  - destruct (BE.be_gfx _ _ E) as (bpe & bg & o & S1 & S2 & L). destruct (Gx bpe bg S1 S2) as (o' & L'). exists bpe, bg, o'. exact (conj S1 (conj S2 L')).
  - intros b Sb. apply (cgb _ behavior_data._bhvBowserCourseRedCoinStar); [ vm_compute; reflexivity | exact Sb | exact (BE.be_rcs _ _ E b Sb) ].
Qed.
Lemma t_lists : OL.lists_ok G m -> OL.runs_in G pool m L0 k0 -> OL.lists_ok G m'.
Proof.
  intros E (id & b & o & Ic & Il & Sb & Lb). apply (ListRel.lists_nar OL.calm OW.live_bhvs ListRel.wide G m' ListRel.nar_ok).
  - intros p1 l1 rs1 k E1 E2 R1 I. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R1 in R2. injection R2 as <-. exact (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ C k I).
  - apply (ListRel.lq_back G k0 pool la Hp Hl ListRel.wide m' L0).
    + apply (proj1 X ListRel.wide _ ListRel.bset_wide). apply (ListRel.lq_of G k0 pool la Hp Hl ListRel.wide m L0).
      * exact (ListRel.lists_wide _ _ G m (incl_appl _ (incl_refl _)) E).
      * exact (kb_c _ _ _ W).
      * intros L rs1 R1 I. rewrite Vr in R1. injection R1 as <-. destruct (Nat.eq_dec L L0) as [-> | N]; [ reflexivity | destruct (ne_k0 L k0 N I eq_refl) ].
    + destruct S as (b1 & o1 & o2 & L1 & L2). rewrite Lb in L1. injection L1 as <- <-. exists id, b, o2.
      split; [ apply in_or_app; left; exact Ic | exact (conj Il (conj Sb L2)) ].
Qed.
Lemma t_mf : MarioStill.mflg G m -> MarioStill.mflg G m'.
Proof.
  destruct (kb_m _ _ _ W) as (km & I1 & Lm). pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ Vr ltac:(unfold OW.NLIST; lia) I1) as Hkm.
  intros H. destruct (H pool gmo km Hp Hmo Hkm Lm) as (f & Lf & Z0). apply (MarioStill.mf_of G m' pool gmo km Hp Hmo Hkm).
  - apply (cgb _ OLP._gMarioObject); [ vm_compute; reflexivity | exact Hmo | exact Lm ].
  - exists f. split; [ | exact Z0 ]. destruct (Z.eq_dec km k0) as [-> | N].
    + destruct L4 as ([N0 | KO] & _); [ destruct (ne_k0 0%nat k0 ltac:(lia) I1 eq_refl) | ]. apply (KO Mint32 140); [ intros z Hz; cbn [size_chunk] in Hz; unfold DH; lia | exact Lf ].
    + exact (OtherKeep.hk0 lp pool la PB no so rs k0 m m' km Mint32 140 _ K I1 N ltac:(lia) ltac:(cbn [size_chunk]; lia) ltac:(left; cbn [size_chunk]; lia) Lf).
Qed.
Lemma t_md : MarioStill.mode0 G m -> MarioStill.mode0 G m'.
Proof. intros H b Sb. exact (cgb _ level_update._sCurrPlayMode b 0 _ ltac:(vm_compute; reflexivity) Sb (H b Sb)). Qed.
(* what the detection left for Mario: his cells, the buddies' cells and the rings' members are kept *)
Lemma t_coll : OW.obj_w G bm m /\ L0 <> 0%nat -> OL.lists_ok G m' -> CollBud.coll_bud G bm m -> CollBud.coll_bud G bm m'.
Proof.
  intros (O0 & Nz) L'. destruct (proj1 (proj2 X) pool la rs Hp Hl Vr) as (rs' & R' & Kr).
  destruct O0 as (p0 & l0 & fl & gol & gmo0 & sdp & gdi & rs0 & fs & E1 & E2 & _ & _ & _ & _ & _ & W0). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W0) as R0. rewrite Vr in R0. injection R0 as <-.
  assert (Oc : forall j, CollWalk.on_coll rs j -> CollWalk.on_coll rs' j).
  { intros j (i & Ci & I). exists i. split; [ exact Ci | apply Kr; [ unfold CollWalk.coll_ring in Ci; lia | exact I ] ]. }
  refine (CollBud.bud_fw G bm m m' pool la fl gol gmo0 sdp gdi rs fs rs' Hp Hl W0 R' _ _ Oc _).
  - intros x E. refine (cgb Mint32 level_update._gMarioStates bm MARIOOBJ_OFF x _ Hbm_sym E). vm_compute. reflexivity.
  - intros km ch d x I D1 D2 E. refine (OtherKeep.hk0 lp pool la PB no so rs k0 m m' km ch d x K I (ne_k0 0%nat km ltac:(lia) I) D1 _ _ E); lia.
  - intros j Hj Oj Rn.
    destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R' in R2. injection R2 as <-.
    destruct (CollBud.bud4_of G m' pool la rs' Hp Hl R' (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C) L' j (Oc j Oj) Rn) as (l2 & bk & Sl2 & Q & I). rewrite Hl in Sl2. injection Sl2 as <-.
    unfold ring_runs in Q. rewrite (ObjLoop.rings_nth _ _ _ _ R' 4%nat ltac:(unfold OW.NLIST; lia)) in Q. injection Q as <-. apply filter_In in I as (I & _).
    destruct (OtherKeep.hk_r _ _ _ _ _ _ _ _ _ _ K) as (rs3 & R3 & _ & E4). rewrite R' in R3. injection R3 as <-. rewrite E4 in I.
    split.
    + rewrite <- Rn. symmetry. apply OtherKeep.runs_same with (lp := lp) (la := la) (PB := PB) (no := no) (so := so) (rs := rs) (k0 := k0) (i := 4%nat); [ exact Vc | exact K | exact S | left; reflexivity | exact I ].
    + intros z x Z E. refine (OtherKeep.hk9 lp pool la PB no so rs k0 m m' 4%nat j K (or_introl eq_refl) I (ne_k0 4%nat j ltac:(lia) I) Mfloat32 z x _ E).
      intros y Hy. unfold LidUpd.Dk. unfold CollBud.tcell in Z. cbn [size_chunk] in Hy. lia.
Qed.
(* a turn of another ring leaves the red coins active *)
Lemma t_red : L0 <> 6%nat /\ L0 <> 12%nat -> ListRel.red_live G m -> ListRel.red_live G m'.
Proof.
  intros (N6 & N12) H. destruct (proj1 (proj2 X) pool la rs Hp Hl Vr) as (rs' & R' & Kr).
  destruct O' as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs2 & fs1 & E1 & E2 & _ & _ & _ & _ & _ & C). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R2. rewrite R' in R2. injection R2 as <-. pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C) as (Nd & _).
  apply (ListRel.red_out G k0 pool la Hp Hl m' rs' R'); [ | exact (proj1 (proj2 (proj2 X)) (ListRel.red_in G k0 m H)) ].
  exact (CollWalk.nodup_disj rs' L0 6 k0 (NoDup_app_remove_r _ _ Nd) N6 (Kr L0 k0 N12 Ik)).
Qed.
Theorem keep_h5 : Y4 -> forall i, i = HF.Sn0 \/ i = HF.Sn1 -> (i = HF.Sn0 -> OW.obj_w G bm m /\ L0 = 10%nat) -> LidPlace.holdp G m' -> H5 i m -> H5 i m'.
Proof.
  intros Y i Hi O0 H' (((_ & St & Sv) & Hs) & B & C & D & E & Ef & Cb).
  assert (Rn : OL.runs_in G pool m L0 k0).
  { destruct E as (p1 & l1 & g1 & rs1 & E1 & E2 & _ & R1 & _ & Q). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Vr in R1. injection R1 as <-. exact (Q L0 k0 Ln Ik). }
  split; [ split; [ split; [ exact H' | split; [ exact (HoldSame.sf_stat lp m m' F St) | refine (t_pins Y _ _ Sv); destruct Hi as [-> | ->]; destruct Hs as ((v & Rv & _) & _); exists v; exact Rv ] ] | ]
    | split; [ exact (t_more B) | split; [ exact (t_place C) | split; [ exact (t_env D) | split; [ exact (t_lists E Rn) | split; [ exact (t_mf Ef) | ] ] ] ] ] ].
  2: { destruct Cb as (Md & Cb). split; [ exact (t_md Md) | ]. destruct Hi as [-> | ->]; [ destruct (O0 eq_refl) as (Ow & Lx); assert (Nz : L0 <> 0%nat) by lia; assert (Nx : L0 <> 6%nat /\ L0 <> 12%nat) by lia; exact (conj (t_coll (conj Ow Nz) (t_lists E Rn) (proj1 Cb)) (t_red Nx (proj2 Cb))) | exact I ]. }
  destruct Hi as [-> | ->]; destruct Hs as ((v & Rv & Q) & S0); (split; [ exists v; split; [ exact (Vw v Rv) | exact Q ] | exact (t_S1 S0) ]).
Qed.
End KEEP.

(* ---- 2. one whole update ---- *)
Theorem other_turn : forall i L k id m m', i = HF.Sn1 -> (L = 6 \/ L = 8 \/ L = 12)%nat -> In id (ScriptEntry.served L) ->
  FS i m -> An m' -> NW.at_turn lp pool la m L k id -> NW.cou lp m m' -> H5 i m'.
Proof.
  intros i L k id m m' Hi HL Sv (HA & H) HA' ((rs & R & Ik) & Rn & _ & Cu) (t & vr & Ev).
  destruct (served_2 L id Sv) as (C1 & C2 & Ns). pose proof (served_np L id Sv) as Npo. clear Sv.
  pose proof (NW.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB m HA) as Ph.
  pose proof (BuddyFit.phi_lvl lp bm m Ph) as Lv. pose proof Ph as (_ & _ & _ & (Hgn & _) & _).
  pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & Sf & Sgl & Smo & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (BuddyFit.pool_val lp bm bc oc0 SafeB m PB no HA (ex_intro _ bnp (conj Snp L2))) as (_ & Pv).
  unfold gl in Cu. destruct (Genv.find_symbol G behavior_script._gCurrentObject) as [bco|] eqn:Sco; [ | discriminate Cu ]. rewrite CM.load_eq in Cu.
  destruct H as (H1 & H2). pose proof (proj1 (proj1 H1)) as HH0.
  assert (Wh : exists i0, (0 < i0 < 13)%nat /\ In k (nth i0 rs []) /\ (ScriptEntry.nspb (ScriptHold.need_sp id) (ScriptHold.spk id) = true -> (i0 < 12)%nat)).
  { exists L. split; [ lia | split; [ exact Ik | ] ]. intros E. pose proof (Ns E) as Q. apply Nat.eqb_neq in Q. lia. }
  destruct (ScriptEntry.script_hold_ow lp H12 SS0 id pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k C1 C2 Npo Hp Hl Sf Sgl Smo Sco Snp L2 Pv Ssp L1 O W
    (FfWorld.lvl_w_aud _ _ Lv) (FfWorld.lvl_w_tabs _ _ Lv) Hgn Wh Rn Cu
    (FfWorld.lvl_w_cam _ _ Lv) (BE.be_pin _ _ (proj1 (proj2 (proj2 (proj2 (conj H1 H2)))))) t m' vr Ev HH0) as (H' & K & LK & _ & Vw & S & X & Gx).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id0 b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  assert (Nz : L <> 0%nat) by lia.
  refine (keep_h5 m m' k gmo PB no so rs L (kb_of _ _ _ _ _ _ _ _ W) Smo Gl Ik _ ltac:(split; [ left; lia | lia ]) K S (SurfSame.lk_sf lp PB no bnp Snp bm m O L2 m' LK) X Vw Gx (NW.an_ow lp bm bc oc0 SafeB m' HA') (or_introl Nz) i (or_intror Hi) (fun E => ltac:(rewrite Hi in E; discriminate E)) H' (conj H1 H2)).
  unfold OL.nt_rings. cbn [In]. lia.
Qed.

(* ---- 3. the pole ---- *)
(* a view with other state x, z, his object at neither place *)
Lemma mk_same : forall v x z, near (v_ox v) (v_oz v) = false -> feq (v_ox v) (-67) && feq (v_oz v) (-16) = false ->
  let w := HoldSame.mk v (v_time v) x z in
  holdv w = holdv v /\ held w = false /\ held v = false /\ talk w = false /\ entry w = false /\ entry v = false /\ HF.weq w = true /\ HF.gent w = HF.gent v /\ HF.nod0 w = HF.nod0 v /\ HF.lead w = HF.lead v.
Proof.
  intros v x z N E w. assert (H1 : held w = false) by (unfold held, w; cbn [HoldSame.mk v_ox v_oz]; rewrite N, !andb_false_r; reflexivity).
  assert (H2 : held v = false) by (unfold held; rewrite N, !andb_false_r; reflexivity).
  assert (T1 : talk w = false) by (unfold talk, w; cbn [HoldSame.mk v_ox v_oz]; rewrite N, !andb_false_r; reflexivity).
  assert (T2 : talk v = false) by (unfold talk; rewrite N, !andb_false_r; reflexivity).
  assert (E2 : entry v = false) by (unfold entry; rewrite <- andb_assoc, E, andb_false_r; reflexivity).
  assert (E1 : entry w = false) by exact E2.
  assert (LO : forall l, lid_ok w l = lid_ok v l) by (intros l; unfold lid_ok, d2; rewrite H1, H2; reflexivity).
  split; [ | split; [ exact H1 | split; [ exact H2 | split; [ exact T1 | split; [ exact E1 | split; [ exact E2 | split; [ | split ] ] ] ] ] ] ].
  - unfold holdv. rewrite T1, T2. change (v_lids w) with (v_lids v).
    assert (Q : forallb (lid_ok w) (v_lids v) = forallb (lid_ok v) (v_lids v)) by (induction (v_lids v) as [| a r IH]; [ reflexivity | cbn [forallb]; rewrite LO, IH; reflexivity ]).
    rewrite Q. reflexivity.
  - unfold HF.weq, HF.gate. rewrite E1. change (near (v_ox w) (v_oz w)) with (near (v_ox v) (v_oz v)). rewrite N. reflexivity.
  - unfold HF.gent. rewrite H1, H2. reflexivity.
  - split; reflexivity.
Qed.
Lemma h5_push : forall i m g v, i = HF.Sn0 \/ i = HF.Sn1 -> An m -> H5 i m -> PoleNative.push2 bm m g -> rd_view G m = Some v ->
  near (v_ox v) (v_oz v) = false -> feq (v_ox v) (-67) && feq (v_oz v) (-16) = false -> H5 i g.
Proof.
  intros i m g v Hi HA H P V Nn Ne. pose proof (NW.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB m HA) as Ph.
  pose proof (PoleHold.ldo bm m g P) as L.
  assert (Nid : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id level_update._gMarioStates = false -> b <> bm) by exact (PoleHold.nbm lp bm Hbm_sym).
  assert (Nl : forall ids, forallb (fun id => negb (Pos.eqb id level_update._gMarioStates)) ids = true -> forall id b, In id ids -> Genv.find_symbol G id = Some b -> b <> bm).
  { intros ids Q id b I Sb. apply (Nid id b Sb). apply negb_true_iff. exact (proj1 (forallb_forall _ _) Q id I). }
  pose proof (Nid _ _ Hp eq_refl) as Np.
  assert (S : HoldSame.SV lp pool m g).
  { constructor.
    - intros id b I Sb ch z. apply L. exact (Nl HoldSame.vids ltac:(vm_compute; reflexivity) id b I Sb).
    - intros ch z Hz. unfold gl, HoldSame.MS. rewrite Hbm_sym, !CM.load_eq. destruct P as (x & y & m1 & S1 & S2).
      assert (B : z + size_chunk ch <= 60) by (destruct Hz as [(-> & ->) | (-> & ->)]; vm_compute; discriminate).
      rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; cbn [size_chunk]; lia). apply (Mem.load_store_other _ _ _ _ _ _ S1). right; left; cbn [size_chunk]; lia.
    - apply HoldSame.sp_pd. intros ch k d _. exact (L ch pool _ Np).
    - unfold rd_cut, gl. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | reflexivity ]. rewrite !CM.load_eq, (L Mint32 bg 0 (Nid _ _ Sg eq_refl)).
      destruct (Mem.load Mint32 m bg 0) as [[| | | | | cb co]|] eqn:Lb; try reflexivity. rewrite !CM.load_eq, L; [ reflexivity | ].
      intros ->. pose proof (HoldSame.cam_dyn lp bm m Ph bg bm co Sg Lb) as Q. pose proof (Genv.genv_symb_range _ _ Hbm_sym) as R. unfold Plt, Ple in *. lia. }
  assert (F : SF m g).
  { pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & _ & _ & _ & _ & _ & _ & _ & W).
    destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Npb & _ & (bnp & Snp & L2) & _).
    apply (SurfSame.lk_sf lp PB no bnp Snp bm m O L2 g). split; [ rewrite (proj2 (PoleHold.frB bm m g P)); apply Ple_refl | split ].
    - intros id b ch z I Sb. apply L. exact (Nl SurfObj.ldr ltac:(vm_compute; reflexivity) id b I Sb).
    - intros ch z _. apply L. intros ->. pose proof (Genv.genv_symb_range _ _ Hbm_sym) as R. unfold Plt, Ple in *. lia. }
  assert (K1 : forall id b ch z, In id NW.kidn -> Genv.find_symbol G id = Some b -> Mem.load ch g b z = Mem.load ch m b z).
  { intros id b ch z I Sb. apply L. exact (Nl NW.kidn ltac:(vm_compute; reflexivity) id b I Sb). }
  assert (Kb : forall k, 0 <= k < OW.NSLOT -> CollWalk.w66 m g pool k) by (intros k _ y Ly; exists y; split; [ rewrite (L Mint32 pool _ Np); exact Ly | reflexivity ]).
  assert (Eg : gplat G g = gplat G m).
  { unfold gplat, gl. destruct (Genv.find_symbol G platform_displacement._gMarioPlatform) as [bg|] eqn:Sg; [ | reflexivity ]. rewrite !CM.load_eq. exact (L Mint32 bg 0 (Nid _ _ Sg eq_refl)). }
  destruct (HoldSame.view_t lp pool la Hp Hl m v V) as (T0 & _ & _).
  assert (Wv : exists x z, rd_view G g = Some (HoldSame.mk v (v_time v) x z)).
  { pose proof P as (x & z & m1 & S1 & S2). exists x, z. apply (HoldSame.sv_view lp bm SafeB pool la Hp Hl m g v (v_time v) x z O S V).
    - rewrite (NW.k_ts lp m g (fun b ch z Sb => L ch b z (Nid _ _ Sb eq_refl))). exact T0.
    - unfold gl, HoldSame.MS, M_PX. rewrite Hbm_sym, CM.load_eq, (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; cbn [size_chunk]; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ S1). reflexivity.
    - unfold gl, HoldSame.MS, M_PZ. rewrite Hbm_sym, CM.load_eq, (Mem.load_store_same _ _ _ _ _ _ S2). reflexivity. }
  destruct Wv as (x & z & Vg). destruct (mk_same v x z Nn Ne) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10). set (w := HoldSame.mk v (v_time v) x z) in *.
  destruct H as (A & B & C & D & E & Ef & Cb). destruct A as (Hc & Hs). pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  assert (Cg : HF.core lp (HF.thr i) g).
  { refine (HoldSame.hs_core lp pool la Hp Hl m g v w S F Hc V Vg _ eq_refl (fun U _ => conj U Q3) (HoldSame.sv_sav lp pool Hp m g S _ (SavePin.low_vw G m g v w V Vg _ (fun X => X)))).
    - rewrite Q1. exact Hv.
    - intros y Y. destruct P as (x1 & z1 & m1 & S1 & S2). unfold SavePin.hgt, gl in *. rewrite Hbm_sym, CM.load_eq in *.
      rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; vm_compute; discriminate).
      rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (right; right; vm_compute; discriminate). exact Y.
    - unfold SavePin.low_at. rewrite Q5. intros X. discriminate X. }
  assert (S1g : HF.S1 lp pool la m -> HF.S1 lp pool la g) by exact (HoldSame.hs_S1 lp pool la Hl m g v w S F V Vg eq_refl).
  split; [ split; [ exact Cg | ] | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ].
  - destruct Hi as [-> | ->]; destruct Hs as ((v1 & V1 & Q) & S1); rewrite V in V1; injection V1 as <-; (split; [ exists w; split; [ exact Vg | ] | exact (S1g S1) ]).
    + rewrite Q7, Q8, Q9, Q10. apply andb_prop in Q as (Q & R3). apply andb_prop in Q as (Q & R2). apply andb_prop in Q as (_ & R1). rewrite R1, R2, R3. reflexivity.
    + rewrite Q7, Q9, Q10. apply andb_prop in Q as (Q & R3). apply andb_prop in Q as (_ & R2). rewrite R2, R3. reflexivity.
  - refine (NW.k_more_v lp bm pool la Hp Hl m g O S F Kb (fun b ch z => K1 OLP._gMarioObject b ch z (or_introl eq_refl)) _ B).
    assert (Ky : forall b, Genv.find_symbol G level_update._gMarioStates = Some b -> Mem.load Mfloat32 g b HM.M_PY = Mem.load Mfloat32 m b HM.M_PY).
    { intros b Sb. rewrite Hbm_sym in Sb. injection Sb as <-. destruct P as (x0 & z0 & m1 & S1 & S2). unfold HM.M_PY.
      rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; cbn [size_chunk]; lia). apply (Mem.load_store_other _ _ _ _ _ _ S1). right; right; cbn [size_chunk]; lia. }
    intros v1 V1. rewrite V in V1. injection V1 as <-. exists w. split; [ exact Vg | split; [ reflexivity | split; [ reflexivity | split; [ exact (eq_trans Q5 (eq_sym Q6)) | split; [ | split; [ reflexivity | ] ] ] ] ] ].
    + intros [X | (_ & _ & X)]; [ rewrite Q4 in X | rewrite Q5 in X ]; discriminate X.
    + intros _ X. rewrite Nn in X. discriminate X.
  - exact (NW.k_place lp bm pool la Hp Hl m g O S C).
  - exact (NW.k_env lp m g F K1 D (proj1 (proj2 (proj2 Cg)))).
  - exact (NW.k_lists lp pool la Hp Hl m g S (fun b ch z => K1 OLP._gMarioObject b ch z (or_introl eq_refl)) E).
  - exact (NW.k_mf lp pool Hp m g S (fun b ch z => K1 OLP._gMarioObject b ch z (or_introl eq_refl)) Ef).
  - destruct Cb as (Md & Cb). split; [ exact (NW.k_md lp m g K1 Md) | ]. destruct Hi as [-> | ->]; [ | exact I ]. refine (conj (CollBud.bud_same G bm m g pool la Hp Hl O _ _ (fun ch k d _ _ => L ch pool _ Np) (proj1 Cb)) (NW.k_red lp pool la Hp Hl m g S (proj2 Cb))).
    + exact (NW.k_rg lp pool la Hl m g S).
    + destruct P as (x0 & z0 & m1 & S1 & S2). rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; right; vm_compute; discriminate).
      apply (Mem.load_store_other _ _ _ _ _ _ S1). right; right; vm_compute; discriminate.
Qed.
(* the view's object x, z, as loads *)
Lemma view_obj : forall m v gmo km, rd_view G m = Some v -> Genv.find_symbol G OLP._gMarioObject = Some gmo -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) -> 0 <= km < OW.NSLOT ->
  Mem.load Mfloat32 m pool (km * OW.OSZ + 160) = Some (Vsingle (v_ox v)) /\ Mem.load Mfloat32 m pool (km * OW.OSZ + 168) = Some (Vsingle (v_oz v)).
Proof.
  intros m v gmo km V Smo Lm Hk. unfold rd_view in V. rewrite Hp, Hl in V.
  destruct (rd_unl G m); [ | discriminate V ]. destruct (zu (gl G m Mint32 level_update._gMarioStates M_ACT)); [ | discriminate V ].
  destruct (zu (gl G m Mint16unsigned level_update._gMarioStates M_ST)); [ | discriminate V ].
  destruct (fs (gl G m Mfloat32 level_update._gMarioStates M_PX)); [ | discriminate V ].
  destruct (fs (gl G m Mfloat32 level_update._gMarioStates M_PZ)); [ | discriminate V ].
  unfold gl at 1 in V. rewrite Smo, CM.load_eq, Lm in V. unfold OW.slot_v in V. cbv beta iota in V.
  rewrite Ptrofs.unsigned_repr in V by (rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia). rewrite !CM.load_eq in V.
  change O_POSX with 160 in V. change O_POSZ with 168 in V.
  destruct (Mem.load Mfloat32 m pool (km * OW.OSZ + 160)) as [[| | | | f1 |]|]; try discriminate V. destruct (Mem.load Mfloat32 m pool (km * OW.OSZ + 168)) as [[| | | | f2 |]|]; try discriminate V.
  cbn [fs] in V. repeat match type of V with match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  injection V as <-. split; reflexivity.
Qed.
Theorem pole_turn : forall k m m', FS HF.Sn0 m -> An m' -> NW.at_turn lp pool la m 10 k OW.POLES -> NW.cou lp m m' -> H5 HF.Sn0 m'.
Proof.
  intros k m m' (HA & H) HA' ((rs & R & Ik) & Rn & _ & Cu) (t & vr & Ev).
  pose proof (NW.an_ow lp bm bc oc0 SafeB m HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB m HA) as Ph.
  pose proof Ph as (_ & _ & _ & (Hgn & _) & _).
  pose proof O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & Sf & Sgl & Smo & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (BuddyFit.pool_val lp bm bc oc0 SafeB m PB no HA (ex_intro _ bnp (conj Snp L2))) as (_ & Pv).
  unfold gl in Cu. destruct (Genv.find_symbol G behavior_script._gCurrentObject) as [bco|] eqn:Sco; [ | discriminate Cu ]. rewrite CM.load_eq in Cu.
  assert (Sy : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  destruct (Sy behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (Sy area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id0 b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic. pose proof (ObjLoop.ring_k _ _ _ _ 10%nat _ R ltac:(unfold OW.NLIST; lia) Ik) as Hk.
  destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lm & _). pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ R ltac:(unfold OW.NLIST; lia) I1) as Hkm.
  assert (Nk : km <> k) by (intros ->; exact (CollWalk.nodup_disj rs 0 10 k Nr ltac:(lia) I1 Ik)).
  destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3).
  assert (Vv : exists v, rd_view G m = Some v) by (destruct H as ((_ & (v & V & _) & _) & _); exists v; exact V). destruct Vv as (v & V).
  destruct (view_obj m v gmo km V Smo Lm Hkm) as (Lx & Lz).
  destruct (proj1 (proj2 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k Ic)) Rn) as (px & pz & pb & pt & pp & Ip & Lpx & _ & Lpz & _).
  assert (Bw : SlotUpd.BW lp pool bco k m).
  { constructor; [ exact (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (OW.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Cu | exact (Bh k Ic) | exact B3 ]. }
  assert (Gx0 : SpawnWalk.GFP lp m) by exact (proj2 (proj2 (BE.be_pin _ _ (proj1 (proj2 (proj2 (proj2 H))))))).
  assert (Wk : forall id bp z hd, In id FloorList.part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd -> exists l, OW.swalk PB no m OW.SFUEL hd = Some l).
  { intros id bp z hd Ip0 Sp Lh. destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) as (P9 & no9 & so9 & _ & _ & (b9 & Sb9 & Lb9) & _ & Q9).
    rewrite Snp in Sb9. injection Sb9 as <-. rewrite L2 in Lb9. injection Lb9 as <- <-. destruct (Q9 id bp z hd Ip0 Sp Lh) as (l & Hw & _). exists l. exact Hw. }
  pose proof (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) as Vm.
  pose proof (PoleHold.pole_run lp H12 pool la fl gol bco bcc bm PB no so Hp Hl Sf bpg Hb Sgl Sco Hcc Hbm_sym Gl k 0 rs Hk SV0 SS0 gmo m km (v_ox v) (v_oz v) Smo R Hgn Pv Rn Vm Bw Gx0 Wk
    I1 Nk Hkm Lm Lx Lz px pz pb pt Ip Lpx Lpz t m' vr Ev) as (g & Dg & Cg).
  (* from g on the push is over *)
  assert (HG : An g /\ H5 HF.Sn0 g /\ OW.rings g pool la = Some rs /\ OW.runs G pool g k OW.POLES = true /\ Mem.load Mint32 g bnp 0 = Some (Vptr PB no) /\ Mem.load Mint32 g bsp 0 = Some (Vptr PB so)).
  { destruct Dg as [-> | (P & By)]; [ exact (conj HA (conj H (conj R (conj Rn (conj L2 L1))))) | ]. unfold PoleNat.by_him in By. apply orb_false_iff in By as (By1 & By2).
    pose proof (PoleHold.ldo bm m g P) as Lo. pose proof (PoleHold.nbm lp bm Hbm_sym) as Nb.
    split; [ exact (@PoleNative.push2_keep lp ClearKeep.pf_off H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m g P HA) | split; [ exact (h5_push HF.Sn0 m g v (or_introl eq_refl) HA H P V By1 By2) | split; [ | split; [ | split ] ] ] ].
    - exact (PoleHold.ring_p lp pool la bm Hp Hl Hbm_sym m g P rs R).
    - rewrite <- Rn. unfold OW.runs, OW.ld32. rewrite !CM.load_eq, Lo by exact (Nb _ _ Hp eq_refl). reflexivity.
    - rewrite Lo by exact (Nb _ _ Snp eq_refl). exact L2.
    - rewrite Lo by exact (Nb _ _ Ssp eq_refl). exact L1. }
  clear Ev Dg Bw Gx0 Wk Vm Bh B3 W O Ph Lm Lx Lz Lpx Lpz H HA R Rn Cu Hgn V Pv L2 L1 Nd Nr. destruct HG as (HA & H & R & Rn & L2 & L1).
  pose proof (NW.an_ow lp bm bc oc0 SafeB g HA) as O. pose proof (NW.an_ph lp bm bc oc0 SafeB g HA) as Ph. pose proof (BuddyFit.phi_lvl lp bm g Ph) as Lv.
  pose proof O as (p1 & l1 & fl1 & gol1 & gmo1 & sdp1 & gdi1 & rs1 & fs1 & E1 & E2 & _ & _ & E5 & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Smo in E5. injection E5 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as R1. rewrite R in R1. injection R1 as <-.
  destruct (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (kn & I2 & Ln & _).
  assert (Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 g pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o)).
  { intros j Hj. destruct (OW.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ]. exists b, o. exact L. }
  assert (Vk : LidView.cam_ok lp PB no so g) by exact (LidView.cam_ok_w lp PB no so g bnp bsp (FfWorld.lvl_w_cam _ _ Lv) Snp Ssp L2 L1).
  destruct (ScriptHold.hold_end lp pool la gmo PB no so Hp Hl Smo Gl OW.POLES (proj2 PoleHold.chk_pole) k rs g R Rn bnp bm Snp L2 O Vc
    (ex_intro _ kn (conj I2 (conj (fun E => CollWalk.nodup_disj rs 0 10 k Nr ltac:(lia) (eq_ind kn (fun j => In j (nth 0 rs [])) I2 k E) Ik) Ln))) Vk m' Cg (proj1 (proj1 (proj1 H)))) as (H' & K & LK & _ & Vw & S & X & Gx).
  assert (Nz : 10%nat <> 0%nat) by lia.
  refine (keep_h5 g m' k gmo PB no so rs 10%nat (kb_of _ _ _ _ _ _ _ _ W) Smo Gl Ik _ ltac:(split; [ left; lia | lia ]) K S (SurfSame.lk_sf lp PB no bnp Snp bm g O L2 m' LK) X Vw Gx (NW.an_ow lp bm bc oc0 SafeB m' HA') (or_introl Nz) HF.Sn0 (or_introl eq_refl) (fun _ => conj O eq_refl) H' H).
  unfold OL.nt_rings. cbn [In]. lia.
Qed.

(* ---- 4. the walk ---- *)
Hypothesis Hsp_sa : NW.step_sp lp bm bc oc0 SafeB pool la OLP.f_update_objects_starting_at.
Hypothesis Hsp_ts : NW.step_sp lp bm bc oc0 SafeB pool la OLP.f_update_objects_during_time_stop.
Hypothesis Hmario_turn : forall k m m', FS HF.Sn0 m -> An m' -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' -> H5 HF.Sn1 m'.
Theorem nonter_all : OP.call_rel G (FS HF.Sn0) (FS HF.Sn1) OLP._update_non_terrain_objects.
Proof.
  refine (NW.nonter_hold lp H12 SV0 SS0 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Hp Hl Hsp_sa Hsp_ts Hmario_turn _).
  intros i L k id m m' HL H HA' T X. pose proof T as (_ & _ & Is & _). destruct (rest_or L id Is) as [Sv | Rs].
  - apply in_app_or in Sv as [Sv | Sv].
    + destruct HL as [(-> & ->) | (-> & HL)]; [ destruct ScriptEntry.served_value as (V & _); rewrite V in Sv; destruct Sv | ].
      exact (other_turn HF.Sn1 L k id m m' eq_refl HL Sv H HA' T X).
    + destruct HL as [(-> & ->) | (-> & HL)]; [ | destruct HL as [-> | [-> | ->]]; destruct Sv ].
      destruct Sv as [<- | []]. exact (pole_turn k m m' H HA' T X).
  - exfalso. destruct rest_value as (R10 & R6 & R8 & R12).
    destruct HL as [(_ & ->) | (_ & [-> | [-> | ->]])]; [ rewrite R10 in Rs | rewrite R6 in Rs | rewrite R8 in Rs | rewrite R12 in Rs ]; destruct Rs.
Qed.
End TURN.
