(* ======================================================================= *)
(* LidEntry.v -- a live cannon lid's whole update keeps clause H, with its   *)
(* entry facts read off the object world (ow_core), as BoxEntry for a box.   *)
(*   lid_hold_ow  holdp after; the view is LidStep.put of the new lid, upd1; *)
(*                the other slots (Hk); the lists after (SXa: lst, SM)       *)
(*   what stays asked: aud_w, TABS (through LD0), the camera (cam_w), the    *)
(*   save file and course numbers (LidView.sav_ok), the lists (LD0)          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From compcert Require Linking.
From SM64.Generated Require object_helpers camera behavior_script object_list_processor surface_load area.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require FfWorld LsContract ObjLoop FpuFloor FpuValue TabDef SurfObj CollWalk CtrBox CtrClosed CtrObj AudioInv.
From SM64.Proofs.WMotRRequiresA.Unwired Require SpawnWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidView.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd OtherKeep SurfMore.
Import ListNotations.
Local Open Scope Z_scope.

Section ENTRY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Theorem lid_hold_ow : forall pool la fl gol gmo sdp gdi bm bco m rs fs k v l PB no so bnp bsp bna bsa bdp,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
  Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna -> Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa ->
  Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp ->
  Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  In k (nth 9 rs []) -> runs G pool m k LIDS = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  sav_ok lp m -> LidUpd.LD0 lp PB no so bnp bsp bna bsa bdp m ->
  rd_view G m = Some v -> holdv v = true -> rd_lid m pool k = Some l -> live l = true ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ runs G pool m' k LIDS = true
  /\ (OtherKeep.same_scr pool k m m' /\ LidUpd.KX G pool k m m')
  /\ LidUpd.SXa lp pool PB no so bnp bsp bna bsa bdp k m m'
  /\ exists l', rd_lid m' pool k = Some l' /\ rd_view G m' = Some (put v l') /\ upd1 (v_unl v) l l' /\ holdv (put v l') = true /\ (SpawnWalk.GFP lp m -> SpawnWalk.GFP lp m').
Proof.
  intros pool la fl gol gmo sdp gdi bm bco m rs fs k v l PB no so bnp bsp bna bsa bdp Hp Hl Hf Hgl Hmo Hco Snp Ssp Sna Ssa Sdp L2 L1 W Au N Ik Rk Lc Cam Sv LD Rv Hh Rl Lv.
  assert (S : forall q g w, Linking.linkorder q lp -> (prog_defmap q) ! g = Some w -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g w Lo D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g w Lo D)).
  pose proof (ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  pose proof (ring_rng pool la m rs 9 k Vr ltac:(unfold NLIST; lia) Ik) as Hk0.
  destruct (S behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  destruct (ow_ter _ _ _ _ _ _ _ _ _ _ _ _ W) as (_ & _ & _ & Co & _ & Mh). pose proof Mh as (BL & SBL & _).
  assert (Gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N)).
  assert (Pv : Mem.valid_block m PB) by (destruct LD as (_ & lo & n & a & _ & _ & _ & B & _); exact (SurfObj.l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  pose proof (ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) as SO.
  assert (Ro : Ptrofs.unsigned (Ptrofs.repr (k * OSZ)) = k * OSZ).
  { apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. unfold OSZ, NSLOT in *. lia. }
  destruct (CtrClosed.cl_of G pool m bdp (Ptrofs.repr (k * OSZ)) SO Sdp) as (P' & no' & so' & HPg & _ & (b1 & S1 & C1) & (b2 & S2 & C2) & CLx).
  { intros b o L. rewrite Ro in L. exact (CtrBox.half_np _ _ _ _ _ (ow_n24 _ _ _ _ _ _ _ _ _ _ _ _ W k Hk0) L b o eq_refl). }
  rewrite Ssp in S1. injection S1 as <-. rewrite Snp in S2. injection S2 as <-. rewrite L1 in C1. rewrite L2 in C2. injection C1 as <- <-. injection C2 as <-.
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q HPg)). }
  destruct (ow_ctr _ _ _ _ _ _ _ _ _ _ _ _ W) as (a & (b3 & S3 & La) & _). rewrite Ssa in S3. injection S3 as <-.
  assert (Kk : LidUpd.Kc0 pool bco PB no so bnp bsp bsa bdp k m).
  { eexists. exists (Int.signed a). constructor; [ exact CLx | exact L2 | exact L1 | rewrite Int.repr_signed; exact La | exact Lc | exact Pv | exact (Gv _ _ Sdp) | exact (Gv _ _ Hp) ]. }
  destruct (ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3). pose proof (Bh k Ic) as Bhk.
  pose proof (ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) as Vk. pose proof (ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) as Ct.
  assert (M0 : l_off l = 32 -> Mem.load Mint32 m pool (k * OSZ + 536) = Some (Vptr BL (Ptrofs.repr 0))).
  { intros E. pose proof Rk as Rk'. unfold runs in Rk'. destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | |b w]|] eqn:Lk; try discriminate Rk'.
    apply sym_is_sound in Rk'. pose proof Rl as Rl'. unfold rd_lid in Rl'. cbv zeta in Rl'. rewrite Lk in Rl'.
    assert (Ew : Ptrofs.unsigned w = 32).
    { repeat match type of Rl' with context [zs ?x] => destruct (zs x); cbn in Rl'; [ | discriminate Rl' ] end. injection Rl' as <-. exact E. }
    unfold ld32 in Lk. rewrite ObjWorld.CM.load_eq in Lk.
    destruct (proj2 (Co k Ic) b w Rk' Lk ltac:(unfold COLL_OFF; lia)) as (mb & Sm & Lm). rewrite SBL in Sm. injection Sm as <-. exact Lm. }
  assert (V0 : vst lp pool la gmo PB no so m rs k).
  { constructor; [ exact Vr | exact Nr | exact Ik | exact Rk | | | ].
    - intros j Hj. destruct (ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ].
      exists b, o. exact L.
    - destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. exact (conj I1 L).
    - exact (cam_ok_w lp PB no so m bnp bsp Cam Snp Ssp L2 L1). }
  assert (E0 : est lp pool la fl gol m rs fs).
  { constructor; [ exact (ow_free _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Nd | exact (ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W)
      | exact (ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | intros _; exact (proj1 (AudioInv.aud_w_eq _ _) Au) | exact N ]. }
  intros t m' vr Ev HP.
  assert (H9 : exists x y z, LidUpd.E9 lp pool PB no so bnp bsp bna bsa bdp k m l x y z) by (eapply LidUpd.lid_e9; eassumption).
  assert (X : LidPlace.holdp G m') by (eapply LidUpd.upd_hold; eassumption).
  assert (Y : LidUpd.SXa lp pool PB no so bnp bsp bna bsa bdp k m m') by (eapply LidUpd.upd_sx; eassumption).
  assert (Z : LidUpd.rk lp pool la PB no so k m rs m' /\ runs G pool m' k LIDS = true) by (eapply LidUpd.upd_rk; eassumption).
  destruct Z as (((k1 & K & Nk) & R & XK) & Rn).
  assert (SS : OtherKeep.same_scr pool k m m').
  { assert (Q : forall mm, runs G pool mm k LIDS = true -> exists b o, Genv.find_symbol G LIDS = Some b /\ Mem.load Mint32 mm pool (k * OSZ + O_CMD) = Some (Vptr b o)).
    { intros mm E. unfold runs in E. destruct (ld32 mm pool (k * OSZ + O_CMD)) as [[| | | | |b o]|] eqn:Lk; try discriminate E.
      exists b, o. split; [ exact (sym_is_sound _ _ _ E) | ]. unfold ld32 in Lk. rewrite ObjWorld.CM.load_eq in Lk. exact Lk. }
    destruct (Q m Rk) as (b & o & Sb & Lb). destruct (Q m' Rn) as (b' & o' & Sb' & Lb'). rewrite Sb in Sb'. injection Sb' as <-. exists b, o, o'. exact (conj Lb Lb'). }
  split; [ exact X | split; [ | split; [ exact Rn | split; [ exact (conj SS XK) | split; [ exact Y | ] ] ] ] ].
  2:{ assert (U : exists l', rd_lid m' pool k = Some l' /\ rd_view G m' = Some (put v l') /\ upd1 (v_unl v) l l' /\ holdv (put v l') = true) by (eapply LidUpd.upd_run; eassumption).
    destruct U as (l' & U1 & U2 & U3 & U4). exists l'. split; [ exact U1 | split; [ exact U2 | split; [ exact U3 | split; [ exact U4 | ] ] ] ].
    intros Gx bpe bg S1 S2. destruct (Gx bpe bg S1 S2) as (o & Lx). exists o.
    refine (K _ _ _ _ _ Lx). intros i _. right. split; [ apply (UnloadObj.gblk_not G LidView.NBL _ bpe S1); vm_compute; reflexivity | intros (E & _); exact (Gl _ _ S1 E) ]. }
  eapply OtherKeep.hk_kp; eassumption.
Qed.
End ENTRY.
