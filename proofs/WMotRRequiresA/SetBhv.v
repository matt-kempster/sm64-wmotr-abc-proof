(* ======================================================================= *)
(* SetBhv.v -- cur_obj_set_behavior(bhvYellowCoin), the one store a walked   *)
(* native makes in `behavior' (a coin formation's coin renames itself):      *)
(* it keeps SpawnWalk.WInv and WRel.  sbh_w is the walk's leaf.              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_helpers object_list_processor area behavior_data memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim WpKit SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA Require ObjAlloc.
From SM64.Proofs.WMotRRequiresA Require BuddyCalls BuddyNear.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
(* ---- the real body: one store ---- *)
Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_surface_load lp H12).
  Let Hoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12).
  Lemma fo_bh : fo1 (prog_comp_env OH.prog) OH._Object OH._behavior 524 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma sbh_run : forall gB pool z m yc t m' vr, Genv.find_symbol G OH._gCurrentObject = Some gB -> Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr z)) ->
    0 <= z -> z + 608 <= 4294967295 -> eval_funcall function_entry2 G m (Internal OH.f_cur_obj_set_behavior) [Vptr yc Ptrofs.zero] t m' vr ->
    Mem.store Mint32 m pool (z + 524) (Vptr yc Ptrofs.zero) = Some m'.
  Proof.
    intros gB pool z m yc t m' vr Sg Lg Z0 Z1 H. fstart OH.f_cur_obj_set_behavior.
    stp. stp. idtac. intros w m1 C. apply (BuddyNear.seg_real lp H12) in C as (-> & ->). evs. stp. stp. intros b0 S0.
    assert (b0 = gB) by congruence. subst b0. evs. ldk. evs.
    eapply (BuddyCalls.wp_asgl G empty_env Hcenv _ _ Mint32 pool (Ptrofs.repr (z + 524))).
    { intros le A. replace (Ptrofs.repr (z + 524)) with (padd (Ptrofs.repr z) 524) by (unfold padd; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); reflexivity).
      eapply BuddyCalls.lv_fld; [ apply BuddyCalls.lv_dt; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | exact fo_bh | exact Hoh ]. }
    { reflexivity. }
    evs. intros m2 S. rewrite Ptrofs.unsigned_repr in S by (change Ptrofs.max_unsigned with 4294967295; lia). unfold Post. evs. exact S.
  Qed.
End RUN.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc RenderAnim WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import SpawnWalk.
From SM64.Proofs.WMotRRequiresA Require ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Definition YC : ident := behavior_data._bhvYellowCoin.
Definition SBH : ident := OH._cur_obj_set_behavior.
Lemma yc_live : existsb (Pos.eqb YC) OW.bhv_ids = true.
Proof. vm_compute. reflexivity. Qed.
Section SB.
  Context {PK : PKeep} {SK : SKeep}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables R9 R4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WI := (WInv lp pool gB la fl gol k0 nb0 Q R9 R4).
  Notation WR := (WRel lp pool k0 nb0 Q []).
  Notation oo := (k0 * OW.OSZ).
  Lemma beh_store : forall m m' yc, WI m -> Genv.find_symbol G YC = Some yc -> Mem.store Mint32 m pool (oo + 524) (Vptr yc Ptrofs.zero) = Some m' -> WI m' /\ WR m m'.
  Proof.
    intros m m' yc H Sy St. pose proof (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) as N. pose proof (j_l _ _ _ _ _ _ _ _ _ _ _ m H) as HL.
    assert (U : forall P : block -> Z -> Prop, (forall z, oo + 524 <= z < oo + 528 -> ~ P pool z) -> Mem.unchanged_on P m m')
      by (intros P NP; apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St); cbn [size_chunk]; intros i Hi; apply NP; lia).
    assert (NG : forall g b, Genv.find_symbol G g = Some b -> Pos.eqb g POOL = false -> b <> pool) by (intros g b S E; exact (ne_g lp _ _ _ _ S Hp E)).
    assert (I' : LInv lp pool gB la fl gol k0 nb0 m').
    { apply (dvm_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' HL). apply U. intros z Hz (_ & V). apply V. right. right. split; [ reflexivity | right; right; left; exact Hz ]. }
    assert (R' : LRel0 lp pool k0 nb0 m m').
    { apply U. intros z Hz ([K | (_ & r & Ir & Hr)] & _ & _); [ exact (gk_ne lp nb0 _ _ K POOL eq_refl eq_refl Hp) | ]. change OW.OSZ with 608 in *. cbn [RSL In] in Ir.
      repeat (destruct Ir as [<- | Ir]; [ cbn [fst snd] in Hr; lia | ]). destruct Ir. }
    assert (KP : PSL pool k0 m').
    { intros b o L. apply (proj1 (j_o _ _ _ _ _ _ _ _ _ _ _ m H)). rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ St). right. cbn [size_chunk]. lia. }
    assert (KG : GFP lp m').
    { intros bpe bg S1 S2. destruct (proj2 (proj2 (j_m _ _ _ _ _ _ _ _ _ _ _ m H)) bpe bg S1 S2) as (o & L). exists o. rewrite <- L. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (NG _ _ S1 eq_refl). }
    set (RC := fun b z => b = la \/ b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * OW.OSZ + 96 <= z < j * OW.OSZ + 104).
    assert (URC : Mem.unchanged_on RC m m').
    { apply U. intros z Hz [E | (_ & j & Hj & Hr)]; [ exact (NG _ _ Hl eq_refl (eq_sym E)) | change OW.OSZ with 608 in *; lia ]. }
    assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
    { intros rs L1. refine (ObjAlloc.rings_keep pool la RC _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) URC L1).
      - intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. right. split; [ reflexivity | exists j; split; [ exact Hj | lia ] ].
      - intros i. left. reflexivity. }
    assert (KB : OW.bhv_at G pool m' k0).
    { exists YC. split; [ exact (mem_i_true _ _ yc_live) | ]. exists yc. split; [ exact Sy | ].
      exact (Mem.load_store_same _ _ _ _ _ _ St). }
    assert (KL : ListRel.LSR G k0 m m').
    { apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R')); [ intros k v Hk _ L | intros k v Hk _ _ L ];
        (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | right ]); unfold OW.O_CMD, OW.O_FLAGS; change OW.OSZ with 608 in *; cbn [size_chunk]; lia. }
    split; [ | split; [ exact R' | split ] ].
    - constructor; [ exact I' | | exact (j9_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R') | exact (opt_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KP KB) | exact (pin_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KG) | exact (nw_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R') | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c _ _ _ _ _ _ _ _ _ _ _ m H)) | apply (skp_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R'); intros j d _ Hj D; apply (Mem.load_store_other _ _ _ _ _ _ St); right; change OW.OSZ with 608 in *; cbn [size_chunk]; lia ].
      destruct (i_ls _ _ _ _ _ _ _ _ _ HL) as (rs & fs & L1 & _). intros rs' L1'. rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r _ _ _ _ _ _ _ _ _ _ _ m H rs L1).
    - apply U. intros z Hz (_ & [(j & d & Qj & Hj & D & E) | (r & [] & _)]). unfold Dq in D. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
      assert (j = k0) by lia. subst j. exact (HQ Qj).
    - exact KL.
  Qed.
  Theorem sbh_w : forall b fd, Genv.find_symbol G SBH = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem lp pool gB la fl gol k0 nb0 Q [] R9 R4 fd [AG YC] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva H.
    assert (Efd : fd = Internal OH.f_cur_obj_set_behavior) by (refine (is_fn lp H12 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity). subst fd.
    repeat match goal with Hx : Forall2 _ _ _ |- _ => inversion Hx; subst; clear Hx end.
    match goal with Hx : context [AG YC] |- _ => destruct Hx as (yc & Sy & ->) end.
    pose proof (i_co _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ m H)) as Lc.
    assert (Kr : 0 <= oo /\ oo + 608 <= 4294967295) by (change OW.OSZ with 608; change OW.NSLOT with 240 in Hk0; lia).
    pose proof (sbh_run lp H12 gB pool oo m yc t m' vres HgB Lc (proj1 Kr) (proj2 Kr) Hev) as St.
    destruct (beh_store m m' yc H Sy St) as (A & B). split; [ exact A | split; [ exact B | discriminate ] ].
  Qed.
End SB.
