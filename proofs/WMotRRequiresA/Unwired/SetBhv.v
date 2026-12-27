(* ======================================================================= *)
(* SetBhv.v -- cur_obj_set_behavior(bhvYellowCoin), the one store a walked   *)
(* native makes in `behavior' (a coin formation's coin renames itself):      *)
(* it keeps SpawnWalk.WInv and WRel.  sbh_w is the walk's leaf.              *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_helpers object_list_processor area behavior_data memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc RenderAnim WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import LinkWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
Definition YC : ident := behavior_data._bhvYellowCoin.
Definition SBH : ident := OH._cur_obj_set_behavior.
Lemma yc_live : existsb (Pos.eqb YC) OW.bhv_ids = true.
Proof. vm_compute. reflexivity. Qed.
Section SB.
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
    { apply (dvm_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' HL). apply U. intros z Hz (_ & V). apply V. right. right. split; [ reflexivity | right; right; exact Hz ]. }
    assert (R' : LRel lp pool k0 nb0 m m').
    { apply U. intros z Hz [(_ & K) | (_ & r & Ir & Hr)]; [ exact (K POOL eq_refl Hp) | ]. change OW.OSZ with 608 in *. cbn [RSL In] in Ir.
      repeat (destruct Ir as [<- | Ir]; [ cbn [fst snd] in Hr; lia | ]). destruct Ir. }
    set (RC := fun b z => b = la \/ b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * OW.OSZ + 96 <= z < j * OW.OSZ + 104).
    assert (URC : Mem.unchanged_on RC m m').
    { apply U. intros z Hz [E | (_ & j & Hj & Hr)]; [ exact (NG _ _ Hl eq_refl (eq_sym E)) | change OW.OSZ with 608 in *; lia ]. }
    assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
    { intros rs L1. refine (ObjAlloc.rings_keep pool la RC _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) URC L1).
      - intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. right. split; [ reflexivity | exists j; split; [ exact Hj | lia ] ].
      - intros i. left. reflexivity. }
    assert (KB : OW.bhv_at G pool m' k0).
    { exists YC. split; [ exact (mem_i_true _ _ yc_live) | ]. exists yc. split; [ exact Sy | ].
      try rewrite CM.load_eq. exact (Mem.load_store_same _ _ _ _ _ _ St). }
    split; [ | split; [ exact R' | split ] ].
    - constructor; [ exact I' | | exact (j9_keep lp pool gB la fl gol k0 nb0 Hnb0 Q R9 R4 m m' H R') | exact (opt_keep lp pool gB la fl gol Hp k0 nb0 Hnb0 Q R9 R4 m m' H R' KB) ].
      destruct (i_ls _ _ _ _ _ _ _ _ _ HL) as (rs & fs & L1 & _). intros rs' L1'. rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r _ _ _ _ _ _ _ _ _ _ _ m H rs L1).
    - apply U. intros z Hz (_ & [(j & d & Qj & Hj & D & E) | (r & [] & _)]). unfold Dq in D. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
      assert (j = k0) by lia. subst j. exact (HQ Qj).
    - apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob lp pool gB la fl gol k0 nb0 Hnb0 Q R9 R4 m m' H R')). intros k v Hk _ L.
      rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | right ]. unfold OW.O_CMD. change OW.OSZ with 608 in *. cbn [size_chunk]. lia.
  Qed.
  Theorem sbh_w : forall b fd, Genv.find_symbol G SBH = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem lp pool gB la fl gol k0 nb0 Q [] R9 R4 fd [AG YC] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva H.
    assert (Efd : fd = Internal OH.f_cur_obj_set_behavior) by (refine (is_fn lp H12 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity). subst fd.
    repeat match goal with Hx : Forall2 _ _ _ |- _ => inversion Hx; subst; clear Hx end.
    match goal with Hx : akw _ _ _ _ _ _ _ _ |- _ => destruct Hx as (yc & Sy & ->) end.
    pose proof (i_co _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ m H)) as Lc.
    enough (St : exists m1, Mem.store Mint32 m pool (oo + 524) (Vptr yc Ptrofs.zero) = Some m1 /\ m' = m1).
    { destruct St as (m1 & St & ->). destruct (beh_store m m1 yc H Sy St) as (A & B). split; [ exact A | split; [ exact B | discriminate ] ]. }
    fail.
  Abort.
End SB.
