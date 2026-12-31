(* spine-root: GOAL-2 coverage -- the rest of the capstone's start premise under a change of the free object slots' old data (FreeResidue). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update mario interaction platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal SpawnInit.
From SM64.Proofs Require Import ActionValueFrame.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FreeResidue PlatformKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module FR := FreeResidue.

Section START.
Variable lp : Clight.program.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop) (pool : block).
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
Hypothesis Hpool : Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool.
Variables m m' : mem.
Hypothesis Off : forall b ch z, b <> pool -> Mem.load ch m' b z = Mem.load ch m b z.

Lemma ne_pool : forall id b, Genv.find_symbol (lp_ge lp) id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false -> b <> pool.
Proof.
  intros id b Hs N. eapply (Genv.global_addresses_distinct (lp_ge lp)); [ | exact Hs | exact Hpool ]. apply Pos.eqb_neq. exact N.
Qed.

Lemma knock_ne : forall gid, mem_id gid knockback_table_ids = true -> Pos.eqb gid object_list_processor._gObjectPool = false.
Proof.
  intros gid H. destruct (Pos.eqb gid object_list_processor._gObjectPool) eqn:E; [ | reflexivity ].
  apply Pos.eqb_eq in E. subst gid. vm_compute in H. discriminate H.
Qed.

(* the residue's pointers: a pointer read from the pool names a SafeB block (R7) *)
Theorem mwf_residue :
  (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
  (forall ofs b o, SafeB pool -> Mem.load Mptr m' pool ofs = Some (Vptr b o) -> SafeB b) ->
  MWF_real lp bm bc oc0 SafeB m -> MWF_real lp bm bc oc0 SafeB m'.
Proof.
  intros V P M. assert (Nbm : bm <> pool) by exact (ne_pool _ bm Hbm eq_refl).
  assert (Nbc : bc <> bm)
    by (eapply (Genv.global_addresses_distinct (lp_ge lp)); [ | exact Hbc | exact Hbm ]; apply Pos.eqb_neq; reflexivity).
  apply (MWF_real_transfer lp bm bc oc0 SafeB Nbc m m' V); [ | | | | exact M ].
  - pose proof (mwf_real_inp lp bm bc oc0 SafeB m M) as I. unfold AGates.input_a_clear in *. intros v L. rewrite (Off bm _ _ Nbm) in L. exact (I v L).
  - intros ch b ofs v H L. rewrite Off in L; [ exact L | ].
    destruct H as [(-> & _) | [-> | [H | [H | [H | [(gid & Hg & H) | H]]]]]];
      [ exact Nbm | exact (ne_pool _ _ Hbc eq_refl) | exact (ne_pool _ _ H eq_refl) .. | exact (ne_pool _ _ H (knock_ne gid Hg)) | exact (ne_pool _ _ H eq_refl) ].
  - intros b ofs b' o' Sb L. destruct (eq_block b pool) as [-> | N]; [ exact (P _ _ _ Sb L) | ].
    cbn [Mem.loadv] in L. rewrite (Off b _ _ N) in L. exact (mwf_real_chase_step lp bm bc oc0 SafeB m b ofs b' o' M Sb L).
  - apply (mwf_real_aud_keep lp bm bc oc0 SafeB m m' M). intros ch b z (g & Hg & Hs) _. apply Off. apply (ne_pool g b Hs).
    destruct (Pos.eqb g object_list_processor._gObjectPool) eqn:E; [ | reflexivity ]. apply Pos.eqb_eq in E. subst g.
    assert (X : existsb (Pos.eqb object_list_processor._gObjectPool) maud_ids = true)
      by (apply existsb_exists; eexists; split; [ exact Hg | apply Pos.eqb_refl ]).
    vm_compute in X. discriminate X.
Qed.

(* gMarioPlatform is NULL at a real entry (spawn_objects_from_info, US: clear_mario_platform), or names a listed slot *)
Theorem plat_residue : forall rs, FR.residue pool rs m m' ->
  (forall bp k, Genv.find_symbol (lp_ge lp) platform_displacement._gMarioPlatform = Some bp -> 0 <= k < OW.NSLOT ->
     Mem.load Mint32 m bp 0 = Some (OW.slot_v pool k) -> In k (concat rs)) ->
  PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m'.
Proof.
  intros rs R Q H bp v Hs L. rewrite (Off bp _ _ (ne_pool _ bp Hs eq_refl)) in L.
  destruct (H bp v Hs L) as [Z | (pb & po & -> & Hpb & Hk & X)]; [ left; exact Z | right ].
  exists pb, po. split; [ reflexivity | split; [ exact Hpb | split; [ | exact X ] ] ].
  assert (pb = pool) as -> by (rewrite Hpool in Hpb; injection Hpb as <-; reflexivity).
  destruct X as (j & Hj & Ej). change 240 with OW.NSLOT in Hj. change 608 with OW.OSZ in Ej.
  assert (Ep : po = Ptrofs.repr (j * OW.OSZ)) by (rewrite <- Ej, Ptrofs.repr_unsigned; reflexivity).
  assert (Hl : In j (concat rs)) by (apply (Q bp j Hs Hj); rewrite L; f_equal; unfold OW.slot_v; rewrite Ep; reflexivity).
  intros k Hin. rewrite <- (Hk k Hin). cbn [Mem.loadv].
  assert (B : 136 + 4 * k = 276 \/ 136 + 4 * k = 280 \/ 136 + 4 * k = 284) by (cbn [In] in Hin; lia).
  assert (Bj : 0 <= j * OW.OSZ + (136 + 4 * k) <= Ptrofs.max_unsigned)
    by (change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (E : Ptrofs.unsigned (Ptrofs.add po (Ptrofs.repr (136 + 4 * k))) = j * OW.OSZ + (136 + 4 * k)).
  { unfold Ptrofs.add. rewrite Ej, (Ptrofs.unsigned_repr (136 + 4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
    apply Ptrofs.unsigned_repr. exact Bj. }
  rewrite E. apply (FR.re_list _ _ _ _ R j Hl); cbn [size_chunk]; unfold OW.OSZ; lia.
Qed.
End START.
