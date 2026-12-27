(* ======================================================================= *)
(* EmaBits.v -- the statements of execute_mario_action that are not one of    *)
(* its f(gMarioState) calls keep STAY:                                       *)
(*   obj_store    one store into his object, off its x y z                   *)
(*   stay_flags   the gfx flags store                                       *)
(*   stay_status  his own oInteractStatus := 0                              *)
(*   stay_guard   a dead floor-type guard (the two wind blocks)              *)
(*   stay_pism    play_infinite_stairs_music                                *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require sound_init interaction mario math_util camera mario_actions_moving object_list_processor level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AirSplit AutoSplit ProRows BodyFrame.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep LsContract CapAudio HitboxFrame HoleX AudioInv MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import NaSplit.
From SM64.Proofs.WMotRRequiresA Require UmiFoot UmiSplit UmiRow GeoCalls SfRow RenderAnim.
From SM64.Proofs Require Import MarioModel.AudioBodies MarioModel.LinkedTwelve.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Section EB.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Variable MWF : mem -> Prop.
  Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
  Notation ge := (lp_ge lp).
  Let LO_mario := linked12_LO_mario lp H12.
  Notation xs := (exec_stmt function_entry2 ge empty_env).
  Ltac ffw_open Hw :=
    let Hf := fresh "Hf" in let Haw := fresh "Haw" in
    pose proof Hw as (_ & _ & _ & _ & Hf & _ & Haw & _);
    pose proof Hf as (Hgn & EX & _);
    ffw_unpack EX;
    pose proof Haw as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & _);
    pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & Hbm0).
  (* a named global is not a stay_ids one *)
  Ltac sid := let E := fresh in intros ->;
    match goal with I : In ?id stay_ids, S : Genv.find_symbol _ ?id = Some ?b |- _ =>
      unfold stay_ids in I; cbn [In] in I;
      match goal with S2 : Genv.find_symbol _ ?id2 = Some b |- _ => lazymatch id2 with id => fail | _ =>
        pose proof (Genv.genv_vars_inj _ _ _ S S2) as E; destruct I as [I | [I | []]]; rewrite E in I; vm_compute in I; discriminate I end end end.
  (* Mario's object is in the pool: its block is no other named global's *)
  Ltac pne := let E := fresh in let X := fresh in intros X;
    match goal with S1 : Genv.find_symbol _ object_list_processor._gObjectPool = Some ?b, S2 : Genv.find_symbol _ ?id2 = Some ?b2 |- _ =>
      lazymatch type of X with b = b2 => idtac | b2 = b => symmetry in X end;
      rewrite <- X in S2; pose proof (Genv.genv_vars_inj _ _ _ S1 S2) as E; vm_compute in E; discriminate E end.


  Lemma obj_store : forall m m' ch pool mo d v, fworld lp bm m -> Mem.load Mint32 m bm 136 = Some (Vptr pool mo) ->
    Mem.store ch m pool (u mo + d) v = Some m' -> 0 <= d -> d + size_chunk ch <= 160 \/ 172 <= d /\ d + size_chunk ch <= 608 -> STAY ge bm m m'.
  Proof.
    intros m m' ch pool mo d v Hw Lp St D0 Dr. ffw_open Hw.
    change FFW_OBJ with 136 in Lo. rewrite Lp in Lo. injection Lo as <- <-.
    split.
    - intros z c I. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence.
    - intros id b c z I S. apply (Mem.load_store_other _ _ _ _ _ _ St). left. intros E. symmetry in E. revert E. sid.
    - intros p o e L E. rewrite Lp in L. injection L as <- <-. apply (Mem.load_store_other _ _ _ _ _ _ St). right. cbn [size_chunk]. lia.
    - intros p o k L R N. rewrite Lp in L. injection L as <- <-. unfold MarioFoot.apart_mo in N.
      apply (Mem.load_store_other _ _ _ _ _ _ St). right. pose proof (size_chunk_pos ch). cbn [size_chunk]. lia.
  Qed.
  Lemma obj_small : forall m pool mo, fworld lp bm m -> Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> u mo + 600 <= Ptrofs.max_unsigned.
  Proof.
    intros m pool mo (_ & _ & Hmob & _) L. destruct (Hmob pool mo L) as (Hmod & _ & _). unfold OBJ_SIZE in Hmod. unfold Ptrofs.max_unsigned. lia.
  Qed.

  Lemma stay_flags : forall le m t le' m' out, MWF m -> fworld lp bm m -> xs le m blk_flags_t t le' m' out -> STAY ge bm m m'.
  Proof.
    intros le m t le' m' out HM Hw Hx.
    destruct (blk_flags_eff lp LO_mario bm MWF Hgms le m t le' m' out HM Hx) as (mb & mo & vv & _ & _ & _ & Hmo & Hst & _).
    change MARIOOBJ_OFF with 136 in Hmo. pose proof (obj_small m mb mo Hw Hmo) as Sm.
    unfold Ptrofs.add in Hst. change (u (Ptrofs.repr 2)) with 2 in Hst.
    rewrite Ptrofs.unsigned_repr in Hst by (pose proof (Ptrofs.unsigned_range mo); lia).
    refine (obj_store m m' _ mb mo 2 _ Hw Hmo Hst _ _); cbn [size_chunk]; lia.
  Qed.
  Lemma stay_status : forall le m t le' m' out, MWF m -> fworld lp bm m -> xs le m blk_status_t t le' m' out -> STAY ge bm m m'.
  Proof.
    intros le m t le' m' out HM Hw Hx.
    destruct (blk_status_eff lp LO_mario bm MWF Hgms le m t le' m' out HM Hx) as (mb & mo & _ & _ & _ & Hmo & Hst & _).
    change MARIOOBJ_OFF with 136 in Hmo. pose proof (obj_small m mb mo Hw Hmo) as Sm.
    rewrite Ptrofs.add_assoc in Hst.
    change (Ptrofs.add (Ptrofs.repr 136) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43)))) with (Ptrofs.repr 308) in Hst.
    unfold Ptrofs.add in Hst. change (u (Ptrofs.repr 308)) with 308 in Hst.
    rewrite Ptrofs.unsigned_repr in Hst by (pose proof (Ptrofs.unsigned_range mo); lia).
    refine (obj_store m m' _ mb mo 308 _ Hw Hmo Hst _ _); cbn [size_chunk]; lia.
  Qed.
  Lemma stay_guard : forall s le m t le' m' out, dead_guard s = true -> MWF m -> fworld lp bm m -> xs le m s t le' m' out -> STAY ge bm m m'.
  Proof.
    intros s le m t le' m' out D HM Hw Hx. destruct (dead_guard_spec s D) as (t1 & t2 & t3 & n & s1 & -> & Hn).
    rewrite (guard_mem lp LO_mario bm MWF Hgms t1 t2 t3 n s1 le m t le' m' out HM (proj1 (proj2 Hw)) Hn Hx). apply STAY_refl.
  Qed.
  Lemma stay_pism : forall m vargs t m' vr, fworld lp bm m ->
    eval_funcall function_entry2 ge m (Internal sound_init.f_play_infinite_stairs_music) vargs t m' vr -> STAY ge bm m m'.
  Proof.
    intros m vargs t m' vr (_ & _ & _ & _ & _ & _ & _ & Hl) Hev. rewrite (ProRows.pism_mem lp m vargs t m' vr Hl Hev). apply STAY_refl.
  Qed.
End EB.
