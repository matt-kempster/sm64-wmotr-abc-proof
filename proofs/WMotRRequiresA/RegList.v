(* ====================================================================== *)
(* RegList: the walks' region lists (FloorExec.wargs), spelled out on the *)
(* real link.  The only region inside the main pool's block is the        *)
(* animation buffer (and, for the pole walks, the DMA table): each struct  *)
(* size is another number (RegRange.pooled), computed on the link.         *)
(* ====================================================================== *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST Integers Values Clight.
From SM64.Generated Require mario camera.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FloorExec AirRun AirXc WallExec SmaXc AnimData FfRun.
Import ListNotations.

Lemma own_blk12 : match ge12 with
  | Some g => negb (pooled (szs g mario._MarioState)) && negb (pooled (szs g mario._Object))
              && negb (pooled (szs g mario._DmaHandlerList)) && negb (pooled (szs g camera._LakituState))
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Section RL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).

Lemma own_blk : pooled (szs G mario._MarioState) = false /\ pooled (szs G mario._Object) = false
  /\ pooled (szs G mario._DmaHandlerList) = false /\ pooled (szs G camera._LakituState) = false.
Proof.
  pose proof own_blk12 as L. rewrite (ge12_ok lp H12) in L.
  repeat rewrite andb_true_iff in L. rewrite !negb_true_iff in L.
  destruct L as (((A & B) & C) & D). exact (conj A (conj B (conj C D))).
Qed.

Definition rlF : list sval :=
  [Sptr RM Ptrofs.zero; Sptr RO Ptrofs.zero; Sptr RFI Ptrofs.zero; Sptr RMISS Ptrofs.zero;
   Sptr RCALLS Ptrofs.zero; Sptr RLD Ptrofs.zero; Sptr RBUF Ptrofs.zero; Sconst (Vint (Int.repr BUFSZ));
   Sptr RIOM Ptrofs.zero; Sptr RMQ Ptrofs.zero; Sptr RRM Ptrofs.zero; Sptr RLK Ptrofs.zero;
   Sptr RPC Ptrofs.zero; Sptr RSR Ptrofs.zero; Sptr RSRC Ptrofs.zero; Sptr RSMS Ptrofs.zero;
   Sptr RBS Ptrofs.zero; Sptr RFA Ptrofs.zero].

Lemma wargs_R0F : wargs (R0F G) = rlF.
Proof.
  destruct own_blk as (A & B & C & D). unfold wargs, R0F. cbn [flat_map fst snd].
  rewrite A, B, C, D. reflexivity.
Qed.

Lemma wargs_app : forall R R', wargs (R ++ R') = wargs R ++ wargs R'.
Proof. intros R R'. unfold wargs. apply flat_map_app. Qed.

(* one more object region (the pole and cannon walks' RU) *)
Lemma wargs_obj : forall r, wargs [(r, szs G mario._Object)] = [Sptr r Ptrofs.zero].
Proof. intros r. destruct own_blk as (_ & B & _). unfold wargs. cbn [flat_map fst snd]. rewrite B. reflexivity. Qed.
End RL.
