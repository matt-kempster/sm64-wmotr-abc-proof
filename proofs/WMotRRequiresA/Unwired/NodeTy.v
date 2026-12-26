(* NodeTy (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): the clause node24.   *)
(* Every pool slot's header.gfx.node.type (bytes 0-1) is 24.  The surface     *)
(* loader's counter fact needs it: with a number there, the slot's first word *)
(* is no pointer into the surface pools (CtrBox.Half).  Checked at the real   *)
(* start and after frame 1 in NodeTyStart.                                    *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld.
From SM64.Proofs.Interp Require CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.

Definition node24 (pool : block) (m : mem) : Prop :=
  forall k, 0 <= k < NSLOT -> Mem.load Mint16signed m pool (k * OSZ) = Some (Vint (Int.repr 24)).
Definition node24_b (pool : block) (m : mem) : bool :=
  forallb (fun k => match CM.load Mint16signed m pool (k * OSZ) with Some (Vint i) => Int.eq i (Int.repr 24) | _ => false end)
    (map Z.of_nat (seq 0 240)).
Lemma node24_b_sound : forall pool m, node24_b pool m = true -> node24 pool m.
Proof.
  intros pool m H k Hk. change NSLOT with 240 in Hk.
  assert (Hin : In k (map Z.of_nat (seq 0 240))).
  { rewrite <- (Z2Nat.id k) by lia. apply in_map, in_seq. lia. }
  pose proof (proj1 (forallb_forall _ _) H k Hin) as E. cbv beta in E. rewrite CM.load_eq in E.
  destruct (Mem.load Mint16signed m pool (k * OSZ)) as [[| i | | | |]|]; try discriminate E.
  apply Int.same_if_eq in E. subst i. reflexivity.
Qed.
Lemma node24_half : forall pool m k, node24 pool m -> 0 <= k < NSLOT -> exists i, Mem.load Mint16signed m pool (k * OSZ) = Some (Vint i).
Proof. intros pool m k H Hk. eexists. exact (H k Hk). Qed.
