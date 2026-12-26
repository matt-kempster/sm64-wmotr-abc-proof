(* ======================================================================= *)
(* SavePin.v -- the save file number is 1..4 (coordinator, 2026-12-26).     *)
(*   LidView.sav_ok asks it, for the read of the cannon's bit in the save    *)
(*   file; FfWorld.lvl_w pins the course number only.  Any of the four       *)
(*   files, not a fixed one.  True at the real start: LidStart.              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require save_file.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
Local Open Scope Z_scope.

Definition sav_pin (ge : genv) (m : mem) : Prop :=
  exists f, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4.
Definition sav_pin_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mint16signed save_file._gCurrSaveFileNum 0 with
  | Some (Vint f) => (1 <=? Int.signed f) && (Int.signed f <=? 4) | _ => false end.
Lemma sav_pin_b_ok : forall ge m, sav_pin_b ge m = true -> sav_pin ge m.
Proof.
  intros ge m H. unfold sav_pin_b in H. destruct (gl _ _ _ _ _) as [[| f | | | | ]|] eqn:E; try discriminate H.
  apply andb_prop in H as (A & B). apply Z.leb_le in A, B. exists f. auto.
Qed.
(* a step that leaves the cell alone keeps it *)
Lemma sav_pin_gl : forall (ge : genv) m m', (forall x, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some x -> gl ge m' Mint16signed save_file._gCurrSaveFileNum 0 = Some x) ->
  sav_pin ge m -> sav_pin ge m'.
Proof. intros ge m m' K (f & L & R). exists f. exact (conj (K _ L) R). Qed.
Lemma sav_pin_ld : forall (ge : genv) m m', (forall b, Genv.find_symbol ge save_file._gCurrSaveFileNum = Some b ->
    Mem.load Mint16signed m' b 0 = Mem.load Mint16signed m b 0) -> sav_pin ge m -> sav_pin ge m'.
Proof.
  intros ge m m' K. apply sav_pin_gl. intros x L. unfold gl in *. destruct (Genv.find_symbol ge save_file._gCurrSaveFileNum) as [b|]; [ | discriminate L ].
  rewrite CM.load_eq in *. rewrite (K b eq_refl). exact L.
Qed.
