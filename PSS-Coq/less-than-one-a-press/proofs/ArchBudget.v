(** Arch motion arithmetic in hundredths of speed and thousandths
    of direction. Compute the small finite sums in the VM. *)
From Coq Require Import List ZArith Bool Lia.
From PSS.Proofs Require Import ArchBins.
Import ListNotations.
Module ArchBudget.
Include ArchBins.
Local Open Scope Z_scope.
(** Units of 1/100000 for the sum of X and Z displacement.
    A credit of 14.15 per update covers freefall drift even if there is
    no actual freefall drift until later. *)
Definition debit v q n :=
 let g:=curve (Z.min q n) in
 Z.min 0 g * Z.max 0 (100*v-286*n) + Z.max 0 g * (27400+16*n) + 1415000.
Fixpoint running v q n :=
 match n with
 | O => 0 | S k => running v q k + debit v q (Z.of_nat n)
 end.
Definition total v q n := running v q (Z.to_nat n).
Lemma step v q n : 0<=n ->
 total v q (n+1)=total v q n + debit v q (n+1).
Proof.
 intro N. unfold total. replace (n+1) with (Z.succ n) by lia.
 rewrite Z2Nat.inj_succ by lia. cbn [running]. rewrite Nat2Z.inj_succ,Z2Nat.id by lia. reflexivity.
Qed.
Definition band_on (f:nat -> Z) top := forallb (fun k => f k <=? top) (seq 20 54).
Definition band v q := band_on (fun k => total v q (Z.of_nat k)).
Definition menus :=
 band 160 30 (-241323250)=true /\ band 180 31 (-282475620)=true /\
 band 200 32 (-253874100)=true /\ band 230 33 (-253817508)=true /\
 band 260 34 (-255687948)=true.
Lemma grid : menus. Proof. vm_compute. repeat split. Qed.
(** Keep the list abstract in the selection lemma so the kernel
    never expands the entire range at a symbolic starting speed. *)
Lemma select_limit (f:nat -> Z) top n :
 band_on f top=true -> 20<=n<=73 -> f (Z.to_nat n)<=top.
Proof.
 intros H N. unfold band_on in H. rewrite forallb_forall in H. apply Z.leb_le.
 apply H. apply in_seq. lia.
Qed.
Local Opaque band_on total.
Lemma inside v q top n : band v q top=true -> 20<=n<=73 -> total v q n<=top.
Proof.
 unfold band. intros H N. pose proof (select_limit _ _ _ H N) as S. cbv beta in S.
 rewrite Z2Nat.id in S by lia. exact S.
Qed.
Definition budgets := menus /\ ArchBins.boundary.
Theorem totals_ok : budgets. Proof. exact (conj grid ArchBins.checked). Qed.
End ArchBudget.
Theorem arch_budget_checked : ArchBudget.budgets.
Proof. exact ArchBudget.totals_ok. Qed.
