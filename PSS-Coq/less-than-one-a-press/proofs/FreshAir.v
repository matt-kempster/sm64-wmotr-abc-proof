From Coq Require Import Reals Lra ZArith Lia.
From PSS.Proofs Require Import RailGate GroundSpeed ChargeLimit AirMaximum.

(** Independent check on the faster high-road line. From the observed
    crossing speed, even the best ordinary airborne inputs at 25 and
    30 updates fall well short of the prepared 1510 speed. The maximum
    here is over speed alone, with no final position or facing target. *)
Module FreshAir.
Import AirMaximum.
Local Open Scope R_scope.
Lemma splice s v n : path s n v ->
  forall k u, path v k u -> path s (k+n) u.
Proof.
 intros A k u B. induction B as [|k w y z t Q IH T].
 - exact A.
 - exact (update _ _ _ _ _ _ IH T).
Qed.
Lemma cut s n k u : path s (k+n) u ->
  exists v, path s n v /\ path v k u.
Proof.
 revert u. induction k as [|k IH]; intros u L.
 - exists u. split; [exact L|constructor].
 - cbn [Nat.add] in L. inversion L as [|? w y z ? A T]; subst.
   destruct (IH _ A) as [v [V Z0]]. exists v. split; [exact V|].
   exact (update _ _ _ _ _ _ Z0 T).
Qed.
Definition best n t := path crossing n t /\ real32 t < 123 /\
  forall u, path crossing n u -> real32 u<=real32 t.
Lemma after21 k t : (k<=21)%nat -> advance k ceiling=t -> real32 t<123 ->
 best (k+21) t.
Proof.
 intros K <- R. destruct AirMaximum.checked as [_ [_ [P U]]].
 assert (F:finite32 ceiling) by (vm_compute;reflexivity).
 assert (B:36<=real32 ceiling<=128).
 { change (36<=15942081 * /131072<=128). lra. }
 destruct (envelope ceiling k F B K) as [_ [_ [Q M0]]].
 split; [exact (splice _ _ _ P _ _ Q)|]. split; [exact R|].
 intros u S. destruct (cut _ _ _ _ S) as [v [L T]].
 exact (M0 _ _ (U _ L) T).
Qed.
(** Work backward from the speed in the prepared 1510 landing. For
    each duration, certify the optimum both at the proposed threshold
    and at its immediate predecessor. Ordinary JP ticks require finite
    incoming speed in [36,512] and a legal table lookup. No contact,
    geometry, or controller ability to sustain full boost is asserted. *)
Definition landing := word 1134154235.
Definition below := word 1134154234.
Definition peak n s t := path s n t /\
  forall v u, real32 v<=real32 s -> path v n u -> real32 u<=real32 t.

Lemma high s n : finite32 s -> 36<=real32 s<=305 -> (n<=30)%nat ->
  safe (advance n s) /\ real32 (advance n s)<=305+IZR (Z.of_nat n) /\
  peak n s (advance n s).
Proof.
 intros T X. induction n as [|n IH]; intro N.
 - cbn [advance]. split; [split; [exact T|lra]|].
   split; [change (IZR (Z.of_nat 0)) with 0; lra|].
   split; [constructor|]. intros v u B H. inversion H;subst;assumption.
 - destruct (IH ltac:(lia)) as [S0 [J [P M]]].
   destruct (grow _ S0) as [F0 Q].
   assert (I:IZR (Z.of_nat n)<=30) by (apply IZR_le;lia).
   cbn [advance]. split.
   + destruct S0 as [_ R]. split; [exact F0|lra].
   + split; [rewrite Nat2Z.inj_succ,succ_IZR;lra|]. split.
     * exact (update _ _ _ _ _ _ P (straight _ S0)).
     * intros v u R H. inversion H as [|? w y z ? L U];subst.
       exact (air_le _ _ _ _ _ U (proj1 S0) (proj2 S0) (M _ _ R L)).
Qed.

Definition minimum n prev entry :=
  PSSGround.following prev=entry /\ peak n prev below /\ peak n entry landing /\
  forall s u, path s n u -> real32 landing<=real32 u -> real32 entry<=real32 s.
Lemma minimum_at n prev entry :
  (n<=30)%nat -> finite32 prev -> finite32 entry ->
  36<=real32 prev<=305 -> 36<=real32 entry<=305 ->
  PSSGround.following prev=entry ->
  advance n prev=below -> advance n entry=landing -> minimum n prev entry.
Proof.
 intros N F G A B D E H.
 destruct (high _ _ F A N) as [_ [_ L]].
 destruct (high _ _ G B N) as [_ [_ M]].
 rewrite E in L. rewrite H in M.
 split; [exact D|]. split; [exact L|]. split; [exact M|].
 intros s u P T. rewrite <- D. apply PSSGround.successor; [exact F|now rewrite D|].
 apply Rnot_le_lt. intro W.
 pose proof (proj2 L _ _ W P) as C.
 assert (I:real32 below<real32 landing).
 { change (10080762 * /32768 < 10080763 * /32768). lra. }
 lra.
Qed.

Definition inverse :=
  minimum 25 (word 1134031359) (word 1134031360) /\
  minimum 30 (word 1134006784) (word 1134006785).
Lemma inverse_checked : inverse.
Proof.
 split.
 - apply minimum_at; [lia|vm_compute;reflexivity|vm_compute;reflexivity| | | | |].
   + change (36<=9957887 * /32768<=305). lra.
   + change (36<=9957888 * /32768<=305). lra.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
 - apply minimum_at; [lia|vm_compute;reflexivity|vm_compute;reflexivity| | | | |].
   + change (36<=9933312 * /32768<=305). lra.
   + change (36<=9933313 * /32768<=305). lra.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
   + apply ChargeLimit.bits_eq. vm_compute. reflexivity.
Qed.

Definition boundary := inverse /\ best 25 (word 1123316981) /\ best 30 (word 1123415286).
Theorem checked : boundary.
Proof.
 split; [exact inverse_checked|]. split.
 - apply (after21 4); [lia|apply ChargeLimit.bits_eq;vm_compute;reflexivity|].
   change (16020725 * /131072 < 123). lra.
 - apply (after21 9); [lia|apply ChargeLimit.bits_eq;vm_compute;reflexivity|].
   change (16119030 * /131072 < 123). lra.
Qed.
End FreshAir.
Theorem fresh_air_checked : FreshAir.boundary.
Proof. exact FreshAir.checked. Qed.
