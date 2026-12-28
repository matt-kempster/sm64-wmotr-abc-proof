From Coq Require Import Reals Lra ZArith Lia.
From PSS.Proofs Require Import RailGate ChargeLimit AirMaximum.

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
Definition boundary := best 25 (word 1123316981) /\ best 30 (word 1123415286).
Theorem checked : boundary.
Proof.
 split.
 - apply (after21 4); [lia|apply ChargeLimit.bits_eq;vm_compute;reflexivity|].
   change (16020725 * /131072 < 123). lra.
 - apply (after21 9); [lia|apply ChargeLimit.bits_eq;vm_compute;reflexivity|].
   change (16119030 * /131072 < 123). lra.
Qed.
End FreshAir.
Theorem fresh_air_checked : FreshAir.boundary.
Proof. exact FreshAir.checked. Qed.
