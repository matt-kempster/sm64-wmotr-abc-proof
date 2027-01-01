(** Support interpolation for the 1033 last-flight calculation.

    Each row of the external calculator is a line upper-bounding the
    remaining weighted displacement in one angle bin.  Show it suffices
    to compare those lines at the two input speed endpoints.  This is a
    per-tick certificate rule, not a check of the external row tables. *)
From Coq Require Import Reals ZArith Lia Lra.
From PSS.Proofs Require Import RailGate RailLip RailAll RorySteering T11Facing.
Module RailPrice.
Local Open Scope R_scope.

Lemma endpoints l r x a b :
 l <= x <= r -> a+b*l <= 0 -> a+b*r <= 0 -> a+b*x <= 0.
Proof.
 intros H U V. destruct (Rle_dec 0 b);nra.
Qed.

(** v and w are the binary32 forward speeds on either side of a regular
    air steering tick.  The residue is added, not subtracted, to match
    the sign of the cost in road::Table.  The physical speed is always
    at most this adjusted speed, even if the dot product was clipped
    to zero to bound a movement in the wrong direction. *)
Definition adjusted (a:Z) := IZR (a mod 16) / 500.
Definition cell table :=
 forall y v z w k h gain l r c a b out slope step tail,
 RorySteering.tick table y v z w ->
 (k <= Z.abs (z-y))%Z -> RailAll.enough 1 k h ->
 4/25 - (1507-IZR h)/1000 + adjusted z - adjusted y <= gain ->
 l <= real32 v + adjusted y <= r ->
 0 <= c -> 0 <= b ->
 step <= c * real32 w ->
 tail <= a + b * (real32 w + adjusted z) ->
 a + (b+c)*(l+gain) <= out + slope*l ->
 a + (b+c)*(r+gain) <= out + slope*r ->
 step+tail <= out + slope*(real32 v + adjusted y).

Lemma cell_ok table : RailLip.tick table -> cell table.
Proof.
 intros T y v z w k h gain l r c a b out slope step tail
    F D E G V C B P Q L R0.
 pose proof (T _ _ _ _ _ _ F D E) as W.
 assert (S : 0 <= adjusted z).
 { unfold adjusted. pose proof (Z.mod_pos_bound z 16 ltac:(lia)) as [M _].
   apply IZR_le in M. lra. }
 assert (M : step+tail <= a + (b+c)*(real32 w+adjusted z)) by nra.
 assert (N : a + (b+c)*(real32 w+adjusted z) <=
          a + (b+c)*(real32 v + adjusted y + gain)).
 { apply Rplus_le_compat_l. apply Rmult_le_compat_l; lra. }
 pose proof (endpoints l r (real32 v + adjusted y)
    (a+(b+c)*gain-out) (b+c-slope) V ltac:(nra) ltac:(nra)) as I.
 nra.
Qed.

Definition boundary := cell T11Facing.jp /\ cell T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct RailLip.checked as (_&_&J&U&_). split;apply cell_ok;assumption.
Qed.
End RailPrice.
Theorem rail_price_checked : RailPrice.boundary.
Proof. exact RailPrice.checked. Qed.
