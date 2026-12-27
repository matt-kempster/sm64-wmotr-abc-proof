(** How far downhill could an earlier takeoff get without another action?
    Count at most one bounce. Grant every update full motion toward +Z,
    even if steering, walls or the location of a bounce make this impossible. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import Mesh RailGate RorySteering SkipPinData SkipPin.
Import PSSMesh.
Module SkipDistance.
Import SkipPinData SkipPin.

Local Open Scope Z_scope.
(** Twice the drop from the most generous ordinary rebound (+37.5).
    Each update subtracts four until terminal velocity -75. *)
Definition second j := if j<=?29 then 4*j*(j-1)-75*j else 150*j-3277.
Lemma falling j : 0<=j ->
 second (j+1)=second j+Z.min 150 (8*j-75) /\ 150*j-3277<=second j.
Proof.
 intros H. unfold second.
 destruct (Z.leb_spec (j+1) 29);destruct (Z.leb_spec j 29);
   first [rewrite Z.min_l by lia|rewrite Z.min_r by lia];split;nia.
Qed.

Local Open Scope R_scope.
Definition travel V t := V*t+(2/25)*t*(t+1).
Lemma forward table o v n j s x z :
 K.result table -> 40<=real32 v -> air table o v n j s x z ->
 0<=IZR n /\ 0<=real32 s<=real32 v+4/25*IZR n /\
 z<=travel (real32 v) (IZR n).
Proof.
 intros [T [C _]] V A. induction A as
   [|n j s x z w u a c f A IH U L F0]; unfold travel in *.
 - repeat split;lra.
 - destruct IH as [N [P D]].
   assert (M:0<=real32 u<=real32 v+4/25*(IZR n+1)).
   { destruct U as [U|[U [J K0]]]; [destruct (C _ _ _ _ U) as [_ [J [Q [B0 _]]]]|];lra. }
   destruct (T _ _ _ L) as [_ [_ [_ [C0 _]]]].
   assert (E0:0<=f*real32 u<=real32 u) by nra.
   assert (B0:f*real32 u*real32 c<=real32 u) by nra.
   rewrite plus_IZR. repeat split; nra.
Qed.

(** The first n updates start at rest. If m>0 there are m further
    updates from a bounce at height b. Both legs grant 80 vertical units.
    On the last update of the second leg even a full +37.5 is allowed. *)
Definition heights y Y k :=
 exists n m b, (1<=n /\ 0<=m /\ k=n+m)%Z /\
 b<=y+80-IZR (drop (n-1)) /\
 ((m=0%Z /\ Y<=b) \/
  ((1<=m)%Z /\ Y<=b+80+75/2-IZR (second (m-1))/2)).
Lemma duration y Y k : heights y Y k -> -4587<=Y -> IZR k<=(y+7315)/75.
Proof.
 intros (n&m&b&[N [M E]]&B0&H) Y0. subst k. rewrite plus_IZR.
 destruct (gravity (n-1) ltac:(lia)) as [_ [_ [_ [G _]]]].
 apply IZR_le in G. rewrite !minus_IZR,!mult_IZR,!minus_IZR in G.
 destruct H as [[H J]|[H J]].
 - rewrite H. lra.
 - destruct (falling (m-1) ltac:(lia)) as [_ F0].
   apply IZR_le in F0. rewrite !minus_IZR,!mult_IZR,!minus_IZR in F0. lra.
Qed.

(** 5400 is a chosen approach line, 370 before the box centre. *)
Definition short y z V := 40<=V /\ z+500+travel V ((y+7315)/75)<5400.
Definition result table := forall o v k j s dx dz y z Y Z0,
 short y z (real32 v) -> air table o v k j s dx dz ->
 heights y Y k -> -4587<=Y -> Z0<=z+dz+500 -> Z0<5400.
Lemma sound table : K.result table -> result table.
Proof.
 intros T o v k j s dx dz y z Y Z0 [V L] A H P D.
 destruct (forward _ _ _ _ _ _ _ _ T V A) as [N [_ G]].
 pose proof (duration _ _ _ H P) as U.
 assert (B0:travel (real32 v) (IZR k)<=travel (real32 v) ((y+7315)/75)).
 { unfold travel. apply Rplus_le_compat.
   - apply Rmult_le_compat_l;lra.
   - apply Rmult_le_compat; nra. }
 lra.
Qed.

Definition boundary :=
 (forall j, (0<=j)%Z -> second (j+1)=(second j+Z.min 150 (8*j-75))%Z) /\
 result F.jp /\ result F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. split; [intros j H;exact (proj1 (falling j H))|].
 exact (conj (sound _ J) (sound _ U)).
Qed.
End SkipDistance.

Theorem skip_distance_checked : SkipDistance.boundary.
Proof. exact SkipDistance.checked. Qed.
