(** Safety across arbitrarily many encounters with the strip. A step
    below it can re-enter anywhere in the first 5.5 units. *)
From Coq Require Import Reals Lra.
From PSS.Proofs Require Import ClimbLimit.
Module ClimbTrip.
Import ClimbLimit.
Local Open Scope R_scope.

(** Both sides are tracked. A reflecting poll has its own post-impact
    constraints, distinct from the position computed before reflection. *)
Record state := here {
 z : R; u : R; gap : bool -> R; inward : bool -> R
}.
Definition small a := u a<=9/2 /\ forall side, inward a side<=451/100.
Definition apart a := forall s, safe (gap a s) (inward a s).
Definition side_step a b s v :=
 gap a s-gap b s<=13/2 /\
 (gap a s<37 -> v<= -17/100 \/ v<=inward a s-33/100).
Definition can_touch a v := exists s:bool, gap a s<37 /\ possible (gap a s) (v s).

Inductive response (a b:state) (p:R) (v:bool->R) : Prop :=
| reflect : can_touch a v ->
    (forall s, 0<=gap b s /\ (inward b s<=1/10 \/ 37<=gap b s)) ->
    response a b p v
| glide : u b=p -> inward b=v ->
    (~can_touch a v ->
     (z a-z b<=0 \/ z a-z b<=p+1/5) /\
     forall s, 0<=gap b s /\ movement (gap a s) (v s) (gap b s)) ->
    response a b p v.
Definition advance a b :=
 small a /\ small b /\ exists p v,
 (p<= -2 \/ p<=u a-1) /\
 (z a-z b<=0 \/ z a-z b<=p+27/20) /\
 (forall s,side_step a b s (v s)) /\ response a b p v.

Definition stays a :=
 -2925<z a \/
 (-z a+budget (27/20) (u a)<=2948) \/
 (apart a /\ -z a+budget (1/5) (u a)<=2960).
Lemma barrier a : stays a -> -2960<=z a.
Proof.
 intros [H|[H|[_ H]]];pose proof (remaining (1/5) (u a));
 pose proof (remaining (27/20) (u a));lra.
Qed.
Lemma enter b : -5861/2<=z b -> small b -> stays b.
Proof.
 intros Z [U _]. right; left.
 pose proof (cap (27/20) (u b) ltac:(lra) U). lra.
Qed.
Lemma after s b : small b -> 0<=gap b s -> (inward b s<=1/10 \/ 37<=gap b s) ->
 safe (gap b s) (inward b s).
Proof.
 intros [_ W] G [H|H];[exact (reset _ _ G H)|].
 exact (far (gap b s) (gap b s) _ H ltac:(lra) (W s)).
Qed.
Lemma once a b v : apart a -> small b -> (forall s,side_step a b s (v s)) ->
 ~can_touch a v /\
 (inward b=v -> (forall s, 0<=gap b s /\ movement (gap a s) (v s) (gap b s)) -> apart b).
Proof.
 intros A [_ W] K. split.
 - intros (s&H&T). exact (proj1 (wall _ _ _ (gap b s) (A s) (proj2 (K s) H)) T).
 - intros V M s. rewrite V.
   destruct (Rle_dec 37 (gap a s)) as [H|H].
   + rewrite <-V. exact (far _ _ _ H (proj1 (K s)) (W s)).
   + destruct (M s) as [D P].
     exact (proj2 (wall _ _ (v s) (gap b s) (A s) (proj2 (K s) ltac:(lra))) P D).
Qed.
Lemma preserve a b : stays a -> z a<= -2925 -> advance a b -> stays b.
Proof.
 intros S Z [A [B [p [v [P [D [K R]]]]]]].
 destruct S as [S|[S|[H S]]];[lra| |].
 - pose proof (pay (27/20) _ _ _ ltac:(lra) P D) as T.
   destruct R as [C G|U V M].
   + right;right. split.
     * intro s. destruct (G s) as [J L]. exact (after s b B J L).
     * pose proof (remaining (27/20) p).
       pose proof (cap (1/5) _ ltac:(lra) (proj1 B)). lra.
   + right;left. rewrite U. lra.
 - destruct (once a b v H B K) as [N L].
   destruct R as [C G|U V M];[contradiction|].
   destruct (M N) as [Y G].
   right;right. split;[exact (L V G)|].
   pose proof (pay (1/5) _ _ _ ltac:(lra) P Y). rewrite U. lra.
Qed.
End ClimbTrip.
