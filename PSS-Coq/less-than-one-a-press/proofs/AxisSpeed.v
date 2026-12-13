(** Tight first air probe limits for the axis-aligned fronts, conditional
    on the specified starting Z and an undisturbed single-plane query. *)
From Coq Require Import Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source RailGate.
Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare.

Inductive rail := Lower | Crossbeam | WestEntrance.
Definition start_z (s : rail) : Z :=
  match s with Lower => -1828 | Crossbeam => -1618 | WestEntrance => -2760 end.
Definition origin (s : rail) : Z :=
  match s with Lower => -1778 | Crossbeam => 1668 | WestEntrance => 2810 end.
Definition travel (s : rail) (v : float32) :=
  match s with Lower => v | _ => Float32.neg v end.
Definition normal_z (s : rail) (z : float32) :=
  match s with Lower => Float32.neg z | _ => z end.
Definition next_z s v :=
  Float32.add (single_int (start_z s)) (Float32.div (travel s v) (single_int 4)).
Definition offset s v :=
  Float32.add (normal_z s (next_z s v)) (single_int (origin s)).
Definition passes s v :=
  negb (Float32.cmp Clt (offset s v) (Float32.neg (single_int 50)) ||
        Float32.cmp Cgt (offset s v) (single_int 50)).

Lemma small z : (-4096 <= z <= 4096)%Z ->
  finite32 (single_int z) /\ -4096 <= real32 (single_int z) <= 4096.
Proof.
  intros L. destruct (exact_int z ltac:(lia)) as [E F].
  split; [exact F|]. rewrite E. split; apply IZR_le; lia.
Qed.

Lemma probe_eq s v : finite32 v ->
  finite32 (offset s v) /\
  real32 (offset s v) =
    rn ((match s with
         | Lower => - rn (real32 (single_int (start_z s)) + rn (real32 v / 4))
         | _ => rn (real32 (single_int (start_z s)) + rn (- real32 v / 4))
         end) + real32 (single_int (origin s))).
Proof.
  intro F. pose proof huge_size as H.
  destruct (small (start_z s) ltac:(destruct s; unfold start_z; lia)) as [Fs S].
  destruct (small (origin s) ltac:(destruct s; unfold origin; lia)) as [Fo O].
  assert (Ft : finite32 (travel s v)) by (destruct s; first [exact F|apply neg_finite; exact F]).
  destruct (quarter _ Ft) as [Fq [Q Bq]].
  destruct (add_small _ _ 2 Fs Fq ltac:(lia) ltac:(lra)) as [Fn [N Bn]].
  fold (next_z s v) in Fn, N, Bn.
  assert (Fz : finite32 (normal_z s (next_z s v)))
    by (destruct s; first [exact Fn|apply neg_finite; exact Fn]).
  assert (Bz : - (2 * huge / 4) <= real32 (normal_z s (next_z s v)) <= 2 * huge / 4).
  { destruct s; unfold normal_z; try rewrite neg_value; lra. }
  destruct (add_small _ _ 3 Fz Fo ltac:(lia) ltac:(lra)) as [Fa [A _]].
  split; [exact Fa|]. unfold offset. rewrite A.
  destruct s; unfold normal_z; try rewrite neg_value;
    rewrite N, Q; unfold travel; try rewrite neg_value; reflexivity.
Qed.

Lemma decreasing s v w : finite32 v -> finite32 w -> real32 v <= real32 w ->
  real32 (offset s w) <= real32 (offset s v).
Proof.
  intros Fv Fw H. rewrite (proj2 (probe_eq s v Fv)), (proj2 (probe_eq s w Fw)).
  apply rn_le. apply Rplus_le_compat_r.
  destruct s; [apply Ropp_le_contravar| |];
    apply rn_le; apply Rplus_le_compat_l; apply rn_le; lra.
Qed.

Definition last (s : rail) :=
  match s with WestEntrance => word 1137180688 | _ => word 1137180680 end.
Definition beyond (s : rail) :=
  match s with WestEntrance => word 1137180689 | _ => word 1137180681 end.
Definition ceiling (s : rail) :=
  match s with WestEntrance => 400 + 1/2048 | _ => 400 + 1/4096 end.

Lemma last_value s : real32 (last s) = ceiling s.
Proof.
  destruct s; unfold ceiling;
    [change (13107208 * /32768 = 400 + 1/4096)
    |change (13107208 * /32768 = 400 + 1/4096)
    |change (13107216 * /32768 = 400 + 1/2048)]; lra.
Qed.
Lemma beyond_value s : real32 (beyond s) = ceiling s + 1/32768.
Proof.
  destruct s; unfold ceiling;
    [change (13107209 * /32768 = 400 + 1/4096 + 1/32768)
    |change (13107209 * /32768 = 400 + 1/4096 + 1/32768)
    |change (13107217 * /32768 = 400 + 1/2048 + 1/32768)]; lra.
Qed.

(** No float can fall between the passing endpoint and the rejected one. *)
Lemma next_word s v : ceiling s < real32 v -> real32 (beyond s) <= real32 v.
Proof.
  intros H.
  assert (F : generic_format radix2 (FLT_exp (3 - 128 - 24) 24) (ceiling s))
    by (rewrite <- last_value; apply generic_format_B2R).
  assert (G : generic_format radix2 (FLT_exp (3 - 128 - 24) 24) (real32 v))
    by apply generic_format_B2R.
  assert (P : 256 <= ceiling s < 512) by (destruct s; unfold ceiling; lra).
  assert (M : (mag radix2 (ceiling s) : Z) = 9%Z) by (apply mag_unique_pos; exact P).
  assert (D : succ radix2 (FLT_exp (3 - 128 - 24) 24) (ceiling s) <= real32 v).
  { apply succ_le_lt; try assumption; try (apply FLT_exp_valid; reflexivity). }
  rewrite succ_eq_pos in D by lra. rewrite ulp_neq_0 in D by lra.
  unfold cexp in D. rewrite M in D. rewrite beyond_value.
  change (ceiling s + /32768 <= real32 v) in D. lra.
Qed.

Lemma endpoints s :
  finite32 (last s) /\ passes s (last s) = true /\
  finite32 (beyond s) /\
  Float32.cmp Clt (offset s (beyond s)) (Float32.neg (single_int 50)) = true.
Proof. destruct s; repeat split; vm_compute; reflexivity. Qed.

Lemma lt_float x y : finite32 x -> finite32 y ->
  (Float32.cmp Clt x y = true <-> real32 x < real32 y).
Proof.
  intros Fx Fy. unfold Float32.cmp, Float32.compare, real32.
  rewrite Bcompare_correct by assumption. split.
  - intros H. apply Rcompare_Lt_inv. now destruct Rcompare.
  - intros H. rewrite Rcompare_Lt by exact H. reflexivity.
Qed.

Theorem axis_speed_maximum s :
  finite32 (last s) /\ passes s (last s) = true /\
  real32 (last s) = ceiling s /\
  forall v, finite32 v -> passes s v = true -> real32 v <= ceiling s.
Proof.
  destruct (endpoints s) as [Fl [Pl [Fb Hb]]].
  refine (conj Fl (conj Pl (conj (last_value s) _))).
  intros v Fv Pv. apply Rnot_lt_le. intro H.
  pose proof (decreasing s _ _ Fb Fv (next_word s v H)) as D.
  pose proof (neg_finite _ (proj2 (exact_int 50 ltac:(lia)))) as Fr.
  apply (proj1 (lt_float _ _ (proj1 (probe_eq s _ Fb)) Fr)) in Hb.
  assert (L : Float32.cmp Clt (offset s v) (Float32.neg (single_int 50)) = true).
  { apply (proj2 (lt_float _ _ (proj1 (probe_eq s _ Fv)) Fr)). exact (Rle_lt_trans _ _ _ D Hb). }
  unfold passes in Pv. rewrite L in Pv. discriminate.
Qed.
