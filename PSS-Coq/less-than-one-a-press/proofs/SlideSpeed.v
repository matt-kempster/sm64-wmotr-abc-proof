(** Forward-speed magnitude assigned by update_sliding_angle, conditional on
    slideVelZ being the velocity used for the ground query. The movement
    code also has wind / quicksand adjustments. No execution is inferred. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSpeed.
Import ListNotations PSSGround.
Local Open Scope R_scope.

Definition speed_store (sx sz root forward : ident) (s : statement) :=
  match s with
  | Ssequence
    (Ssequence (Sset a (Efield _ x1 _))
    (Ssequence (Sset b (Efield _ x2 _))
    (Ssequence (Sset c (Efield _ z1 _))
    (Ssequence (Sset d (Efield _ z2 _))
      (Scall (Some res) (Evar f _)
        [Ebinop Oadd (Ebinop Omul (Etempvar aa _) (Etempvar bb _) _)
                     (Ebinop Omul (Etempvar cc _) (Etempvar dd _) _) _])))))
    (Sassign (Efield _ dst _) (Etempvar r _)) =>
      Pos.eqb sx x1 && Pos.eqb sx x2 && Pos.eqb sz z1 && Pos.eqb sz z2 &&
      Pos.eqb a aa && Pos.eqb b bb && Pos.eqb c cc && Pos.eqb d dd &&
      Pos.eqb f root && Pos.eqb res r && Pos.eqb forward dst
  | _ => false
  end.

Definition speed_source :=
  occurs (speed_store us_mario_actions_moving._slideVelX
    us_mario_actions_moving._slideVelZ us_mario_actions_moving._sqrtf
    us_mario_actions_moving._forwardVel) (fn_body us_mario_actions_moving.f_update_sliding_angle) &&
  occurs (speed_store jp_mario_actions_moving._slideVelX
    jp_mario_actions_moving._slideVelZ jp_mario_actions_moving._sqrtf
    jp_mario_actions_moving._forwardVel) (fn_body jp_mario_actions_moving.f_update_sliding_angle).
Lemma speed_source_checked : speed_source = true.
Proof. vm_compute; reflexivity. Qed.

Definition speed32 x z :=
  Float32.sqrt (Float32.add (Float32.mul x x) (Float32.mul z z)).
Definition small_speed x := finite32 x /\ -512 <= real32 x <= 512.

Lemma sq_correct x : small_speed x ->
  finite32 (Float32.mul x x) /\ real32 (Float32.mul x x) = rn (real32 x * real32 x) /\
  0 <= real32 (Float32.mul x x) <= 262144.
Proof.
  intros [F B].
  assert (H : 0 <= real32 x * real32 x <= 262144) by nra.
  destruct (exact_int 0 ltac:(lia)) as [Z0 _].
  assert (P : real32 (word 1216348160) = 262144).
  { change (8388608 * /32 = 262144). lra. }
  pose proof (rn_le _ _ (proj1 H)) as L. pose proof (rn_le _ _ (proj2 H)) as U.
  rewrite <- Z0, rn_repr, Z0 in L. rewrite <- P, rn_repr, P in U.
  pose proof (Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE x x) as M.
  fold rn in M. rewrite Rlt_bool_true in M.
  - destruct M as [E [G _]]. unfold finite32 in F. rewrite F in G.
    change (real32 (Float32.mul x x) = rn (real32 x * real32 x)) in E.
    split; [exact G|]. rewrite E. auto.
  - change (Rabs (rn (real32 x * real32 x)) < 340282366920938463463374607431768211456).
    apply Rabs_lt. lra.
Qed.

Lemma speed_formula x z : small_speed x -> small_speed z ->
  real32 (speed32 x z) =
    rn (sqrt (rn (rn (real32 x * real32 x) + rn (real32 z * real32 z)))).
Proof.
  intros X Zs.
  destruct (sq_correct _ X) as [Fx [Ex Bx]].
  destruct (sq_correct _ Zs) as [Fz [Ez Bz]].
  assert (B : 3000000 < huge) by
    (change (3000000 < 340282366920938463463374607431768211456); lra).
  destruct (add_small _ _ 1 Fx Fz ltac:(lia) ltac:(lra)) as [_ [E _]].
  pose proof (Bsqrt_correct 24 128 eq_refl eq_refl Float32.unop_nan
    mode_NE (Float32.add (Float32.mul x x) (Float32.mul z z))) as [S _].
  change (real32 (speed32 x z) = rn (sqrt (real32
    (Float32.add (Float32.mul x x) (Float32.mul z z))))) in S.
  now rewrite S, E, Ex, Ez.
Qed.

Lemma box_max x z a b :
  small_speed a -> small_speed b -> finite32 x -> finite32 z ->
  -real32 a <= real32 x <= real32 a -> -real32 b <= real32 z <= real32 b ->
  real32 (speed32 x z) <= real32 (speed32 a b).
Proof.
  intros A B Fx Fz X Zs.
  assert (X' : small_speed x) by (unfold small_speed in *; split; [assumption|lra]).
  assert (Z' : small_speed z) by (unfold small_speed in *; split; [assumption|lra]).
  rewrite (speed_formula _ _ X' Z'), (speed_formula _ _ A B).
  apply rn_le. apply sqrt_le_1_alt. apply rn_le.
  apply Rplus_le_compat; apply rn_le; nra.
Qed.

Definition narrow_caps : list Z :=
  [1128884112; 1137266493; 1137313888; 1137313684; 1128867606; 1128867589; 1137313504; 1137266926; 1128865806; 1128867589]%Z.
Definition evaluations := combine rows narrow_caps.
Definition cap_ok (e : (PSSMesh.site * section) * Z) :=
  let '((_,c),w) := e in
  Float32.cmp Clt (candidate c) (single_int 512) &&
  Int.eq (Float32.to_bits (speed32 (single_int 8) (candidate c))) (Int.repr w).

Lemma caps_checked :
  length evaluations = length rows /\ forallb cap_ok evaluations = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Exact extrema over a velocity rectangle, including the top corner.
    The side-speed allowance of eight is explicit. A contact that
    permits more lateral motion is outside this conclusion. *)
Definition narrow_bound (e : (PSSMesh.site * section) * Z) : Prop :=
  let '((s,c),w) := e in
  speed32 (single_int 8) (candidate c) = word w /\
  within c (grade s) (candidate c) /\
  forall x v, finite32 x -> finite32 v ->
    -8 <= real32 x <= 8 -> 0 <= real32 v ->
    within c (grade s) v ->
    real32 (speed32 x (dir c v)) <= real32 (word w).

Lemma narrow_checked e : In e evaluations -> narrow_bound e.
Proof.
  destruct e as [[s c] w]. intro H.
  destruct caps_checked as [_ T]. rewrite forallb_forall in T.
  specialize (T _ H). unfold cap_ok in T. apply andb_true_iff in T as [L E].
  unfold evaluations in H. apply in_combine_l in H.
  pose proof (proj2 bounds _ H) as G. unfold row_bound in G.
  destruct G as [Fc [N [_ [M D]]]].
  destruct (exact_int 512 ltac:(lia)) as [R512 F512].
  destruct (exact_int 8 ltac:(lia)) as [R8 F8].
  apply (proj1 (lt_float _ _ Fc F512)) in L. rewrite R512 in L.
  assert (W : speed32 (single_int 8) (candidate c) = word w).
  { apply Int.same_if_eq in E. unfold word. rewrite <- E. symmetry. apply Float32.of_to_bits. }
  unfold narrow_bound. split; [exact W|]. split; [exact M|].
  intros x v Fx Fv X V B. rewrite <- W.
  pose proof (D _ Fv B) as U. apply box_max.
  - split; [exact F8|lra].
  - split; [exact Fc|lra].
  - exact Fx.
  - unfold dir. destruct (increasing c); auto using neg_finite.
  - lra.
  - unfold dir. destruct (increasing c); try rewrite neg_value; lra.
Qed.

Theorem narrow_extrema :
  length evaluations = length rows /\ forall e, In e evaluations -> narrow_bound e.
Proof. split; [exact (proj1 caps_checked)|exact narrow_checked]. Qed.
