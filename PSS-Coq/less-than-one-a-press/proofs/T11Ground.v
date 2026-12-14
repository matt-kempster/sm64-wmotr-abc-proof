(** Direct upper query at the T11 rail. The coordinate inputs to the
    wall test here are the untouched results of a single ground step. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require us_mario_step jp_mario_step.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed.
Import ListNotations.

Module T11Ground.
Local Open Scope Z_scope.

Definition x_store := ground_store_at (fun i => Int.eq i Int.zero).
Definition upper_call (resolve next : ident) (s : statement) :=
  match s with
  | Scall _ (Evar f _) [Etempvar p _; Econst_single h _; Econst_single r _] =>
      Pos.eqb f resolve && Pos.eqb p next &&
      FrontData.same h (single_int 60) && FrontData.same r (single_int 50)
  | _ => false
  end.

Module US.
Import us_mario_step.
Definition code :=
  occurs (x_store _pos _vel _intendedPos _floor _normal _y)
    (fn_body f_perform_ground_step) &&
  occurs (upper_call _resolve_and_return_wall_collisions _nextPos)
    (fn_body f_perform_ground_quarter_step).
End US.

Module JP.
Import jp_mario_step.
Definition code :=
  occurs (x_store _pos _vel _intendedPos _floor _normal _y)
    (fn_body f_perform_ground_step) &&
  occurs (upper_call _resolve_and_return_wall_collisions _nextPos)
    (fn_body f_perform_ground_quarter_step).
End JP.

Definition grade := word 1065076671.
Definition nx := word 3203347948.
Definition nz := word 1063409530.
Definition origin := word 1168545949.
Definition data d :=
  match PSSMesh.face d 1510, PSSMesh.face d 903 with
  | Some t, Some ((620,_,_), (919,-3291,_), (919,-2267,_)) =>
    FrontData.same (normal_y (PSSMesh.normal t)) grade &&
    FrontData.coefficients d 903 nx nz origin
  | _, _ => false
  end.

Definition source :=
  US.code && JP.code &&
  data (gvar_init us_pss_collision.v_pss_seg7_collision) &&
  data (gvar_init jp_pss_collision.v_pss_seg7_collision).
Lemma source_checked : source = true.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.

Definition coord p v :=
  Float32.add p (Float32.mul grade (Float32.div v (single_int 4))).

(** The Y coefficient of 903 is zero. The extra zero term in the
    generated expression has no effect on the real value for finite
    arguments, including either sign of zero. *)
Definition distance x z :=
  Float32.add (Float32.add (Float32.mul nx x) (Float32.mul nz z)) origin.

Definition finite_position p := finite32 p /\ -7000 <= real32 p <= 7000.
Definition err := 17 / 32768.
Definition rate := 16500671 / 67108864.
Definition expected p v := real32 p + rate * real32 v.

Lemma grade_value : real32 grade = 16500671 / 16777216.
Proof. change (16500671 * /16777216 = 16500671 / 16777216). reflexivity. Qed.

Lemma round_bound x k : - bpow radix2 k <= x <= bpow radix2 k ->
  Rabs (rn x - x) <= /2 * bpow radix2 (FLT_exp (3-128-24) 24 (k + 1)).
Proof.
  intros H. unfold rn. eapply Rle_trans.
  - apply error_le_half_ulp. apply FLT_exp_valid. reflexivity.
  - apply Rmult_le_compat_l; [lra|]. rewrite <- ulp_bpow.
    apply ulp_le.
    + apply FLT_exp_valid. reflexivity.
    + apply FLT_exp_monotone.
    + rewrite (Rabs_right (bpow radix2 k)) by (left; apply bpow_gt_0).
      apply Rabs_le. exact H.
Qed.

Lemma round8 x : -256 <= x <= 256 -> x - /65536 <= rn x <= x + /65536.
Proof.
  intro B. pose proof (round_bound x 8 B) as H.
  change (Rabs (rn x - x) <= /2 * /32768) in H.
  apply Rabs_le_inv in H. lra.
Qed.

Lemma round13 x : -8192 <= x <= 8192 -> x - /2048 <= rn x <= x + /2048.
Proof.
  intro B. pose proof (round_bound x 13 B) as H.
  change (Rabs (rn x - x) <= /2 * /1024) in H.
  apply Rabs_le_inv in H. lra.
Qed.

Lemma coordinate p v : finite_position p -> small_speed v ->
  finite32 (coord p v) /\ expected p v - err <= real32 (coord p v) <= expected p v + err.
Proof.
  intros [Fp P] [Fv V].
  pose proof huge_size as H. pose proof grade_value as G.
  assert (Fg : finite32 grade) by (vm_compute; reflexivity).
  destruct (quarter _ Fv) as [Fq [Q B]].
  destruct (PSSGround.product _ _ Fg ltac:(lra) Fq B) as [Fm [M Bm]].
  destruct (add_small _ _ 2 Fp Fm ltac:(lia) ltac:(lra)) as [Fa [A _]].
  split; [exact Fa|].
  rewrite G, Q in M.
  pose proof (round8 (real32 v / 4) ltac:(lra)).
  pose proof (round8 (16500671 / 16777216 * rn (real32 v / 4)) ltac:(lra)).
  unfold coord, expected, err, rate. rewrite A, M.
  pose proof (round13 (real32 p + rn (16500671 / 16777216 * rn (real32 v / 4))) ltac:(lra)).
  lra.
Qed.

Definition scalar_value x z :=
  -15676908 / 33554432 * real32 x + 14833530 / 16777216 * real32 z + 10918045 / 2048.

Lemma mul13 a b : finite32 a -> finite32 b ->
  -8192 <= real32 a * real32 b <= 8192 ->
  finite32 (Float32.mul a b) /\
  real32 a * real32 b - /2048 <= real32 (Float32.mul a b) <= real32 a * real32 b + /2048.
Proof.
  intros Fa Fb B. pose proof (round13 _ B) as E.
  pose proof (Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE a b) as M.
  fold rn in M. fold real32 in M.
  assert (T : Rabs (rn (real32 a * real32 b)) < huge)
    by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in M by exact T.
  destruct M as [R [F _]]. unfold finite32 in Fa, Fb. rewrite Fa, Fb in F.
  split; [exact F|].
  change (real32 (Float32.mul a b) = rn (real32 a * real32 b)) in R.
  now rewrite R.
Qed.

Lemma plus13 a b : finite32 a -> finite32 b ->
  -8192 <= real32 a + real32 b <= 8192 ->
  finite32 (Float32.add a b) /\
  real32 a + real32 b - /2048 <= real32 (Float32.add a b) <= real32 a + real32 b + /2048.
Proof.
  intros Fa Fb B. pose proof huge_size.
  destruct (add_small _ _ 1 Fa Fb ltac:(lia) ltac:(lra)) as [F [R _]].
  split; [exact F|]. rewrite R. now apply round13.
Qed.

Lemma plane x z : finite32 x -> finite32 z ->
  800 <= real32 x <= 919 -> -7200 <= real32 z <= -5400 ->
  finite32 (distance x z) /\ real32 (distance x z) <= scalar_value x z + /512.
Proof.
  intros Fx Fz X Zs.
  assert (N : real32 nx = -15676908 / 33554432).
  { change (-15676908 * /33554432 = -15676908 / 33554432). reflexivity. }
  assert (P : real32 nz = 14833530 / 16777216).
  { change (14833530 * /16777216 = 14833530 / 16777216). reflexivity. }
  assert (O : real32 origin = 10918045 / 2048).
  { change (10918045 * /2048 = 10918045 / 2048). reflexivity. }
  destruct (mul13 nx x ltac:(vm_compute; reflexivity) Fx ltac:(rewrite N; lra)) as [Fa A].
  destruct (mul13 nz z ltac:(vm_compute; reflexivity) Fz ltac:(rewrite P; lra)) as [Fb B].
  rewrite N in A. rewrite P in B.
  destruct (plus13 _ _ Fa Fb ltac:(lra)) as [Fc C].
  destruct (plus13 _ origin Fc ltac:(vm_compute; reflexivity) ltac:(lra)) as [Fd D].
  unfold distance, scalar_value. split; [exact Fd|lra].
Qed.
(** These are only two necessary tests. In particular the Y range,
    other edges, list order and subsequent return are not asserted. *)
Definition gate px pz vx vz :=
  let x := coord px vx in let z := coord pz vz in
  negb (Float32.cmp Clt (single_int 919) x ||
        Float32.cmp Clt (distance x z) (single_int (-50))).

Lemma limits px pz vx vz :
  finite_position px -> finite_position pz ->
  small_speed vx -> small_speed vz ->
  993 <= real32 px -> real32 pz <= -5614 ->
  gate px pz vx vz = true ->
  let x := coord px vx in let z := coord pz vz in
  expected px vx - err <= real32 x <= 919 /\
  real32 z <= expected pz vz + err /\ -50 <= scalar_value x z + /512.
Proof.
  intros X Zs V W E N H x z.
  destruct (coordinate _ _ X V) as [Fx Qx]. fold x in Fx, Qx.
  destruct (coordinate _ _ Zs W) as [Fz Qz]. fold z in Fz, Qz.
  unfold gate in H. fold x z in H. apply negb_true_iff in H.
  apply orb_false_iff in H as [Hx Hz].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  destruct (exact_int (-50) ltac:(lia)) as [R5 F5].
  assert (U : real32 x <= 919).
  { apply Rnot_lt_le. intro B. rewrite <- R9 in B.
    apply (proj2 (lt_float _ _ F9 Fx)) in B. congruence. }
  split; [exact (conj (proj1 Qx) U)|]. split; [exact (proj2 Qz)|].
  unfold expected, rate, err in Qx, Qz.
  destruct V as [_ V]. destruct W as [_ W]. destruct Zs as [_ Zs].
  destruct (plane _ _ Fx Fz ltac:(lra) ltac:(lra)) as [Fd D].
  eapply Rle_trans; [|exact D]. rewrite <- R5.
  apply Rnot_lt_le. intro B. apply (proj2 (lt_float _ _ Fd F5)) in B. congruence.
Qed.

Definition magnitude vx vz :=
  sqrt (real32 vx * real32 vx + real32 vz * real32 vz).

(** A fixed projection bounds the length. The rational direction can
    be chosen close to the vector of the shortest ideal step. *)
Lemma project x z k v r :
  0 < v -> 0 < r -> (1+k*k)*(r*r) < v*v ->
  v < -x + k*z -> r < sqrt (x*x+z*z).
Proof.
  intros V R C L.
  assert (B : v*v < (-x + k*z)*(-x + k*z)) by nra.
  assert (P : (-x + k*z)*(-x + k*z) <= (1+k*k)*(x*x+z*z)).
  { pose proof (Rle_0_sqr (z+k*x)) as A. unfold Rsqr in A. nra. }
  assert (D : r*r < x*x+z*z).
  { apply Rmult_lt_reg_l with (1+k*k); [nra|lra]. }
  pose proof (Rsqr_sqrt (x*x+z*z) ltac:(nra)) as S.
  unfold Rsqr in S. pose proof (sqrt_pos (x*x+z*z)). nra.
Qed.

Definition road_bound :=
  forall px pz vx vz, finite_position px -> finite_position pz ->
  small_speed vx -> small_speed vz ->
  993 <= real32 px -> real32 pz <= -5614 ->
  gate px pz vx vz = true ->
  real32 vx < -30095/100 /\ 30588/100 < magnitude vx vz.

Definition corner_bound :=
  forall px pz vx vz, finite_position px -> finite_position pz ->
  small_speed vx -> small_speed vz ->
  16306111/16384 <= real32 px -> real32 pz <= -11501292/2048 ->
  gate px pz vx vz = true ->
  real32 vx < -31009/100 /\ 31628/100 < magnitude vx vz.

Lemma road : road_bound.
Proof.
  intros px pz vx vz P Q V W X Zs H.
  pose proof (limits _ _ _ _ P Q V W X Zs H) as L.
  unfold expected, rate, scalar_value, err in L.
  split; [lra|]. unfold magnitude.
  apply project with (k:=181/1000) (v:=310855/1000); lra.
Qed.

Lemma corner : corner_bound.
Proof.
  intros px pz vx vz P Q V W X Zs H.
  pose proof (limits _ _ _ _ P Q V W ltac:(lra) ltac:(lra) H) as L.
  unfold expected, rate, scalar_value, err in L.
  split; [lra|]. unfold magnitude.
  apply project with (k:=1/5) (v:=322546/1000); lra.
Qed.

Definition boundary :=
  source = true /\ road_bound /\ corner_bound /\
  gate (single_int 993) (single_int (-5614)) (word 3281419043) (word 1113246401) = true /\
  gate (word 1148768191) (word 3316612844) (word 3281718477) (word 1115466760) = true.

Theorem checked : boundary.
Proof.
  refine (conj source_checked (conj road (conj corner _))).
  split; vm_compute; reflexivity.
Qed.
End T11Ground.
