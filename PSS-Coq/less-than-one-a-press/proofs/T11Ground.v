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
  real32 (Float32.mul a b) = rn (real32 a * real32 b) /\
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
  split; [exact R|now rewrite R].
Qed.

Lemma plus13 a b : finite32 a -> finite32 b ->
  -8192 <= real32 a + real32 b <= 8192 ->
  finite32 (Float32.add a b) /\
  real32 (Float32.add a b) = rn (real32 a + real32 b) /\
  real32 a + real32 b - /2048 <= real32 (Float32.add a b) <= real32 a + real32 b + /2048.
Proof.
  intros Fa Fb B. pose proof huge_size.
  destruct (add_small _ _ 1 Fa Fb ltac:(lia) ltac:(lra)) as [F [R _]].
  split; [exact F|]. split; [exact R|]. rewrite R. now apply round13.
Qed.

Lemma plane x z : finite32 x -> finite32 z ->
  800 <= real32 x <= 919 -> -7200 <= real32 z <= -5400 ->
  finite32 (distance x z) /\ real32 (distance x z) <= scalar_value x z + /512 /\
  real32 (distance x z) =
    rn (rn (rn (-15676908 / 33554432 * real32 x) +
            rn (14833530 / 16777216 * real32 z)) + 10918045 / 2048).
Proof.
  intros Fx Fz X Zs.
  assert (N : real32 nx = -15676908 / 33554432).
  { change (-15676908 * /33554432 = -15676908 / 33554432). reflexivity. }
  assert (P : real32 nz = 14833530 / 16777216).
  { change (14833530 * /16777216 = 14833530 / 16777216). reflexivity. }
  assert (O : real32 origin = 10918045 / 2048).
  { change (10918045 * /2048 = 10918045 / 2048). reflexivity. }
  destruct (mul13 nx x ltac:(vm_compute; reflexivity) Fx ltac:(rewrite N; lra)) as [Fa [Ea A]].
  destruct (mul13 nz z ltac:(vm_compute; reflexivity) Fz ltac:(rewrite P; lra)) as [Fb [Eb B]].
  rewrite N in A. rewrite P in B.
  destruct (plus13 _ _ Fa Fb ltac:(lra)) as [Fc [Ec C]].
  destruct (plus13 _ origin Fc ltac:(vm_compute; reflexivity) ltac:(lra)) as [Fd [Ed D]].
  unfold distance, scalar_value. split; [exact Fd|]. split; [lra|].
  now rewrite Ed, Ec, Ea, Eb, N, P, O.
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
  destruct (plane _ _ Fx Fz ltac:(lra) ltac:(lra)) as [Fd [D _]].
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

(** For a tight lower bound, refine the narrow interval where rounding
    can change which component is limiting. The same calculation works
    for both the full road quadrant and the recorded corner. *)
Lemma coord_value p v : finite_position p -> finite32 v ->
  finite32 (coord p v) /\
  real32 (coord p v) = rn (real32 p + rn (real32 grade * rn (real32 v / 4))).
Proof.
  intros [Fp P] Fv.
  pose proof huge_size. pose proof grade_value.
  assert (Fg : finite32 grade) by (vm_compute; reflexivity).
  destruct (quarter _ Fv) as [Fq [Q B]].
  destruct (PSSGround.product _ _ Fg ltac:(lra) Fq B) as [Fm [M Bm]].
  destruct (add_small _ _ 2 Fp Fm ltac:(lia) ltac:(lra)) as [Fa [A _]].
  split; [exact Fa|]. unfold coord. now rewrite A, M, Q.
Qed.

Lemma coord_order p q v w : finite_position p -> finite_position q ->
  finite32 v -> finite32 w -> real32 p <= real32 q -> real32 v <= real32 w ->
  real32 (coord p v) <= real32 (coord q w).
Proof.
  intros P Q V W B C.
  rewrite (proj2 (coord_value _ _ P V)), (proj2 (coord_value _ _ Q W)).
  apply rn_le, Rplus_le_compat; [exact B|]. apply rn_le, Rmult_le_compat_l.
  - rewrite grade_value. lra.
  - apply rn_le. lra.
Qed.

Lemma plane_order x z u w : finite32 x -> finite32 z -> finite32 u -> finite32 w ->
  800 <= real32 u -> real32 x <= 919 -> -7200 <= real32 z -> real32 w <= -5400 ->
  real32 u <= real32 x -> real32 z <= real32 w ->
  finite32 (distance x z) /\ finite32 (distance u w) /\
  real32 (distance x z) <= real32 (distance u w).
Proof.
  intros Fx Fz Fu Fw U X Zs W L H.
  destruct (plane _ _ Fx Fz ltac:(lra) ltac:(lra)) as [F [_ A]].
  destruct (plane _ _ Fu Fw ltac:(lra) ltac:(lra)) as [G [_ B]].
  split; [exact F|]. split; [exact G|]. rewrite A, B.
  apply rn_le, Rplus_le_compat_r, rn_le, Rplus_le_compat; apply rn_le; lra.
Qed.

Lemma west p a px vx : finite_position p -> finite32 a ->
  finite32 (PSSGround.following a) ->
  Float32.cmp Clt (single_int 919) (coord p (PSSGround.following a)) = true ->
  finite_position px -> finite32 vx -> real32 p <= real32 px ->
  real32 (coord px vx) <= 919 -> real32 vx <= real32 a.
Proof.
  intros P A Fa B X V E C.
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  apply (proj1 (lt_float _ _ F9 (proj1 (coord_value _ _ P Fa)))) in B.
  rewrite R9 in B. apply Rnot_lt_le. intro L.
  pose proof (coord_order _ _ _ _ P X Fa V E (PSSGround.successor _ _ A Fa L)).
  lra.
Qed.

Lemma north p q d e px pz vx vz :
  finite_position p -> finite_position q -> small_speed d -> small_speed e ->
  993 <= real32 p -> real32 q <= -5614 ->
  Float32.cmp Clt (distance (coord p d) (coord q e)) (single_int (-50)) = true ->
  finite_position px -> finite_position pz -> small_speed vx -> small_speed vz ->
  real32 p <= real32 px -> real32 pz <= real32 q ->
  gate px pz vx vz = true -> real32 (coord px vx) <= 919 ->
  real32 d <= real32 vx -> real32 e < real32 vz.
Proof.
  intros P Q D E X Zs C U W V T B G H R I.
  apply Rnot_le_lt. intro J.
  pose proof (coord_order _ _ _ _ P U (proj1 D) (proj1 V) B I) as L.
  pose proof (coord_order _ _ _ _ W Q (proj1 T) (proj1 E) G J) as M.
  destruct (coordinate _ _ P D) as [Fd Ad].
  destruct (coordinate _ _ Q E) as [Fe Ae].
  destruct (coordinate _ _ W T) as [Fz Az].
  pose proof (proj1 (coordinate _ _ U V)) as Fx.
  unfold expected, rate, err in Ad, Ae, Az.
  destruct D as [_ D]. destruct E as [_ E]. destruct W as [_ W]. destruct T as [_ T].
  destruct (plane_order _ _ _ _ Fx Fz Fd Fe ltac:(lra) R ltac:(lra) ltac:(lra) L M)
    as [F [F' K]].
  destruct (exact_int (-50) ltac:(lia)) as [_ F5].
  apply (proj1 (lt_float _ _ F' F5)) in C.
  assert (A := Rle_lt_trans _ _ _ K C).
  apply (proj2 (lt_float _ _ F F5)) in A.
  unfold gate in H. rewrite A, orb_true_r in H. discriminate.
Qed.

Definition cost a b := real32 a * real32 a + real32 b * real32 b.
Definition support a b x z := real32 a * x + real32 b * z.

Lemma support_bound a b vx vz :
  cost a b <= support a b (real32 vx) (real32 vz) ->
  magnitude a b <= magnitude vx vz.
Proof.
  unfold cost, support, magnitude. intro H.
  pose proof (Rle_0_sqr (real32 vx - real32 a)) as X.
  pose proof (Rle_0_sqr (real32 vz - real32 b)) as Zs.
  unfold Rsqr in X, Zs. apply sqrt_le_1_alt. nra.
Qed.

(** A supporting line away from the discrete threshold. The gate need
    only provide the same two inequalities as in [limits]. *)
Definition far p q a b d :=
  forall x z vx vz : R,
    real32 p + rate * vx - err <= x <= 919 ->
    z <= real32 q + rate * vz + err ->
    -50 <= -15676908/33554432*x + 14833530/16777216*z + 10918045/2048 + /512 ->
    vx < real32 d -> cost a b <= support a b vx vz.

Definition minimum p q a b :=
  finite_position p /\ finite_position q /\ small_speed a /\ small_speed b /\
  gate p q a b = true /\
  forall px pz vx vz, finite_position px -> finite_position pz ->
  small_speed vx -> small_speed vz -> real32 p <= real32 px -> real32 pz <= real32 q ->
  gate px pz vx vz = true ->
  real32 vx <= real32 a /\ magnitude a b <= magnitude vx vz.

Lemma establish p q a b d e :
  finite_position p -> finite_position q -> small_speed a -> small_speed b ->
  small_speed d -> small_speed e ->
  993 <= real32 p -> real32 q <= -5614 -> real32 a <= 0 -> 0 <= real32 b ->
  finite32 (PSSGround.following a) -> finite32 (PSSGround.following e) ->
  real32 (PSSGround.following e) = real32 b ->
  gate p q a b = true ->
  Float32.cmp Clt (single_int 919) (coord p (PSSGround.following a)) = true ->
  Float32.cmp Clt (distance (coord p d) (coord q e)) (single_int (-50)) = true ->
  far p q a b d -> minimum p q a b.
Proof.
  intros P Q A B D E X Zs Ax Bz Fa Fe Eb C I J K.
  refine (conj P (conj Q (conj A (conj B (conj C _))))).
  intros px pz vx vz U W V T S L H.
  destruct (limits _ _ _ _ U W V T ltac:(lra) ltac:(lra) H) as [[O R] [N Y]].
  pose proof (west _ _ _ _ P (proj1 A) Fa I U (proj1 V) S R) as M.
  split; [exact M|]. apply support_bound.
  destruct (Rle_lt_dec (real32 d) (real32 vx)) as [G|G].
  - pose proof (north _ _ _ _ _ _ _ _ P Q D E X Zs J U W V T S L H R G) as Hn.
    pose proof (PSSGround.successor _ _ (proj1 E) Fe Hn) as F.
    rewrite Eb in F. unfold cost, support. nra.
  - unfold expected in O, N. unfold scalar_value in Y.
    exact (K (real32 (coord px vx)) (real32 (coord pz vz)) (real32 vx) (real32 vz)
      ltac:(lra) ltac:(lra) Y G).
Qed.

(** In each case d extends 113 binary32 values farther west than the
    selected X velocity. Within this interval even the most westerly
    point fails the plane at the predecessor e of the selected Z
    velocity. Farther west the projection already forces a higher cost. *)
Ltac certify xcut zcut P Q A B D E :=
  apply establish with (d:=xcut) (e:=zcut);
    [ split; [vm_compute; reflexivity|rewrite P; lra]
    | split; [vm_compute; reflexivity|rewrite Q; lra]
    | split; [vm_compute; reflexivity|rewrite A; lra]
    | split; [vm_compute; reflexivity|rewrite B; lra]
    | split; [vm_compute; reflexivity|rewrite D; lra]
    | split; [vm_compute; reflexivity|rewrite E; lra]
    | rewrite P; lra | rewrite Q; lra | rewrite A; lra | rewrite B; lra
    | vm_compute; reflexivity | vm_compute; reflexivity
    | apply f_equal; match goal with |- ?l = ?r =>
        rewrite <- (Float32.of_to_bits l), <- (Float32.of_to_bits r);
        apply f_equal; vm_compute; reflexivity end
    | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
    | unfold far, cost, support, rate, err; rewrite P, Q, A, B, D; intros; lra ].

Definition road_minimum :=
  minimum (single_int 993) (single_int (-5614)) (word 3281419001) (word 1113245228).
Definition corner_minimum :=
  minimum (word 1148768191) (word 3316612844) (word 3281718327) (word 1115233847).

Lemma road_exact : road_minimum.
Proof.
  unfold road_minimum.
  pose proof (proj1 (exact_int 993 ltac:(lia))) as P.
  pose proof (proj1 (exact_int (-5614) ltac:(lia))) as Q.
  assert (A : real32 (word 3281419001) = -9861881/32768) by reflexivity.
  assert (B : real32 (word 1113245228) = 14337580/262144) by reflexivity.
  assert (D : real32 (word 3281419114) = -9861994/32768) by reflexivity.
  assert (E : real32 (word 1113245227) = 14337579/262144) by reflexivity.
  certify (word 3281419114) (word 1113245227) P Q A B D E.
Qed.

Lemma corner_exact : corner_minimum.
Proof.
  unfold corner_minimum.
  assert (P : real32 (word 1148768191) = 16306111/16384) by reflexivity.
  assert (Q : real32 (word 3316612844) = -11501292/2048) by reflexivity.
  assert (A : real32 (word 3281718327) = -10161207/32768) by reflexivity.
  assert (B : real32 (word 1115233847) = 16326199/262144) by reflexivity.
  assert (D : real32 (word 3281718440) = -10161320/32768) by reflexivity.
  assert (E : real32 (word 1115233846) = 16326198/262144) by reflexivity.
  certify (word 3281718440) (word 1115233846) P Q A B D E.
Qed.

Definition boundary :=
  road_minimum /\ corner_minimum /\
  source = true /\ road_bound /\ corner_bound /\
  gate (single_int 993) (single_int (-5614)) (word 3281419043) (word 1113246401) = true /\
  gate (word 1148768191) (word 3316612844) (word 3281718477) (word 1115466760) = true.

Theorem checked : boundary.
Proof.
  split; [exact road_exact|]. split; [exact corner_exact|].
  refine (conj source_checked (conj road (conj corner _))).
  split; vm_compute; reflexivity.
Qed.
End T11Ground.
