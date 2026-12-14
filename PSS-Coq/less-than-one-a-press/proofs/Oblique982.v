(** On the ordinary 982 slide, buying eastward motion after a westward
    return also reduces the loss factor. Use the same stick in both
    expressions. No claim about reaching this branch in arbitrary play. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require us_mario_actions_moving jp_mario_actions_moving.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData SlideSpeed ChargeLimit.
Import ListNotations ChargeLimit.
Local Open Scope R_scope.
Module Oblique982.

Definition turn := word 1028443341.
Definition scale := word 1017370378.
Definition base := word 1065017672.
Definition rotation sx sz mag lateral (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ x _))
    (Ssequence (Sset b (Efield _ z _))
    (Ssequence (Sset c (Efield _ m _))
    (Sassign (Efield _ dst _)
      (Ebinop Oadd (Etempvar d _)
        (Ebinop Omul (Ebinop Omul (Ebinop Omul (Etempvar e _)
          (Ebinop Odiv (Etempvar f _) (Econst_single k _) _) _)
          (Etempvar h _) _) (Econst_single l _) _) _)))) =>
    Pos.eqb x sx && Pos.eqb dst sx && Pos.eqb z sz && Pos.eqb m mag &&
    Pos.eqb a d && Pos.eqb b e && Pos.eqb c f && Pos.eqb h lateral &&
    FrontData.same k (single_int 32) && FrontData.same l turn
  | _ => false
  end.
Definition slippery accel loss mag forward (s : statement) :=
  match s with
  | Sswitch _ (LScons (Some 19%Z)
    (Ssequence (Sset a (Econst_single boost _))
    (Ssequence (Ssequence (Sset b (Efield _ m _))
      (Sset dst (Ebinop Oadd (Ebinop Omul (Ebinop Omul
        (Ebinop Odiv (Etempvar c _) (Econst_single k _) _) (Etempvar f _) _)
        (Econst_single l _) _) (Econst_single j _) _))) Sbreak)) _) =>
    Pos.eqb a accel && Pos.eqb dst loss && Pos.eqb m mag && Pos.eqb f forward &&
    Pos.eqb b c && FrontData.same boost (single_int 10) &&
    FrontData.same k (single_int 32) && FrontData.same l scale && FrontData.same j base
  | _ => false
  end.
Module USCode.
Import us_mario_actions_moving.
Definition ok :=
  occurs (rotation _slideVelX _slideVelZ _intendedMag _sideward) (fn_body f_update_sliding) &&
  occurs (slippery _accel _lossFactor _intendedMag _forward) (fn_body f_update_sliding).
End USCode.
Module JPCode.
Import jp_mario_actions_moving.
Definition ok :=
  occurs (rotation _slideVelX _slideVelZ _intendedMag _sideward) (fn_body f_update_sliding) &&
  occurs (slippery _accel _lossFactor _intendedMag _forward) (fn_body f_update_sliding).
End JPCode.
Definition code := USCode.ok && JPCode.ok.
Lemma code_checked : code = true.
Proof. vm_compute. reflexivity. Qed.

(** m is the game result of dividing intendedMag by 32. *)
Definition rot x z m t :=
  Float32.add x (Float32.mul (Float32.mul (Float32.mul z m) t) turn).
Definition factor m f :=
  Float32.add (Float32.mul (Float32.mul m f) scale) base.
Definition stick m t f :=
  finite32 m /\ 0 <= real32 m <= 1 /\ finite32 t /\ finite32 f /\
  squares (real32 t) (real32 f) <= 10001/10000.

Lemma r1 x : -2 <= x <= 2 -> -/8388608 <= rn x - x <= /8388608.
Proof.
  intro B. pose proof (rounding x 1 B) as H.
  change (Rabs (rn x - x) <= /2 * /4194304) in H. apply Rabs_le_inv in H. lra.
Qed.

Lemma friction m t f : stick m t f ->
  95/100 <= real32 (factor m f) <= 10000015/10000000 - real32 t * real32 t / 100.
Proof.
  intros [Fm [M [Ft [Ff T]]]]. unfold squares in T.
  assert (A : -11/10 <= real32 f <= 11/10) by nra.
  assert (B : -11/10 <= real32 m * real32 f <= 11/10) by nra.
  assert (C : real32 m * real32 f <= 100005/100000 - real32 t * real32 t / 2).
  { pose proof (Rle_0_sqr (real32 f - 1)) as J. unfold Rsqr in J.
    destruct (Rle_dec 0 (real32 f)); nra. }
  destruct (mult m f Fm Ff ltac:(lra)) as [Fp P].
  pose proof (r1 (real32 m * real32 f) ltac:(lra)) as E.
  rewrite <- P in E.
  assert (S : real32 scale = 10737418/536870912) by reflexivity.
  assert (K : real32 base = 16441672/16777216) by reflexivity.
  destruct (mult _ scale Fp ltac:(vm_compute; reflexivity) ltac:(rewrite S; lra)) as [Fq Q].
  pose proof (r1 (real32 (Float32.mul m f)*real32 scale) ltac:(rewrite S; lra)) as G.
  rewrite <- Q in G. rewrite S in G.
  destruct (add_small _ base 1 Fq ltac:(vm_compute; reflexivity) ltac:(lia)
    ltac:(pose proof huge_size; lra)) as [Fu [U _]].
  pose proof (r1 (real32 (Float32.mul (Float32.mul m f) scale)+real32 base)
    ltac:(lra)) as H.
  rewrite <- U in H. unfold factor. nra.
Qed.


Lemma rotation_bound x z m t f : stick m t f -> finite32 x -> finite32 z ->
  -28 <= real32 x <= 0 -> 0 <= real32 z <= 400 + 1/4096 ->
  -1/1000 <= real32 (rot x z m t) ->
  real32 x * real32 x <= 4005/10 * (real32 t * real32 t) + 9/100.
Proof.
  intros [Fm [M [Ft [Ff T]]]] Fx Fz X Zs L.
  unfold squares in T. unfold rot in L.
  assert (C : real32 turn = 13421773/268435456) by reflexivity.
  assert (A : 0 <= real32 z * real32 m <= 400 + 1/4096) by nra.
  destruct (mult _ _ Fz Fm ltac:(lra)) as [Fp P].
  pose proof (r10 (real32 z * real32 m) ltac:(lra)) as E. rewrite <- P in E.
  assert (J : -10001/10000 <= real32 t <= 10001/10000) by nra.
  assert (B : -401 <= real32 (Float32.mul z m) * real32 t <= 401) by nra.
  destruct (mult _ _ Fp Ft ltac:(lra)) as [Fq Q].
  pose proof (r10 (real32 (Float32.mul z m) * real32 t) ltac:(lra)) as G.
  rewrite <- Q in G.
  destruct (mult _ turn Fq ltac:(vm_compute; reflexivity) ltac:(rewrite C; lra)) as [Fr R].
  pose proof (r10 (real32 (Float32.mul (Float32.mul z m) t) * real32 turn)
    ltac:(rewrite C; lra)) as K. rewrite <- R in K. rewrite C in K.
  destruct (add_small _ _ 1 Fx Fr ltac:(lia) ltac:(pose proof huge_size; lra)) as [Fu [U _]].
  pose proof (r10 (real32 x + real32 (Float32.mul (Float32.mul (Float32.mul z m) t) turn))
    ltac:(lra)) as H. rewrite <- U in H.
  destruct (Rle_dec 0 (real32 t)) as [Y|Y].
  - assert (W : -real32 x <= 2001/100 * real32 t + 2/1000) by nra.
    nra.
  - assert (W : -real32 x <= 2/1000) by nra. nra.
Qed.

(** The projection argument in ChargeLimit with the loss retained. *)
Lemma paid_disc loss si co a b t :
  finite32 loss -> 0 <= real32 loss <= 1 ->
  finite32 si -> finite32 co -> squares (real32 si) (real32 co) <= 10001/10000 ->
  finite32 a -> finite32 b -> disc (real32 a) (real32 b) t -> 0 <= t <= 402 ->
  let x := accelerate East loss si a in let z := accelerate East loss co b in
  small_speed x /\ small_speed z /\
  disc (real32 x) (real32 z) ((t + gain_cap East + 2/10000)*real32 loss + 4/10000).
Proof.
  intros Fl L Fi Fc Tr Fa Fb D T x z.
  pose proof (disc_inv _ _ _ D) as J.
  assert (Q : -402 <= real32 a <= 402 /\ -402 <= real32 b <= 402)
    by (unfold squares in J; nra).
  assert (K : -2 <= real32 si <= 2 /\ -2 <= real32 co <= 2)
    by (unfold squares in Tr; nra).
  destruct (accel_err East _ _ _ Fl L Fi (proj1 K) Fa (proj1 Q)) as [X Bx].
  destruct (accel_err East _ _ _ Fl L Fc (proj2 K) Fb (proj2 Q)) as [Zs Bz].
  split; [exact X|]. split; [exact Zs|].
  fold x in Bx. fold z in Bz.
  intros u v U. specialize (D u v U).
  assert (R : u*real32 si+v*real32 co <= 10001/10000).
  { apply disc_of; lra. }
  destruct (gain_ok East) as [_ [G H]].
  assert (P : u*(real32 a+real32 (gain East)*real32 si)
             +v*(real32 b+real32 (gain East)*real32 co) <= t+gain_cap East+2/10000) by nra.
  assert (M : -1 <= u <= 1 /\ -1 <= v <= 1) by (unfold squares in U; nra).
  pose proof (Rmult_le_compat_r _ _ _ (proj1 L) P) as W.
  clear - M W Bx Bz. nra.
Qed.

Definition outward x z a b si loss :=
  0 < real32 (accelerate East loss si (normed (speed32 x z) (speed32 a b) a)).

Lemma must_turn x z a b si co loss :
  regular x z a b si co loss -> 300 <= real32 (speed32 x z) <= 401 ->
  95/100 <= real32 loss -> real32 si <= 0 ->
  outward x z a b si loss -> -1/1000 <= real32 a.
Proof.
  intros [O [A [B [N [Fi [Fc [Tr [Fl L]]]]]]]] [Low High] K U J.
  destruct (normed_disc _ _ _ (conj O High) A B N) as [Fa [Fb D]].
  pose proof (disc_inv _ _ _ D) as R.
  assert (Y : -402 <= real32 (normed (speed32 x z) (speed32 a b) a) <= 402)
    by (unfold squares in R; nra).
  assert (T : -2 <= real32 si <= 2) by (unfold squares in Tr; nra).
  destruct (accel_err East _ _ _ Fl L Fi T Fa Y) as [_ M].
  destruct (gain_ok East) as [_ [G _]].
  destruct (speed_err _ _ A B) as [H _].
  destruct (normed_err _ _ _ (conj O High) (conj N H) A) as [_ Q].
  unfold outward in J.
  assert (W : -25/100000 <= real32 (normed (speed32 x z) (speed32 a b) a)).
  { clear - J M K L U G.
    assert (V : real32 (gain East) * real32 si <= 0) by nra. nra. }
  clear - W Q H N Low. nra.
Qed.

Lemma combine_bounds x z t old loss r :
  0 <= z <= 400 + 1/4096 ->
  x*x <= 4005/10 * (t*t) + 9/100 ->
  300 <= old <= 401 -> old*old - (x*x + z*z) <= /4 ->
  0 <= loss <= 1 -> loss <= 10000015/10000000 - t*t/100 ->
  let lim := ((old + 14/10000 + 11215/10000 + 2/10000)*loss + 4/10000) in
  r*r <= lim*lim + 1/4 ->
  r < 401126/1000 /\ (x <= -845/100 -> r < 40052/100).
Proof.
  intros Zs X O E L U lim R.
  assert (Q : old <= 4000007/10000 + 501/1000 * (t*t)).
  { pose proof (Rle_0_sqr (old-400)) as P. unfold Rsqr in P. nra. }
  assert (F : (old - 4000007/10000)*loss <= 501/1000 * (t*t)).
  { destruct (Rle_dec old (4000007/10000)); nra. }
  assert (J : 0 <= lim <= 401125/1000 - 35/10 * (t*t)).
  { unfold lim. nra. }
  split.
  - clear - R J. nra.
  - intro Y. assert (W : 178/1000 <= t*t) by nra. clear - R J W. nra.
Qed.

Definition cost :=
  forall x z m t f b si co,
    reset x z -> -28 <= real32 x <= 0 -> 300 <= real32 (speed32 x z) ->
    stick m t f -> real32 si <= 0 ->
    let a := rot x z m t in let loss := factor m f in
    regular x z a b si co loss ->
    outward x z a b si loss ->
    let r := real32 (release East x z a b si co loss) in
    r < 401126/1000 /\ (real32 x <= -845/100 -> r < 40052/100).

Lemma cost_checked : cost.
Proof.
  intros x z m t f b si co [Fx [Fz [N P]]] X O T S a loss H J r.
  destruct (axis_speed_maximum Lower) as [_ [_ [_ U]]].
  specialize (U _ Fz P). unfold ceiling in U.
  assert (V : small_speed x) by (split; [exact Fx|lra]).
  assert (W : small_speed z) by (split; [exact Fz|lra]).
  pose proof (proj2 (speed_err x z V W)) as E. unfold squares in E.
  assert (B : real32 (speed32 x z) <= 401) by nra.
  pose proof (friction _ _ _ T) as Y. fold loss in Y.
  pose proof (must_turn _ _ _ _ _ _ _ H (conj O B) (proj1 Y) S J) as K.
  pose proof (rotation_bound _ _ _ _ _ T Fx Fz X (conj N U) K) as G.
  destruct H as [Po [A [Zs [Q [Fi [Fc [Tr [Fl L]]]]]]]].
  destruct (normed_disc _ _ _ (conj Po B) A Zs Q) as [Fa [Fb D]].
  destruct (paid_disc _ _ _ _ _ _ Fl L Fi Fc Tr Fa Fb D ltac:(lra)) as [R [R' D']].
  pose proof (disc_inv _ _ _ D') as I.
  destruct (speed_err _ _ R R') as [_ E'].
  fold (release East x z a b si co loss) in E'. fold r in E'.
  apply (combine_bounds _ _ _ _ _ _ (conj N U) G (conj O B) (proj2 E) L (proj2 Y)).
  clear - I E'. unfold gain_cap in I. cbv zeta. lra.
Qed.

Definition boundary := code = true /\ cost.
Theorem checked : boundary.
Proof. exact (conj code_checked cost_checked). Qed.
End Oblique982.
