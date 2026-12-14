(** Two ordinary backward updates in freefall, followed by the
    landing slide on 982. The second sideways term replaces the first. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require us_mario_actions_airborne jp_mario_actions_airborne
  us_math_util jp_math_util.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982.
Import ListNotations ChargeLimit.
Local Open Scope R_scope.
Module Delayed982.

Definition drag := word 1051931443.
Definition force := word 1069547520.
Definition approach fun_id field (s : statement) :=
  match s with
  | Ssequence (Ssequence (Sset a (Efield _ x _))
      (Scall (Some out) (Evar fn _)
        [Etempvar b _; Econst_single c _; Econst_single d _; Econst_single e _]))
      (Sassign (Efield _ y _) (Etempvar r _)) =>
    Pos.eqb fn fun_id && Pos.eqb x field && Pos.eqb y field &&
    Pos.eqb a b && Pos.eqb out r && FrontData.same c (single_int 0) &&
    FrontData.same d drag && FrontData.same e drag
  | _ => false
  end.
Definition toward cur inc (s : statement) :=
  match s with
  | Sset a (Ebinop Oadd (Etempvar b _) (Etempvar c _) _) =>
      Pos.eqb a cur && Pos.eqb b cur && Pos.eqb c inc
  | _ => false
  end.
Definition backward field (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ f _))
    (Sifthenelse (Ebinop Olt (Etempvar b _) (Eunop Oneg (Econst_single k _) _) _)
      (Ssequence (Sset c (Efield _ g _))
        (Sassign (Efield _ h _) (Ebinop Oadd (Etempvar d _) (Econst_single l _) _))) Sskip) =>
    Pos.eqb f field && Pos.eqb g field && Pos.eqb h field &&
    Pos.eqb a b && Pos.eqb c d && FrontData.same k (single_int 16) &&
    FrontData.same l (single_int 2)
  | _ => false
  end.
Definition controls field mag side (s : statement) :=
  match s with
  | Ssequence
    (Ssequence (Sset a (Efield _ f _))
      (Ssequence (Sset b (Ederef _ _))
       (Sassign (Efield _ g _) (Ebinop Oadd (Etempvar c _)
        (Ebinop Omul (Ebinop Omul (Etempvar m _) (Etempvar d _) _) (Econst_single k _) _) _))))
    (Ssequence (Sset e (Ederef _ _))
      (Sset h (Ebinop Omul (Ebinop Omul (Etempvar n _) (Etempvar i _) _) (Econst_single l _) _))) =>
    Pos.eqb f field && Pos.eqb g field && Pos.eqb a c && Pos.eqb b d &&
    Pos.eqb m mag && Pos.eqb n mag && Pos.eqb h side && Pos.eqb e i &&
    FrontData.same k force && FrontData.same l (single_int 10)
  | _ => false
  end.
Definition velocity field dst (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ f _)) (Ssequence _
    (Ssequence (Sset b (Ederef _ _))
      (Sassign (Efield _ g _) (Ebinop Omul (Etempvar c _) (Etempvar d _) _)))) =>
    Pos.eqb f field && Pos.eqb g dst && Pos.eqb a c && Pos.eqb b d
  | _ => false
  end.
Definition cross_term side dst (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ f _)) (Ssequence _
    (Ssequence (Sset b (Ederef _ _))
      (Sassign (Efield _ g _) (Ebinop Oadd (Etempvar c _)
        (Ebinop Omul (Etempvar e _) (Etempvar d _) _) _)))) =>
    Pos.eqb f dst && Pos.eqb g dst && Pos.eqb a c && Pos.eqb b d && Pos.eqb e side
  | _ => false
  end.
Definition code fn field mag side sx sz body :=
  occurs (approach fn field) body && occurs (backward field) body &&
  occurs (controls field mag side) body &&
  forallb (fun dst => occurs (velocity field dst) body &&
                       occurs (cross_term side dst) body) [sx;sz].
Module USCode.
Import us_mario_actions_airborne.
Definition ok := code _approach_f32 _forwardVel _intendedMag _sidewaysSpeed _slideVelX _slideVelZ
  (fn_body f_update_air_without_turn) &&
  occurs (toward us_math_util._current us_math_util._inc) (fn_body us_math_util.f_approach_f32).
End USCode.
Module JPCode.
Import jp_mario_actions_airborne.
Definition ok := code _approach_f32 _forwardVel _intendedMag _sidewaysSpeed _slideVelX _slideVelZ
  (fn_body f_update_air_without_turn) &&
  occurs (toward jp_math_util._current jp_math_util._inc) (fn_body jp_math_util.f_approach_f32).
End JPCode.
Definition source := USCode.ok && JPCode.ok.
Lemma source_checked : source = true.
Proof. vm_compute. reflexivity. Qed.

(** q is the rounded product of normalized stick magnitude and
    relative cosine, or zero on a neutral update. *)
Definition unit v := finite32 v /\ -1 <= real32 v <= 1.
Definition air v q :=
  Float32.add (Float32.add (Float32.add v drag) (Float32.mul q force)) (single_int 2).
Definition side_step t := Float32.mul t (single_int 10).
Definition component v s u w := Float32.add (Float32.mul v u) (Float32.mul s w).

Lemma plus x y : finite32 x -> finite32 y ->
  -1024 <= real32 x + real32 y <= 1024 ->
  finite32 (Float32.add x y) /\
  -/16384 <= real32 (Float32.add x y) - (real32 x + real32 y) <= /16384.
Proof.
  intros X Y B. destruct (add_small _ _ 1 X Y ltac:(lia) ltac:(pose proof huge_size; lra))
    as [F [E _]]. split; [exact F|rewrite E; now apply r10].
Qed.
Lemma times x y : finite32 x -> finite32 y ->
  -1024 <= real32 x * real32 y <= 1024 ->
  finite32 (Float32.mul x y) /\
  -/16384 <= real32 (Float32.mul x y) - real32 x * real32 y <= /16384.
Proof.
  intros X Y B. destruct (mult _ _ X Y ltac:(lra)) as [F E].
  split; [exact F|rewrite E; now apply r10].
Qed.

Lemma one v q : finite32 v -> -402 <= real32 v <= -20 -> unit q ->
  finite32 (air v q) /\
  8497/10000 <= real32 (air v q) - real32 v <= 3851/1000.
Proof.
  intros F V [G Q].
  assert (D : real32 drag = 11744051 / 33554432) by reflexivity.
  assert (A : real32 force = 12582912 / 8388608) by reflexivity.
  destruct (exact_int 2 ltac:(lia)) as [T Ft].
  destruct (plus v drag F ltac:(vm_compute; reflexivity) ltac:(lra)) as [Fa B].
  destruct (times q force G ltac:(vm_compute; reflexivity) ltac:(rewrite A; lra)) as [Fb C].
  rewrite A in C.
  destruct (plus _ _ Fa Fb ltac:(lra)) as [Fc E].
  destruct (plus _ _ Fc Ft ltac:(lra)) as [Fd U].
  split; [exact Fd|unfold air; lra].
Qed.

Lemma direction v s u w :
  finite32 v -> -400 <= real32 v <= 400 -> finite32 s -> -11 <= real32 s <= 11 ->
  unit u -> unit w -> small_speed (component v s u w) /\
  -2/10000 <= real32 (component v s u w) - (real32 v * real32 u + real32 s * real32 w) <= 2/10000.
Proof.
  intros F V G L [A U] [B W].
  assert (P : -400 <= real32 v * real32 u <= 400) by nra.
  assert (Q : -11 <= real32 s * real32 w <= 11) by nra.
  destruct (times _ _ F A ltac:(lra)) as [Fi I].
  destruct (times _ _ G B ltac:(lra)) as [Fj J].
  destruct (plus _ _ Fi Fj ltac:(lra)) as [Fk K].
  unfold component. split; [split; [exact Fk|lra]|lra].
Qed.

Definition aligned u w :=
  unit u /\ unit w /\ squares (real32 u) (real32 w) <= 1000001/1000000.

Lemma on_landing v t u w :
  finite32 v -> -399427/1000 <= real32 v <= 0 -> unit t -> aligned u w ->
  let s := side_step t in
  let x := component v s u w in let z := component v s w (Float32.neg u) in
  real32 (speed32 x z) <= 399554/1000.
Proof.
  intros F V [G T] [U [W R]] s x z.
  destruct (exact_int 10 ltac:(lia)) as [K H].
  destruct (times _ _ G H ltac:(rewrite K; lra)) as [Fs S].
  change (finite32 s) in Fs.
  change (-/16384 <= real32 s - real32 t * real32 (single_int 10) <= /16384) in S.
  rewrite K in S.
  assert (L : -10001/1000 <= real32 s <= 10001/1000) by lra.
  assert (B : squares (real32 v) (real32 s) <= 159642)
    by (unfold squares; clear - V L; nra).
  assert (N : unit (Float32.neg u)).
  { destruct U as [Fu Y]. split; [now apply neg_finite|rewrite neg_value; lra]. }
  destruct (direction _ _ _ _ F ltac:(lra) Fs ltac:(lra) U W) as [X A].
  destruct (direction _ _ _ _ F ltac:(lra) Fs ltac:(lra) W N) as [Zs C].
  rewrite neg_value in C. fold x in A, X. fold z in C, Zs.
  assert (D : disc (real32 v * real32 u + real32 s * real32 w)
                   (real32 v * real32 w + real32 s * (-real32 u)) (3995525/10000)).
  { apply disc_of; [lra|].
    assert (P : squares (real32 v) (real32 s) * squares (real32 u) (real32 w)
                <= 159642 * (1000001/1000000)).
    { apply Rmult_le_compat; try assumption; unfold squares; nra. }
    clear - P. unfold squares in *. nra. }
  assert (E : disc (real32 x) (real32 z) (399553/1000)).
  { intros a b J. specialize (D a b J).
    assert (M : -1 <= a <= 1 /\ -1 <= b <= 1) by (unfold squares in J; nra).
    clear - A C M D. nra. }
  pose proof (disc_inv _ _ _ E) as Y.
  pose proof (proj2 (speed_err x z X Zs)) as P. clear - Y P. nra.
Qed.

Definition delayed v :=
  forall q1 q2 t u w a b si co loss, unit q1 -> unit q2 -> unit t -> aligned u w ->
    let fwd := air (air v q1) q2 in
    let s := side_step t in
    let x := component fwd s u w in let z := component fwd s w (Float32.neg u) in
    regular x z a b si co loss ->
    real32 (release East x z a b si co loss) < 400678/1000.

Lemma two v : finite32 v -> -401126/1000 <= real32 v <= -300 -> delayed v.
Proof.
  intros F V q1 q2 t u w a b si co loss Q R T A fwd s x z G.
  destruct (one _ _ F ltac:(lra) Q) as [Fi I].
  destruct (one _ _ Fi ltac:(lra) R) as [Fj J].
  fold fwd in Fj, J.
  pose proof (on_landing _ _ _ _ Fj ltac:(lra) T A) as H.
  change (real32 (speed32 x z) <= 399554/1000) in H.
  pose proof (final_bound East _ _ _ _ _ _ _ G ltac:(lra)) as K.
  unfold gain_cap in K. lra.
Qed.

Definition ordinary :=
  forall x z m t f b si co,
    reset x z -> -28 <= real32 x <= 0 -> 300 <= real32 (speed32 x z) ->
    Oblique982.stick m t f -> real32 si <= 0 ->
    let a := Oblique982.rot x z m t in let loss := Oblique982.factor m f in
    regular x z a b si co loss ->
    Oblique982.outward x z a b si loss ->
    let r := release East x z a b si co loss in
    300 <= real32 r -> delayed (Float32.neg r).

Lemma ordinary_checked : ordinary.
Proof.
  intros x z m t f b si co X Zs O T S a loss G J r H.
  pose proof (proj1 (Oblique982.cost_checked _ _ _ _ _ _ _ _ X Zs O T S G J)) as U.
  change (real32 r < 401126/1000) in U. apply two.
  - apply neg_finite. apply notzero. lra.
  - rewrite neg_value. lra.
Qed.

Definition boundary := source = true /\ ordinary /\
    forall v, finite32 v -> -401126/1000 <= real32 v <= -300 -> delayed v.
Theorem checked : boundary.
Proof. exact (conj source_checked (conj ordinary_checked two)). Qed.
End Delayed982.
