(** After the second bounce and the 1191 turn. We only test the
    uncorrected grounded quarter-step. A previous overlap is allowed.
    No claim that a run must return to either of these triangles. *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate Mesh FloorWindow AxisSpeed
  GroundSource GroundSpeed SlideSpeed FrontData T11Ground T11Pair T11Post
  T11Floor T11Neighbors ChargeLimit.

Module Return1502.
Import T11Ground T11Neighbors.
Local Open Scope R_scope.

(** Two necessary tests only. A 903 correction needs both even if the
    subsequent push on 1038 would not send Mario past the end of 903. *)
Definition probe903 x z :=
  negb (Float32.cmp Clt (single_int 919) x ||
        Float32.cmp Clt (distance x z) (single_int (-50))).

Lemma east p q : PSSWindow.passes (T11Floor.index p) (T11Floor.index q) road3 ->
  993 <= real32 p.
Proof.
  intro H.
  assert (B : (993 <= T11Floor.index p)%Z).
  { cbv [PSSWindow.passes road3 PSSWindow.det] in H. lia. }
  assert (V : 0 <= real32 p).
  { apply Rnot_lt_le. intro T.
    pose proof (Ztrunc_le _ (IZR 0) (Rlt_le _ _ T)) as D.
    rewrite Ztrunc_IZR in D. unfold T11Floor.index in B. lia. }
  apply IZR_le in B. unfold T11Floor.index in B.
  rewrite Ztrunc_floor in B by exact V.
  pose proof (Zfloor_lb (real32 p)). lra.
Qed.

Lemma projection u v :
  u*u + v*v <= (973/5)*(973/5) ->
  337*v - 184*u <= 74720.
Proof.
  intro H. pose proof (Rle_0_sqr (337*u+184*v)) as K.
  unfold Rsqr in K. nra.
Qed.

Lemma short p q g a b :
  finite_position p -> finite_position q ->
  neighbor (T11Floor.index p) (T11Floor.index q) g ->
  finite32 a -> finite32 b -> cost a b <= (973/5)*(973/5) ->
  probe903 (move g p a) (move g q b) = false.
Proof.
  intros P Q H A B M. unfold cost in M.
  assert (Va : -195 <= real32 a <= 195) by nra.
  assert (Vb : -195 <= real32 b <= 195) by nra.
  destruct (where_start _ _ _ H) as [X [Zs [_ V]]].
  assert (G : g = g2 \/ g = g3) by (destruct H as [[_ H]|[_ H]]; auto).
  destruct (step g p a G P ltac:(split; [assumption|lra])) as [Fx R].
  destruct (step g q b G Q ltac:(split; [assumption|lra])) as [Fz S].
  unfold err in R,S.
  set (x := move g p a) in *. set (z := move g q b) in *.
  unfold probe903.
  destruct (Float32.cmp Clt (single_int 919) x) eqn:E; [reflexivity|].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  assert (C : real32 x <= 919).
  { apply Rnot_lt_le. intro U. rewrite <- R9 in U.
    apply (proj2 (lt_float _ _ F9 Fx)) in U. congruence. }
  assert (Y : real32 g = 16290045/16777216).
  { destruct H as [[_ J]|[H J]].
    - rewrite J. reflexivity.
    - assert (D : real32 g = 16417491/16777216) by (rewrite J; reflexivity).
      rewrite D in R. pose proof (east _ _ H). exfalso. lra. }
  rewrite Y in R,S. specialize (V ltac:(lra)).
  pose proof (projection _ _ M) as W.
  assert (K : 337*(real32 z+5614) <= 184*(real32 x-993) +
      (16290045/16777216)/4*74720 + 521*(17/32768)) by lra.
  assert (N : real32 nx = -15676908 / 33554432) by reflexivity.
  assert (O : real32 origin = 10918045 / 2048) by reflexivity.
  assert (L : real32 nz = 14833530 / 16777216) by reflexivity.
  destruct (T11Post.offset13 nx nz origin x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite N; lra) ltac:(rewrite L; lra) ltac:(rewrite N,L,O; lra)) as [Fd T].
  fold (distance x z) in Fd,T. rewrite N,L,O in T.
  destruct (exact_int (-50) ltac:(lia)) as [R5 F5].
  assert (D : real32 (distance x z) < real32 (single_int (-50))).
  { clear - K C T R5. lra. }
  apply (proj2 (lt_float _ _ Fd F5)) in D. rewrite D. reflexivity.
Qed.

(** The closest replay instead comes back on 1510. No restriction on
    the Z component is needed to test the east end of the wall. *)
Definition from1510 :=
  forall p q a z, finite_position p -> T11Floor.on_floor p q ->
  small_speed a -> probe903 (coord p a) z = true ->
  real32 a < -30095/100 /\
  (993004/1000 <= real32 p -> real32 a < -30097/100).

Lemma corner : from1510.
Proof.
  intros p q a z P H A E. unfold probe903 in E.
  apply negb_true_iff in E. apply orb_false_iff in E as [C _].
  destruct (coordinate _ _ P A) as [Fx R].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  assert (U : real32 (coord p a) <= 919).
  { apply Rnot_lt_le. intro V. rewrite <- R9 in V.
    apply (proj2 (lt_float _ _ F9 Fx)) in V. congruence. }
  assert (X : 993 <= real32 p).
  { destruct (Rlt_dec (real32 p) 995) as [J|J]; [exact (proj1 (T11Floor.slot _ _ H J))|lra]. }
  unfold expected, rate, err in R. split; [lra|intro; lra].
Qed.

Definition boundary :=
  from1510 /\
  forall p q g a b, finite_position p -> finite_position q ->
  neighbor (T11Floor.index p) (T11Floor.index q) g ->
  finite32 a -> finite32 b ->
  probe903 (move g p a) (move g q b) = true ->
  (973/5)*(973/5) < cost a b /\
  (small_speed a -> small_speed b -> 389/2 < Rabs (real32 (speed32 a b))).

Theorem checked : boundary.
Proof.
  split; [exact corner|].
  intros p q g a b P Q H A B E.
  assert (L : (973/5)*(973/5) < cost a b).
  { apply Rnot_le_lt. intro J. rewrite (short _ _ _ _ _ P Q H A B J) in E. discriminate. }
  split; [exact L|]. intros U V.
  destruct (ChargeLimit.speed_err _ _ U V) as [_ W].
  unfold ChargeLimit.squares in W. unfold cost in L.
  apply Rnot_le_lt. intro K. apply Rabs_le_inv in K. nra.
Qed.
End Return1502.

Theorem return_1502_checked : Return1502.boundary.
Proof. exact Return1502.checked. Qed.
