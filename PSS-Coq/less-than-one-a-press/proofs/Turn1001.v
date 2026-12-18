(** Can the final 1001 route keep reflecting all the way to T11?
    These are ordinary sign-changing turns with no intervening
    reassignment of yaw. The result allows any initial heading. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import Core.
From compcert Require Import AST Floats Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
  SlideSpeed T11Ground T11Facing T11Floor EarlyGround EastTurn SecondTurn Shortcut1194.
Import ListNotations T11Ground EastTurn SecondTurn.

Module Turn1001.
Local Open Scope Z_scope.

Definition shape d table :=
  map (EastTurn.yaw d table) [997;1001;1197;1198;1191;1189;1190] =
  map (@Some Z) [-27572;-27572;7037;7037;-6135;-10825;-10825].

Definition tail i j k h := turns 7037 i j /\ turns (-6135) j k /\ turns (-10825) k h.

(** Even without 1001 the proposed launch sector and its opposite
    force a glancing hit at 1198. *)
Lemma three i j k h : tail i j k h ->
  forall a, -16384 <= a <= -13266 -> h <> a /\ h <> a + 32768.
Proof.
  intros [[G B] [[_ C] [_ D]]] a H. unfold passes in G.
  unfold bounce,turn in B,C,D.
  destruct (short_spec (7037-i)) as [U [p P]].
  destruct (short_spec (7037-(i-7037))) as [_ [q Q]].
  destruct (short_spec (-6135-(j- -6135))) as [_ [r R]].
  destruct (short_spec (-10825-(k- -10825))) as [_ [s S]].
  assert (M : short (7037-i) = h + 2343 + 65536*(p-q+r-s)) by lia.
  split; intro E; apply G; lia.
Qed.

Lemma four f i j k h :
  turns (-27572) f i -> tail i j k h ->
  -32768 <= h <= 32767 /\
  (h <= -21344 \/ -11424 <= h <= 11424 \/ 21344 <= h).
Proof.
  intros [G A] [[_ B] [[_ C] [_ D]]].
  unfold passes in G. unfold bounce,turn in A,B,C,D.
  destruct (short_spec (-27572-f)) as [U [p P]].
  destruct (short_spec (-27572-(f- -27572))) as [_ [n N]].
  destruct (short_spec (7037-(i-7037))) as [_ [q Q]].
  destruct (short_spec (-6135-(j- -6135))) as [_ [r R]].
  destruct (short_spec (-10825-(k- -10825))) as [V [s S]].
  assert (M : short (-27572-f) + h = -33270 + 65536*(p-n+q-r+s+1)) by lia.
  split; [lia|].
  destruct (Z_le_dec h (-21344)); [lia|].
  destruct (Z_le_dec (-11424) h); [|exfalso; apply G; lia].
  destruct (Z_le_dec h 11424); [lia|].
  destruct (Z_le_dec 21344 h); [lia|exfalso; apply G; lia].
Qed.

Definition slot h := (if h <? 0 then 65536+h else h)/16.
Definition limit := word 1063491994.
Definition test e := match e with
  | Init_float32 a =>
    T11Facing.bounded a && negb (Float32.cmp Clt a (Float32.neg limit)) &&
      negb (Float32.cmp Clt limit a)
  | _ => false end.
Definition tables d :=
  Shortcut1194.sector d test 0 715 /\
  Shortcut1194.sector d test 1334 1429 /\
  Shortcut1194.sector d test 3382 714.

Lemma entry d f i j k h a :
  tables d -> turns (-27572) f i -> tail i j k h ->
  nth_error d (Z.to_nat (slot h)) = Some (Init_float32 a) ->
  test (Init_float32 a) = true.
Proof.
  intros [L [M R]] A B E.
  destruct (four _ _ _ _ _ A B) as [U V].
  assert (S : 0 <= slot h <= 714 \/ 1334 <= slot h <= 2762 \/ 3382 <= slot h <= 4095).
  { unfold slot. destruct (h <? 0) eqn:F; [apply Z.ltb_lt in F|apply Z.ltb_ge in F];
      pose proof (Z.div_mod (65536+h) 16 ltac:(lia));
      pose proof (Z.mod_pos_bound (65536+h) 16 ltac:(lia));
      pose proof (Z.div_mod h 16 ltac:(lia));
      pose proof (Z.mod_pos_bound h 16 ltac:(lia)); lia. }
  destruct S as [S|[S|S]].
  - exact (Shortcut1194.use_sector _ _ _ _ _ _ L E ltac:(lia)).
  - exact (Shortcut1194.use_sector _ _ _ _ _ _ M E ltac:(lia)).
  - exact (Shortcut1194.use_sector _ _ _ _ _ _ R E ltac:(lia)).
Qed.

Local Open Scope R_scope.
Definition misses d := forall f i j k h a p s,
  turns (-27572) f i -> tail i j k h ->
  nth_error d (Z.to_nat (slot h)) = Some (Init_float32 a) ->
  finite_position p -> 993 <= real32 p ->
  finite32 s -> Rabs (real32 s) <= 677/2 ->
  919 < real32 (coord p (Float32.mul a s)).

Lemma miss d : tables d -> misses d.
Proof.
  intros T f i j k h a p s F H E P X S R.
  pose proof (entry _ _ _ _ _ _ _ T F H E) as V.
  unfold test in V. rewrite !andb_true_iff, !negb_true_iff in V.
  destruct V as [[U L] W].
  destruct (T11Facing.unit _ U) as [Fa A].
  assert (Fc : finite32 limit) by (vm_compute; reflexivity).
  pose proof (T11Facing.no_lt _ _ Fa (neg_finite _ Fc) L) as N.
  pose proof (T11Facing.no_lt _ _ Fc Fa W) as M.
  rewrite neg_value in N.
  assert (B : real32 limit = 14915994/16777216) by reflexivity.
  apply Rabs_le_inv in R.
  assert (D : small_speed s) by (split; [assumption|lra]).
  destruct (T11Facing.product _ _ Fa A D) as [Va Ea].
  destruct (coordinate _ _ P Va) as [_ [Y _]].
  assert (J : -301 <= real32 a * real32 s <= 301)
    by (destruct (Rle_dec 0 (real32 s)); nra).
  assert (K : -(14915994/16777216)*(677/2) <= real32 a * real32 s)
    by (destruct (Rle_dec 0 (real32 s)); nra).
  pose proof (round13 (real32 a * real32 s) ltac:(lra)).
  unfold expected, rate, err in Y. lra.
Qed.

Definition boundary :=
  shape EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  shape EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  (forall i j k h, tail i j k h ->
     forall a, (-16384 <= a <= -13266)%Z -> h <> a /\ h <> (a+32768)%Z) /\
  misses T11Facing.jp /\ misses T11Facing.us.

Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact three|]. split; apply miss; unfold tables; repeat split; vm_compute; reflexivity.
Qed.
End Turn1001.
