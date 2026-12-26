(** The unturned +19402 fall. Components and attempted quarter positions
    are binary32. A wall or action that changes facing or pushes back
    across the boundary requires separate analysis. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers Clight Cop.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed SlideSpeed
  ChargeLimit T11Ground T11Pair T11Facing Rail1177 AirSteering Return1191.
Import ListNotations.
Module Flight1191.
Module A := AirSteering.
Module G := T11Ground.
Module F := T11Facing.
Local Open Scope Z_scope.
Definition lookup d h :=
  nth_error (F.dirs d) (Z.to_nat ((h mod 65536)/16)).
Definition read_coeff d h m n :=
  match lookup d h with
  | Some (Init_float32 a, Init_float32 b) =>
      F.bounded a && F.bounded b &&
      match Rail1177.scaled a, Rail1177.scaled b with
      | Some x, Some z => (x =? m) && (z =? n)
      | _, _ => false end
  | _ => false end.
Definition coeff d :=
  read_coeff d 19402 64337500 (-19086266) &&
  read_coeff d (19402+16384) (-19086266) (-64337500).
Local Open Scope R_scope.
Lemma values d h m n a b :
  read_coeff d h m n = true ->
  lookup d h = Some (Init_float32 a, Init_float32 b) ->
  finite32 a /\ finite32 b /\ real32 a = IZR m / 67108864 /\ real32 b = IZR n / 67108864.
Proof.
  intros C H. unfold read_coeff in C. rewrite H in C.
  destruct (Rail1177.scaled a) as [x|] eqn:X; destruct (Rail1177.scaled b) as [z|] eqn:Y;
    repeat rewrite andb_true_iff in C; try solve [intuition discriminate].
  destruct C as [[U V] [L M]]. apply Z.eqb_eq in L,M. subst x z.
  exact (conj (proj1 (F.unit _ U)) (conj (proj1 (F.unit _ V))
    (conj (Rail1177.scaled_exact _ _ X) (Rail1177.scaled_exact _ _ Y)))).
Qed.

Definition velocity d v x z :=
  exists a b c e s,
    lookup d 19402 = Some (Init_float32 a, Init_float32 b) /\
    lookup d (19402+16384) = Some (Init_float32 c, Init_float32 e) /\
    finite32 s /\ -10 <= real32 s <= 10 /\
    x = A.component a c v s /\ z = A.component b e v s.
Definition cone d := forall v x z,
  velocity d v x z -> finite32 v -> 35 <= real32 v <= 512 ->
  finite32 x /\ finite32 z /\
  958/1000 * real32 v - 3 <= real32 x <= 495 /\
  -156 <= real32 z <= -3/10.
Lemma cone_ok d : coeff d = true -> cone d.
Proof.
  intros C v x z (a&b&c&e&s&D&E&S&L&X&Z0) V R. subst x z.
  apply andb_true_iff in C as [H I].
  destruct (values _ _ _ _ _ _ H D) as (Fa&Fb&Ra&Rb).
  destruct (values _ _ _ _ _ _ I E) as (Fc&Fe&Rc&Re).
  change (real32 a = 64337500/67108864) in Ra.
  change (real32 b = -19086266/67108864) in Rb.
  change (real32 c = -19086266/67108864) in Rc.
  change (real32 e = -64337500/67108864) in Re.
  destruct (G.mul13 _ _ V Fa ltac:(rewrite Ra; lra)) as [J [_ P]].
  destruct (G.mul13 _ _ V Fb ltac:(rewrite Rb; lra)) as [K [_ Q]].
  destruct (G.mul13 _ _ S Fc ltac:(rewrite Rc; lra)) as [U [_ T]].
  destruct (G.mul13 _ _ S Fe ltac:(rewrite Re; lra)) as [W [_ M]].
  rewrite Ra in P. rewrite Rb in Q. rewrite Rc in T. rewrite Re in M.
  destruct (G.plus13 _ _ J U ltac:(lra)) as [Fx [_ Bx]].
  destruct (G.plus13 _ _ K W ltac:(lra)) as [Fz [_ Bz]].
  split; [exact Fx|]. split; [exact Fz|]. unfold A.component. lra.
Qed.

Definition air p x := Float32.add p (Float32.div x (single_int 4)).
Lemma air_ok p x : finite32 p -> -8192 <= real32 p <= 8192 ->
  finite32 x -> -512 <= real32 x <= 512 ->
  finite32 (air p x) /\
  -1/50 <= real32 (air p x) - (real32 p+real32 x/4) <= 1/50.
Proof.
  intros P H X L. destruct (quarter _ X) as [U [V _]].
  pose proof (G.round8 (real32 x / 4) ltac:(lra)).
  pose proof huge_size.
  destruct (add_small _ _ 1 P U ltac:(lia) ltac:(lra)) as [S [B _]].
  pose proof (ChargeLimit.r18 (real32 p+real32 (Float32.div x (single_int 4))) ltac:(lra)).
  split; [exact S|]. unfold air. lra.
Qed.

(** A stopped quarter stays put. A completed quarter may get an
    arbitrary additional eastward and negative-Z push. *)
Definition stage d p q P Q :=
  finite32 p /\ finite32 q /\ -8192 <= real32 p <= 8192 /\ -8192 <= real32 q <= 8192 /\
  exists v x z, velocity d v x z /\ finite32 v /\ 35 <= real32 v <= 512 /\
    ((P=p /\ Q=q) \/ (real32 (air p x) <= real32 P /\ real32 Q <= real32 (air q z))).
Inductive chain d : float32 -> float32 -> float32 -> float32 -> Prop :=
| start : forall p q, chain d p q p q
| more : forall p q r s P Q, chain d p q r s -> stage d r s P Q -> chain d p q P Q.
Definition ordered d := forall p q P Q, chain d p q P Q ->
  real32 p <= real32 P /\ real32 Q <= real32 q.
Lemma ordered_ok d : cone d -> ordered d.
Proof.
  intros C p q P Q H. induction H as [p q|p q r s P Q H I T].
  - split; lra.
  - destruct T as (A0&B&U&W&v&x&z&D&V&R&[[E F0]|[E F0]]).
    + now subst.
    + destruct (C _ _ _ D V R) as (X&Z0&J&K).
      pose proof (air_ok _ _ A0 U X ltac:(lra)).
      pose proof (air_ok _ _ B W Z0 ltac:(lra)). lra.
Qed.

(** For a finite in-map wall query (including one projected quarter
    past the edge), even the actual 903 plane comparison rejects. *)
Lemma misses x z : finite32 x -> finite32 z ->
  1683 <= real32 x <= 9000 -> -9000 <= real32 z <= -6267 ->
  Float32.cmp Clt (G.distance x z) (single_int (-50)) = true.
Proof.
  intros X Z0 H I.
  assert (N : real32 G.nx = -15676908 / 33554432) by
    (change (-15676908 * /33554432 = -15676908 / 33554432); reflexivity).
  assert (P : real32 G.nz = 14833530 / 16777216) by
    (change (14833530 * /16777216 = 14833530 / 16777216); reflexivity).
  assert (O : real32 G.origin = 10918045 / 2048) by
    (change (10918045 * /2048 = 10918045 / 2048); reflexivity).
  destruct (G.mul13 G.nx x ltac:(vm_compute; reflexivity) X ltac:(rewrite N; lra)) as [A0 [_ L]].
  destruct (G.mul13 G.nz z ltac:(vm_compute; reflexivity) Z0 ltac:(rewrite P; lra)) as [C [_ M]].
  rewrite N in L. rewrite P in M. pose proof huge_size.
  destruct (add_small _ _ 1 A0 C ltac:(lia) ltac:(lra)) as [B [J _]].
  pose proof (ChargeLimit.r18 (real32 (Float32.mul G.nx x)+real32 (Float32.mul G.nz z)) ltac:(lra)).
  destruct (G.plus13 _ G.origin B ltac:(vm_compute; reflexivity) ltac:(lra)) as [D [_ Q]].
  destruct (exact_int (-50) ltac:(lia)) as [V F0].
  apply (proj2 (lt_float _ _ D F0)). rewrite V. lra.
Qed.
Definition excluded d := forall p q P Q,
  chain d p q P Q -> 1683 < real32 p -> real32 q < -6267 ->
  finite32 P -> finite32 Q -> real32 P <= 9000 -> -9000 <= real32 Q ->
  Float32.cmp Clt (G.distance P Q) (single_int (-50)) = true.
Lemma excluded_ok d : ordered d -> excluded d.
Proof.
  intros J p q P Q H B C D E U V. pose proof (J _ _ _ _ H).
  apply misses; try assumption; lra.
Qed.

(** The high-speed branch with no wind and drag threshold 32.
    Permit a normalized signed analog projection anywhere in [-1,1].
    The numeric literals are the follow-up subtraction and gain in
    update_air_without_turn. *)
Definition friction := word 1051931443.
Definition gain := word 1069547520.
Definition accel v c := Float32.add (Float32.sub v friction) (Float32.mul c gain).
Definition decay v c := Float32.sub (accel v c) (single_int 1).
Definition change_bound := forall v c,
  finite32 v -> 38 <= real32 v <= 512 -> finite32 c -> -1 <= real32 c <= 1 ->
  32 < real32 (accel v c) /\ finite32 (decay v c) /\
  real32 v - 3 <= real32 (decay v c) <= real32 v + 1/5.
Lemma change_ok : change_bound.
Proof.
  intros v c V S C D.
  assert (F0 : 349/1000 <= real32 friction <= 351/1000).
  { change (349/1000 <= 11744051 * /33554432 <= 351/1000). lra. }
  assert (K : real32 gain = 3/2) by
    (change (12582912 * /8388608 = 3/2); lra).
  destruct (Return1191.minus18 v friction V ltac:(vm_compute; reflexivity) ltac:(lra)) as [U P].
  destruct (G.mul13 c gain C ltac:(vm_compute; reflexivity) ltac:(rewrite K; lra)) as [W [_ R]].
  rewrite K in R.
  destruct (G.plus13 _ _ U W ltac:(lra)) as [J [_ T]].
  destruct (exact_int 1 ltac:(lia)) as [One L].
  change (real32 (single_int 1)=1) in One.
  destruct (Return1191.minus18 _ _ J L ltac:(lra)) as [B M].
  unfold decay,accel. split; [lra|]. split; [exact B|lra].
Qed.

(** Unlike the safety result above, a time bound needs all four
    quarter movements to complete. Every extra eastward push is free. *)
Definition crossed p x P :=
  finite32 p /\ -8192 <= real32 p <= 8192 /\ real32 (air p x) <= real32 P.
Lemma drift p x P : crossed p x P ->
  finite32 x -> -512 <= real32 x <= 512 ->
  real32 p + real32 x/4 - 1/50 <= real32 P.
Proof.
  intros (H&J&K) L M. pose proof (air_ok _ _ H J L M). lra.
Qed.
Inductive full d : Z -> float32 -> float32 -> Prop :=
| initial : forall p v, 1683 < real32 p -> 276985/1000 <= real32 v ->
    full d 0 p v
| advance : forall n p v P c x z p1 p2 p3,
    full d n p v -> finite32 v -> 38 <= real32 v <= 512 ->
    finite32 c -> -1 <= real32 c <= 1 ->
    real32 (decay v c) <= 512 -> velocity d (decay v c) x z ->
    crossed p x p1 -> crossed p1 x p2 -> crossed p2 x p3 -> crossed p3 x P ->
    full d (n+1) P (decay v c).
Definition lower t := 276985/1000 - 3*t.
Definition reach t := 1683 + t * (958/1000 * lower ((t+1)/2) - 308/100).
Lemma motion d : cone d -> forall n p v, full d n p v ->
  lower (IZR n) <= real32 v /\ reach (IZR n) < real32 p.
Proof.
  intros C n p v R.
  induction R as [p v E L|n p v P c x z p1 p2 p3 R [A0 B] V H F0 K U W D1 D2 D3 D4].
  - unfold reach,lower. split; lra.
  - destruct (change_ok _ _ V H F0 K) as [_ [T S]].
    destruct (C _ _ _ W T ltac:(lra)) as [X [_ [E _]]].
    assert (J : -512 <= real32 x <= 512).
    { destruct (C _ _ _ W T ltac:(lra)) as [_ [_ [Q _]]]. lra. }
    pose proof (drift _ _ _ D1 X J). pose proof (drift _ _ _ D2 X J).
    pose proof (drift _ _ _ D3 X J). pose proof (drift _ _ _ D4 X J).
    unfold reach,lower in *. rewrite plus_IZR. split; [lra|nra].
Qed.
Definition horizon d := forall p v, full d 30 p v -> 8192 < real32 p.
Lemma horizon_ok d : cone d -> horizon d.
Proof.
  intros C p v R. pose proof (proj2 (motion _ C _ _ _ R)).
  unfold reach,lower in *. lra.
Qed.
Definition result d := coeff d = true /\ A.lateral d /\ cone d /\ ordered d /\
                       excluded d /\ horizon d.
Lemma result_ok d : coeff d = true -> F.complete d = true -> result d.
Proof.
  intros C T. pose proof (cone_ok _ C) as U. pose proof (ordered_ok _ U) as J.
  exact (conj C (conj (A.lateral_checked _ T) (conj U
    (conj J (conj (excluded_ok _ J) (horizon_ok _ U)))))).
Qed.
(** Generated code checks for the drag, acceleration and subtraction
    literals. They attest the syntax, not the dispatch into this branch. *)
Definition drag id s :=
  match s with
  | Scall _ (Evar f _) [_; Econst_single k _; Econst_single u _; Econst_single v _] =>
    Pos.eqb id f && Int.eq (Float32.to_bits k) Int.zero &&
    Int.eq (Float32.to_bits u) (Int.repr 1051931443) &&
    Int.eq (Float32.to_bits v) (Int.repr 1051931443)
  | _ => false end.
Definition add_stick field s :=
  match s with
  | Sassign (Efield _ f _) (Ebinop Oadd _
    (Ebinop Omul (Ebinop Omul _ _ _) (Econst_single k _) _) _) =>
    Pos.eqb field f && Int.eq (Float32.to_bits k) (Int.repr 1069547520)
  | _ => false end.
Definition lose field s :=
  match s with
  | Sassign (Efield _ f _) (Ebinop Osub _ (Econst_single k _) _) =>
    Pos.eqb field f && Int.eq (Float32.to_bits k) (Int.repr 1065353216)
  | _ => false end.
Definition stores field id f :=
  occurs (drag id) (fn_body f) && occurs (add_stick field) (fn_body f) &&
  occurs (lose field) (fn_body f).
Module J.
Import jp_mario_actions_airborne.
Definition checked := stores _forwardVel _approach_f32 f_update_air_without_turn.
End J.
Module U.
Import us_mario_actions_airborne.
Definition checked := stores _forwardVel _approach_f32 f_update_air_without_turn.
End U.

Definition boundary := (J.checked && U.checked) = true /\ A.air_code = true /\ T11Pair.inputs = true /\
  change_bound /\ result F.jp /\ result F.us.
Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [exact A.air_code_ok|]. split; [exact T11Pair.inputs_checked|].
  split; [exact change_ok|]. split.
  - apply result_ok; [vm_compute; reflexivity|exact F.jp_ok].
  - apply result_ok; [vm_compute; reflexivity|exact F.us_ok].
Qed.
End Flight1191.
Theorem flight1191_checked : Flight1191.boundary.
Proof. exact Flight1191.checked. Qed.
