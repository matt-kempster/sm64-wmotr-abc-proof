(** Can a falling Mario steer back to the 1541 corner?
    After the ground-to-air step, measure one axis outwards.
    A speed prefix counts updates, a flight prefix counts moving quarters.
    These are local hypotheses on freefall, not a proof of the search log. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed SlideSpeed
  T11Ground T11Facing AirSteering Flight1191
  Mesh EarlyGround EastTurn SecondTurn WallOrders Return1509.
Import ListNotations.
Module PinReturn.
Module F := T11Facing.
Module G := T11Ground.
Module A := AirSteering.
Module U := Flight1191.

(** Two actual speed signs. The normalized stick projection is arbitrary
    in [-1,1] and may change on every update. *)
Local Open Scope R_scope.
Definition sign (neg : bool) : R := if neg then -1 else 1.
Definition back_acc v c :=
  Float32.add (Float32.add v U.friction) (Float32.mul c U.gain).
Definition back v c := Float32.add (back_acc v c) (single_int 2).
Definition next (neg : bool) := if neg then back else U.decay.
Lemma negative v c :
  finite32 v -> -400 <= real32 v <= -100 ->
  finite32 c -> -1 <= real32 c <= 1 ->
  real32 (back_acc v c) < -16 /\ finite32 (back v c) /\
  real32 v <= real32 (back v c) <= real32 v + 4.
Proof.
  intros V S C D.
  assert (H : 349/1000 <= real32 U.friction <= 351/1000).
  { change (349/1000 <= 11744051 * /33554432 <= 351/1000). lra. }
  assert (K : real32 U.gain = 3/2) by (change (12582912 * /8388608 = 3/2); lra).
  destruct (G.plus13 v U.friction V ltac:(vm_compute; reflexivity) ltac:(lra)) as [B [_ P]].
  destruct (G.mul13 c U.gain C ltac:(vm_compute; reflexivity) ltac:(rewrite K; lra)) as [M [_ R]].
  rewrite K in R.
  destruct (G.plus13 _ _ B M ltac:(lra)) as [J [_ T]].
  destruct (exact_int 2 ltac:(lia)) as [Two L].
  change (real32 (single_int 2)=2) in Two.
  destruct (G.plus13 _ _ J L ltac:(lra)) as [E [_ Q]].
  unfold back, back_acc. split; [lra|]. split; [exact E|lra].
Qed.

Inductive speeds neg lo : Z -> float32 -> Prop :=
| drop : forall v, finite32 v -> lo <= sign neg * real32 v <= 305 -> speeds neg lo 0 v
| fly : forall n v c, speeds neg lo n v -> finite32 c -> -1 <= real32 c <= 1 ->
    speeds neg lo (n+1) (next neg v c).
Definition speed_bound := forall neg lo n v, speeds neg lo n v ->
  234 <= lo -> (n <= 32)%Z ->
  finite32 v /\ lo - 4*IZR n <= sign neg * real32 v <= 305 + IZR n.
Lemma speed_ok : speed_bound.
Proof.
  intros neg lo n v H L. induction H as [v V E|n v c _ IH C D]; intros N.
  - split; [exact V|lra].
  - destruct (IH ltac:(lia)) as [V R].
    assert (B : IZR n <= 31) by (apply IZR_le; lia).
    rewrite plus_IZR. destruct neg; unfold sign in *; unfold next.
    + destruct (negative _ _ V ltac:(lra) C D) as [_ [W P]]. split; [exact W|lra].
    + destruct (U.change_ok _ _ V ltac:(lra) C D) as [_ [W P]]. split; [exact W|lra].
Qed.

(** One moving quarter. We charge every other displacement, including
    any push between updates, against a separate inward correction. *)
Definition step neg flip lo k p q cost :=
  finite32 p /\ -8192 <= real32 p <= 8192 /\
  exists n v a b s,
    speeds neg lo n v /\ (n <= 32)%Z /\
    finite32 a /\ -1 <= real32 a <= 1 /\ k <= sign flip * sign neg * real32 a /\
    finite32 b /\ -1 <= real32 b <= 1 /\ finite32 s /\ -10 <= real32 s <= 10 /\
    sign flip * real32 (U.air p (A.component a b v s)) <= sign flip * real32 q + cost.
Definition gain lo k := ((lo-128)*k - 11)/4.
Lemma progress neg flip lo k p q cost :
  234 <= lo -> 0 <= k -> step neg flip lo k p q cost ->
  sign flip * real32 p + gain lo k <= sign flip * real32 q + cost.
Proof.
  intros L K (P&H&n&v&a&b&s&V&N&Fa&Ra&D&Fb&Rb&Fs&Rs&E).
  destruct (speed_ok _ _ _ _ V L N) as [W R].
  assert (B : IZR n <= 32) by (apply IZR_le; lia).
  assert (S : -337 <= real32 v <= 337) by (destruct neg; unfold sign in *; lra).
  assert (T : (lo-128)*k <= sign flip * (real32 v * real32 a)).
  { replace (sign flip * (real32 v * real32 a)) with
      ((sign neg * real32 v)*(sign flip * sign neg * real32 a))
      by (destruct neg; unfold sign; ring).
    apply Rmult_le_compat; lra. }
  assert (Q : -337 <= real32 v * real32 a <= 337) by nra.
  assert (I : -10 <= real32 s * real32 b <= 10) by nra.
  destruct (G.mul13 _ _ W Fa ltac:(lra)) as [X [_ U1]].
  destruct (G.mul13 _ _ Fs Fb ltac:(lra)) as [Y [_ U2]].
  destruct (G.plus13 _ _ X Y ltac:(lra)) as [Z0 [_ U3]].
  destruct (U.air_ok _ _ P H Z0 ltac:(lra)) as [_ J].
  unfold gain, A.component in *. destruct flip; unfold sign in *; lra.
Qed.

Inductive path neg flip lo k (p : float32) : Z -> float32 -> R -> Prop :=
| still : path neg flip lo k p 0 p 0
| move : forall n q r cost c, path neg flip lo k p n q cost ->
    step neg flip lo k q r c -> path neg flip lo k p (n+1) r (cost+c).
Definition obstruction := forall neg flip lo k p n q cost edge,
  234 <= lo -> 0 <= k -> path neg flip lo k p n q cost ->
  sign flip * real32 q <= edge ->
  sign flip * real32 p - edge + IZR n * gain lo k <= cost.
Lemma necessary : obstruction.
Proof.
  intros neg flip lo k p n q cost edge L K H.
  assert (D : sign flip * real32 p + IZR n * gain lo k <= sign flip * real32 q + cost).
  { induction H as [|n q r x y _ IH S].
    - lra.
    - pose proof (progress _ _ _ _ _ _ _ L K S). rewrite plus_IZR. lra. }
  lra.
Qed.


(** Actual table slots, including the adjacent bins straddled by the
    1701 and 1663 releases. Positive X separates the two eastern drops.
    Positive Z separates all four fast travel directions. *)
Local Open Scope Z_scope.
Definition threshold (fast neg : bool) :=
  word (if fast then if neg then 3208118272 else 1060634624
        else if neg then 3186098176 else 1038614528).
Definition slot d (row : bool * bool * Z) :=
  let '(fast,neg,h) := row in
  match U.lookup d h with
  | Some (Init_float32 a, Init_float32 b) =>
    let t := if fast then b else a in
    F.bounded t && if neg then Float32.cmp Clt t (threshold fast neg)
                   else Float32.cmp Clt (threshold fast neg) t
  | _ => false end.
Definition rows := [(false,false,31552);(false,false,31568);
  (false,true,-1472);(false,true,-1456);
  (true,true,29392);(true,false,-4196);(true,true,24790);(true,false,7978)].
Lemma jp : forallb (slot F.jp) rows = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : forallb (slot F.us) rows = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition limit (fast : bool) := if fast then 23/32 else 29/256.
Lemma cut fast neg : finite32 (threshold fast neg) /\
  real32 (threshold fast neg) = sign neg * limit fast.
Proof.
  destruct fast, neg; split; try (vm_compute; reflexivity).
  - change (-12058624 * /16777216 = -1 * (23/32)). lra.
  - change (12058624 * /16777216 = 1 * (23/32)). lra.
  - change (-15204352 * /134217728 = -1 * (29/256)). lra.
  - change (15204352 * /134217728 = 1 * (29/256)). lra.
Qed.
Definition cone d := forall fast neg h a b,
  In (fast, neg, h) rows ->
  U.lookup d h = Some (Init_float32 a,Init_float32 b) ->
  let t := if fast then b else a in
  finite32 t /\ -1 <= real32 t <= 1 /\ limit fast <= sign neg * real32 t.
Lemma cone_ok d : forallb (slot d) rows = true -> cone d.
Proof.
  intros H fast neg h a b I D. apply forallb_forall with (x:=(fast,neg,h)) in H; [|exact I].
  unfold slot in H. rewrite D in H. apply andb_true_iff in H as [P Q].
  destruct (F.unit _ P) as [T R]. destruct (cut fast neg) as [K L].
  split; [exact T|]. split; [exact R|].
  destruct neg.
  - apply (proj1 (lt_float _ _ T K)) in Q. unfold sign in *. lra.
  - apply (proj1 (lt_float _ _ K T)) in Q. unfold sign in *. lra.
Qed.

(** The high and fast screens are independent. Require positive
    cumulative inward correction even on a partial final update. *)
Definition east := forall neg p n q cost,
  path neg false 243 (limit false) p n q cost -> (0 <= n)%Z ->
  2282 <= real32 p -> real32 q <= 1520 -> 762 + IZR n / 2 <= cost.
Definition uphill := forall neg p n q cost,
  path neg false 295 (limit true) p n q cost -> (0 <= n)%Z ->
  -2750 < real32 p -> real32 q <= -2750 -> 27 * IZR n < cost.
Lemma east_ok : east.
Proof.
  intros neg p n q cost H N P Q.
  pose proof (necessary neg false 243 (limit false) p n q cost 1520 ltac:(lra)
    ltac:(unfold limit; lra) H ltac:(unfold sign; lra)) as L.
  pose proof (IZR_le _ _ N). unfold sign,gain,limit in *. lra.
Qed.
Lemma uphill_ok : uphill.
Proof.
  intros neg p n q cost H N P Q.
  pose proof (necessary neg false 295 (limit true) p n q cost (-2750) ltac:(lra)
    ltac:(unfold limit; lra) H ltac:(unfold sign; lra)) as L.
  pose proof (IZR_le _ _ N). unfold sign,gain,limit in *. lra.
Qed.
(** Can a different angle on 1191 make a direct eastern end-wall
    bounce return west? Inspect the signs, including the two bins
    where truncation maps a near-axis heading onto the axis. *)
Module R9 := Return1509.
Module W := WallOrders.
Module S := SecondTurn.
Local Open Scope Z_scope.
Definition walls d tab :=
  PSSMesh.face d 1191 =
    Some ((1683,-2272,-6267),(1683,-2170,-6267),(999,-2211,-6723)) /\
  PSSMesh.face d 1701 =
    Some ((2275,-1091,31),(2327,-1991,31),(2275,-1991,31)) /\
  PSSMesh.face d 1663 =
    Some ((2275,-1443,-1719),(2327,-2343,-1719),(2275,-2343,-1719)) /\
  map (EastTurn.yaw d tab) [1701;1663] = [Some 32768; Some 32768].
Definition hemisphere k (p : init_data * init_data) :=
  match fst p with
  | Init_float32 a => F.bounded a &&
    ((2048 <? k) || negb (Float32.cmp Clt a (single_int 0))) &&
    (((0 <? k) && (k <? 2048)) || negb (Float32.cmp Clt (single_int 0) a))
  | _ => false end.
Fixpoint signs k l :=
  match l with
  | [] => true
  | p::r => hemisphere k p && signs (k+1) r
  end.
Lemma signed_entry j i l p : signs j l = true ->
  nth_error l i = Some p -> hemisphere (j + Z.of_nat i) p = true.
Proof.
  revert j i. induction l as [|q r IH]; intros j [|i] H D; try discriminate.
  - inversion D; subst q. apply andb_true_iff in H as [T _].
    replace (j+Z.of_nat 0) with j by lia. exact T.
  - apply andb_true_iff in H as [_ T].
    replace (j + Z.of_nat (Datatypes.S i)) with (j+1+Z.of_nat i) by lia.
    exact (IH _ _ T D).
Qed.
Lemma signs_jp : signs 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma signs_us : signs 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition reads d h a := exists b,
  R9.at_slot d (R9.slot h) = Some (Init_float32 a,Init_float32 b).
Lemma signed_read d h a : signs 0 (F.dirs d) = true ->
  (-32768 <= h <= 32767)%Z -> reads d h a ->
  ((0 <= h)%Z -> 0 <= real32 a) /\ ((h <= 0)%Z -> real32 a <= 0) /\
  (h = (-32768)%Z -> real32 a = 0).
Proof.
  intros H L [b D]. unfold R9.at_slot in D.
  pose proof (signed_entry _ _ _ _ H D) as E.
  unfold hemisphere in E. cbn [fst] in E.
  assert (P : (0 <= R9.slot h)%Z).
  { unfold R9.slot. apply Z.div_pos; [|lia].
    destruct (h <? 0)%Z eqn:T; [apply Z.ltb_lt in T|apply Z.ltb_ge in T]; lia. }
  rewrite Z.add_0_l, Z2Nat.id in E by exact P.
  destruct (exact_int 0 ltac:(lia)) as [Zr Zf]. change (real32 (single_int 0)=0) in Zr.
  apply andb_true_iff in E as [E M]. apply andb_true_iff in E as [A0 B].
  destruct (F.unit _ A0) as [Fa _].
  rewrite orb_true_iff, Z.ltb_lt, negb_true_iff in B.
  rewrite orb_true_iff, andb_true_iff, !Z.ltb_lt, negb_true_iff in M.
  assert (J : (R9.slot h <= 2048)%Z -> 0 <= real32 a).
  { intros V. destruct B as [U0|U0]; [lia|]. pose proof (F.no_lt _ _ Fa Zf U0). lra. }
  assert (K : (R9.slot h = 0 \/ 2048 <= R9.slot h)%Z -> real32 a <= 0).
  { intros V. destruct M as [U0|U0]; [lia|]. pose proof (F.no_lt _ _ Zf Fa U0). lra. }
  split.
  - intro T. apply J. unfold R9.slot. rewrite (proj2 (Z.ltb_ge h 0) T).
    apply Z.div_le_upper_bound; lia.
  - split.
    + intro T. apply K. unfold R9.slot. destruct (h <? 0)%Z eqn:Z0.
      * right. apply Z.div_le_lower_bound; lia.
      * apply Z.ltb_ge in Z0. left. replace h with 0%Z by lia. reflexivity.
    + intro T. subst h. apply Rle_antisym; [apply K; right|apply J]; apply Z.le_refl.
Qed.

Definition no_reverse d := forall h r a b neg,
  (-32768 <= h <= 32767)%Z -> S.turns 32768 h r ->
  reads d h a -> reads d r b -> 0 < sign neg * real32 a ->
  0 <= sign (negb neg) * real32 b.
Lemma no_reverse_ok d : signs 0 (F.dirs d) = true -> no_reverse d.
Proof.
  intros H h r a b neg L [_ E] A0 B P. unfold S.bounce, EastTurn.turn in E.
  destruct (S.short_spec (32768 - (h-32768))) as [R [k K]]. rewrite E in R,K.
  destruct (signed_read _ _ _ H L A0) as [I [J M]].
  destruct (signed_read _ _ _ H R B) as [U0 [V _]].
  assert (W0 : h <> (-32768)%Z).
  { intros G0. specialize (M G0). destruct neg; unfold sign in *; lra. }
  destruct neg; cbn [sign negb] in *.
  - assert (h < 0)%Z by (destruct (Z_lt_ge_dec h 0); [lia|specialize (I ltac:(lia)); lra]).
    specialize (U0 ltac:(lia)). lra.
  - assert (0 < h)%Z by (destruct (Z_lt_ge_dec 0 h); [lia|specialize (J ltac:(lia)); lra]).
    specialize (V ltac:(lia)). lra.
Qed.

(** A straight leg from 1191 with less than 492 units of extra
    eastward displacement forces eastward motion. Include the last
    ground step in the X bound at the start of freefall. *)
Definition return_cost d := forall h r a b neg x scale p n q cost,
  (-32768 <= h <= 32767)%Z -> S.turns 32768 h r ->
  reads d h a -> reads d r b ->
  x <= 1733 -> 0 <= scale ->
  2225 <= real32 p -> real32 p < x + scale * (sign neg * real32 a) + 492 ->
  (0 <= n <= 128)%Z ->
  path (negb neg) false 234 (sign (negb neg) * real32 b) p n q cost ->
  real32 q <= 1520 -> 353 <= cost.
Lemma cost_ok d : no_reverse d -> return_cost d.
Proof.
  intros H h r a b neg x scale p n q cost L T A0 B X D E P N F0 Q.
  assert (G0 : 0 < sign neg * real32 a) by nra.
  pose proof (H _ _ _ _ _ L T A0 B G0) as K.
  pose proof (necessary _ false 234 _ p n q cost 1520 ltac:(lra) K F0 ltac:(cbn [sign];lra)) as J.
  destruct N as [M R]. apply IZR_le in M,R. cbn [sign] in J. unfold gain in J. nra.
Qed.
Definition ends d tab t := walls d tab /\ no_reverse t /\ return_cost t.
Lemma ends_ok d tab t : walls d tab -> signs 0 (F.dirs t) = true -> ends d tab t.
Proof.
  intros D H. pose proof (no_reverse_ok _ H) as J. exact (conj D (conj J (cost_ok _ J))).
Qed.

Definition boundary :=
  ends EarlyGround.jp W.jp_atan F.jp /\ ends EarlyGround.us W.us_atan F.us /\
  A.air_code = true /\ A.lateral F.jp /\ A.lateral F.us /\
  cone F.jp /\ cone F.us /\ speed_bound /\ obstruction /\ east /\ uphill.
Theorem checked : boundary.
Proof.
  split; [apply ends_ok; [vm_compute; repeat split; reflexivity|exact signs_jp]|].
  split; [apply ends_ok; [vm_compute; repeat split; reflexivity|exact signs_us]|].
  exact (conj A.air_code_ok (conj (A.lateral_checked _ F.jp_ok)
    (conj (A.lateral_checked _ F.us_ok) (conj (cone_ok _ jp) (conj (cone_ok _ us)
      (conj speed_ok (conj necessary (conj east_ok uphill_ok)))))))).
Qed.
End PinReturn.
Theorem pin_return_checked : PinReturn.boundary.
Proof. exact PinReturn.checked. Qed.
