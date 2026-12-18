(** Speed costs of steering in the high-speed PSS regime. These are
    conditional expression bounds, not the execution of an action loop. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving
  jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source RailGate GroundSpeed T11Ground T11Facing
  Rail1177 AirSteering SecondTurn Shortcut1194 Aim1001 YawControl.
Import ListNotations SecondTurn Shortcut1194.
Module YawDynamics.
Local Open Scope Z_scope.

Definition bits k z := Int.eq (Float32.to_bits k) (Int.repr z).
Definition walk_add m v s :=
  match s with
  | Ssequence (Sset a e)
    (Sifthenelse (Ebinop Ole (Etempvar b _) (Econst_single z _) _)
       (Ssequence (Sset c g)
          (Sassign f (Ebinop Oadd (Etempvar d _) (Econst_single k _) _))) _) =>
      Aim1001.member m v e && Aim1001.member m v f && Aim1001.member m v g &&
      Pos.eqb a b && Pos.eqb c d && bits z 0 && bits k 1066192077
  | _ => false end.
Definition walk_cap m v s :=
  match s with
  | Ssequence (Sset a e)
    (Sifthenelse (Ebinop Ogt (Etempvar b _) (Econst_single k _) _)
       (Sassign f (Econst_single k' _)) Sskip) =>
      Aim1001.member m v e && Aim1001.member m v f &&
      Pos.eqb a b && bits k 1111490560 && bits k' 1111490560
  | _ => false end.
Definition walk_code m v fn :=
  occurs (walk_add m v) (fn_body fn) && occurs (walk_cap m v) (fn_body fn).

Definition air_add (dst : expr -> bool) angle mag trig cosine factor s :=
  match s with
  | Ssequence (Sset a e)
      (Ssequence (Sset b (Ederef (Ebinop Oadd base
        (Ebinop Oshr (Ecast (Etempvar u _) _) (Econst_int shift _) _) _) _))
       (Sassign f (Ebinop Oadd (Etempvar c _)
         (Ebinop Omul (Ebinop Omul (Econst_single k _) (Etempvar t _) _)
           (Etempvar v _) _) _))) =>
    dst e && dst f && Pos.eqb a c && Pos.eqb b t && Pos.eqb angle u &&
    Pos.eqb mag v && bits k factor && Int.eq shift (Int.repr 4) &&
    match base with
    | Evar g _ => negb cosine && Pos.eqb g trig
    | Ebinop Oadd (Evar g _) (Econst_int offset _) _ =>
        cosine && Pos.eqb g trig && Int.eq offset (Int.repr 1024)
    | _ => false end
  | _ => false end.
Definition air_slow m speed approach s :=
  match s with
  | Ssequence (Ssequence (Sset a e) (Scall (Some b) (Evar g _)
      [Etempvar c _; Econst_single z _; Econst_single k _; Econst_single j _]))
      (Sassign f (Etempvar d _)) =>
    Aim1001.member m speed e && Aim1001.member m speed f &&
    Pos.eqb a c && Pos.eqb b d && Pos.eqb g approach &&
    bits z 0 && bits k 1051931443 && bits j 1051931443
  | _ => false end.
Definition drag m speed s :=
  match s with
  | Ssequence (Sset a e) (Sassign f (Ebinop Osub (Etempvar b _) (Econst_single k _) _)) =>
    Aim1001.member m speed e && Aim1001.member m speed f && Pos.eqb a b && bits k 1065353216
  | _ => false end.
Definition reverse_drag m speed s :=
  match s with
  | Ssequence (Sset a e) (Sassign f (Ebinop Oadd (Etempvar b _) (Econst_single k _) _)) =>
    Aim1001.member m speed e && Aim1001.member m speed f && Pos.eqb a b && bits k 1073741824
  | _ => false end.
Definition air_code m v facing yaw mag trig approach fn :=
  let body := fn_body fn in
  occurs (air_slow m v approach) body &&
  occurs (air_add (YawControl.face m facing) yaw mag trig false 1140850688) body &&
  occurs (air_add (Aim1001.member m v) yaw mag trig true 1069547520) body &&
  occurs (drag m v) body && occurs (reverse_drag m v) body.

Module GJ := jp_mario_actions_moving.
Module GU := us_mario_actions_moving.
Module AJ := jp_mario_actions_airborne.
Module AU := us_mario_actions_airborne.
Definition code :=
  walk_code GJ._m GJ._forwardVel GJ.f_update_walking_speed &&
  walk_code GU._m GU._forwardVel GU.f_update_walking_speed &&
  air_code AJ._m AJ._forwardVel AJ._faceAngle AJ._intendedDYaw AJ._intendedMag
    AJ._gSineTable AJ._approach_f32 AJ.f_update_air_with_turn &&
  air_code AU._m AU._forwardVel AU._faceAngle AU._intendedDYaw AU._intendedMag
    AU._gSineTable AU._approach_f32 AU.f_update_air_with_turn &&
  occurs (AirSteering.call AJ._update_air_with_turn) (fn_body AJ.f_act_butt_slide_air) &&
  occurs (AirSteering.call AU._update_air_with_turn) (fn_body AU.f_act_butt_slide_air).
Lemma source_checked : code = true.
Proof. vm_compute. reflexivity. Qed.

(** The lookup entries used for acceleration and yaw share an index.
    A strong turn and a large longitudinal boost cannot be chosen
    independently. Check the whole 4096-entry set, including both signs. *)
Definition small_pair e :=
  let '(s,c) := e in
  (lower (word (-1085800448)) s && upper (word 1061683200) s) ||
  (lower (word (-1088421888)) c && upper (word 1059061760) c).
Definition pairs d := forallb small_pair (T11Facing.dirs d) = true.

Local Open Scope R_scope.
Definition yaw_term m s := Float32.mul (Float32.mul (single_int 512) s) m.
Definition boost m c := Float32.mul (Float32.mul (word 1069547520) c) m.
Definition air_v (back:bool) v m c :=
  Float32.add
    (Float32.add (Float32.add v (if back then word 1051931443 else word (-1095552205)))
       (boost m c)) (if back then single_int 2 else single_int (-1)).

Lemma pair_bounds d m s c :
  pairs d -> T11Facing.complete d = true ->
  In (Init_float32 s, Init_float32 c) (T11Facing.dirs d) ->
  finite32 m -> 0 <= real32 m <= 1 ->
  real32 (yaw_term m s) <= -402 \/ 402 <= real32 (yaw_term m s) ->
  finite32 (boost m c) /\ -94/100 <= real32 (boost m c) <= 94/100.
Proof.
  intros D C I F M H.
  destruct (T11Facing.entry_data T11Facing.road_boxes _ _ _ C I (or_introl eq_refl))
    as [S [K _]].
  apply T11Facing.unit in S as [Fs S]. apply T11Facing.unit in K as [Fc K].
  unfold pairs in D. rewrite forallb_forall in D. specialize (D _ I).
  unfold small_pair in D. apply orb_true_iff in D. destruct D as [E|E];
    apply andb_true_iff in E as [L U].
  - apply low in L; [|vm_compute; reflexivity]. apply high in U; [|vm_compute; reflexivity].
    assert (A : real32 (word (-1085800448)) = -25/32) by (vm_compute; try reflexivity; lra).
    assert (B : real32 (word 1061683200) = 25/32) by (vm_compute; try reflexivity; lra).
    rewrite A in L. rewrite B in U.
    destruct (exact_int 512 ltac:(lia)) as [X Fx]. change (real32 (single_int 512) = 512) in X.
    destruct (T11Ground.mul13 _ _ Fx Fs ltac:(rewrite X; lra)) as [P [_ Q]].
    rewrite X in Q.
    destruct (T11Ground.mul13 _ _ P F ltac:(nra)) as [_ [_ R]].
    unfold yaw_term in H. exfalso. nra.
  - apply low in L; [|vm_compute; reflexivity]. apply high in U; [|vm_compute; reflexivity].
    assert (A : real32 (word (-1088421888)) = -5/8) by (vm_compute; try reflexivity; lra).
    assert (B : real32 (word 1059061760) = 5/8) by (vm_compute; try reflexivity; lra).
    rewrite A in L. rewrite B in U.
    assert (X : real32 (word 1069547520) = 3/2) by (vm_compute; try reflexivity; lra).
    assert (Fx : finite32 (word 1069547520)) by (vm_compute; reflexivity).
    destruct (T11Ground.mul13 _ _ Fx Fc ltac:(rewrite X; lra)) as [P [_ Q]].
    rewrite X in Q.
    destruct (T11Ground.mul13 _ _ P F ltac:(nra)) as [V [_ R]].
    split; [exact V|]. unfold boost. nra.
Qed.

(** High-speed branches only. The allowance of two units covers an
    explicitly bounded discrepancy between the float increment and
    the unwrapped signed change. Collisions are outside this formula. *)
Definition bend_cost d := forall v m s c change,
  In (Init_float32 s, Init_float32 c) (T11Facing.dirs d) ->
  finite32 v -> finite32 m -> 0 <= real32 m <= 1 ->
  -2 <= change - real32 (yaw_term m s) <= 2 ->
  change <= -404 \/ 404 <= change ->
  (290 <= real32 v <= 1000 ->
    finite32 (air_v false v m c) /\
    0 < real32 (air_v false v m c) < real32 v - 2/5) /\
  (-1000 <= real32 v <= -290 ->
    finite32 (air_v true v m c) /\
    real32 v + 7/5 < real32 (air_v true v m c) < 0).
Lemma air_cost d : pairs d -> T11Facing.complete d = true -> bend_cost d.
Proof.
  intros D C v m s c change I F G M E H.
  destruct (pair_bounds _ _ _ _ D C I G M ltac:(lra)) as [B T].
  assert (J : forall p q, finite32 p -> -36/100 <= real32 p <= 36/100 ->
     finite32 q -> -1 <= real32 q <= 2 ->
     -1000 <= real32 v <= 1000 ->
     let out := Float32.add (Float32.add (Float32.add v p) (boost m c)) q in
     finite32 out /\ real32 v+real32 p+real32 q-945/1000 <= real32 out <=
                     real32 v+real32 p+real32 q+945/1000).
  { intros p q P L Q R V.
    destruct (T11Ground.plus13 _ _ F P ltac:(lra)) as [F1 [_ S1]].
    destruct (T11Ground.plus13 _ _ F1 B ltac:(lra)) as [F2 [_ S2]].
    destruct (T11Ground.plus13 _ _ F2 Q ltac:(lra)) as [F3 [_ S3]].
    split; [exact F3|lra]. }
  split; intro V.
  - assert (X : real32 (word (-1095552205)) = -11744051/33554432)
      by (vm_compute; try reflexivity; lra).
    destruct (exact_int (-1) ltac:(lia)) as [Y G1]. change (real32 (single_int (-1)) = -1) in Y.
    destruct (J (word (-1095552205)) _ ltac:(vm_compute; reflexivity) ltac:(lra) G1
       ltac:(lra) ltac:(lra)) as [A W].
    split; [exact A|]. fold (air_v false v m c) in W. clear - W V X Y.
    lra.
  - assert (X : real32 (word 1051931443) = 11744051/33554432)
      by (vm_compute; try reflexivity; lra).
    destruct (exact_int 2 ltac:(lia)) as [Y G1]. change (real32 (single_int 2) = 2) in Y.
    destruct (J (word 1051931443) _ ltac:(vm_compute; reflexivity) ltac:(lra) G1
       ltac:(lra) ltac:(lra)) as [A W].
    split; [exact A|]. fold (air_v true v m c) in W. clear - W V X Y. lra.
Qed.

Definition walk_cost := forall v, finite32 v -> -1000 <= real32 v <= -290 ->
  let out := Float32.add v (word 1066192077) in
  finite32 out /\ 1099/1000 <= real32 out - real32 v <= 1101/1000.
Lemma walk_checked : walk_cost.
Proof.
  intros v F V.
  assert (X : real32 (word 1066192077) = 9227469/8388608) by
    (vm_compute; try reflexivity; lra).
  destruct (T11Ground.plus13 v (word 1066192077) F ltac:(vm_compute; reflexivity)
            ltac:(lra)) as [A [_ B]].
  split; [exact A|lra].
Qed.

(** In a no-turn update, can the side component alone steer the
    +20156 vector onto the +20560 ray? Compare both to 21/50 in XZ.
    The first 3 lookups are sine and cosine and the cosine at +90°.
    On the target ray the low four yaw bits do not affect the table. *)
Definition axisX := word 1064274872.
Definition axisZ := word (-1095460650).
Definition sideZ := word (-1083208776).
Definition goalX := word 1064026427.
Definition goalZ := word (-1094218142).
Definition data (d:list init_data) :=
  nth_error d (Z.to_nat (20156/16)%Z) = Some (Init_float32 axisX) /\
  nth_error d (Z.to_nat (20156/16+1024)%Z) = Some (Init_float32 axisZ) /\
  nth_error d (Z.to_nat (20156/16+2048)%Z) = Some (Init_float32 sideZ) /\
  nth_error d (Z.to_nat (20560/16)%Z) = Some (Init_float32 goalX) /\
  nth_error d (Z.to_nat (20560/16+1024)%Z) = Some (Init_float32 goalZ).

Lemma component_cost a b v s :
  finite32 a -> finite32 b -> finite32 v -> finite32 s ->
  -1 <= real32 a <= 1 -> -1 <= real32 b <= 1 ->
  290 <= real32 v <= 1000 -> -10 <= real32 s <= 10 ->
  let t := AirSteering.component a b v s in
  finite32 t /\ real32 v * real32 a + real32 s * real32 b - 2/1000 < real32 t.
Proof.
  intros A B V S F G P Q.
  destruct (T11Ground.mul13 _ _ V A ltac:(nra)) as [U [_ X]].
  destruct (T11Ground.mul13 _ _ S B ltac:(nra)) as [W [_ Y]].
  assert (L : -1000 <= real32 v * real32 a <= 1000) by nra.
  assert (K : -10 <= real32 s * real32 b <= 10) by nra.
  destruct (T11Ground.plus13 _ _ U W ltac:(lra)) as [D [_ R]].
  split; [exact D|]. unfold AirSteering.component. lra.
Qed.

Definition no_turn :=
  (forall v s, finite32 v -> finite32 s ->
    290 <= real32 v <= 1000 -> -10 <= real32 s <= 10 ->
    let x := AirSteering.component axisX axisZ v s in
    let z := AirSteering.component axisZ sideZ v s in
    finite32 x /\ finite32 z /\ 0 < 21 * real32 x + 50 * real32 z) /\
  (forall t, 0 < t -> 21*(t*real32 goalX)+50*(t*real32 goalZ) < 0).
Lemma miss_ray : no_turn.
Proof.
  assert (A : real32 axisX = 62795488/67108864)
    by (apply (Rail1177.scaled_exact _ 62795488); vm_compute; reflexivity).
  assert (B : real32 axisZ = -23671212/67108864)
    by (apply (Rail1177.scaled_exact _ (-23671212)); vm_compute; reflexivity).
  assert (C : real32 sideZ = -62795488/67108864)
    by (apply (Rail1177.scaled_exact _ (-62795488)); vm_compute; reflexivity).
  split.
  - intros v s V S P Q.
    destruct (component_cost axisX axisZ _ _ ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) V S ltac:(lra) ltac:(lra) P Q) as [U X].
    destruct (component_cost axisZ sideZ _ _ ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) V S ltac:(lra) ltac:(lra) P Q) as [W Zp].
    rewrite A,B in X. rewrite B,C in Zp.
    split; [exact U|]. split; [exact W|]. lra.
  - assert (D : real32 goalX = 61801708/67108864)
      by (apply (Rail1177.scaled_exact _ 61801708); vm_compute; reflexivity).
    assert (E : real32 goalZ = -26156228/67108864)
      by (apply (Rail1177.scaled_exact _ (-26156228)); vm_compute; reflexivity).
    intros t H. rewrite D,E. lra.
Qed.

Definition boundary := code = true /\ walk_cost /\ data T11Facing.jp /\ data T11Facing.us /\ no_turn /\
  bend_cost T11Facing.jp /\ bend_cost T11Facing.us.
Theorem checked : boundary.
Proof.
  split; [exact source_checked|]. split; [exact walk_checked|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [exact miss_ray|]. split.
  - apply air_cost; [vm_compute; reflexivity|exact T11Facing.jp_ok].
  - apply air_cost; [vm_compute; reflexivity|exact T11Facing.us_ok].
Qed.
End YawDynamics.
Theorem yaw_dynamics_checked : YawDynamics.boundary.
Proof. exact YawDynamics.checked. Qed.
