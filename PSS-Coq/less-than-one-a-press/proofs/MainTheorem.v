(** What can be concluded about charge speed at the surveyed PSS edges?
    See docs/speed.md for scope, physical units and the ten concrete rows.
    No reachability or completeness hypothesis is hidden in this statement. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh FloorWindow Source RailGate AxisSpeed
  GroundSource GroundSpeed SlideSpeed FrontData InsideRail T11Ground
  T11Pair T11Facing T11Floor T11Sharp T11Neighbors Turn1001 ChargeLimit Transport1042 Oblique982 Delayed982 Direct1042 Transfer1042 Transport1044 Direct1185 Before1190 Rail1177 Rail1177Contacts Rail1181 AirSteering Exit1186 RearWalk FastReset FlagPoll GroundFlags GroundChoice InputNeutral EarlyGround SlideCorner Brake868 Height868 Tunnel868 EastTurn SecondTurn Shortcut1194 Lip1189 LipTurns WallOrders Crossing1026 Aim1001 Return1191 RearTiming YawControl Yaw1201.
From PSS.Proofs Require Import YawCosts YawDynamics.
From PSS.Proofs Require Import SignAccess.
From PSS.Proofs Require Import NeutralLanding.
Import PSSGround.
Local Open Scope R_scope.

(** For the four upper sites and 981, test the first ground probe no
    farther than the leading Z of the adjacent side. The other five
    rows allow the full 100 units across the front-wall slab. *)
Definition shallow (c : section) := negb (Z.eqb (boundary c) (-1728)).
Definition shallow_test (r : PSSMesh.site * section) :=
  let c := snd r in
  negb (shallow c) || Float32.cmp Clt (candidate c) (single_int 202).

Lemma short_z s c v : In (s,c) rows -> shallow c = true ->
  finite32 v -> 0 <= real32 v -> within c (grade s) v ->
  -202 <= real32 (dir c v) <= 202.
Proof.
  intros H S F V W.
  assert (T : forallb shallow_test rows = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in T. specialize (T _ H).
  change (negb (shallow c) || Float32.cmp Clt (candidate c) (single_int 202) = true) in T.
  rewrite S in T. apply orb_true_iff in T as [T|T]; [discriminate|].
  destruct (exact_int 202 ltac:(lia)) as [R202 F202].
  pose proof (proj2 bounds _ H) as D. unfold row_bound in D.
  destruct D as [Fc [_ [_ [_ U]]]].
  apply (proj1 (lt_float _ _ Fc F202)) in T. rewrite R202 in T.
  specialize (U _ F W). unfold dir. destruct (increasing c); try rewrite neg_value; lra.
Qed.

Lemma component_limit x z a k :
  finite32 x -> finite32 z -> -202 <= real32 z <= 202 ->
  (0 <= a <= 512)%Z -> (-8192 <= k <= 8192)%Z ->
  finite32 (speed32 (single_int a) (single_int 202)) ->
  Float32.cmp Clt (speed32 (single_int a) (single_int 202)) (single_int k) = true ->
  IZR k <= real32 (speed32 x z) -> IZR a < Rabs (real32 x).
Proof.
  intros Fx Fz Zs A K F C L.
  destruct (exact_int _ K) as [Rk Fk].
  destruct (exact_int a ltac:(lia)) as [Ra Fa].
  destruct (exact_int 202 ltac:(lia)) as [Rz F202].
  apply (proj1 (lt_float _ _ F Fk)) in C.
  assert (A' : 0 <= IZR a <= 512) by (split; apply IZR_le; lia).
  apply Rnot_le_lt. intro H. pose proof (Rle_abs (real32 x)) as Hpos.
  pose proof (Rle_abs (-real32 x)) as Hneg. rewrite Rabs_Ropp in Hneg.
  assert (U : real32 (speed32 x z) <= real32 (speed32 (single_int a) (single_int 202))).
  { apply box_max; try assumption; try (unfold small_speed; split; [assumption|lra]); lra. }
  lra.
Qed.

Definition target_requirements : Prop :=
  forall s c x v, In (s,c) rows -> shallow c = true ->
    finite32 x -> finite32 v -> 0 <= real32 v -> within c (grade s) v ->
    let m := real32 (speed32 x (dir c v)) in
    (345 <= m -> 279 < Rabs (real32 x)) /\
    (360 <= m -> 297 < Rabs (real32 x)).

Lemma target_requirements_checked : target_requirements.
Proof.
  intros s c x v H S X F V W. pose proof (short_z _ _ _ H S F V W) as Zs.
  assert (Fz : finite32 (dir c v))
    by (unfold dir; destruct (increasing c); auto using neg_finite).
  split.
  - exact (component_limit _ _ 279 345 X Fz Zs ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - exact (component_limit _ _ 297 360 X Fz Zs ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Qed.

Theorem pss_speed_boundary :
  NeutralLanding.boundary /\
  SignAccess.boundary /\
  YawCosts.boundary /\
  YawDynamics.boundary /\
  YawControl.boundary /\ Yaw1201.boundary /\
  Return1191.boundary /\ RearTiming.boundary /\
  Aim1001.boundary /\
  Crossing1026.boundary /\
  WallOrders.boundary /\
  LipTurns.boundary /\
  Lip1189.boundary /\
  AirSteering.boundary /\ Rail1181.boundary /\
  Shortcut1194.boundary /\
  SecondTurn.boundary /\ EastTurn.boundary /\ Tunnel868.boundary /\ Height868.boundary /\ Brake868.boundary /\ SlideCorner.boundary /\ EarlyGround.boundary /\
  InputNeutral.boundary /\ GroundChoice.boundary /\ GroundFlags.boundary /\ FlagPoll.boundary /\ FastReset.boundary /\
  RearWalk.boundary /\ Exit1186.boundary /\
  RailContacts.boundary /\ Rail1177.boundary /\ Before1190.boundary /\ Direct1185.boundary /\ Transport1044.boundary /\
  Transfer1042.boundary /\ Direct1042.boundary /\ Delayed982.boundary /\
  Oblique982.boundary /\ ChargeLimit.boundary /\ Transport1042.boundary /\
  Turn1001.boundary /\
  T11Neighbors.boundary /\
  T11Sharp.boundary /\
  T11Floor.boundary /\
  T11Facing.boundary /\ T11Pair.boundary /\ T11Ground.boundary /\
  InsideRail.boundary /\
  FrontData.boundary_checks /\ pss_mesh_boundary /\ pss_floor_window_boundary /\
  probe_source (single_int 4) (single_int 50) = true /\
  ground_source = true /\ speed_source = true /\
  (forall s, finite32 (AxisSpeed.last s) /\ passes s (AxisSpeed.last s) = true /\
    real32 (AxisSpeed.last s) = ceiling s /\
    forall v, finite32 v -> passes s v = true -> real32 v <= ceiling s) /\
  (length rows = length PSSMesh.sites /\ forall r, In r rows -> row_bound r) /\
  (length evaluations = length rows /\ forall e, In e evaluations -> narrow_bound e) /\
  target_requirements.
Proof.
  split; [exact neutral_landing_checked|].
  split; [exact sign_access_checked|].
  split; [exact yaw_costs_checked|].
  split; [exact yaw_dynamics_checked|].
  split; [exact yaw_control_checked|].
  split; [exact yaw1201_checked|].
  split; [exact Return1191.checked|].
  split; [exact RearTiming.checked|].
  split; [exact Aim1001.checked|].
  split; [exact crossing1026_checked|].
  split; [exact wall_orders_checked|].
  split; [exact lip_turns_checked|].
  split; [exact lip1189_checked|].
  split; [exact air_steering_checked|].
  split; [exact rail1181_checked|].
  split; [exact shortcut1194_checked|].
  split; [exact SecondTurn.checked|].
  split; [exact EastTurn.checked|].
  split; [exact Tunnel868.checked|].
  split; [exact Height868.checked|].
  split; [exact Brake868.checked|].
  split; [exact SlideCorner.checked|].
  split; [exact EarlyGround.checked|].
  split; [exact InputNeutral.checked|].
  split; [exact GroundChoice.checked|].
  split; [exact GroundFlags.checked|].
  split; [exact FlagPoll.checked|].
  split; [exact FastReset.checked|].
  split; [exact RearWalk.checked|].
  split; [exact Exit1186.checked|].
  split; [exact rail1177_contacts_checked|].
  split; [exact Rail1177.checked|].
  split; [exact Before1190.checked|].
  split; [exact Direct1185.checked|].
  split; [exact Transport1044.checked|].
  split; [exact Transfer1042.checked|].
  split; [exact Direct1042.checked|].
  split; [exact Delayed982.checked|].
  split; [exact Oblique982.checked|].
  split; [exact ChargeLimit.checked|].
  split; [exact Transport1042.checked|].
  split; [exact Turn1001.checked|].
  split; [exact T11Neighbors.checked|].
  split; [exact T11Sharp.checked|].
  split; [exact T11Floor.checked|].
  split; [exact T11Facing.checked|].
  split; [exact T11Pair.checked|].
  split; [exact T11Ground.checked|].
  split; [exact InsideRail.checked|].
  split; [exact FrontData.checked|].
  exact (conj pss_mesh_checked (conj pss_floor_window_checked
    (conj pss_source_checked (conj ground_source_checked (conj speed_source_checked
      (conj axis_speed_maximum (conj bounds (conj narrow_extrema target_requirements_checked)))))))).
Qed.
