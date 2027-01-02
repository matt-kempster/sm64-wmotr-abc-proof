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
From PSS.Proofs Require Import RoryApproach RoryThird Rory890 RoryArch RoryFlight RoryRail RoryPlatform.
From PSS.Proofs Require Import Return1509.
From PSS.Proofs Require Import Road1184.
From PSS.Proofs Require Import Timing1015.
From PSS.Proofs Require Import Drop1191.
From PSS.Proofs Require Import Turn1191.
From PSS.Proofs Require Import Bidirectional.
From PSS.Proofs Require Import Last900.
From PSS.Proofs Require Import Outer975.
From PSS.Proofs Require Import Exit1507.
From PSS.Proofs Require Import AirLip.
From PSS.Proofs Require Import Wall758 Even758.
From PSS.Proofs Require Import PinReturn.
From PSS.Proofs Require Import Arch544.
From PSS.Proofs Require Import RightArch.
From PSS.Proofs Require Import RightWindow.
From PSS.Proofs Require Import LipOpt.
From PSS.Proofs Require Import Return1502.
From PSS.Proofs Require Import Landing1494 SkipPin SkipCorrection SkipGround SkipDistance Lift1021 Drift SkipFlight ArchExit HoldCadence HoldApproach BounceClock BendFlight FirstArch Headroom.
From PSS.Proofs Require Import Relaunch Incoming1510 FreshSlide FreshAir SlideCarry ReturnAir.
From PSS.Proofs Require Import BrakePeaks PillarSpeed PinSpeed ChargeMax BendSpeed LowerPeaks.
From PSS.Proofs Require Import Turn1187 PinEntry PinGap PinSustain Before1050 PinLastWall PinLanding PinLate PinShift PinFeed.
From PSS.Proofs Require Import Climb1244 Rebound14 Launch1597 Flight1591 Direct1597 Spent1541 Rebound19 RemoteSlide RemotePush BounceLift LiftEntry Late1541 CastWitness LatePush RoadPoll.
From PSS.Proofs Require Import NearFinish.
From PSS.Proofs Require Import Back1585.
From PSS.Proofs Require Import AimLaunch.
From PSS.Proofs Require Import DeckFloor DeckPound.
From PSS.Proofs Require Import AimWalls AimTurns AimAir AimBoxes.
From PSS.Proofs Require Import AirLead.
From PSS.Proofs Require Import ResetChain.
From PSS.Proofs Require Import FourReturns.
From PSS.Proofs Require Import FourRise.
From PSS.Proofs Require Import FourBridge.
From PSS.Proofs Require Import LandingDispatch.
From PSS.Proofs Require Import FourLanding.
From PSS.Proofs Require Import Supported1597.
From PSS.Proofs Require Import Layers.
From PSS.Proofs Require Import Edge1591.
From PSS.Proofs Require Import Turn1591.
From PSS.Proofs Require Import StairAgain.
From PSS.Proofs Require Import Deep1599.
From PSS.Proofs Require Import BoxStar.
From PSS.Proofs Require Import PickupWindows.
From PSS.Proofs Require Import TwoVisits.
From PSS.Proofs Require Import Uphill.
From PSS.Proofs Require Import RolloutExit.
From PSS.Proofs Require Import ReturnStar.
From PSS.Proofs Require Import ClimbRoad.
From PSS.Proofs Require Import ClimbPeak.
From PSS.Proofs Require Import ClimbLedge.
From PSS.Proofs Require Import RailApproach.
From PSS.Proofs Require Import Seam770.
From PSS.Proofs Require Import BendWest.
From PSS.Proofs Require Import TwinLanding.
From PSS.Proofs Require Import TwinApproach.
From PSS.Proofs Require Import RailCut.
From PSS.Proofs Require Import TwinCuboids.
From PSS.Proofs Require Import TwinDrift.
From PSS.Proofs Require Import TwinPillar.
From PSS.Proofs Require Import Join1033.
From PSS.Proofs Require Import ClockLanding.
From PSS.Proofs Require Import FreeRail.
From PSS.Proofs Require Import MidairClock.
From PSS.Proofs Require Import RailWindow.
From PSS.Proofs Require Import RailTurn.
From PSS.Proofs Require Import RailRepeat.
From PSS.Proofs Require Import RailEdge.
From PSS.Proofs Require Import RailFirst.
From PSS.Proofs Require Import RailSeven.
From PSS.Proofs Require Import Rail1516.
From PSS.Proofs Require Import RailAll.
From PSS.Proofs Require Import RailImpact.
From PSS.Proofs Require Import RailLip.
From PSS.Proofs Require Import RailPrice.
From PSS.Proofs Require Import RailRoad.
From PSS.Proofs Require Import ReturnT11.
From PSS.Proofs Require Import ClimbRoute.
From PSS.Proofs Require Import CrestReturn.
From PSS.Proofs Require Import HillRoute.
From PSS.Proofs Require Import StaticAltitude.
From PSS.Proofs Require Import RiseToRail.
From PSS.Proofs Require Import BelowSeam FirstAscent SlideOffset GlanceExit.
From PSS.Proofs Require Import Brush784.
From PSS.Proofs Require Import BrushSlow.
From PSS.Proofs Require Import BrushEntry.
From PSS.Proofs Require Import WestRhythm WestCrest.
From PSS.Proofs Require Import ReturnHeight EastRange WestRange.
From PSS.Proofs Require Import ReturnBands RailBands WestFan.
From PSS.Proofs Require Import LedgeFlight.
From PSS.Proofs Require Import BellyStep.
From PSS.Proofs Require Import BellyContact BellyCancels BellyInterrupt.
From PSS.Proofs Require Import WallHug.
From PSS.Proofs Require Import WallTakeoff.
From PSS.Proofs Require Import DelayedExit DelayedWindow.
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

(** From either lower charge to the last direct 1510 quarter.
    Loss means the difference of two speed magnitudes. It counts updates
    only on a segment that loses at least one unit per update. The rear
    flight and air/walk schedules are conditional as in their sources.
    No path, wall order, or control history is presumed to realize them. *)
Module T11Cost.

Definition limits (v : R) :=
  376784/1000 - v < 71 /\
  (forall u l e, Transport1042.steps u v l e -> u <= 376784/1000 ->
     l <= 71 * (376784/1000 - 35) + e) /\
  forall side x z a b si co loss,
    ChargeLimit.reset x z -> Rabs (real32 x) <= 10 ->
    ChargeLimit.regular x z a b si co loss ->
    let m := real32 (ChargeLimit.release side x z a b si co loss) in
    m - v < 96 /\
    Transport1042.rear_budget m - v <
      match side with ChargeLimit.East => 71 | ChargeLimit.West => 72 end /\
    (forall n, Before1190.retained m n v -> (n <= 57)%Z) /\
    (side = ChargeLimit.East -> Rabs (real32 x) <= 1 -> 30604/100 <= v ->
       forall n, Before1190.retained m n v -> (n <= 56)%Z).

Lemma sufficient v : 30595/100 <= v -> limits v.
Proof.
  intro V. split; [lra|]. split.
  - intros u l e S U. pose proof (Transport1042.at_most _ _ _ _ 70 (376784/1000)
      S U ltac:(lra) ltac:(lra)) as D. lra.
  - intros side x z a b si co loss R X G m.
    destruct (ChargeLimit.release_checked side x z a b si co loss R X G) as [W N].
    fold m in W, N.
    assert (B : m < 401530/1000) by (destruct side; unfold ChargeLimit.wide in W; lra).
    split; [lra|]. split.
    + pose proof (Transport1042.rear_cost m).
      destruct side; unfold ChargeLimit.wide in W; lra.
    + split.
      * intros n H. unfold Before1190.retained in H.
        destruct (Z_le_gt_dec n 57); [assumption|].
        assert (58 <= IZR n) by (apply IZR_le; lia). exfalso. lra.
      * intros E Y L n H. subst side. specialize (N Y).
        unfold ChargeLimit.narrow in N. unfold Before1190.retained in H.
        destruct (Z_le_gt_dec n 56); [assumption|].
        assert (57 <= IZR n) by (apply IZR_le; lia). exfalso. lra.
Qed.

(** The 57th unit is ruled out on the narrow east schedule for
    a corrected facing-table exit, but not by the slide minimum alone. *)
Definition facing d := forall p q h a b s,
  In (Init_float32 a, Init_float32 b) (T11Facing.dirs d) ->
  T11Ground.finite_position p -> T11Ground.finite_position q -> small_speed s ->
  993 <= real32 p -> real32 q <= -5614 ->
  let hit := fun exit => T11Facing.target exit p q (Float32.mul a s) (Float32.mul b s) h in
  (hit false -> limits (Rabs (real32 s))) /\
  (hit true -> limits (Rabs (real32 s)) /\ 30604/100 <= Rabs (real32 s)).

Lemma facing_checked d : T11Facing.cases d -> facing d.
Proof.
  intros [C [_ [_ [E _]]]] p q h a b s I P Q S X Zs hit.
  destruct C as [_ [_ [_ [_ [_ [_ [_ C]]]]]]].
  destruct E as [_ [_ [_ [_ [_ [_ [_ E]]]]]]].
  destruct (exact_int 993 ltac:(lia)) as [X0 _].
  destruct (exact_int (-5614) ltac:(lia)) as [Z0 _].
  change (real32 (single_int 993) = 993) in X0.
  change (real32 (single_int (-5614)) = -5614) in Z0.
  split; intro T.
  - specialize (C _ _ _ _ _ _ I P Q S ltac:(lra) ltac:(lra) T).
    apply sufficient. eapply Rle_trans; [|exact C].
    change (30595/100 <= 10025676 * /32768). lra.
  - specialize (E _ _ _ _ _ _ I P Q S ltac:(lra) ltac:(lra) T).
    assert (L : 30604/100 <= Rabs (real32 s)).
    { eapply Rle_trans; [|exact E].
      change (30604/100 <= 10028504 * /32768). lra. }
    split; [apply sufficient; lra|exact L].
Qed.

Definition slide := forall p q h a b,
  T11Ground.finite_position p -> T11Ground.finite_position q ->
  T11Floor.start false p q h -> small_speed a -> small_speed b ->
  T11Facing.target true p q a b h -> limits (real32 (speed32 a b)).

Lemma slide_checked : slide.
Proof.
  intros p q h a b P Q F A B T. apply sufficient.
  pose proof (T11Sharp.displayed_min false p q h a b P Q F A B
    (T11Sharp.target_necessary _ _ _ _ _ T)) as M.
  eapply Rle_trans; [|exact M].
  change (30595/100 <= 10026562 * /32768). lra.
Qed.

Definition boundary := slide /\ facing T11Facing.us /\ facing T11Facing.jp.
Theorem checked : boundary.
Proof.
  destruct T11Facing.checked as [_ [_ [_ [U J]]]].
  exact (conj slide_checked (conj (facing_checked _ U) (facing_checked _ J))).
Qed.
End T11Cost.

Theorem pss_speed_boundary :
  Layers.boundary /\
  Edge1591.boundary /\
  Turn1591.boundary /\
  StairAgain.boundary /\
  Deep1599.boundary /\
  Supported1597.boundary /\
  AirLead.boundary /\
  ResetChain.boundary /\
  FourReturns.boundary /\
  FourRise.boundary /\
  FourBridge.boundary /\
  LandingDispatch.boundary /\
  FourLanding.boundary /\
  AimBoxes.boundary /\
  AimWalls.boundary /\
  AimTurns.boundary /\
  AimAir.boundary /\
  DeckPound.boundary /\
  DeckFloor.boundary /\
  AimLaunch.boundary /\
  Back1585.boundary /\
  RoadPoll.boundary /\
  LatePush.boundary /\
  Late1541.boundary /\
  CastWitness.boundary /\
  BounceLift.boundary /\
  LiftEntry.boundary /\
  RemotePush.boundary /\
  Rebound19.boundary /\
  Spent1541.boundary /\
  Direct1597.boundary /\
  Launch1597.boundary /\ Flight1591.boundary /\
  Rebound14.boundary /\
  Climb1244.boundary /\
  NearFinish.boundary /\
  BoxStar.boundary /\
  PickupWindows.boundary /\
  TwoVisits.boundary /\
  Uphill.boundary /\
  RolloutExit.boundary /\
  ReturnStar.boundary /\
  ClimbRoad.boundary /\
  ClimbPeak.boundary /\
  ClimbLedge.boundary /\
  RailApproach.boundary /\
  Seam770.boundary /\
  BendWest.boundary /\
  TwinLanding.boundary /\
  TwinApproach.boundary /\
  RailCut.boundary /\
  TwinCuboids.boundary /\
  TwinDrift.boundary /\
  TwinPillar.boundary /\
  Join1033.boundary /\
  ClockLanding.boundary /\
  FreeRail.boundary /\
  MidairClock.boundary /\
  RailWindow.boundary /\
  RailTurn.boundary /\
  RailRepeat.boundary /\
  RailEdge.boundary /\
  RailFirst.boundary /\
  RailSeven.boundary /\
  Rail1516.boundary /\
  RailAll.boundary /\
  RailImpact.boundary /\
  RailLip.boundary /\
  RailPrice.boundary /\
  RailRoad.boundary /\
  ReturnT11.boundary /\
  ClimbRoute.boundary /\
  CrestReturn.boundary /\
  HillRoute.boundary /\
  HillRoute.observable /\
  StaticAltitude.boundary /\
  RiseToRail.boundary /\
  BelowSeam.boundary /\
  FirstAscent.boundary /\
  GlanceExit.boundary /\
  Brush784.boundary /\
  BrushSlow.boundary /\
  BrushEntry.boundary /\
  WestRhythm.boundary /\
  WestCrest.boundary /\
  ReturnHeight.boundary /\
  EastRange.boundary /\
  WestRange.boundary /\
  ReturnBands.boundary /\
  RailBands.boundary /\
  LedgeFlight.boundary /\
  BellyStep.boundary /\
  BellyContact.boundary /\
  BellyCancels.boundary /\
  BellyInterrupt.boundary /\
  WestFan.boundary /\
  PinFeed.boundary /\
  PinShift.boundary /\
  PinLate.boundary /\
  PinLanding.boundary /\
  PinLastWall.boundary /\
  Before1050.boundary /\
  PinSustain.boundary /\
  PinGap.boundary /\
  PinEntry.boundary /\
  Turn1187.boundary /\
  ChargeMax.boundary /\
  BendSpeed.boundary /\
  LowerPeaks.boundary /\
  BrakePeaks.boundary /\
  PillarSpeed.boundary /\
  PinSpeed.boundary /\
  ReturnAir.boundary /\
  SlideCarry.boundary /\
  WallHug.boundary /\
  WallTakeoff.boundary /\
  FreshSlide.boundary /\
  FreshAir.boundary /\
  Incoming1510.boundary /\
  Relaunch.boundary /\
  SkipPin.boundary /\
  SkipCorrection.boundary /\
  SkipGround.boundary /\
  SkipDistance.boundary /\
  Lift1021.boundary /\
  Drift.boundary /\
  SkipFlight.boundary /\
  ArchExit.boundary /\
  HoldCadence.boundary /\
  HoldApproach.boundary /\
  BounceClock.boundary /\
  BendFlight.boundary /\
  FirstArch.boundary /\
  Headroom.boundary /\
  Return1502.boundary /\
  LipOpt.boundary /\
  RightWindow.boundary /\
  RightArch.boundary /\
  Arch544.boundary /\
  PinReturn.boundary /\
  Wall758.boundary /\ Even758.boundary /\
  AirLip.boundary /\
  Exit1507.boundary /\
  Outer975.boundary /\
  Last900.boundary /\
  Bidirectional.boundary /\
  Turn1191.boundary /\
  Drop1191.boundary /\
  Timing1015.boundary /\
  Road1184.boundary /\
  Return1509.boundary /\
  RoryPlatform.boundary /\
  RoryRail.boundary /\
  RoryFlight.boundary /\
  RoryArch.boundary /\
  Rory890.boundary /\ RoryThird.boundary /\ RoryApproach.boundary /\
  T11Cost.boundary /\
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
  DelayedExit.boundary /\ DelayedWindow.boundary /\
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
  split; [exact layers_checked|].
  split; [exact edge_1591_checked|].
  split; [exact turn_1591_checked|].
  split; [exact stair_again_checked|].
  split; [exact deep_1599_checked|].
  split; [exact supported_1597_checked|].
  split; [exact air_lead_checked|].
  split; [exact reset_chain_checked|].
  split; [exact four_returns_checked|].
  split; [exact four_rise_checked|].
  split; [exact four_bridge_checked|].
  split; [exact landing_dispatch_checked|].
  split; [exact four_landing_checked|].
  split; [exact aim_boxes_checked|].
  split; [exact aim_walls_checked|].
  split; [exact aim_turns_checked|].
  split; [exact aim_air_checked|].
  split; [exact deck_pound_checked|].
  split; [exact deck_floor_checked|].
  split; [exact aim_launch_checked|].
  split; [exact back1585_checked|].
  split; [exact road_poll_checked|].
  split; [exact late_push_checked|].
  split; [exact late1541_checked|].
  split; [exact cast_witness_checked|].
  split; [exact bounce_lift_checked|].
  split; [exact lift_entry_checked|].
  split; [exact remote_push_checked|].
  split; [exact rebound19_checked|].
  split; [exact spent1541_checked|].
  split; [exact direct1597_checked|].
  split; [exact launch1597_checked|].
  split; [exact flight1591_checked|].
  split; [exact rebound14_checked|].
  split; [exact climb1244_checked|].
  split; [exact near_finish_checked|].
  split; [exact box_star_checked|].
  split; [exact pickup_windows_checked|].
  split; [exact two_visits_checked|].
  split; [exact uphill_checked|].
  split; [exact rollout_exit_checked|].
  split; [exact return_star_checked|].
  split; [exact climb_road_checked|].
  split; [exact climb_peak_checked|].
  split; [exact climb_ledge_checked|].
  split; [exact rail_approach_checked|].
  split; [exact seam770_checked|].
  split; [exact bend_west_checked|].
  split; [exact twin_landing_checked|].
  split; [exact twin_approach_checked|].
  split; [exact rail_cut_checked|].
  split; [exact twin_cuboids_checked|].
  split; [exact twin_drift_checked|].
  split; [exact twin_pillar_checked|].
  split; [exact join1033_checked|].
  split; [exact clock_landing_checked|].
  split; [exact free_rail_checked|].
  split; [exact midair_clock_checked|].
    split; [exact rail_window_checked|].
    split; [exact rail_turn_checked|].
    split; [exact rail_repeat_checked|].
    split; [exact rail_edge_checked|].
    split; [exact rail_first_checked|].
    split; [exact rail_seven_checked|].
    split; [exact rail1516_checked|].
    split; [exact rail_all_checked|].
    split; [exact rail_impact_checked|].
    split; [exact rail_lip_checked|].
    split; [exact rail_price_checked|].
    split; [exact rail_road_checked|].
  split; [exact return_t11_checked|].
  split; [exact climb_route_checked|].
  split; [exact crest_return_checked|].
  split; [exact hill_route_checked|].
  split; [exact hill_screen_checked|].
  split; [exact static_altitude_checked|].
  split; [exact rise_to_rail_checked|].
  split; [exact below_seam_checked|].
  split; [exact first_ascent_checked|].
  split; [exact glance_exit_checked|].
  split; [exact brush784_checked|].
  split; [exact brush_slow_checked|].
  split; [exact brush_entry_checked|].
  split; [exact west_rhythm_checked|].
  split; [exact west_crest_checked|].
  split; [exact return_height_checked|].
  split; [exact east_range_checked|].
  split; [exact west_range_checked|].
  split; [exact return_bands_checked|].
  split; [exact rail_bands_checked|].
  split; [exact ledge_flight_checked|].
  split; [exact belly_step_checked|].
  split; [exact belly_contact_checked|].
  split; [exact belly_cancels_checked|].
  split; [exact belly_interrupt_checked|].
  split; [exact west_fan_checked|].
  split; [exact pin_feed_checked|].
  split; [exact pin_shift_checked|].
  split; [exact pin_late_checked|].
  split; [exact pin_landing_checked|].
  split; [exact pin_last_wall_checked|].
  split; [exact before1050_checked|].
  split; [exact pin_sustain_checked|].
  split; [exact pin_gap_checked|].
  split; [exact pin_entry_checked|].
  split; [exact turn1187_checked|].
  split; [exact charge_max_checked|].
  split; [exact bend_speed_checked|].
  split; [exact lower_peaks_checked|].
  split; [exact brake_peaks_checked|].
  split; [exact pillar_speed_checked|].
  split; [exact pin_speed_checked|].
  split; [exact return_air_checked|].
  split; [exact slide_carry_checked|].
  split; [exact wall_hug_checked|].
  split; [exact wall_takeoff_checked|].
  split; [exact fresh_slide_checked|].
  split; [exact fresh_air_checked|].
  split; [exact incoming1510_checked|].
  split; [exact relaunch_checked|].
  split; [exact skip_pin_checked|].
  split; [exact skip_correction_checked|].
  split; [exact skip_ground_checked|].
  split; [exact skip_distance_checked|].
  split; [exact lift_1021_checked|].
  split; [exact drift_checked|].
  split; [exact skip_flight_checked|].
  split; [exact arch_exit_checked|].
  split; [exact hold_cadence_checked|].
  split; [exact hold_approach_checked|].
  split; [exact bounce_clock_checked|].
  split; [exact bend_flight_checked|].
  split; [exact first_arch_checked|].
  split; [exact headroom_checked|].
  split; [exact return_1502_checked|].
  split; [exact departure_1040_checked|].
  split; [exact right_window_checked|].
  split; [exact right_arch_checked|].
  split; [exact arch544_checked|].
  split; [exact pin_return_checked|].
  split; [exact wall758_checked|].
  split; [exact even758_checked|].
  split; [exact air_lip_checked|].
  split; [exact exit1507_checked|].
  split; [exact outer975_checked|].
  split; [exact last900_checked|].
  split; [exact bidirectional_checked|].
  split; [exact turn1191_checked|].
  split; [exact drop1191_checked|].
  split; [exact timing1015_checked|].
  split; [exact Road1184.checked|].
  split; [exact Return1509.checked|].
  split; [exact RoryPlatform.checked|].
  split; [exact RoryRail.checked|].
  split; [exact RoryFlight.checked|].
  split; [exact RoryArch.checked|].
  split; [exact Rory890.checked|].
  split; [exact RoryThird.checked|]. split; [exact RoryApproach.checked|].
  split; [exact T11Cost.checked|].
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
  split; [exact DelayedExit.checked|].
  split; [exact DelayedWindow.checked|].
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
