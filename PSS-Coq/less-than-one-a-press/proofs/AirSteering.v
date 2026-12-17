(** Stick control in freefall. Restricted to the horizontal control
    routine, plus a displacement estimate at the incoming 1044 yaw.
    Action changes and collision resolution are separate. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Ctypes Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
  jp_mario_actions_moving us_mario_actions_moving
  jp_mario_step us_mario_step jp_surface_collision us_surface_collision jp_surface_load us_surface_load.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  InsideRail SlideSpeed T11Ground T11Facing Before1190 Rail1177.
Import PSSMesh Rail1177 ListNotations.
Module AirSteering.
Local Open Scope Z_scope.

Definition forward := Aim (-19890) (0,0) ((0,0),(0,0)) 0.

(** Bound direct stores and calls in the freefall steering routine.
    This is a syntax check. Other phases of an air update, including
    collisions, can change facing. *)
Fixpoint controls m forward sx sz vel wind approach (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ => true
  | Ssequence a b | Sifthenelse _ a b =>
      controls m forward sx sz vel wind approach a &&
      controls m forward sx sz vel wind approach b
  | Scall _ (Evar f _) _ => Pos.eqb f wind || Pos.eqb f approach
  | Sassign (Efield (Ederef (Etempvar p _) _) f _) _ =>
      Pos.eqb p m && (Pos.eqb f forward || Pos.eqb f sx || Pos.eqb f sz)
  | Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) f _)
      (Econst_int i _) _) _) _ =>
      Pos.eqb p m && Pos.eqb f vel && (Int.eq i Int.zero || idx2 i)
  | _ => false end.

Definition side_store side mag yaw sine s :=
  match s with
  | Ssequence
      (Sset t (Ederef (Ebinop Oadd (Evar f _)
        (Ebinop Oshr (Ecast (Etempvar q _) _) (Econst_int k _) _) _) _))
      (Sset u (Ebinop Omul (Ebinop Omul (Etempvar r _) (Etempvar v _) _)
        (Econst_single c _) _)) =>
      Pos.eqb f sine && Pos.eqb q yaw && Int.eq k (Int.repr 4) &&
      Pos.eqb u side && Pos.eqb r mag && Pos.eqb v t &&
      Int.eq (Float32.to_bits c) (Int.repr 1092616192)
  | _ => false end.
Definition call f s :=
  match s with Scall _ (Evar g _) _ => Pos.eqb g f | _ => false end.
Definition cap upper hi s :=
  match s with
  | Sassign (Efield _ f _) (Ebinop Oadd (Etempvar t _) (Econst_int k _) _) =>
    Pos.eqb f upper && Pos.eqb t hi && Int.eq k (Int.repr 5)
  | _ => false end.
Definition above_wall upper y s :=
  match s with
  | Ssequence
      (Ssequence _
        (Sifthenelse _ (Sset t (Econst_int one _))
          (Ssequence (Sset a (Efield _ f _))
            (Sset u (Ecast (Ebinop Ogt (Etempvar b _) (Etempvar c _) _) _)))))
      (Sifthenelse (Etempvar v _) Scontinue Sskip) =>
      Pos.eqb t u && Pos.eqb u v && Int.eq one Int.one && Pos.eqb f upper &&
      Pos.eqb b y && Pos.eqb c a
  | _ => false end.

(** The landing call reads the slide action and returns the setter
    result before testing first-person input. The earlier steep-floor
    guard, current input and reachable landing state remain separate. *)
Definition landing_call m cancel record s :=
  match s with
  | Ssequence (Ssequence
      (Scall (Some t) (Evar f _)
        [Etempvar p _; Eaddrof (Evar r _) _; _])
      (Sifthenelse (Etempvar u _) (Sreturn (Some (Econst_int k _))) Sskip)) _ =>
      Pos.eqb m p && Pos.eqb f cancel && Pos.eqb r record &&
      Pos.eqb t u && Int.eq k Int.one
  | _ => false end.
Definition slide_first m test land slide setter input s :=
  match s with
  | Ssequence
    (Ssequence (Scall (Some t) (Evar f _) [Etempvar p _])
      (Sifthenelse (Etempvar u _)
        (Ssequence
          (Ssequence (Sset a (Efield (Ederef (Etempvar d _) _) h _))
            (Scall (Some r) (Evar g _) [Etempvar n _; Etempvar b _; Econst_int k _]))
          (Sreturn (Some (Etempvar j _)))) Sskip))
    (Ssequence
      (Ssequence (Sset z (Efield (Ederef (Etempvar l _) _) i _))
        (Sifthenelse (Ebinop Oand (Etempvar q _) (Econst_int mode _) _) _ _)) _) =>
      Pos.eqb f test && Pos.eqb p m && Pos.eqb u t &&
      Pos.eqb d land && Pos.eqb h slide && Pos.eqb g setter &&
      Pos.eqb n m && Pos.eqb a b && Int.eq k Int.zero && Pos.eqb r j &&
      Pos.eqb l m && Pos.eqb i input && Pos.eqb z q && Int.eq mode (Int.repr 16)
  | _ => false end.
Definition last_slide tag slide def :=
  match def with
  | Composite name Struct [_;_;_;_;_;_;Member_plain field _] _ =>
    Pos.eqb name tag && Pos.eqb field slide
  | _ => false end.
Definition init_slide init :=
  match init with
  | [Init_int16 _; Init_int16 _; Init_int32 _; Init_int32 _; Init_int32 _;
     Init_int32 _; Init_int32 v] => Int.eq v (Int.repr 80)
  | _ => false end.

Module JP.
Import jp_mario_actions_airborne.
Definition steering :=
  occurs (call _common_air_action_step) (fn_body f_act_freefall) &&
  occurs (call _update_air_without_turn) (fn_body f_common_air_action_step) &&
  controls _m _forwardVel _slideVelX _slideVelZ _vel _check_horizontal_wind
    _approach_f32 (fn_body f_update_air_without_turn) &&
  occurs (side_store _sidewaysSpeed _intendedMag _intendedDYaw _gSineTable)
    (fn_body f_update_air_without_turn).
Import jp_surface_load.
Definition high := occurs (cap _upperY _maxY) (fn_body f_read_surface_data).
Import jp_surface_collision.
Definition vertical := occurs (above_wall _upperY _y) (fn_body f_find_wall_collisions_from_list).
Import jp_mario_actions_moving.
Definition landing :=
  landing_call _m _common_landing_cancels _sFreefallLandAction (fn_body f_act_freefall_land) &&
  occurs (slide_first _m _should_begin_sliding _landingAction _slideAction
    _set_mario_action _input) (fn_body f_common_landing_cancels) &&
  existsb (last_slide _LandingAction _slideAction) composites &&
  init_slide (gvar_init v_sFreefallLandAction).
End JP.

Module US.
Import us_mario_actions_airborne.
Definition steering :=
  occurs (call _common_air_action_step) (fn_body f_act_freefall) &&
  occurs (call _update_air_without_turn) (fn_body f_common_air_action_step) &&
  controls _m _forwardVel _slideVelX _slideVelZ _vel _check_horizontal_wind
    _approach_f32 (fn_body f_update_air_without_turn) &&
  occurs (side_store _sidewaysSpeed _intendedMag _intendedDYaw _gSineTable)
    (fn_body f_update_air_without_turn).
Import us_surface_load.
Definition high := occurs (cap _upperY _maxY) (fn_body f_read_surface_data).
Import us_surface_collision.
Definition vertical := occurs (above_wall _upperY _y) (fn_body f_find_wall_collisions_from_list).
Import us_mario_actions_moving.
Definition landing :=
  landing_call _m _common_landing_cancels _sFreefallLandAction (fn_body f_act_freefall_land) &&
  occurs (slide_first _m _should_begin_sliding _landingAction _slideAction
    _set_mario_action _input) (fn_body f_common_landing_cancels) &&
  existsb (last_slide _LandingAction _slideAction) composites &&
  init_slide (gvar_init v_sFreefallLandAction).
End US.

Definition air_code := JP.steering && US.steering && JP.high && US.high &&
  JP.vertical && US.vertical && JP.landing && US.landing.
Lemma air_code_ok : air_code = true.
Proof. vm_compute; reflexivity. Qed.

Definition rightward := Aim (-3506) (0,0) ((0,0),(0,0)) 0.
Definition coeff table :=
  match dir table forward, dir table rightward with
  | Some (Init_float32 a,_), Some (Init_float32 b,_) =>
      T11Facing.bounded a && T11Facing.bounded b &&
      match scaled a, scaled b with
      | Some i, Some j => (i =? -63323484) && (j =? -22220168)
      | _,_ => false end
  | _,_ => false end.
Local Open Scope R_scope.
Definition side m s := Float32.mul (Float32.mul m s) (single_int 10).
Definition lateral d := forall m s c,
  finite32 m -> 0 <= real32 m <= 1 ->
  In (Init_float32 s, Init_float32 c) (T11Facing.dirs d) ->
  finite32 (side m s) /\ -10 <= real32 (side m s) <= 10.
Lemma lateral_checked d : T11Facing.complete d = true -> lateral d.
Proof.
  intros D m s c F M I.
  destruct (T11Facing.entry_data T11Facing.road_boxes _ _ _ D I (or_introl eq_refl))
    as [B _]. apply T11Facing.unit in B as [Fs S].
  destruct (T11Ground.mul13 _ _ F Fs ltac:(nra)) as [U [R _]].
  assert (V : -1 <= real32 (Float32.mul m s) <= 1).
  { destruct (exact_int 1 ltac:(lia)) as [P _].
    destruct (exact_int (-1) ltac:(lia)) as [N _].
    change (real32 (single_int 1) = 1) in P.
    change (real32 (single_int (-1)) = -1) in N.
    rewrite R, <- N, <- P, <- (rn_repr (single_int (-1))), <- (rn_repr (single_int 1)).
    split; apply rn_le; nra. }
  destruct (exact_int 10 ltac:(lia)) as [P Fp].
  destruct (exact_int (-10) ltac:(lia)) as [N _].
  change (real32 (single_int 10) = 10) in P.
  change (real32 (single_int (-10)) = -10) in N.
  destruct (T11Ground.mul13 _ _ U Fp ltac:(nra)) as [A [Y _]].
  unfold side. split; [exact A|].
  rewrite Y, <- N, <- P, <- (rn_repr (single_int (-10))), <- (rn_repr (single_int 10)).
  split; apply rn_le; rewrite ?rn_repr; nra.
Qed.

Definition component a b v s :=
  Float32.add (Float32.mul v a) (Float32.mul s b).
Definition west table := forall a c b e,
  dir table forward = Some (Init_float32 a, Init_float32 c) ->
  dir table rightward = Some (Init_float32 b, Init_float32 e) ->
  forall v s, finite32 v -> 315 <= real32 v <= 325 ->
  finite32 s -> -10 <= real32 s <= 10 ->
  finite32 (component a b v s) /\ real32 (component a b v s) < -587/2.
Lemma west_checked table : coeff table = true -> west table.
Proof.
  intros C a c b e H I v s F V G S.
  unfold coeff in C. rewrite H,I in C.
  destruct (scaled a) as [x|] eqn:X; destruct (scaled b) as [y|] eqn:Y;
    repeat rewrite andb_true_iff in C; try tauto; try solve [intuition discriminate].
  destruct C as [[A B] [L M]].
  apply Z.eqb_eq in L,M. subst x y.
  apply T11Facing.unit in A as [Fa _].
  apply T11Facing.unit in B as [Fb _].
  apply scaled_exact in X,Y.
  change (real32 a = -63323484 / 67108864) in X.
  change (real32 b = -22220168 / 67108864) in Y.
  destruct (T11Ground.mul13 _ _ F Fa ltac:(rewrite X; lra)) as [U [_ P]].
  destruct (T11Ground.mul13 _ _ G Fb ltac:(rewrite Y; lra)) as [W [_ Q]].
  rewrite X in P. rewrite Y in Q.
  destruct (T11Ground.plus13 _ _ U W ltac:(lra)) as [Zf [_ Rz]].
  split; [exact Zf|]. unfold component. lra.
Qed.

(** Start after the drop quarter. Allow one hundredth of net X error
    per air update. Each speed and side term may be chosen separately. *)
Definition air_x table a b x X :=
  exists v s c e,
    dir table forward = Some (Init_float32 a, Init_float32 c) /\
    dir table rightward = Some (Init_float32 b, Init_float32 e) /\
    finite32 v /\ 315 <= real32 v <= 325 /\ finite32 s /\ -10 <= real32 s <= 10 /\
    X <= x + real32 (component a b v s) + 1/100.
Definition past table := forall a b x y z w, x <= 2230 ->
  air_x table a b x y -> air_x table a b y z -> air_x table a b z w -> w < 1350.
Lemma past_checked table : west table -> past table.
Proof.
  intros H a b x y z w X.
  assert (Step : forall r t, air_x table a b r t -> t < r - 587/2 + 1/100).
  { intros r t [v [s [c [e [A [B [F [V [G [S E]]]]]]]]]].
    pose proof (proj2 (H _ _ _ _ A B _ _ F V G S)). lra. }
  intros L M N. apply Step in L,M,N. lra.
Qed.

Definition boundary :=
  air_code = true /\ lateral T11Facing.jp /\ lateral T11Facing.us /\
  west T11Facing.jp /\ west T11Facing.us /\ past T11Facing.jp /\ past T11Facing.us.
Theorem checked : boundary.
Proof.
  assert (J : west T11Facing.jp) by (apply west_checked; vm_compute; reflexivity).
  assert (U : west T11Facing.us) by (apply west_checked; vm_compute; reflexivity).
  split; [exact air_code_ok|].
  split; [exact (lateral_checked _ T11Facing.jp_ok)|].
  split; [exact (lateral_checked _ T11Facing.us_ok)|].
  exact (conj J (conj U (conj (past_checked _ J) (past_checked _ U)))).
Qed.
End AirSteering.

Theorem air_steering_checked : AirSteering.boundary.
Proof. exact AirSteering.checked. Qed.
