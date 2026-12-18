(** Facing versus intended yaw. Syntax checks concern direct statements,
    not effects of callees or aliases. Equations below are conditional on
    the named kind of movement executing with the specified inputs. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Ctypes Cop Integers.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_math_util us_math_util
  jp_mario_actions_moving us_mario_actions_moving
  jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source SecondTurn Aim1001.
Import ListNotations SecondTurn.
Module YawControl.
Local Open Scope Z_scope.

Definition face m f (e:expr) :=
  match e with
  | Ederef (Ebinop Oadd a (Econst_int i _) _) _ =>
      Aim1001.member m f a && Int.eq i Int.one
  | _ => false end.

Definition joystick m controller sy sx atan area camera yaw intended s :=
  match s with
  | Ssequence
      (Ssequence (Sset y ey) (Ssequence (Sset x ex)
        (Scall (Some a) (Evar f _) [Eunop Oneg (Etempvar u _) _;Etempvar v _])))
      (Ssequence (Sset p ep) (Ssequence (Sset q eq') (Ssequence (Sset z ez)
        (Sassign dst (Ebinop Oadd (Etempvar r _) (Etempvar t _) _))))) =>
    Aim1001.member controller sy ey && Aim1001.member controller sx ex &&
    Pos.eqb f atan && Pos.eqb y u && Pos.eqb x v &&
    Aim1001.member m area ep && Aim1001.member p camera eq' &&
    Aim1001.member q yaw ez && Aim1001.member m intended dst &&
    Pos.eqb a r && Pos.eqb z t
  | _ => false end.

Definition neutral m f intended s :=
  match s with
  | Ssequence (Sset a e) (Sassign dst (Etempvar b _)) =>
    face m f e && Aim1001.member m intended dst && Pos.eqb a b
  | _ => false end.

Definition walking m f intended approach s :=
  match s with
  | Ssequence
      (Ssequence (Sset a u) (Ssequence (Sset b v)
        (Scall (Some r) (Evar fn _)
          [Ecast (Ebinop Osub (Etempvar x _) (Etempvar y _) _) (Tint I16 Signed _);
           Econst_int zero _;Econst_int inc _;Econst_int dec _])))
      (Ssequence (Sset c w)
        (Sassign dst (Ebinop Osub (Etempvar p _) (Etempvar q _) _))) =>
    Aim1001.member m intended u && face m f v && Aim1001.member m intended w &&
    face m f dst && Pos.eqb fn approach && Pos.eqb a x && Pos.eqb b y &&
    Pos.eqb c p && Pos.eqb r q && Int.eq zero Int.zero &&
    Int.eq inc (Int.repr 2048) && Int.eq dec (Int.repr 2048)
  | _ => false end.

Definition slide_store m f slide rel s :=
  match s with
  | Ssequence (Sset a e)
      (Sassign dst (Ebinop Oadd (Etempvar b _) (Etempvar c _) _)) =>
    Aim1001.member m slide e && face m f dst && Pos.eqb a b && Pos.eqb c rel
  | _ => false end.

(** Check every branch, including switch cases. Calls deliberately have
    no bearing on this direct-store test. *)
Fixpoint no_store m f (s:statement) : bool :=
  match s with
  | Sassign dst _ => negb (face m f dst)
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => no_store m f a && no_store m f b
  | Sswitch _ cases => no_cases m f cases
  | Slabel _ b => no_store m f b
  | _ => true end
with no_cases m f (cases:labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ a b => no_store m f a && no_cases m f b
  end.

(** Both versions of approach_s32 add or subtract the increment and
    clamp overshoot to target. Check parameter order and all temporaries. *)
Definition clamp fn :=
  match fn_params fn, fn_body fn with
  | [(cur,_);(target,_);(inc,_);(dec,_)],
    Ssequence
      (Sifthenelse (Ebinop Olt (Etempvar a _) (Etempvar b _) _)
        (Ssequence (Sset c (Ebinop Oadd (Etempvar d _) (Etempvar i _) _))
          (Sifthenelse (Ebinop Ogt (Etempvar e _) (Etempvar f _) _)
            (Sset g (Etempvar h _)) Sskip))
        (Ssequence (Sset j (Ebinop Osub (Etempvar k _) (Etempvar l _) _))
          (Sifthenelse (Ebinop Olt (Etempvar m _) (Etempvar n _) _)
            (Sset p (Etempvar q _)) Sskip)))
      (Sreturn (Some (Etempvar r _))) =>
    forallb (Pos.eqb cur) [a;c;d;e;g;j;k;m;p;r] &&
    forallb (Pos.eqb target) [b;f;h;n;q] && Pos.eqb inc i && Pos.eqb dec l
  | _,_ => false end.

Module JP.
Module M := jp_mario.
Module G := jp_mario_actions_moving.
Module A := jp_mario_actions_airborne.
Definition code :=
  clamp jp_math_util.f_approach_s32 &&
  occurs (joystick M._m M._controller M._stickY M._stickX M._atan2s M._area
     M._camera M._yaw M._intendedYaw) (fn_body M.f_update_mario_joystick_inputs) &&
  occurs (neutral M._m M._faceAngle M._intendedYaw) (fn_body M.f_update_mario_joystick_inputs) &&
  occurs (walking G._m G._faceAngle G._intendedYaw G._approach_s32)
    (fn_body G.f_update_walking_speed) &&
  occurs (slide_store G._m G._faceAngle G._slideYaw G._newFacingDYaw)
    (fn_body G.f_update_sliding_angle) &&
  Aim1001.JP.code &&
  forallb (fun fn => no_store G._m G._faceAngle (fn_body fn))
    [G.f_act_decelerating;G.f_act_braking;G.f_update_decelerating_speed;
     G.f_act_crouch_slide;G.f_act_move_punching;G.f_act_dive_slide] &&
  forallb (fun fn => no_store A._m A._faceAngle (fn_body fn))
    [A.f_update_air_without_turn;A.f_act_freefall;A.f_act_jump_kick;
     A.f_act_backward_rollout;A.f_act_forward_rollout;A.f_act_dive].
End JP.
Module US.
Module M := us_mario.
Module G := us_mario_actions_moving.
Module A := us_mario_actions_airborne.
Definition code :=
  clamp us_math_util.f_approach_s32 &&
  occurs (joystick M._m M._controller M._stickY M._stickX M._atan2s M._area
     M._camera M._yaw M._intendedYaw) (fn_body M.f_update_mario_joystick_inputs) &&
  occurs (neutral M._m M._faceAngle M._intendedYaw) (fn_body M.f_update_mario_joystick_inputs) &&
  occurs (walking G._m G._faceAngle G._intendedYaw G._approach_s32)
    (fn_body G.f_update_walking_speed) &&
  occurs (slide_store G._m G._faceAngle G._slideYaw G._newFacingDYaw)
    (fn_body G.f_update_sliding_angle) &&
  Aim1001.US.code &&
  forallb (fun fn => no_store G._m G._faceAngle (fn_body fn))
    [G.f_act_decelerating;G.f_act_braking;G.f_update_decelerating_speed;
     G.f_act_crouch_slide;G.f_act_move_punching;G.f_act_dive_slide] &&
  forallb (fun fn => no_store A._m A._faceAngle (fn_body fn))
    [A.f_update_air_without_turn;A.f_act_freefall;A.f_act_jump_kick;
     A.f_act_backward_rollout;A.f_act_forward_rollout;A.f_act_dive].
End US.

(** Positive stick magnitude adds camera yaw. The dead zone copies facing.
    The walk uses approach_s32 on the signed difference. *)
Definition intended (stick:option Z) camera h :=
  match stick with None => h | Some a => short (a+camera) end.
Definition approach d :=
  if d <? 0 then Z.min 0 (d+2048) else Z.max 0 (d-2048).
Definition walk h i := short (i-approach (short (i-h))).
Definition budget h r limit :=
  exists k, -limit <= r-h+65536*k <= limit.

Lemma walking_limit h i : budget h (walk h i) 2048.
Proof.
  unfold walk, budget.
  destruct (short_spec (i-h)) as [D [j E]].
  destruct (short_spec (i-approach (short (i-h)))) as [_ [k F]].
  exists (j-k). unfold approach in *.
  destruct (short (i-h) <? 0) eqn:L; [apply Z.ltb_lt in L|apply Z.ltb_ge in L]; lia.
Qed.

(** The slide yaw comes from the updated horizontal vector. This is the
    integer case split in update_sliding_angle, including the asymmetric
    endpoints. The result is relative to slide yaw, not stick yaw. *)
Definition adjusted d :=
  if (0 <? d) && (d <=? 16384) then Z.max 0 (d-512)
  else if (-16384 <? d) && (d <? 0) then Z.min 0 (d+512)
  else if (16384 <? d) && (d <? 32768) then Z.min 32768 (d+512)
  else if (-32768 <? d) && (d <? -16384) then Z.max (-32768) (d-512)
  else d.
Definition slide h s := short (s+adjusted (short (h-s))).
Lemma adjust_limit d : -512 <= adjusted d-d <= 512.
Proof.
  unfold adjusted.
  repeat match goal with
  | |- context[if ?b then _ else _] =>
    let H := fresh in destruct b eqn:H;
    [rewrite andb_true_iff in H; repeat rewrite Z.ltb_lt in H;
      try rewrite Z.leb_le in H; lia|]
  end. lia.
Qed.
Lemma sliding_limit h s : budget h (slide h s) 512.
Proof.
  unfold slide, budget.
  destruct (short_spec (h-s)) as [_ [j D]].
  destruct (short_spec (s+adjusted (short (h-s)))) as [_ [k E]].
  pose proof (adjust_limit (short (h-s))). exists (-j-k). lia.
Qed.

Definition boundary :=
  JP.code = true /\ US.code = true /\
  (forall h i, budget h (walk h i) 2048) /\
  (forall h s, budget h (slide h s) 512) /\
  adjusted (-16384) = -16384 /\ adjusted 16384 = 15872 /\
  walk 9448 (intended (Some 0) 7290 9448) = 7400 /\
  walk 7400 (intended (Some 0) 7290 7400) = 7290 /\
  slide 7400 7290 = 7290 /\ walk 9448 (intended None 7290 9448) = 9448.
Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact walking_limit|]. split; [exact sliding_limit|].
  vm_compute; repeat split; reflexivity.
Qed.
End YawControl.
Theorem yaw_control_checked : YawControl.boundary.
Proof. exact YawControl.checked. Qed.
