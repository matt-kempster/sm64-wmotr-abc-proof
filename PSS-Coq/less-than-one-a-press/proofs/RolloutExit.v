(** How can an ordinary PSS rollout end while high enough to press Z?
    Extract the dispatch and direct exits in generated Clight. The path
    result assumes no external action change, no common cancel, and the
    stated floor relation at a landing. This is not a whole-frame simulation. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_step us_mario_step
 jp_mario_actions_airborne us_mario_actions_airborne
 jp_mario_actions_stationary us_mario_actions_stationary.
From PSS.Proofs Require Import Source FastReset FlagPoll SignAccess BounceClock
 DeckPound NearFinish EarlyGround RoryThird BoxStar PickupWindows TwoVisits.
Import ListNotations.
Module RolloutExit.
Module J := jp_mario_actions_airborne.
Module U := us_mario_actions_airborne.
Module C := BounceClock.
Module N := NearFinish.
Local Open Scope Z_scope.

Definition front := 16779430.
Definition back := 16779437.
Definition stop := 201327154.

(** Inspect every call, including nonliteral targets, and every return. *)
Definition calls s :=
 match s with
 | Scall _ (Evar id _) _ => [Z.pos id]
 | Scall _ _ _ | Sbuiltin _ _ _ _ => [-1]
 | _ => [] end.
Definition returns s :=
 match s with
 | Sreturn (Some (Econst_int k _)) => [Int.signed k]
 | Sreturn _ => [-1]
 | _ => [] end.
Definition unchanged f :=
 C.matches (C.events (C.writes J._action) (fn_body f)) [] &&
 C.matches (DeckPound.direct f) [].
Definition outer s :=
 match s with
 | Ssequence (Sset t (Evar g _))
    (Ssequence (Sset u (Efield (Ederef (Etempvar p _) _) field _))
      (Sswitch (Ebinop Oand (Etempvar r _) (Econst_int bits _) _) ls)) =>
    Pos.eqb g jp_mario._gMarioState && Pos.eqb p t && Pos.eqb field J._action &&
    Pos.eqb r u && Int.eq bits (Int.repr 448) &&
    FlagPoll.case_calls 128 jp_mario._mario_execute_airborne_action ls
 | _ => false end.

Definition handler which target ls :=
 match select_switch which ls with
 | LScons _ (Ssequence
     (Ssequence (Scall (Some k) (Evar fn _) [Etempvar m _])
                (Sset c (Etempvar t _))) Sbreak) _ =>
   Pos.eqb m J._m && Pos.eqb target fn && Pos.eqb c J._cancel && Pos.eqb k t &&
   Int.eq (Int.and (Int.repr which) (Int.repr 448)) (Int.repr 128)
 | _ => false end.
Definition dispatch f :=
 match fn_body f with
 | Ssequence (Ssequence (Scall (Some r) (Evar check _) [Etempvar m _])
               (Sifthenelse (Etempvar k _) (Sreturn (Some (Econst_int one _))) Sskip))
    (Ssequence (Scall None (Evar sound _) _)
      (Ssequence (Ssequence (Sset t field) (Sswitch (Etempvar u _) ls))
                 (Sreturn (Some (Etempvar c _))))) =>
    Pos.eqb check J._check_common_airborne_cancels && Pos.eqb m J._m &&
    Pos.eqb r k && Int.eq one Int.one && Pos.eqb sound J._play_far_fall_sound &&
    FastReset.field_on_m J._action field && Pos.eqb t u && Pos.eqb c J._cancel &&
    handler front J._act_forward_rollout ls && handler back J._act_backward_rollout ls
 | _ => false end.

(** Water and vertical wind have their own branches. Only the squash
    check reads the input field. Check both remaining branches for it. *)
Definition common f :=
 match fn_body f with
 | Ssequence water (Ssequence
    (Ssequence (Sset a input)
       (Sifthenelse (Ebinop Oand (Etempvar b _) (Econst_int mask _) _) body Sskip)) rest) =>
   SignAccess.body J._input water && SignAccess.body J._input rest &&
   FastReset.field_on_m J._input input && Pos.eqb a b && Int.eq mask (Int.repr 64) &&
   SignAccess.body J._input body &&
   C.matches (C.events calls (fn_body f))
     [Z.pos J._set_water_plunge_action;Z.pos J._drop_and_set_mario_action;
      Z.pos J._drop_and_set_mario_action] &&
   C.matches (DeckPound.direct f) [131897;268961948]
 | _ => false end.

Definition air_cases f :=
 match fn_body f with
 | Ssequence _ (Ssequence _ (Ssequence _
    (Ssequence (Ssequence (Scall (Some k) (Evar name _) [Etempvar m _;Econst_int z _])
                       (Sswitch (Etempvar t _) ls)) _))) =>
    if Pos.eqb name J._perform_air_step && Pos.eqb m J._m &&
       Pos.eqb k t && Int.eq z Int.zero then ls else LSnil
 | _ => LSnil end.
Definition switch_ok f :=
 match air_cases f with
 | LScons (Some 0) (Ssequence free Sbreak)
    (LScons (Some 1) (Ssequence set (Ssequence sound Sbreak))
     (LScons (Some 2) (Ssequence
        (Scall None (Evar vel _) [Etempvar m _;Econst_single zero _]) Sbreak)
      (LScons (Some 6) (Ssequence lava Sbreak) LSnil))) =>
    C.matches (C.events calls free)
      [Z.pos J._set_mario_animation;Z.pos J._play_sound;Z.pos J._set_mario_animation] &&
    FastReset.changes_to stop set &&
    C.matches (calls sound) [Z.pos J._play_mario_landing_sound] &&
    Pos.eqb vel J._mario_set_forward_vel && Pos.eqb J._m m &&
    Int.eq (Float32.to_bits zero) Int.zero && FastReset.calls J._lava_boost_on_wall lava
 | _ => false end.

Definition rollout f tail :=
 switch_ok f && SignAccess.body J._input (fn_body f) &&
 C.matches (C.events (C.writes J._action) (fn_body f)) [] &&
 C.matches (C.events returns (fn_body f)) [0] &&
 C.matches (C.events calls (fn_body f))
    ([Z.pos J._play_mario_sound;Z.pos J._update_air_without_turn;Z.pos J._perform_air_step;
      Z.pos J._set_mario_animation;Z.pos J._play_sound;Z.pos J._set_mario_animation;
      Z.pos J._set_mario_action;Z.pos J._play_mario_landing_sound;
      Z.pos J._mario_set_forward_vel;Z.pos J._lava_boost_on_wall] ++ tail).
Definition version main air cancels f b helpers :=
 Source.occurs outer (fn_body main) && dispatch air && common cancels &&
 rollout f [Z.pos J._is_anim_past_end] && rollout b [] && forallb unchanged helpers.
Definition jp := version jp_mario.f_execute_mario_action J.f_mario_execute_airborne_action
 J.f_check_common_airborne_cancels J.f_act_forward_rollout J.f_act_backward_rollout
 [J.f_play_far_fall_sound;J.f_update_air_without_turn;jp_mario_step.f_perform_air_step;
  jp_mario_step.f_perform_air_quarter_step;jp_mario_step.f_apply_gravity;
  jp_mario_step.f_apply_vertical_wind;jp_mario.f_mario_set_forward_vel].
Definition us := version us_mario.f_execute_mario_action U.f_mario_execute_airborne_action
 U.f_check_common_airborne_cancels U.f_act_forward_rollout U.f_act_backward_rollout
 [U.f_play_far_fall_sound;U.f_update_air_without_turn;us_mario_step.f_perform_air_step;
  us_mario_step.f_perform_air_quarter_step;us_mario_step.f_apply_gravity;
  us_mario_step.f_apply_vertical_wind;us_mario.f_mario_set_forward_vel].
Lemma jp_ok : jp=true. Proof. vm_compute; reflexivity. Qed.
Lemma us_ok : us=true. Proof. vm_compute; reflexivity. Qed.

(** Project the direct action requests of the selected switch arm, up to
    its break. switch_ok checks the shapes and the absence of fallthrough. *)
Definition dest f k :=
 match select_switch k (air_cases f) with
 | LScons _ s _ => C.events (C.destinations J._set_mario_action) s
 | LSnil => [] end.
Definition handlers := [J.f_act_forward_rollout;J.f_act_backward_rollout;
                         U.f_act_forward_rollout;U.f_act_backward_rollout].
Definition table f := dest f 0=[] /\ dest f 1=[stop] /\ dest f 2=[] /\
 dest f 3=[] /\ dest f 4=[] /\ dest f 5=[].
Lemma tables f : In f handlers -> table f.
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]]; unfold table; repeat split; vm_compute; reflexivity.
Qed.
Lemma arm f k : In f handlers -> 0<=k<=5 ->
 dest f k=if k=?1 then [stop] else [].
Proof.
 intros F K. destruct (tables _ F) as [A [B [D [E [G H]]]]].
 assert (k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
 destruct H0 as [->|[->|[->|[->|[-> | ->]]]]];assumption.
Qed.
Fixpoint first_exit f (steps:list Z) : option Z :=
 match steps with
 | [] => None
 | k::ks => match dest f k with [] => first_exit f ks | a::_ => Some a end
 end.
Definition path := forall f ks, In f handlers -> Forall (fun k => 0<=k<=5) ks ->
 first_exit f ks = if existsb (Z.eqb 1) ks then Some stop else None.
Lemma paths : path.
Proof.
 intros f ks F H. induction H as [|k ks K T IH];[reflexivity|].
 cbn [first_exit existsb]. rewrite arm by assumption.
 rewrite (Z.eqb_sym k 1). destruct (1=?k);[reflexivity|exact IH].
Qed.

(** Neither Z_PRESSED nor OFF_FLOOR can alter the common squash bit. *)
Definition same_squash := forall flags,
 Int.and (Int.or flags (Int.repr 32772)) (Int.repr 64) = Int.and flags (Int.repr 64).
Lemma bits : same_squash.
Proof.
 intro flags. apply Int.same_bits_eq. intros i H.
 rewrite !Int.bits_and, Int.bits_or by assumption.
 pose proof (Int.bits_and (Int.repr 32772) (Int.repr 64) i H) as A.
 change (Int.and (Int.repr 32772) (Int.repr 64)) with Int.zero in A.
 rewrite Int.bits_zero in A by assumption.
 destruct (Int.testbit flags i), (Int.testbit (Int.repr 32772) i),
   (Int.testbit (Int.repr 64) i); simpl in *; congruence.
Qed.

(** Deck height -4484. A later pound can start at -4435. OFF_FLOOR
    has the stricter test of more than 100 units over support. *)
Definition timing := forall n, 0<=n ->
 (49<=N.rise 30 n <-> 2<=n<=14) /\ (100<N.rise 30 n <-> 5<=n<=11).
Lemma times : timing.
Proof.
 intros n L. unfold N.rise. change ((30+78)/4) with 27.
 split.
 - destruct (Z.min_spec n 27) as [[H E]|[H E]]; rewrite E;
   destruct (Z_le_gt_dec n 1);destruct (Z_le_gt_dec n 14);split;nia.
 - destruct (Z.min_spec n 27) as [[H E]|[H E]]; rewrite E;
   destruct (Z_le_gt_dec n 4);destruct (Z_le_gt_dec n 11);split;nia.
Qed.

Local Open Scope R_scope.
(** A static finish-room landing cannot supply a high Z start, even
    allowing a net +48 Y and +1536 Z before the proposed start. *)
Definition low d := forall x h z X Y Z0,
 RoryThird.live d x h z -> h<= -3200 -> Z0<=z+1536 -> Y<=h+48 ->
 ~PickupWindows.later X Y Z0.
Lemma land d : N.room d=true -> low d.
Proof.
 intros D x h z X Y Z0 H K B A [R T].
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
 pose proof (proj1 (proj2 (N.room_geometry d D x h z H))) as G.
 specialize (G ltac:(lra) K). lra.
Qed.

(** The landing stop has a real route back to freefall via a *new*
    OFF_FLOOR test. Check the call chain and masks separately from the
    geometric obstruction. Earlier branches may still take priority. *)
Module S := jp_mario_actions_stationary.
Module V := us_mario_actions_stationary.
Definition stationary s :=
 match s with
 | Sswitch _ ls => FlagPoll.case_calls stop S._act_freefall_land_stop ls
 | _ => false end.
Definition landing_mask s :=
 match s with
 | Ssequence (Sset a input)
    (Sifthenelse (Ebinop Oand (Etempvar b _)
      (Ebinop Oor (Ebinop Oor (Ebinop Oor (Econst_int p _) (Econst_int q _) _)
        (Econst_int r _) _) (Econst_int t _) _) _)
      (Ssequence call (Sreturn _)) Sskip) =>
    FastReset.field_on_m J._input input && Pos.eqb a b &&
    Int.eq p Int.one && Int.eq q (Int.repr 2) && Int.eq r (Int.repr 4) &&
    Int.eq t (Int.repr 8) && FastReset.calls S._check_common_action_exits call
 | _ => false end.
Definition lost_floor s :=
 match s with
 | Ssequence (Sset a input)
    (Sifthenelse (Ebinop Oand (Etempvar b _) (Econst_int mask _) _)
      (Ssequence call (Sreturn _)) Sskip) =>
   FastReset.field_on_m J._input input && Pos.eqb a b &&
   Int.eq mask (Int.repr 4) && FastReset.changes_to 16779404 call
 | _ => false end.
Definition chain stat landing cancel exits :=
 Int.eq (Int.and (Int.repr stop) (Int.repr 448)) Int.zero &&
 Source.occurs stationary (fn_body stat) &&
 C.matches (C.events calls (fn_body landing))
    [Z.pos S._check_common_landing_cancels;Z.pos S._landing_step] &&
 Source.occurs landing_mask (fn_body cancel) && Source.occurs lost_floor (fn_body exits).
Definition after :=
 chain S.f_mario_execute_stationary_action S.f_act_freefall_land_stop
   S.f_check_common_landing_cancels jp_mario.f_check_common_action_exits &&
 chain V.f_mario_execute_stationary_action V.f_act_freefall_land_stop
   V.f_check_common_landing_cancels us_mario.f_check_common_action_exits.
Lemma after_ok : after=true. Proof. vm_compute; reflexivity. Qed.

(** If the direct rollout path exits at all, it must have landed. Even
    allowing any following action, a start in the later pickup region
    requires leaving at least one of the local landing bounds. *)
Definition exclusion d := forall f ks a X Y Z0,
 In f handlers -> Forall (fun k => 0<=k<=5)%Z ks ->
 first_exit f ks=Some a -> PickupWindows.later X Y Z0 ->
 a=stop /\ In 1%Z ks /\ forall x h z, RoryThird.live d x h z ->
 h<= -3200 -> Z0<=z+1536 -> h+48<Y.
Lemma exclude d : low d -> exclusion d.
Proof.
 intros L f ks a X Y Z0 F K A P. rewrite paths in A by assumption.
 destruct (existsb (Z.eqb 1) ks) eqn:E;[|discriminate].
 inversion A. split;[reflexivity|]. split.
 - apply existsb_exists in E. destruct E as [k [I B]].
   apply Z.eqb_eq in B. subst. assumption.
 - intros x h z H D T. apply Rnot_le_lt. intro B. exact (L x h z X Y Z0 H D T B P).
Qed.

Definition boundary := jp=true /\ us=true /\ path /\ same_squash /\ timing /\
 after=true /\ exclusion EarlyGround.jp /\ exclusion EarlyGround.us /\
 C.source /\ TwoVisits.roll_star /\
 DeckPound.gets J.f_act_freefall /\ DeckPound.gets U.f_act_freefall.
Lemma checked : boundary.
Proof.
 destruct N.terrain as [_ [_ [P Q]]].
 split;[exact jp_ok|]. split;[exact us_ok|]. split;[exact paths|].
 split;[exact bits|]. split;[exact times|]. split;[exact after_ok|].
 split;[exact (exclude _ (land _ P))|]. split;[exact (exclude _ (land _ Q))|].
 exact (conj C.source_ok (conj TwoVisits.roll_star_ok DeckPound.code)).
Qed.
End RolloutExit.
Theorem rollout_exit_checked : RolloutExit.boundary.
Proof. exact RolloutExit.checked. Qed.
