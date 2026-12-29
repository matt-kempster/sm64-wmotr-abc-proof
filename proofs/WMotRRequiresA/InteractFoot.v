(* ======================================================================= *)
(* InteractFoot (GOAL 2, C4(ii), 2026-11-29): Mario's interaction          *)
(* footprint, from the generated mario_process_interactions.               *)
(*                                                                         *)
(* THE LEMMA (mpi_foot): run the real mario_process_interactions on        *)
(* Mario's state from a memory m0 of the WMotR frame.  Then the memory it  *)
(* returns differs from m0 only in                                         *)
(*   - Mario's state block, outside heldObj / riddenObj / marioObj;        *)
(*   - Mario's object slot and the slots of his collided objects (the     *)
(*     first numCollidedObjs entries of his collidedObjs), outside the     *)
(*     protected cells: in every slot the script cells (curBhvCommand     *)
(*     460, behavior 524); in Mario's slot the collision cells [112,136); *)
(*     in a collided slot all but oInteractStatus [308, 312);             *)
(*   - global blocks other than mpi_kept (the object pool, Mario's state, *)
(*     the handler table, the course and level numbers, the object        *)
(*     lists and free list, gMarioObject, gObjectCounter);                *)
(*   - blocks allocated during the call;                                  *)
(* and Mario's action is the one he had or one of mpi_acts (all in        *)
(* R_noA, mpi_acts_noA).  Corollaries: a slot neither Mario's nor         *)
(* collided is unchanged byte for byte (mpi_other_slot: no INTERACTED bit *)
(* lands there); no slot changes its script cells (mpi_script: nothing is *)
(* spawned); mpi_kept_glob; mpi_action (no star-dance / ending action).   *)
(*                                                                         *)
(* THE DISPATCH (proved here, not assumed): the loop calls the handler it  *)
(* loads from the writable sInteractionHandlers table.  The table is       *)
(* pinned to its boot value (Hitab, the MWFReal R9 form), and the object  *)
(* a handler gets is mario_get_collided_object's: a collided slot whose   *)
(* oInteractType EQUALS the table entry's type (walked below, mgco_ok).   *)
(* A collided object's type is a WMotR type (Htypes), so the handler is   *)
(* one of the six of live_h (computed off the generated initializer):     *)
(* interact_coin, _cannon_base, _pole, _breakable, _cap, _text.           *)
(* interact_star_or_key is never called.  mgco never returns NULL here:   *)
(* the bit of m->collidedObjInteractTypes the loop tests names a collided *)
(* object of that type (Hcit); the loop only clears bits (cit_ok).        *)
(*                                                                         *)
(* PROVED handler: interact_coin keeps the contract (coin_hcon): it      *)
(* stores m->numCoins, m->healCounter and the coin's oInteractStatus, and *)
(* its 100-coin star branch is dead because the course is 23 (Hlvl, the   *)
(* frame invariant's pin; course_val).                                     *)
(* PROVED handlers (2026-11-29, the handler walk hw_chk / hw_walk):       *)
(* interact_cannon_base (cannon_hcon) and interact_pole (pole_hcon), with *)
(* their callees walked from the generated bodies: mario_stop_riding_and_ *)
(* holding (+ mario_drop_held_object, mario_stop_riding_object: dead, the *)
(* held / ridden cells are NULL), reset_mario_pitch (its action tests are *)
(* false on R_noA actions), and mario.c's set_mario_action for the six    *)
(* actions they pass (sma_ks: its switch is empty for them or runs        *)
(* set_mario_action_cutscene, which has no case for them).                *)
(*                                                                         *)
(* PROVED handler (2026-11-30): interact_breakable (breakable_hcon).  The *)
(* walk gained switches, pattern callees (KA: m / o / any argument) and   *)
(* global-only callees (KG, AudioBodies.lw_walk: every store rooted at a  *)
(* global outside mpi_kept).  Walked from the generated bodies:           *)
(* determine_interaction (+ mario_obj_angle_to_object, atan2s,            *)
(* atan2_lookup: no store), attack_object (o->oInteractStatus),           *)
(* bounce_back_from_attack (m->action := ACT_MOVE_PUNCHING, in mpi_acts), *)
(* mario_set_forward_vel, bounce_off_object, hit_object_from_below,       *)
(* play_sound (the request queue), set_camera_shake_from_hit (+ the       *)
(* pitch / yaw / roll / fov shakes, random_float, random_u16).            *)
(* WHAT IS STILL A HYPOTHESIS (named, Section IF, premises of mpi_foot):  *)
(*   - two handler contracts hcon (Hc_cap, Hc_text): keep Inv and m's     *)
(*     collided-types word.  Hc_cap: play_cap_music -> play_music ->      *)
(*     seq_player_play_sequence -> load_sequence, NOT linked (an external *)
(*     call, any memory effect; TRUST 4.1's Hls is about MWF, not this    *)
(*     footprint).  Hc_text: push_mario_out_of_object has address-taken   *)
(*     locals and calls f32_find_wall_collision / find_floor (the walk    *)
(*     takes no-locals bodies).  And Hckpw for check_kick_or_punch_wall   *)
(*     (wall code);                                                        *)
(*   - the world at the call: Hmo, Hcl, Hncoll, Htypes, Hitab, Hc0, Hcit, *)
(*     Hlvl, Hheld, Hridden, Hact0.  Section IFW (mpi_foot_w) discharges  *)
(*     Hnb, Hitab, Hncoll, Htypes, Hheld, Hridden, Hact0, Hlvl from        *)
(*     MWF_real and fworld's conjuncts; Hmo, Hcl, Hc0, Hcit stay.          *)
(* C15 (2026-12-06): slot_prot also protects, in EVERY slot, oPosY 164,    *)
(* hitboxHeight 508 and hitboxDownOffset 520 (raw_mo_ok excludes rawData[7] *)
(* from the walked marioObj stores; the walks still pass), so              *)
(* mpi_coll_pole: a collided pole that is coll_pole_ok (a LOW pole) at the *)
(* call still is after it.  Hc_cap / Hc_text are read against this         *)
(* stronger Inv (checked in the generated bodies: interact_cap's one o    *)
(* store is rawData[43]; interact_text / push_mario_out_of_object store   *)
(* m fields and locals; their callees are what keeps them hypotheses).   *)
(* The NaSplit row for mario_process_interactions is NOT discharged: the   *)
(* row asks the whole frame world, this file proves a footprint.           *)
(* Consumer: the objects invariant's open bhvMario@9 obligation (C3/C4).   *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require interaction mario level_update object_list_processor.
From SM64.Generated Require camera audio_external math_util behavior_script.
From SM64.Proofs Require AudioBodies SaveFileBody.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MWFReal.
From SM64.Proofs Require Import WMotRWorld NoAActions.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim.
From SM64.Proofs.WMotRRequiresA Require CollWalk FfWorld ObjLoop ObjPhase PlatformWalk HoleX MarioFoot.
From SM64.Proofs Require RealFrameValue ActionValueFrame.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module INT := interaction.
Module OLP := object_list_processor.
Module LU := level_update.

Ltac le_simp :=
  repeat first [ rewrite PTree.gss
               | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity) ].

Definition SLOT : Z := 608.
Definition NSL : Z := 240.

(* ---------------------------------------------------------------------- *)
(* 1. The table, computed.                                                *)
(* ---------------------------------------------------------------------- *)

(* the six handlers of WMotR's interact types (WMotRWorld.wmotr_interact_types
   minus 0) *)
Definition live_h : list (Z * ident) :=
  [(16, INT._interact_coin); (16384, INT._interact_cannon_base); (64, INT._interact_pole);
   (512, INT._interact_breakable); (32, INT._interact_cap); (8388608, INT._interact_text)].

(* cell k a type and cell k+1 a handler: a WMotR type goes with a live handler,
   at offset 0 *)
Definition pair_ok (k : nat) : bool :=
  match nth_error itab_init k, nth_error itab_init (S k) with
  | Some (Init_int32 t), Some (Init_addrof h o) =>
      negb (existsb (Z.eqb (Int.unsigned t)) wmotr_interact_types)
      || (existsb (fun p => Z.eqb (fst p) (Int.unsigned t) && Pos.eqb (snd p) h) live_h
          && Ptrofs.eq o Ptrofs.zero)
  | _, _ => true
  end.

Lemma pairs_ok : forallb pair_ok (seq 0 62) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pair_live : forall k t h o,
  nth_error itab_init k = Some (Init_int32 t) ->
  nth_error itab_init (S k) = Some (Init_addrof h o) ->
  In (Int.unsigned t) wmotr_interact_types ->
  In (Int.unsigned t, h) live_h /\ o = Ptrofs.zero.
Proof.
  intros k t h o E1 E2 Hin.
  assert (Hk : (k < 62)%nat).
  { assert (L : (S k < length itab_init)%nat) by (apply nth_error_Some; congruence).
    rewrite itab_len in L. lia. }
  pose proof pairs_ok as P. rewrite forallb_forall in P.
  specialize (P k ltac:(apply in_seq; lia)). unfold pair_ok in P. rewrite E1, E2 in P.
  assert (T : existsb (Z.eqb (Int.unsigned t)) wmotr_interact_types = true).
  { apply existsb_exists. exists (Int.unsigned t). split; [ exact Hin | apply Z.eqb_refl ]. }
  rewrite T in P. cbn [negb orb] in P. apply andb_prop in P as [P1 P2].
  apply existsb_exists in P1 as ([t' h'] & Hp & Eq). cbn [fst snd] in Eq.
  apply andb_prop in Eq as [Et Eh]. apply Z.eqb_eq in Et. apply Pos.eqb_eq in Eh. subst t' h'.
  split; [ exact Hp | ].
  generalize (Ptrofs.eq_spec o Ptrofs.zero). rewrite P2. auto.
Qed.

(* the actions the live handlers and check_kick_or_punch_wall can set:
   ACT_READING_SIGN, ACT_WAITING_FOR_DIALOG, ACT_PUTTING_ON_CAP, ACT_IN_CANNON,
   ACT_GRAB_POLE_SLOW, ACT_GRAB_POLE_FAST, ACT_MOVE_PUNCHING *)
Definition mpi_acts : list Z := [4872; 4874; 4925; 4977; 1049409; 1049410; 8389719].

Lemma mpi_acts_noA : forall a, In a mpi_acts -> In a R_noA_list.
Proof.
  intros a H. unfold mpi_acts in H.
  repeat (destruct H as [<- | H]; [ unfold R_noA_list; cbn [In]; tauto | ]). destruct H.
Qed.

(* the globals the call keeps byte for byte *)
Definition mpi_kept : list ident :=
  [LU._gMarioStates; OLP._gObjectPool; INT._sInteractionHandlers; LU._gCurrCourseNum;
   mario._gCurrLevelNum; OLP._gFreeObjectList; OLP._gObjectListArray; OLP._gObjectLists;
   OLP._gObjectCounter; OLP._gMarioObject]
  (* 2026-12-24: and every global the frame world reads (HoleX.safe_ids) *)
  ++ HoleX.safe_ids
  (* 2026-12-26: and those Mario's footprint keeps (MarioFoot.MF), gTimeStopState too *)
  ++ MarioFoot.mf_ids ++ [MarioFoot.TSS] ++ [camera._gCameraMovementFlags].

(* the audio heap's globals (FfWorld.aud_w): kept by every handler but
   interact_cap (its music); the walks check them, and FP keeps the part KX *)
Definition mpi_kept_a : list ident := mpi_kept ++ FfWorld.aud_ls_ids.

(* ---------------------------------------------------------------------- *)
(* 2. The footprint.                                                      *)
(* ---------------------------------------------------------------------- *)

(* the table's shape: cell 2j a type, cell 2j+1 a handler *)
Definition shape_ok (j : nat) : bool :=
  match nth_error itab_init (2 * j), nth_error itab_init (S (2 * j)) with
  | Some (Init_int32 _), Some (Init_addrof _ _) => true
  | _, _ => false
  end.

Lemma shapes_ok : forallb shape_ok (seq 0 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_shape : forall j, (j < 31)%nat ->
  exists t h o, nth_error itab_init (2 * j) = Some (Init_int32 t)
    /\ nth_error itab_init (S (2 * j)) = Some (Init_addrof h o).
Proof.
  intros j Hj. pose proof shapes_ok as P. rewrite forallb_forall in P.
  specialize (P j ltac:(apply in_seq; lia)). unfold shape_ok in P.
  destruct (nth_error itab_init (2 * j)) as [[] | ]; try discriminate P.
  destruct (nth_error itab_init (S (2 * j))) as [[] | ]; try discriminate P.
  eauto.
Qed.

(* bits *)
Lemma sub_bits : forall c c0 t, Int.and c (Int.not c0) = Int.zero ->
  Int.and c t <> Int.zero -> Int.and c0 t <> Int.zero.
Proof.
  intros c c0 t H N E. apply N. apply Int.same_bits_eq. intros i Hi.
  pose proof (f_equal (fun x => Int.testbit x i) H) as A.
  pose proof (f_equal (fun x => Int.testbit x i) E) as B. cbv beta in A, B.
  rewrite Int.bits_and in A, B |- * by exact Hi. rewrite Int.bits_not in A by exact Hi.
  rewrite Int.bits_zero in A, B |- *.
  destruct (Int.testbit c i), (Int.testbit c0 i), (Int.testbit t i); cbn in *; congruence.
Qed.

Lemma sub_clear : forall c c0 t, Int.and c (Int.not c0) = Int.zero ->
  Int.and (Int.and c (Int.not t)) (Int.not c0) = Int.zero.
Proof.
  intros c c0 t H. apply Int.same_bits_eq. intros i Hi.
  pose proof (f_equal (fun x => Int.testbit x i) H) as A. cbv beta in A.
  repeat (rewrite Int.bits_and in A by exact Hi). repeat (rewrite Int.bits_not in A by exact Hi).
  repeat (rewrite Int.bits_and by exact Hi). repeat (rewrite Int.bits_not by exact Hi).
  rewrite Int.bits_zero in A |- *.
  destruct (Int.testbit c i), (Int.testbit c0 i), (Int.testbit t i); cbn in *; congruence.
Qed.

Lemma dm_mgco : (prog_defmap INT.prog) ! INT._mario_get_collided_object
  = Some (Gfun (Internal INT.f_mario_get_collided_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_coin : (prog_defmap INT.prog) ! INT._interact_coin = Some (Gfun (Internal INT.f_interact_coin)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cannon : (prog_defmap INT.prog) ! INT._interact_cannon_base
  = Some (Gfun (Internal INT.f_interact_cannon_base)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_pole : (prog_defmap INT.prog) ! INT._interact_pole = Some (Gfun (Internal INT.f_interact_pole)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_breakable : (prog_defmap INT.prog) ! INT._interact_breakable
  = Some (Gfun (Internal INT.f_interact_breakable)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cap : (prog_defmap INT.prog) ! INT._interact_cap = Some (Gfun (Internal INT.f_interact_cap)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_text : (prog_defmap INT.prog) ! INT._interact_text = Some (Gfun (Internal INT.f_interact_text)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ckpw : (prog_defmap INT.prog) ! INT._check_kick_or_punch_wall
  = Some (Gfun (Internal INT.f_check_kick_or_punch_wall)).
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 1b. The handler walk's checker (2026-11-29), computed over the bodies.  *)
(* ---------------------------------------------------------------------- *)

Lemma dm_drop : (prog_defmap INT.prog) ! INT._mario_drop_held_object
  = Some (Gfun (Internal INT.f_mario_drop_held_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_sro : (prog_defmap INT.prog) ! INT._mario_stop_riding_object
  = Some (Gfun (Internal INT.f_mario_stop_riding_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_srh : (prog_defmap INT.prog) ! INT._mario_stop_riding_and_holding
  = Some (Gfun (Internal INT.f_mario_stop_riding_and_holding)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rmp : (prog_defmap INT.prog) ! INT._reset_mario_pitch
  = Some (Gfun (Internal INT.f_reset_mario_pitch)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_sma : (prog_defmap mario.prog) ! mario._set_mario_action
  = Some (Gfun (Internal mario.f_set_mario_action)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_smc : (prog_defmap mario.prog) ! mario._set_mario_action_cutscene
  = Some (Gfun (Internal mario.f_set_mario_action_cutscene)).
Proof. vm_compute. reflexivity. Qed.

(* interact_breakable's callees *)
Lemma dm_detint : (prog_defmap INT.prog) ! INT._determine_interaction
  = Some (Gfun (Internal INT.f_determine_interaction)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_moa : (prog_defmap INT.prog) ! INT._mario_obj_angle_to_object
  = Some (Gfun (Internal INT.f_mario_obj_angle_to_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_atk : (prog_defmap INT.prog) ! INT._attack_object = Some (Gfun (Internal INT.f_attack_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_bba : (prog_defmap INT.prog) ! INT._bounce_back_from_attack
  = Some (Gfun (Internal INT.f_bounce_back_from_attack)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_boo : (prog_defmap INT.prog) ! INT._bounce_off_object
  = Some (Gfun (Internal INT.f_bounce_off_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_hob : (prog_defmap INT.prog) ! INT._hit_object_from_below
  = Some (Gfun (Internal INT.f_hit_object_from_below)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_msfv : (prog_defmap mario.prog) ! mario._mario_set_forward_vel
  = Some (Gfun (Internal mario.f_mario_set_forward_vel)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ps : (prog_defmap audio_external.prog) ! audio_external._play_sound
  = Some (Gfun (Internal audio_external.f_play_sound)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_a2l : (prog_defmap math_util.prog) ! math_util._atan2_lookup
  = Some (Gfun (Internal math_util.f_atan2_lookup)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_a2s : (prog_defmap math_util.prog) ! math_util._atan2s = Some (Gfun (Internal math_util.f_atan2s)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ru16 : (prog_defmap behavior_script.prog) ! behavior_script._random_u16
  = Some (Gfun (Internal behavior_script.f_random_u16)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rf : (prog_defmap behavior_script.prog) ! behavior_script._random_float
  = Some (Gfun (Internal behavior_script.f_random_float)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_csh : (prog_defmap camera.prog) ! camera._set_camera_shake_from_hit
  = Some (Gfun (Internal camera.f_set_camera_shake_from_hit)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cps : (prog_defmap camera.prog) ! camera._set_camera_pitch_shake
  = Some (Gfun (Internal camera.f_set_camera_pitch_shake)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cys : (prog_defmap camera.prog) ! camera._set_camera_yaw_shake
  = Some (Gfun (Internal camera.f_set_camera_yaw_shake)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_crs : (prog_defmap camera.prog) ! camera._set_camera_roll_shake
  = Some (Gfun (Internal camera.f_set_camera_roll_shake)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_fov : (prog_defmap camera.prog) ! camera._set_fov_shake
  = Some (Gfun (Internal camera.f_set_fov_shake)).
Proof. vm_compute. reflexivity. Qed.

Definition teq (a b : type) : bool := if type_eq a b then true else false.
Lemma teq_ok : forall a b, teq a b = true -> a = b.
Proof. intros a b H. unfold teq in H. destruct (type_eq a b) as [E | _]; [ exact E | discriminate H ]. Qed.
Definition tleq (a b : list type) : bool := if list_eq_dec type_eq a b then true else false.
Lemma tleq_ok : forall a b, tleq a b = true -> a = b.
Proof. intros a b H. unfold tleq in H. destruct (list_eq_dec type_eq a b) as [E | _]; [ exact E | discriminate H ]. Qed.

Definition imem (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.
Lemma imem_in : forall x l, imem x l = true -> In x l.
Proof. intros x l H. apply existsb_exists in H as (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy. Qed.
Lemma imem_nin : forall x l, imem x l = false -> ~ In x l.
Proof.
  intros x l H Hin. assert (T : imem x l = true).
  { apply existsb_exists. exists x. split; [ exact Hin | apply Pos.eqb_refl ]. }
  congruence.
Qed.
Definition zmem (z : Z) (l : list Z) : bool := existsb (Z.eqb z) l.
Lemma zmem_in : forall z l, zmem z l = true -> In z l.
Proof. intros z l H. apply existsb_exists in H as (y & Hy & E). apply Z.eqb_eq in E. subst y. exact Hy. Qed.
Lemma zmem_nin : forall z l, zmem z l = false -> ~ In z l.
Proof.
  intros z l H Hin. assert (T : zmem z l = true).
  { apply existsb_exists. exists z. split; [ exact Hin | apply Z.eqb_refl ]. }
  congruence.
Qed.

(* a field offset in interaction.c's composite env *)
Definition fo_get_ce (ce : composite_env) (S f : ident) : option Z :=
  match ce ! S with
  | Some co =>
      if complete_members ce (co_members co) then
        match field_offset ce f (co_members co) with
        | OK (d, Full) => Some d
        | _ => None
        end
      else None
  | None => None
  end.
(* a notation, not a Definition: kernel conversion must never unfold toward
   the TU's composite env (whnf of the match would compute it) *)
Notation fo_get := (fo_get_ce (prog_comp_env INT.prog)).

Lemma fo_get_ce_ok : forall ce S f d, fo_get_ce ce S f = Some d -> fo_ok ce S f d = true.
Proof.
  intros ce S f d H. unfold fo_get_ce in H. unfold fo_ok.
  destruct (ce ! S) as [co |]; [ | discriminate H ].
  destruct (complete_members ce (co_members co)); [ | discriminate H ].
  cbn [andb].
  destruct (field_offset ce f (co_members co)) as [[d' []] | ]; try discriminate H.
  injection H as <-. apply Z.eqb_refl.
Qed.

(* a byte range of Mario's state the handlers may write: off interactObj / usedObj (written only as s_obj), heldObj,
   riddenObj / marioObj and collidedObjInteractTypes; off the action cell
   (written only through act_rhs) *)
Definition bm_ok (lo len : Z) : bool :=
  (0 <=? lo) && (lo + len <=? 1024)
  && ((lo + len <=? 12) || (16 <=? lo)) && ((lo + len <=? 124) || (128 <=? lo))
  && ((lo + len <=? 132) || (140 <=? lo)) && ((lo + len <=? 164) || (168 <=? lo))
  && (4 <=? lo) && ((lo + len <=? 96) || (120 <=? lo)) && ((lo + len <=? 140) || (164 <=? lo))
  && ((lo + len <=? 192) || (200 <=? lo)) && ((lo + len <=? 60) || (64 <=? lo)) && ((lo + len <=? 68) || (72 <=? lo))
  && ((lo + len <=? 120) || (124 <=? lo)) && ((lo + len <=? 128) || (132 <=? lo)).

Lemma bm_ok_e : forall lo len, bm_ok lo len = true ->
  0 <= lo /\ lo + len <= 1024 /\ (lo + len <= 12 \/ 16 <= lo)
  /\ (lo + len <= 124 \/ 128 <= lo) /\ (lo + len <= 132 \/ 140 <= lo) /\ (lo + len <= 164 \/ 168 <= lo)
  /\ 4 <= lo /\ (lo + len <= 96 \/ 120 <= lo) /\ (lo + len <= 140 \/ 164 <= lo)
  /\ (lo + len <= 192 \/ 200 <= lo) /\ (lo + len <= 60 \/ 64 <= lo) /\ (lo + len <= 68 \/ 72 <= lo)
  /\ (lo + len <= 120 \/ 124 <= lo) /\ (lo + len <= 128 \/ 132 <= lo).
Proof.
  intros lo len H. unfold bm_ok in H.
  repeat rewrite andb_true_iff in H. repeat rewrite orb_true_iff in H.
  repeat rewrite Z.leb_le in H. tauto.
Qed.

Definition esz (ty : type) : Z :=
  match ty with
  | Tint I32 _ _ | Tfloat F32 _ => 4
  | Tint I16 _ _ => 2
  | _ => 0
  end.

Lemma sizeof_esz : forall (ce : composite_env) ty, 0 < esz ty -> sizeof ce ty = esz ty.
Proof.
  intros ce ty H. destruct ty; cbn in H |- *; try lia.
  - destruct i; cbn in *; lia.
  - destruct f; cbn in *; lia.
Qed.

Definition tMSx : type := Tstruct INT._MarioState noattr.
Definition tObjx : type := tptr (Tstruct INT._Object noattr).

(* m->f, m the parameter *)
Definition mfld (a : expr) : option (ident * type) :=
  match a with
  | Efield (Ederef (Etempvar x t1) t2) f ty =>
      if Pos.eqb x INT._m && teq t1 (tptr tMSx) && teq t2 tMSx then Some (f, ty) else None
  | _ => None
  end.

(* x->rawData.fu[idx] *)
Definition raw_shape (lv : expr) : option (ident * ident * type * Z) :=
  match lv with
  | Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x t1) t2) rd tu) fu ta) (Econst_int i ti) pt) ety =>
      if Pos.eqb rd INT._rawData && teq t1 tObjx && teq t2 (Tstruct INT._Object noattr)
         && teq tu (Tunion INT.__764 noattr) && teq ta (tarray ety 80) && teq ti tint && teq pt (tptr ety)
         && (Int.unsigned i <? 80)
      then Some (x, fu, ety, Int.unsigned i) else None
  | _ => None
  end.

Ltac shape_tac H :=
  repeat match type of H with
  | (match ?e with _ => _ end) = _ => is_var e; destruct e; cbn beta iota in H; try discriminate H
  | (if ?c then _ else _) = _ => let E := fresh "E" in destruct c eqn:E; [ | discriminate H ]
  end.

Lemma mfld_ok : forall a f ty, mfld a = Some (f, ty) ->
  a = Efield (Ederef (Etempvar INT._m (tptr tMSx)) tMSx) f ty.
Proof.
  intros a f ty H. unfold mfld in H. shape_tac H.
  injection H as <- <-.
  repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
  repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
  repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
  reflexivity.
Qed.

Lemma raw_shape_ok : forall lv x fu ety idx, raw_shape lv = Some (x, fu, ety, idx) ->
  lv = Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tObjx) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) fu (tarray ety 80))
          (Econst_int (Int.repr idx) tint) (tptr ety)) ety
  /\ 0 <= idx < 80.
Proof.
  intros lv x fu ety idx H. unfold raw_shape in H. shape_tac H.
  injection H as <- <- <- <-.
  repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
  repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
  repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
  match goal with Hl : (_ <? 80) = true |- _ => apply Z.ltb_lt in Hl end.
  rewrite Int.repr_unsigned. split; [ reflexivity | ].
  match goal with |- 0 <= Int.unsigned ?j < 80 => pose proof (Int.unsigned_range j); lia end.
Qed.

(* the temp classes of a walked body *)
Record HC : Type := mkHC {
  h_mo : list ident;   (* hold m->marioObj: Mario's slot *)
  h_nt : list ident;   (* hold m->heldObj / m->riddenObj: NULL *)
  h_at : list ident;   (* hold m->action: an R_noA action *)
  h_zt : list ident;   (* hold 0 (a false test of an h_at temp) *)
  h_kt : list ident;   (* hold an mpi_acts action (set_mario_action's argument) *)
  h_mf : list ident;   (* callees f(m) with a proved contract *)
  h_sf : list ident;   (* set_mario_action(m, A, _), A in sma_acts *)
  h_af : list ident;   (* callees with an argument pattern (pat_of) and a proved contract *)
  h_gf : list ident    (* callees that store only into globals the call need not keep
                          (any arguments), with a proved contract *)
}.

(* the argument kinds of a pattern callee: m, o, or anything *)
Inductive AK : Type := AM | AO | AX.

(* the pattern callees (interact_breakable's) and their argument patterns *)
Definition pat_of (f : ident) : option (list AK) :=
  if Pos.eqb f INT._attack_object then Some [AO; AX]
  else if Pos.eqb f INT._bounce_back_from_attack then Some [AM; AX]
  else if Pos.eqb f INT._mario_set_forward_vel then Some [AM; AX]
  else if Pos.eqb f INT._bounce_off_object then Some [AM; AO; AX]
  else if Pos.eqb f INT._hit_object_from_below then Some [AM; AO]
  else None.

(* the actions the walked handlers pass to set_mario_action *)
Definition sma_acts : list Z := [4977; 4872; 4874; 4925; 1049409; 1049410].

Definition tracked (c : HC) (x : ident) : bool :=
  Pos.eqb x INT._m || Pos.eqb x INT._o || imem x (h_mo c ++ h_nt c ++ h_at c ++ h_zt c ++ h_kt c).

Definition mo_rhs (a : expr) : bool :=
  match mfld a with Some (f, ty) => Pos.eqb f INT._marioObj && teq ty tObjx | None => false end.
Definition nt_rhs (a : expr) : bool :=
  match mfld a with
  | Some (f, ty) => (Pos.eqb f INT._heldObj || Pos.eqb f INT._riddenObj) && teq ty tObjx
  | None => false
  end.
Definition at_rhs (a : expr) : bool :=
  match mfld a with Some (f, ty) => Pos.eqb f INT._action && teq ty tuint | None => false end.
Definition zt_rhs (c : HC) (a : expr) : bool :=
  match a with
  | Econst_int z _ => Int.eq z Int.zero
  | Ecast (Ebinop Oeq (Etempvar y ty) (Econst_int z tz) tb) tc =>
      imem y (h_at c) && teq ty tuint && teq tz tint && teq tb tint && teq tc tbool
      && negb (zmem (Int.unsigned z) R_noA_list)
  | _ => false
  end.

Definition set_ok (c : HC) (x : ident) (a : expr) : bool :=
  negb (Pos.eqb x INT._m) && negb (Pos.eqb x INT._o) && negb (imem x (h_kt c))
  && (negb (imem x (h_mo c)) || mo_rhs a) && (negb (imem x (h_nt c)) || nt_rhs a)
  && (negb (imem x (h_at c)) || at_rhs a) && (negb (imem x (h_zt c)) || zt_rhs c a).

Definition act_rhs (c : HC) (rhs : expr) : bool :=
  match rhs with
  | Econst_int z t => teq t tint && zmem (Int.unsigned z) mpi_acts
  | Etempvar x t => teq t tuint && imem x (h_kt c)
  | _ => false
  end.

(* m->interactObj := o, m->usedObj := o *)
Definition obj_rhs (rhs : expr) : bool := match rhs with Etempvar x t => Pos.eqb x INT._o && teq t tObjx | _ => false end.

(* m->f := rhs *)
Definition s_mf (c : HC) (lv rhs : expr) : bool :=
  match mfld lv with
  | Some (f, ty) =>
      match access_mode ty, fo_get INT._MarioState f with
      | By_value ch, Some d =>
          bm_ok d (size_chunk ch) || (Z.eqb d 12 && teq ty tuint && act_rhs c rhs)
          || ((Z.eqb d 120 || Z.eqb d 128) && teq ty tObjx && obj_rhs rhs)
      | _, _ => false
      end
  | None => false
  end.

(* m->f[i] := rhs *)
Definition s_marr (lv : expr) : bool :=
  match lv with
  | Ederef (Ebinop Oadd b (Econst_int i ti) pt) ety =>
      match mfld b with
      | Some (f, Tarray ety' n a) =>
          teq ety' ety && teq ti tint && (0 <? esz ety) && (0 <=? Int.signed i)
          && match access_mode ety, fo_get INT._MarioState f with
             | By_value ch, Some d =>
                 Z.eqb (size_chunk ch) (esz ety) && (0 <=? d) && bm_ok (d + esz ety * Int.signed i) (size_chunk ch)
             | _, _ => false
             end
      | _ => false
      end
  | _ => false
  end.

(* o->rawData.fu[idx] / marioObj->rawData.fu[idx] := rhs.  The one cell of a collided object a live
   handler stores is oInteractStatus (rawData[43]) *)
Definition raw_o_ok (idx : Z) : bool := Z.eqb idx 43.
(* Mario's own object *)
Definition raw_mo_ok (idx : Z) : bool :=
  let lo := 136 + 4 * idx in
  ((lo + 4 <=? 304) || (308 <=? lo)) && ((lo + 4 <=? 460) || (504 <=? lo)) && ((lo + 4 <=? 524) || (528 <=? lo))
  (* C15: oPosY [164,168) is kept too (a collided pole's base) *)
  && ((lo + 4 <=? 160) || (172 <=? lo))
  && ((lo + 4 <=? 308) || (312 <=? lo))
  (* oFlags, respawnInfo (MarioFoot.mf_his) *)
  && ((lo + 4 <=? 140) || (144 <=? lo)) && ((lo + 4 <=? 604) || (608 <=? lo))
  (* oAction *)
  && ((lo + 4 <=? 332) || (336 <=? lo)).
Definition s_raw (c : HC) (lv : expr) : bool :=
  match raw_shape lv with
  | Some (x, fu, ety, idx) =>
      (Pos.eqb fu INT._asS32 || Pos.eqb fu INT._asU32 || Pos.eqb fu INT._asF32)
      && (teq ety tint || teq ety tuint || teq ety tfloat)
      && ((Pos.eqb x INT._o && raw_o_ok idx) || (imem x (h_mo c) && raw_mo_ok idx))
  | None => false
  end.

(* g := rhs, g a global the call need not keep *)
Definition byval (ty : type) : bool := match access_mode ty with By_value _ => true | _ => false end.
Definition s_glob (lv : expr) : bool :=
  match lv with Evar g ty => negb (imem g mpi_kept_a) && byval ty | _ => false end.

Definition store_ok (c : HC) (lv rhs : expr) : bool :=
  s_mf c lv rhs || s_marr lv || s_raw c lv || s_glob lv.

Definition al_m (al : list expr) : bool :=
  match al with [Etempvar x t] => Pos.eqb x INT._m && teq t (tptr tMSx) | _ => false end.
Definition al_s (al : list expr) : bool :=
  match al with
  | [Etempvar x t; Econst_int z t1; Econst_int _ t2] =>
      Pos.eqb x INT._m && teq t (tptr tMSx) && zmem (Int.unsigned z) sma_acts && teq t1 tint && teq t2 tint
  | _ => false
  end.

(* an argument of kind k: m / o passed unchanged (same pointer type), or anything *)
Definition ak_arg (k : AK) (t : type) (a : expr) : bool :=
  match k with
  | AM => teq t (tptr tMSx)
          && match a with Etempvar x ta => Pos.eqb x INT._m && teq ta (tptr tMSx) | _ => false end
  | AO => teq t tObjx
          && match a with Etempvar x ta => Pos.eqb x INT._o && teq ta tObjx | _ => false end
  | AX => true
  end.

Fixpoint al_pat (p : list AK) (tl : list type) (al : list expr) : bool :=
  match p, tl, al with
  | nil, nil, nil => true
  | k :: p', t :: tl', a :: al' => ak_arg k t a && al_pat p' tl' al'
  | _, _, _ => false
  end.

Definition call_ok (c : HC) (o : option ident) (a : expr) (al : list expr) : bool :=
  match o with None => true | Some t => negb (tracked c t) end
  && match a with
     | Evar fid (Tfunction targs _ _) =>
         (imem fid (h_mf c) && tleq targs [tptr tMSx] && al_m al)
         || (imem fid (h_sf c) && tleq targs [tptr tMSx; tuint; tuint] && al_s al)
         || (imem fid (h_af c) && match pat_of fid with Some p => al_pat p targs al | None => false end)
         || imem fid (h_gf c)
     | _ => false
     end.

(* a test that is never true in the walked state: an h_nt temp != NULL,
   an h_at temp == a non-R_noA action, an h_zt temp *)
Definition dead_true (c : HC) (e : expr) : bool :=
  match e with
  | Ebinop One (Etempvar x tx) (Ecast (Econst_int z tz) tp) tc =>
      imem x (h_nt c) && teq tx tObjx && Int.eq z Int.zero && teq tz tint && teq tp (tptr tvoid)
      && teq tc tint
  | Ebinop Oeq (Etempvar x tx) (Econst_int z tz) tc =>
      imem x (h_at c) && teq tx tuint && teq tz tint && teq tc tint
      && negb (zmem (Int.unsigned z) R_noA_list)
  | Etempvar x tx => imem x (h_zt c) && teq tx tint
  | _ => false
  end.

Fixpoint hw_chk (c : HC) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset x a => set_ok c x a
  | Sassign lv rhs => store_ok c lv rhs
  | Scall o a al => call_ok c o a al
  | Ssequence s1 s2 => hw_chk c s1 && hw_chk c s2
  | Sifthenelse e s1 s2 => (dead_true c e || hw_chk c s1) && hw_chk c s2
  | Sloop s1 s2 => hw_chk c s1 && hw_chk c s2
  | Sswitch _ sl => hw_chk_ls c sl
  | _ => false
  end
with hw_chk_ls (c : HC) (sl : labeled_statements) : bool :=
  match sl with
  | LSnil => true
  | LScons _ s sl' => hw_chk c s && hw_chk_ls c sl'
  end.

(* a switch runs a suffix of its cases (AudioBodies.lw_chk_select's argument) *)
Lemma hw_ls_seq : forall c sl, hw_chk_ls c sl = true -> hw_chk c (seq_of_labeled_statement sl) = true.
Proof.
  intros c. induction sl as [| o s sl0 IH]; intros H; [ reflexivity | ].
  cbn in H. apply andb_prop in H as [H1 H2]. cbn. rewrite H1. exact (IH H2).
Qed.

Lemma hw_ls_case : forall c n sl sl', hw_chk_ls c sl = true -> select_switch_case n sl = Some sl' ->
  hw_chk_ls c sl' = true.
Proof.
  intros c n sl; induction sl as [| o s sl0 IH]; intros sl' H Hsel; [ discriminate Hsel | ].
  cbn in H. apply andb_prop in H as [H1 H2].
  destruct o as [z |]; cbn in Hsel.
  - destruct (zeq z n).
    + injection Hsel as <-. cbn. rewrite H1, H2. reflexivity.
    + exact (IH sl' H2 Hsel).
  - exact (IH sl' H2 Hsel).
Qed.

Lemma hw_ls_default : forall c sl, hw_chk_ls c sl = true -> hw_chk_ls c (select_switch_default sl) = true.
Proof.
  intros c. induction sl as [| o s sl0 IH]; intros H; [ exact H | ].
  cbn in H. apply andb_prop in H as [H1 H2].
  destruct o as [z |]; cbn; [ exact (IH H2) | rewrite H1, H2; reflexivity ].
Qed.

Lemma hw_select : forall c n sl, hw_chk_ls c sl = true ->
  hw_chk c (seq_of_labeled_statement (select_switch n sl)) = true.
Proof.
  intros c n sl H. apply hw_ls_seq. unfold select_switch.
  destruct (select_switch_case n sl) eqn:E.
  - exact (hw_ls_case _ _ _ _ H E).
  - exact (hw_ls_default _ _ H).
Qed.

(* the tracked temps are not the parameters *)
Definition cls_ok (c : HC) : bool :=
  forallb (fun x => negb (Pos.eqb x INT._m) && negb (Pos.eqb x INT._o) && negb (Pos.eqb x INT._interactType))
          (h_mo c ++ h_nt c ++ h_at c ++ h_zt c ++ h_kt c).

(* the global walk (AudioBodies.lw_chk): a by-value store rooted at a global
   the call need not keep (any offset), and calls to listed callees *)
Definition gw_store_ok (lv rhs : expr) : bool :=
  match SaveFileBody.groot_l lv with
  | Some g => negb (imem g mpi_kept_a) && byval (typeof lv)
  | None => false
  end.
Definition gw_call_ok (ids : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
  match a with Evar fid (Tfunction _ _ _) => imem fid ids | _ => false end.
Definition gw_chk (ids : list ident) (f : function) : bool :=
  AudioBodies.lw_chk (fun _ _ => true) gw_store_ok (gw_call_ok ids) (fn_body f).

(* attack_object's walk: o is never set, and the one store is o->rawData *)
Definition ao_store_ok (lv rhs : expr) : bool :=
  match raw_shape lv with
  | Some (x, fu, ety, idx) =>
      (Pos.eqb fu INT._asS32 || Pos.eqb fu INT._asU32 || Pos.eqb fu INT._asF32)
      && (teq ety tint || teq ety tuint || teq ety tfloat)
      && Pos.eqb x INT._o && raw_o_ok idx
  | None => false
  end.
Definition ao_set_ok (x : ident) (a : expr) : bool := negb (Pos.eqb x INT._o).

(* set_mario_action's switch, for the walked actions *)
Definition sma_sl : labeled_statements :=
  match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ sl) _ => sl | _ => LSnil end.
Definition sma_tail : statement :=
  match fn_body mario.f_set_mario_action with Ssequence _ r => r | _ => Sskip end.
Lemma sma_shape : fn_body mario.f_set_mario_action =
  Ssequence (Sswitch (Ebinop Oand (Etempvar mario._action tuint) (Econst_int (Int.repr 448) tint) tuint) sma_sl)
            sma_tail.
Proof. reflexivity. Qed.
Definition smc_arm : statement :=
  match sma_sl with LScons _ _ (LScons _ _ (LScons _ _ (LScons _ s _))) => s | _ => Sskip end.
Lemma sw_320 : seq_of_labeled_statement (select_switch 320 sma_sl) = Sskip.
Proof. vm_compute. reflexivity. Qed.
Lemma sw_256 : seq_of_labeled_statement (select_switch 256 sma_sl) = Ssequence smc_arm Sskip.
Proof. vm_compute. reflexivity. Qed.

Lemma sma_grp : forall w, In w sma_acts ->
  Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 320
  \/ (Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 256 /\ In w [4872; 4874; 4925]).
Proof.
  intros w H. unfold sma_acts in H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [ vm_compute; auto 8 | ]). destruct H.
Qed.

Lemma sma_mpi : forall w, In w sma_acts -> In w mpi_acts.
Proof.
  intros w H. unfold sma_acts in H. unfold mpi_acts. cbn [In] in H |- *.
  repeat (destruct H as [<- | H]; [ auto 10 | ]). destruct H.
Qed.

Lemma u_of_in : forall w, In w sma_acts -> Int.unsigned (Int.repr w) = w.
Proof.
  intros w H. unfold sma_acts in H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [ vm_compute; reflexivity | ]). destruct H.
Qed.

Definition smc_sl : labeled_statements :=
  match fn_body mario.f_set_mario_action_cutscene with Ssequence (Sswitch _ sl) _ => sl | _ => LSnil end.
Lemma smc_shape : fn_body mario.f_set_mario_action_cutscene =
  Ssequence (Sswitch (Etempvar mario._action tuint) smc_sl) (Sreturn (Some (Etempvar mario._action tuint))).
Proof. reflexivity. Qed.
Lemma smc_none : forall z, In z [4872; 4874; 4925] -> seq_of_labeled_statement (select_switch z smc_sl) = Sskip.
Proof.
  intros z H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [ vm_compute; reflexivity | ]). destruct H.
Qed.

Lemma int_of_in : forall z (l : list Z), In (Int.unsigned z) l -> exists w, In w l /\ z = Int.repr w.
Proof. intros z l H. exists (Int.unsigned z). split; [ exact H | symmetry; apply Int.repr_unsigned ]. Qed.


Section IF.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables bm pb : block.
  Variable km : Z.
  Variable m0 : mem.
  Variable KX : list ident.   (* the audio globals FP keeps *)
  (* BX = 1: FP also keeps the value cells Phi and used_ok read (action ..
     input words, pos / vel, usedObj) and Mario's whole object; true of
     interact_coin and of the call's own straight-line stores.  BX = -1 - k:
     own_at below.  BX <= 0
     (HBX0) is what the other handlers' walks prove. *)
  Variable BX : Z.

  (* the world at the call: Mario's state is gMarioStates, his object is
     slot km of gObjectPool, his collided list holds NULL or other slots,
     the collided objects have WMotR types, the table holds its boot value *)
  Hypothesis Hbm : Genv.find_symbol ge LU._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge OLP._gObjectPool = Some pb.
  Hypothesis Hkm : 0 <= km < NSL.
  Hypothesis Hnb : Ple (Genv.genv_next ge) (Mem.nextblock m0).
  Hypothesis Hmo : Mem.load Mint32 m0 bm 136 = Some (Vptr pb (Ptrofs.repr (km * SLOT))).
  Hypothesis Hcl : forall i v, 0 <= i < 4 ->
    Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some v ->
    v = Vint Int.zero \/ exists k, 0 <= k < NSL /\ k <> km /\ v = Vptr pb (Ptrofs.repr (k * SLOT)).
  Hypothesis HKX : incl KX FfWorld.aud_ls_ids.

  (* slot k is in Mario's collided list (one of the first numCollidedObjs) *)
  Definition coll_at (k : Z) : Prop :=
    0 <= k < NSL /\ exists n i, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
      /\ 0 <= i < Int.signed n /\ i < 4
      /\ Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some (Vptr pb (Ptrofs.repr (k * SLOT))).

  Hypothesis Htypes : forall k, coll_at k ->
    exists t, Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t)
      /\ In (Int.unsigned t) wmotr_interact_types.
  Hypothesis Hitab : forall tb ofs v,
    Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    Mem.load Mint32 m0 tb ofs = Some v -> itab_val ge ofs v.

  (* the state cells the frame world reads (input; wall, ceil, floor and
     their heights; heldObj; riddenObj .. animList; quicksandDepth) *)
  Definition bm_prot (ofs : Z) : Prop := (124 <= ofs < 128) \/ (132 <= ofs < 140)
    \/ (0 <= ofs < 4) \/ (96 <= ofs < 120) \/ (140 <= ofs < 164) \/ (192 <= ofs < 200)
    \/ (1 <= BX /\ (8 <= ofs < 38 \/ 40 <= ofs < 96 \/ 128 <= ofs < 132))
    (* one handler's call: his x and z *)
    \/ (BX < 0 /\ (60 <= ofs < 64 \/ 68 <= ofs < 72)).
  Definition slot_prot (k d : Z) : Prop :=
    (k = km /\ 112 <= d < 136)
    \/ (coll_at k /\ 304 <= d < 308)
    \/ (460 <= d < 504) \/ (524 <= d < 528)   (* the script VM's words, respawnInfoType; behavior *)
    (* C15: in every slot oPosY, hitboxHeight, hitboxDownOffset (a collided
       pole's coll_pole_ok cells: no handler writes them) *)
    \/ (164 <= d < 168) \/ (504 <= d < 512) \/ (520 <= d < 524)
    (* 2026-12-24: every slot's header (gfx), and Mario's own oInteractStatus *)
    \/ (0 <= d < 136) \/ (k = km /\ (308 <= d < 312 \/ 140 <= d < 144 \/ 604 <= d < 608 \/ 160 <= d < 172
                     \/ 304 <= d < 308 \/ 332 <= d < 336))   (* oFlags, respawnInfo, oPosX .. oPosZ, oInteractType, oAction *)
    (* 2026-12-26: a collided object keeps all but its oInteractStatus *)
    \/ (k <> km /\ (d < 308 \/ 312 <= d))
    (* one handler's call: his object's oPosX .. oPosZ *)
    \/ (BX < 0 /\ k = km /\ 160 <= d < 172) \/ (1 <= BX /\ k = km).
  (* BX = -1 - k: of the collided slots only slot k may change (one handler's call, on its own object) *)
  Definition own_at (k : Z) : Prop := coll_at k /\ (BX < 0 -> k = - BX - 1).
  Lemma own0 : forall k, (BX <? 0) = false -> coll_at k -> own_at k.
  Proof. intros k B H. apply Z.ltb_ge in B. split; [ exact H | intros X; lia ]. Qed.
  Definition act_slot (k : Z) : Prop := k = km \/ own_at k.

  Definition FP (b : block) (ofs : Z) : Prop :=
    (b = bm /\ ~ bm_prot ofs)
    \/ (b = pb /\ exists k, act_slot k /\ k * SLOT <= ofs < k * SLOT + SLOT
                         /\ ~ slot_prot k (ofs - k * SLOT))
    \/ (exists id, Genv.find_symbol ge id = Some b /\ ~ In id mpi_kept /\ ~ In id KX)
    \/ ~ Plt b (Mem.nextblock m0).

  (* interactObj and usedObj: the entry's, or a collided slot *)
  Definition obj_ok (m : mem) : Prop :=
    forall z, z = 120 \/ z = 128 -> Mem.load Mint32 m bm z = Mem.load Mint32 m0 bm z
      \/ exists k, coll_at k /\ Mem.load Mint32 m bm z = Some (Vptr pb (Ptrofs.repr (k * SLOT))).
  Definition act_ok (m : mem) : Prop :=
    (forall a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
      Mem.load Mint32 m0 bm 12 = Some (Vint a) \/ In (Int.unsigned a) mpi_acts) /\ obj_ok m.
  Definition perm_ok (m : mem) : Prop := forall b o k p, Mem.perm m0 b o k p -> Mem.perm m b o k p.

  Definition Inv (m : mem) : Prop :=
    Mem.unchanged_on (fun b ofs => ~ FP b ofs) m0 m /\ act_ok m /\ perm_ok m.

  Lemma Inv_refl : Inv m0.
  Proof. split; [ apply Mem.unchanged_on_refl | split; [ split; [ intros a H; left; exact H | intros z _; left; reflexivity ] | intros b o k p H; exact H ] ]. Qed.

  (* ---- symbols ---- *)
  Lemma sym_valid : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m0).
  Proof.
    intros id b H. eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ H) | exact Hnb ].
  Qed.

  Lemma sym_inj : forall i1 i2 b, Genv.find_symbol ge i1 = Some b ->
    Genv.find_symbol ge i2 = Some b -> i1 = i2.
  Proof. intros i1 i2 b H1 H2. eapply Genv.genv_vars_inj; eassumption. Qed.

  Lemma sym_ne : forall i1 i2 b1 b2, Genv.find_symbol ge i1 = Some b1 ->
    Genv.find_symbol ge i2 = Some b2 -> i1 <> i2 -> b1 <> b2.
  Proof. intros i1 i2 b1 b2 H1 H2 N E. subst b2. exact (N (sym_inj _ _ _ H1 H2)). Qed.

  Lemma bm_pb : bm <> pb.
  Proof. exact (sym_ne _ _ _ _ Hbm Hpb ltac:(vm_compute; discriminate)). Qed.

  Lemma kept_in : forall id b, In id mpi_kept -> Genv.find_symbol ge id = Some b ->
    forall id', Genv.find_symbol ge id' = Some b -> In id' mpi_kept.
  Proof. intros id b Hin H id' H'. rewrite (sym_inj _ _ _ H' H). exact Hin. Qed.

  (* a slot window determines its slot *)
  Lemma win_uniq : forall k k' ofs, k * SLOT <= ofs < k * SLOT + SLOT ->
    k' * SLOT <= ofs < k' * SLOT + SLOT -> k = k'.
  Proof. intros k k' ofs H1 H2. unfold SLOT in *. nia. Qed.

  (* ---- the cells FP misses ---- *)
  Lemma nfp_kept : forall id b ofs, In id mpi_kept -> Genv.find_symbol ge id = Some b ->
    b <> bm -> b <> pb -> ~ FP b ofs.
  Proof.
    intros id b ofs Hin Hs N1 N2 [(E & _) | [(E & _) | [(id' & Hs' & Hn & _) | Hf]]].
    - exact (N1 E).
    - exact (N2 E).
    - exact (Hn (kept_in _ _ Hin Hs _ Hs')).
    - exact (Hf (sym_valid _ _ Hs)).
  Qed.

  Lemma nfp_bm : forall ofs, bm_prot ofs -> ~ FP bm ofs.
  Proof.
    intros ofs Hp [(_ & Hn) | [(E & _) | [(id' & Hs' & Hn & _) | Hf]]].
    - exact (Hn Hp).
    - exact (bm_pb E).
    - apply Hn. refine (kept_in _ _ _ Hbm _ Hs'). cbn [mpi_kept app In]. tauto.
    - exact (Hf (sym_valid _ _ Hbm)).
  Qed.

  Lemma nfp_slot : forall k d, 0 <= d < SLOT -> slot_prot k d -> ~ FP pb (k * SLOT + d).
  Proof.
    intros k d Hd Hp [(E & _) | [(_ & k' & _ & Hw & Hn) | [(id' & Hs' & Hn & _) | Hf]]].
    - exact (bm_pb (eq_sym E)).
    - assert (k' = k) by (apply (win_uniq k' k (k * SLOT + d)); [ exact Hw | lia ]). subst k'.
      apply Hn. replace (k * SLOT + d - k * SLOT) with d by lia. exact Hp.
    - apply Hn. refine (kept_in _ _ _ Hpb _ Hs'). cbn [mpi_kept app In]. tauto.
    - exact (Hf (sym_valid _ _ Hpb)).
  Qed.

  (* a slot neither Mario's nor collided: every byte is out of FP *)
  Lemma nfp_other : forall k d, 0 <= d < SLOT -> k <> km -> ~ coll_at k -> ~ FP pb (k * SLOT + d).
  Proof.
    intros k d Hd N1 N2 [(E & _) | [(_ & k' & Ha & Hw & _) | [(id' & Hs' & Hn & _) | Hf]]].
    - exact (bm_pb (eq_sym E)).
    - assert (k' = k) by (apply (win_uniq k' k (k * SLOT + d)); [ exact Hw | lia ]). subst k'.
      destruct Ha as [E | C]; [ exact (N1 E) | exact (N2 (proj1 C)) ].
    - apply Hn. refine (kept_in _ _ _ Hpb _ Hs'). cbn [mpi_kept app In]. tauto.
    - exact (Hf (sym_valid _ _ Hpb)).
  Qed.
  (* ... and for one handler's call (BX = -1 - k) every slot but his and k *)
  Lemma nfp_own : forall k d, 0 <= d < SLOT -> k <> km -> ~ own_at k -> ~ FP pb (k * SLOT + d).
  Proof.
    intros k d Hd N1 N2 [(E & _) | [(_ & k' & Ha & Hw & _) | [(id' & Hs' & Hn & _) | Hf]]].
    - exact (bm_pb (eq_sym E)).
    - assert (k' = k) by (apply (win_uniq k' k (k * SLOT + d)); [ exact Hw | lia ]). subst k'.
      destruct Ha as [E | C]; [ exact (N1 E) | exact (N2 C) ].
    - apply Hn. refine (kept_in _ _ _ Hpb _ Hs'). cbn [mpi_kept app In]. tauto.
    - exact (Hf (sym_valid _ _ Hpb)).
  Qed.

  (* ---- reading protected cells through Inv ---- *)
  Lemma inv_load : forall m ch b ofs v, Inv m -> Plt b (Mem.nextblock m0) ->
    (forall i, ofs <= i < ofs + size_chunk ch -> ~ FP b i) ->
    Mem.load ch m0 b ofs = Some v -> Mem.load ch m b ofs = Some v.
  Proof.
    intros m ch b ofs v (U & _) Hv Hn L.
    erewrite Mem.load_unchanged_on_1; [ exact L | exact U | exact Hv | exact Hn ].
  Qed.

  Lemma Inv_trans : forall m1 m2, Inv m1 ->
    Mem.unchanged_on (fun b ofs => ~ FP b ofs) m1 m2 -> act_ok m2 -> perm_ok m2 -> Inv m2.
  Proof.
    intros m1 m2 (U1 & _) U2 A P. split; [ exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) | exact (conj A P) ].
  Qed.

  (* a store inside FP that misses the action cell, interactObj and usedObj keeps Inv *)
  Lemma inv_store : forall m ch b ofs v m', Inv m ->
    Mem.store ch m b ofs v = Some m' ->
    (forall i, ofs <= i < ofs + size_chunk ch -> FP b i) ->
    (b <> bm \/ ((ofs + size_chunk ch <= 12 \/ 16 <= ofs) /\ (ofs + size_chunk ch <= 120 \/ 124 <= ofs) /\ (ofs + size_chunk ch <= 128 \/ 132 <= ofs))) -> Inv m'.
  Proof.
    intros m ch b ofs v m' (U & A & P) S Hfp Hact. split; [ | split; [ | intros b' o' k' p' H; exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ (P _ _ _ _ H)) ] ].
    - refine (Mem.unchanged_on_trans _ _ _ _ U _).
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. exact (Hn (Hfp i Hi)).
    - split.
      + intros a L. apply (proj1 A). rewrite <- L. symmetry.
        apply (Mem.load_store_other _ _ _ _ _ _ S).
        destruct Hact as [N | N]; [ left; congruence | right; cbn; lia ].
      + intros z Hz. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (proj2 A z Hz) | ].
        destruct Hact as [N | N]; [ left; congruence | right; cbn; lia ].
  Qed.

  Lemma inv_load_back : forall m ch b ofs v, Inv m -> Plt b (Mem.nextblock m0) ->
    (forall i, ofs <= i < ofs + size_chunk ch -> ~ FP b i) ->
    Mem.load ch m b ofs = Some v -> Mem.load ch m0 b ofs = Some v.
  Proof.
    intros m ch b ofs v HI Hv Hn L.
    destruct (Mem.valid_access_load m0 ch b ofs) as (w & Lw).
    { pose proof (Mem.load_valid_access _ _ _ _ _ L) as (Hp & Ha). split; [ | exact Ha ].
      intros i Hi. apply (Mem.unchanged_on_perm _ _ _ (proj1 HI) b i Cur Readable (Hn i Hi) Hv). exact (Hp i Hi). }
    rewrite (inv_load m ch b ofs w HI Hv Hn Lw) in L. rewrite Lw. exact L.
  Qed.

  Lemma Plt_bm : Plt bm (Mem.nextblock m0).
  Proof. exact (sym_valid _ _ Hbm). Qed.
  Lemma Plt_pb : Plt pb (Mem.nextblock m0).
  Proof. exact (sym_valid _ _ Hpb). Qed.

  Lemma inv_mo : forall m, Inv m -> Mem.load Mint32 m bm 136 = Some (Vptr pb (Ptrofs.repr (km * SLOT))).
  Proof.
    intros m H. apply (inv_load m _ _ _ _ H Plt_bm); [ | exact Hmo ].
    intros i Hi. apply nfp_bm. cbn in Hi. unfold bm_prot. lia.
  Qed.

  Lemma inv_slot : forall m ch k d v, Inv m -> 0 <= d -> d + size_chunk ch <= SLOT ->
    (forall j, d <= j < d + size_chunk ch -> slot_prot k j) ->
    Mem.load ch m0 pb (k * SLOT + d) = Some v -> Mem.load ch m pb (k * SLOT + d) = Some v.
  Proof.
    intros m ch k d v H Hd Hs Hp L. apply (inv_load m _ _ _ _ H Plt_pb); [ | exact L ].
    intros i Hi. replace i with (k * SLOT + (i - k * SLOT)) by lia.
    apply nfp_slot; [ lia | apply Hp; lia ].
  Qed.

  (* C15: through Inv every slot keeps oPosY, hitboxDownOffset, hitboxHeight
     (the three cells coll_pole_ok / low_pole_obj read) *)
  Lemma inv_pcell : forall m k d v, Inv m -> (d = O_POSY \/ d = HITBOX_DOWN_OFF \/ d = HITBOX_H_OFF) ->
    Mem.load Mfloat32 m0 pb (k * SLOT + d) = Some v -> Mem.load Mfloat32 m pb (k * SLOT + d) = Some v.
  Proof.
    intros m k d v H Hd L.
    unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF in Hd.
    apply (inv_slot m Mfloat32 k d v H); [ lia | cbn [size_chunk]; unfold SLOT; lia | | exact L ].
    intros j Hj. cbn [size_chunk] in Hj. unfold slot_prot. lia.
  Qed.

  Lemma inv_coll_pole : forall m k, Inv m -> coll_pole_ok m0 pb (k * SLOT) -> coll_pole_ok m pb (k * SLOT).
  Proof.
    intros m k H (base & top & Hin & L1 & L2 & L3).
    exists base, top. split; [ exact Hin | ].
    split; [ exact (inv_pcell m k O_POSY _ H ltac:(tauto) L1) | ].
    split; [ exact (inv_pcell m k HITBOX_DOWN_OFF _ H ltac:(tauto) L2)
           | exact (inv_pcell m k HITBOX_H_OFF _ H ltac:(tauto) L3) ].
  Qed.

  (* ---- interaction.c's layout in the linked program ---- *)
  Lemma cenv_int : forall id co, (prog_comp_env INT.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Proof.
    intros id co H. pose proof (linked12_LO_int lp H12) as LO.
    Local Transparent Linker_program.
    unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as [_ HCo].
    exact (HCo id co H).
  Qed.

  Ltac fot := apply (fo_ok_lift (prog_comp_env INT.prog)); [ vm_compute; reflexivity | exact cenv_int ].
  Definition FOK (S f : ident) (d : Z) : Prop :=
    forall co, (genv_cenv ge) ! S = Some co -> field_offset ge f (co_members co) = OK (d, Full).
  Lemma fo_mobj : FOK INT._MarioState INT._marioObj 136. Proof. unfold FOK; fot. Qed.
  Lemma fo_act : FOK INT._MarioState INT._action 12. Proof. unfold FOK; fot. Qed.
  Lemma fo_flags : FOK INT._MarioState INT._flags 4. Proof. unfold FOK; fot. Qed.
  Lemma fo_inv : FOK INT._MarioState INT._invincTimer 38. Proof. unfold FOK; fot. Qed.
  Lemma fo_cit : FOK INT._MarioState INT._collidedObjInteractTypes 164. Proof. unfold FOK; fot. Qed.
  Lemma fo_coins : FOK INT._MarioState INT._numCoins 168. Proof. unfold FOK; fot. Qed.
  Lemma fo_heal : FOK INT._MarioState INT._healCounter 179. Proof. unfold FOK; fot. Qed.
  Lemma fo_ncoll : FOK INT._Object INT._numCollidedObjs 118. Proof. unfold FOK; fot. Qed.
  Lemma fo_colls : FOK INT._Object INT._collidedObjs 120. Proof. unfold FOK; fot. Qed.
  Lemma fo_ocit : FOK INT._Object INT._collidedObjInteractTypes 112. Proof. unfold FOK; fot. Qed.
  Lemma fo_ity : FOK INT._InteractionHandler INT._interactType 0. Proof. unfold FOK; fot. Qed.
  Lemma fo_hnd : FOK INT._InteractionHandler INT._handler 4. Proof. unfold FOK; fot. Qed.
  Lemma sz_ih : sizeof ge (Tstruct INT._InteractionHandler noattr) = 8.
  Proof. apply (ObjLoop.sz_ok_lift (prog_comp_env INT.prog)); [ vm_compute; reflexivity | exact cenv_int ]. Qed.

  Lemma u_sl : forall k d, 0 <= k < NSL -> 0 <= d < SLOT ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (k * SLOT)) (Ptrofs.repr d)) = k * SLOT + d.
  Proof.
    intros k d Hk Hd. unfold SLOT, NSL in *. rewrite CollWalk.u2 by (rewrite ?CollWalk.maxu; lia). reflexivity.
  Qed.

  (* p->f, p a temp holding (b, o) *)
  Lemma ev_pf : forall m le x S f ty ch d b o v, FOK S f d -> access_mode ty = By_value ch ->
    le ! x = Some (Vptr b o) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar x (tptr (Tstruct S noattr))) (Tstruct S noattr)) f ty) v ->
    Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some v.
  Proof.
    intros m le x S f ty ch d b o v Hf Ha Hx H.
    destruct (ev_fld ge empty_env m le x S f ty v ch d Hf Ha H) as (b' & o' & Hx' & L).
    rewrite Hx in Hx'. injection Hx' as <- <-. exact L.
  Qed.

  (* m->f, m = (bm, 0) *)
  Lemma ev_mf : forall m le x f ty ch d v, FOK INT._MarioState f d -> access_mode ty = By_value ch ->
    0 <= d < 1024 -> le ! x = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar x (tptr (Tstruct INT._MarioState noattr)))
                                          (Tstruct INT._MarioState noattr)) f ty) v ->
    Mem.load ch m bm d = Some v.
  Proof.
    intros m le x f ty ch d v Hf Ha Hd Hx H.
    pose proof (ev_pf _ _ _ _ _ _ _ _ _ _ _ Hf Ha Hx H) as L. cbn [Mem.loadv] in L.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in L by (rewrite CollWalk.maxu; lia). exact L.
  Qed.

  (* a function's body run, with its result *)
  Lemma fentry_r : forall f m vargs t m' vr,
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vr -> fn_vars f = [] ->
    exists le le' out, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le
      /\ exec_stmt function_entry2 ge empty_env le m (fn_body f) t le' m' out
      /\ outcome_result_value out (fn_return f) vr m'.
  Proof.
    intros f m vargs t m' vr H Hv.
    remember (Internal f) as fd eqn:Efd.
    destruct H as [mm ff va tt ee lea leb mm1 mm2 oo vv mm3 Hfe Hx Hor Hfr | ];
      [ injection Efd as Eff; subst ff | discriminate Efd ].
    destruct Hfe as [_ _ _ Hav Hb].
    rewrite Hv in Hav. inversion Hav; subst ee mm1.
    cbn in Hfr. injection Hfr as <-. eauto 6.
  Qed.

  (* ---- mario_get_collided_object, walked ---- *)
  Hypothesis Hncoll : exists n, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
                                /\ 0 <= Int.signed n <= 4.

  Definition RV (m : mem) (it : int) (v : val) : Prop :=
    exists k, coll_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT))
      /\ Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint it).

  Notation tObj := (tptr (Tstruct INT._Object noattr)).

  Definition mg_body : statement :=
    match fn_body INT.f_mario_get_collided_object with
    | Ssequence (Ssequence _ (Sloop b _)) _ => b
    | _ => Sskip
    end.

  Lemma mg_shape : fn_body INT.f_mario_get_collided_object =
    Ssequence (Ssequence (Sset INT._i (Econst_int (Int.repr 0) tint))
                         (Sloop mg_body (Sset INT._i (Ebinop Oadd (Etempvar INT._i tint)
                                                       (Econst_int (Int.repr 1) tint) tint))))
              (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))).
  Proof. reflexivity. Qed.

  (* the entries before z were looked at and missed *)
  Definition Miss (m : mem) (it : int) (z : Z) : Prop :=
    forall j k, 0 <= j < z -> j < 4 -> 0 <= k < NSL ->
      Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * j) = Some (Vptr pb (Ptrofs.repr (k * SLOT))) ->
      Mem.load Mint32 m pb (k * SLOT + 304) <> Some (Vint it).

  (* no collided object has type it *)
  Definition NoHit (m : mem) (it : int) : Prop :=
    forall k, coll_at k -> Mem.load Mint32 m pb (k * SLOT + 304) <> Some (Vint it).

  Lemma slot_inj : forall k k', 0 <= k < NSL -> 0 <= k' < NSL ->
    Ptrofs.repr (k * SLOT) = Ptrofs.repr (k' * SLOT) -> k = k'.
  Proof.
    intros k k' Hk Hk' E. apply (f_equal Ptrofs.unsigned) in E.
    rewrite !Ptrofs.unsigned_repr in E by (rewrite CollWalk.maxu; unfold SLOT, NSL in *; lia).
    unfold SLOT in E. lia.
  Qed.

  (* a collided slot is not Mario's *)
  Lemma coll_ne : forall k, coll_at k -> k <> km.
  Proof.
    intros k (Hk & n & i & Ln & Hi & Hi4 & Li) E. subst k.
    destruct (Hcl i _ ltac:(lia) Li) as [E | (k' & Hk' & N & E)]; [ discriminate E | ].
    apply N. symmetry. apply (slot_inj km k' Hk Hk'). congruence.
  Qed.

  Definition LIg (it : int) (m : mem) (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero) /\ le ! INT._interactType = Some (Vint it)
    /\ exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i <= 4 /\ Miss m it (Int.signed i).

  Lemma mo_val : forall m le v, Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar INT._m (tptr (Tstruct INT._MarioState noattr)))
                                          (Tstruct INT._MarioState noattr)) INT._marioObj tObj) v ->
    v = Vptr pb (Ptrofs.repr (km * SLOT)).
  Proof.
    intros m le v HI Hm H.
    pose proof (ev_mf m le INT._m INT._marioObj tObj Mint32 136 v fo_mobj eq_refl ltac:(lia) Hm H) as L.
    rewrite (inv_mo m HI) in L. congruence.
  Qed.

  Local Ltac kill_r :=
    try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).

  (* o->collidedObjs[i], read (o a temp, i an int temp) *)
  Lemma ev_coll_i : forall m le x i v k0, 0 <= k0 < NSL ->
    le ! x = Some (Vptr pb (Ptrofs.repr (k0 * SLOT))) -> le ! INT._i = Some (Vint i) -> 0 <= Int.signed i < 4 ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar x tObj) (Tstruct INT._Object noattr)) INT._collidedObjs (tarray tObj 4))
         (Etempvar INT._i tint) (tptr tObj)) tObj) v ->
    Mem.load Mint32 m pb (k0 * SLOT + 120 + 4 * Int.signed i) = Some v.
  Proof.
    intros m le x i v k0 Hk Hx Hi Hr H.
    apply RealFrameValue.eval_expr_Ederef_load in H as (loc & ofs & bf & L & D).
    inv L.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E2. rewrite Hi in E2. injection E2 as <-.
    inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      destruct (lv_fld ge empty_env m le x INT._Object INT._collidedObjs _ _ _ _ 120 fo_colls Hl) as (o0 & Hx' & -> & _) end.
    rewrite Hx in Hx'. injection Hx' as <-.
    cbn in E3. injection E3 as <- <-.
    inv D; kill_r.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      cbn in Hm; injection Hm as <-; cbn [Mem.loadv] in Hl end.
    change (k0 * SLOT) with (k0 * CollWalk.OW.OSZ) in *.
    rewrite CollWalk.coll_ofs in * by (unfold CollWalk.OW.NSLOT, NSL in *; lia).
    replace (k0 * CollWalk.OW.OSZ + 120 + 4 * Int.signed i)
      with (k0 * CollWalk.OW.OSZ + (120 + 4 * Int.signed i)) by lia.
    assumption.
  Qed.

  (* o->rawData.as{S,U}32[idx], read *)
  Lemma ev_raw : forall m le x fu ety idx v,
    (forall co, (genv_cenv ge) ! INT.__764 = Some co -> union_field_offset ge fu (co_members co) = OK (0, Full)) ->
    In ety [tint; tuint] -> 0 <= idx < 80 ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x tObj) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) fu (tarray ety 80))
         (Econst_int (Int.repr idx) tint) (tptr ety)) ety) v ->
    exists b0 o0, le ! x = Some (Vptr b0 o0) /\
      (forall k0, 0 <= k0 < NSL -> b0 = pb -> o0 = Ptrofs.repr (k0 * SLOT) ->
         Mem.load Mint32 m pb (k0 * SLOT + (136 + 4 * idx)) = Some v).
  Proof.
    intros m le x fu ety idx v Hu Hty Hidx H.
    apply RealFrameValue.eval_expr_Ederef_load in H as (loc & ofs & bf & L & D).
    destruct (CollWalk.lv_rawk lp H12 m le x fu ety idx loc ofs bf Hu L) as (b0 & o0 & Hx & -> & Hs).
    exists b0, o0. split; [ exact Hx | ].
    intros k0 Hk0 -> ->.
    destruct (CollWalk.raw_k lp pb loc k0 idx ofs m ety ltac:(unfold CollWalk.OW.NSLOT, NSL in *; lia) Hidx Hty Hs)
      as (-> & Eo).
    assert (Ham : access_mode ety = By_value Mint32) by (destruct Hty as [<- | [<- | []]]; reflexivity).
    inv D; try congruence.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      rewrite Ham in Hm; injection Hm as <-; cbn [Mem.loadv] in Hl; rewrite Eo in Hl end.
    assumption.
  Qed.

  Lemma ufo_s : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
    union_field_offset ge INT._asS32 (co_members co) = OK (0, Full).
  Proof. exact (CollWalk.ufo_s32 lp H12). Qed.
  Lemma ufo_u : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
    union_field_offset ge INT._asU32 (co_members co) = OK (0, Full).
  Proof. exact (CollWalk.ufo_u32 lp H12). Qed.

  Lemma mg_pure : CollWalk.pure mg_body = true.
  Proof. reflexivity. Qed.

  Lemma brk_inv : forall le m t le' m' out,
    exec_stmt function_entry2 ge empty_env le m Sbreak t le' m' out -> m' = m /\ le' = le /\ out = Out_break.
  Proof. intros. inv H. auto. Qed.

  Lemma set_normal : forall le m x a t le' m' out,
    exec_stmt function_entry2 ge empty_env le m (Sset x a) t le' m' out -> out = Out_normal.
  Proof. intros. inv H. reflexivity. Qed.

  (* one round of the search loop *)
  Lemma mg_iter : forall it le m t le1 m1 out1, Inv m -> LIg it m le ->
    exec_stmt function_entry2 ge empty_env le m mg_body t le1 m1 out1 ->
    m1 = m /\
    ((out1 = Out_normal /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero)
        /\ le1 ! INT._interactType = Some (Vint it)
        /\ exists i, le1 ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 4 /\ Miss m it (Int.signed i + 1))
     \/ (out1 = Out_break /\ NoHit m it)
     \/ exists v, out1 = Out_return (Some (v, tObj)) /\ RV m it v).
  Proof.
    intros it le m t le1 m1 out1 HI (Hm & Hit & i & Hi & Hir & Hmiss) H.
    split; [ exact (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H mg_pure) | ].
    pose proof (CollWalk.pure_mem _ _ _ _ _ _ _ _ _ H mg_pure) as Em. subst m1.
    unfold mg_body in H. cbn [INT.f_mario_get_collided_object fn_body] in H.
    destruct Hncoll as (n & Ln & Hn).
    assert (Ln' : Mem.load Mint16signed m pb (km * SLOT + 118) = Some (Vint n)).
    { apply (inv_slot m Mint16signed km 118 _ HI ltac:(lia) ltac:(cbn; unfold SLOT; lia)); [ | exact Ln ].
      intros j Hj. left. split; [ reflexivity | cbv [size_chunk] in Hj; lia ]. }
    apply seq_inv in H as [(t1 & le2 & m2 & t2 & H1 & H2) | (H1 & Hn1)].
    - (* the guard passed *)
      apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hb) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v3 & Ev3 & -> & -> & _).
      pose proof (mo_val m le v3 HI Hm Ev3) as ->.
      apply seq_inv in Hb as [(t5 & le5 & m5 & t6 & Hc & Hd) | (Hc & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hc)) ].
      apply set_inv in Hc as (v4 & Ev4 & -> & -> & _).
      pose proof (ev_pf m _ INT._t'3 INT._Object INT._numCollidedObjs tshort Mint16signed 118 _ _ v4 fo_ncoll eq_refl (PTree.gss _ _ _) Ev4) as L4.
      cbn [Mem.loadv] in L4. rewrite u_sl in L4 by (unfold SLOT; lia). rewrite Ln' in L4.
      injection L4 as <-.
      apply if_inv in Hd as (vc & bc & Ec & Bc & Hd).
      apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs).
      apply ev_temp in X1. apply ev_temp in X2.
      rewrite PTree.gso in X1 by (vm_compute; discriminate). rewrite PTree.gso in X1 by (vm_compute; discriminate).
      rewrite Hi in X1. injection X1 as <-. rewrite PTree.gss in X2. injection X2 as <-.
      cbn in Xs. injection Xs as <-.
      destruct bc; [ | apply brk_inv in Hd as (_ & _ & E); discriminate E ].
      cbn in Bc. destruct (Int.lt i n) eqn:Elt; cbn in Bc; [ | discriminate Bc ].
      assert (Hin : Int.signed i < Int.signed n) by (unfold Int.lt in Elt; destruct (zlt _ _); [ lia | discriminate Elt ]).
      apply skip_inv in Hd as (-> & -> & _).
      apply seq_inv in H2 as [(t7 & le7 & m7 & t8 & He & Hf) | (He & Hn')].
      2: { exfalso. apply seq_inv in He as [(? & ? & ? & ? & He1 & He2) | (He1 & Hn2)].
           - exact (Hn' (set_normal _ _ _ _ _ _ _ _ He2)).
           - exact (Hn2 (set_normal _ _ _ _ _ _ _ _ He1)). }
      apply seq_inv in He as [(t9 & le9 & m9 & t10 & Hg & Hh) | (Hg & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hg)) ].
      apply set_inv in Hg as (v2 & Ev2 & -> & -> & _).
      assert (Hm4 : (PTree.set INT._t'4 (Vint n) (PTree.set INT._t'3 (Vptr pb (Ptrofs.repr (km * SLOT))) le)) ! INT._m
                    = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Hm).
      pose proof (mo_val m _ v2 HI Hm4 Ev2) as ->.
      apply set_inv in Hh as (vo & Evo & -> & -> & _).
      assert (Hi2 : (PTree.set INT._t'2 (Vptr pb (Ptrofs.repr (km * SLOT)))
                      (PTree.set INT._t'4 (Vint n) (PTree.set INT._t'3 (Vptr pb (Ptrofs.repr (km * SLOT))) le)))
                    ! INT._i = Some (Vint i)) by (le_simp; exact Hi).
      pose proof (ev_coll_i m _ _ i vo km Hkm (PTree.gss _ _ _) Hi2 ltac:(lia) Evo) as Lo.
      (* the cell is Mario's, protected *)
      assert (Lo0 : Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * Int.signed i) = Some vo).
      { apply (inv_load_back m Mint32 _ _ _ HI Plt_pb); [ | exact Lo ].
        intros j Hj. replace j with (km * SLOT + (j - km * SLOT)) by lia.
        apply nfp_slot; [ cbv [size_chunk] in Hj; unfold SLOT in *; lia | left; split; [ reflexivity | cbv [size_chunk] in Hj; lia ] ]. }
      apply seq_inv in Hf as [(t11 & le11 & m11 & t12 & Hs1 & Hs2) | (Hs1 & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hs1)) ].
      apply set_inv in Hs1 as (v1 & Ev1 & -> & -> & _).
      destruct (ev_raw m _ INT._object INT._asU32 tuint 42 v1 ufo_u ltac:(cbn; tauto) ltac:(lia) Ev1) as (b0 & o0 & Hob & Lr).
      rewrite PTree.gss in Hob. injection Hob as ->.
      destruct (Hcl (Int.signed i) _ ltac:(lia) Lo0) as [E0 | (k & Hk & Hkne & E0)]; [ discriminate E0 | ].
      injection E0 as -> ->.
      assert (Hca : coll_at k) by (split; [ exact Hk | exists n, (Int.signed i); repeat split; try assumption; lia ]).
      specialize (Lr k Hk eq_refl eq_refl).
      destruct (Htypes k Hca) as (ty & Lty & _).
      assert (Lty' : Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty)).
      { apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lty ].
        intros j Hj. right. left. split; [ exact Hca | cbv [size_chunk] in Hj; lia ]. }
      replace (k * SLOT + (136 + 4 * 42)) with (k * SLOT + 304) in Lr by lia.
      rewrite Lty' in Lr. injection Lr as <-.
      apply if_inv in Hs2 as (vc2 & bc2 & Ec2 & Bc2 & Hs2).
      apply ev_binop in Ec2 as (y1 & y2 & Y1 & Y2 & Ys).
      apply ev_temp in Y1. apply ev_temp in Y2.
      rewrite PTree.gss in Y1. injection Y1 as <-.
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite PTree.gso in Y2 by (vm_compute; discriminate).
      rewrite Hit in Y2. injection Y2 as <-.
      cbn in Ys. injection Ys as <-.
      destruct (Int.eq ty it) eqn:Eq; cbn in Bc2; injection Bc2 as <-.
      + (* found: return the object *)
        apply ret_inv in Hs2 as (_ & vr & Evr & ->).
        apply ev_temp in Evr. rewrite PTree.gso in Evr by (vm_compute; discriminate).
        rewrite PTree.gss in Evr. injection Evr as <-.
        right. right. exists (Vptr pb (Ptrofs.repr (k * SLOT))). split; [ reflexivity | ].
        exists k. split; [ exact Hca | split; [ reflexivity | ] ].
        pose proof (Int.eq_spec ty it) as Es. rewrite Eq in Es. subst ty. exact Lty'.
      + apply skip_inv in Hs2 as (_ & -> & ->).
        left. split; [ reflexivity | ].
        split; [ le_simp; exact Hm | ]. split; [ le_simp; exact Hit | ].
        exists i. split; [ le_simp; exact Hi | split; [ lia | ] ].
        intros j k' Hj Hj4 Hk' Lj. destruct (Z.eq_dec j (Int.signed i)) as [-> | Nj].
        * rewrite Lo0 in Lj. assert (Ek : k = k') by (apply slot_inj; [ exact Hk | exact Hk' | congruence ]). subst k'.
          rewrite Lty'. intros E. injection E as E. subst ty. rewrite Int.eq_true in Eq. discriminate Eq.
        * apply (Hmiss j k'); [ lia | lia | exact Hk' | exact Lj ].
    - (* the guard failed: break, and every entry was missed *)
      right. left.
      apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hb) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v3 & Ev3 & -> & -> & _).
      pose proof (mo_val m le v3 HI Hm Ev3) as ->.
      apply seq_inv in Hb as [(t5 & le5 & m5 & t6 & Hc & Hd) | (Hc & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Hc)) ].
      apply set_inv in Hc as (v4 & Ev4 & -> & -> & _).
      pose proof (ev_pf m _ INT._t'3 INT._Object INT._numCollidedObjs tshort Mint16signed 118 _ _ v4 fo_ncoll eq_refl (PTree.gss _ _ _) Ev4) as L4.
      cbn [Mem.loadv] in L4. rewrite u_sl in L4 by (unfold SLOT; lia). rewrite Ln' in L4.
      injection L4 as <-.
      apply if_inv in Hd as (vc & bc & Ec & Bc & Hd).
      apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs).
      apply ev_temp in X1. apply ev_temp in X2.
      rewrite PTree.gso in X1 by (vm_compute; discriminate). rewrite PTree.gso in X1 by (vm_compute; discriminate).
      rewrite Hi in X1. injection X1 as <-. rewrite PTree.gss in X2. injection X2 as <-.
      cbn in Xs. injection Xs as <-.
      destruct bc; [ apply skip_inv in Hd as (_ & _ & E); exfalso; exact (Hn1 E) | ].
      apply brk_inv in Hd as (_ & _ & E). split; [ exact E | ].
      cbn in Bc. destruct (Int.lt i n) eqn:Elt; cbn in Bc; [ discriminate Bc | ].
      assert (Hge : Int.signed n <= Int.signed i)
        by (unfold Int.lt in Elt; destruct (zlt _ _); [ discriminate Elt | lia ]).
      intros k (Hk & n' & j & Ln2 & Hj & Hj4 & Lj).
      rewrite Ln in Ln2. injection Ln2 as <-.
      apply (Hmiss j k); [ lia | lia | exact Hk | exact Lj ].
  Qed.

  Definition mg_incr : statement :=
    Sset INT._i (Ebinop Oadd (Etempvar INT._i tint) (Econst_int (Int.repr 1) tint) tint).

  Lemma incr_ok : forall it le m t le' m' out, LIg it m le ->
    (exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 4 /\ Miss m it (Int.signed i + 1)) ->
    exec_stmt function_entry2 ge empty_env le m mg_incr t le' m' out ->
    m' = m /\ out = Out_normal /\ LIg it m le'.
  Proof.
    intros it le m t le' m' out (Hm & Hit & _) (i & Hi & Hr & Hms) H.
    apply set_inv in H as (v & Ev & -> & -> & ->).
    apply ev_binop in Ev as (x1 & x2 & X1 & X2 & Xs).
    apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-. apply ev_const in X2. subst x2.
    cbn in Xs. injection Xs as <-.
    split; [ reflexivity | split; [ reflexivity | ] ].
    split; [ le_simp; exact Hm | split; [ le_simp; exact Hit | ] ].
    exists (Int.add i (Int.repr 1)). split; [ apply PTree.gss | ].
    rewrite Int.add_signed. rewrite (Int.signed_repr 1) by (cbn; lia).
    rewrite Int.signed_repr by (cbn; lia). split; [ lia | exact Hms ].
  Qed.

  Lemma mg_loop : forall it le m t le' m' out, Inv m -> LIg it m le ->
    exec_stmt function_entry2 ge empty_env le m (Sloop mg_body mg_incr) t le' m' out ->
    m' = m /\ ((out = Out_normal /\ NoHit m it) \/ exists v, out = Out_return (Some (v, tObj)) /\ RV m it v).
  Proof.
    intros it le m t le' m' out HI HL H.
    remember (Sloop mg_body mg_incr) as S eqn:ES.
    remember empty_env as e eqn:Ee.
    revert HI HL. induction H; intros HI HL; try discriminate ES; injection ES as E1 E2; subst.
    - (* stop1: the round broke or returned *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_body _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        destruct (mg_iter _ _ _ _ _ _ _ HI HL Hb) as (-> & [(-> & _) | [(-> & Hnh) | (v & -> & Hv)]]);
        inv Ho end.
      + split; [ reflexivity | left; split; [ reflexivity | exact Hnh ] ].
      + split; [ reflexivity | right; eexists; split; [ reflexivity | eassumption ] ].
    - (* stop2: the increment cannot stop *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_incr _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        apply set_inv in Hb as (_ & _ & _ & _ & ->); inv Ho end.
    - (* another round *)
      match goal with Hb : exec_stmt _ _ _ _ _ mg_body _ _ _ _, Hnc : out_normal_or_continue _,
                      Hc : exec_stmt _ _ _ _ _ mg_incr _ _ _ _ |- _ =>
        destruct (mg_iter _ _ _ _ _ _ _ HI HL Hb) as (-> & [(_ & Hm1 & Hit1 & i1 & Hi1 & Hr1 & Hms1) | [(-> & _) | (v & -> & _)]]);
        [ | inv Hnc | inv Hnc ];
        assert (HL1 : LIg it m le1) by (split; [ exact Hm1 | split; [ exact Hit1 | exists i1; split; [ exact Hi1 | split; [ lia | intros j k Hj; apply Hms1; lia ] ] ] ]);
        destruct (incr_ok _ _ _ _ _ _ _ HL1 (ex_intro _ i1 (conj Hi1 (conj Hr1 Hms1))) Hc) as (-> & _ & HL2)
      end.
      eapply IHexec_stmt3; eauto.
  Qed.

  Lemma mgco_ok : forall m it t m' vr, Inv m ->
    eval_funcall function_entry2 ge m (Internal INT.f_mario_get_collided_object)
      [Vptr bm Ptrofs.zero; Vint it] t m' vr ->
    m' = m /\ ((vr = Vint Int.zero /\ NoHit m it) \/ RV m it vr).
  Proof.
    intros m it t m' vr HI H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    cbn [fn_params INT.f_mario_get_collided_object bind_parameter_temps] in Hb. injection Hb as <-.
    rewrite mg_shape in Hx.
    cbn [fn_return INT.f_mario_get_collided_object] in Ho.
    set (le0 := PTree.set INT._interactType (Vint it)
                  (PTree.set INT._m (Vptr bm Ptrofs.zero)
                     (create_undef_temps (fn_temps INT.f_mario_get_collided_object)))) in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hn)].
    - apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hl) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
      assert (HL : LIg it m (PTree.set INT._i (Vint (Int.repr 0)) le0)).
      { split; [ le_simp; reflexivity | split; [ le_simp; reflexivity | ] ].
        exists (Int.repr 0). split; [ apply PTree.gss | change (Int.signed (Int.repr 0)) with 0 ].
        split; [ lia | intros j k Hj; lia ]. }
      destruct (mg_loop _ _ _ _ _ _ _ HI HL Hl) as (-> & [(_ & Hnh) | (v & E & _)]); [ | discriminate E ].
      apply ret_inv in H2 as (-> & v & Ev & ->).
      apply ev_cast in Ev as (w & Ew & Cw). apply ev_const in Ew. subst w.
      cbn in Cw. injection Cw as <-.
      destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-.
      split; [ reflexivity | left; split; [ reflexivity | exact Hnh ] ].
    - apply seq_inv in H1 as [(t3 & le3 & m3 & t4 & Ha & Hl) | (Ha & Hn')];
        [ | exfalso; exact (Hn' (set_normal _ _ _ _ _ _ _ _ Ha)) ].
      apply set_inv in Ha as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
      assert (HL : LIg it m (PTree.set INT._i (Vint (Int.repr 0)) le0)).
      { split; [ le_simp; reflexivity | split; [ le_simp; reflexivity | ] ].
        exists (Int.repr 0). split; [ apply PTree.gss | change (Int.signed (Int.repr 0)) with 0 ].
        split; [ lia | intros j k Hj; lia ]. }
      destruct (mg_loop _ _ _ _ _ _ _ HI HL Hl) as (-> & [(E & _) | (v & -> & Hv)]); [ exfalso; exact (Hn E) | ].
      split; [ reflexivity | right ].
      destruct Ho as (_ & Ho). destruct Hv as (k & Hk & -> & Lk).
      cbn in Ho. injection Ho as <-. exists k. auto.
  Qed.

  (* an array global evaluates to its address *)
  Lemma evf_arr : forall m le id ety n v,
    eval_expr ge empty_env le m (Evar id (tarray ety n)) v ->
    exists b, Genv.find_symbol ge id = Some b /\ v = Vptr b Ptrofs.zero.
  Proof.
    intros m le id ety n v H.
    exact (CollWalk.evf ge m le id (tarray ety n) v H eq_refl).
  Qed.

  (* ---- the table, read ---- *)
  Notation tIH := (Tstruct INT._InteractionHandler noattr).

  Lemma add_tab : forall b o i m,
    sem_binary_operation ge Oadd (Vptr b o) (tarray tIH 31) (Vint i) tint m
    = Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i)))).
  Proof.
    intros b o i m. unfold sem_binary_operation, sem_add.
    change (classify_add (tarray tIH 31) tint) with (add_case_pi tIH Signed).
    cbv iota beta. unfold sem_add_ptr_int. rewrite sz_ih. reflexivity.
  Qed.

  Lemma ev_tab : forall m le i fld ty d v, FOK INT._InteractionHandler fld d -> access_mode ty = By_value Mint32 ->
    le ! INT._i = Some (Vint i) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Ebinop Oadd (Evar INT._sInteractionHandlers (tarray tIH 31))
                                   (Etempvar INT._i tint) (tptr tIH)) tIH) fld ty) v ->
    exists tb, Genv.find_symbol ge INT._sInteractionHandlers = Some tb
      /\ Mem.load Mint32 m tb (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero
              (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i))) (Ptrofs.repr d))) = Some v.
  Proof.
    intros m le i fld ty d v Hf Ha Hi H.
    apply RealFrameValue.eval_expr_Efield_load in H as (loc & ofs & bf & L & D).
    inv L; [ | match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; discriminate Ht end ].
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    match goal with Hc : (genv_cenv ge) ! _ = Some ?co, Hfo : field_offset _ _ _ = OK _ |- _ =>
      rewrite (Hf _ Hc) in Hfo; injection Hfo; intros; subst end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd end;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end).
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_temp in E2. rewrite Hi in E2. injection E2 as <-.
    destruct (evf_arr _ _ _ _ _ _ E1) as (tb & Htb & ->).
    cbn [typeof] in E3. rewrite add_tab in E3. injection E3 as <- <-.
    exists tb. split; [ exact Htb | ].
    inv D; try congruence.
    match goal with Hm : access_mode _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      rewrite Ha in Hm; injection Hm as <-; exact Hl end.
  Qed.

  Lemma u_tab : forall i d, 0 <= Int.signed i < 31 -> 0 <= d < 8 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i)))
                                (Ptrofs.repr d)) = 8 * Int.signed i + d.
  Proof.
    intros i d Hi Hd. unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
    assert (E8 : Ptrofs.unsigned (Ptrofs.repr 8) = 8) by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    assert (Ei : Ptrofs.unsigned (Ptrofs.repr (Int.signed i)) = Int.signed i)
      by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    assert (Ed : Ptrofs.unsigned (Ptrofs.repr d) = d) by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; lia).
    rewrite E8, Ei, Ed, Ptrofs.unsigned_zero.
    rewrite (Ptrofs.unsigned_repr (8 * Int.signed i)) by (rewrite CollWalk.maxu; lia).
    rewrite (Ptrofs.unsigned_repr (0 + 8 * Int.signed i)) by (rewrite CollWalk.maxu; lia).
    apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu; lia.
  Qed.

  Lemma ev_sizeof : forall le m ty' ty v, eval_expr ge empty_env le m (Esizeof ty' ty) v ->
    v = Vptrofs (Ptrofs.repr (sizeof ge ty')).
  Proof. intros. inv H; [ reflexivity | match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end ]. Qed.

  Lemma ev_n31 : forall le m v,
    eval_expr ge empty_env le m (Ecast (Ebinop Odiv (Esizeof (tarray tIH 31) tuint) (Esizeof tIH tuint) tuint) tint) v ->
    v = Vint (Int.repr 31).
  Proof.
    intros le m v H. apply ev_cast in H as (w & Ew & Cw). apply ev_binop in Ew as (a & b & A & B & D).
    apply ev_sizeof in A. apply ev_sizeof in B. subst a b.
    change (sizeof ge (tarray tIH 31)) with (sizeof ge tIH * Z.max 0 31) in D.
    rewrite sz_ih in D. cbn in D. injection D as <-. cbn in Cw. injection Cw as <-. reflexivity.
  Qed.

  (* the table cells, read back to the boot value *)
  Lemma tb_nfp : forall tb ofs, Genv.find_symbol ge INT._sInteractionHandlers = Some tb -> ~ FP tb ofs.
  Proof.
    intros tb ofs Htb. apply (nfp_kept INT._sInteractionHandlers); [ cbn [mpi_kept app In]; tauto | exact Htb | | ].
    - exact (sym_ne _ _ _ _ Htb Hbm ltac:(vm_compute; discriminate)).
    - exact (sym_ne _ _ _ _ Htb Hpb ltac:(vm_compute; discriminate)).
  Qed.

  Lemma tab_type : forall m tb i v, Inv m -> Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    0 <= Int.signed i < 31 -> Mem.load Mint32 m tb (8 * Int.signed i) = Some v ->
    exists t, v = Vint t /\ nth_error itab_init (2 * Z.to_nat (Int.signed i)) = Some (Init_int32 t).
  Proof.
    intros m tb i v HI Htb Hi L.
    apply (inv_load_back m _ _ _ _ HI (sym_valid _ _ Htb)) in L; [ | intros; apply tb_nfp; exact Htb ].
    destruct (Hitab _ _ _ Htb L) as (kk & d & Eo & Nd & Iv).
    assert (Ek : kk = (2 * Z.to_nat (Int.signed i))%nat) by lia. subst kk.
    destruct (tab_shape (Z.to_nat (Int.signed i)) ltac:(lia)) as (t & h & o & N1 & _).
    rewrite N1 in Nd. injection Nd as <-. cbn in Iv. subst v. eauto.
  Qed.

  Lemma tab_hnd : forall m tb i v, Inv m -> Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    0 <= Int.signed i < 31 -> Mem.load Mint32 m tb (8 * Int.signed i + 4) = Some v ->
    exists h o hb, nth_error itab_init (S (2 * Z.to_nat (Int.signed i))) = Some (Init_addrof h o)
      /\ Genv.find_symbol ge h = Some hb /\ v = Vptr hb o.
  Proof.
    intros m tb i v HI Htb Hi L.
    apply (inv_load_back m _ _ _ _ HI (sym_valid _ _ Htb)) in L; [ | intros; apply tb_nfp; exact Htb ].
    destruct (Hitab _ _ _ Htb L) as (kk & d & Eo & Nd & Iv).
    assert (Ek : kk = S (2 * Z.to_nat (Int.signed i))) by lia. subst kk.
    destruct (tab_shape (Z.to_nat (Int.signed i)) ltac:(lia)) as (t & h & o & _ & N2).
    rewrite N2 in Nd. injection Nd as <-. cbn in Iv. destruct Iv as (hb & Hs & ->).
    exists h, o, hb. auto.
  Qed.

  (* ---- the straight-line rest of mario_process_interactions ---- *)
  Inductive SA : expr -> Prop :=
  | sa_var : forall id ty ch, ~ In id mpi_kept -> ~ In id KX -> access_mode ty = By_value ch -> SA (Evar id ty)
  | sa_fld : forall f ty ch d, FOK INT._MarioState f d -> access_mode ty = By_value ch ->
      (d = 38 /\ size_chunk ch = 2 \/ d = 4 /\ size_chunk ch = 4 \/ d = 168 /\ size_chunk ch = 2 \/ d = 179 /\ size_chunk ch = 1) ->
      SA (Efield (Ederef (Etempvar INT._m (tptr (Tstruct INT._MarioState noattr))) (Tstruct INT._MarioState noattr)) f ty).

  Inductive SS : statement -> Prop :=
  | ss_skip : SS Sskip
  | ss_set : forall x a, x <> INT._m -> x <> INT._o -> SS (Sset x a)
  | ss_asg : forall a1 a2, SA a1 -> SS (Sassign a1 a2)
  | ss_seq : forall a b, SS a -> SS b -> SS (Ssequence a b)
  | ss_if : forall c a b, SS a -> SS b -> SS (Sifthenelse c a b).

  Lemma notkept : forall id, existsb (Pos.eqb id) mpi_kept = false -> ~ In id mpi_kept.
  Proof.
    intros id H Hin. assert (T : existsb (Pos.eqb id) mpi_kept = true).
    { apply existsb_exists. exists id. split; [ exact Hin | apply Pos.eqb_refl ]. }
    congruence.
  Qed.

  Lemma notkx : forall id, existsb (Pos.eqb id) FfWorld.aud_ls_ids = false -> ~ In id KX.
  Proof.
    intros id H Hin. assert (T : existsb (Pos.eqb id) FfWorld.aud_ls_ids = true).
    { apply existsb_exists. exists id. split; [ exact (HKX _ Hin) | apply Pos.eqb_refl ]. }
    congruence.
  Qed.

  Lemma chunk_le8 : forall c, size_chunk c <= 8.
  Proof. destruct c; cbn; lia. Qed.

  Lemma simp_ok : forall le m s t le' m' out, exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    SS s -> Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    Inv m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal
    /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164
    /\ (forall v, le ! INT._o = Some v -> le' ! INT._o = Some v).
  Proof.
    intros le m s t le' m' out H. remember empty_env as e eqn:Ee. revert Ee.
    induction H; intros Ee Hs HI Hm; subst e; inv Hs.
    - auto 6.
    - match goal with Ha : SA _ |- _ => inv Ha end.
      + match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          apply (lv_gvar ge empty_env m le) in Hl as (Hsy & -> & ->); [ | apply PTree.gempty ] end.
        match goal with As : assign_loc _ _ _ _ _ _ _ _, Ham : access_mode _ = By_value ?c |- _ =>
          apply (store_by_value ge _ _ _ _ _ _ _ c Ham eq_refl) in As end.
        match goal with X : Mem.store _ _ _ _ _ = Some _ |- _ => rename X into As end.
        rewrite Ptrofs.unsigned_zero in As.
        assert (Nb : loc <> bm).
        { intros ->. match goal with Hk : ~ In _ mpi_kept |- _ => apply Hk end.
          rewrite (sym_inj _ _ _ Hsy Hbm). cbn [mpi_kept app In]. tauto. }
        split; [ | split; [ exact Hm | split; [ reflexivity | split; [ | auto ] ] ] ].
        * apply (inv_store m _ loc 0 _ _ HI As); [ | left; exact Nb ].
          intros j Hj. right. right. left. eexists. split; [ exact Hsy | split; assumption ].
        * apply (Mem.load_store_other _ _ _ _ _ _ As). left. exact (not_eq_sym Nb).
      + match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _, Hf : FOK _ _ ?d |- _ =>
          destruct (lv_fld ge empty_env m le INT._m INT._MarioState _ _ _ _ _ d Hf Hl) as (o0 & Hm' & -> & ->) end.
        rewrite Hm in Hm'. injection Hm' as <- <-.
        match goal with As : assign_loc _ _ _ _ _ _ _ _, Ham : access_mode _ = By_value ?c |- _ =>
          apply (store_by_value ge _ _ _ _ _ _ _ c Ham eq_refl) in As; pose proof (chunk_le8 c); pose proof (size_chunk_pos c) end.
        match goal with X : Mem.store _ _ _ _ _ = Some _ |- _ => rename X into As end.
        match goal with Hd : _ = 38 /\ _ \/ _ |- _ =>
          rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia) end.
        split; [ | split; [ exact Hm | split; [ reflexivity | split; [ | auto ] ] ] ].
        * match goal with Hd : _ = 38 /\ _ \/ _ |- _ =>
            apply (inv_store m _ bm _ _ _ HI As); [ intros j Hj; left; split; [ reflexivity | unfold bm_prot; lia ] | right; lia ] end.
        * apply (Mem.load_store_other _ _ _ _ _ _ As). right. change (size_chunk Mint32) with 4.
          match goal with Hd : _ = 38 /\ _ \/ _ |- _ => lia end.
    - split; [ exact HI | split; [ | split; [ reflexivity | split; [ reflexivity | ] ] ] ].
      + rewrite PTree.gso; [ exact Hm | ]. intros E. subst.
        match goal with Hx : ?x <> ?x |- _ => exact (Hx eq_refl) end.
      + intros w Hw. rewrite PTree.gso; [ exact Hw | ]. intros E. subst.
        match goal with Hx : ?x <> ?x |- _ => exact (Hx eq_refl) end.
    - destruct (IHexec_stmt1 eq_refl ltac:(assumption) HI Hm) as (HI1 & Hm1 & _ & L1 & O1).
      destruct (IHexec_stmt2 eq_refl ltac:(assumption) HI1 Hm1) as (HI2 & Hm2 & Ho & L2 & O2).
      rewrite L2, L1. split; [ exact HI2 | split; [ exact Hm2 | split; [ exact Ho | split; [ reflexivity | ] ] ] ].
      intros w Hw. exact (O2 _ (O1 _ Hw)).
    - destruct (IHexec_stmt eq_refl ltac:(assumption) HI Hm) as (_ & _ & E & _). contradiction.
    - apply IHexec_stmt; [ reflexivity | destruct b; assumption | assumption | assumption ].
  Qed.


  Local Ltac ssp :=
    repeat first [ apply ss_seq | apply ss_if | apply ss_skip
                 | (apply ss_set; vm_compute; discriminate)
                 | (apply ss_asg; first [ (eapply sa_var; [ apply notkept; vm_compute; reflexivity | apply notkx; vm_compute; reflexivity | reflexivity ])
                                        | (eapply (sa_fld _ _ _ 38); [ exact fo_inv | reflexivity | cbn; lia ])
                                        | (eapply (sa_fld _ _ _ 4); [ exact fo_flags | reflexivity | cbn; lia ])
                                        | (eapply (sa_fld _ _ _ 168); [ exact fo_coins | reflexivity | cbn; lia ])
                                        | (eapply (sa_fld _ _ _ 179); [ exact fo_heal | reflexivity | cbn; lia ]) ]) ].

  (* ---- the handler contracts ---- *)
  (* the footprint is kept, and so is m->collidedObjInteractTypes *)
  Definition hcon (f : function) : Prop :=
    forall m k ty t m' vr, Inv m -> own_at k ->
      Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty) ->
      eval_funcall function_entry2 ge m (Internal f)
        [Vptr bm Ptrofs.zero; Vint ty; Vptr pb (Ptrofs.repr (k * SLOT))] t m' vr ->
      Inv m' /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164.


  (* ---- interact_coin keeps the contract: PROVED ---- *)
  (* the course is WMotR's (the frame invariant's pin), and it is kept *)
  Hypothesis Hlvl : FfWorld.lvl_w ge m0.

  Lemma course_val : forall m bc v, Inv m -> Genv.find_symbol ge INT._gCurrCourseNum = Some bc ->
    Mem.load Mint16signed m bc 0 = Some v -> v = Vint (Int.repr FfWorld.WMOTR_COURSE).
  Proof.
    intros m bc v HI Hs L.
    assert (L0 := FfWorld.lvl_w_course ge m0 Hlvl bc Hs).
    apply (inv_load m _ _ _ _ HI (sym_valid _ _ Hs)) in L0.
    - congruence.
    - intros i _. apply (nfp_kept LU._gCurrCourseNum); [ cbn [mpi_kept app In]; tauto | exact Hs | | ].
      + exact (sym_ne _ _ _ _ Hs Hbm ltac:(vm_compute; discriminate)).
      + exact (sym_ne _ _ _ _ Hs Hpb ltac:(vm_compute; discriminate)).
  Qed.

  Lemma coin_hcon : hcon INT.f_interact_coin.
  Proof.
    intros m k ty tr m' vr HI Hk Lty H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    cbn [fn_params INT.f_interact_coin bind_parameter_temps] in Hb. injection Hb as <-.
    cbn [INT.f_interact_coin fn_body] in Hx.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Hm0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; reflexivity);
      assert (Ho0 : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * SLOT)))) by (le_simp; reflexivity);
      generalize dependent L end.
    intros le0 Hx Hm0 Ho0.
    pose proof (proj1 (proj1 Hk)) as Hkr.
    (* m->numCoins += o->oDamageOrCoinValue *)
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) HI Hm0) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) HI Hm0) as (HI1 & Hm1 & _ & L1 & O1).
    (* m->healCounter += 4 * value *)
    apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H2 & Hx) | (H2 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (HI3 & Hm3 & _ & L3 & O3).
    pose proof (O3 _ (O1 _ Ho0)) as Ho3.
    (* o->oInteractStatus = INTERACT_STATUS_INTERACTED: a collided slot's cell *)
    apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H3 & Hx) | (H3 & Hn)].
    2: { exfalso. apply assign_inv in H3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E). }
    apply assign_inv in H3 as (b2 & o2 & bf2 & w & v & Hl & _ & _ & As & -> & _).
    destruct (CollWalk.lv_rawk lp H12 m3 le3 INT._o INT._asS32 tint 43 b2 o2 bf2 ufo_s Hl)
      as (b0 & o0 & Hx0 & -> & Hs).
    rewrite Ho3 in Hx0. injection Hx0 as <- <-.
    destruct (CollWalk.raw_k lp pb b2 k 43 o2 m3 tint ltac:(unfold CollWalk.OW.NSLOT, NSL in *; lia)
                ltac:(lia) ltac:(cbn; tauto) Hs) as (-> & Eo).
    apply (store_by_value ge tint _ _ _ _ _ _ Mint32) in As; [ | reflexivity | reflexivity ].
    rewrite Eo in As.
    assert (HI5 : Inv m5).
    { apply (inv_store m3 Mint32 pb _ _ m5 HI3 As); [ | left; exact (not_eq_sym bm_pb) ].
      intros j Hj. cbv [size_chunk] in Hj. right. left. split; [ reflexivity | ].
      exists k. split; [ right; exact Hk | ].
      unfold CollWalk.OW.OSZ, SLOT in *. split; [ lia | ].
      unfold slot_prot. pose proof (coll_ne k (proj1 Hk)). intros [[_ X] | [[_ X] | [X | [X | [X | [X | [X | [X | [[X _] | [[_ X] | [[_ [X _]] | [_ X]]]]]]]]]]]]; first [ lia | contradiction ]. }
    assert (L5 : Mem.load Mint32 m5 bm 164 = Mem.load Mint32 m3 bm 164).
    { apply (Mem.load_store_other _ _ _ _ _ _ As). left. exact bm_pb. }
    (* the 100-coin star: dead, the course is 23 *)
    assert (SD : forall t9 le9 m9 out9, exec_stmt function_entry2 ge empty_env le3 m5
                   (match fn_body INT.f_interact_coin with
                    | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence d _))) => d | _ => Sskip end)
                   t9 le9 m9 out9 -> m9 = m5 /\ out9 = Out_normal).
    { intros t9 le9 m9 out9 Hd. cbn [INT.f_interact_coin fn_body] in Hd.
      apply seq_inv in Hd as [(ta & lea & ma & tb & X3 & IF4) | (X3 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X3 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X3 as [(tc & lec & mc & td & X2 & IF3) | (X2 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X2 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X2 as [(te & lee & me & tf & X1 & IF2) | (X1 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ X1 ltac:(ssp) HI5 Hm3) as (_ & _ & E & _). exact (Hn E). }
      apply seq_inv in X1 as [(tg & leg & mg & th & S7 & IF1) | (S7 & Hn)].
      2: { exfalso. exact (Hn (set_normal _ _ _ _ _ _ _ _ S7)). }
      apply set_inv in S7 as (v7 & Ev7 & -> & -> & _).
      destruct (CollWalk.evg ge m5 _ _ _ _ Mint16signed Ev7 eq_refl) as (bc & Hbc & L7).
      cbn [Mem.loadv] in L7. rewrite Ptrofs.unsigned_zero in L7.
      pose proof (course_val m5 bc _ HI5 Hbc L7) as ->.
      apply if_inv in IF1 as (c1 & b1 & Ec1 & Bc1 & IF1).
      apply ev_binop in Ec1 as (y1 & y2 & Y1 & Y2 & Ys). apply ev_temp in Y1. rewrite PTree.gss in Y1.
      injection Y1 as <-. apply ev_const in Y2. subst y2.
      cbn in Ys. injection Ys as <-. cbn in Bc1. injection Bc1 as <-.
      apply seq_inv in IF1 as [(ti & lei & mi & tj & S8 & S1) | (S8 & Hn)];
        [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ S8)) ].
      apply set_inv in S8 as (v8 & Ev8 & -> & -> & _).
      destruct (CollWalk.evg ge m5 _ _ _ _ Mint16signed Ev8 eq_refl) as (bc' & Hbc' & L8).
      cbn [Mem.loadv] in L8. rewrite Ptrofs.unsigned_zero in L8.
      pose proof (course_val m5 bc' _ HI5 Hbc' L8) as ->.
      apply set_inv in S1 as (v1 & Ev1 & -> & -> & _).
      apply ev_cast in Ev1 as (z & Ez & Cz). apply ev_binop in Ez as (z1 & z2 & Z1 & Z2 & Zs).
      apply ev_temp in Z1. rewrite PTree.gss in Z1. injection Z1 as <-. apply ev_const in Z2. subst z2.
      cbn in Zs. injection Zs as <-. cbn in Cz. injection Cz as <-.
      apply if_inv in IF2 as (c2 & b2 & Ec2 & Bc2 & IF2).
      apply ev_temp in Ec2. rewrite PTree.gss in Ec2. injection Ec2 as <-. cbn in Bc2. injection Bc2 as <-.
      apply set_inv in IF2 as (v2 & Ev2 & -> & -> & _). apply ev_const in Ev2. subst v2.
      apply if_inv in IF3 as (c3 & b3 & Ec3 & Bc3 & IF3).
      apply ev_temp in Ec3. rewrite PTree.gss in Ec3. injection Ec3 as <-. cbn in Bc3. injection Bc3 as <-.
      apply set_inv in IF3 as (v3 & Ev3 & -> & -> & _). apply ev_const in Ev3. subst v3.
      apply if_inv in IF4 as (c4 & b4 & Ec4 & Bc4 & IF4).
      apply ev_temp in Ec4. rewrite PTree.gss in Ec4. injection Ec4 as <-. cbn in Bc4. injection Bc4 as <-.
      apply skip_inv in IF4 as (-> & _ & ->). auto. }
    apply seq_inv in Hx as [(t7 & le7 & m7 & t8 & H4 & Hx) | (H4 & Hn)].
    2: { exfalso. destruct (SD _ _ _ _ H4) as (_ & E). exact (Hn E). }
    destruct (SD _ _ _ _ H4) as (-> & _).
    apply ret_inv in Hx as (-> & _).
    split; [ exact HI5 | rewrite L5, L3, L1; reflexivity ].
  Qed.

  (* ===================================================================== *)
  (* THE HANDLER WALK (2026-11-29): interact_cannon_base and interact_pole  *)
  (* keep the contract, walked from their generated bodies, with their      *)
  (* callees walked too: mario_stop_riding_and_holding (and                 *)
  (* mario_drop_held_object / mario_stop_riding_object), reset_mario_pitch, *)
  (* and set_mario_action (mario.c) for the six actions the handlers pass   *)
  (* (sma_acts; its switch runs set_mario_action_cutscene or nothing).      *)
  (* ===================================================================== *)

  (* the world at the call, for the handlers: Mario holds and rides nothing
     and his action is a no-A one (FrameSplit.fworld: wmotr_world's
     HELD_OFF / RIDDEN_OFF cells, action_sat R_noA) *)
  Hypothesis HBX0 : (BX <=? 0) = true.
  Hypothesis Hheld : Mem.load Mint32 m0 bm 124 = Some Vnullptr.
  Hypothesis Hridden : Mem.load Mint32 m0 bm 132 = Some Vnullptr.
  Hypothesis Hact0 : forall a, Mem.load Mint32 m0 bm 12 = Some (Vint a) -> R_noA a.

  Lemma act_now : forall m a, Inv m -> Mem.load Mint32 m bm 12 = Some (Vint a) ->
    In (Int.unsigned a) R_noA_list.
  Proof.
    intros m a (_ & A & _) L. destruct (proj1 A a L) as [L0 | I]; [ exact (Hact0 a L0) | exact (mpi_acts_noA _ I) ].
  Qed.

  Lemma null_now : forall m d, Inv m -> (d = 124 \/ d = 132) ->
    Mem.load Mint32 m bm d = Some (Vint Int.zero).
  Proof.
    intros m d HI Hd. destruct Hd as [-> | ->].
    - apply (inv_load m _ _ _ _ HI Plt_bm); [ | exact Hheld ].
      intros i Hi. apply nfp_bm. unfold bm_prot. cbn in Hi. lia.
    - apply (inv_load m _ _ _ _ HI Plt_bm); [ | exact Hridden ].
      intros i Hi. apply nfp_bm. unfold bm_prot. cbn in Hi. lia.
  Qed.

  Lemma fo_get_ok : forall S f d, fo_get S f = Some d -> FOK S f d.
  Proof.
    intros S f d H. unfold FOK. apply (fo_ok_lift (prog_comp_env INT.prog)); [ | exact cenv_int ].
    exact (fo_get_ce_ok _ S f d H).
  Qed.

  Lemma fo_held : FOK INT._MarioState INT._heldObj 124.
  Proof. apply fo_get_ok. vm_compute. reflexivity. Qed.
  Lemma fo_ridden : FOK INT._MarioState INT._riddenObj 132.
  Proof. apply fo_get_ok. vm_compute. reflexivity. Qed.
  Lemma ufo_f : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
    union_field_offset ge INT._asF32 (co_members co) = OK (0, Full).
  Proof. apply (PlatformWalk.ufo_ok_lift (prog_comp_env INT.prog)); [ vm_compute; reflexivity | exact cenv_int ]. Qed.

  (* ---- the carried memory fact and the temp classes ---- *)
  Definition QX (X : option val) (m : mem) : Prop := Inv m /\ Mem.load Mint32 m bm 164 = X.

  Definition CL (L : list ident) (R : val -> Prop) (le : temp_env) : Prop :=
    forall y w, In y L -> le ! y = Some w -> R w.
  Definition R_mo (w : val) : Prop := w = Vundef \/ w = Vptr pb (Ptrofs.repr (km * SLOT)).
  Definition R_nt (w : val) : Prop := w = Vundef \/ w = Vint Int.zero.
  Definition R_at (w : val) : Prop := forall a, w = Vint a -> In (Int.unsigned a) R_noA_list.
  Definition R_kt (w : val) : Prop := forall a, w = Vint a -> In (Int.unsigned a) mpi_acts.

  Definition PT (c : HC) (k : Z) (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero)
    /\ (forall v, le ! INT._o = Some v -> v = Vundef \/ (own_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT))))
    /\ CL (h_mo c) R_mo le /\ CL (h_nt c) R_nt le /\ CL (h_at c) R_at le
    /\ CL (h_zt c) R_nt le /\ CL (h_kt c) R_kt le.

  Lemma cl_upd : forall L R le x v, CL L R le -> (In x L -> R v) -> CL L R (PTree.set x v le).
  Proof.
    intros L R le x v H Hx y w Hy Hw. destruct (peq y x) as [-> | Ne].
    - rewrite PTree.gss in Hw. injection Hw as <-. exact (Hx Hy).
    - rewrite PTree.gso in Hw by exact Ne. exact (H _ _ Hy Hw).
  Qed.

  Lemma cl_un : forall L R le x v, CL L R le -> ~ In x L -> CL L R (PTree.set x v le).
  Proof. intros L R le x v H N. apply cl_upd; [ exact H | intros I; contradiction ]. Qed.

  Lemma pt_set_un : forall c k le x v, PT c k le -> tracked c x = false -> PT c k (PTree.set x v le).
  Proof.
    intros c k le x v (P1 & P2 & P3 & P4 & P5 & P6 & P7) Ht.
    unfold tracked in Ht. apply orb_false_iff in Ht as [Ht H5]. apply orb_false_iff in Ht as [H1 H2].
    apply Pos.eqb_neq in H1. apply Pos.eqb_neq in H2. apply imem_nin in H5.
    repeat rewrite in_app_iff in H5.
    split; [ rewrite PTree.gso by congruence; exact P1 | ].
    split; [ intros w Hw; rewrite PTree.gso in Hw by congruence; exact (P2 _ Hw) | ].
    split; [ apply cl_un; [ exact P3 | tauto ] | ].
    split; [ apply cl_un; [ exact P4 | tauto ] | ].
    split; [ apply cl_un; [ exact P5 | tauto ] | ].
    split; [ apply cl_un; [ exact P6 | tauto ] | ].
    apply cl_un; [ exact P7 | tauto ].
  Qed.

  (* ---- the stores ---- *)
  Lemma q_store_bm : forall X m ch lo v m', QX X m -> Mem.store ch m bm lo v = Some m' ->
    bm_ok lo (size_chunk ch) = true -> QX X m'.
  Proof.
    intros X m ch lo v m' (HI & HX) S Hok. apply bm_ok_e in Hok as (H0 & H1 & H2 & H3 & H4 & H5).
    split.
    - apply (inv_store m ch bm lo v m' HI S); [ | right; lia ].
      intros i Hi. left. split; [ reflexivity | unfold bm_prot; lia ].
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
  Qed.

  Lemma q_store_act : forall X m v m', QX X m -> Mem.store Mint32 m bm 12 v = Some m' ->
    (forall a, v = Vint a -> In (Int.unsigned a) mpi_acts) -> QX X m'.
  Proof.
    intros X m v m' ((U & A & P) & HX) S Hv. split; [ split; [ | split; [ | intros b' o' k' p' H; exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ (P _ _ _ _ H)) ] ] | ].
    - refine (Mem.unchanged_on_trans _ _ _ _ U _).
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. apply Hn.
      left. split; [ reflexivity | unfold bm_prot; cbn [size_chunk] in Hi; lia ].
    - split.
      + intros a L. right. rewrite (Mem.load_store_same _ _ _ _ _ _ S) in L.
        injection L as L. apply Hv. destruct v; cbn in L; congruence.
      + intros z Hz. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (proj2 A z Hz) | right; cbn [size_chunk]; lia ].
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
  Qed.

  (* m->interactObj := o, m->usedObj := o *)
  Lemma q_store_obj : forall X m z k m', BX <= 0 -> QX X m -> z = 120 \/ z = 128 -> coll_at k ->
    Mem.store Mint32 m bm z (Vptr pb (Ptrofs.repr (k * SLOT))) = Some m' -> QX X m'.
  Proof.
    intros X m z k m' B0 ((U & A & P) & HX) Hz Hk S. split; [ split; [ | split; [ | intros b' o' k' p' H; exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ (P _ _ _ _ H)) ] ] | ].
    - refine (Mem.unchanged_on_trans _ _ _ _ U _).
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. apply Hn.
      left. split; [ reflexivity | unfold bm_prot; cbn [size_chunk] in Hi; lia ].
    - split.
      + intros a L. apply (proj1 A). rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
      + intros y Hy. destruct (Z.eq_dec y z) as [-> | N].
        * right. exists k. split; [ exact Hk | ]. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
        * rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (proj2 A y Hy) | right; cbn [size_chunk]; lia ].
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
  Qed.

  Lemma q_store_pool : forall X m ch kk d v m', QX X m -> act_slot kk -> 0 <= d ->
    d + size_chunk ch <= SLOT -> (forall j, d <= j < d + size_chunk ch -> ~ slot_prot kk j) ->
    Mem.store ch m pb (kk * SLOT + d) v = Some m' -> QX X m'.
  Proof.
    intros X m ch kk d v m' (HI & HX) Ha Hd Hs Hp S. split.
    - apply (inv_store m ch pb _ v m' HI S); [ | left; exact (not_eq_sym bm_pb) ].
      intros j Hj. right. left. split; [ reflexivity | ]. exists kk. split; [ exact Ha | ].
      split; [ lia | ]. apply Hp. lia.
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact bm_pb.
  Qed.

  Lemma kept_a : forall g, ~ In g mpi_kept_a -> ~ In g mpi_kept /\ ~ In g KX.
  Proof.
    intros g H. unfold mpi_kept_a in H. rewrite in_app_iff in H.
    split; [ tauto | intros I; apply H; right; exact (HKX _ I) ].
  Qed.

  Lemma q_store_glob : forall X m ch g bg v m', QX X m -> Genv.find_symbol ge g = Some bg ->
    ~ In g mpi_kept_a -> Mem.store ch m bg 0 v = Some m' -> QX X m'.
  Proof.
    intros X m ch g bg v m' (HI & HX) Hs Hk0 S. destruct (kept_a _ Hk0) as (Hk & Hk').
    assert (Nb : bg <> bm).
    { intros ->. apply Hk. rewrite (sym_inj _ _ _ Hs Hbm). cbn [mpi_kept app In]. tauto. }
    split.
    - apply (inv_store m _ bg 0 _ _ HI S); [ | left; exact Nb ].
      intros j Hj. right. right. left. exists g. split; [ exact Hs | exact (conj Hk Hk') ].
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (not_eq_sym Nb).
  Qed.

  (* m->f[i] *)
  Lemma ofs_mul : forall d E i, 0 <= d -> 0 < E -> 0 <= Int.signed i -> d + E * Int.signed i + E <= 1024 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr d))
                       (Ptrofs.mul (Ptrofs.repr E) (Ptrofs.of_ints i))) = d + E * Int.signed i.
  Proof.
    intros d E i Hd HE Hi Hb. unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
    assert (Ei : Ptrofs.unsigned (Ptrofs.repr (Int.signed i)) = Int.signed i)
      by (apply Ptrofs.unsigned_repr; rewrite CollWalk.maxu; nia).
    rewrite Ei, Ptrofs.unsigned_zero.
    rewrite (Ptrofs.unsigned_repr d) by (rewrite CollWalk.maxu; nia).
    rewrite (Ptrofs.unsigned_repr E) by (rewrite CollWalk.maxu; nia).
    rewrite (Ptrofs.unsigned_repr (0 + d)) by (rewrite CollWalk.maxu; nia).
    rewrite (Ptrofs.unsigned_repr (E * Int.signed i)) by (rewrite CollWalk.maxu; nia).
    apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu. nia.
  Qed.

  Lemma lv_marr : forall le m f ety n a i pt b o bf d,
    FOK INT._MarioState f d -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= d -> 0 < esz ety -> 0 <= Int.signed i -> d + esz ety * Int.signed i + esz ety <= 1024 ->
    eval_lvalue ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr tMSx)) tMSx) f (Tarray ety n a))
                (Econst_int i tint) pt) ety) b o bf ->
    b = bm /\ Ptrofs.unsigned o = d + esz ety * Int.signed i /\ bf = Full.
  Proof.
    intros le m f ety n a i pt b o bf d Hf Hm Hd He Hi Hb H.
    inv H.
    match goal with Hx : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply ev_binop in Hx; destruct Hx as (v1 & v2 & E1 & E2 & E3) end.
    apply ev_const in E2. subst v2.
    apply RealFrameValue.eval_expr_Efield_load in E1 as (loc & ofs & bf' & L & D).
    destruct (lv_fld ge empty_env m le INT._m INT._MarioState f _ loc ofs bf' d Hf L) as (o0 & Hm' & -> & ->).
    rewrite Hm in Hm'. injection Hm' as <- <-.
    inv D; try (match goal with Ham : access_mode _ = _ |- _ => cbn in Ham; discriminate Ham end).
    cbn in E3. injection E3 as <- <-.
    split; [ reflexivity | split; [ | reflexivity ] ].
    rewrite (sizeof_esz _ _ He). exact (ofs_mul d (esz ety) i Hd He Hi Hb).
  Qed.

  (* x->rawData.fu[idx], x a slot *)
  Lemma raw_k3 : forall b0 b k0 idx o m ety, 0 <= k0 < NSL -> 0 <= idx < 80 -> In ety [tint; tuint; tfloat] ->
    sem_binary_operation ge Oadd (Vptr b0 (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * SLOT)) (Ptrofs.repr 136)) (Ptrofs.repr 0)))
      (tarray ety 80) (Vint (Int.repr idx)) tint m = Some (Vptr b o) ->
    b = b0 /\ Ptrofs.unsigned o = k0 * SLOT + (136 + 4 * idx).
  Proof.
    intros b0 b k0 idx o m ety Hk Hi Hty H.
    assert (E : Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * SLOT)) (Ptrofs.repr 136)) (Ptrofs.repr 0)
                = Ptrofs.add (Ptrofs.repr (k0 * SLOT)) (Ptrofs.repr 136)) by apply Ptrofs.add_zero.
    rewrite E in H.
    assert (E2 : sem_binary_operation ge Oadd (Vptr b0 (Ptrofs.add (Ptrofs.repr (k0 * SLOT)) (Ptrofs.repr 136)))
                   (tarray ety 80) (Vint (Int.repr idx)) tint m
                 = Some (Vptr b0 (Ptrofs.add (Ptrofs.add (Ptrofs.repr (k0 * SLOT)) (Ptrofs.repr 136))
                                   (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))))).
    { destruct Hty as [<- | [<- | [<- | []]]]; reflexivity. }
    rewrite E2 in H. injection H as <- <-. split; [ reflexivity | ].
    rewrite CollWalk.ofs4 by exact Hi. unfold SLOT, NSL in *.
    rewrite CollWalk.u3; rewrite ?CollWalk.maxu; lia.
  Qed.

  Lemma s_mf_sound : forall c k X le m lv rhs t le' m' out, s_mf c lv rhs = true -> PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m'.
  Proof.
    intros c k X le m lv rhs t le' m' out Hok Hp Hq Hx.
    unfold s_mf in Hok.
    destruct (mfld lv) as [[f ty] |] eqn:Em; [ | discriminate Hok ].
    apply mfld_ok in Em. subst lv.
    destruct (fo_get INT._MarioState f) as [d |] eqn:Ef;
      destruct (access_mode ty) as [ch | | | ] eqn:Ea; try discriminate Hok.
    apply fo_get_ok in Ef.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & Er & Ec & As & _ & _).
    destruct (lv_fld ge empty_env m le INT._m INT._MarioState f ty b o bf d Ef Hl) as (o0 & Hm & -> & ->).
    rewrite (proj1 Hp) in Hm. injection Hm as <- <-.
    cbn [typeof] in As, Ec.
    apply (store_by_value ge ty _ _ _ _ _ _ ch Ea eq_refl) in As.
    apply orb_true_iff in Hok as [Hok | Ho].
    2: { apply andb_prop in Ho as [Ho Hr]. apply andb_prop in Ho as [Hd Ht]. apply teq_ok in Ht. subst ty.
         cbn in Ea. injection Ea as <-. unfold obj_rhs in Hr. destruct rhs; try discriminate Hr.
         apply andb_prop in Hr as [Hx Ht]. apply Pos.eqb_eq in Hx. apply teq_ok in Ht. subst.
         apply ev_temp in Er. apply orb_true_iff in Hd. rewrite !Z.eqb_eq in Hd.
         rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
         destruct (proj1 (proj2 Hp) _ Er) as [-> | (Hk & ->)]; [ discriminate Ec | ].
         cbn in Ec. injection Ec as <-. exact (q_store_obj X m d k m' (proj1 (Z.leb_le _ _) HBX0) Hq Hd (proj1 Hk) As). }
    apply orb_true_iff in Hok as [Hb | Ha].
    - pose proof (bm_ok_e _ _ Hb) as (H0 & H1 & _). pose proof (size_chunk_pos ch).
      rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
      exact (q_store_bm X m ch d v m' Hq As Hb).
    - apply andb_prop in Ha as [Ha Hr]. apply andb_prop in Ha as [Hd Ht].
      apply Z.eqb_eq in Hd. subst d. apply teq_ok in Ht. subst ty.
      cbn in Ea. injection Ea as <-.
      rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
      apply (q_store_act X m v m' Hq As).
      unfold act_rhs in Hr. destruct rhs; try discriminate Hr.
      + apply andb_prop in Hr as [Ht Hz]. apply teq_ok in Ht. subst.
        apply ev_const in Er. subst v2. cbn in Ec. injection Ec as <-.
        intros a E. injection E as <-. exact (zmem_in _ _ Hz).
      + apply andb_prop in Hr as [Ht Hk]. apply teq_ok in Ht. subst.
        apply ev_temp in Er. intros a ->.
        destruct v2; cbn in Ec; try discriminate Ec; injection Ec as Ec; try discriminate Ec; subst.
        destruct Hp as (_ & _ & _ & _ & _ & _ & P7).
        exact (P7 _ _ (imem_in _ _ Hk) Er a eq_refl).
  Qed.

  Lemma s_marr_sound : forall c k X le m lv rhs t le' m' out, s_marr lv = true -> PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m'.
  Proof.
    intros c k X le m lv rhs t le' m' out Hok Hp Hq Hx.
    unfold s_marr in Hok. shape_tac Hok.
    match type of Hok with context [mfld ?e] =>
      destruct (mfld e) as [[f ty] |] eqn:Em; [ | discriminate Hok ] end.
    destruct ty as [ | ? ? ? | ? ? | ? ? | ? ? | ety0 n0 a0 | ? ? ? | ? ? | ? ? ]; try discriminate Hok.
    apply mfld_ok in Em. subst.
    apply andb_prop in Hok as [Hok Hm]. apply andb_prop in Hok as [Hok Hs].
    apply andb_prop in Hok as [Hok Hz]. apply andb_prop in Hok as [Ht1 Ht2].
    apply teq_ok in Ht1. apply teq_ok in Ht2. subst. apply Z.ltb_lt in Hz. apply Z.leb_le in Hs.
    destruct (fo_get INT._MarioState f) as [d |] eqn:Ef;
      match type of Hm with context [access_mode ?t0] =>
        destruct (access_mode t0) as [ch | | | ] eqn:Ea end; try discriminate Hm.
    apply fo_get_ok in Ef. apply andb_prop in Hm as [Hc Hb]. apply andb_prop in Hc as [Hc Hd].
    apply Z.eqb_eq in Hc. apply Z.leb_le in Hd.
    pose proof (bm_ok_e _ _ Hb) as (H0 & H1 & _).
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    destruct (lv_marr _ _ _ _ _ _ _ _ b o bf d Ef (proj1 Hp) Hd Hz Hs ltac:(lia) Hl)
      as (-> & Eo & ->).
    cbn [typeof] in As.
    apply (store_by_value ge _ _ _ _ _ _ _ ch Ea eq_refl) in As. rewrite Eo in As.
    exact (q_store_bm X m ch _ v m' Hq As Hb).
  Qed.

  Lemma s_raw_sound : forall c k X le m lv rhs t le' m' out, s_raw c lv = true -> PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m'.
  Proof.
    intros c k X le m lv rhs t le' m' out Hok Hp Hq Hx.
    unfold s_raw in Hok.
    destruct (raw_shape lv) as [[[[x fu] ety] idx] |] eqn:Er; [ | discriminate Hok ].
    apply raw_shape_ok in Er as (-> & Hidx).
    apply andb_prop in Hok as [Hok Hw]. apply andb_prop in Hok as [Hfu Hty].
    assert (Hu : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
                   union_field_offset ge fu (co_members co) = OK (0, Full)).
    { repeat rewrite orb_true_iff in Hfu.
      destruct Hfu as [[E | E] | E]; apply Pos.eqb_eq in E; subst fu;
        [ exact ufo_s | exact ufo_u | exact ufo_f ]. }
    assert (Hin : In ety [tint; tuint; tfloat]).
    { repeat rewrite orb_true_iff in Hty.
      destruct Hty as [[E | E] | E]; apply teq_ok in E; subst ety; cbn [In]; tauto. }
    assert (Ham : access_mode ety = By_value (if teq ety tfloat then Mfloat32 else Mint32)).
    { destruct Hin as [<- | [<- | [<- | []]]]; reflexivity. }
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    destruct (CollWalk.lv_rawk lp H12 m le x fu ety idx b o bf Hu Hl) as (b0 & o0 & Hxv & -> & Hs).
    cbn [typeof] in As.
    apply (store_by_value ge ety _ _ _ _ _ _ _ Ham eq_refl) in As.
    set (ch := if teq ety tfloat then Mfloat32 else Mint32) in As.
    assert (Hch : size_chunk ch = 4) by (unfold ch; destruct (teq ety tfloat); reflexivity).
    destruct Hp as (_ & P2 & P3 & _).
    apply orb_true_iff in Hw as [Hw | Hw]; apply andb_prop in Hw as [Hx Hr].
    - apply Pos.eqb_eq in Hx. subst x.
      destruct (P2 _ Hxv) as [E | (Hk & E)]; [ discriminate E | injection E as -> -> ].
      destruct (raw_k3 pb b k idx o m ety (proj1 (proj1 Hk)) Hidx Hin Hs) as (-> & Eo).
      rewrite Eo in As.
      apply Z.eqb_eq in Hr.
      apply (q_store_pool X m ch k (136 + 4 * idx) v m' Hq (or_intror Hk)); [ lia | unfold SLOT; lia | | exact As ].
      pose proof (coll_ne k (proj1 Hk)). intros j Hj. unfold slot_prot. rewrite Hch in Hj. lia.
    - apply imem_in in Hx.
      destruct (P3 _ _ Hx Hxv) as [E | E]; [ discriminate E | injection E as -> -> ].
      destruct (raw_k3 pb b km idx o m ety Hkm Hidx Hin Hs) as (-> & Eo).
      rewrite Eo in As.
      unfold raw_mo_ok in Hr. repeat rewrite andb_true_iff in Hr. repeat rewrite orb_true_iff in Hr.
      repeat rewrite Z.leb_le in Hr.
      apply (q_store_pool X m ch km (136 + 4 * idx) v m' Hq (or_introl eq_refl)); [ lia | unfold SLOT; lia | | exact As ].
      intros j Hj. unfold slot_prot. rewrite Hch in Hj. lia.
  Qed.

  Lemma s_glob_sound : forall c k X le m lv rhs t le' m' out, s_glob lv = true -> PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m'.
  Proof.
    intros c k X le m lv rhs tr le' m' out Hok Hp Hq Hx.
    unfold s_glob in Hok. destruct lv as [ | | | | g ty | | | | | | | | | ]; try discriminate Hok.
    apply andb_prop in Hok as [Hk Hb]. apply negb_true_iff in Hk. apply imem_nin in Hk.
    unfold byval in Hb. destruct (access_mode ty) as [ch | | | ] eqn:Ea; try discriminate Hb.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    apply (lv_gvar ge empty_env m le) in Hl as (Hsy & -> & ->); [ | apply PTree.gempty ].
    cbn [typeof] in As.
    apply (store_by_value ge ty _ _ _ _ _ _ ch Ea eq_refl) in As. rewrite Ptrofs.unsigned_zero in As.
    exact (q_store_glob X m ch g b v m' Hq Hsy Hk As).
  Qed.

  Lemma store_sound : forall c k X le m lv rhs t le' m' out, store_ok c lv rhs = true -> PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m'.
  Proof.
    intros c k X le m lv rhs t le' m' out Hok Hp Hq Hx. unfold store_ok in Hok.
    repeat rewrite orb_true_iff in Hok. destruct Hok as [[[H | H] | H] | H].
    - exact (s_mf_sound c k X le m lv rhs t le' m' out H Hp Hq Hx).
    - exact (s_marr_sound c k X le m lv rhs t le' m' out H Hp Hq Hx).
    - exact (s_raw_sound c k X le m lv rhs t le' m' out H Hp Hq Hx).
    - exact (s_glob_sound c k X le m lv rhs t le' m' out H Hp Hq Hx).
  Qed.

  (* ---- the sets ---- *)
  Lemma mo_rhs_ok : forall le m a v, mo_rhs a = true -> Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m a v -> v = Vptr pb (Ptrofs.repr (km * SLOT)).
  Proof.
    intros le m a v H HI Hm Hev. unfold mo_rhs in H.
    destruct (mfld a) as [[f ty] |] eqn:E; [ | discriminate H ].
    apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. apply teq_ok in H2. subst f ty.
    apply mfld_ok in E. subst a. exact (mo_val m le v HI Hm Hev).
  Qed.

  Lemma nt_rhs_ok : forall le m a v, nt_rhs a = true -> Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m a v -> v = Vint Int.zero.
  Proof.
    intros le m a v H HI Hm Hev. unfold nt_rhs in H.
    destruct (mfld a) as [[f ty] |] eqn:E; [ | discriminate H ].
    apply andb_prop in H as [H1 H2]. apply teq_ok in H2. subst ty.
    apply mfld_ok in E. subst a.
    apply orb_true_iff in H1 as [H1 | H1]; apply Pos.eqb_eq in H1; subst f.
    - pose proof (ev_mf m le INT._m INT._heldObj tObjx Mint32 124 v fo_held eq_refl ltac:(lia) Hm Hev) as L.
      rewrite (null_now m 124 HI (or_introl eq_refl)) in L. congruence.
    - pose proof (ev_mf m le INT._m INT._riddenObj tObjx Mint32 132 v fo_ridden eq_refl ltac:(lia) Hm Hev) as L.
      rewrite (null_now m 132 HI (or_intror eq_refl)) in L. congruence.
  Qed.

  Lemma at_rhs_ok : forall le m a v, at_rhs a = true -> Inv m -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m a v -> R_at v.
  Proof.
    intros le m a v H HI Hm Hev. unfold at_rhs in H.
    destruct (mfld a) as [[f ty] |] eqn:E; [ | discriminate H ].
    apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. apply teq_ok in H2. subst f ty.
    apply mfld_ok in E. subst a.
    pose proof (ev_mf m le INT._m INT._action tuint Mint32 12 v fo_act eq_refl ltac:(lia) Hm Hev) as L.
    intros a ->. exact (act_now m a HI L).
  Qed.

  Lemma zt_rhs_ok : forall c le m a v, zt_rhs c a = true -> CL (h_at c) R_at le ->
    eval_expr ge empty_env le m a v -> v = Vint Int.zero.
  Proof.
    intros c le m a v H P5 Hev. unfold zt_rhs in H.
    destruct a; cbn beta iota in H; try discriminate H.
    - apply ev_const in Hev. subst v. f_equal. apply Int.same_if_eq. exact H.
    - shape_tac H.
      repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
      repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
      match goal with Hn : negb _ = true |- _ => apply negb_true_iff in Hn; apply zmem_nin in Hn end.
      match goal with Hy : imem _ _ = true |- _ => apply imem_in in Hy end.
      apply ev_cast in Hev as (w & Ew & Cw).
      apply ev_binop in Ew as (vy & vz & Ey & Ez & Es).
      apply ev_temp in Ey. apply ev_const in Ez. subst vz.
      destruct vy; cbn in Es; try discriminate Es.
      match goal with Hy : In ?y (h_at c), Ey : _ ! ?y = Some (Vint ?a),
                       Hn : ~ In (Int.unsigned ?z) R_noA_list |- _ =>
        pose proof (P5 _ _ Hy Ey a eq_refl) as Ia;
        assert (Ne : Int.eq a z = false) by (apply Int.eq_false; intros ->; exact (Hn Ia)) end.
      unfold Int.cmpu in Es. rewrite ?Ne in Es. cbn in Es. rewrite ?Ne in Es. injection Es as <-.
      cbn in Cw. injection Cw as <-. reflexivity.
  Qed.

  Lemma set_sound : forall c k le m x a v, set_ok c x a = true -> PT c k le -> Inv m ->
    eval_expr ge empty_env le m a v -> PT c k (PTree.set x v le).
  Proof.
    intros c k le m x a v Hok Hp HI Hev.
    pose proof Hp as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
    unfold set_ok in Hok. repeat rewrite andb_true_iff in Hok.
    destruct Hok as ((((((N1 & N2) & N3) & C1) & C2) & C3) & C4).
    apply negb_true_iff in N1, N2, N3. apply Pos.eqb_neq in N1, N2. apply imem_nin in N3.
    split; [ rewrite PTree.gso by congruence; exact P1 | ].
    split; [ intros w Hw; rewrite PTree.gso in Hw by congruence; exact (P2 _ Hw) | ].
    split; [ apply (cl_upd _ _ _ _ _ P3); intros Hin; right;
             apply orb_true_iff in C1 as [C1 | C1];
             [ apply negb_true_iff, imem_nin in C1; contradiction | exact (mo_rhs_ok le m a v C1 HI P1 Hev) ] | ].
    split; [ apply (cl_upd _ _ _ _ _ P4); intros Hin; right;
             apply orb_true_iff in C2 as [C2 | C2];
             [ apply negb_true_iff, imem_nin in C2; contradiction | exact (nt_rhs_ok le m a v C2 HI P1 Hev) ] | ].
    split; [ apply (cl_upd _ _ _ _ _ P5); intros Hin;
             apply orb_true_iff in C3 as [C3 | C3];
             [ apply negb_true_iff, imem_nin in C3; contradiction | exact (at_rhs_ok le m a v C3 HI P1 Hev) ] | ].
    split; [ apply (cl_upd _ _ _ _ _ P6); intros Hin; right;
             apply orb_true_iff in C4 as [C4 | C4];
             [ apply negb_true_iff, imem_nin in C4; contradiction | exact (zt_rhs_ok c le m a v C4 P5 Hev) ] | ].
    apply cl_un; [ exact P7 | exact N3 ].
  Qed.

  (* ---- the dead tests ---- *)
  Lemma dead_sound : forall c k le m e v b, dead_true c e = true -> PT c k le ->
    eval_expr ge empty_env le m e v -> bool_val v (typeof e) m = Some b -> b = false.
  Proof.
    intros c k le m e v b H Hp Hev Hb.
    destruct Hp as (_ & _ & _ & P4 & P5 & P6 & _).
    unfold dead_true in H. destruct e; cbn beta iota in H; try discriminate H.
    - (* x (an h_zt temp) *)
      apply andb_prop in H as [Hx Ht]. apply teq_ok in Ht. subst. apply imem_in in Hx.
      apply ev_temp in Hev. destruct (P6 _ _ Hx Hev) as [-> | ->]; cbn in Hb; [ discriminate Hb | ].
      injection Hb as <-. reflexivity.
    - shape_tac H.
      + (* x == A, x an h_at temp, A not an R_noA action *)
        repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
        repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
        match goal with Hn : negb _ = true |- _ => apply negb_true_iff in Hn; apply zmem_nin in Hn end.
        match goal with Hy : imem _ _ = true |- _ => apply imem_in in Hy end.
        apply ev_binop in Hev as (v1 & v2 & E1 & E2 & Es).
        apply ev_temp in E1. apply ev_const in E2. subst v2.
        destruct v1; cbn in Es; try discriminate Es.
        match goal with Hy : In ?y (h_at c), E1 : _ ! ?y = Some (Vint ?a),
                         Hn : ~ In (Int.unsigned ?z) R_noA_list |- _ =>
          pose proof (P5 _ _ Hy E1 a eq_refl) as Ia;
          assert (Ne : Int.eq a z = false) by (apply Int.eq_false; intros ->; exact (Hn Ia)) end.
        unfold Int.cmpu in Es. rewrite ?Ne in Es. cbn in Es. rewrite ?Ne in Es. injection Es as <-.
        cbn in Hb. injection Hb as <-. reflexivity.
      + (* x != NULL, x an h_nt temp *)
        repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
        repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
        match goal with Hz : Int.eq _ Int.zero = true |- _ => apply Int.same_if_eq in Hz; subst end.
        match goal with Hy : imem _ _ = true |- _ => apply imem_in in Hy end.
        apply ev_binop in Hev as (v1 & v2 & E1 & E2 & Es).
        apply ev_temp in E1. apply ev_cast in E2 as (w & Ew & Cw). apply ev_const in Ew. subst w.
        cbn in Cw. injection Cw as <-.
        match goal with Hy : In _ (h_nt c) |- _ => destruct (P4 _ _ Hy E1) as [-> | ->] end;
          cbn in Es; [ discriminate Es | ].
        injection Es as <-. cbn in Hb. injection Hb as <-. reflexivity.
  Qed.

  (* ---- the calls ---- *)
  Definition KM (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall X m t m' vr, QX X m ->
      eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero] t m' vr -> QX X m'.
  Definition KS (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall X m z z' t m' vr, In (Int.unsigned z) sma_acts -> QX X m ->
      eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint z; Vint z'] t m' vr -> QX X m'.

  (* the pattern callees and the global-only callees *)
  Definition ak_val (k : AK) (v : val) : Prop :=
    match k with
    | AM => v = Vptr bm Ptrofs.zero
    | AO => v = Vundef \/ exists k', own_at k' /\ v = Vptr pb (Ptrofs.repr (k' * SLOT))
    | AX => True
    end.
  Definition KA (fid : ident) : Prop :=
    forall p, pat_of fid = Some p ->
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall X m vargs t m' vr, Forall2 ak_val p vargs -> QX X m ->
      eval_funcall function_entry2 ge m fd vargs t m' vr -> QX X m'.
  Definition KG (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall X m vargs t m' vr, QX X m ->
      eval_funcall function_entry2 ge m fd vargs t m' vr -> QX X m'.

  Lemma al_pat_sound : forall c k le m p tl al vargs, PT c k le -> al_pat p tl al = true ->
    eval_exprlist ge empty_env le m al tl vargs -> Forall2 ak_val p vargs.
  Proof.
    intros c k le m p tl al vargs Hp Ha Hev. revert p Ha.
    induction Hev as [ | a bl ty tl v1 v2 vl Ea Ca Hl IH ]; intros p Ha.
    - destruct p; [ constructor | discriminate Ha ].
    - destruct p as [ | kk p ]; [ discriminate Ha | ]. cbn [al_pat] in Ha.
      apply andb_prop in Ha as [Hk Ha]. constructor; [ | exact (IH p Ha) ].
      destruct kk; cbn [ak_arg ak_val] in Hk |- *; [ | | exact I ].
      + apply andb_prop in Hk as [Ht Hk]. apply teq_ok in Ht. subst ty.
        destruct a; try discriminate Hk. apply andb_prop in Hk as [Hx Ht].
        apply Pos.eqb_eq in Hx. apply teq_ok in Ht. subst.
        apply ev_temp in Ea. rewrite (proj1 Hp) in Ea. injection Ea as <-.
        cbn in Ca. injection Ca as <-. reflexivity.
      + apply andb_prop in Hk as [Ht Hk]. apply teq_ok in Ht. subst ty.
        destruct a; try discriminate Hk. apply andb_prop in Hk as [Hx Ht].
        apply Pos.eqb_eq in Hx. apply teq_ok in Ht. subst.
        apply ev_temp in Ea. destruct (proj1 (proj2 Hp) _ Ea) as [-> | (Hk' & ->)].
        * cbn in Ca. discriminate Ca.
        * cbn in Ca. injection Ca as <-. right. exists k. auto.
  Qed.

  Lemma call_sound : forall c k X le m o a al t le' m' out, call_ok c o a al = true ->
    (forall g, In g (h_mf c) -> KM g) -> (forall g, In g (h_sf c) -> KS g) ->
    (forall g, In g (h_af c) -> KA g) -> (forall g, In g (h_gf c) -> KG g) ->
    PT c k le -> QX X m ->
    exec_stmt function_entry2 ge empty_env le m (Scall o a al) t le' m' out -> QX X m' /\ PT c k le'.
  Proof.
    intros c k X le m o a al t le' m' out Hok HKM HKS HKA HKG Hp Hq Hx.
    unfold call_ok in Hok. apply andb_prop in Hok as [Ho Hok].
    destruct a; try discriminate Hok. destruct t0; try discriminate Hok.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le i _ vf Evf eq_refl) as (bf & Hsf & ->).
    assert (HQ' : QX X m').
    { apply orb_true_iff in Hok as [Hok | H4].
      2: { apply imem_in in H4. exact (HKG _ H4 bf fd Hsf Hff X m vargs t m' vres Hq Hcall). }
      apply orb_true_iff in Hok as [Hok | H3].
      2: { apply andb_prop in H3 as [Hi Hpt]. apply imem_in in Hi.
           destruct (pat_of i) as [p |] eqn:Ep; [ | discriminate Hpt ].
           exact (HKA _ Hi p Ep bf fd Hsf Hff X m vargs t m' vres
                    (al_pat_sound c k le m p _ al vargs Hp Hpt Eal) Hq Hcall). }
      apply orb_true_iff in Hok as [H1 | H1];
        apply andb_prop in H1 as [H1 Ha]; apply andb_prop in H1 as [Hi Ht];
        apply tleq_ok in Ht; subst; apply imem_in in Hi.
      - unfold al_m in Ha. shape_tac Ha.
        apply andb_prop in Ha as [Ex Et]. apply Pos.eqb_eq in Ex. apply teq_ok in Et. subst.
        destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
        injection E as <-. apply ev_temp in E1. rewrite (proj1 Hp) in E1. injection E1 as <-.
        cbn in C1. injection C1 as <-.
        exact (HKM _ Hi bf fd Hsf Hff X m t m' vres Hq Hcall).
      - unfold al_s in Ha. shape_tac Ha.
        repeat match goal with Hb : (_ && _) = true |- _ => apply andb_prop in Hb as [? ?] end.
        repeat match goal with Ht : teq _ _ = true |- _ => apply teq_ok in Ht; subst end.
        repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
        match goal with Hz : zmem _ sma_acts = true |- _ => apply zmem_in in Hz end.
        destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
          as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
        injection E as <- <- <-. apply ev_temp in E1. rewrite (proj1 Hp) in E1. injection E1 as <-.
        apply ev_const in E2. apply ev_const in E3. subst w2 w3.
        cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
        eapply (HKS _ Hi bf fd Hsf Hff X m); eassumption. }
    split; [ exact HQ' | ].
    destruct o as [x |]; cbn [set_opttemp]; [ | exact Hp ].
    apply pt_set_un; [ exact Hp | ]. apply negb_true_iff in Ho. exact Ho.
  Qed.

  (* ---- the walk ---- *)
  Lemma hw_walk : forall c k X,
    (forall g, In g (h_mf c) -> KM g) -> (forall g, In g (h_sf c) -> KS g) ->
    (forall g, In g (h_af c) -> KA g) -> (forall g, In g (h_gf c) -> KG g) ->
    forall e1 le m s t le' m' out,
    exec_stmt function_entry2 ge e1 le m s t le' m' out -> e1 = empty_env ->
    hw_chk c s = true -> PT c k le -> QX X m -> QX X m' /\ PT c k le'.
  Proof.
    intros c k X HKM HKS HKA HKG e1 le m s t le' m' out Hexec.
    induction Hexec; intros He Hchk Hp Hq; subst; cbn [hw_chk] in Hchk; try discriminate Hchk.
    - split; assumption.
    - split; [ | exact Hp ].
      refine (store_sound c k X le m a1 a2 E0 le m' Out_normal Hchk Hp Hq _).
      econstructor; eassumption.
    - split; [ exact Hq | ].
      match goal with Hev : eval_expr _ _ _ _ _ _ |- _ =>
        exact (set_sound c k le m id a v Hchk Hp (proj1 Hq) Hev) end.
    - refine (call_sound c k X le m optid a al t (set_opttemp optid vres le) m' Out_normal Hchk HKM HKS HKA HKG
                Hp Hq _).
      econstructor; eassumption.
    - apply andb_prop in Hchk as [H1 H2].
      destruct (IHHexec1 eq_refl H1 Hp Hq) as [Hq1 Hp1]. exact (IHHexec2 eq_refl H2 Hp1 Hq1).
    - apply andb_prop in Hchk as [H1 _]. exact (IHHexec eq_refl H1 Hp Hq).
    - apply andb_prop in Hchk as [H1 H2]. apply IHHexec; [ reflexivity | | exact Hp | exact Hq ].
      destruct b; [ | exact H2 ].
      apply orb_true_iff in H1 as [Hd | H1]; [ | exact H1 ].
      exfalso.
      match goal with Hev : eval_expr _ _ _ _ _ _, Hbv : bool_val _ _ _ = Some true |- _ =>
        pose proof (dead_sound c k le m a _ true Hd Hp Hev Hbv) as E; discriminate E end.
    - split; assumption.
    - split; assumption.
    - split; assumption.
    - split; assumption.
    - apply andb_prop in Hchk as [H1 _]. exact (IHHexec eq_refl H1 Hp Hq).
    - apply andb_prop in Hchk as [H1 H2].
      destruct (IHHexec1 eq_refl H1 Hp Hq) as [Hq1 Hp1]. exact (IHHexec2 eq_refl H2 Hp1 Hq1).
    - pose proof Hchk as Hc0. apply andb_prop in Hchk as [H1 H2].
      destruct (IHHexec1 eq_refl H1 Hp Hq) as [Hq1 Hp1].
      destruct (IHHexec2 eq_refl H2 Hp1 Hq1) as [Hq2 Hp2].
      exact (IHHexec3 eq_refl Hc0 Hp2 Hq2).
    - (* a switch: the selected suffix of its cases *)
      exact (IHHexec eq_refl (hw_select c _ _ Hchk) Hp Hq).
  Qed.

  Lemma hw_body : forall c k X f, fn_vars f = nil -> hw_chk c (fn_body f) = true ->
    (forall g, In g (h_mf c) -> KM g) -> (forall g, In g (h_sf c) -> KS g) ->
    (forall g, In g (h_af c) -> KA g) -> (forall g, In g (h_gf c) -> KG g) ->
    forall m vargs t m' vr, eval_funcall function_entry2 ge m (Internal f) vargs t m' vr ->
    (forall le1, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 ->
       PT c k le1) ->
    QX X m -> QX X m'.
  Proof.
    intros c k X f Hv Hc HKM HKS HKA HKG m vargs t m' vr H Hp Hq.
    destruct (fentry_r _ _ _ _ _ _ H Hv) as (le & le' & out & Hb & Hx & _).
    exact (proj1 (hw_walk c k X HKM HKS HKA HKG _ _ _ _ _ _ _ _ Hx eq_refl Hc (Hp _ Hb) Hq)).
  Qed.

  (* the parameters' temps, any parameters: only the tracked temps must start undefined *)
  Lemma pt_gen : forall c k le, le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    (forall v, le ! INT._o = Some v -> v = Vundef \/ (own_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT)))) ->
    (forall y w, In y (h_mo c ++ h_nt c ++ h_at c ++ h_zt c ++ h_kt c) -> le ! y = Some w -> w = Vundef) ->
    PT c k le.
  Proof.
    intros c k le H1 H2 H3.
    assert (U : forall L R, R Vundef -> incl L (h_mo c ++ h_nt c ++ h_at c ++ h_zt c ++ h_kt c) -> CL L R le).
    { intros L R HR Hi y w Hy Hw. rewrite (H3 y w (Hi y Hy) Hw). exact HR. }
    split; [ exact H1 | split; [ exact H2 | ] ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ intros a E; discriminate E | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    apply U; [ intros a E; discriminate E | intros q Hq; repeat rewrite in_app_iff; tauto ].
  Qed.

  (* the parameters' temps *)
  Lemma pt_base : forall c k le, cls_ok c = true -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    (forall v, le ! INT._o = Some v -> v = Vundef \/ (own_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT)))) ->
    (forall y w, y <> INT._m -> y <> INT._o -> y <> INT._interactType -> le ! y = Some w -> w = Vundef) ->
    PT c k le.
  Proof.
    intros c k le Hc H1 H2 H3. unfold cls_ok in Hc. rewrite forallb_forall in Hc.
    assert (U : forall L R, R Vundef -> incl L (h_mo c ++ h_nt c ++ h_at c ++ h_zt c ++ h_kt c) -> CL L R le).
    { intros L R HR Hi y w Hy Hw. specialize (Hc y (Hi y Hy)).
      apply andb_prop in Hc as [Hc Hc3]. apply andb_prop in Hc as [Hc1 Hc2].
      apply negb_true_iff, Pos.eqb_neq in Hc1, Hc2, Hc3.
      rewrite (H3 y w Hc1 Hc2 Hc3 Hw). exact HR. }
    split; [ exact H1 | split; [ exact H2 | ] ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ intros a E; discriminate E | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    split; [ apply U; [ left; reflexivity | intros q Hq; repeat rewrite in_app_iff; tauto ] | ].
    apply U; [ intros a E; discriminate E | intros q Hq; repeat rewrite in_app_iff; tauto ].
  Qed.

  Lemma pt_m : forall c k temps, cls_ok c = true ->
    PT c k (PTree.set INT._m (Vptr bm Ptrofs.zero) (create_undef_temps temps)).
  Proof.
    intros c k temps Hc. apply pt_base; [ exact Hc | apply PTree.gss | | ].
    - intros v Hv. rewrite PTree.gso in Hv by (apply Pos.eqb_neq; vm_compute; reflexivity).
      left. exact (MtxfBody.create_undef_temps_get _ _ _ Hv).
    - intros y w N1 _ _ Hw. rewrite PTree.gso in Hw by exact N1.
      exact (MtxfBody.create_undef_temps_get _ _ _ Hw).
  Qed.

  Lemma pt_h : forall c k temps vi, cls_ok c = true -> own_at k ->
    PT c k (PTree.set INT._o (Vptr pb (Ptrofs.repr (k * SLOT)))
              (PTree.set INT._interactType vi
                 (PTree.set INT._m (Vptr bm Ptrofs.zero) (create_undef_temps temps)))).
  Proof.
    intros c k temps vi Hc Hk. apply pt_base; [ exact Hc | le_simp; reflexivity | | ].
    - intros v Hv. rewrite PTree.gss in Hv. injection Hv as <-. right. auto.
    - intros y w N1 N2 N3 Hw.
      rewrite PTree.gso in Hw by exact N2. rewrite PTree.gso in Hw by exact N3.
      rewrite PTree.gso in Hw by exact N1. exact (MtxfBody.create_undef_temps_get _ _ _ Hw).
  Qed.

  (* ---- the callees ---- *)
  Lemma fun_int : forall id f, (prog_defmap INT.prog) ! id = Some (Gfun (Internal f)) ->
    forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    fd = Internal f.
  Proof. intros id f Hdm. exact (ObjPhase.fun_of lp _ _ _ (linked12_LO_int lp H12) Hdm). Qed.

  Lemma fun_mario : forall id f, (prog_defmap mario.prog) ! id = Some (Gfun (Internal f)) ->
    forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    fd = Internal f.
  Proof. intros id f Hdm. exact (ObjPhase.fun_of lp _ _ _ (linked12_LO_mario lp H12) Hdm). Qed.

  (* bind the parameters without unfolding create_undef_temps *)
  Ltac bind_tac f Hb :=
    let p := eval cbv [f fn_params] in (fn_params f) in
    change (fn_params f) with p in Hb; cbn [bind_parameter_temps] in Hb; injection Hb as <-;
    (* refold the undef temps if anything reduced them *)
    try match goal with
    | |- context [PTree.set INT._m (Vptr bm Ptrofs.zero) ?L] =>
        change L with (create_undef_temps (fn_temps f))
    end.

  Ltac km_tac dm f c :=
    let b := fresh "b" in let fd := fresh "fd" in let Hs := fresh "Hs" in let Hf := fresh "Hf" in
    let X := fresh "X" in let m := fresh "m" in let t := fresh "t" in let m' := fresh "m'" in
    let vr := fresh "vr" in let HQ := fresh "HQ" in let H := fresh "H" in
    intros b fd Hs Hf X m t m' vr HQ H;
    rewrite (fun_int _ _ dm _ _ Hs Hf) in H;
    refine (hw_body c km X f eq_refl ltac:(vm_compute; reflexivity) _ _ _ _ m _ t m' vr H _ HQ);
    [ intros ? Hg; cbn [h_mf c In] in Hg; repeat (destruct Hg as [<- | Hg]; [ assumption | ]); destruct Hg
    | intros ? Hg; cbn [h_sf c In] in Hg; repeat (destruct Hg as [<- | Hg]; [ assumption | ]); destruct Hg
    | intros ? Hg; cbn [h_af c In] in Hg; repeat (destruct Hg as [<- | Hg]; [ assumption | ]); destruct Hg
    | intros ? Hg; cbn [h_gf c In] in Hg; repeat (destruct Hg as [<- | Hg]; [ assumption | ]); destruct Hg
    | intros le1 Hb; bind_tac f Hb;
      apply pt_m; vm_compute; reflexivity ].

  Definition c_drop : HC := mkHC [] [INT._t'2] [] [] [] [] [] [] [].
  Lemma km_drop : KM INT._mario_drop_held_object.
  Proof. km_tac dm_drop INT.f_mario_drop_held_object c_drop. Qed.

  Definition c_sro : HC := mkHC [] [INT._t'1] [] [] [] [] [] [] [].
  Lemma km_sro : KM INT._mario_stop_riding_object.
  Proof. km_tac dm_sro INT.f_mario_stop_riding_object c_sro. Qed.

  Definition c_srh : HC := mkHC [] [] [INT._t'1] [] []
                             [INT._mario_drop_held_object; INT._mario_stop_riding_object] [] [] [].
  Lemma km_srh : KM INT._mario_stop_riding_and_holding.
  Proof. pose proof km_drop. pose proof km_sro. km_tac dm_srh INT.f_mario_stop_riding_and_holding c_srh. Qed.

  Definition c_rmp : HC := mkHC [] [] [INT._t'9; INT._t'10; INT._t'8] [INT._t'1; INT._t'2] [] [] [] [] [].
  Lemma km_rmp : KM INT._reset_mario_pitch.
  Proof. km_tac dm_rmp INT.f_reset_mario_pitch c_rmp. Qed.

  (* set_mario_action_cutscene on a cutscene action it has no case for *)
  Lemma smc_ok : forall m z z' t m' vr, In (Int.unsigned z) [4872; 4874; 4925] ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_cutscene)
      [Vptr bm Ptrofs.zero; Vint z; Vint z'] t m' vr ->
    m' = m /\ vr = Vint z.
  Proof.
    intros m z z' t m' vr Hz H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    bind_tac mario.f_set_mario_action_cutscene Hb.
    rewrite smc_shape in Hx.
    assert (SW : forall t1 le1 m1 out1,
              exec_stmt function_entry2 ge empty_env
                (PTree.set mario._actionArg (Vint z') (PTree.set mario._action (Vint z)
                   (PTree.set mario._m (Vptr bm Ptrofs.zero)
                      (create_undef_temps (fn_temps mario.f_set_mario_action_cutscene)))))
                m (Sswitch (Etempvar mario._action tuint) smc_sl) t1 le1 m1 out1 ->
              m1 = m /\ le1 = PTree.set mario._actionArg (Vint z') (PTree.set mario._action (Vint z)
                   (PTree.set mario._m (Vptr bm Ptrofs.zero)
                      (create_undef_temps (fn_temps mario.f_set_mario_action_cutscene)))) /\ out1 = Out_normal).
    { intros t1 le1 m1 out1 Hs. inv Hs.
      match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_temp in Hev; le_simp end.
      match goal with Hev : _ ! _ = Some _ |- _ => rewrite PTree.gso in Hev by (apply Pos.eqb_neq; vm_compute; reflexivity);
        rewrite PTree.gss in Hev; injection Hev as <- end.
      match goal with Ha : sem_switch_arg _ _ = Some _ |- _ => cbn in Ha; injection Ha as <- end.
      match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
        rewrite (smc_none _ Hz) in Hx; apply skip_inv in Hx as (-> & -> & ->) end.
      auto. }
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hs & Hr) | (Hs & Hn)].
    - destruct (SW _ _ _ _ Hs) as (-> & -> & _).
      apply ret_inv in Hr as (-> & v & Ev & ->).
      apply ev_temp in Ev.
      rewrite PTree.gso in Ev by (apply Pos.eqb_neq; vm_compute; reflexivity).
      rewrite PTree.gss in Ev. injection Ev as <-.
      destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. auto.
    - exfalso. destruct (SW _ _ _ _ Hs) as (_ & _ & E). exact (Hn E).
  Qed.

  (* set_mario_action, for the six actions *)
  Definition c_tail : HC := mkHC [] [] [] [] [mario._action] [] [] [] [].

  Lemma sma_ks : KS INT._set_mario_action.
  Proof.
    intros b fd Hs Hf X m z z' t m' vr Hz HQ H.
    rewrite (fun_mario _ _ dm_sma _ _ Hs Hf) in H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    bind_tac mario.f_set_mario_action Hb.
    rewrite sma_shape in Hx.
    destruct (int_of_in _ _ Hz) as (w & Hw & ->). clear Hz.
    set (le0 := PTree.set mario._actionArg (Vint z') (PTree.set mario._action (Vint (Int.repr w))
                  (PTree.set mario._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps mario.f_set_mario_action))))) in Hx.
    assert (Hm0 : le0 ! INT._m = Some (Vptr bm Ptrofs.zero)) by (unfold le0; le_simp; reflexivity).
    assert (Ha0 : le0 ! mario._action = Some (Vint (Int.repr w))) by (unfold le0; le_simp; reflexivity).
    assert (Ho0 : le0 ! INT._o = None \/ le0 ! INT._o = Some Vundef).
    { unfold le0. le_simp. cbn. auto. }
    (* the switch: nothing, or set_mario_action_cutscene, which returns its action *)
    assert (SW : forall t1 le1 m1 out1,
              exec_stmt function_entry2 ge empty_env le0 m
                (Sswitch (Ebinop Oand (Etempvar mario._action tuint) (Econst_int (Int.repr 448) tint) tuint) sma_sl)
                t1 le1 m1 out1 ->
              m1 = m /\ out1 = Out_normal /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero)
              /\ le1 ! mario._action = Some (Vint (Int.repr w))
              /\ (le1 ! INT._o = None \/ le1 ! INT._o = Some Vundef)).
    { intros t1 le1 m1 out1 Hsw. inv Hsw.
      match goal with Hev : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
        apply ev_binop in Hev as (v1 & v2 & E1 & E2 & E3) end.
      apply ev_temp in E1. rewrite Ha0 in E1. injection E1 as <-. apply ev_const in E2. subst v2.
      cbn in E3. injection E3 as <-.
      match goal with Ha : sem_switch_arg _ _ = Some _ |- _ => cbn in Ha; injection Ha as <- end.
      destruct (sma_grp w Hw) as [E | (E & Hw3)];
        match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rewrite E in Hx end.
      - rewrite sw_320 in *.
        match goal with Hx : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => apply skip_inv in Hx as (-> & -> & ->) end.
        auto 6.
      - rewrite sw_256 in *.
        match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence smc_arm Sskip) _ _ _ _ |- _ => rename Hx into Hc end.
        unfold smc_arm, sma_sl in Hc. cbn [mario.f_set_mario_action fn_body] in Hc.
        apply seq_inv in Hc as [(ta & lea & ma & tb & Ha & _) | (Ha & _)].
        { exfalso. apply seq_inv in Ha as [(? & ? & ? & ? & _ & Hbk) | (_ & Hn)];
            [ apply brk_inv in Hbk as (_ & _ & E'); discriminate E' | ].
          apply Hn. reflexivity. }
        apply seq_inv in Ha as [(ta & lea & ma & tb & Ha & Hbk) | (Ha & Hn)].
        2: { exfalso. apply seq_inv in Ha as [(? & ? & ? & ? & _ & Hst) | (Hc1 & Hn1)].
             - exact (Hn (set_normal _ _ _ _ _ _ _ _ Hst)).
             - apply call_inv in Hc1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E'). exact (Hn1 E'). }
        apply brk_inv in Hbk as (-> & -> & ->).
        apply seq_inv in Ha as [(tc & lec & mc & td & Hc1 & Hst) | (Hc1 & Hn)].
        2: { exfalso. apply call_inv in Hc1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E'). exact (Hn E'). }
        apply call_inv in Hc1 as (tya & tyr & cco & vf & vargs & fd' & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
        rewrite (fun_mario _ _ dm_smc _ _ Hsf Hff) in Hcall.
        destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
          as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E' & -> & E1 & C1 & E2 & C2 & E3 & C3).
        injection E' as <- <- <-. apply ev_temp in E1. apply ev_temp in E2. apply ev_temp in E3.
        change mario._m with INT._m in E1. rewrite Hm0 in E1. injection E1 as <-. rewrite Ha0 in E2. injection E2 as <-.
        unfold le0 in E3. rewrite PTree.gss in E3. injection E3 as <-.
        cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
        destruct (smc_ok _ _ _ _ _ _ (ltac:(rewrite (u_of_in w Hw); exact Hw3)) Hcall)
          as (-> & ->).
        apply set_inv in Hst as (v' & Ev & -> & -> & _). apply ev_temp in Ev. cbn [set_opttemp] in Ev.
        rewrite PTree.gss in Ev. injection Ev as <-.
        split; [ reflexivity | split; [ reflexivity | ] ].
        cbn [set_opttemp]. le_simp. split; [ exact Hm0 | split; [ reflexivity | ] ].
        first [ exact Ho0
              | (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); exact Ho0)
              | (unfold le0; le_simp; cbn; auto) ]. }
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hsw & Hx) | (Hsw & Hn)].
    2: { exfalso. destruct (SW _ _ _ _ Hsw) as (_ & E & _). exact (Hn E). }
    destruct (SW _ _ _ _ Hsw) as (-> & _ & Hm1 & Ha1 & Ho1).
    refine (proj1 (hw_walk c_tail 0 X (fun g Hg => match Hg with end) (fun g Hg => match Hg with end)
                     (fun g Hg => match Hg with end) (fun g Hg => match Hg with end)
                     _ _ _ _ _ _ _ _ Hx eq_refl ltac:(vm_compute; reflexivity) _ HQ)).
    split; [ exact Hm1 | split; [ intros v Hv; left; destruct Ho1 as [E | E]; congruence | ] ].
    split; [ intros y w0 [] | ]. split; [ intros y w0 [] | ]. split; [ intros y w0 [] | ].
    split; [ intros y w0 [] | ].
    intros y w0 Hy Hw0. destruct Hy as [<- | []]. rewrite Ha1 in Hw0. injection Hw0 as <-.
    intros a E. injection E as <-. rewrite (u_of_in w Hw).
    exact (sma_mpi w Hw).
  Qed.

  (* ---- the two handlers ---- *)
  Definition c_cannon : HC := mkHC [] [] [] [] [] [INT._mario_stop_riding_and_holding] [INT._set_mario_action] [] [].
  Lemma cannon_hcon : hcon INT.f_interact_cannon_base.
  Proof.
    intros m k ty t m' vr HI Hk Lty H.
    refine (hw_body c_cannon k (Mem.load Mint32 m bm 164) INT.f_interact_cannon_base eq_refl
              ltac:(vm_compute; reflexivity) _ _ _ _ m _ t m' vr H _ (conj HI eq_refl)).
    - intros g Hg. destruct Hg as [<- | []]. exact km_srh.
    - intros g Hg. destruct Hg as [<- | []]. exact sma_ks.
    - intros g [].
    - intros g [].
    - intros le1 Hb. bind_tac INT.f_interact_cannon_base Hb.
      apply pt_h; [ vm_compute; reflexivity | exact Hk ].
  Qed.

  Definition c_pole : HC := mkHC [INT._marioObj] [] [] [] []
                              [INT._mario_stop_riding_and_holding; INT._reset_mario_pitch] [INT._set_mario_action] [] [].
  Lemma pole_hcon : hcon INT.f_interact_pole.
  Proof.
    intros m k ty t m' vr HI Hk Lty H.
    refine (hw_body c_pole k (Mem.load Mint32 m bm 164) INT.f_interact_pole eq_refl
              ltac:(vm_compute; reflexivity) _ _ _ _ m _ t m' vr H _ (conj HI eq_refl)).
    - intros g Hg. destruct Hg as [<- | [<- | []]]; [ exact km_srh | exact km_rmp ].
    - intros g Hg. destruct Hg as [<- | []]. exact sma_ks.
    - intros g [].
    - intros g [].
    - intros le1 Hb. bind_tac INT.f_interact_pole Hb.
      apply pt_h; [ vm_compute; reflexivity | exact Hk ].
  Qed.

  (* ---- the global walk: callees whose stores land only in globals the call
     need not keep (any arguments); AudioBodies.lw_walk with QX carried ---- *)
  Lemma q_store_gany : forall X m ch g bg ofs v m', QX X m -> Genv.find_symbol ge g = Some bg ->
    ~ In g mpi_kept_a -> Mem.store ch m bg ofs v = Some m' -> QX X m'.
  Proof.
    intros X m ch g bg ofs v m' (HI & HX) Hs Hk0 S. destruct (kept_a _ Hk0) as (Hk & Hk').
    assert (Nb : bg <> bm).
    { intros ->. apply Hk. rewrite (sym_inj _ _ _ Hs Hbm). cbn [mpi_kept app In]. tauto. }
    split.
    - apply (inv_store m _ bg ofs _ _ HI S); [ | left; exact Nb ].
      intros j Hj. right. right. left. exists g. split; [ exact Hs | exact (conj Hk Hk') ].
    - rewrite <- HX. apply (Mem.load_store_other _ _ _ _ _ _ S). left. exact (not_eq_sym Nb).
  Qed.

  Lemma gw_store_sound : forall X lv rhs le m t le' m' out, gw_store_ok lv rhs = true ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m -> QX X m'.
  Proof.
    intros X lv rhs le m t le' m' out Hok Hx Hq.
    unfold gw_store_ok in Hok. destruct (SaveFileBody.groot_l lv) as [g |] eqn:Eg; [ | discriminate Hok ].
    apply andb_prop in Hok as [Hk Hb]. apply negb_true_iff, imem_nin in Hk.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    pose proof (SaveFileBody.groot_l_blk _ _ _ _ _ _ _ _ Eg Hl) as Hs.
    unfold byval in Hb. destruct (access_mode (typeof lv)) as [ch | | | ] eqn:Ea; try discriminate Hb.
    inv As.
    - match goal with St : Mem.storev _ _ _ _ = Some _ |- _ =>
        unfold Mem.storev in St; exact (q_store_gany X m _ g b _ _ m' Hq Hs Hk St) end.
    - congruence.
    - match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end.
      match goal with St : Mem.storev _ _ _ _ = Some _ |- _ =>
        unfold Mem.storev in St; exact (q_store_gany X m _ g b _ _ m' Hq Hs Hk St) end.
  Qed.

  Definition KGs (ids : list ident) : Prop := forall g, In g ids -> KG g.

  Lemma gw_call_sound : forall ids X, KGs ids ->
    forall o a al le m t le' m' out, gw_call_ok ids o a al = true ->
    exec_stmt function_entry2 ge empty_env le m (Scall o a al) t le' m' out -> QX X m -> QX X m'.
  Proof.
    intros ids X HK o a al le m t le' m' out Hok Hx Hq.
    unfold gw_call_ok in Hok. destruct a; try discriminate Hok. destruct t0; try discriminate Hok.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & _ & Evf & _ & Hff & _ & Hcall & _ & _).
    destruct (CollWalk.evf ge m le i _ vf Evf eq_refl) as (bf & Hsf & ->).
    exact (HK _ (imem_in _ _ Hok) bf fd Hsf Hff X m vargs t m' vres Hq Hcall).
  Qed.

  Lemma gw_body : forall ids f, fn_vars f = nil -> gw_chk ids f = true -> KGs ids ->
    forall X m vargs t m' vr, QX X m -> eval_funcall function_entry2 ge m (Internal f) vargs t m' vr -> QX X m'.
  Proof.
    intros ids f Hv Hc HK X m vargs t m' vr Hq H.
    refine (AudioBodies.lw_body_frame ge (QX X) f (fun _ => True) _ _ _ Hv Hc _ _ _
              m vargs t m' vr H (fun _ _ => I) Hq).
    - intros; exact I.
    - intros lv rhs le m1 t1 le' m1' out Hok _ Hx Hq1. exact (gw_store_sound X lv rhs le m1 t1 le' m1' out Hok Hx Hq1).
    - intros o a al le m1 t1 le' m1' out Hok _ Hx Hq1.
      exact (conj (gw_call_sound ids X HK o a al le m1 t1 le' m1' out Hok Hx Hq1) I).
  Qed.

  Lemma fun_tu : forall q id f, linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal f)) ->
    forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    fd = Internal f.
  Proof. intros q id f Hl Hdm. exact (ObjPhase.fun_of lp _ _ _ Hl Hdm). Qed.

  Ltac kg_tac lo dm f ids :=
    let b := fresh "b" in let fd := fresh "fd" in let Hs := fresh "Hs" in let Hf := fresh "Hf" in
    let X := fresh "X" in let m := fresh "m" in let va := fresh "va" in let t := fresh "t" in
    let m' := fresh "m'" in let vr := fresh "vr" in let HQ := fresh "HQ" in let H := fresh "H" in
    intros b fd Hs Hf X m va t m' vr HQ H;
    rewrite (fun_tu _ _ _ lo dm _ _ Hs Hf) in H;
    refine (gw_body ids f eq_refl ltac:(vm_compute; reflexivity) _ X m va t m' vr HQ H);
    let g := fresh "g" in let Hg := fresh "Hg" in
    intros g Hg; cbn [In] in Hg; repeat (destruct Hg as [<- | Hg]; [ assumption | ]); destruct Hg.

  (* audio: play_sound queues a request (sSoundRequests / sSoundRequestCount) *)
  Lemma kg_ps : KG audio_external._play_sound.
  Proof. kg_tac (linked12_LO_audio_external lp H12) dm_ps audio_external.f_play_sound (@nil ident). Qed.
  (* the RNG: gRandomSeed16 *)
  Lemma kg_ru16 : KG behavior_script._random_u16.
  Proof. kg_tac (linked12_LO_behavior_script lp H12) dm_ru16 behavior_script.f_random_u16 (@nil ident). Qed.
  Lemma kg_rf : KG behavior_script._random_float.
  Proof.
    pose proof kg_ru16.
    kg_tac (linked12_LO_behavior_script lp H12) dm_rf behavior_script.f_random_float [behavior_script._random_u16].
  Qed.
  (* the camera shake: gLakituState / sFOVState *)
  Lemma kg_cps : KG camera._set_camera_pitch_shake.
  Proof. kg_tac (linked12_LO_camera lp H12) dm_cps camera.f_set_camera_pitch_shake (@nil ident). Qed.
  Lemma kg_cys : KG camera._set_camera_yaw_shake.
  Proof. kg_tac (linked12_LO_camera lp H12) dm_cys camera.f_set_camera_yaw_shake (@nil ident). Qed.
  Lemma kg_crs : KG camera._set_camera_roll_shake.
  Proof. kg_tac (linked12_LO_camera lp H12) dm_crs camera.f_set_camera_roll_shake (@nil ident). Qed.
  Lemma kg_fov : KG camera._set_fov_shake.
  Proof. kg_tac (linked12_LO_camera lp H12) dm_fov camera.f_set_fov_shake (@nil ident). Qed.
  Lemma kg_csh : KG camera._set_camera_shake_from_hit.
  Proof.
    pose proof kg_cps. pose proof kg_cys. pose proof kg_crs. pose proof kg_fov. pose proof kg_rf.
    kg_tac (linked12_LO_camera lp H12) dm_csh camera.f_set_camera_shake_from_hit
      [camera._set_camera_pitch_shake; camera._set_camera_yaw_shake; camera._set_camera_roll_shake;
       camera._set_fov_shake; camera._random_float].
  Qed.
  (* the angle helpers and determine_interaction: no store at all *)
  Lemma kg_a2l : KG math_util._atan2_lookup.
  Proof. kg_tac (linked12_LO_math lp H12) dm_a2l math_util.f_atan2_lookup (@nil ident). Qed.
  Lemma kg_a2s : KG math_util._atan2s.
  Proof. pose proof kg_a2l. kg_tac (linked12_LO_math lp H12) dm_a2s math_util.f_atan2s [math_util._atan2_lookup]. Qed.
  Lemma kg_moa : KG INT._mario_obj_angle_to_object.
  Proof. pose proof kg_a2s. kg_tac (linked12_LO_int lp H12) dm_moa INT.f_mario_obj_angle_to_object [INT._atan2s]. Qed.
  Lemma kg_di : KG INT._determine_interaction.
  Proof.
    pose proof kg_moa.
    kg_tac (linked12_LO_int lp H12) dm_detint INT.f_determine_interaction [INT._mario_obj_angle_to_object].
  Qed.

  (* ---- attack_object: o->oInteractStatus, through o only ---- *)
  Definition ofact (k : Z) (le : temp_env) : Prop :=
    forall v, le ! INT._o = Some v -> v = Vundef \/ (own_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT))).

  Lemma ao_store_sound : forall k X lv rhs le m t le' m' out, ao_store_ok lv rhs = true -> ofact k le ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> QX X m -> QX X m'.
  Proof.
    intros k X lv rhs le m t le' m' out Hok P2 Hx Hq.
    unfold ao_store_ok in Hok.
    destruct (raw_shape lv) as [[[[x fu] ety] idx] |] eqn:Er; [ | discriminate Hok ].
    apply raw_shape_ok in Er as (-> & Hidx).
    apply andb_prop in Hok as [Hok Hr]. apply andb_prop in Hok as [Hok Hx0].
    apply andb_prop in Hok as [Hfu Hty]. apply Pos.eqb_eq in Hx0. subst x.
    assert (Hu : forall co, (genv_cenv ge) ! INT.__764 = Some co ->
                   union_field_offset ge fu (co_members co) = OK (0, Full)).
    { repeat rewrite orb_true_iff in Hfu.
      destruct Hfu as [[E | E] | E]; apply Pos.eqb_eq in E; subst fu;
        [ exact ufo_s | exact ufo_u | exact ufo_f ]. }
    assert (Hin : In ety [tint; tuint; tfloat]).
    { repeat rewrite orb_true_iff in Hty.
      destruct Hty as [[E | E] | E]; apply teq_ok in E; subst ety; cbn [In]; tauto. }
    assert (Ham : access_mode ety = By_value (if teq ety tfloat then Mfloat32 else Mint32)).
    { destruct Hin as [<- | [<- | [<- | []]]]; reflexivity. }
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    destruct (CollWalk.lv_rawk lp H12 m le INT._o fu ety idx b o bf Hu Hl) as (b0 & o0 & Hxv & -> & Hs).
    cbn [typeof] in As.
    apply (store_by_value ge ety _ _ _ _ _ _ _ Ham eq_refl) in As.
    set (ch := if teq ety tfloat then Mfloat32 else Mint32) in As.
    assert (Hch : size_chunk ch = 4) by (unfold ch; destruct (teq ety tfloat); reflexivity).
    destruct (P2 _ Hxv) as [E | (Hk & E)]; [ discriminate E | injection E as -> -> ].
    destruct (raw_k3 pb b k idx o m ety (proj1 (proj1 Hk)) Hidx Hin Hs) as (-> & Eo).
    rewrite Eo in As.
    apply Z.eqb_eq in Hr.
    apply (q_store_pool X m ch k (136 + 4 * idx) v m' Hq (or_intror Hk)); [ lia | unfold SLOT; lia | | exact As ].
    pose proof (coll_ne k (proj1 Hk)). intros j Hj. unfold slot_prot. rewrite Hch in Hj. lia.
  Qed.

  Lemma fa2 : forall (A B : Type) (R : A -> B -> Prop) a1 a2 vs, Forall2 R [a1; a2] vs ->
    exists v1 v2, vs = [v1; v2] /\ R a1 v1 /\ R a2 v2.
  Proof.
    intros A B R a1 a2 vs H. inversion H as [ | ? v1 ? l1 H1 H2 ]; subst.
    inversion H2 as [ | ? v2 ? l2 H3 H4 ]; subst. inversion H4; subst. eauto.
  Qed.
  Lemma fa3 : forall (A B : Type) (R : A -> B -> Prop) a1 a2 a3 vs, Forall2 R [a1; a2; a3] vs ->
    exists v1 v2 v3, vs = [v1; v2; v3] /\ R a1 v1 /\ R a2 v2 /\ R a3 v3.
  Proof.
    intros A B R a1 a2 a3 vs H. inversion H as [ | ? v1 ? l1 H1 H2 ]; subst.
    inversion H2 as [ | ? v2 ? l2 H3 H4 ]; subst.
    inversion H4 as [ | ? v3 ? l3 H5 H6 ]; subst. inversion H6; subst. eauto 7.
  Qed.

  Lemma ao_k : forall v, ak_val AO v ->
    exists k, v = Vundef \/ (own_at k /\ v = Vptr pb (Ptrofs.repr (k * SLOT))).
  Proof. intros v [-> | (k & Hk & ->)]; [ exists 0; left; reflexivity | exists k; right; auto ]. Qed.

  Lemma ka_atk : KA INT._attack_object.
  Proof.
    intros p Ep b fd Hs Hf X m vargs t m' vr Ha HQ H.
    vm_compute in Ep. injection Ep as <-.
    rewrite (fun_int _ _ dm_atk _ _ Hs Hf) in H.
    destruct (fa2 _ _ _ _ _ _ Ha) as (v1 & v2 & -> & H1 & _).
    destruct (ao_k _ H1) as (k & Hk).
    refine (AudioBodies.lw_body_frame ge (QX X) INT.f_attack_object (ofact k) ao_set_ok ao_store_ok
              (fun _ _ _ => false) eq_refl ltac:(vm_compute; reflexivity) _ _ _ m _ t m' vr H _ HQ).
    - intros x a le m1 v Hok P _ _ w Hw. unfold ao_set_ok in Hok. apply negb_true_iff, Pos.eqb_neq in Hok.
      rewrite PTree.gso in Hw by congruence. exact (P _ Hw).
    - intros lv rhs le m1 t1 le' m1' out Hok P Hx Hq1. exact (ao_store_sound k X lv rhs le m1 t1 le' m1' out Hok P Hx Hq1).
    - intros o a al le m1 t1 le' m1' out Hok. discriminate Hok.
    - intros le1 Hb. bind_tac INT.f_attack_object Hb. intros w Hw.
      rewrite PTree.gso in Hw by (apply Pos.eqb_neq; vm_compute; reflexivity).
      rewrite PTree.gss in Hw. injection Hw as <-. exact Hk.
  Qed.

  (* ---- the Mario-side pattern callees, by the handler walk ---- *)
  Definition c_msfv : HC := mkHC [] [] [] [] [] [] [] [] [].
  Lemma ka_msfv : KA INT._mario_set_forward_vel.
  Proof.
    intros p Ep b fd Hs Hf X m vargs t m' vr Ha HQ H.
    vm_compute in Ep. injection Ep as <-.
    rewrite (fun_mario _ _ dm_msfv _ _ Hs Hf) in H.
    destruct (fa2 _ _ _ _ _ _ Ha) as (v1 & v2 & -> & H1 & _). cbn [ak_val] in H1. subst v1.
    refine (hw_body c_msfv 0 X mario.f_mario_set_forward_vel eq_refl ltac:(vm_compute; reflexivity)
              _ _ _ _ m _ t m' vr H _ HQ); [ intros ? [] | intros ? [] | intros ? [] | intros ? [] | ].
    intros le1 Hb. bind_tac mario.f_mario_set_forward_vel Hb.
    apply pt_gen; [ le_simp; reflexivity | | intros y w Hy; cbn in Hy; destruct Hy ].
    intros w Hw. left. rewrite !PTree.gso in Hw by (apply Pos.eqb_neq; vm_compute; reflexivity).
    first [ exact (MtxfBody.create_undef_temps_get _ _ _ Hw) | rewrite PTree.gempty in Hw; discriminate Hw ].
  Qed.

  Definition c_bba : HC := mkHC [] [] [] [] [] [] [] [INT._mario_set_forward_vel]
                             [INT._set_camera_shake_from_hit; INT._play_sound].
  Lemma ka_bba : KA INT._bounce_back_from_attack.
  Proof.
    intros p Ep b fd Hs Hf X m vargs t m' vr Ha HQ H.
    vm_compute in Ep. injection Ep as <-.
    rewrite (fun_int _ _ dm_bba _ _ Hs Hf) in H.
    destruct (fa2 _ _ _ _ _ _ Ha) as (v1 & v2 & -> & H1 & _). cbn [ak_val] in H1. subst v1.
    refine (hw_body c_bba 0 X INT.f_bounce_back_from_attack eq_refl ltac:(vm_compute; reflexivity)
              _ _ _ _ m _ t m' vr H _ HQ); [ intros ? [] | intros ? [] | | | ].
    - intros g Hg. destruct Hg as [<- | []]. exact ka_msfv.
    - intros g Hg. destruct Hg as [<- | [<- | []]]; [ exact kg_csh | exact kg_ps ].
    - intros le1 Hb. bind_tac INT.f_bounce_back_from_attack Hb.
      apply pt_gen; [ le_simp; reflexivity | | intros y w Hy; cbn in Hy; destruct Hy ].
      intros w Hw. left. rewrite !PTree.gso in Hw by (apply Pos.eqb_neq; vm_compute; reflexivity).
      first [ exact (MtxfBody.create_undef_temps_get _ _ _ Hw) | rewrite PTree.gempty in Hw; discriminate Hw ].
  Qed.

  Definition c_boo : HC := mkHC [] [] [] [] [] [] [] [] [INT._play_sound].
  Lemma ka_boo : KA INT._bounce_off_object.
  Proof.
    intros p Ep b fd Hs Hf X m vargs t m' vr Ha HQ H.
    vm_compute in Ep. injection Ep as <-.
    rewrite (fun_int _ _ dm_boo _ _ Hs Hf) in H.
    destruct (fa3 _ _ _ _ _ _ _ Ha) as (v1 & v2 & v3 & -> & H1 & H2 & _). cbn [ak_val] in H1. subst v1.
    destruct (ao_k _ H2) as (k & Hk).
    refine (hw_body c_boo k X INT.f_bounce_off_object eq_refl ltac:(vm_compute; reflexivity)
              _ _ _ _ m _ t m' vr H _ HQ); [ intros ? [] | intros ? [] | intros ? [] | | ].
    - intros g Hg. destruct Hg as [<- | []]. exact kg_ps.
    - intros le1 Hb. bind_tac INT.f_bounce_off_object Hb.
      apply pt_gen; [ le_simp; reflexivity | | intros y w Hy; cbn in Hy; destruct Hy ].
      intros w Hw. rewrite PTree.gso in Hw by (apply Pos.eqb_neq; vm_compute; reflexivity).
      rewrite PTree.gss in Hw. injection Hw as <-. exact Hk.
  Qed.

  Definition c_hob : HC := mkHC [] [] [] [] [] [] [] [] [INT._set_camera_shake_from_hit].
  Lemma ka_hob : KA INT._hit_object_from_below.
  Proof.
    intros p Ep b fd Hs Hf X m vargs t m' vr Ha HQ H.
    vm_compute in Ep. injection Ep as <-.
    rewrite (fun_int _ _ dm_hob _ _ Hs Hf) in H.
    destruct (fa2 _ _ _ _ _ _ Ha) as (v1 & v2 & -> & H1 & H2). cbn [ak_val] in H1. subst v1.
    destruct (ao_k _ H2) as (k & Hk).
    refine (hw_body c_hob k X INT.f_hit_object_from_below eq_refl ltac:(vm_compute; reflexivity)
              _ _ _ _ m _ t m' vr H _ HQ); [ intros ? [] | intros ? [] | intros ? [] | | ].
    - intros g Hg. destruct Hg as [<- | []]. exact kg_csh.
    - intros le1 Hb. bind_tac INT.f_hit_object_from_below Hb.
      apply pt_gen; [ le_simp; reflexivity | | intros y w Hy; cbn in Hy; destruct Hy ].
      intros w Hw. rewrite PTree.gss in Hw. injection Hw as <-. exact Hk.
  Qed.

  (* ---- interact_breakable keeps the contract: PROVED ---- *)
  Definition c_brk : HC := mkHC [] [] [] [] [] [] []
    [INT._attack_object; INT._bounce_back_from_attack; INT._bounce_off_object; INT._hit_object_from_below]
    [INT._determine_interaction].
  Lemma breakable_hcon : hcon INT.f_interact_breakable.
  Proof.
    intros m k ty t m' vr HI Hk Lty H.
    refine (hw_body c_brk k (Mem.load Mint32 m bm 164) INT.f_interact_breakable eq_refl
              ltac:(vm_compute; reflexivity) _ _ _ _ m _ t m' vr H _ (conj HI eq_refl)).
    - intros g [].
    - intros g [].
    - intros g Hg. destruct Hg as [<- | [<- | [<- | [<- | []]]]];
        [ exact ka_atk | exact ka_bba | exact ka_boo | exact ka_hob ].
    - intros g Hg. destruct Hg as [<- | []]. exact kg_di.
    - intros le1 Hb. bind_tac INT.f_interact_breakable Hb.
      apply pt_h; [ vm_compute; reflexivity | exact Hk ].
  Qed.

  Hypothesis Hc_cap : hcon INT.f_interact_cap.
  Hypothesis Hc_text : hcon INT.f_interact_text.
  Hypothesis HB1 : (BX <? 0) = false.

  (* m->collidedObjInteractTypes names only types a collided object has *)
  Variable c0 : int.
  Hypothesis Hc0 : Mem.load Mint32 m0 bm 164 = Some (Vint c0).
  Hypothesis Hcit : forall j t, nth_error itab_init (2 * j) = Some (Init_int32 t) ->
    Int.and c0 t <> Int.zero ->
    exists k, coll_at k /\ Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t).

  Definition cit_ok (m : mem) : Prop :=
    exists c, Mem.load Mint32 m bm 164 = Some (Vint c) /\ Int.and c (Int.not c0) = Int.zero.

  Lemma cit_ok0 : cit_ok m0.
  Proof. exists c0. split; [ exact Hc0 | ]. rewrite Int.and_not_self. reflexivity. Qed.

  (* the live handler a WMotR type dispatches to keeps the contract *)
  Lemma live_call : forall m k t h hb fd t' m' vr,
    In (Int.unsigned t, h) live_h -> Genv.find_symbol ge h = Some hb ->
    Genv.find_funct ge (Vptr hb Ptrofs.zero) = Some fd ->
    Inv m -> own_at k -> Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint t) ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero; Vint t; Vptr pb (Ptrofs.repr (k * SLOT))] t' m' vr ->
    Inv m' /\ Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164.
  Proof.
    intros m k t h hb fd t' m' vr Hin Hs Hf HI Hk Lt Hx.
    unfold live_h in Hin. cbn [In] in Hin.
    destruct Hin as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as _ <-.
    - rewrite (fun_int _ _ dm_coin _ _ Hs Hf) in Hx. exact (coin_hcon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_cannon _ _ Hs Hf) in Hx. exact (cannon_hcon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_pole _ _ Hs Hf) in Hx. exact (pole_hcon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_breakable _ _ Hs Hf) in Hx. exact (breakable_hcon _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_cap _ _ Hs Hf) in Hx. exact (Hc_cap _ _ _ _ _ _ HI Hk Lt Hx).
    - rewrite (fun_int _ _ dm_text _ _ Hs Hf) in Hx. exact (Hc_text _ _ _ _ _ _ HI Hk Lt Hx).
  Qed.

  (* ---- mario_process_interactions' loop ---- *)
  Lemma ev_unop : forall le m op a ty v, eval_expr ge empty_env le m (Eunop op a ty) v ->
    exists v1, eval_expr ge empty_env le m a v1 /\ sem_unary_operation op v1 (typeof a) m = Some v.
  Proof. intros. inv H; [ eauto | match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end ]. Qed.

  Local Ltac get_le E x v H :=
    match type of E with eval_expr _ _ ?L _ _ _ => assert (H : L ! x = Some v) by (le_simp; assumption) end.

  Definition mpi_loop : statement :=
    match fn_body INT.f_mario_process_interactions with
    | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ l) _)) _)) => l
    | _ => Sskip
    end.
  Definition mi_body : statement := match mpi_loop with Sloop b _ => b | _ => Sskip end.
  Definition mi_incr : statement := match mpi_loop with Sloop _ c => c | _ => Sskip end.
  Lemma mpi_loop_shape : mpi_loop = Sloop mi_body mi_incr.
  Proof. reflexivity. Qed.

  Definition LIm (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero)
    /\ exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i <= 31.

  Lemma mi_iter : forall le m t le1 m1 out1, Inv m -> cit_ok m -> LIm le ->
    exec_stmt function_entry2 ge empty_env le m mi_body t le1 m1 out1 ->
    Inv m1 /\ cit_ok m1 /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero) /\
    ((out1 = Out_normal /\ exists i, le1 ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31)
     \/ out1 = Out_break).
  Proof.
    intros le m tr le1 m1 out1 HI HC (Hm & i & Hi & Hir) H.
    unfold mi_body, mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply seq_inv in H as [(t1 & le2 & m2 & t2 & Hg & H) | (Hg & Hn)].
    2: { apply if_inv in Hg as (vc & bc & _ & _ & Hg). destruct bc.
         - apply skip_inv in Hg as (_ & _ & E). exfalso; exact (Hn E).
         - apply brk_inv in Hg as (-> & -> & ->). auto. }
    apply if_inv in Hg as (vc & bc & Ec & Bc & Hg).
    destruct bc; [ | apply brk_inv in Hg as (_ & _ & E); discriminate E ].
    apply skip_inv in Hg as (-> & -> & _).
    apply ev_binop in Ec as (x1 & x2 & X1 & X2 & Xs). apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-.
    apply ev_n31 in X2. subst x2. cbn in Xs. injection Xs as <-.
    cbn in Bc. destruct (Int.lt i (Int.repr 31)) eqn:Elt; cbn in Bc; [ | discriminate Bc ].
    assert (Hi31 : Int.signed i < 31).
    { unfold Int.lt in Elt. rewrite (Int.signed_repr 31) in Elt by (cbn; lia).
      destruct (zlt _ _); [ lia | discriminate Elt ]. }
    (* interactType = sInteractionHandlers[i].interactType: a table type *)
    apply seq_inv in H as [(t3 & le3 & m3 & t4 & Ha & H) | (Ha & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Ha)) ].
    apply set_inv in Ha as (vt & Evt & -> & -> & _).
    destruct (ev_tab m le i INT._interactType tuint 0 vt fo_ity eq_refl Hi Evt) as (tb & Htb & Lt).
    rewrite u_tab in Lt by lia. rewrite Z.add_0_r in Lt.
    destruct (tab_type m tb i vt HI Htb ltac:(lia) Lt) as (t & -> & Nt).
    (* t'14 = m->collidedObjInteractTypes *)
    destruct HC as (c & Lc & Hsub).
    apply seq_inv in H as [(t5 & le5 & m5 & t6 & Hb & H) | (Hb & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hb)) ].
    apply set_inv in Hb as (v14 & Ev14 & -> & -> & _).
    get_le Ev14 INT._m (Vptr bm Ptrofs.zero) Hm3.
    pose proof (ev_mf m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v14 fo_cit eq_refl ltac:(lia) Hm3 Ev14) as L14.
    rewrite Lc in L14. injection L14 as <-.
    apply if_inv in H as (vc2 & bc2 & Ec2 & Bc2 & H).
    apply ev_binop in Ec2 as (y1 & y2 & Y1 & Y2 & Ys). apply ev_temp in Y1. apply ev_temp in Y2.
    getnorm Y1. injection Y1 as <-. getnorm Y2. injection Y2 as <-.
    cbn in Ys. injection Ys as <-.
    assert (HCm : cit_ok m) by (exists c; split; assumption).
    destruct bc2.
    2: { apply skip_inv in H as (-> & -> & ->). split; [ exact HI | split; [ exact HCm | ] ].
         split; [ le_simp; exact Hm | left ].
         split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ]. }
    assert (Hct : Int.and c t <> Int.zero).
    { intros E. rewrite E in Bc2. cbn in Bc2. discriminate Bc2. }
    (* object = mario_get_collided_object(m, interactType) *)
    apply seq_inv in H as [(t7 & le7 & m7 & t8 & Hc & H) | (Hc & Hn)].
    2: { exfalso. apply seq_inv in Hc as [(? & ? & ? & ? & Hc1 & Hc2) | (Hc1 & Hn1)].
         - exact (Hn (set_normal _ _ _ _ _ _ _ _ Hc2)).
         - apply call_inv in Hc1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
           exact (Hn1 E). }
    apply seq_inv in Hc as [(t9 & le9 & m9 & t10 & Hcall & Hso) | (Hcall & Hn)].
    2: { exfalso. apply call_inv in Hcall as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E).
         exact (Hn E). }
    apply call_inv in Hcall as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (fun_int _ _ dm_mgco _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & E2 & C2).
    injection E as <- <-. apply ev_temp in E1. apply ev_temp in E2.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-.
    cbn in C1, C2. injection C1 as <-. injection C2 as <-.
    destruct (mgco_ok m t _ _ _ HI Hcall) as (-> & [(-> & Hnh) | (k & Hk & -> & Lk)]).
    { (* NULL: c's bit names a collided object of type t, so the search finds one *)
      exfalso.
      destruct (Hcit _ _ Nt (sub_bits _ _ _ Hsub Hct)) as (k & Hk & Lk0).
      apply (Hnh k Hk).
      apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lk0 ].
      intros j Hj. right. left. split; [ exact Hk | cbv [size_chunk] in Hj; lia ]. }
    apply set_inv in Hso as (vo & Evo & -> & -> & _). apply ev_temp in Evo. getnorm Evo. injection Evo as <-.
    (* m->collidedObjInteractTypes &= ~interactType *)
    apply seq_inv in H as [(t11 & le11 & m11 & t12 & Hd & H) | (Hd & Hn)].
    2: { exfalso. apply seq_inv in Hd as [(? & ? & ? & ? & Hd1 & Hd2) | (Hd1 & Hn1)].
         - apply assign_inv in Hd2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (set_normal _ _ _ _ _ _ _ _ Hd1)). }
    apply seq_inv in Hd as [(t13 & le13 & m13 & t14 & Hd1 & Hd2) | (Hd1 & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hd1)) ].
    apply set_inv in Hd1 as (v17 & Ev17 & -> & -> & _).
    get_le Ev17 INT._m (Vptr bm Ptrofs.zero) Hm7.
    pose proof (ev_mf m _ INT._m INT._collidedObjInteractTypes tuint Mint32 164 v17 fo_cit eq_refl ltac:(lia) Hm7 Ev17) as L17.
    rewrite Lc in L17. injection L17 as <-.
    apply assign_inv in Hd2 as (b2 & o2 & bf2 & w & v & Hl & Ea & Ca & As & -> & _).
    destruct (lv_fld ge empty_env m _ INT._m INT._MarioState INT._collidedObjInteractTypes tuint b2 o2 bf2 164 fo_cit Hl)
      as (o0 & Hm' & -> & ->).
    getnorm Hm'. rewrite Hm in Hm'. injection Hm' as <- <-.
    apply (store_by_value ge tuint _ _ _ _ _ _ Mint32) in As; [ | reflexivity | reflexivity ].
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    apply ev_binop in Ea as (z1 & z2 & Z1 & Z2 & Zs). apply ev_temp in Z1. getnorm Z1. injection Z1 as <-.
    apply ev_unop in Z2 as (z3 & Z3 & Zu). apply ev_temp in Z3. getnorm Z3. injection Z3 as <-.
    cbn in Zu. injection Zu as <-. cbn in Zs. injection Zs as <-. cbn in Ca. injection Ca as <-.
    rename m11 into m'.
    assert (HI2 : Inv m').
    { apply (inv_store m Mint32 bm 164 _ m' HI As); [ | right; cbn [size_chunk]; lia ].
      intros j Hj. left. split; [ reflexivity | unfold bm_prot; cbv [size_chunk] in Hj; lia ]. }
    assert (HC2 : cit_ok m').
    { exists (Int.and c (Int.not t)). split; [ | exact (sub_clear _ _ _ Hsub) ].
      rewrite (Mem.load_store_same _ _ _ _ _ _ As). reflexivity. }
    assert (Lk' : Mem.load Mint32 m' pb (k * SLOT + 304) = Some (Vint t)).
    { rewrite (Mem.load_store_other _ _ _ _ _ _ As); [ exact Lk | left; exact (not_eq_sym bm_pb) ]. }
    (* t'15 = object->oInteractStatus; the handler runs unless INTERACTED *)
    apply seq_inv in H as [(t15 & le15 & m15 & t16 & He & H) | (He & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ He)) ].
    apply set_inv in He as (v15 & _ & -> & -> & _).
    apply if_inv in H as (vc3 & bc3 & _ & _ & H).
    destruct bc3.
    2: { apply skip_inv in H as (-> & -> & ->). split; [ exact HI2 | split; [ exact HC2 | ] ].
         split; [ le_simp; exact Hm | left ].
         split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ]. }
    apply seq_inv in H as [(t17 & le17 & m17 & t18 & Hf & H) | (Hf & Hn)].
    2: { exfalso. apply seq_inv in Hf as [(? & ? & ? & ? & Hf1 & Hf2) | (Hf1 & Hn1)].
         - apply call_inv in Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
         - exact (Hn1 (set_normal _ _ _ _ _ _ _ _ Hf1)). }
    apply seq_inv in Hf as [(t19 & le19 & m19 & t20 & Hf1 & Hf2) | (Hf1 & Hn)];
      [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ Hf1)) ].
    apply set_inv in Hf1 as (vh & Evh & -> & -> & _).
    get_le Evh INT._i (Vint i) Hi'.
    destruct (ev_tab m' _ i INT._handler
                (tptr (Tfunction ((tptr (Tstruct INT._MarioState noattr)) :: tuint ::
                                  (tptr (Tstruct INT._Object noattr)) :: nil) tuint cc_default))
                4 vh fo_hnd eq_refl Hi' Evh) as (tb' & Htb' & Lh).
    rewrite Htb in Htb'. injection Htb' as <-.
    rewrite u_tab in Lh by lia.
    destruct (tab_hnd m' tb i vh HI2 Htb ltac:(lia) Lh) as (h & o & hb & Nh & Hhb & ->).
    (* the handler is a live one *)
    destruct (Htypes k Hk) as (ty & Lty & Hwm).
    assert (Lty' : Mem.load Mint32 m pb (k * SLOT + 304) = Some (Vint ty)).
    { apply (inv_slot m Mint32 k 304 _ HI ltac:(lia) ltac:(cbv [size_chunk]; unfold SLOT; lia)); [ | exact Lty ].
      intros j Hj. right. left. split; [ exact Hk | cbv [size_chunk] in Hj; lia ]. }
    rewrite Lk in Lty'. injection Lty' as <-.
    destruct (pair_live _ _ _ _ Nt Nh Hwm) as (Hlive & ->).
    apply call_inv in Hf2 as (tya' & tyr' & cc' & vf' & vargs' & fd' & vres' & Hcf' & Evf' & Eal' & Hff' & _ & Hcall' & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf'. injection Hcf' as <- <- <-.
    apply ev_temp in Evf'. rewrite PTree.gss in Evf'. injection Evf' as <-.
    destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal')
      as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. apply ev_temp in E2. apply ev_temp in E3.
    getnorm E1. rewrite Hm in E1. injection E1 as <-. getnorm E2. injection E2 as <-. getnorm E3. injection E3 as <-.
    cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
    destruct (live_call m' k t h hb fd' _ _ _ Hlive Hhb Hff' HI2 (own0 _ HB1 Hk) Lk' Hcall') as (HI3 & Hcit3).
    assert (HC3 : cit_ok m17) by (destruct HC2 as (c' & Lc' & Hs'); exists c'; split; [ rewrite Hcit3; exact Lc' | exact Hs' ]).
    apply if_inv in H as (vc4 & bc4 & _ & _ & H). destruct bc4.
    - apply brk_inv in H as (-> & -> & ->). split; [ exact HI3 | split; [ exact HC3 | ] ].
      split; [ le_simp; exact Hm | right; reflexivity ].
    - apply skip_inv in H as (-> & -> & ->). split; [ exact HI3 | split; [ exact HC3 | ] ].
      split; [ le_simp; exact Hm | left ].
      split; [ reflexivity | exists i; split; [ le_simp; exact Hi | lia ] ].
  Qed.

  Lemma mi_incr_ok : forall le m t le' m' out, le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    (exists i, le ! INT._i = Some (Vint i) /\ 0 <= Int.signed i < 31) ->
    exec_stmt function_entry2 ge empty_env le m mi_incr t le' m' out ->
    m' = m /\ out = Out_normal /\ LIm le'.
  Proof.
    intros le m t le' m' out Hm (i & Hi & Hr) H.
    unfold mi_incr, mpi_loop in H. cbn [INT.f_mario_process_interactions fn_body] in H.
    apply set_inv in H as (v & Ev & -> & -> & ->).
    apply ev_binop in Ev as (x1 & x2 & X1 & X2 & Xs).
    apply ev_temp in X1. rewrite Hi in X1. injection X1 as <-. apply ev_const in X2. subst x2.
    cbn in Xs. injection Xs as <-.
    split; [ reflexivity | split; [ reflexivity | ] ].
    split; [ le_simp; exact Hm | ].
    exists (Int.add i (Int.repr 1)). split; [ apply PTree.gss | ].
    rewrite Int.add_signed. rewrite (Int.signed_repr 1) by (cbn; lia).
    rewrite Int.signed_repr by (cbn; lia). lia.
  Qed.

  Lemma mi_loop : forall le m t le' m' out, Inv m -> cit_ok m -> LIm le ->
    exec_stmt function_entry2 ge empty_env le m (Sloop mi_body mi_incr) t le' m' out ->
    Inv m' /\ cit_ok m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out = Out_normal.
  Proof.
    intros le m t le' m' out HI HC HL H.
    remember (Sloop mi_body mi_incr) as S eqn:ES.
    remember empty_env as e eqn:Ee.
    revert HI HC HL. induction H; intros HI HC HL; try discriminate ES; injection ES as E1 E2; subst.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_body _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        destruct (mi_iter _ _ _ _ _ _ HI HC HL Hb) as (HI1 & HC1 & Hm1 & [(-> & _) | ->]); inv Ho end.
      auto.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_incr _ _ _ _, Ho : out_break_or_return _ _ |- _ =>
        unfold mi_incr, mpi_loop in Hb; cbn [INT.f_mario_process_interactions fn_body] in Hb;
        apply set_inv in Hb as (_ & _ & _ & _ & ->); inv Ho end.
    - match goal with Hb : exec_stmt _ _ _ _ _ mi_body _ _ _ _, Hnc : out_normal_or_continue _,
                      Hc : exec_stmt _ _ _ _ _ mi_incr _ _ _ _ |- _ =>
        destruct (mi_iter _ _ _ _ _ _ HI HC HL Hb) as (HI1 & HC1 & Hm1 & [(_ & Hi1) | ->]); [ | inv Hnc ];
        destruct (mi_incr_ok _ _ _ _ _ _ Hm1 Hi1 Hc) as (-> & _ & HL2)
      end.
      eapply IHexec_stmt3; eauto.
  Qed.

  Lemma cit_keep : forall m m', cit_ok m -> Mem.load Mint32 m' bm 164 = Mem.load Mint32 m bm 164 -> cit_ok m'.
  Proof. intros m m' (c & L & Hs) E. exists c. rewrite E. auto. Qed.

  Hypothesis Hckpw : forall m t m' vr, Inv m ->
    eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv m'.

  (* THE LEMMA *)
  Theorem mpi_foot : forall t m' vr,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv m'.
  Proof.
    intros t m' vr H.
    destruct (fentry_r _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & _).
    cbn [fn_params INT.f_mario_process_interactions bind_parameter_temps] in Hb. injection Hb as <-.
    cbn [INT.f_mario_process_interactions fn_body] in Hx.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Hm0 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by apply PTree.gss; generalize dependent L end.
    intros le0 Hx Hm0.
    (* sDelayInvincTimer = 0; sInvulnerable = ... *)
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & Hx) | (H1 & Hn)].
    2: { exfalso. assert (S1 : SS (Sassign (Evar INT._sDelayInvincTimer tuchar) (Econst_int (Int.repr 0) tint))) by ssp.
         destruct (simp_ok _ _ _ _ _ _ _ H1 S1 Inv_refl Hm0) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H1 ltac:(ssp) Inv_refl Hm0) as (HI1 & Hm1 & _ & L1 & _).
    apply seq_inv in Hx as [(t3 & le3 & m3 & t4 & H2 & Hx) | (H2 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ H2 ltac:(ssp) HI1 Hm1) as (HI2 & Hm2 & _ & L2 & _).
    assert (HC2 : cit_ok m3) by (apply (cit_keep m0); [ exact cit_ok0 | rewrite L2, L1; reflexivity ]).
    (* the loop, guarded *)
    assert (P3 : forall t5 le5 m5 out5, exec_stmt function_entry2 ge empty_env le3 m3
                   (match fn_body INT.f_mario_process_interactions with
                    | Ssequence _ (Ssequence _ (Ssequence p _)) => p | _ => Sskip end) t5 le5 m5 out5 ->
                   Inv m5 /\ le5 ! INT._m = Some (Vptr bm Ptrofs.zero) /\ out5 = Out_normal).
    { intros t5 le5 m5 out5 H3. cbn [INT.f_mario_process_interactions fn_body] in H3.
      apply seq_inv in H3 as [(t7 & le7 & m7 & t8 & A3 & IF) | (A3 & Hn)].
      2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ A3 ltac:(ssp) HI2 Hm2) as (_ & _ & E & _). exact (Hn E). }
      destruct (simp_ok _ _ _ _ _ _ _ A3 ltac:(ssp) HI2 Hm2) as (HI7 & Hm7 & _ & L7 & _).
      apply if_inv in IF as (vc & bc & _ & _ & IF). destruct bc.
      - apply seq_inv in IF as [(t9 & le9 & m9 & t10 & S0 & Lp) | (S0 & Hn)];
          [ | exfalso; exact (Hn (set_normal _ _ _ _ _ _ _ _ S0)) ].
        apply set_inv in S0 as (v0 & Ev0 & -> & -> & _). apply ev_const in Ev0. subst v0.
        assert (HL : LIm (PTree.set INT._i (Vint (Int.repr 0)) le7)).
        { split; [ le_simp; exact Hm7 | exists (Int.repr 0); split; [ apply PTree.gss | ] ].
          change (Int.signed (Int.repr 0)) with 0. lia. }
        destruct (mi_loop _ _ _ _ _ _ HI7 (cit_keep _ _ HC2 L7) HL Lp) as (HI9 & _ & Hm9 & ->). auto.
      - apply skip_inv in IF as (-> & -> & ->). auto. }
    apply seq_inv in Hx as [(t5 & le5 & m5 & t6 & H3 & Hx) | (H3 & Hn)].
    2: { exfalso. destruct (P3 _ _ _ _ H3) as (_ & _ & E). exact (Hn E). }
    destruct (P3 _ _ _ _ H3) as (HI5 & Hm5 & _).
    (* the invincibility timer *)
    apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & Q1 & Hx) | (Q1 & Hn)].
    2: { exfalso. destruct (simp_ok _ _ _ _ _ _ _ Q1 ltac:(ssp) HI5 Hm5) as (_ & _ & E & _). exact (Hn E). }
    destruct (simp_ok _ _ _ _ _ _ _ Q1 ltac:(ssp) HI5 Hm5) as (HI9 & Hm9 & _ & _).
    (* check_kick_or_punch_wall(m) *)
    apply seq_inv in Hx as [(t11 & le11 & m11 & t12 & Q2 & Hx) | (Q2 & Hn)].
    2: { exfalso. apply call_inv in Q2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E). }
    apply call_inv in Q2 as (tya & tyr & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn [set_opttemp] in *. cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge _ _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (fun_int _ _ dm_ckpw _ _ Hsf Hff) in Hcall.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite Hm9 in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
    pose proof (Hckpw _ _ _ _ HI9 Hcall) as HI11.
    (* flags, door text, teleport flag *)
    destruct (simp_ok _ _ _ _ _ _ _ Hx ltac:(ssp) HI11 Hm9) as (HI & _). exact HI.
  Qed.

  (* ---- what the footprint says ---- *)
  (* a slot neither Mario's nor collided is unchanged, byte for byte: in
     particular its oInteractStatus (308) gets no INTERACTED bit *)
  Corollary mpi_other_slot : forall t m' vr k ch d v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    k <> km -> ~ coll_at k -> 0 <= d -> d + size_chunk ch <= SLOT ->
    Mem.load ch m0 pb (k * SLOT + d) = Some v -> Mem.load ch m' pb (k * SLOT + d) = Some v.
  Proof.
    intros t m' vr k ch d v H Nk Nc Hd Hs L.
    apply (inv_load m' _ _ _ _ (mpi_foot _ _ _ H) Plt_pb); [ | exact L ].
    intros i Hi. replace i with (k * SLOT + (i - k * SLOT)) by lia.
    apply nfp_other; [ lia | exact Nk | exact Nc ].
  Qed.

  (* no slot changes its script cells: nothing is spawned or re-behaviored *)
  Corollary mpi_script : forall t m' vr k d v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    (d = 460 \/ d = 524) ->
    Mem.load Mint32 m0 pb (k * SLOT + d) = Some v -> Mem.load Mint32 m' pb (k * SLOT + d) = Some v.
  Proof.
    intros t m' vr k d v H Hd L.
    apply (inv_slot m' Mint32 k d _ (mpi_foot _ _ _ H)); [ lia | cbv [size_chunk]; unfold SLOT; lia | | exact L ].
    intros j Hj. cbv [size_chunk] in Hj. right. right. lia.
  Qed.

  (* the kept globals other than the pool and Mario's state are unchanged *)
  Corollary mpi_kept_glob : forall t m' vr id b ch ofs v,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    In id mpi_kept -> Genv.find_symbol ge id = Some b -> b <> bm -> b <> pb ->
    Mem.load ch m0 b ofs = Some v -> Mem.load ch m' b ofs = Some v.
  Proof.
    intros t m' vr id b ch ofs v H Hin Hs N1 N2 L.
    apply (inv_load m' _ _ _ _ (mpi_foot _ _ _ H) (sym_valid _ _ Hs)); [ | exact L ].
    intros i _. exact (nfp_kept _ _ _ Hin Hs N1 N2).
  Qed.

  (* Mario's action: the one he had, or one the live handlers set (no star dance) *)
  Corollary mpi_action : forall t m' vr a,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    Mem.load Mint32 m' bm 12 = Some (Vint a) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint a) \/ In (Int.unsigned a) R_noA_list.
  Proof.
    intros t m' vr a H L. destruct (proj1 (proj1 (proj2 (mpi_foot _ _ _ H))) a L) as [E | E]; [ left; exact E | ].
    right. exact (mpi_acts_noA _ E).
  Qed.

  (* C15: no handler writes a slot's oPosY / hitboxDownOffset / hitboxHeight,
     so a collided pole that was a LOW pole (coll_pole_ok) still is one *)
  Corollary mpi_coll_pole : forall t m' vr k,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    coll_pole_ok m0 pb (k * SLOT) -> coll_pole_ok m' pb (k * SLOT).
  Proof. intros t m' vr k H. exact (inv_coll_pole m' k (mpi_foot _ _ _ H)). Qed.
End IF.

(* one handler's footprint (BX = -1 - k) is inside the handlers' (BX = 0) *)
Lemma inv_wide : forall lp bm pb km m0 KX BX m, BX <= 0 -> Inv lp bm pb km m0 KX BX m -> Inv lp bm pb km m0 KX 0 m.
Proof.
  intros lp bm pb km m0 KX BX m B (U & A & P). split; [ | exact (conj A P) ].
  apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z N _ F. apply N.
  destruct F as [(E & F) | [(E & k & S & R & F) | F]]; [ left | right; left | right; right; exact F ].
  - split; [ exact E | ]. intros X. apply F. unfold bm_prot in *. lia.
  - split; [ exact E | ]. exists k. split; [ | split; [ exact R | ] ].
    + destruct S as [S | (S & _)]; [ left; exact S | right; split; [ exact S | intros X; lia ] ].
    + intros X. apply F. unfold slot_prot in *. destruct X as [X | [X | [X | [X | [X | [X | [X | [X | [X | [X | [X | X]]]]]]]]]]]; try tauto; lia.
Qed.

(* ====================================================================== *)
(* 4. THE WORLD AT THE CALL, FROM THE INVARIANTS (2026-11-29).             *)
(* mpi_foot's world-at-call hypotheses Hnb, Hitab, Hncoll, Htypes, Hheld, *)
(* Hridden, Hact0, Hlvl follow from the frame's own invariants: MWF_real   *)
(* (R0-nextbound, R9) and FrameSplit.fworld's conjuncts action_sat R_noA,  *)
(* wmotr_world, lvl_w -- once Mario's object is slot km of the pool (Hmo). *)
(* Still assumed: Hmo / Hcl (slot alignment of marioObj and the collided   *)
(* list: an object-world fact, ffw gives only pool membership), Hc0 (the   *)
(* types word holds an int) and Hcit (each set bit names a collided object *)
(* of that type: what the real detect_object_collisions establishes; the   *)
(* object-world clause that would carry it is "bit t of collidedObjInter-  *)
(* actTypes set -> some collided slot has oInteractType = t").             *)
(* ====================================================================== *)

Section IFW.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables bm pb bc : block.
  Variable oc0 : ptrofs.
  Variable SafeB : block -> Prop.
  Variable km : Z.
  Variable m0 : mem.

  Hypothesis Hbm : Genv.find_symbol ge LU._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge OLP._gObjectPool = Some pb.
  Hypothesis Hkm : 0 <= km < NSL.
  Hypothesis Hmo : Mem.load Mint32 m0 bm 136 = Some (Vptr pb (Ptrofs.repr (km * SLOT))).
  Hypothesis Hcl : forall i v, 0 <= i < 4 ->
    Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some v ->
    v = Vint Int.zero \/ exists k, 0 <= k < NSL /\ k <> km /\ v = Vptr pb (Ptrofs.repr (k * SLOT)).

  (* the invariants *)
  Hypothesis HM : MWF_real lp bm bc oc0 SafeB m0.
  Hypothesis Hact : ActionValueFrame.action_sat R_noA m0 bm.
  Hypothesis Hww : wmotr_world bm m0.
  Hypothesis Hlv : FfWorld.lvl_w ge m0.

  Lemma w_nb : Ple (Genv.genv_next ge) (Mem.nextblock m0).
  Proof. destruct HM as ((_ & _ & _ & _ & _ & _ & _ & N) & _). exact N. Qed.

  Lemma w_itab : forall tb ofs v,
    Genv.find_symbol ge INT._sInteractionHandlers = Some tb ->
    Mem.load Mint32 m0 tb ofs = Some v -> itab_val ge ofs v.
  Proof.
    intros tb ofs v Hs L. destruct HM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R9 & _).
    exact (R9 _ _ _ Hs L).
  Qed.

  Lemma w_held : Mem.load Mint32 m0 bm 124 = Some Vnullptr.
  Proof. destruct Hww as (_ & _ & _ & H & _). exact H. Qed.
  Lemma w_ridden : Mem.load Mint32 m0 bm 132 = Some Vnullptr.
  Proof. destruct Hww as (_ & _ & _ & _ & H & _). exact H. Qed.

  Lemma u_slot : forall k, 0 <= k < NSL -> Ptrofs.unsigned (Ptrofs.repr (k * SLOT)) = k * SLOT.
  Proof. intros k Hk. apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu. unfold NSL, SLOT in *. lia. Qed.

  (* wmotr_objects, at Mario's slot *)
  Lemma w_objs : exists n, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
    /\ 0 <= Int.signed n <= 4
    /\ forall i v, 0 <= i < Int.signed n ->
         Mem.load Mint32 m0 pb (km * SLOT + 120 + 4 * i) = Some v -> coll_obj_ok m0 v.
  Proof.
    destruct Hww as (_ & _ & _ & _ & _ & _ & (mb & mo & s & n & L & _ & _ & Ln & Hn & Hc)).
    unfold MARIOOBJ_OFF in L. rewrite Hmo in L. injection L as <- <-.
    rewrite (u_slot km Hkm) in Ln, Hc. exists n. split; [ exact Ln | split; [ exact Hn | ] ].
    intros i v Hi Lv. apply (Hc i v Hi). exact Lv.
  Qed.

  Lemma w_ncoll : exists n, Mem.load Mint16signed m0 pb (km * SLOT + 118) = Some (Vint n)
                            /\ 0 <= Int.signed n <= 4.
  Proof. destruct w_objs as (n & Ln & Hn & _). exists n. auto. Qed.

  Lemma w_types : forall k, coll_at pb km m0 k ->
    exists t, Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t)
      /\ In (Int.unsigned t) wmotr_interact_types.
  Proof.
    intros k (Hk & n & i & Ln & Hi & Hi4 & Lk).
    destruct w_objs as (n' & Ln' & _ & Hc).
    rewrite Ln in Ln'. injection Ln' as <-.
    destruct (Hc i _ Hi Lk) as (b & o & t & E & Lt & Ht & _). injection E as <- <-.
    rewrite (u_slot k Hk) in Lt. exists t. split; [ exact Lt | exact Ht ].
  Qed.

  Hypothesis Hc_cap : hcon lp bm pb km m0 [] 0 INT.f_interact_cap.
  Hypothesis Hc_text : hcon lp bm pb km m0 [] 0 INT.f_interact_text.
  Variable c0 : int.
  Hypothesis Hc0 : Mem.load Mint32 m0 bm 164 = Some (Vint c0).
  Hypothesis Hcit : forall j t, nth_error itab_init (2 * j) = Some (Init_int32 t) ->
    Int.and c0 t <> Int.zero ->
    exists k, coll_at pb km m0 k /\ Mem.load Mint32 m0 pb (k * SLOT + 304) = Some (Vint t).
  Hypothesis Hckpw : forall m t m' vr, Inv lp bm pb km m0 [] 0 m ->
    eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv lp bm pb km m0 [] 0 m'.

  (* THE LEMMA, at the frame's world *)
  Theorem mpi_foot_w : forall t m' vr,
    eval_funcall function_entry2 ge m0 (Internal INT.f_mario_process_interactions) [Vptr bm Ptrofs.zero] t m' vr ->
    Inv lp bm pb km m0 [] 0 m'.
  Proof.
    exact (mpi_foot lp H12 bm pb km m0 [] 0 Hbm Hpb Hkm w_nb Hmo Hcl (incl_nil_l _) w_types w_itab w_ncoll Hlv
             eq_refl w_held w_ridden Hact Hc_cap Hc_text eq_refl c0 Hc0 Hcit Hckpw).
  Qed.
End IFW.
