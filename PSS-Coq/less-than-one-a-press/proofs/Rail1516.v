(** The 1516 intermediate contact. Distinguish a spent landing from a
    fresh rebound, then follow the vertical reset and action stores into
    the next landing decision. The intervening code must preserve the
    indicated fields. No reachability or collision outcome is assumed
    to follow from the existence of the fragments. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Errors Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving
 us_mario_actions_moving jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Mesh RailGate GroundSource FreshSlide
 RailFirst RailRepeat.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module Rail1516.
Import jp_mario.
Module R := RailRepeat.
Module F := RailFirst.
Definition airborne := Int.repr 50333838.
Definition clear_vy angle := match FreshSlide.drop 14 (fn_body angle) with
 | Ssequence s _ => s | _ => Sskip end.
Definition zero := Sassign F.vel (Econst_single (word 0) tfloat).
Definition suffix setter := FreshSlide.drop 4 (fn_body setter).
Definition start := Ssequence
 (Sassign (R.field _action tuint) (Etempvar _action tuint))
 (Ssequence (Sassign (R.field _actionArg tuint) (Etempvar _actionArg tuint))
   FreshSlide.reset).

Lemma erase angle ge l m b :
 clear_vy angle = zero -> F.mario_layout ge ->
 l ! _m = Some (Vptr b Ptrofs.zero) -> Mem.valid_access m Mfloat32 b 76 Writable ->
 exists n, exec_stmt function_entry2 ge empty_env l m (clear_vy angle) E0 l n Out_normal /\
   Mem.load Mfloat32 n b 76 = Some (Vsingle (word 0)).
Proof.
 intros E L P V. destruct (Mem.valid_access_store _ _ _ _ (Vsingle (word 0)) V) as [n W].
 exists n. split; [|exact (Mem.load_store_same _ _ _ _ _ _ W)].
 rewrite E. eapply exec_Sassign with (loc:=b) (bf:=Full) (ofs:=Ptrofs.repr 76)
   (v2:=Vsingle (word 0)) (v:=Vsingle (word 0)).
 - exact (F.velocity ge l m b L P).
 - constructor.
 - reflexivity.
 - eapply assign_loc_value with (chunk:=Mfloat32);[reflexivity|exact W].
Qed.

Definition layout (ge:genv) := exists co,
 (ge:composite_env) ! _MarioState = Some co /\
 field_offset ge _action (co_members co) = OK (12,Full) /\
 field_offset ge _actionArg (co_members co) = OK (28,Full) /\
 field_offset ge _actionState (co_members co) = OK (24,Full) /\
 field_offset ge _actionTimer (co_members co) = OK (26,Full).
Definition writable m b :=
 Mem.valid_access m Mint32 b 12 Writable /\
 Mem.valid_access m Mint32 b 28 Writable /\
 Mem.valid_access m Mint16unsigned b 24 Writable /\
 Mem.valid_access m Mint16unsigned b 26 Writable.
Definition ready m n b :=
 Mem.load Mint32 n b 12 = Some (Vint airborne) /\
 Mem.load Mint32 n b 28 = Some (Vint Int.zero) /\
 Mem.load Mint16unsigned n b 24 = Some (Vint Int.zero) /\
 Mem.load Mint16unsigned n b 26 = Some (Vint Int.zero) /\
 Mem.load Mfloat32 n b 76 = Some (Vsingle (word 0)) /\
 Mem.load Mfloat32 n b 72 = Mem.load Mfloat32 m b 72 /\
 Mem.load Mfloat32 n b 80 = Mem.load Mfloat32 m b 80 /\
 Mem.load Mfloat32 n b 84 = Mem.load Mfloat32 m b 84 /\
 Mem.load Mfloat32 n b 88 = Mem.load Mfloat32 m b 88 /\
 Mem.load Mfloat32 n b 92 = Mem.load Mfloat32 m b 92 /\
 Mem.load Mint16signed n b 46 = Mem.load Mint16signed m b 46 /\
 Mem.load Mint16signed n b 56 = Mem.load Mint16signed m b 56.

Ltac field_store b addr co field_offset P C ty value expr W :=
 eapply exec_Sassign with (loc:=b) (bf:=Full)
  (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr addr)) (v2:=Vint value) (v:=Vint value);
 [FreshSlide.field_read co field_offset P C | expr | reflexivity |
  eapply assign_loc_value with (chunk:=ty);[reflexivity|exact W]].
Ltac other W := rewrite (Mem.load_store_other _ _ _ _ _ _ W) by (simpl;lia).

Lemma commit setter ge l m b :
 suffix setter = start -> layout ge -> writable m b ->
 l ! _m = Some (Vptr b Ptrofs.zero) ->
 l ! _action = Some (Vint airborne) -> l ! _actionArg = Some (Vint Int.zero) ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle (word 0)) ->
 exists n, exec_stmt function_entry2 ge empty_env l m (suffix setter)
   E0 l n (Out_return (Some (Vint Int.one,tint))) /\ ready m n b.
Proof.
 intros E (co&C&A&G&S&T) (X&Y&Z0&U) P H K D.
 destruct (Mem.valid_access_store _ _ _ _ (Vint airborne) X) as [j W].
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ W _ _ _ _ Y) as Y1.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) Y1) as [k V].
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ W _ _ _ _ Z0) as Z1.
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ V _ _ _ _ Z1) as Z2.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) Z2) as [r B].
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ W _ _ _ _ U) as U1.
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ V _ _ _ _ U1) as U2.
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ B _ _ _ _ U2) as U3.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) U3) as [n J].
 exists n. split.
 - rewrite E. unfold start,FreshSlide.reset. FreshSlide.seq.
   + field_store b 12 co A P C Mint32 airborne ltac:(apply eval_Etempvar;exact H) W.
   + FreshSlide.seq.
     * field_store b 28 co G P C Mint32 Int.zero ltac:(apply eval_Etempvar;exact K) V.
     * FreshSlide.seq.
       -- field_store b 24 co S P C Mint16unsigned Int.zero ltac:(constructor) B.
       -- FreshSlide.seq.
          ++ field_store b 26 co T P C Mint16unsigned Int.zero ltac:(constructor) J.
          ++ apply exec_Sreturn_some. constructor.
 - unfold ready. repeat split;
   try (other J;other B;other V;other W;first [assumption|reflexivity]).
   + other J. other B. other V. exact (Mem.load_store_same _ _ _ _ _ _ W).
   + other J. other B. exact (Mem.load_store_same _ _ _ _ _ _ V).
   + other J. exact (Mem.load_store_same _ _ _ _ _ _ B).
   + exact (Mem.load_store_same _ _ _ _ _ _ J).
Qed.
(** A spent first flight can actually select the grounded action on
    1516, even though this floor passes the fresh slope comparison. *)
Definition spent f tag := R.landing f = F.body tag /\ forall ge l m b,
 F.mario_layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 24 = Some (Vint Int.one) ->
 exists t, exec_stmt function_entry2 ge empty_env l m
    (R.gate F.down (R.slope tag)) E0 t m Out_normal /\
    forall k, Clight.step2 ge (State f (R.cmd F.lift) k empty_env t m)
        E0 (State f R.ground k empty_env t m).
Lemma land f tag : R.landing f = F.body tag -> spent f tag.
Proof.
 intros E. split;[exact E|].
 intros ge l m b (co&C&S&V&A) P H.
 assert (L:eval_expr ge empty_env l m R.flag (Vint Int.one)).
 { eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24)) (bf:=Full).
   - unfold R.flag,R.field,R.mario. FreshSlide.field_read co S P C.
   - eapply deref_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact H]. }
 destruct (R.skip ge l m F.down (R.slope tag) L) as (t&G&X).
 exists t. split; [exact G|]. intros k. apply R.select_ground. exact X.
Qed.

(** The next flight need not keep Mario's velocity, floor or timer.
    It must reach this particular landing handler again with the
    same bounce state. The caller supplies the actual surface read. *)
Definition second f tag n b := forall ge l m s off v y,
 F.mario_layout ge -> F.floor_layout ge tag ->
 l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 24 = Mem.load Mint16unsigned n b 24 ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle v) ->
 Float32.cmp Clt v (word 0) = true ->
 Mem.load Mint32 m b 104 = Some (Vptr s off) ->
 Mem.load Mfloat32 m s (Ptrofs.unsigned (F.normal_at off)) = Some (Vsingle y) ->
 Mem.valid_access m Mfloat32 b 76 Writable ->
 Mem.valid_access m Mint16unsigned b 24 Writable ->
 F.outcome f tag ge l m b v (F.passes y).

(** Two actual executions, linked at the vertical velocity only.
    In particular the ground step in between is not assumed to have
    a particular result as a consequence of the angle store. *)
Definition chain angle setter f tag := forall ge l m b,
 F.mario_layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.valid_access m Mfloat32 b 76 Writable ->
 exists a, exec_stmt function_entry2 ge empty_env l m (clear_vy angle)
    E0 l a Out_normal /\
 Mem.load Mfloat32 a b 76 = Some (Vsingle (word 0)) /\
 forall gs ls u, layout gs -> writable u b ->
 ls ! _m = Some (Vptr b Ptrofs.zero) ->
 ls ! _action = Some (Vint airborne) -> ls ! _actionArg = Some (Vint Int.zero) ->
 Mem.load Mfloat32 u b 76 = Mem.load Mfloat32 a b 76 ->
 exists n, exec_stmt function_entry2 gs empty_env ls u (suffix setter)
   E0 ls n (Out_return (Some (Vint Int.one,tint))) /\
 ready u n b /\ second f tag n b.

Lemma follow angle setter f tag :
 clear_vy angle = zero -> suffix setter = start ->
 (forall y, F.execute f tag y (F.passes y)) -> chain angle setter f tag.
Proof.
 intros A B H ge l m b L P V.
 destruct (erase _ _ _ _ _ A L P V) as (a&E&D).
 exists a. refine (conj E (conj D _)).
 intros gs ls u K W X C T U.
 destruct (commit _ _ _ _ _ B K W X C T (eq_trans U D)) as (n&G&Y).
 exists n. refine (conj G (conj Y _)).
 intros ga la p s off v y M N Q Z0 R0 J F0 S I O.
 destruct Y as (_&_&S0&_).
 exact (H y ga la p b s off v M N Q (eq_trans Z0 S0) R0 J F0 S I O).
Qed.

Definition checked angle setter f tag d :=
 (exists t, PSSMesh.face d 1516 = Some t /\
    F.passes (normal_y (PSSMesh.normal t)) = true /\
    F.execute f tag (normal_y (PSSMesh.normal t)) true) /\
 spent f tag /\ chain angle setter f tag.
Lemma check angle setter f tag d :
 F.checked f tag d -> clear_vy angle = zero -> suffix setter = start ->
 checked angle setter f tag d.
Proof.
 intros (E&H&_&G) A B.
 split; [|exact (conj (land _ _ E) (follow _ _ _ _ A B H))].
 apply (G 1516). unfold F.region. apply in_or_app. right.
 apply in_map_iff. exists 1516%nat. split; [reflexivity|apply in_seq;lia].
Qed.

Definition boundary :=
 checked jp_mario_actions_moving.f_update_sliding_angle f_set_mario_action
  jp_mario_actions_airborne.f_act_butt_slide_air jp_mario_actions_airborne.__732
  (gvar_init jp_pss_collision.v_pss_seg7_collision) /\
 checked us_mario_actions_moving.f_update_sliding_angle us_mario.f_set_mario_action
  us_mario_actions_airborne.f_act_butt_slide_air us_mario_actions_airborne.__769
  (gvar_init us_pss_collision.v_pss_seg7_collision).
End Rail1516.

Theorem rail1516_checked : Rail1516.boundary.
Proof.
 destruct rail_first_checked as [J U].
 split; apply Rail1516.check;[exact J|reflexivity|reflexivity|exact U|reflexivity|reflexivity].
Qed.
