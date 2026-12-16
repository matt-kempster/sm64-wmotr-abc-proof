(** The camera request and Mario's per-poll input are different bits.
    Collect direct read/modify/write sites from individual generated bodies.
    A selected history is a sequence of these sites, in arbitrary order.
    First handle the writers outside the seven exceptional routines.
    Then classify the exceptional writes too and characterize persistence
    through every prefix. No claim about indirect or unlisted writes. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Cop Ctypes Integers.
From LessThanOneAPress.Generated Require jp_level_update us_level_update jp_mario us_mario
  jp_mario_actions_cutscene us_mario_actions_cutscene.
From PSS.Generated Require jp_pss_camera us_pss_camera.
Import ListNotations.
Local Open Scope Z_scope.

Module CameraRequest.
Module J := jp_pss_camera.
Module U := us_pss_camera.
Module JL := jp_level_update.
Module UL := us_level_update.

Definition on (c : int) := Int.testbit c 13 = true.

(** Conservative parser for the integer constants used by these masks. *)
Fixpoint constant (e : expr) : option int :=
  match e with
  | Econst_int i (Tint I32 Signed _) => Some i
  | Ebinop Oor x y (Tint I32 Signed _) =>
      match constant x, constant y with
      | Some a, Some b => Some (Int.or a b)
      | _,_ => None
      end
  | Eunop Onotint x (Tint I32 Signed _) => option_map Int.not (constant x)
  | Ecast x (Tint I16 Unsigned _) => option_map (Int.zero_ext 16) (constant x)
  | _ => None
  end.

Inductive edit := add (mask : int) | keep (mask : int) | reset | unknown.

Definition parse (t : ident) (e : expr) :=
  match e with
  | Ebinop op (Etempvar r (Tint I16 Signed _)) rhs (Tint I32 Signed _) =>
      if Pos.eqb t r then
        match op, constant rhs with
        | Oor, Some mask => add mask
        | Oand, Some mask => keep mask
        | _,_ => unknown
        end
      else unknown
  | _ => unknown
  end.

Fixpoint writes (s : statement) : list edit :=
  match s with
  | Ssequence a b =>
      match a,b with
      | Sset t (Evar src (Tint I16 Signed _)),
        Sassign (Evar dst (Tint I16 Signed _)) rhs =>
          if Pos.eqb dst J._gCameraMovementFlags
          then [if Pos.eqb src dst then parse t rhs else unknown]
          else []
      | _,_ => writes a ++ writes b
      end
  | Sassign (Evar dst (Tint I16 Signed _)) (Econst_int i (Tint I32 Signed _)) =>
      if Pos.eqb dst J._gCameraMovementFlags
      then [if Int.eq i Int.zero then reset else unknown] else []
  | Sassign (Evar dst _) _ =>
      if Pos.eqb dst J._gCameraMovementFlags then [unknown] else []
  | Sifthenelse _ a b | Sloop a b => writes a ++ writes b
  | Slabel _ a => writes a
  | Sswitch _ ls => cases ls
  | _ => []
  end
with cases (ls : labeled_statements) : list edit :=
  match ls with
  | LSnil => []
  | LScons _ s rest => writes s ++ cases rest
  end.

Definition sites fs := flat_map (fun f => writes (fn_body f)) fs.
Definition jp := sites [
    J.f_radial_camera_move; J.f_update_yaw_and_dist_from_c_up;
    J.f_mode_behind_mario; J.f_update_default_camera;
    J.f_mode_slide_camera; J.f_set_mode_c_up;
    J.f_move_into_c_up; J.f_mode_cannon_camera;
    J.f_transition_to_camera_mode; J.f_set_camera_mode;
    J.f_update_camera; J.f_init_camera;
    J.f_set_cam_angle; J.f_radial_camera_input;
    J.f_handle_c_button_movement; J.f_cam_cotmc_exit_waterfall;
    J.f_play_cutscene;
    JL.f_play_mode_normal; JL.f_play_mode_paused; JL.f_play_mode_frame_advance ].
Definition us := sites [
    U.f_radial_camera_move; U.f_update_yaw_and_dist_from_c_up;
    U.f_mode_behind_mario; U.f_update_default_camera;
    U.f_mode_slide_camera; U.f_set_mode_c_up;
    U.f_move_into_c_up; U.f_mode_cannon_camera;
    U.f_transition_to_camera_mode; U.f_set_camera_mode;
    U.f_update_camera; U.f_init_camera;
    U.f_set_cam_angle; U.f_radial_camera_input;
    U.f_handle_c_button_movement; U.f_cam_cotmc_exit_waterfall;
    U.f_play_cutscene;
    UL.f_play_mode_normal; UL.f_play_mode_paused; UL.f_play_mode_frame_advance ].

Definition preserves e :=
  match e with
  | add _ => true
  | keep mask => Int.testbit mask 13
  | reset | unknown => false
  end.

Definition screen xs := Nat.eqb (length xs) 55 && forallb preserves xs.
Lemma jp_checked : screen jp = true.
Proof. vm_compute. reflexivity. Qed.
Lemma us_checked : screen us = true.
Proof. vm_compute. reflexivity. Qed.

(** The register is a signed short. Treat every non-request bit as
    arbitrary, even the high bit toggled for pause. *)
Definition apply_edit e (c : int) :=
  Int.sign_ext 16
    (match e with
     | add mask => Int.or c mask
     | keep mask => Int.and c mask
     | reset | unknown => Int.zero
     end).

Lemma one e c : preserves e = true -> on c -> on (apply_edit e c).
Proof.
  unfold apply_edit, on. intros H C.
  rewrite Int.bits_sign_ext by (unfold Int.zwordsize; simpl; lia).
  change (Int.testbit
    (match e with add m => Int.or c m | keep m => Int.and c m | reset | unknown => Int.zero end)
    13 = true).
  destruct e; cbn [preserves] in H; try discriminate.
  - rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia). now rewrite C.
  - rewrite Int.bits_and by (unfold Int.zwordsize; simpl; lia). now rewrite C, H.
Qed.

Fixpoint run xs c :=
  match xs with [] => c | e::es => run es (apply_edit e c) end.
Definition valid (table xs : list edit) := Forall (fun e => In e table) xs.

Lemma arbitrary table xs c :
  screen table = true -> valid table xs -> on c -> on (run xs c).
Proof.
  unfold screen, valid. rewrite andb_true_iff, forallb_forall.
  intros [_ H] S. revert c. induction S; intros c C; [exact C|].
  apply IHS. apply one; [apply H; assumption|assumption].
Qed.

(** Include every directly assigned site in the seven remaining functions
    of the four translation units. Keep the groups separate so each
    clearing site has a checked location, even when masks coincide. *)
Definition groups (fs : list function) := map (fun f => writes (fn_body f)) fs.
Definition jp_other := groups [
  J.f_exit_c_up; J.f_mode_c_up_camera; J.f_reset_camera;
  J.f_cutscene_intro_peach_start_to_pipe_spline;
  jp_mario.f_update_mario_sound_and_camera; jp_mario.f_update_mario_inputs;
  jp_mario_actions_cutscene.f_intro_cutscene_set_mario_to_idle ].
Definition us_other := groups [
  U.f_exit_c_up; U.f_mode_c_up_camera; U.f_reset_camera;
  U.f_cutscene_intro_peach_start_to_pipe_spline;
  us_mario.f_update_mario_sound_and_camera; us_mario.f_update_mario_inputs;
  us_mario_actions_cutscene.f_intro_cutscene_set_mario_to_idle ].

Definition known e := match e with unknown => false | _ => true end.
Definition inventory table extra :=
  forallb known (table ++ concat extra) = true /\
  map (map preserves) extra =
    [[true;false];[true;false];[false;false;true];[false];[false];[false];[false]].

Lemma loss e c : known e = true -> preserves e = false ->
  Int.testbit (apply_edit e c) 13 = false.
Proof.
  destruct e; cbn [known preserves]; intros K P; try discriminate.
  - unfold apply_edit. rewrite Int.bits_sign_ext by (unfold Int.zwordsize; simpl; lia).
    change (Int.testbit (Int.and c mask) 13 = false).
    rewrite Int.bits_and by (unfold Int.zwordsize; simpl; lia).
    now rewrite P, andb_false_r.
  - reflexivity.
Qed.

(** This tests every intermediate value. A later reassertion of the
    request does not undo a previous loss. *)
Definition continuous xs c := forall a b, xs = a ++ b -> on (run a c).

Lemma prefixes xs c :
  forallb known xs = true -> on c ->
  (continuous xs c <-> forallb preserves xs = true).
Proof.
  revert c. induction xs as [|e xs IH]; intros c K C.
  - split; [reflexivity|]. intros _ [|a r] b E; [exact C|discriminate].
  - simpl in K. apply andb_true_iff in K as [K Ks].
    change (continuous (e::xs) c <-> preserves e && forallb preserves xs = true).
    rewrite andb_true_iff. split.
    + intro P. assert (O : on (apply_edit e c)) by (exact (P [e] xs eq_refl)).
      split.
      * destruct (preserves e) eqn:D; [reflexivity|].
        unfold on in O. rewrite (loss _ _ K D) in O. discriminate.
      * apply (proj1 (IH _ Ks O)). intros a b E. apply (P (e::a) b). now rewrite E.
    + intros [H T] [|a r] b E; [exact C|].
      injection E as A B. subst a. exact (proj2 (IH _ Ks (one e c H C)) T r b B).
Qed.

Definition characterization table extra :=
  inventory table extra /\
  forall xs c, valid (table ++ concat extra) xs -> on c ->
    (continuous xs c <-> forallb preserves xs = true).

Lemma characterize table extra :
  inventory table extra -> characterization table extra.
Proof.
  intro I. split; [exact I|]. intros xs c V.
  apply prefixes. destruct I as [K _]. rewrite forallb_forall in *.
  unfold valid in V. rewrite Forall_forall in V. intros e E. now apply K, V.
Qed.

Definition boundary :=
  screen us = true /\ screen jp = true /\
  characterization us us_other /\ characterization jp jp_other /\
  forall xs c, valid us xs \/ valid jp xs -> on c -> on (run xs c).

Theorem checked : boundary.
Proof.
  split; [exact us_checked|]. split; [exact jp_checked|].
  split; [apply characterize; vm_compute; split; reflexivity|].
  split; [apply characterize; vm_compute; split; reflexivity|].
  intros xs c [U0|J0].
  - eapply arbitrary; [exact us_checked|exact U0].
  - eapply arbitrary; [exact jp_checked|exact J0].
Qed.
End CameraRequest.
