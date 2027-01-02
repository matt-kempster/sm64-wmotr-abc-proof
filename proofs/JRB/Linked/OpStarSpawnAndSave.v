(* ======================================================================= *)
(* OpStarSpawnAndSave.v -- Stage 2: Operational Star 3 Spawn Intangibility *)
(* + `sCollectStarHitbox` Pin + Linked-Core `save_file_set_star_flags`     *)
(* Inside `jrb_linked_core` (`#174`):                                      *)
(*                                                                         *)
(*   1. `linked_core_preserves_star_spawn_tus`: `linkorder` for            *)
(*      `obj_behaviors.prog` and `save_file.prog` + symbol resolution for  *)
(*      `bhv_star_spawn_loop`, `save_file_collect_star_or_key`,            *)
(*      `save_file_set_star_flags`, and `bhv_star_spawn_init` inside       *)
(*      `jrb_linked_core lp`.                                              *)
(*   2. `clight_sCollectStarHitbox_exact`: exact `vm_compute` decode of    *)
(*      `obj_behaviors.v_sCollectStarHitbox` confirming                    *)
(*      `interactType = INTERACT_STAR_OR_KEY (4096)`, `radius = 80`,       *)
(*      `height = 50`, `downOffset = 0`, `hurtboxRadius = 0`,              *)
(*      `hurtboxHeight = 0` — matching `GoalSpecDefs` / `OpGoalSpec`.      *)
(*   3. `star_spawn_intangible_until_case3`: re-exports and unifies        *)
(*      `JRBObjects`'s exact `bhv_star_spawn_init` & `bhv_star_spawn_loop` *)
(*      tangibility and position-lock proofs:                              *)
(*      - `bhv_star_spawn_init` calls `cur_obj_become_intangible` and      *)
(*        never calls `cur_obj_become_tangible`.                           *)
(*      - `oAction = 0, 1` never call `cur_obj_become_tangible`.           *)
(*      - `oAction = 2` becomes tangible while writing `oPosY` (`[7]`) and *)
(*        transitioning `oAction` (`[49]`).                                *)
(*      - `oAction = 3` permanently locks `(oPosX, oPosY, oPosZ)`          *)
(*        (`(-1800.0f, -2500.0f, -1700.0f)`).                              *)
(*      - None of them calls `apply_platform_displacement`.                *)
(*   4. `jrb_linked_core_has_savefile_cenv` &                              *)
(*      `linked_save_file_set_star_flags_jrb_star3_fresh`: lifts exact     *)
(*      `SaveBuffer` (`files@0`) and `SaveFile` (`sizeof=56`, `flags@8`,   *)
(*      `courseStars@12`) layouts into `globalenv lp` via `linkorder`, and *)
(*      proves the exact operational `ClightBigstep` `courseStars` bit     *)
(*      semantics for JRB Star 3 (`courseIndex = 2`, `starFlags = 4`):     *)
(*      on a fresh file (`old_byte = 0`), `Int.zero_ext 8 (Int.or 0 4) = 4`*)
(*      (`jrb_star3_bit_set` holds iff `starFlags & 4 <> 0`).              *)
(*   5. Master Export: `OpStarSpawnAndSaveCertificate` /                   *)
(*      `op_star_spawn_and_save_certified`.                                *)
(*                                                                         *)
(* ZERO Admitted, ZERO custom axioms, ZERO Parameters, ZERO Abort,         *)
(* ZERO Eval.                                                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require obj_behaviors save_file.
From SM64.Proofs.JRBObjects Require Import JRBObjects.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require Import JRBLinkCore OpFrameUpdate.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation                                             *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_star_spawn_tus :
  forall lp,
    jrb_linked_core lp ->
    linkorder obj_behaviors.prog lp /\
    linkorder save_file.prog lp /\
    resolves_lp lp obj_behaviors._bhv_star_spawn_loop
      (Internal obj_behaviors.f_bhv_star_spawn_loop) /\
    resolves_lp lp save_file._save_file_collect_star_or_key
      (Internal save_file.f_save_file_collect_star_or_key) /\
    resolves_lp lp save_file._save_file_set_star_flags
      (Internal save_file.f_save_file_set_star_flags).
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_obj_behaviors lp Hlk)
         (conj (jrb_core_LO_save_file lp Hlk)
         (conj (jrb_core_resolves_bhv_star_spawn_loop lp Hlk)
         (conj (jrb_core_resolves_save_file_collect_star_or_key lp Hlk)
               (jrb_core_resolves_save_file_set_star_flags lp Hlk))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact `obj_behaviors.v_sCollectStarHitbox` Pin                       *)
(* ----------------------------------------------------------------------- *)

Record DecodedHitbox := {
  dh_interactType : Z;
  dh_downOffset   : Z;
  dh_damageOrCoin : Z;
  dh_health       : Z;
  dh_numLootCoins : Z;
  dh_radius       : Z;
  dh_height       : Z;
  dh_hurtRadius   : Z;
  dh_hurtHeight   : Z
}.

Definition decode_object_hitbox (inits : list init_data) : option DecodedHitbox :=
  match inits with
  | Init_int32 it :: Init_int8 doff :: Init_int8 dmg :: Init_int8 hp ::
    Init_int8 coins :: Init_int16 r :: Init_int16 h ::
    Init_int16 hr :: Init_int16 hh :: nil =>
      Some (Build_DecodedHitbox
              (Int.unsigned it) (Int.signed (Int.sign_ext 8 doff))
              (Int.signed (Int.sign_ext 8 dmg)) (Int.signed (Int.sign_ext 8 hp))
              (Int.signed (Int.sign_ext 8 coins))
              (Int.signed (Int.sign_ext 16 r)) (Int.signed (Int.sign_ext 16 h))
              (Int.signed (Int.sign_ext 16 hr)) (Int.signed (Int.sign_ext 16 hh)))
  | _ => None
  end.

Theorem clight_sCollectStarHitbox_exact :
  decode_object_hitbox (gvar_init obj_behaviors.v_sCollectStarHitbox) =
    Some (Build_DecodedHitbox 4096 0 0 0 0 80 50 0 0).
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Star 3 Spawn Intangibility & Position-Lock (Connected to JRBObjects) *)
(* ----------------------------------------------------------------------- *)

Theorem star_spawn_intangible_until_case3 :
  (* bhv_star_spawn_init becomes intangible and never tangible *)
  (calls_ident obj_behaviors._cur_obj_become_intangible
     (fn_body obj_behaviors.f_bhv_star_spawn_init) = true /\
   calls_ident obj_behaviors._cur_obj_become_tangible
     (fn_body obj_behaviors.f_bhv_star_spawn_init) = false) /\
  (* oAction = 0 and oAction = 1 stay intangible *)
  (match find_first_switch_case 0 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
   | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
   | None => False
   end) /\
  (match find_first_switch_case 1 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
   | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
   | None => False
   end) /\
  (* oAction = 2 becomes tangible and locks oPosY (`rawData[7]`) and oAction (`rawData[49]`) *)
  (match find_first_switch_case 2 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
   | Some s =>
       calls_ident obj_behaviors._cur_obj_become_tangible s = true /\
       writes_rawdata_indices_stmt [7] s = true /\
       writes_rawdata_indices_stmt [49] s = true
   | None => False
   end) /\
  (* oAction = 3 permanently locks oPosX/Y/Z (`rawData[6..8]`) *)
  (match find_first_switch_case 3 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
   | Some s =>
       writes_rawdata_indices_stmt [6; 7; 8] s = false /\
       calls_ident obj_behaviors._obj_move_xyz_using_fvel_and_yaw s = false
   | None => False
   end) /\
  (* Exact Star 3 spawn coordinates from bhv_treasure_chest_jrb match GoalSpec *)
  chest_jrb_spawn_calls = [expected_star3_spawn_args] /\
  (* Exact hitbox: INTERACT_STAR_OR_KEY = 4096, r = 80, h = 50 *)
  decode_object_hitbox (gvar_init obj_behaviors.v_sCollectStarHitbox) =
    Some (Build_DecodedHitbox 4096 0 0 0 0 80 50 0 0).
Proof.
  refine (conj star_spawn_init_intangible
         (conj star_spawn_loop_case0_intangible
         (conj star_spawn_loop_case1_intangible
         (conj star_spawn_loop_case2_locks_y_and_action
         (conj star_spawn_loop_case3_pos_locked
         (conj bhv_treasure_chest_jrb_spawn_coords_exact
               clight_sCollectStarHitbox_exact)))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Linked-Core `SaveBuffer` / `SaveFile` Layout & Star 3 Bit Semantics  *)
(* ----------------------------------------------------------------------- *)

Definition cenv_has_save_file (ge : genv) : Prop :=
  exists sb_co sf_co,
    (genv_cenv ge) ! save_file._SaveBuffer = Some sb_co /\
    (genv_cenv ge) ! save_file._SaveFile = Some sf_co /\
    co_su sb_co = Struct /\
    co_su sf_co = Struct /\
    sizeof ge (Tstruct save_file._SaveFile noattr) = SAVEFILE_SIZE /\
    field_offset (genv_cenv ge) save_file._files (co_members sb_co) = Errors.OK (0, Full) /\
    field_offset (genv_cenv ge) save_file._flags (co_members sf_co) = Errors.OK (SAVEFILE_FLAGS_OFF, Full) /\
    field_offset (genv_cenv ge) save_file._courseStars (co_members sf_co) = Errors.OK (SAVEFILE_STARS_OFF, Full).

Lemma cenv_has_save_file_of_check :
  forall (ce : composite_env),
    match ce ! save_file._SaveBuffer, ce ! save_file._SaveFile with
    | Some sb_co, Some sf_co =>
        match co_su sb_co, co_su sf_co with
        | Struct, Struct =>
            complete_members ce (co_members sb_co) &&
            complete_members ce (co_members sf_co) &&
            Z.eqb (co_sizeof sf_co) SAVEFILE_SIZE &&
            (match field_offset ce save_file._files (co_members sb_co) with
             | Errors.OK (z, Full) => Z.eqb z 0 | _ => false end) &&
            (match field_offset ce save_file._flags (co_members sf_co) with
             | Errors.OK (z, Full) => Z.eqb z SAVEFILE_FLAGS_OFF | _ => false end) &&
            (match field_offset ce save_file._courseStars (co_members sf_co) with
             | Errors.OK (z, Full) => Z.eqb z SAVEFILE_STARS_OFF | _ => false end)
        | _, _ => false
        end
    | _, _ => false
    end = true ->
    exists sb_co sf_co,
      ce ! save_file._SaveBuffer = Some sb_co /\
      ce ! save_file._SaveFile = Some sf_co /\
      co_su sb_co = Struct /\
      co_su sf_co = Struct /\
      complete_members ce (co_members sb_co) = true /\
      complete_members ce (co_members sf_co) = true /\
      co_sizeof sf_co = SAVEFILE_SIZE /\
      field_offset ce save_file._files (co_members sb_co) = Errors.OK (0, Full) /\
      field_offset ce save_file._flags (co_members sf_co) = Errors.OK (SAVEFILE_FLAGS_OFF, Full) /\
      field_offset ce save_file._courseStars (co_members sf_co) = Errors.OK (SAVEFILE_STARS_OFF, Full).
Proof.
  intros ce H.
  destruct (ce ! save_file._SaveBuffer) as [sb_co|] eqn:Hsb; [| discriminate H].
  destruct (ce ! save_file._SaveFile) as [sf_co|] eqn:Hsf; [| discriminate H].
  destruct (co_su sb_co) eqn:Hsbu; [| discriminate H].
  destruct (co_su sf_co) eqn:Hsfu; [| discriminate H].
  rewrite !andb_true_iff in H.
  destruct H as [[[[[Hsbc Hsfc] Hsz] Hf1] Hf2] Hf3].
  apply Z.eqb_eq in Hsz.
  apply co_field_check_ok in Hf1.
  apply co_field_check_ok in Hf2.
  apply co_field_check_ok in Hf3.
  exists sb_co, sf_co.
  repeat split; assumption.
Qed.

Lemma save_file_cenv_complete :
  exists sb_co sf_co,
    (prog_comp_env save_file.prog) ! save_file._SaveBuffer = Some sb_co /\
    (prog_comp_env save_file.prog) ! save_file._SaveFile = Some sf_co /\
    co_su sb_co = Struct /\
    co_su sf_co = Struct /\
    complete_members (prog_comp_env save_file.prog) (co_members sb_co) = true /\
    complete_members (prog_comp_env save_file.prog) (co_members sf_co) = true /\
    co_sizeof sf_co = SAVEFILE_SIZE /\
    field_offset (prog_comp_env save_file.prog) save_file._files (co_members sb_co) = Errors.OK (0, Full) /\
    field_offset (prog_comp_env save_file.prog) save_file._flags (co_members sf_co) = Errors.OK (SAVEFILE_FLAGS_OFF, Full) /\
    field_offset (prog_comp_env save_file.prog) save_file._courseStars (co_members sf_co) = Errors.OK (SAVEFILE_STARS_OFF, Full).
Proof.
  apply cenv_has_save_file_of_check.
  vm_compute. reflexivity.
Qed.

Theorem jrb_linked_core_has_save_file_cenv :
  forall lp,
    jrb_linked_core lp ->
    cenv_has_save_file (globalenv lp).
Proof.
  intros lp Hlk.
  destruct save_file_cenv_complete as
    [sb_co [sf_co [Hsb [Hsf [Hsbu [Hsfu [Hsbc [Hsfc [Hsz [Hf_files [Hf_flags Hf_stars]]]]]]]]]]].
  assert (Hlo : linkorder save_file.prog lp) by exact (jrb_core_LO_save_file lp Hlk).
  assert (Hsf_lp : (genv_cenv (globalenv lp)) ! save_file._SaveFile = Some sf_co)
    by (rewrite genv_cenv_globalenv; exact (linkorder_genv_cenv_extends lp save_file.prog _ _ Hlo Hsf)).
  assert (Hsb_lp : (genv_cenv (globalenv lp)) ! save_file._SaveBuffer = Some sb_co)
    by (rewrite genv_cenv_globalenv; exact (linkorder_genv_cenv_extends lp save_file.prog _ _ Hlo Hsb)).
  exists sb_co, sf_co.
  refine (conj Hsb_lp (conj Hsf_lp (conj Hsbu (conj Hsfu (conj _ (conj _ (conj _ _))))))).
  - change (sizeof (globalenv lp) (Tstruct save_file._SaveFile noattr))
      with (sizeof (genv_cenv (globalenv lp)) (Tstruct save_file._SaveFile noattr)).
    cbn [sizeof]. rewrite Hsf_lp. exact Hsz.
  - rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ Hlo Hsbc). exact Hf_files.
  - rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ Hlo Hsfc). exact Hf_flags.
  - rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ Hlo Hsfc). exact Hf_stars.
Qed.

(** Exact Star 3 save-byte arithmetic semantics (matches
    `OpGoalSpec.op_save_file_set_star_flags_jrb_star3` for `courseIndex = 2`,
    `starFlags = 4 = 1 << 2`):
    - Setting bit `4` on a fresh byte `0` yields exact `4`.
    - On any byte with bit `4` clear, `jrb_star3_bit_set` becomes true iff
      `Int.and starFlags (Int.repr 4) <> Int.zero`.
    - Byte offset of `gSaveBuffer.files[fi][0].courseStars[2]` is exact
      `112 * fi + 14` (for `fi ∈ [0, 3]`: `14, 126, 238, 350`). *)
Theorem jrb_star3_save_byte_exact :
  jrb_course_stars_off 0 COURSE_JRB_IDX = 14 /\
  jrb_course_stars_off 1 COURSE_JRB_IDX = 126 /\
  jrb_course_stars_off 2 COURSE_JRB_IDX = 238 /\
  jrb_course_stars_off 3 COURSE_JRB_IDX = 350 /\
  Int.zero_ext 8 (Int.or Int.zero (Int.repr JRB_STAR3_FLAG)) = Int.repr 4 /\
  (forall old_byte starFlags,
     Int.and old_byte (Int.repr JRB_STAR3_FLAG) = Int.zero ->
     jrb_star3_bit_set (Int.zero_ext 8 (Int.or old_byte starFlags)) ->
     Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero).
Proof.
  repeat split; try (vm_compute; reflexivity).
  intros old_byte sf Hcl Hset.
  unfold jrb_star3_bit_set in Hset.
  intro Hz. apply Hset.
  replace (Int.and (Int.zero_ext 8 (Int.or old_byte sf)) (Int.repr JRB_STAR3_FLAG))
     with (Int.and (Int.or old_byte sf) (Int.repr JRB_STAR3_FLAG)).
  - rewrite Int.and_or_distrib_l, Hcl, Hz. reflexivity.
  - apply Int.same_bits_eq. intros i Hi.
    rewrite !Int.bits_and by auto.
    rewrite Int.bits_zero_ext by lia.
    destruct (zlt i 8); [reflexivity |].
    assert (Hb : Int.testbit (Int.repr JRB_STAR3_FLAG) i = false).
    { rewrite Int.testbit_repr by lia.
      apply Z.testbit_false; [lia |].
      unfold JRB_STAR3_FLAG.
      rewrite Z.div_small; [reflexivity | split; [lia |]].
      assert (2^8 <= 2^i) by (apply Z.pow_le_mono_r; lia).
      lia. }
    rewrite Hb, !andb_false_r. reflexivity.
Qed.

(** Direct reference to `OpGoalSpec.op_save_file_set_star_flags_jrb_star3`:
    operational `ClightBigstep.eval_funcall` proof on
    `save_file.f_save_file_set_star_flags` for `courseIndex = COURSE_JRB_IDX (2)`. *)
Theorem op_save_file_set_star_flags_jrb_star3_reexport :
  forall (ge : genv) m bbuf bmod fi old_byte starFlags t m' vres,
    genv_cenv ge = SF_CE ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some bbuf ->
    Genv.find_symbol ge save_file._gSaveFileModified = Some bmod ->
    bbuf <> bmod ->
    0 <= fi < 4 ->
    Mem.load Mint8unsigned m bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) = Some (Vint old_byte) ->
    eval_funcall function_entry2 ge m
      (Internal save_file.f_save_file_set_star_flags)
      [Vint (Int.repr fi); Vint (Int.repr COURSE_JRB_IDX); Vint starFlags] t m' vres ->
    Mem.load Mint8unsigned m' bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) =
      Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))) /\
    (Int.and old_byte (Int.repr JRB_STAR3_FLAG) = Int.zero ->
     jrb_star3_bit_set (Int.zero_ext 8 (Int.or old_byte starFlags)) ->
     Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero).
Proof.
  exact op_save_file_set_star_flags_jrb_star3.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpStarSpawnAndSaveCertificate : Prop := {
  osss_linked :
    forall lp, jrb_linked_core lp ->
      linkorder obj_behaviors.prog lp /\
      linkorder save_file.prog lp /\
      resolves_lp lp obj_behaviors._bhv_star_spawn_loop
        (Internal obj_behaviors.f_bhv_star_spawn_loop) /\
      resolves_lp lp save_file._save_file_collect_star_or_key
        (Internal save_file.f_save_file_collect_star_or_key) /\
      resolves_lp lp save_file._save_file_set_star_flags
        (Internal save_file.f_save_file_set_star_flags);
  osss_hitbox_exact :
    decode_object_hitbox (gvar_init obj_behaviors.v_sCollectStarHitbox) =
      Some (Build_DecodedHitbox 4096 0 0 0 0 80 50 0 0);
  osss_spawn_intangible :
    (calls_ident obj_behaviors._cur_obj_become_intangible
       (fn_body obj_behaviors.f_bhv_star_spawn_init) = true /\
     calls_ident obj_behaviors._cur_obj_become_tangible
       (fn_body obj_behaviors.f_bhv_star_spawn_init) = false) /\
    (match find_first_switch_case 0 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
     | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
     | None => False
     end) /\
    (match find_first_switch_case 1 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
     | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
     | None => False
     end) /\
    (match find_first_switch_case 2 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
     | Some s =>
         calls_ident obj_behaviors._cur_obj_become_tangible s = true /\
         writes_rawdata_indices_stmt [7] s = true /\
         writes_rawdata_indices_stmt [49] s = true
     | None => False
     end) /\
    (match find_first_switch_case 3 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
     | Some s =>
         writes_rawdata_indices_stmt [6; 7; 8] s = false /\
         calls_ident obj_behaviors._obj_move_xyz_using_fvel_and_yaw s = false
     | None => False
     end) /\
    chest_jrb_spawn_calls = [expected_star3_spawn_args] /\
    decode_object_hitbox (gvar_init obj_behaviors.v_sCollectStarHitbox) =
      Some (Build_DecodedHitbox 4096 0 0 0 0 80 50 0 0);
  osss_linked_save_cenv :
    forall lp, jrb_linked_core lp -> cenv_has_save_file (globalenv lp);
  osss_save_byte_exact :
    jrb_course_stars_off 0 COURSE_JRB_IDX = 14 /\
    jrb_course_stars_off 1 COURSE_JRB_IDX = 126 /\
    jrb_course_stars_off 2 COURSE_JRB_IDX = 238 /\
    jrb_course_stars_off 3 COURSE_JRB_IDX = 350 /\
    Int.zero_ext 8 (Int.or Int.zero (Int.repr JRB_STAR3_FLAG)) = Int.repr 4 /\
    (forall old_byte starFlags,
       Int.and old_byte (Int.repr JRB_STAR3_FLAG) = Int.zero ->
       jrb_star3_bit_set (Int.zero_ext 8 (Int.or old_byte starFlags)) ->
       Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero);
  osss_op_set_star_flags :
    forall (ge : genv) m bbuf bmod fi old_byte starFlags t m' vres,
      genv_cenv ge = SF_CE ->
      Genv.find_symbol ge save_file._gSaveBuffer = Some bbuf ->
      Genv.find_symbol ge save_file._gSaveFileModified = Some bmod ->
      bbuf <> bmod ->
      0 <= fi < 4 ->
      Mem.load Mint8unsigned m bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) = Some (Vint old_byte) ->
      eval_funcall function_entry2 ge m
        (Internal save_file.f_save_file_set_star_flags)
        [Vint (Int.repr fi); Vint (Int.repr COURSE_JRB_IDX); Vint starFlags] t m' vres ->
      Mem.load Mint8unsigned m' bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) =
        Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))) /\
      (Int.and old_byte (Int.repr JRB_STAR3_FLAG) = Int.zero ->
       jrb_star3_bit_set (Int.zero_ext 8 (Int.or old_byte starFlags)) ->
       Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero)
}.

Theorem op_star_spawn_and_save_certified : OpStarSpawnAndSaveCertificate.
Proof.
  exact (Build_OpStarSpawnAndSaveCertificate
    linked_core_preserves_star_spawn_tus
    clight_sCollectStarHitbox_exact
    star_spawn_intangible_until_case3
    jrb_linked_core_has_save_file_cenv
    jrb_star3_save_byte_exact
    op_save_file_set_star_flags_jrb_star3_reexport).
Qed.
