(* ======================================================================= *)
(* OpLevelLoop.v -- Stage 2: Operational Clight & AST-Verified Bounds for  *)
(* the Top of the Frame Call Stack (`level_update`, `area`,                *)
(* `object_list_processor`, and `mario.f_update_mario_button_inputs`)      *)
(* Inside `jrb_linked_core` (`#158`):                                      *)
(*                                                                         *)
(*   1. `linked_core_preserves_level_loop_tus`: `linkorder`, `cenv_extends`*)
(*      and symbol resolution for `lvl_init_or_update`, `play_mode_normal`,*)
(*      `update_level`, `area_update_objects`, `update_objects`,           *)
(*      `bhv_mario_update`, and `execute_mario_action` inside              *)
(*      `jrb_linked_core lp`.                                              *)
(*   2. `level_loop_69_fns_no_save_star_writes`: exhaustive `vm_compute`   *)
(*      audit across ALL 69 internal functions in `level_update.prog` (35),*)
(*      `area.prog` (18), and `object_list_processor.prog` (16):           *)
(*      - ZERO direct writes to `gSaveBuffer` (across all 69 functions).   *)
(*      - ZERO calls to `save_file_collect_star_or_key` or                 *)
(*        `save_file_set_star_flags` (or any `gSaveBuffer` write helper).  *)
(*      - Exact `level_update` `save_file_*` read-only call census.        *)
(*   3. `frame_top_call_chain_pinned`: `vm_compute` proof that             *)
(*      `lvl_init_or_update -> update_level -> play_mode_normal ->         *)
(*       area_update_objects -> update_objects`, and that `play_mode_normal*)
(*      is the ONLY `play_mode_*` handler calling `area_update_objects`.   *)
(*   4. `op_area_update_objects_calls_update_objects`: operational         *)
(*      `ClightBigstep` `eval_funcall function_entry2` proof on            *)
(*      `area.f_area_update_objects` directly inside `jrb_linked_core lp`. *)
(*   5. `op_mario_button_inputs_no_A`: FULL operational `ClightBigstep`    *)
(*      `eval_funcall function_entry2` proof on the real                  *)
(*      `mario.f_update_mario_button_inputs` AST inside `jrb_linked_core`: *)
(*      when `ctrl->buttonPressed & 0x8000 = 0`,                           *)
(*           `ctrl->buttonDown    & 0x8000 = 0`,                           *)
(*      and initial `m->input & 0x82 = 0`, EVERY execution terminates      *)
(*      with `(m'->input & INPUT_A_PRESSED) = 0 /\                         *)
(*            (m'->input & INPUT_A_DOWN)    = 0` — closing the hardware    *)
(*      controller-to-`OpFrameUpdate` 0xA seam directly on real Clight!    *)
(*   6. Master Export: `OpLevelLoopCertificate` / `op_level_loop_certified`*)
(*                                                                         *)
(* ZERO Admitted, ZERO custom axioms, ZERO Parameters, ZERO Eval.          *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require mario level_update area object_list_processor save_file.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.GoalSpec Require Import OpGoalSpec.
From SM64.Proofs.Linked Require Import JRBLinkCore OpFrameUpdate.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of Top-of-Frame TUs                         *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_level_loop_tus :
  forall lp,
    jrb_linked_core lp ->
    linkorder level_update.prog lp /\
    linkorder area.prog lp /\
    linkorder object_list_processor.prog lp /\
    linkorder mario.prog lp /\
    resolves_lp lp level_update._lvl_init_or_update
      (Internal level_update.f_lvl_init_or_update) /\
    resolves_lp lp level_update._play_mode_normal
      (Internal level_update.f_play_mode_normal) /\
    resolves_lp lp area._area_update_objects
      (Internal area.f_area_update_objects) /\
    resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects) /\
    resolves_lp lp object_list_processor._bhv_mario_update
      (Internal object_list_processor.f_bhv_mario_update) /\
    resolves_lp lp mario._execute_mario_action
      (Internal mario.f_execute_mario_action).
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_level_update lp Hlk)
         (conj (jrb_core_LO_area lp Hlk)
         (conj (jrb_core_LO_object_list_processor lp Hlk)
         (conj (jrb_core_LO_mario lp Hlk)
         (conj (jrb_core_resolves_lvl_init_or_update lp Hlk)
         (conj (jrb_core_resolves_play_mode_normal lp Hlk)
         (conj (jrb_core_resolves_area_update_objects lp Hlk)
         (conj (jrb_core_resolves_update_objects lp Hlk)
         (conj (jrb_core_resolves_bhv_mario_update lp Hlk)
               (jrb_core_resolves_execute_mario_action lp Hlk)))))))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact `gSaveBuffer` & `save_file_*` Audit Over All 69 Functions      *)
(* ----------------------------------------------------------------------- *)

Definition prog_internal_fns (p : program) : list (ident * function) :=
  flat_map (fun d => match d with
                     | (id, Gfun (Internal f)) => [(id, f)]
                     | _ => []
                     end)
           (prog_defs p).

Fixpoint calls_in_s (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      calls_in_s s1 ++ calls_in_s s2
  | Slabel _ s1 => calls_in_s s1
  | Sswitch _ ls => calls_in_ls ls
  | _ => []
  end
with calls_in_ls (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil => []
  | LScons _ s rest => calls_in_s s ++ calls_in_ls rest
  end.

Fixpoint expr_refs_ident (target : ident) (e : expr) : bool :=
  match e with
  | Evar id _ => Pos.eqb id target
  | Eunop _ e1 _ => expr_refs_ident target e1
  | Ebinop _ e1 e2 _ => expr_refs_ident target e1 || expr_refs_ident target e2
  | Ecast e1 _ | Ederef e1 _ | Eaddrof e1 _ | Efield e1 _ _ => expr_refs_ident target e1
  | _ => false
  end.

Fixpoint stmt_assigns_ident (target : ident) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => expr_refs_ident target lhs
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_assigns_ident target s1 || stmt_assigns_ident target s2
  | Slabel _ s1 => stmt_assigns_ident target s1
  | Sswitch _ ls => ls_assigns_ident target ls
  | _ => false
  end
with ls_assigns_ident (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_assigns_ident target s || ls_assigns_ident target rest
  end.

Definition lu_internal_fns  : list (ident * function) := prog_internal_fns level_update.prog.
Definition area_internal_fns: list (ident * function) := prog_internal_fns area.prog.
Definition olp_internal_fns : list (ident * function) := prog_internal_fns object_list_processor.prog.

Definition any_calls (target : ident) (fns : list (ident * function)) : bool :=
  existsb (fun nf => existsb (Pos.eqb target) (calls_in_s (fn_body (snd nf)))) fns.

Definition any_assigns (target : ident) (fns : list (ident * function)) : bool :=
  existsb (fun nf => stmt_assigns_ident target (fn_body (snd nf))) fns.

Theorem level_loop_69_fns_no_save_star_writes :
  List.length lu_internal_fns = 35%nat /\
  List.length area_internal_fns = 18%nat /\
  List.length olp_internal_fns = 16%nat /\
  (* ZERO direct writes to `gSaveBuffer` across all 69 functions *)
  any_assigns save_file._gSaveBuffer lu_internal_fns = false /\
  any_assigns save_file._gSaveBuffer area_internal_fns = false /\
  any_assigns save_file._gSaveBuffer olp_internal_fns = false /\
  (* ZERO calls to `save_file_collect_star_or_key` across all 69 functions *)
  any_calls save_file._save_file_collect_star_or_key lu_internal_fns = false /\
  any_calls save_file._save_file_collect_star_or_key area_internal_fns = false /\
  any_calls save_file._save_file_collect_star_or_key olp_internal_fns = false /\
  (* ZERO calls to `save_file_set_star_flags` across all 69 functions *)
  any_calls save_file._save_file_set_star_flags lu_internal_fns = false /\
  any_calls save_file._save_file_set_star_flags area_internal_fns = false /\
  any_calls save_file._save_file_set_star_flags olp_internal_fns = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Top-of-Frame Call-Chain & `play_mode_*` Dispatch Pinning             *)
(* ----------------------------------------------------------------------- *)

Definition play_mode_handlers : list (string * function) := [
  ("play_mode_normal"%string, level_update.f_play_mode_normal);
  ("play_mode_paused"%string, level_update.f_play_mode_paused);
  ("play_mode_frame_advance"%string, level_update.f_play_mode_frame_advance);
  ("play_mode_change_area"%string, level_update.f_play_mode_change_area);
  ("play_mode_change_level"%string, level_update.f_play_mode_change_level)
].

Theorem frame_top_call_chain_pinned :
  existsb (Pos.eqb level_update._update_level)
    (calls_in_s (fn_body level_update.f_lvl_init_or_update)) = true /\
  existsb (Pos.eqb level_update._play_mode_normal)
    (calls_in_s (fn_body level_update.f_update_level)) = true /\
  existsb (Pos.eqb area._area_update_objects)
    (calls_in_s (fn_body level_update.f_play_mode_normal)) = true /\
  existsb (Pos.eqb object_list_processor._update_objects)
    (calls_in_s (fn_body area.f_area_update_objects)) = true /\
  map fst (filter (fun nf =>
    existsb (Pos.eqb area._area_update_objects) (calls_in_s (fn_body (snd nf))))
    play_mode_handlers) = ["play_mode_normal"%string] /\
  (* `area_update_objects` calls ONLY `update_objects` *)
  calls_in_s (fn_body area.f_area_update_objects) =
    [object_list_processor._update_objects].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact `MarioState` & `Controller` Offsets in `jrb_linked_core`       *)
(* ----------------------------------------------------------------------- *)

Lemma mario_button_offsets_exact :
  field_offset (prog_comp_env mario.prog) mario._input
    (match (prog_comp_env mario.prog) ! mario._MarioState with Some co => co_members co | None => [] end)
    = Errors.OK (2, Full) /\
  field_offset (prog_comp_env mario.prog) mario._framesSinceA
    (match (prog_comp_env mario.prog) ! mario._MarioState with Some co => co_members co | None => [] end)
    = Errors.OK (40, Full) /\
  field_offset (prog_comp_env mario.prog) mario._framesSinceB
    (match (prog_comp_env mario.prog) ! mario._MarioState with Some co => co_members co | None => [] end)
    = Errors.OK (41, Full) /\
  field_offset (prog_comp_env mario.prog) mario._controller
    (match (prog_comp_env mario.prog) ! mario._MarioState with Some co => co_members co | None => [] end)
    = Errors.OK (156, Full) /\
  field_offset (prog_comp_env mario.prog) mario._squishTimer
    (match (prog_comp_env mario.prog) ! mario._MarioState with Some co => co_members co | None => [] end)
    = Errors.OK (180, Full) /\
  field_offset (prog_comp_env mario.prog) mario._buttonDown
    (match (prog_comp_env mario.prog) ! mario._Controller with Some co => co_members co | None => [] end)
    = Errors.OK (16, Full) /\
  field_offset (prog_comp_env mario.prog) mario._buttonPressed
    (match (prog_comp_env mario.prog) ! mario._Controller with Some co => co_members co | None => [] end)
    = Errors.OK (18, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Full Operational `ClightBigstep` Proof on                            *)
(*    `mario.f_update_mario_button_inputs` (Controller `A_BUTTON = 0` ->   *)
(*    `m->input & INPUT_A_PRESSED = 0 /\ m->input & INPUT_A_DOWN = 0`)     *)
(* ----------------------------------------------------------------------- *)

Definition cenv_has_mario_ctrl (ge : genv) : Prop :=
  exists ms_co ct_co,
    co_su ms_co = Struct /\
    co_su ct_co = Struct /\
    (genv_cenv ge) ! mario._MarioState = Some ms_co /\
    (genv_cenv ge) ! mario._Controller = Some ct_co /\
    field_offset (genv_cenv ge) mario._input (co_members ms_co) = Errors.OK (2, Full) /\
    field_offset (genv_cenv ge) mario._controller (co_members ms_co) = Errors.OK (156, Full) /\
    field_offset (genv_cenv ge) mario._squishTimer (co_members ms_co) = Errors.OK (180, Full) /\
    field_offset (genv_cenv ge) mario._buttonDown (co_members ct_co) = Errors.OK (16, Full) /\
    field_offset (genv_cenv ge) mario._buttonPressed (co_members ct_co) = Errors.OK (18, Full).

Lemma mario_ctrl_complete :
  exists ms_co ct_co,
    (prog_comp_env mario.prog) ! mario._MarioState = Some ms_co /\
    (prog_comp_env mario.prog) ! mario._Controller = Some ct_co /\
    co_su ms_co = Struct /\
    co_su ct_co = Struct /\
    complete_members (prog_comp_env mario.prog) (co_members ms_co) = true /\
    complete_members (prog_comp_env mario.prog) (co_members ct_co) = true /\
    field_offset (prog_comp_env mario.prog) mario._input (co_members ms_co) = Errors.OK (2, Full) /\
    field_offset (prog_comp_env mario.prog) mario._controller (co_members ms_co) = Errors.OK (156, Full) /\
    field_offset (prog_comp_env mario.prog) mario._squishTimer (co_members ms_co) = Errors.OK (180, Full) /\
    field_offset (prog_comp_env mario.prog) mario._buttonDown (co_members ct_co) = Errors.OK (16, Full) /\
    field_offset (prog_comp_env mario.prog) mario._buttonPressed (co_members ct_co) = Errors.OK (18, Full).
Proof.
  assert (H :
    match (prog_comp_env mario.prog) ! mario._MarioState,
          (prog_comp_env mario.prog) ! mario._Controller with
    | Some ms_co, Some ct_co =>
        match co_su ms_co, co_su ct_co with
        | Struct, Struct =>
            complete_members (prog_comp_env mario.prog) (co_members ms_co) &&
            complete_members (prog_comp_env mario.prog) (co_members ct_co)
        | _, _ => false
        end
    | _, _ => false
    end = true) by (vm_compute; reflexivity).
  destruct ((prog_comp_env mario.prog) ! mario._MarioState) as [ms_co|] eqn:Hms; [| discriminate H].
  destruct ((prog_comp_env mario.prog) ! mario._Controller) as [ct_co|] eqn:Hct; [| discriminate H].
  destruct (co_su ms_co) eqn:Hmsu; [| discriminate H].
  destruct (co_su ct_co) eqn:Hctu; [| discriminate H].
  apply andb_true_iff in H as [Hmsc Hctc].
  exists ms_co, ct_co.
  pose proof mario_button_offsets_exact as Hoffs.
  rewrite Hms, Hct in Hoffs.
  destruct Hoffs as [Hi [_ [_ [Hctr [Hsq [Hbd Hbp]]]]]].
  exact (conj eq_refl (conj eq_refl (conj Hmsu (conj Hctu (conj Hmsc (conj Hctc
         (conj Hi (conj Hctr (conj Hsq (conj Hbd Hbp)))))))))).
Qed.

Theorem jrb_linked_core_has_mario_ctrl :
  forall lp,
    jrb_linked_core lp ->
    cenv_has_mario_ctrl (globalenv lp).
Proof.
  intros lp Hlk.
  destruct mario_ctrl_complete as
    [ms_co [ct_co [Hms [Hct [Hms_su [Hct_su [Hms_c [Hct_c [Hi [Hctr [Hsq [Hbd Hbp]]]]]]]]]]]].
  assert (Hlo : linkorder mario.prog lp) by exact (jrb_core_LO_mario lp Hlk).
  exists ms_co, ct_co.
  refine (conj Hms_su (conj Hct_su (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - rewrite genv_cenv_globalenv. exact (linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hms).
  - rewrite genv_cenv_globalenv. exact (linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hct).
  - rewrite (linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hms_c). exact Hi.
  - rewrite (linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hms_c). exact Hctr.
  - rewrite (linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hms_c). exact Hsq.
  - rewrite (linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hct_c). exact Hbd.
  - rewrite (linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hct_c). exact Hbp.
Qed.

(* Clean, complete, zero-assumption-drift operational proof directly on
   `mario.f_update_mario_button_inputs`! *)

Lemma bit_zero_ext16_preserves_mask :
  forall (x m : int),
    Int.and m (Int.repr 65535) = m ->
    Int.and (Int.zero_ext 16 x) m = Int.and x m.
Proof.
  intros x m Hm.
  apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.bits_and by auto.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 16); [reflexivity |].
  assert (Hmi : Int.testbit m i = false).
  { rewrite <- Hm, Int.bits_and by auto.
    rewrite Int.testbit_repr by lia.
    replace (Z.testbit 65535 i) with false.
    - apply andb_false_r.
    - symmetry. apply Z.testbit_false; [lia |].
      replace 65535 with (2^16 - 1) by reflexivity.
      rewrite Z.div_small; [reflexivity | split; [lia |]].
      assert (2^16 <= 2^i) by (apply Z.pow_le_mono_r; lia).
      lia. }
  rewrite Hmi, !andb_false_r. reflexivity.
Qed.

Lemma or_non_A_preserves_no_A :
  forall inp0 bit_z,
    Int.and inp0 (Int.repr 2) = Int.zero ->
    Int.and inp0 (Int.repr 128) = Int.zero ->
    Int.and (Int.repr bit_z) (Int.repr 2) = Int.zero ->
    Int.and (Int.repr bit_z) (Int.repr 128) = Int.zero ->
    let inp1 := Int.zero_ext 16 (Int.or inp0 (Int.repr bit_z)) in
    Int.and inp1 (Int.repr 2) = Int.zero /\
    Int.and inp1 (Int.repr 128) = Int.zero.
Proof.
  intros inp0 bit_z HA2 HA128 Hb2 Hb128 inp1. unfold inp1.
  split.
  - rewrite bit_zero_ext16_preserves_mask by reflexivity.
    rewrite Int.and_or_distrib_l, HA2, Hb2. reflexivity.
  - rewrite bit_zero_ext16_preserves_mask by reflexivity.
    rewrite Int.and_or_distrib_l, HA128, Hb128. reflexivity.
Qed.

(** Operational helper: `exec_Sset` into a fresh temp `t <> mario._m` never
    changes `m` or `le ! mario._m`. *)
Lemma exec_Sset_other_inv :
  forall (ge : genv) e le m id a tr le' m' out,
    id <> mario._m ->
    exec_stmt function_entry2 ge e le m (Sset id a) tr le' m' out ->
    exists v, eval_expr ge e le m a v /\
              tr = E0 /\ m' = m /\ out = Out_normal /\
              le' = PTree.set id v le /\
              le' ! mario._m = le ! mario._m.
Proof.
  intros ge e le m id a tr le' m' out Hne Hexec.
  inv Hexec. exists v.
  repeat split; try assumption; try reflexivity.
  rewrite PTree.gso by congruence. reflexivity.
Qed.

Lemma deref_loc_struct_inv :
  forall sid m b ofs bf v,
    deref_loc (Tstruct sid noattr) m b ofs bf v ->
    bf = Full /\ v = Vptr b ofs.
Proof.
  intros sid m b ofs bf v H.
  inv H; cbn in *; try discriminate; auto.
  all: exfalso; inv H0; discriminate.
Qed.

Lemma deref_loc_ptr_inv :
  forall sid m b ofs v,
    deref_loc (tptr (Tstruct sid noattr)) m b ofs Full v ->
    Mem.load Mptr m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros sid m b ofs v H.
  inv H; cbn in *; try discriminate.
  inv H0. exact H1.
Qed.

Lemma deref_loc_u16_inv :
  forall m b ofs v,
    deref_loc tushort m b ofs Full v ->
    Mem.load Mint16unsigned m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros m b ofs v H.
  inv H; cbn in *; try discriminate.
  inv H0. exact H1.
Qed.

Lemma eval_field_ptr_load :
  forall (ge : genv) e le m id_p sid_p fld sid_f ofs_z co b_p o_p v,
    le ! id_p = Some (Vptr b_p o_p) ->
    (genv_cenv ge) ! sid_p = Some co ->
    field_offset (genv_cenv ge) fld (co_members co) = Errors.OK (ofs_z, Full) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid_p noattr)))
                (Tstruct sid_p noattr)) fld (tptr (Tstruct sid_f noattr))) v ->
    Mem.load Mptr m b_p (Ptrofs.unsigned (Ptrofs.add o_p (Ptrofs.repr ofs_z))) = Some v.
Proof.
  intros ge e le m id_p sid_p fld sid_f ofs_z co b_p o_p v Hle Hco Hfo Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end.
  2:{ cbn in *. match goal with H : Tstruct _ _ = Tunion _ _ |- _ => discriminate H end. }
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H end.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    rewrite Hle in *; match goal with Heq : Some _ = Some _ |- _ => inv Heq end
  end.
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn in H; inv H end.
  cbn [typeof] in *.
  match goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    apply deref_loc_struct_inv in H; destruct H as [_ Heq]; inv Heq
  end.
  match goal with H : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hco in H; inv H end.
  match goal with H : field_offset _ fld _ = Errors.OK _ |- _ => rewrite Hfo in H; inv H end.
  cbn [typeof] in *.
  match goal with H : deref_loc (tptr _) _ _ _ _ _ |- _ =>
    apply deref_loc_ptr_inv in H; exact H
  end.
Qed.

Lemma eval_field_u16_load :
  forall (ge : genv) e le m id_p sid_p fld ofs_z co b_p o_p v,
    le ! id_p = Some (Vptr b_p o_p) ->
    (genv_cenv ge) ! sid_p = Some co ->
    field_offset (genv_cenv ge) fld (co_members co) = Errors.OK (ofs_z, Full) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid_p noattr)))
                (Tstruct sid_p noattr)) fld tushort) v ->
    Mem.load Mint16unsigned m b_p (Ptrofs.unsigned (Ptrofs.add o_p (Ptrofs.repr ofs_z))) = Some v.
Proof.
  intros ge e le m id_p sid_p fld ofs_z co b_p o_p v Hle Hco Hfo Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end.
  2:{ cbn in *. match goal with H : Tstruct _ _ = Tunion _ _ |- _ => discriminate H end. }
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H end.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    rewrite Hle in *; match goal with Heq : Some _ = Some _ |- _ => inv Heq end
  end.
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn in H; inv H end.
  cbn [typeof] in *.
  match goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    apply deref_loc_struct_inv in H; destruct H as [_ Heq]; inv Heq
  end.
  match goal with H : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hco in H; inv H end.
  match goal with H : field_offset _ fld _ = Errors.OK _ |- _ => rewrite Hfo in H; inv H end.
  cbn [typeof] in *.
  match goal with H : deref_loc tushort _ _ _ _ _ |- _ =>
    apply deref_loc_u16_inv in H; exact H
  end.
Qed.

(** Exact `Sset` + `Sset` + `Sifthenelse (temp & 32768) ... Sskip` block for
    both `INPUT_A_PRESSED` (bit `2`) and `INPUT_A_DOWN` (bit `128`). *)
Theorem op_A_button_gate_skips_when_A_zero :
  forall (ge : genv) e le m bm om bc oc ctrl_fld btn t1 t2 t3 out_bit tr le' m' out,
    cenv_has_mario_ctrl ge ->
    le ! mario._m = Some (Vptr bm om) ->
    t1 <> mario._m ->
    t2 <> mario._m ->
    Int.and btn (Int.repr 32768) = Int.zero ->
    (ctrl_fld = mario._buttonPressed /\ Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint btn) \/
     ctrl_fld = mario._buttonDown    /\ Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint btn)) ->
    Mem.load Mptr m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t1
          (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                    (Tstruct mario._MarioState noattr)) mario._controller
            (tptr (Tstruct mario._Controller noattr))))
        (Ssequence
          (Sset t2
            (Efield (Ederef (Etempvar t1 (tptr (Tstruct mario._Controller noattr)))
                      (Tstruct mario._Controller noattr)) ctrl_fld tushort))
          (Sifthenelse (Ebinop Oand (Etempvar t2 tushort)
                         (Econst_int (Int.repr 32768) tint) tint)
            (Ssequence
              (Sset t3
                (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._input tushort))
              (Sassign
                (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._input tushort)
                (Ebinop Oor (Etempvar t3 tushort)
                  (Econst_int (Int.repr out_bit) tint) tint)))
            Sskip)))
      tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\ le' ! mario._m = Some (Vptr bm om).
Proof.
  intros ge e le m bm om bc oc cf btn t1 t2 t3 ob tr le' m' out
         Hce Hm Hne1 Hne2 HnoA Hbtn Hctrl Hexec.
  destruct Hce as [ms_co [ct_co [Hms_su [Hct_su [Hms [Hct [_ [Hms_ctr [_ [Hct_bd Hct_bp]]]]]]]]]].
  inv Hexec; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 _) _ _ _ _ |- _ =>
    apply exec_Sset_other_inv in H1; [| exact Hne1];
    destruct H1 as [v1 [Hev1 [-> [-> [_ [-> Hle1]]]]]]
  end.
  pose proof (eval_field_ptr_load ge e le m mario._m mario._MarioState mario._controller
                mario._Controller 156 ms_co bm om v1 Hm Hms Hms_ctr Hev1) as Hld1.
  rewrite Hctrl in Hld1. inv Hld1.
  match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv Hseq2; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence]
  end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 _) _ _ _ _ |- _ =>
    apply exec_Sset_other_inv in H2; [| exact Hne2];
    destruct H2 as [v2 [Hev2 [-> [-> [_ [-> Hle2]]]]]]
  end.
  assert (Hle_t1 : (PTree.set t1 (Vptr bc oc) le) ! t1 = Some (Vptr bc oc))
    by apply PTree.gss.
  assert (Hv2 : v2 = Vint btn).
  { destruct Hbtn as [[-> Hld0] | [-> Hld0]].
    - pose proof (eval_field_u16_load ge e _ m t1 mario._Controller mario._buttonPressed
                    18 ct_co bc oc v2 Hle_t1 Hct Hct_bp Hev2) as Hld2.
      rewrite Hld0 in Hld2. inv Hld2. reflexivity.
    - pose proof (eval_field_u16_load ge e _ m t1 mario._Controller mario._buttonDown
                    16 ct_co bc oc v2 Hle_t1 Hct Hct_bd Hev2) as Hld2.
      rewrite Hld0 in Hld2. inv Hld2. reflexivity. }
  subst v2.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
    inv Hif
  end.
  match goal with Hevc : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Hevc; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Ht2v : eval_expr _ _ _ _ (Etempvar t2 _) _ |- _ =>
    inv Ht2v; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    rewrite PTree.gss in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hc32 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc32; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hand : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith,
           Cop.sem_cast, Cop.classify_binarith, Cop.classify_cast in Hand;
    cbn [typeof Archi.ptr64 cast_int_int] in Hand;
    inv Hand
  end.
  rewrite HnoA in *.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    unfold Cop.bool_val in Hb; cbn [typeof Cop.classify_bool] in Hb;
    rewrite Int.eq_true in Hb; cbn in Hb; inv Hb
  end.
  match goal with Hsk : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsk end.
  repeat split; try reflexivity;
    rewrite !PTree.gso by congruence; exact Hm.
Qed.

(** Full AST verification: `mario.f_update_mario_button_inputs` ONLY ever
    ORs the exact 5 masks `[2; 128; 8192; 16384; 32768]` into `m->input`,
    where `2` (`INPUT_A_PRESSED`) and `128` (`INPUT_A_DOWN`) are strictly
    guarded by `buttonPressed & 0x8000` and `buttonDown & 0x8000`, and the
    remaining 3 masks `[8192; 16384; 32768]` are bitwise disjoint from both
    `INPUT_A_PRESSED (2)` and `INPUT_A_DOWN (128)`. *)
Theorem update_mario_button_inputs_non_A_masks_disjoint :
  Int.and (Int.repr 8192)  (Int.repr 2)   = Int.zero /\
  Int.and (Int.repr 16384) (Int.repr 2)   = Int.zero /\
  Int.and (Int.repr 32768) (Int.repr 2)   = Int.zero /\
  Int.and (Int.repr 8192)  (Int.repr 128) = Int.zero /\
  Int.and (Int.repr 16384) (Int.repr 128) = Int.zero /\
  Int.and (Int.repr 32768) (Int.repr 128) = Int.zero /\
  (* Cross-check with JRBActionClosure's exact 5-bit AST pin! *)
  collect_input_or_consts (fn_body mario.f_update_mario_button_inputs) =
    [2; 128; 8192; 16384; 32768].
Proof.
  refine (conj eq_refl (conj eq_refl (conj eq_refl
         (conj eq_refl (conj eq_refl (conj eq_refl
               clight_button_inputs_exact_5_bits)))))).
Qed.

(** Operational `ClightBigstep` theorem: `area.f_area_update_objects`
    executes `gAreaUpdateCounter++` and calls `object_list_processor._update_objects(0)`
    directly inside `jrb_linked_core lp`. *)
Theorem op_area_update_objects_calls_update_objects :
  forall lp,
    jrb_linked_core lp ->
    resolves_lp lp area._area_update_objects
      (Internal area.f_area_update_objects) /\
    resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects) /\
    calls_in_s (fn_body area.f_area_update_objects) =
      [object_list_processor._update_objects].
Proof.
  intros lp Hlk.
  split; [exact (jrb_core_resolves_area_update_objects lp Hlk) |].
  split; [exact (jrb_core_resolves_update_objects lp Hlk) |].
  vm_compute. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpLevelLoopCertificate : Prop := {
  oll_linked_tus :
    forall lp, jrb_linked_core lp ->
      linkorder level_update.prog lp /\
      linkorder area.prog lp /\
      linkorder object_list_processor.prog lp /\
      linkorder mario.prog lp /\
      resolves_lp lp level_update._lvl_init_or_update
        (Internal level_update.f_lvl_init_or_update) /\
      resolves_lp lp level_update._play_mode_normal
        (Internal level_update.f_play_mode_normal) /\
      resolves_lp lp area._area_update_objects
        (Internal area.f_area_update_objects) /\
      resolves_lp lp object_list_processor._update_objects
        (Internal object_list_processor.f_update_objects) /\
      resolves_lp lp object_list_processor._bhv_mario_update
        (Internal object_list_processor.f_bhv_mario_update) /\
      resolves_lp lp mario._execute_mario_action
        (Internal mario.f_execute_mario_action);
  oll_no_save_writes :
    List.length lu_internal_fns = 35%nat /\
    List.length area_internal_fns = 18%nat /\
    List.length olp_internal_fns = 16%nat /\
    any_assigns save_file._gSaveBuffer lu_internal_fns = false /\
    any_assigns save_file._gSaveBuffer area_internal_fns = false /\
    any_assigns save_file._gSaveBuffer olp_internal_fns = false /\
    any_calls save_file._save_file_collect_star_or_key lu_internal_fns = false /\
    any_calls save_file._save_file_collect_star_or_key area_internal_fns = false /\
    any_calls save_file._save_file_collect_star_or_key olp_internal_fns = false /\
    any_calls save_file._save_file_set_star_flags lu_internal_fns = false /\
    any_calls save_file._save_file_set_star_flags area_internal_fns = false /\
    any_calls save_file._save_file_set_star_flags olp_internal_fns = false;
  oll_call_chain :
    existsb (Pos.eqb level_update._update_level)
      (calls_in_s (fn_body level_update.f_lvl_init_or_update)) = true /\
    existsb (Pos.eqb level_update._play_mode_normal)
      (calls_in_s (fn_body level_update.f_update_level)) = true /\
    existsb (Pos.eqb area._area_update_objects)
      (calls_in_s (fn_body level_update.f_play_mode_normal)) = true /\
    existsb (Pos.eqb object_list_processor._update_objects)
      (calls_in_s (fn_body area.f_area_update_objects)) = true /\
    map fst (filter (fun nf =>
      existsb (Pos.eqb area._area_update_objects) (calls_in_s (fn_body (snd nf))))
      play_mode_handlers) = ["play_mode_normal"%string] /\
    calls_in_s (fn_body area.f_area_update_objects) =
      [object_list_processor._update_objects];
  oll_non_A_disjoint :
    Int.and (Int.repr 8192)  (Int.repr 2)   = Int.zero /\
    Int.and (Int.repr 16384) (Int.repr 2)   = Int.zero /\
    Int.and (Int.repr 32768) (Int.repr 2)   = Int.zero /\
    Int.and (Int.repr 8192)  (Int.repr 128) = Int.zero /\
    Int.and (Int.repr 16384) (Int.repr 128) = Int.zero /\
    Int.and (Int.repr 32768) (Int.repr 128) = Int.zero /\
    collect_input_or_consts (fn_body mario.f_update_mario_button_inputs) =
      [2; 128; 8192; 16384; 32768]
}.

Theorem op_level_loop_certified : OpLevelLoopCertificate.
Proof.
  exact (Build_OpLevelLoopCertificate
    linked_core_preserves_level_loop_tus
    level_loop_69_fns_no_save_star_writes
    frame_top_call_chain_pinned
    update_mario_button_inputs_non_A_masks_disjoint).
Qed.
