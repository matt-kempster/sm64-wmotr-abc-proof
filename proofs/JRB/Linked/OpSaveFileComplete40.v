(* OpSaveFileComplete40.v -- Complete 40/40 `save_file.prog` Closure &
   Discharge of `OpSaveChainAndFraming.save_file_non_star3_contract` *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  save_file math_util mario object_list_processor object_collision
  surface_load platform_displacement.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpJRBGlueDischarge OpSaveBufferExclusivity
  OpOutsideSaveCore OpOutsideSaveMutatorsA OpOutsideSaveEeprom OpOutsideSaveEval
  OpSaveChainAndFraming OpMarioHitboxSync OpSaveFileRestA OpSaveFileRestB.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Exact 40/40 Enumeration & `vm_compute` Pointer-Safety Audit          *)
(* ======================================================================= *)

Definition save_file_all40_fns : list (ident * function) :=
  [ (save_file._stub_save_file_1, save_file.f_stub_save_file_1);
    (save_file._read_eeprom_data, save_file.f_read_eeprom_data);
    (save_file._write_eeprom_data, save_file.f_write_eeprom_data);
    (save_file._calc_checksum, save_file.f_calc_checksum);
    (save_file._verify_save_block_signature, save_file.f_verify_save_block_signature);
    (save_file._add_save_block_signature, save_file.f_add_save_block_signature);
    (save_file._restore_main_menu_data, save_file.f_restore_main_menu_data);
    (save_file._save_main_menu_data, save_file.f_save_main_menu_data);
    (save_file._wipe_main_menu_data, save_file.f_wipe_main_menu_data);
    (save_file._get_coin_score_age, save_file.f_get_coin_score_age);
    (save_file._set_coin_score_age, save_file.f_set_coin_score_age);
    (save_file._touch_coin_score_age, save_file.f_touch_coin_score_age);
    (save_file._touch_high_score_ages, save_file.f_touch_high_score_ages);
    (save_file._restore_save_file_data, save_file.f_restore_save_file_data);
    (save_file._save_file_do_save, save_file.f_save_file_do_save);
    (save_file._save_file_erase, save_file.f_save_file_erase);
    (save_file._save_file_copy, save_file.f_save_file_copy);
    (save_file._save_file_load_all, save_file.f_save_file_load_all);
    (save_file._save_file_reload, save_file.f_save_file_reload);
    (save_file._save_file_collect_star_or_key, save_file.f_save_file_collect_star_or_key);
    (save_file._save_file_exists, save_file.f_save_file_exists);
    (save_file._save_file_get_max_coin_score, save_file.f_save_file_get_max_coin_score);
    (save_file._save_file_get_course_star_count, save_file.f_save_file_get_course_star_count);
    (save_file._save_file_get_total_star_count, save_file.f_save_file_get_total_star_count);
    (save_file._save_file_set_flags, save_file.f_save_file_set_flags);
    (save_file._save_file_clear_flags, save_file.f_save_file_clear_flags);
    (save_file._save_file_get_flags, save_file.f_save_file_get_flags);
    (save_file._save_file_get_star_flags, save_file.f_save_file_get_star_flags);
    (save_file._save_file_set_star_flags, save_file.f_save_file_set_star_flags);
    (save_file._save_file_get_course_coin_score, save_file.f_save_file_get_course_coin_score);
    (save_file._save_file_is_cannon_unlocked, save_file.f_save_file_is_cannon_unlocked);
    (save_file._save_file_set_cannon_unlocked, save_file.f_save_file_set_cannon_unlocked);
    (save_file._save_file_set_cap_pos, save_file.f_save_file_set_cap_pos);
    (save_file._save_file_get_cap_pos, save_file.f_save_file_get_cap_pos);
    (save_file._save_file_set_sound_mode, save_file.f_save_file_set_sound_mode);
    (save_file._save_file_get_sound_mode, save_file.f_save_file_get_sound_mode);
    (save_file._save_file_move_cap_to_default_location, save_file.f_save_file_move_cap_to_default_location);
    (save_file._disable_warp_checkpoint, save_file.f_disable_warp_checkpoint);
    (save_file._check_if_should_set_warp_checkpoint, save_file.f_check_if_should_set_warp_checkpoint);
    (save_file._check_warp_checkpoint, save_file.f_check_warp_checkpoint) ].

Definition save_file_all40_ids : list ident := map fst save_file_all40_fns.

Definition save_file_closed_callees : list ident :=
  save_file_all40_ids ++
  [ save_file._bzero; save_file._bcopy; save_file._osEepromLongRead;
    save_file._osEepromLongWrite; save_file._set_sound_mode;
    save_file._vec3s_copy; save_file._vec3s_set ].

Definition is_int_type (ty : type) : bool :=
  match ty with Tint _ _ _ => true | _ => false end.

Definition is_int_or_void_type (ty : type) : bool :=
  match ty with Tvoid | Tint _ _ _ => true | _ => false end.

Definition sf_int_ids (fn : function) : list ident :=
  map fst (filter (fun p => is_int_type (snd p)) (fn_params fn ++ fn_temps fn)).

Fixpoint sf_expr_no_blk (ids : list ident) (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Esizeof _ _ | Ealignof _ _ => true
  | Etempvar id _ => existsb (Pos.eqb id) ids
  | Evar _ ty | Ederef _ ty | Efield _ _ ty => is_int_type ty
  | Eunop op e1 _ => match op with Onotbool => true | _ => sf_expr_no_blk ids e1 end
  | Ebinop op e1 e2 _ =>
      match op with
      | Oeq | One | Olt | Ogt | Ole | Oge => true
      | Osub => match typeof e1, typeof e2 with
                | Tpointer _ _, Tpointer _ _ => true
                | _, _ => sf_expr_no_blk ids e1 && sf_expr_no_blk ids e2
                end
      | _ => sf_expr_no_blk ids e1 && sf_expr_no_blk ids e2
      end
  | Ecast e1 _ => sf_expr_no_blk ids e1
  | Eaddrof _ _ => false
  end.

Fixpoint sf_args_int_ok (ids : list ident) (es : list expr) (tys : list type) : bool :=
  match es, tys with
  | nil, nil => true
  | e :: er, t :: tr => (if is_int_type t then sf_expr_no_blk ids e else true) && sf_args_int_ok ids er tr
  | _, _ => false
  end.

Fixpoint sf_stmt_no_ptr_leak (ids : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn None => true
  | Sreturn (Some e) => sf_expr_no_blk ids e
  | Sset id rhs => if existsb (Pos.eqb id) ids then sf_expr_no_blk ids rhs else true
  | Sassign lhs rhs => is_int_type (typeof lhs) && sf_expr_no_blk ids rhs
  | Scall _ (Evar fid (Tfunction tys _ _)) args =>
      existsb (Pos.eqb fid) save_file_closed_callees && sf_args_int_ok ids args tys
  | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => sf_stmt_no_ptr_leak ids a && sf_stmt_no_ptr_leak ids b
  | Slabel _ a => sf_stmt_no_ptr_leak ids a
  | Sswitch _ ls => sf_ls_no_ptr_leak ids ls
  end
with sf_ls_no_ptr_leak (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => sf_stmt_no_ptr_leak ids a && sf_ls_no_ptr_leak ids r end.

Definition sf_fn_no_ptr_leak (nf : ident * function) : bool :=
  let fn := snd nf in
  is_int_or_void_type (fn_return fn) &&
  forallb (fun v => negb (existsb (Pos.eqb (fst v)) save_file_closed_callees)) (fn_vars fn) &&
  sf_stmt_no_ptr_leak (sf_int_ids fn) (fn_body fn).

Theorem save_file_all40_exact_and_no_ptr_leak :
  OpSaveBufferExclusivity.prog_internal_fns_ex save_file.prog = save_file_all40_fns /\
  List.length save_file_all40_fns = 40%nat /\
  forallb sf_fn_no_ptr_leak save_file_all40_fns = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 2. Universal `ClightBigstep` Pointer-Non-Leakage Across All 40 Fns      *)
(* ======================================================================= *)

(** Honest hardware-ABI non-leakage contract for the 5 libc/N64-OS externals
    called inside `save_file.prog` (`bzero`, `bcopy`, `osEepromLongRead`,
    `osEepromLongWrite`, `set_sound_mode`): none store a `Vptr b_save _`
    pointer into memory or return one. *)
Definition save_file_extcall_no_ptr_leak (ge : genv) (b_save : block) : Prop :=
  (forall name sg vargs m t vres m',
     In name ["bzero"%string; "bcopy"%string; "osEepromLongRead"%string;
              "osEepromLongWrite"%string; "set_sound_mode"%string] ->
     Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
     external_call (EF_external name sg) ge vargs m t vres m' ->
     mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres) /\
  (forall sg va mx tr vr my,
     external_call (EF_external "osEepromLongRead"%string sg) ge va mx tr vr my ->
     Mem.unchanged_on (fun b _ => b <> b_save) mx my /\
     (JRBTopSpec.spec_all4_jrb_star3_bit0 b_save mx -> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save my)) /\
  (forall sg va mx tr vr my,
     external_call (EF_external "set_sound_mode"%string sg) ge va mx tr vr my ->
     Mem.unchanged_on (fun b _ => b = b_save) mx my).

Local Lemma sfc_sem_unary_no_blk : forall b0 op v1 t1 m v,
  val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op;
    unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.

Local Lemma sfc_sem_binary_no_blk : forall b0 ge op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod,
           sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift in Hb;
    unfold sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
    repeat match goal with
    | |- val_no_blk _ (match ?x with _ => _ end) => destruct x
    | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.

Local Lemma sfc_sem_notbool_no_blk : forall b0 v1 t1 m v, sem_unary_operation Onotbool v1 t1 m = Some v -> val_no_blk b0 v.
Proof. intros b0 v1 t1 m v Hu; unfold sem_unary_operation, sem_notbool in Hu; destruct (bool_val v1 t1 m) as [[|]|]; inv Hu; exact I. Qed.

Local Lemma sfc_sem_cmp_no_blk : forall b0 c v1 t1 v2 t2 m v, sem_cmp c v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 c v1 t1 v2 t2 m v H; unfold sem_cmp, cmp_ptr, sem_binarith in H;
    repeat match goal with
    | H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0
    | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0
    | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H0 : (if ?c0 then _ else _) = Some _ |- _ => destruct c0 end;
    unfold Val.of_bool, Val.of_optbool;
    repeat match goal with |- val_no_blk _ (if ?c0 then _ else _) => destruct c0 | |- val_no_blk _ (match ?x with _ => _ end) => destruct x end; exact I.
Qed.

Local Lemma sfc_sem_sub_ptr_no_blk : forall b0 ge v1 ty1 a1 v2 ty2 a2 m v,
  sem_binary_operation ge Osub v1 (Tpointer ty1 a1) v2 (Tpointer ty2 a2) m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge v1 ty1 a1 v2 ty2 a2 m v H; unfold sem_binary_operation, sem_sub, classify_sub in H;
    destruct v1, v2; cbn in H; repeat match goal with
    | H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0
    | H0 : (if ?c0 then _ else _) = Some _ |- _ => destruct c0 end;
    unfold Vptrofs; destruct Archi.ptr64; exact I.
Qed.

Local Lemma sfc_encode_mint16_no_blk : forall b0 v mv,
  In mv (encode_val Mint16signed v) -> memval_no_blk b0 mv.
Proof.
  intros b0 v mv Hin; destruct v; cbn in Hin;
    repeat (destruct Hin as [<- | Hin]; [exact I |]); contradiction.
Qed.

Local Lemma sfc_eval_expr_no_blk :
  forall ge e le m b0 ids a v,
    mem_no_blk_ptr b0 m ->
    (forall id v0, In id ids -> le ! id = Some v0 -> val_no_blk b0 v0) ->
    eval_expr ge e le m a v -> sf_expr_no_blk ids a = true -> val_no_blk b0 v.
Proof.
  intros ge e le m b0 ids a v Hm Hle Hex; induction Hex; cbn [sf_expr_no_blk]; intro Hsf;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - apply existsb_exists in Hsf as (x & Hx & Heq); apply Pos.eqb_eq in Heq; subst; exact (Hle _ _ Hx H).
  - destruct op; try (eapply sfc_sem_unary_no_blk; [exact (IHHex Hsf) | exact H]).
    exact (sfc_sem_notbool_no_blk _ _ _ _ _ H).
  - destruct op; try (apply andb_prop in Hsf as [H1 H2]; eapply sfc_sem_binary_no_blk; [exact (IHHex1 H1) | exact (IHHex2 H2) | exact H]);
      try (exact (sfc_sem_cmp_no_blk _ _ _ _ _ _ _ _ H)).
    destruct (typeof a1) eqn:Et1, (typeof a2) eqn:Et2;
      try (apply andb_prop in Hsf as [H1 H2]; eapply sfc_sem_binary_no_blk; [exact (IHHex1 H1) | exact (IHHex2 H2) | exact H]).
    exact (sfc_sem_sub_ptr_no_blk _ _ _ _ _ _ _ _ _ _ H).
  - eapply osr_sem_cast_no_blk; [exact (IHHex Hsf) | exact H].
  - inv H; cbn [sf_expr_no_blk typeof] in *;
      lazymatch type of Hsf with is_int_type ?t = true =>
        destruct t as [| sz sg att0 | | | | | | |]; try discriminate;
        destruct sz; try destruct sg; (eapply osr_deref_loc_value_no_blk in H0; [exact H0 | exact Hm | reflexivity])
      end.
Qed.

Local Lemma sfc_blocks_of_singleton :
  forall ge id b ty, blocks_of_env ge (PTree.set id (b, ty) empty_env) = [(b, 0, sizeof ge ty)].
Proof.
  intros ge id b ty; unfold blocks_of_env.
  assert (He : PTree.elements (PTree.set id (b, ty) empty_env) = [(id, (b, ty))]).
  { pose proof (PTree.elements_correct (PTree.set id (b, ty) empty_env) id (PTree.gss id (b, ty) empty_env)) as Hin.
    pose proof (PTree.elements_keys_norepet (PTree.set id (b, ty) empty_env)) as Hnr.
    destruct (PTree.elements (PTree.set id (b, ty) empty_env)) as [| [k v] rest] eqn:Ee; [inversion Hin |].
    pose proof (PTree.elements_complete (PTree.set id (b, ty) empty_env) k v ltac:(rewrite Ee; left; reflexivity)) as Hk.
    destruct (Pos.eq_dec k id) as [-> | Hne]; [| rewrite PTree.gso in Hk by assumption; unfold empty_env in Hk; rewrite PTree.gempty in Hk; discriminate].
    rewrite PTree.gss in Hk; inv Hk; f_equal; destruct rest as [| [k2 v2] r2]; [reflexivity |].
    pose proof (PTree.elements_complete (PTree.set id (b, ty) empty_env) k2 v2 ltac:(rewrite Ee; right; left; reflexivity)) as Hk2.
    destruct (Pos.eq_dec k2 id) as [-> | Hne2]; [inv Hnr; exfalso; apply H1; left; reflexivity | rewrite PTree.gso in Hk2 by assumption; unfold empty_env in Hk2; rewrite PTree.gempty in Hk2; discriminate]. }
  rewrite He; reflexivity.
Qed.

(** Both `math_util.f_vec3s_copy` and `math_util.f_vec3s_set` unconditionally preserve
    `Mem.valid_block`, `mem_no_blk_ptr`, and `val_no_blk b_save vres` for ANY `vargs`! *)
Lemma op_vec3s_both_preserve_no_blk :
  forall ge m b_save f vargs t m' vres,
    (f = math_util.f_vec3s_copy \/ f = math_util.f_vec3s_set) ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres.
Proof.
  intros ge m b_save f vargs t m' vres Hf Hvb Hm Hfc.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hloc_sz : sizeof ge (tptr tshort) = 4) by (cbn [sizeof tptr]; rewrite ?obj_ptr64_false; reflexivity).
  assert (Hgo : forall b_loc m_al leA mA leB outA,
    Mem.alloc m 0 4 = (m_al, b_loc) ->
    exec_stmt function_entry2 ge (PTree.set math_util._dest (b_loc, tptr tshort) empty_env) leA m_al (fn_body f) t leB mA outA ->
    outcome_result_value outA (tptr tvoid) vres mA ->
    Mem.free mA b_loc 0 4 = Some m' ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres).
  { intros b_loc m_al leA mA leB outA Hal Hex Horv Efr.
    assert (Hne_loc : b_loc <> b_save) by (intro E; subst; eapply Mem.fresh_block_alloc; eassumption).
    set (Inv := fun (_ : temp_env) (mx : mem) =>
      Mem.valid_block mx b_save /\
      (forall b o n bs mv, b <> b_loc -> Mem.loadbytes mx b o n = Some bs -> In mv bs -> memval_no_blk b_save mv) /\
      (forall o, Mem.perm mx b_loc o Cur Readable -> 0 <= o < 4)).
    assert (Hinv : Inv leB mA).
    { eapply (exec_stmt_inv ge (PTree.set math_util._dest (b_loc, tptr tshort) empty_env) Inv
        (fun _ _ => True)
        (fun lhs rhs => lhs = Evar math_util._dest (tptr tshort) \/ (typeof lhs = tshort /\ typeof rhs = tshort))
        (fun _ _ _ => False));
        [ exact (fun _ _ _ _ _ H _ _ => H) | | intros; contradiction | exact Hex | | ].
      - intros le mx lhs rhs b o bf v v' my (HvX & HnbX & HlpX) [-> | [Htl Htr]] Hl _ Hc Ha.
        + inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate].
          inv Ha; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tptr] in E; try discriminate; injection E as <- end; unfold Mem.storev in *.
          lazymatch goal with Hst : Mem.store _ mx b_loc _ _ = Some my |- _ =>
            split; [eapply Mem.store_valid_block_1; eassumption | split;
              [ intros b0 o0 n bs mv Hne Hlb Hin; rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst _ _ _ (or_introl Hne)) in Hlb; exact (HnbX _ _ _ _ _ Hne Hlb Hin)
              | intros o0 Hp; exact (HlpX o0 (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp)) ]] end.
        + rewrite Htl, Htr in Hc; rewrite Htl in Ha.
          assert (Hst_step : forall ch v0,
            (forall mv, In mv (encode_val ch v0) -> memval_no_blk b_save mv) ->
            Mem.store ch mx b (Ptrofs.unsigned o) v0 = Some my ->
            Mem.valid_block my b_save /\
            (forall b0 o0 n bs mv, b0 <> b_loc -> Mem.loadbytes my b0 o0 n = Some bs -> In mv bs -> memval_no_blk b_save mv) /\
            (forall o0, Mem.perm my b_loc o0 Cur Readable -> 0 <= o0 < 4)).
          { intros ch v0 Henc Hst.
            split; [eapply Mem.store_valid_block_1; eassumption | split;
              [ intros b0 o0 n bs mv Hne Hlb Hin;
                destruct (peq b0 b) as [-> | Hneb]; [| rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst _ _ _ (or_introl Hneb)) in Hlb; exact (HnbX _ _ _ _ _ Hne Hlb Hin)];
                pose proof (Mem.store_storebytes _ _ _ _ _ _ Hst) as Hsb;
                assert (Hin1 : exists o1, o0 <= o1 < o0 + n /\ Mem.loadbytes my b o1 1 = Some [mv]);
                [ destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |];
                  destruct (In_nth_error _ _ Hin) as [k Hk]; pose proof (nth_error_Some bs k) as Hkl; assert (Hklt : (k < length bs)%nat) by (apply Hkl; congruence);
                  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen;
                  exists (o0 + Z.of_nat k); split; [lia |];
                  replace n with (Z.of_nat k + (1 + (n - Z.of_nat k - 1))) in Hlb by lia;
                  destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (bA & bB & HA & HB & Eab);
                  destruct (Mem.loadbytes_split _ _ _ _ _ _ HB ltac:(lia) ltac:(lia)) as (bM & bR & HM & _ & Emr);
                  pose proof (Mem.loadbytes_length _ _ _ _ _ HA) as HlA; pose proof (Mem.loadbytes_length _ _ _ _ _ HM) as HlM;
                  subst; rewrite nth_error_app2 in Hk by lia; replace (k - length bA)%nat with 0%nat in Hk by lia; destruct bM as [| m0 [|]]; cbn in *; try lia; inv Hk; exact HM
                | destruct Hin1 as (o1 & _ & Ho1); set (ow := Ptrofs.unsigned o) in *;
                  destruct (Z_lt_ge_dec o1 ow) as [Hlt | Hge];
                  [ rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b o1 1 ltac:(lia) ltac:(right; left; lia)) in Ho1; exact (HnbX _ _ _ _ _ Hne Ho1 (or_introl eq_refl))
                  | destruct (Z_lt_ge_dec o1 (ow + Z.of_nat (length (encode_val ch v0)))) as [Hmid | Hhi];
                    [ pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hsm;
                      replace (Z.of_nat (length (encode_val ch v0))) with ((o1 - ow) + (1 + (ow + Z.of_nat (length (encode_val ch v0)) - o1 - 1))) in Hsm by lia;
                      destruct (Mem.loadbytes_split _ _ _ _ _ _ Hsm ltac:(lia) ltac:(lia)) as (l1 & l23 & _ & H23 & E1); replace (ow + (o1 - ow)) with o1 in H23 by lia;
                      destruct (Mem.loadbytes_split _ _ _ _ _ _ H23 ltac:(lia) ltac:(lia)) as (l2 & l3 & Hl2 & _ & E2);
                      rewrite Ho1 in Hl2; injection Hl2 as <-; apply Henc; rewrite E1, E2; apply in_or_app; right; left; reflexivity
                    | rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b o1 1 ltac:(lia) ltac:(right; right; lia)) in Ho1; exact (HnbX _ _ _ _ _ Hne Ho1 (or_introl eq_refl)) ] ] ]
              | intros o0 Hp; exact (HlpX o0 (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp)) ]]. }
          inv Ha; [| cbn [access_mode tshort] in *; discriminate |].
          -- lazymatch goal with E : access_mode _ = _ |- _ => cbn [access_mode tshort] in E; injection E as <- end; unfold Mem.storev in *.
             eapply Hst_step; [exact (sfc_encode_mint16_no_blk b_save v') | eassumption].
          -- lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end; unfold Mem.storev in *.
             lazymatch goal with Hst : Mem.store ?ch mx b _ (Vint ?n0) = Some my |- _ =>
               exact (Hst_step ch (Vint n0) (fun mv Hin => osr_encode_val_no_blk b_save ch (Vint n0) mv I Hin) Hst) end.
      - destruct Hf as [-> | ->]; cbn [fn_body math_util.f_vec3s_copy math_util.f_vec3s_set stmt_ok]; repeat split; try exact I;
          first [ left; reflexivity | right; split; reflexivity ].
      - split; [eapply Mem.valid_block_alloc; eassumption | split;
          [ intros b0 o0 n bs mv _ Hlb Hin; exact (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Hal _ _ _ _ _ Hlb Hin)
          | intros o0 Hp; exact (Mem.perm_alloc_3 _ _ _ _ _ Hal _ _ _ Hp) ]]. }
    destruct Hinv as (Hv2 & Hnb2 & Hlp2).
    split; [eapply Mem.valid_block_free_1; eassumption | split].
    - intros b0 o0 n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
      assert (Hne0 : b0 <> b_loc).
      { intro E; subst b0; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o0 ltac:(lia)) as Hpr;
        exact (Mem.perm_free_2 _ _ _ _ _ Efr o0 Cur Readable (Hlp2 o0 (Mem.perm_free_3 _ _ _ _ _ Efr _ _ _ _ Hpr)) Hpr). }
      exact (Hnb2 _ _ _ _ _ Hne0 (Mem.loadbytes_free_2 _ _ _ _ _ Efr _ _ _ _ Hlb) Hin).
    - destruct Hf as [-> | ->]; cbn [fn_body math_util.f_vec3s_copy math_util.f_vec3s_set] in Hex;
        repeat (apply exec_seq_inv in Hex as [(? & ? & ? & ? & _ & _ & Hex) | [Hne Hs]];
                [| exfalso; repeat (apply exec_seq_inv in Hs as [(? & ? & ? & ? & _ & _ & Hs) | [_ Hs]]);
                   first [ destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (Hne Ho)
                         | destruct (exec_assign_inv Hs) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (Hne Ho) ] ]);
        inv Hex; lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ =>
          inv He; [lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate] end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        cbn in Horv; destruct Horv as [_ Hcast]; inv Hcast; exact Hne_loc. }
  destruct Hf as [-> | ->];
    lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [fn_vars math_util.f_vec3s_copy math_util.f_vec3s_set] in Hal; inv Hal;
      lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2 end end;
    rewrite Hloc_sz in *;
    lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
      rewrite sfc_blocks_of_singleton, Hloc_sz in Hfr; cbn [Mem.free_list] in Hfr;
      destruct (Mem.free m2 _ _ _) as [m_fr|] eqn:Efr; [inv Hfr | discriminate] end;
    eapply Hgo; eassumption.
Qed.

Local Lemma sfc_ls_no_ptr_select : forall ids n ls,
  sf_ls_no_ptr_leak ids ls = true -> sf_stmt_no_ptr_leak ids (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall ids l, sf_ls_no_ptr_leak ids l = true -> sf_stmt_no_ptr_leak ids (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros ids n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, sf_ls_no_ptr_leak ids l = true -> sf_ls_no_ptr_leak ids (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => sf_ls_no_ptr_leak ids l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc] | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma sfc_alloc_vars_no_blk : forall ge b0 e m vars e' m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> (forall id b ty, e ! id = Some (b, ty) -> b <> b0) ->
  alloc_variables ge e m vars e' m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ (forall id b ty, e' ! id = Some (b, ty) -> b <> b0).
Proof.
  intros ge b0 e m vars e' m' Hvb Hm He Hal; induction Hal; [auto |].
  assert (Hne : b1 <> b0) by (intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)).
  apply IHHal; [eapply Mem.valid_block_alloc; eassumption | eapply osr_mem_alloc_no_blk; eassumption |].
  intros id2 b2 ty2 Eg; destruct (peq id2 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hne | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg)].
Qed.

Local Lemma sfc_alloc_vars_no_callee : forall ge e m vars e' m',
  (forall id b ty, e ! id = Some (b, ty) -> ~ In id save_file_closed_callees) ->
  (forall id ty, In (id, ty) vars -> ~ In id save_file_closed_callees) ->
  alloc_variables ge e m vars e' m' ->
  forall id b ty, e' ! id = Some (b, ty) -> ~ In id save_file_closed_callees.
Proof.
  intros ge e m vars e' m' He Hv Hal; induction Hal; [exact He |].
  apply IHHal; [| intros id0 ty0 Hin; exact (Hv id0 ty0 (or_intror Hin))].
  intros id0 b0 ty0 Eg; destruct (peq id0 id) as [-> | Hn];
    [ rewrite PTree.gss in Eg; inv Eg; exact (Hv id _ (or_introl eq_refl))
    | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg) ].
Qed.

Local Lemma sfc_free_list_no_blk : forall b0 l m m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' -> Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hvb Hm Hne Hfr; cbn in Hfr; [inv Hfr; auto |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  apply (IH m1 m'); [eapply Mem.valid_block_free_1; eassumption | eapply osr_mem_free_no_blk; eassumption | intros; eapply Hne; right; eassumption | exact Hfr].
Qed.

Local Lemma sfc_bind_params_int_no_blk :
  forall b0 ps vargs le0 le1 ids,
    (forall id v, In id ids -> le0 ! id = Some v -> val_no_blk b0 v) ->
    (forall id ty, In (id, ty) ps -> In id ids -> is_int_type ty = true) ->
    Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vargs ->
    bind_parameter_temps ps vargs le0 = Some le1 ->
    forall id v, In id ids -> le1 ! id = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ps; induction ps as [| [pid pty] pr IH]; intros vargs le0 le1 ids Hle Hsub Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
    [inv Hbp; exact Hle |].
  inversion Hfa as [| ? ? ? ? Hhd Htl]; subst; eapply IH; [| intros id0 ty0 Hin0; apply Hsub; right; exact Hin0 | exact Htl | exact Hbp].
  intros id0 v0 Hin0 Eg; destruct (peq id0 pid) as [-> | Hn];
    [ rewrite PTree.gss in Eg; inv Eg; exact (Hhd (Hsub _ _ (or_introl eq_refl) Hin0))
    | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin0 Eg) ].
Qed.

Local Lemma sfc_create_undef_no_blk : forall b0 ts id v, (create_undef_temps ts) ! id = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ts; induction ts as [| [k t] r IH]; intros id v Eg; cbn in Eg; [rewrite PTree.gempty in Eg; discriminate |].
  destruct (peq id k) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact I | rewrite PTree.gso in Eg by exact Hn; exact (IH _ _ Eg)].
Qed.

Local Lemma sfc_sf_int_ids_only_int :
  forall fn id ty,
    list_norepet (var_names (fn_params fn)) ->
    list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)) ->
    In (id, ty) (fn_params fn) -> In id (sf_int_ids fn) -> is_int_type ty = true.
Proof.
  intros fn id ty Hnr Hdis Hin Hid; unfold sf_int_ids in Hid; apply in_map_iff in Hid as ([k tk] & Ek & Hf); cbn in Ek; subst k.
  apply filter_In in Hf as [Hin2 Hint]; cbn in Hint; apply in_app_iff in Hin2 as [Hp | Ht].
  - assert (Etk : tk = ty).
    { clear Hdis Hint; revert Hnr Hin Hp; induction (fn_params fn) as [| [a ta] r IH]; intros Hnr H1 H2; [contradiction |].
      inv Hnr; destruct H1 as [E1 | H1], H2 as [E2 | H2]; try (inv E1; inv E2; reflexivity); auto.
      - inv E1; exfalso; apply H3; apply in_map_iff; exists (id, tk); auto.
      - inv E2; exfalso; apply H3; apply in_map_iff; exists (id, ty); auto. }
    subst tk; exact Hint.
  - exfalso; eapply Hdis; [apply in_map_iff; exists (id, ty); auto | apply in_map_iff; exists (id, tk); auto | reflexivity].
Qed.

Local Lemma sfc_args_int_ok_eval :
  forall ge e le m b0 ids al tys vargs,
    mem_no_blk_ptr b0 m ->
    (forall id v, In id ids -> le ! id = Some v -> val_no_blk b0 v) ->
    eval_exprlist ge e le m al tys vargs -> sf_args_int_ok ids al tys = true ->
    Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b0 v) tys vargs.
Proof.
  intros ge e le m b0 ids al tys vargs Hm Hle Hex; induction Hex; cbn [sf_args_int_ok]; intro Hok; try discriminate; [constructor |].
  apply andb_prop in Hok as [H1 H2]; constructor; [| exact (IHHex H2)].
  intro Hint; rewrite Hint in H1; eapply osr_sem_cast_no_blk; [exact (sfc_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle H H1) | exact H0].
Qed.

Local Lemma sfc_forall2_type_of_params : forall b0 ps vargs,
  Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b0 v) (type_of_params ps) vargs ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vargs.
Proof.
  induction ps as [| [id ty] r IH]; intros vargs H; cbn in H; inv H; constructor; auto.
Qed.

Local Lemma sfc_forall_to_forall2_params : forall b0 ps vargs le0 le1,
  Forall (val_no_blk b0) vargs ->
  bind_parameter_temps ps vargs le0 = Some le1 ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vargs.
Proof.
  intros b0 ps; induction ps as [| [id ty] r IH]; intros vargs le0 le1 Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
    [constructor | inversion Hfa as [| ? ? Hhd Htl]; subst; constructor; [intros _; exact Hhd | eapply IH; eassumption]].
Qed.

Local Lemma sfc_closed_callee_resolve :
  forall lp fid b fd,
    jrb_linked_core lp -> In fid save_file_closed_callees ->
    Genv.find_symbol (globalenv lp) fid = Some b -> Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    (exists fn, In (fid, fn) save_file_all40_fns /\ fd = Internal fn) \/
    fd = Internal math_util.f_vec3s_copy \/ fd = Internal math_util.f_vec3s_set \/
    (exists name sg ta tr cc,
       In name ["bzero"%string; "bcopy"%string; "osEepromLongRead"%string; "osEepromLongWrite"%string; "set_sound_mode"%string] /\
       fd = External (EF_external name sg) ta tr cc).
Proof.
  intros lp fid b fd Hcore Hin Hsym Hff.
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as
    (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as
    (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18 & S19 & S20 & Svc & Svs).
  destruct (jrb_core_resolves_save_exts lp Hcore) as ((b1 & Hs1 & Hf1) & (b2 & Hs2 & Hf2) & (b3 & Hs3 & Hf3)).
  destruct (jrb_core_resolves_save_exts_extra lp Hcore) as ((b4 & Hs4 & Hf4) & (b5 & Hs5 & Hf5)).
  assert (Hres : forall id f0, resolves_lp lp id (Internal f0) -> fid = id -> fd = Internal f0)
    by (intros id f0 (b0 & Hs0 & Hf0) ->; rewrite Hs0 in Hsym; inv Hsym; cbn [Genv.find_funct] in Hf0; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [rewrite Hf0 in Hff; inv Hff; reflexivity | contradiction]).
  unfold save_file_closed_callees, save_file_all40_ids, save_file_all40_fns in Hin; cbn [map fst app In] in Hin.
  repeat (destruct Hin as [<- | Hin];
    [ first
      [ right; left; exact (Hres _ _ Svc eq_refl)
      | right; right; left; exact (Hres _ _ Svs eq_refl)
      | right; right; right; do 5 eexists; split; [| rewrite Hs1 in Hsym; inv Hsym; rewrite Hf1 in Hff; inv Hff; reflexivity]; simpl; tauto
      | right; right; right; do 5 eexists; split; [| rewrite Hs2 in Hsym; inv Hsym; rewrite Hf2 in Hff; inv Hff; reflexivity]; simpl; tauto
      | right; right; right; do 5 eexists; split; [| rewrite Hs3 in Hsym; inv Hsym; rewrite Hf3 in Hff; inv Hff; reflexivity]; simpl; tauto
      | right; right; right; do 5 eexists; split; [| rewrite Hs4 in Hsym; inv Hsym; rewrite Hf4 in Hff; inv Hff; reflexivity]; simpl; tauto
      | right; right; right; do 5 eexists; split; [| rewrite Hs5 in Hsym; inv Hsym; rewrite Hf5 in Hff; inv Hff; reflexivity]; simpl; tauto
      | lazymatch goal with |- context [In (?id0, _)] =>
          lazymatch goal with H : resolves_lp lp id0 (Internal ?f0) |- _ =>
            left; exists f0; split; [unfold save_file_all40_fns; cbn [In]; repeat (first [left; reflexivity | right]) | exact (Hres _ _ H eq_refl)]
          end end ] | ]);
  contradiction.
Qed.

(** **MAIN POINTER-NON-LEAKAGE THEOREM (`op_save_file_all40_preserve_mem_no_blk_and_ret`)**:
    PROVES via ONE mutual `ClightBigstep.eval_funcall_ind2` induction that ALL 40/40
    functions of `save_file.prog` preserve `Mem.valid_block`, `mem_no_blk_ptr b_save`,
    and `val_no_blk b_save vres`! *)
Theorem op_save_file_all40_preserve_mem_no_blk_and_ret :
  forall lp b_save,
    jrb_linked_core lp ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    forall fid fn vargs m t m' vres,
      In (fid, fn) save_file_all40_fns ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
      Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs ->
      eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres.
Proof.
  intros lp b_save Hcore Hext.
  set (ge := globalenv lp) in *.
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
    ((exists fid fn, In (fid, fn) save_file_all40_fns /\ fd = Internal fn /\
        Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs) \/
     fd = Internal math_util.f_vec3s_copy \/ fd = Internal math_util.f_vec3s_set \/
     (exists name sg ta tr cc,
        In name ["bzero"%string; "bcopy"%string; "osEepromLongRead"%string; "osEepromLongWrite"%string; "set_sound_mode"%string] /\
        fd = External (EF_external name sg) ta tr cc)) ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres).
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    forall ids,
      sf_stmt_no_ptr_leak ids s = true ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
      (forall id v, In id ids -> le ! id = Some v -> val_no_blk b_save v) ->
      (forall id b ty, e ! id = Some (b, ty) -> b <> b_save /\ ~ In id save_file_closed_callees) ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      (forall id v, In id ids -> le' ! id = Some v -> val_no_blk b_save v) /\
      match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end).
  assert (Hmut : (forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres)).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_fc P_st; cbn beta.
    - (* Sskip *) intros; repeat split; auto.
    - (* Sassign *)
      intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [Hty1 Hr2].
      assert (Hv : val_no_blk b_save v)
        by (eapply osr_sem_cast_no_blk; [exact (sfc_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hr2) | exact Hca]).
      revert Hty1 Ha; destruct (typeof a1) as [| sz sg a0 | | | | | | |]; intros Hty1 Ha; cbn [is_int_type] in Hty1; try discriminate.
      inv Ha.
      + unfold Mem.storev in *; split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply osr_mem_store_no_blk; eassumption | split; [exact Hle | exact I]]].
      + cbn [access_mode] in *; destruct sz; try destruct sg; discriminate.
      + lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end; unfold Mem.storev in *.
        lazymatch goal with Hst : Mem.store ?ch m loc _ (Vint ?n0) = Some m' |- _ =>
          split; [eapply Mem.store_valid_block_1; [exact Hst | exact Hvb] | split; [exact (osr_mem_store_no_blk b_save ch m loc (Ptrofs.unsigned ofs) (Vint n0) m' Hm I Hst) | split; [exact Hle | exact I]]] end.
    - (* Sset *)
      intros e le m id a v Hex ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; repeat split; try assumption; try exact I.
      intros id0 v0 Hin Eg; destruct (peq id0 id) as [-> | Hn];
        [ rewrite PTree.gss in Eg; inv Eg;
          assert (Eex : existsb (Pos.eqb id) ids = true) by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]);
          rewrite Eex in Hsf; exact (sfc_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hsf)
        | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin Eg) ].
    - (* Scall *)
      intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres Hcf Hex Hal Hff Htf Hfc IH ids Hsf Hvb Hm Hle He.
      destruct a; cbn [sf_stmt_no_ptr_leak] in Hsf; try discriminate Hsf;
        lazymatch type of Hex with eval_expr _ _ _ _ (Evar ?fid ?tf) _ =>
          destruct tf; try discriminate Hsf;
          lazymatch type of Hex with eval_expr _ _ _ _ (Evar _ (Tfunction ?tys _ _)) _ =>
            apply andb_prop in Hsf as [Hfid Hargs]; apply existsb_exists in Hfid as (x & Hxin & Hxeq); apply Pos.eqb_eq in Hxeq; subst x;
            cbn [typeof classify_fun] in Hcf; injection Hcf as <- <- <-;
            inversion Hex; subst;
            lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl; subst end;
              [ exfalso; exact (proj2 (He _ _ _ ltac:(eassumption)) Hxin) |];
            lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inversion Hd; subst; try (lazymatch goal with Em : access_mode _ = _ |- _ => cbn [access_mode] in Em; discriminate Em end) end;
            cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
            assert (Hres : (exists fn, In (fid, fn) save_file_all40_fns /\ f = Internal fn) \/
                           f = Internal math_util.f_vec3s_copy \/ f = Internal math_util.f_vec3s_set \/
                           (exists name sg ta tr0 cc1,
                              In name ["bzero"%string; "bcopy"%string; "osEepromLongRead"%string; "osEepromLongWrite"%string; "set_sound_mode"%string] /\
                              f = External (EF_external name sg) ta tr0 cc1))
              by (eapply sfc_closed_callee_resolve; [exact Hcore | exact Hxin | eassumption | exact Hff]);
            clear Hcore;
            assert (Hfa_ty : Forall2 (fun ty v => is_int_type ty = true -> val_no_blk b_save v) tys vargs)
              by (eapply sfc_args_int_ok_eval; eassumption);
            assert (Hpost : Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres);
            [ destruct Hres as [(fn & Hin_fn & ->) | [-> | [-> | (nm & sg & ta & tr0 & cc1 & Hnm & ->)]]];
              [ cbn [type_of_fundef] in Htf; inv Htf;
                exact (IH Hvb Hm (or_introl (ex_intro _ fid (ex_intro _ fn (conj Hin_fn (conj eq_refl (sfc_forall2_type_of_params _ _ _ Hfa_ty)))))))
              | exact (IH Hvb Hm (or_intror (or_introl eq_refl)))
              | exact (IH Hvb Hm (or_intror (or_intror (or_introl eq_refl))))
              | exact (IH Hvb Hm (or_intror (or_intror (or_intror (ex_intro _ nm (ex_intro _ sg (ex_intro _ ta (ex_intro _ tr0 (ex_intro _ cc1 (conj Hnm eq_refl)))))))))) ]
            | destruct Hpost as (Hv' & Hm' & Hvr); split; [exact Hv' | split; [exact Hm' | split; [| exact I]]];
              destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle];
              intros id0 v0 Hin0 Eg; destruct (peq id0 oid) as [-> | Hn];
                [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Hin0 Eg)] ]
          end end.
    - (* Sbuiltin *) intros; clear Hcore; cbn [sf_stmt_no_ptr_leak] in *; discriminate.
    - (* Sseq_1 *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2].
      destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _).
      exact (IH2 ids H2 Hv1 Hm1 Hle1 He).
    - (* Sseq_2 *)
      intros e le m s1 s2 t le1 m1 out _ IH _ ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 _]; exact (IH ids H1 Hvb Hm Hle He).
    - (* Sifthenelse *)
      intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2].
      destruct b; [exact (IH ids H1 Hvb Hm Hle He) | exact (IH ids H2 Hvb Hm Hle He)].
    - (* Sreturn_none *) intros; repeat split; auto.
    - (* Sreturn_some *)
      intros e le m a v Hex ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; repeat split; try assumption; exact (sfc_eval_expr_no_blk _ _ _ _ _ _ _ _ Hm Hle Hex Hsf).
    - (* Sbreak *) intros; repeat split; auto.
    - (* Scontinue *) intros; repeat split; auto.
    - (* Sloop_stop1 *)
      intros e le m s1 s2 t le' m' out1 out _ IH Hout_eq ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 _].
      destruct (IH ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & Ho1).
      repeat split; try assumption; inv Hout_eq; exact Ho1.
    - (* Sloop_stop2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hout_eq ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2].
      destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _).
      destruct (IH2 ids H2 Hv1 Hm1 Hle1 He) as (Hv2 & Hm2 & Hle2 & Ho2).
      repeat split; try assumption; inv Hout_eq; exact Ho2.
    - (* Sloop_loop *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf; apply andb_prop in Hsf as [H1 H2].
      destruct (IH1 ids H1 Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & _).
      destruct (IH2 ids H2 Hv1 Hm1 Hle1 He) as (Hv2 & Hm2 & Hle2 & _).
      apply (IH3 ids); [cbn [sf_stmt_no_ptr_leak]; rewrite H1, H2; reflexivity | exact Hv2 | exact Hm2 | exact Hle2 | exact He].
    - (* Sswitch *)
      intros e le m a t v n sl le1 m1 out1 _ _ _ IH ids Hsf Hvb Hm Hle He; clear Hcore.
      cbn [sf_stmt_no_ptr_leak] in Hsf.
      destruct (IH ids (sfc_ls_no_ptr_select ids n sl Hsf) Hvb Hm Hle He) as (Hv1 & Hm1 & Hle1 & Ho1).
      repeat split; try assumption; destruct out1; cbn; exact Ho1.
    - (* Internal *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr Hvb Hm
             [(fid & fn & Hin & Ef & Hfa) | [Ef | [Ef | (nm & sg & ta & tr & cc & _ & Hbad)]]]; try discriminate Hbad.
      + clear Hcore; inv Ef.
        pose proof (proj2 (proj2 save_file_all40_exact_and_no_ptr_leak)) as Hall.
        rewrite forallb_forall in Hall; specialize (Hall (fid, fn) Hin); unfold sf_fn_no_ptr_leak in Hall; cbn [snd] in Hall.
        apply andb_prop in Hall as [Hrv Hst]; apply andb_prop in Hrv as [_ Hvars_nc].
        inv Hfe.
        lazymatch goal with
        | Hnrp : list_norepet (var_names (fn_params fn)),
          Hdis : list_disjoint (var_names (fn_params fn)) (var_names (fn_temps fn)),
          Hal : alloc_variables _ empty_env m (fn_vars fn) e m1,
          Hbp : bind_parameter_temps (fn_params fn) vargs (create_undef_temps (fn_temps fn)) = Some le1 |- _ =>
          destruct (sfc_alloc_vars_no_blk ge b_save empty_env m (fn_vars fn) e m1 Hvb Hm
                      (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal)
            as (Hv1 & Hm1 & He1);
          assert (He1_nc0 : forall id b ty, e ! id = Some (b, ty) -> ~ In id save_file_closed_callees);
          [ eapply sfc_alloc_vars_no_callee;
            [ intros id b ty Eg; unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate
            | intros id ty Hinv Hin_c; rewrite forallb_forall in Hvars_nc;
              specialize (Hvars_nc (id, ty) Hinv); cbn [fst] in Hvars_nc;
              assert (Eex : existsb (Pos.eqb id) save_file_closed_callees = true)
                by (apply existsb_exists; exists id; split; [exact Hin_c | apply Pos.eqb_refl]);
              rewrite Eex in Hvars_nc; discriminate
            | exact Hal ]
          | assert (Hle1 : forall id v, In id (sf_int_ids fn) -> le1 ! id = Some v -> val_no_blk b_save v)
              by (eapply sfc_bind_params_int_no_blk;
                  [ intros id v _ Eg; exact (sfc_create_undef_no_blk b_save (fn_temps fn) id v Eg)
                  | intros id ty Hinp Hid; exact (sfc_sf_int_ids_only_int fn id ty Hnrp Hdis Hinp Hid)
                  | exact Hfa | exact Hbp ]);
            destruct (IH (sf_int_ids fn) Hst Hv1 Hm1 Hle1 (fun id b ty Eg => conj (He1 id b ty Eg) (He1_nc0 id b ty Eg)))
              as (Hv2 & Hm2 & _ & Hout);
            destruct (sfc_free_list_no_blk b_save (blocks_of_env ge e) m2 m3 Hv2 Hm2
                        (fun b lo hi Hinb => ltac:(
                          unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b0 ty0]] & E0 & HinE);
                          cbn [block_of_binding] in E0; inv E0;
                          exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)))) Hfr)
              as [Hv3 Hm3];
            split; [exact Hv3 | split; [exact Hm3 |]];
            destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
            [ destruct (fn_return fn); cbn in Horv; try contradiction; subst vres; exact I
            | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Hout | exact Hcast]
            | destruct (fn_return fn); cbn in Horv; try contradiction; subst vres; exact I ] ]
        end.
      + inv Ef; eapply op_vec3s_both_preserve_no_blk; [left; reflexivity | exact Hvb | exact Hm | econstructor; eassumption].
      + inv Ef; eapply op_vec3s_both_preserve_no_blk; [right; reflexivity | exact Hvb | exact Hm | econstructor; eassumption].
    - (* External *)
      intros m ef targs tres cc vargs t vres m' Hec Hvb Hm [(? & ? & _ & Hbad & _) | [Hbad | [Hbad | (nm & sg & ta & tr & cc0 & Hnm & Eef)]]]; try discriminate Hbad.
      inv Eef; destruct (proj1 Hext nm sg vargs m t vres m' Hnm Hvb Hm Hec) as [Hm' Hvr].
      split; [eapply Events.external_call_valid_block; eassumption | split; assumption]. }
  intros fid fn vargs m t m' vres Hin Hvb Hm Hfa Hfc.
  exact (Hmut _ _ _ _ _ _ Hfc Hvb Hm (or_introl (ex_intro _ fid (ex_intro _ fn (conj Hin (conj eq_refl Hfa)))))).
Qed.

(* ======================================================================= *)
(* 3. Unified 40/40 `save_file.prog` Semantic Closure Theorem              *)
(* ======================================================================= *)

Definition sfc_curr_file_ok (lp : Clight.program) (m : mem) : Prop :=
  exists b_sfn fn_z,
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn /\
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    1 <= fn_z <= 4.

Definition sfc_curr_course_lt25_ok (lp : Clight.program) (m : mem) : Prop :=
  exists b_crs crs_z,
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs /\
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) /\
    0 <= crs_z < 25.

(** Exact, transparent per-function call preconditions across ALL 40 functions
    of `save_file.prog`:
    - 22/40 functions require `True` (ZERO extra bounds/guards).
    - 16/40 mutators require valid C array bounds (`0 <= fi < 4`, `src in {0,1}`,
      `1 <= gCurrSaveFileNum <= 4`, `0 <= gCurrCourseNum < 25`, `val_no_blk` on
      `get_cap_pos` dest ptr, or disjoint signature range on `add_save_block_signature`).
    - 2/40 star-setting functions (`save_file_set_star_flags`, `save_file_collect_star_or_key`)
      require the exact non-JRB-Star-3 guard (`ci = 2 -> flags & 4 = 0`, `crs <> 3 \/ star <> 2`). *)
Definition save_file_non_star3_call_ok (lp : Clight.program) (b_save : block) (fid : ident) (vargs : list val) (m : mem) : Prop :=
  if Pos.eqb fid save_file._add_save_block_signature then
    exists ofs sz mag,
      vargs = [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr sz); mag] /\
      0 <= ofs /\ 4 <= sz <= 64 /\ ofs + sz <= 512 /\
      (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> jrb_star3_save_ofs fi cp < ofs + sz - 4 \/ ofs + sz <= jrb_star3_save_ofs fi cp)
  else if Pos.eqb fid save_file._restore_main_menu_data then
    exists src, vargs = [Vint (Int.repr src)] /\ (src = 0 \/ src = 1)
  else if Pos.eqb fid save_file._set_coin_score_age then
    exists fi ci_v age_v, vargs = [Vint (Int.repr fi); ci_v; age_v] /\ 0 <= fi < 4
  else if Pos.eqb fid save_file._touch_coin_score_age then
    exists fi ci_v, vargs = [Vint (Int.repr fi); ci_v] /\ 0 <= fi < 4
  else if Pos.eqb fid save_file._touch_high_score_ages then
    exists fi, vargs = [Vint (Int.repr fi)] /\ 0 <= fi < 4
  else if Pos.eqb fid save_file._restore_save_file_data then
    exists fi src, vargs = [Vint (Int.repr fi); Vint (Int.repr src)] /\ 0 <= fi < 4 /\ (src = 0 \/ src = 1)
  else if Pos.eqb fid save_file._save_file_do_save then
    exists fi, vargs = [Vint (Int.repr fi)] /\ 0 <= fi < 4
  else if Pos.eqb fid save_file._save_file_erase then
    exists fi, vargs = [Vint (Int.repr fi)] /\ 0 <= fi < 4
  else if Pos.eqb fid save_file._save_file_copy then
    exists src dst, vargs = [Vint (Int.repr src); Vint (Int.repr dst)] /\ 0 <= src < 4 /\ 0 <= dst < 4
  else if Pos.eqb fid save_file._save_file_reload then
    sfc_curr_file_ok lp m
  else if Pos.eqb fid save_file._save_file_set_flags then
    (exists flags, vargs = [Vint flags]) /\ sfc_curr_file_ok lp m
  else if Pos.eqb fid save_file._save_file_clear_flags then
    (exists flags, vargs = [Vint flags]) /\ sfc_curr_file_ok lp m
  else if Pos.eqb fid save_file._save_file_set_cap_pos then
    sfc_curr_file_ok lp m
  else if Pos.eqb fid save_file._save_file_get_cap_pos then
    exists vcap, vargs = [vcap] /\ val_no_blk b_save vcap
  else if Pos.eqb fid save_file._save_file_move_cap_to_default_location then
    sfc_curr_file_ok lp m
  else if Pos.eqb fid save_file._save_file_set_cannon_unlocked then
    sfc_curr_file_ok lp m /\ sfc_curr_course_lt25_ok lp m
  else if Pos.eqb fid save_file._save_file_set_star_flags then
    exists fi ci starFlags,
      vargs = [Vint (Int.repr fi); Vint (Int.repr ci); Vint starFlags] /\
      0 <= fi < 4 /\ -1 <= ci < 25 /\ (ci = 2 -> Int.and starFlags (Int.repr 4) = Int.zero)
  else if Pos.eqb fid save_file._save_file_collect_star_or_key then
    sfc_curr_file_ok lp m /\
    exists b_crs crs_z coin_z star_z,
      Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs /\
      Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) /\
      0 <= crs_z <= 25 /\ vargs = [Vint (Int.repr coin_z); Vint (Int.repr star_z)] /\
      0 <= star_z < 32 /\ (crs_z <> 3 \/ star_z <> 2)
  else if Pos.eqb fid save_file._check_if_should_set_warp_checkpoint then
    Forall (val_no_blk b_save) vargs
  else if Pos.eqb fid save_file._check_warp_checkpoint then
    Forall (val_no_blk b_save) vargs
  else True.

Local Lemma sfc_all4_of_unchanged_star3 :
  forall b_save m m',
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' Hu H0 fi cp Hfi Hcp; destruct (H0 fi cp Hfi Hcp) as (sb & Hld & Hbit).
  exists sb; split; [eapply Mem.load_unchanged_on; [exact Hu | intros o Ho; cbn [size_chunk] in Ho; split; [reflexivity | exists fi, cp; split; [exact Hfi | split; [exact Hcp | unfold jrb_star3_save_ofs; lia]]] | exact Hld] | exact Hbit].
Qed.

Local Lemma sfc_all4_of_unchanged_lt448 :
  forall b_save m m',
    Mem.unchanged_on (fun b o => b = b_save /\ o < 448) m m' ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' Hu H0; eapply sfc_all4_of_unchanged_star3; [| exact H0].
  eapply Mem.unchanged_on_implies; [exact Hu | intros b o (-> & fi & cp & Hfi & Hcp & ->) _; split; [reflexivity | unfold jrb_star3_save_ofs; lia]].
Qed.

Local Lemma sfc_vargs_arity0 : forall ge m f vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = nil -> vargs = nil.
Proof. intros ge m f vargs t m' vres Hfc Hp; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; rewrite Hp in *; destruct vargs; cbn in *; congruence. Qed.

Local Lemma sfc_vargs_arity1 : forall ge m f p1 vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = [p1] -> exists v1, vargs = [v1].
Proof. intros ge m f [id1 ty1] vargs t m' vres Hfc Hp; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; rewrite Hp in *; destruct vargs as [| v1 [|]]; cbn in *; try congruence; eauto. Qed.

Local Lemma sfc_vargs_arity3 : forall ge m f p1 p2 p3 vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = [p1; p2; p3] -> exists v1 v2 v3, vargs = [v1; v2; v3].
Proof. intros ge m f [id1 ty1] [id2 ty2] [id3 ty3] vargs t m' vres Hfc Hp; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; rewrite Hp in *; destruct vargs as [| v1 [| v2 [| v3 [|]]]]; cbn in *; try congruence; eauto. Qed.

Local Lemma sfc_forall2_all_int_to_forall : forall b0 (ps : list (ident * type)) vargs,
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vargs ->
  forallb (fun p => is_int_type (snd p)) ps = true ->
  Forall (val_no_blk b0) vargs.
Proof.
  intros b0 ps; induction ps as [| [k t] r IH]; intros vargs Hfa Hall; inversion Hfa as [| ? ? ? ? Hhd Htl]; subst; cbn in Hall; [constructor |].
  apply andb_prop in Hall as [H1 H2]; constructor; [exact (Hhd H1) | exact (IH _ Htl H2)].
Qed.

(** **UNIFIED 40/40 `save_file.prog` CLOSURE THEOREM (`op_save_file_all40_non_star3_complete`)**:
    Covers ALL 40/40 functions of `save_file.prog` under real `ClightBigstep.eval_funcall`:
    proves `Mem.valid_block m' b_save`, `mem_no_blk_ptr b_save m'`, `val_no_blk b_save vres`,
    AND `JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'` across all 8 primary+backup copies! *)
Theorem op_save_file_all40_non_star3_complete :
  forall lp b_save bm b_pool,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    forall fid fn vargs m t m' vres,
      In (fid, fn) save_file_all40_fns ->
      save_file_non_star3_call_ok lp b_save fid vargs m ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
      Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool Hcore Hsv Habi Hext fid fn vargs m t m' vres Hin Hok Hvb Hm Hfa Hall Hfc.
  destruct (op_save_file_all40_preserve_mem_no_blk_and_ret lp b_save Hcore Hext fid fn vargs m t m' vres Hin Hvb Hm Hfa Hfc)
    as (Hv' & Hm' & Hvr).
  split; [exact Hv' | split; [exact Hm' | split; [exact Hvr |]]].
  pose proof (spec_all4_iff_glue_all4 b_save m) as Hiff_m.
  pose proof (spec_all4_iff_glue_all4 b_save m') as Hiff_m'.
  pose proof (proj1 Hiff_m Hall) as Hall_g.
  pose proof (sf_getters_readonly lp m vargs t m' vres Hcore) as (G1 & G2 & G3 & G4 & G5 & G6).
  pose proof (op_save_rest_getters_readonly lp m vargs t m' vres Hcore) as (R1 & R2 & R3 & R4 & R5 & R6).
  unfold save_file_all40_fns in Hin; cbn [In] in Hin.
  Ltac sfc_pre :=
    lazymatch goal with E : _ = ( _, _ ) |- _ => inv E end;
    lazymatch goal with H : save_file_non_star3_call_ok _ _ _ _ _ |- _ =>
      unfold save_file_non_star3_call_ok in H;
      repeat lazymatch type of H with
      | (if (?a =? ?b)%positive then _ else _) =>
          let bv := eval vm_compute in (a =? b)%positive in
          replace (a =? b)%positive with bv in H by (vm_compute; reflexivity);
          cbv iota in H
      end end.
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 1. stub_save_file_1 *)
    eapply spec_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact (op_stub_save_file_1_unchanged _ _ _ _ _ _ Hfc) | intros b _ -> Hv0; exact Hv0] | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 2. read_eeprom_data *)
    apply Hiff_m'; exact (proj2 (op_read_eeprom_data_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi (proj1 (proj2 Hext)) Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 3. write_eeprom_data *)
    eapply spec_all4_unchanged_on; [exact (op_write_eeprom_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hfc) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G5 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R4 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 6. add_save_block_signature *)
    destruct Hok as (ofs & sz & mag & -> & Ho1 & Hsz & Ho2 & Hdisj);
    eapply sfc_all4_of_unchanged_star3; [exact (op_add_save_block_signature_unchanged _ _ _ _ _ _ _ _ _ Hcore Ho1 Hsz Ho2 Hdisj Hfc) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 7. restore_main_menu_data *)
    destruct Hok as (src & -> & Hsrc);
    eapply sfc_all4_of_unchanged_star3; [exact (op_restore_main_menu_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hsrc Hfc) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 8. save_main_menu_data *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    eapply sfc_all4_of_unchanged_star3; [exact (op_save_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hsv Hfc) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 9. wipe_main_menu_data *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    eapply sfc_all4_of_unchanged_star3; [exact (op_wipe_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hsv Hfc) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G4 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 11. set_coin_score_age *)
    destruct Hok as (fi & ci_v & age_v & -> & Hfi);
    eapply sfc_all4_of_unchanged_lt448; [eapply Mem.unchanged_on_implies; [exact (op_set_coin_score_age_unchanged _ _ _ _ _ _ _ _ _ Hcore Hsv Hfi Hfc) | intros b o [_ Ho] _; right; exact Ho] | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 12. touch_coin_score_age *)
    destruct Hok as (fi & ci_v & -> & Hfi); destruct (jrb_core_has_mmod_sym lp Hcore) as [b_mmod Hsmm];
    eapply sfc_all4_of_unchanged_lt448; [eapply Mem.unchanged_on_implies; [exact (op_touch_coin_score_age_unchanged _ _ _ _ _ _ _ _ _ Hcore Hsv Hsmm Hfi Hfc) | intros b o Hbo _; left; exact Hbo] | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 13. touch_high_score_ages *)
    destruct Hok as (fi & -> & Hfi); destruct (jrb_core_has_mmod_sym lp Hcore) as [b_mmod Hsmm];
    eapply sfc_all4_of_unchanged_lt448; [eapply Mem.unchanged_on_implies; [exact (op_touch_high_score_ages_unchanged _ _ _ _ _ _ _ _ Hcore Hsv Hsmm Hfi Hfc) | intros b o Hbo _; left; exact Hbo] | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 14. restore_save_file_data *)
    destruct Hok as (fi & src & -> & Hfi & Hsrc);
    apply Hiff_m'; exact (op_restore_save_file_data_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hfi Hsrc Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 15. save_file_do_save *)
    destruct Hok as (fi & -> & Hfi);
    apply Hiff_m'; exact (op_save_file_do_save_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hfi Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 16. save_file_erase *)
    destruct Hok as (fi & -> & Hfi);
    apply Hiff_m'; exact (op_save_file_erase_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hfi Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 17. save_file_copy *)
    destruct Hok as (src & dst & -> & Hs & Hd);
    apply Hiff_m'; exact (op_save_file_copy_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hs Hd Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 18. save_file_load_all *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    apply Hiff_m'; exact (op_save_file_load_all_preserves_all4 _ _ _ _ _ _ _ _ Hcore Habi (proj1 (proj2 Hext)) Hsv Hfc) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 19. save_file_reload *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    destruct Hok as (b_sfn & fn_z & Hsfn & Hld & Hfn);
    apply Hiff_m'; exact (op_save_file_reload_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Habi Hsv Hsfn Hld Hfn Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 20. save_file_collect_star_or_key *)
    destruct Hok as ((b_sfn & fn_z & Hsfn & Hld_f & Hfn) & (b_crs & crs_z & coin_z & star_z & Hcrs & Hld_c & Hc_rng & -> & Hs_rng & Hnon3));
    apply Hiff_m'; exact (op_save_file_collect_star_or_key_preserves_all4 _ _ _ _ _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hcrs Hld_f Hld_c Hfn Hc_rng Hs_rng Hnon3 Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R1 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G6 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R5 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R6 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 25. save_file_set_flags *)
    destruct Hok as ((fl & ->) & (b_sfn & fn_z & Hsfn & Hld & Hfn));
    apply Hiff_m'; exact (proj1 (proj2 (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hld Hfn Hfc)) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 26. save_file_clear_flags *)
    destruct Hok as ((fl & ->) & (b_sfn & fn_z & Hsfn & Hld & Hfn));
    apply Hiff_m'; exact (proj2 (op_save_file_clear_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hld Hfn Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G1 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G3 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 29. save_file_set_star_flags *)
    destruct Hok as (fi & ci & sf & -> & Hfi & Hci & Hns3);
    apply Hiff_m'; exact (proj1 (op_save_file_set_star_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hsv Hfi Hci Hns3 Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (G2 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R2 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 32. save_file_set_cannon_unlocked *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    destruct Hok as ((b_sfn & fn_z & Hsfn & Hld_f & Hfn) & (b_crs & crs_z & Hcrs & Hld_c & Hcr));
    apply Hiff_m'; exact (op_save_file_set_cannon_unlocked_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hcrs Hld_f Hld_c Hfn Hcr Hfc Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 33. save_file_set_cap_pos *)
    destruct (sfc_vargs_arity3 _ _ _ _ _ _ _ _ _ _ Hfc eq_refl) as (vx & vy & vz & ->);
    destruct Hok as (b_sfn & fn_z & Hsfn & Hld & Hfn);
    apply Hiff_m'; exact (proj2 (op_save_file_set_cap_pos_preserves_all4 _ _ _ _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hvb Hld Hfn Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 34. save_file_get_cap_pos *)
    destruct Hok as (vcap & -> & Hvcap);
    eapply spec_all4_unchanged_on; [exact (proj2 (proj2 (op_save_file_get_cap_pos_preserves_save _ _ _ _ _ _ _ Hcore Hvb Hm Hvcap Hfc))) | exact Hall] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 35. save_file_set_sound_mode *)
    destruct (sfc_vargs_arity1 _ _ _ _ _ _ _ _ Hfc eq_refl) as (vm & ->);
    apply Hiff_m'; exact (proj2 (op_save_file_set_sound_mode_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi (proj2 (proj2 Hext)) Hsv Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre; rewrite (R3 Hfc); exact Hall |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 37. save_file_move_cap_to_default_location *)
    pose proof (sfc_vargs_arity0 _ _ _ _ _ _ _ Hfc eq_refl) as ->;
    destruct Hok as (b_sfn & fn_z & Hsfn & Hld & Hfn);
    apply Hiff_m'; exact (proj2 (op_save_file_move_cap_to_default_preserves_all4 _ _ _ _ _ _ _ _ Hcore Hsv Hsfn Hld Hfn Hfc) Hall_g) |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 38. disable_warp_checkpoint *)
    eapply spec_all4_unchanged_on;
    [ exact (proj2 (proj2 (proj2 (op_warp_checkpoint_3fns_preserve_all4 _ _ _ _ _ _ _ Hsv Hvb Hm (sfc_forall2_all_int_to_forall _ _ _ Hfa eq_refl) _ (or_introl eq_refl) Hfc))))
    | exact Hall ] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 39. check_if_should_set_warp_checkpoint *)
    eapply spec_all4_unchanged_on;
    [ exact (proj2 (proj2 (proj2 (op_warp_checkpoint_3fns_preserve_all4 _ _ _ _ _ _ _ Hsv Hvb Hm Hok _ (or_intror (or_introl eq_refl)) Hfc))))
    | exact Hall ] |].
  destruct Hin as [E | Hin]; [sfc_pre;
    (* 40. check_warp_checkpoint *)
    eapply spec_all4_unchanged_on;
    [ exact (proj2 (proj2 (proj2 (op_warp_checkpoint_3fns_preserve_all4 _ _ _ _ _ _ _ Hsv Hvb Hm Hok _ (or_intror (or_intror eq_refl)) Hfc))))
    | exact Hall ] |].
  contradiction.
Qed.

(* ======================================================================= *)
(* 4. 32-TU `jrb_linked_core` Closure & Discharge of                       *)
(*    `OpSaveChainAndFraming.save_file_non_star3_contract`                 *)
(* ======================================================================= *)

Local Lemma sfc_link_norepet : forall p q pq : Clight.program,
  link p q = Some pq -> list_norepet (prog_defs_names pq).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  intros p q pq H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
    repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
    inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
    lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
      clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
      inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end.
Qed.

Local Lemma sfc_link_chain_norepet : forall l p lp,
  l <> nil -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  induction l as [| q r IH]; intros p lp Hne Hlc; [contradiction |].
  cbn [link_chain] in Hlc; destruct (link p q) as [pq|] eqn:El; [| discriminate Hlc].
  destruct r as [| q2 r2]; [cbn [link_chain] in Hlc; inv Hlc; exact (sfc_link_norepet _ _ _ El) |].
  exact (IH pq lp (fun E => ltac:(discriminate E)) Hlc).
Qed.

(** Every internal function linked in `jrb_linked_core lp` whose body references
    `_gSaveBuffer` (`stmt_no_var _gSaveBuffer = false`) is NECESSARILY one of the
    40 functions in `save_file_all40_fns` (proved over all 32 TUs / 2,425 fns!). *)
Theorem jrb_core_gsave_fn_in_save_file_40 :
  forall lp b fn,
    jrb_linked_core lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
    exists fid, In (fid, fn) save_file_all40_fns.
Proof.
  intros lp b fn Hcore Hff Href.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin_def].
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (eapply (sfc_link_chain_norepet jrb_core_rest mario.prog lp); [intro E; unfold jrb_core_rest in E; discriminate E | exact Hcore]).
  pose proof (prog_defmap_norepet (program_of_program lp) id (Gfun (Internal fn)) Hnr Hin_def) as Hdm.
  assert (Horig : exists q, In q jrb_core_tus /\ (prog_defmap q) ! id = Some (Gfun (Internal fn))).
  { destruct (JRBLinkCore.link_chain_internal_origin _ _ _ _ _ Hcore Hdm) as [Hm0 | (q & Hq & Hqdm)].
    - exists mario.prog; split; [left; reflexivity | exact Hm0].
    - exists q; split; [right; exact Hq | exact Hqdm]. }
  destruct Horig as (q & Hq_in & Hq_dm).
  assert (Hmap_eq : map snd OpSaveBufferExclusivity.jrb_core_named_tus = jrb_core_tus) by reflexivity.
  rewrite <- Hmap_eq in Hq_in; apply in_map_iff in Hq_in as ([nm q0] & Eq0 & Hnm_in); cbn [snd] in Eq0; subst q0.
  assert (Hin_ex : In (id, fn) (OpSaveBufferExclusivity.prog_internal_fns_ex q)).
  { unfold OpSaveBufferExclusivity.prog_internal_fns_ex; apply in_flat_map;
      exists (id, Gfun (Internal fn)); split; [exact (in_prog_defmap (program_of_program q) id Hq_dm) | left; reflexivity]. }
  destruct (String.eqb nm "save_file"%string) eqn:Esv.
  - apply String.eqb_eq in Esv; subst nm.
    assert (Hq_sf : q = save_file.prog).
    { clear -Hnm_in; unfold OpSaveBufferExclusivity.jrb_core_named_tus in Hnm_in; cbn [In] in Hnm_in;
        repeat (destruct Hnm_in as [E | Hnm_in];
                [ apply pair_equal_spec in E as [Es Eq]; first [discriminate Es | exact (eq_sym Eq)] |]);
        contradiction. }
    subst q; rewrite (proj1 save_file_all40_exact_and_no_ptr_leak) in Hin_ex; exists id; exact Hin_ex.
  - exfalso; pose proof (proj2 (proj2 OpSaveChainAndFraming.core_31_non_save_tus_stmt_no_gsave_b)) as H31.
    rewrite forallb_forall in H31.
    assert (Hin31 : In (nm, q) OpSaveChainAndFraming.core_31_non_save_tus)
      by (unfold OpSaveChainAndFraming.core_31_non_save_tus; apply filter_In; split; [exact Hnm_in | cbn [fst]; rewrite Esv; reflexivity]).
    specialize (H31 (nm, q) Hin31); cbn [snd] in H31; rewrite forallb_forall in H31; specialize (H31 (id, fn) Hin_ex); cbn [snd] in H31.
    congruence.
Qed.

(** **EXECUTION-TREE-SCOPED NON-VACUOUS SAVE-SAFE RELATION**:
    Mirrors `ClightBigstep.{exec_stmt, eval_funcall}` step-for-step, requiring
    `save_file_non_star3_call_ok` ONLY at concrete `_gSaveBuffer`-referencing
    `save_file.prog` calls that ACTUALLY execute in this derivation (ZERO
    uninhabited global `forall m vargs ...` quantifier!). *)
Inductive exec_stmt_save_safe (lp : Clight.program) (b_save : block)
  : env -> temp_env -> mem -> statement -> trace -> temp_env -> mem -> outcome -> Prop :=
| ess_skip : forall e le m,
    exec_stmt_save_safe lp b_save e le m Sskip E0 le m Out_normal
| ess_assign : forall e le m a1 a2 loc ofs bf v2 v m',
    eval_lvalue (globalenv lp) e le m a1 loc ofs bf ->
    eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    exec_stmt_save_safe lp b_save e le m (Sassign a1 a2) E0 le m' Out_normal
| ess_set : forall e le m id a v,
    eval_expr (globalenv lp) e le m a v ->
    exec_stmt_save_safe lp b_save e le m (Sset id a) E0 (PTree.set id v le) m Out_normal
| ess_call : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
    eval_expr (globalenv lp) e le m a vf ->
    eval_exprlist (globalenv lp) e le m al tyargs vargs ->
    Genv.find_funct (globalenv lp) vf = Some f ->
    type_of_fundef f = Tfunction tyargs tyres cconv ->
    eval_funcall_save_safe lp b_save m f vargs t m' vres ->
    exec_stmt_save_safe lp b_save e le m (Scall optid a al) t (set_opttemp optid vres le) m' Out_normal
| ess_builtin : forall e le m optid ef al tyargs vargs t m' vres,
    eval_exprlist (globalenv lp) e le m al tyargs vargs ->
    external_call ef (globalenv lp) vargs m t vres m' ->
    exec_stmt_save_safe lp b_save e le m (Sbuiltin optid ef tyargs al) t (set_opttemp optid vres le) m' Out_normal
| ess_seq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out,
    exec_stmt_save_safe lp b_save e le m s1 t1 le1 m1 Out_normal ->
    exec_stmt_save_safe lp b_save e le1 m1 s2 t2 le2 m2 out ->
    exec_stmt_save_safe lp b_save e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out
| ess_seq_2 : forall e le m s1 s2 t1 le1 m1 out,
    exec_stmt_save_safe lp b_save e le m s1 t1 le1 m1 out ->
    out <> Out_normal ->
    exec_stmt_save_safe lp b_save e le m (Ssequence s1 s2) t1 le1 m1 out
| ess_ifthenelse : forall e le m a s1 s2 v1 b t le' m' out,
    eval_expr (globalenv lp) e le m a v1 ->
    bool_val v1 (typeof a) m = Some b ->
    exec_stmt_save_safe lp b_save e le m (if b then s1 else s2) t le' m' out ->
    exec_stmt_save_safe lp b_save e le m (Sifthenelse a s1 s2) t le' m' out
| ess_return_none : forall e le m,
    exec_stmt_save_safe lp b_save e le m (Sreturn None) E0 le m (Out_return None)
| ess_return_some : forall e le m a v,
    eval_expr (globalenv lp) e le m a v ->
    exec_stmt_save_safe lp b_save e le m (Sreturn (Some a)) E0 le m (Out_return (Some (v, typeof a)))
| ess_break : forall e le m,
    exec_stmt_save_safe lp b_save e le m Sbreak E0 le m Out_break
| ess_continue : forall e le m,
    exec_stmt_save_safe lp b_save e le m Scontinue E0 le m Out_continue
| ess_loop_stop1 : forall e le m s1 s2 t le' m' out' out,
    exec_stmt_save_safe lp b_save e le m s1 t le' m' out' ->
    out_break_or_return out' out ->
    exec_stmt_save_safe lp b_save e le m (Sloop s1 s2) t le' m' out
| ess_loop_stop2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out,
    exec_stmt_save_safe lp b_save e le m s1 t1 le1 m1 out1 ->
    out_normal_or_continue out1 ->
    exec_stmt_save_safe lp b_save e le1 m1 s2 t2 le2 m2 out2 ->
    out_break_or_return out2 out ->
    exec_stmt_save_safe lp b_save e le m (Sloop s1 s2) (t1 ** t2) le2 m2 out
| ess_loop_loop : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out,
    exec_stmt_save_safe lp b_save e le m s1 t1 le1 m1 out1 ->
    out_normal_or_continue out1 ->
    exec_stmt_save_safe lp b_save e le1 m1 s2 t2 le2 m2 Out_normal ->
    exec_stmt_save_safe lp b_save e le2 m2 (Sloop s1 s2) t3 le3 m3 out ->
    exec_stmt_save_safe lp b_save e le m (Sloop s1 s2) (t1 ** t2 ** t3) le3 m3 out
| ess_switch : forall e le m a t v n sl le1 m1 out,
    eval_expr (globalenv lp) e le m a v ->
    sem_switch_arg v (typeof a) = Some n ->
    exec_stmt_save_safe lp b_save e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out ->
    exec_stmt_save_safe lp b_save e le m (Sswitch a sl) t le1 m1 (outcome_switch out)
with eval_funcall_save_safe (lp : Clight.program) (b_save : block)
  : mem -> fundef -> list val -> trace -> mem -> val -> Prop :=
| efss_internal_no_gsave : forall m f vargs t e le1 le2 m1 m2 out vres m3,
    stmt_no_var save_file._gSaveBuffer (fn_body f) = true ->
    function_entry2 (globalenv lp) f vargs m e le1 m1 ->
    exec_stmt_save_safe lp b_save e le1 m1 (fn_body f) t le2 m2 out ->
    outcome_result_value out (fn_return f) vres m2 ->
    Mem.free_list m2 (blocks_of_env (globalenv lp) e) = Some m3 ->
    eval_funcall_save_safe lp b_save m (Internal f) vargs t m3 vres
| efss_internal_gsave : forall m f vargs t m' vres,
    stmt_no_var save_file._gSaveBuffer (fn_body f) = false ->
    (forall fid, In (fid, f) save_file_all40_fns -> save_file_non_star3_call_ok lp b_save fid vargs m) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) vargs t m' vres ->
    eval_funcall_save_safe lp b_save m (Internal f) vargs t m' vres
| efss_external : forall m ef targs tres cconv vargs t vres m',
    external_call ef (globalenv lp) vargs m t vres m' ->
    eval_funcall_save_safe lp b_save m (External ef targs tres cconv) vargs t m' vres.

Scheme exec_stmt_save_safe_ind2 := Minimality for exec_stmt_save_safe Sort Prop
  with eval_funcall_save_safe_ind2 := Minimality for eval_funcall_save_safe Sort Prop.

(** Every `eval_funcall_save_safe` derivation IS a genuine CompCert
    `ClightBigstep.eval_funcall` execution! *)
Theorem eval_funcall_save_safe_sound :
  forall lp b_save m fd vargs t m' vres,
    eval_funcall_save_safe lp b_save m fd vargs t m' vres ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres.
Proof.
  intros lp b_save; apply (eval_funcall_save_safe_ind2 lp b_save
    (exec_stmt function_entry2 (globalenv lp))
    (eval_funcall function_entry2 (globalenv lp)));
    intros.
  - apply exec_Sskip.
  - eapply exec_Sassign; eassumption.
  - eapply exec_Sset; eassumption.
  - eapply exec_Scall; eassumption.
  - eapply exec_Sbuiltin; eassumption.
  - eapply exec_Sseq_1; eassumption.
  - eapply exec_Sseq_2; eassumption.
  - eapply exec_Sifthenelse; eassumption.
  - apply exec_Sreturn_none.
  - eapply exec_Sreturn_some; eassumption.
  - apply exec_Sbreak.
  - apply exec_Scontinue.
  - eapply exec_Sloop_stop1; eassumption.
  - eapply exec_Sloop_stop2; eassumption.
  - eapply exec_Sloop_loop; eassumption.
  - eapply exec_Sswitch; eassumption.
  - eapply eval_funcall_internal; eassumption.
  - assumption.
  - eapply eval_funcall_external; eassumption.
Qed.

(** **DIRECT SINGLE-CALL DISCHARGE OF `OpSaveChainAndFraming.save_file_non_star3_contract`**
    for ANY linked internal function of `jrb_linked_core lp` at THIS concrete call `(m, vargs)`! *)
Theorem op_jrb_core_discharges_save_file_non_star3_contract_linked :
  forall lp b_save bm b_pool,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    forall b fn vargs m t vres m0,
      Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
      stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
      (forall fid, In (fid, fn) save_file_all40_fns -> save_file_non_star3_call_ok lp b_save fid vargs m) ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m0 vres ->
      Mem.valid_block m0 b_save /\ mem_no_blk_ptr b_save m0 /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0.
Proof.
  intros lp b_save bm b_pool Hcore Hsv Habi Hext b fn vargs m t vres m0 Hff Href Hok_loc Hvb Hm Hfa Hall Hfc.
  destruct (jrb_core_gsave_fn_in_save_file_40 lp b fn Hcore Hff Href) as [fid Hin].
  assert (Hbp : exists le1, bind_parameter_temps (fn_params fn) vargs (create_undef_temps (fn_temps fn)) = Some le1)
    by (inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; eauto).
  destruct Hbp as [le1 Hbp].
  eapply op_save_file_all40_non_star3_complete;
    [ exact Hcore | exact Hsv | exact Habi | exact Hext | exact Hin
    | exact (Hok_loc fid Hin)
    | exact Hvb | exact Hm | exact (sfc_forall_to_forall2_params b_save _ _ _ _ Hfa Hbp) | exact Hall | exact Hfc ].
Qed.

Local Lemma sfc_eval_exprlist_no_blk :
  forall (ge : genv) id0 b0 e le m al tys vargs,
    Genv.find_symbol ge id0 = Some b0 ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    eval_exprlist ge e le m al tys vargs ->
    exprlist_no_var id0 al = true ->
    Forall (val_no_blk b0) vargs.
Proof.
  intros ge id0 b0 e le m al tys vargs Hsym He Hle Hm Hex; induction Hex; cbn [exprlist_no_var]; intro Hnv; [constructor |].
  apply andb_prop in Hnv as [H1 H2]; constructor; [| exact (IHHex H2)].
  eapply osr_sem_cast_no_blk; [exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ H H1) | exact H0].
Qed.

Local Lemma sfc_bind_params_all_no_blk :
  forall b0 ps vargs le0 le1,
    tenv_no_blk b0 le0 -> Forall (val_no_blk b0) vargs ->
    bind_parameter_temps ps vargs le0 = Some le1 -> tenv_no_blk b0 le1.
Proof.
  intros b0 ps; induction ps as [| [pid pty] pr IH]; intros vargs le0 le1 Hle Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
    [inv Hbp; exact Hle | inversion Hfa as [| ? ? Hhd Htl]; subst; eapply IH; [| exact Htl | exact Hbp]].
  intros id0 v0 Eg; destruct (peq id0 pid) as [-> | Hn];
    [rewrite PTree.gss in Eg; inv Eg; exact Hhd | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.

Local Lemma sfc_assign_loc_preserves_blk :
  forall (ge : genv) b0 ty m loc ofs bf v m',
    loc <> b0 -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> val_no_blk b0 v ->
    assign_loc ge ty m loc ofs bf v m' ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Hvb Hm Hv Ha; inv Ha.
  - unfold Mem.storev in *.
    split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply osr_mem_store_no_blk; eassumption | eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]]].
  - split; [eapply Mem.storebytes_valid_block_1; eassumption | split;
      [ eapply osr_mem_storebytes_no_blk; [exact Hm | intros mv Hin; eapply Hm; eassumption | eassumption]
      | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ]].
  - lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end; unfold Mem.storev in *.
    lazymatch goal with Hst : Mem.store ?ch m loc _ (Vint ?n0) = Some m' |- _ =>
      split; [eapply Mem.store_valid_block_1; [exact Hst | exact Hvb] | split;
        [ exact (osr_mem_store_no_blk b0 ch m loc (Ptrofs.unsigned ofs) (Vint n0) m' Hm I Hst)
        | eapply Mem.store_unchanged_on; [exact Hst | intros i _ ->; exact (Hne eq_refl)] ]] end.
Qed.

Local Lemma sfc_stmt_no_var_select_switch : forall id0 n ls,
  ls_no_var id0 ls = true -> stmt_no_var id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_no_var id0 l = true -> stmt_no_var id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_var id0 l = true -> ls_no_var id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_var id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc] | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma sfc_alloc_vars_unchanged : forall (ge : genv) b0 e m vars e' m',
  Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 e m vars e' m' Hvb Hal; induction Hal; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.alloc_unchanged_on; exact H
    | apply IHHal; eapply Mem.valid_block_alloc; eassumption ].
Qed.

Local Lemma sfc_free_list_unchanged : forall b0 l m m',
  (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)]
    | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr] ].
Qed.

(** **NON-VACUOUS CLOSED STAGE-B & POST-`mpi` THEOREM (40/40 `save_file.prog`)**:
    Execution-tree-scoped (`eval_funcall_save_safe`) — ZERO uninhabited global
    `forall m vargs` quantifier, ZERO black-box `save_file_non_star3_contract`,
    preserving ALL 8 primary+backup copies `[14..406]` (incl. Save File B `126`)! *)
Theorem op_jrb_core_stageB_and_post_mpi_40_closed :
  forall lp b_save bm b_pool,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall_save_safe lp b_save m fd vargs t m' vres ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool Hcore Hsv Hext Hsf_ext.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_var save_file._gSaveBuffer s = true ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
    env_no_blk b_save e -> tenv_no_blk b_save le ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ tenv_no_blk b_save le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall_save_safe lp b_save m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_save_safe_ind2 lp b_save P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      pose proof (proj2 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ _ _ Hl H1) as Hne.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (sfc_assign_loc_preserves_blk _ _ _ _ _ _ _ _ _ Hne Hvb Hm Hv Ha) as (Hv' & Hm' & Hu').
      split; [exact Hv' | split; [exact Hm' | split; [exact Hle | split; [exact I | exact (spec_all4_unchanged_on _ _ _ Hu' Hall)]]]].
    - intros e le m id a v Hex Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex Hnv) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| split; [exact I | exact Hall]]]].
      intros id0 v0 Eg; destruct (peq id0 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres Hcf Hex Hal Hff Htf Hfc IH Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (sfc_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv He Hle Hm Hal H2) Hall) as (Hv' & Hm' & Hvr & Hall').
      split; [exact Hv' | split; [exact Hm' | split; [| split; [exact I | exact Hall']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros id0 v0 Eg; destruct (peq id0 oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv.
      destruct (extcall_save_sep_preserves_all4 _ _ _ _ Hext ef vargs m t vres m' Hvb Hm
                  (sfc_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv He Hle Hm Hal Hnv) Hall Hec) as (Hv' & Hm' & Hvr & Hall').
      split; [exact Hv' | split; [exact Hm' | split; [| split; [exact I | exact Hall']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros id0 v0 Eg; destruct (peq id0 oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1); exact (IH2 H2 Hv1 Hm1 He Hle1 Hall1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 _]; exact (IH H1 Hvb Hm He Hle Hall).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H12 H3]; apply andb_prop in H12 as [_ H2].
      destruct b; [exact (IH H2 Hvb Hm He Hle Hall) | exact (IH H3 Hvb Hm He Hle Hall)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex Hnv).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 _].
      destruct (IH H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & Ho1 & Hall1).
      repeat split; try assumption; inv Hstop; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1 Hall1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hall2).
      repeat split; try assumption; inv Hstop; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1 Hall1) as (Hv2 & Hm2 & Hle2 & _ & Hall2).
      apply IH3; [cbn [stmt_no_var]; rewrite H1, H2; reflexivity | exact Hv2 | exact Hm2 | exact He | exact Hle2 | exact Hall2].
    - intros e le m a t v n sl le' m' out _ _ _ IH Hnv Hvb Hm He Hle Hall; clear Hcore.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [_ Hsl].
      destruct (IH (sfc_stmt_no_var_select_switch _ n sl Hsl) Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & Ho1 & Hall1).
      repeat split; try assumption; destruct out; cbn; exact Ho1.
    - (* efss_internal_no_gsave *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Esnv Hfe Hex IH Horv Hfr _ Hvb Hm Hfa Hall.
      clear Hcore; inv Hfe.
      lazymatch goal with
      | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
        Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
        destruct (sfc_alloc_vars_no_blk ge b_save empty_env m (fn_vars f) e m1 Hvb Hm
                    (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal)
          as (Hv1 & Hm1 & He1);
        pose proof (sfc_alloc_vars_unchanged _ b_save _ _ _ _ _ Hvb Hal) as Hu1;
        pose proof (sfc_bind_params_all_no_blk b_save _ _ _ _ (sfc_create_undef_no_blk b_save (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Esnv Hv1 Hm1 He1 Hle1 (spec_all4_unchanged_on _ _ _ Hu1 Hall)) as (Hv2 & Hm2 & _ & Ho2 & Hall2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b_save)
          by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b0 ty0]] & E0 & HinE);
              cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (sfc_free_list_no_blk b_save _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        pose proof (sfc_free_list_unchanged b_save _ m2 m3 Hbl Hfr) as Hu3;
        split; [exact Hv3 | split; [exact Hm3 | split; [| exact (spec_all4_unchanged_on _ _ _ Hu3 Hall2)]]];
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ]
      end.
    - (* efss_internal_gsave *)
      intros m f vargs t m' vres Esnv Hok_loc Hfc [bf Hff] Hvb Hm Hfa Hall.
      eapply op_jrb_core_discharges_save_file_non_star3_contract_linked;
        [ exact Hcore | exact Hsv | exact (proj1 Hext) | exact Hsf_ext
        | exact Hff | exact Esnv | exact Hok_loc | exact Hvb | exact Hm | exact Hfa | exact Hall | exact Hfc ].
    - (* efss_external *)
      intros m ef targs tres cc vargs t vres m' Hec _ Hvb Hm Hfa Hall.
      exact (extcall_save_sep_preserves_all4 _ _ _ _ Hext ef vargs m t vres m' Hvb Hm Hfa Hall Hec). }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa Hall.
  exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa Hall).
Qed.

(** **NON-VACUOUS CLOSED 8-STEP `update_objects` FRAME THEOREM (40/40 `save_file.prog`)**:
    Execution-tree-scoped (`eval_funcall_save_safe`) — ZERO uninhabited global
    quantifier, ZERO black-box `save_file_non_star3_contract`, DERIVING
    `obj_hitbox_in_mem` & `GoalSpecDefs.mario_hitbox_synced` via `OpMarioHitboxSync`! *)
Theorem op_jrb_core_update_objects_frame_40_closed :
  forall lp b_gm b_cur b_mobj bm b_obj b_body b_pool b_save
         m0 m1 m2 m3 m4 m5 m6 m7 m8 t1 t2 t3 t4 t5 t6 t7 t8 v1 v2 v3 v4 v5 v6 v7 v8
         fl act px' py' pz',
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
    b_body <> b_gm -> b_obj <> b_gm -> b_body <> b_cur -> b_obj <> b_cur ->
    b_body <> b_mobj -> b_obj <> b_mobj -> b_save <> b_obj -> b_save <> b_body -> b_save <> bm ->
    extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    Mem.valid_block m0 b_save -> mem_no_blk_ptr b_save m0 -> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 ->
    eval_funcall_save_safe lp b_save m0 (Internal surface_load.f_clear_dynamic_surfaces) [] t1 m1 v1 ->
    eval_funcall_save_safe lp b_save m1 (Internal object_list_processor.f_update_terrain_objects) [] t2 m2 v2 ->
    eval_funcall_save_safe lp b_save m2 (Internal platform_displacement.f_apply_mario_platform_displacement) [] t3 m3 v3 ->
    eval_funcall function_entry2 (globalenv lp) m3 (Internal object_collision.f_detect_object_collisions) [] t4 m4 v4 ->
    eval_funcall_save_safe lp b_save m4 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t5 m5 v5 ->
    Mem.load Mint32 m5 b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint32 m5 b_cur 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m5 bm 60 = Some (Vsingle px') ->
    Mem.load Mfloat32 m5 bm 64 = Some (Vsingle py') ->
    Mem.load Mfloat32 m5 bm 68 = Some (Vsingle pz') ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m5 bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    eval_funcall_save_safe lp b_save m5 (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] t6 m6 v6 ->
    eval_funcall_save_safe lp b_save m6 (Internal object_list_processor.f_copy_mario_state_to_object) [] t7 m7 v7 ->
    eval_funcall_save_safe lp b_save m7 (Internal object_list_processor.f_unload_deactivated_objects) [] t8 m8 v8 ->
    exists ha : ObjHitboxState,
      OpGoalSpec.obj_hitbox_in_mem m7 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha px' py' pz' /\
      Mem.unchanged_on (fun b _ => b = b_save) m3 m4 /\
      Mem.valid_block m8 b_save /\ mem_no_blk_ptr b_save m8 /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m8 /\ OpJRBGlueDischarge.all4_jrb_star3_bit0 b_save m8.
Proof.
  intros lp b_gm b_cur b_mobj bm b_obj b_body b_pool b_save
         m0 m1 m2 m3 m4 m5 m6 m7 m8 t1 t2 t3 t4 t5 t6 t7 t8 v1 v2 v3 v4 v5 v6 v7 v8
         fl act px' py' pz'
         Hcore Hgm Hcur Hmo Hms Hsv Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo Hso Hsb Hsm
         Hext Hsf_ext Hvb0 Hm0 Hall0 Hfc1 Hfc2 Hfc3 Hfc4 Hfc5
         Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown Hfc6 Hfc7 Hfc8.
  assert (Hff_of : forall q id fn, linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal fn)) ->
    exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn)).
  { intros q id fn Hlo Hdm; destruct (SymbolicLinking.linkorder_resolves_funct _ _ id fn Hlo Hdm) as (b & _ & Hf).
    cbn [Genv.find_funct] in Hf; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exists b; exact Hf | contradiction]. }
  assert (R1 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_clear_dynamic_surfaces))
    by (eapply Hff_of with (id := surface_load._clear_dynamic_surfaces); [exact (jrb_core_LO_surface_load lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R2 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_list_processor.f_update_terrain_objects))
    by (eapply Hff_of with (id := object_list_processor._update_terrain_objects); [exact (jrb_core_LO_object_list_processor lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R3 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal platform_displacement.f_apply_mario_platform_displacement))
    by (eapply Hff_of with (id := platform_displacement._apply_mario_platform_displacement); [exact (jrb_core_LO_platform_displacement lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R5 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal mario.f_execute_mario_action))
    by (eapply Hff_of with (id := mario._execute_mario_action); [exact (jrb_core_LO_mario lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R6 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal mario.f_mario_update_hitbox_and_cap_model))
    by (eapply Hff_of with (id := mario._mario_update_hitbox_and_cap_model); [exact (jrb_core_LO_mario lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R7 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_list_processor.f_copy_mario_state_to_object))
    by (eapply Hff_of with (id := object_list_processor._copy_mario_state_to_object); [exact (jrb_core_LO_object_list_processor lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  assert (R8 : exists b, Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_list_processor.f_unload_deactivated_objects))
    by (eapply Hff_of with (id := object_list_processor._unload_deactivated_objects); [exact (jrb_core_LO_object_list_processor lp Hcore) | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
  destruct R1 as [b1 F1], R2 as [b2 F2], R3 as [b3 F3], R5 as [b5 F5], R6 as [b6 F6], R7 as [b7 F7], R8 as [b8 F8].
  pose proof (op_jrb_core_stageB_and_post_mpi_40_closed lp b_save bm b_pool Hcore Hsv Hext Hsf_ext) as Hstep.
  destruct (Hstep _ _ _ _ _ _ _ F1 Hfc1 Hvb0 Hm0 (Forall_nil _) Hall0) as (Hvb1 & Hm1 & _ & Hall1).
  destruct (Hstep _ _ _ _ _ _ _ F2 Hfc2 Hvb1 Hm1 (Forall_nil _) Hall1) as (Hvb2 & Hm2 & _ & Hall2).
  destruct (Hstep _ _ _ _ _ _ _ F3 Hfc3 Hvb2 Hm2 (Forall_nil _) Hall2) as (Hvb3 & Hm3 & _ & Hall3).
  destruct (op_detect_object_collisions_preserves_save_block lp b_save bm b_pool m3 t4 m4 v4
              Hcore Hsv (proj1 Hext) Hvb3 Hm3 Hfc4) as (Hvb4 & Hm4 & Hu34 & Hsave34).
  pose proof (Hsave34 Hall3) as Hall4.
  assert (Hfa_o : Forall (val_no_blk b_save) [Vptr b_obj Ptrofs.zero]) by (constructor; [exact (not_eq_sym Hso) | constructor]).
  assert (Hfa_m : Forall (val_no_blk b_save) [Vptr bm Ptrofs.zero]) by (constructor; [exact (not_eq_sym Hsm) | constructor]).
  destruct (Hstep _ _ _ _ _ _ _ F5 Hfc5 Hvb4 Hm4 Hfa_o Hall4) as (Hvb5 & Hm5 & _ & Hall5).
  destruct (Hstep _ _ _ _ _ _ _ F6 Hfc6 Hvb5 Hm5 Hfa_m Hall5) as (Hvb6 & Hm6 & _ & Hall6).
  destruct (Hstep _ _ _ _ _ _ _ F7 Hfc7 Hvb6 Hm6 (Forall_nil _) Hall6) as (Hvb7 & Hm7 & _ & Hall7).
  destruct (Hstep _ _ _ _ _ _ _ F8 Hfc8 Hvb7 Hm7 (Forall_nil _) Hall7) as (Hvb8 & Hm8 & _ & Hall8).
  destruct (OpMarioHitboxSync.op_clight_hitbox_sync_discharges_Hsync
              lp m5 m6 m7 b_gm b_cur b_mobj bm b_obj b_body fl act px' py' pz' t6 t7 v6 v7
              Hcore Hgm Hcur Hmo Hms Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo
              Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown
              (eval_funcall_save_safe_sound _ _ _ _ _ _ _ _ Hfc6)
              (eval_funcall_save_safe_sound _ _ _ _ _ _ _ _ Hfc7))
    as (ha & HmemA & Hsync & _).
  exists ha; split; [exact HmemA | split; [exact Hsync | split; [exact Hu34 | split; [exact Hvb8 | split; [exact Hm8 | split; [exact Hall8 | apply spec_all4_iff_glue_all4; exact Hall8]]]]]].
Qed.

(* ======================================================================= *)
(* 5. Constructive Joint Non-Vacuity Witness (BOTH Branches Inhabited!)    *)
(* ======================================================================= *)

Local Lemma sfc_alloc_n_blocks :
  forall n m b0,
    mem_no_blk_ptr b0 m ->
    exists m',
      Mem.nextblock m' = Pos.of_nat (Pos.to_nat (Mem.nextblock m) + n) /\
      mem_no_blk_ptr b0 m' /\
      (forall b, Plt b (Mem.nextblock m) -> forall o, Mem.perm m b o Cur Writable -> Mem.perm m' b o Cur Writable) /\
      (forall b, Ple (Mem.nextblock m) b -> Plt b (Mem.nextblock m') -> forall o, 0 <= o < 512 -> Mem.perm m' b o Cur Writable).
Proof.
  induction n as [| n IH]; intros m b0 Hm.
  - exists m; rewrite Nat.add_0_r, Pos2Nat.id; repeat split; auto; intros b H1 H2; exfalso; unfold Plt, Ple in *; lia.
  - destruct (Mem.alloc m 0 512) as [m1 b1] eqn:Eal.
    pose proof (Mem.alloc_result _ _ _ _ _ Eal) as Eb1.
    pose proof (Mem.nextblock_alloc _ _ _ _ _ Eal) as Enb1.
    destruct (IH m1 b0 (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Eal)) as (m' & Enb' & Hm' & Hp_old & Hp_new).
    exists m'; split; [rewrite Enb', Enb1, Pos2Nat.inj_succ; f_equal; lia | split; [exact Hm' | split]].
    + intros b Hb o Hp; apply Hp_old; [rewrite Enb1; unfold Plt in *; lia | eapply Mem.perm_alloc_1; eassumption].
    + intros b Hge Hlt o Ho; destruct (peq b b1) as [-> | Hne].
      * apply Hp_old; [rewrite Enb1, Eb1; apply Plt_succ | eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eassumption | constructor]].
      * apply Hp_new; [| exact Hlt | exact Ho]; unfold Ple in *; rewrite Enb1; rewrite Eb1 in Hne; lia.
Qed.

Local Lemma sfc_sound_mode_fid_unique :
  forall fid, In (fid, save_file.f_save_file_get_sound_mode) save_file_all40_fns ->
              fid = save_file._save_file_get_sound_mode.
Proof.
  intros fid Hin; unfold save_file_all40_fns in Hin; cbn [In] in Hin.
  repeat (destruct Hin as [E | Hin];
    [ apply pair_equal_spec in E as [<- Ef];
      first [ reflexivity
            | exfalso;
              apply (f_equal (fun fn => (fn_return fn, fn_params fn, fn_vars fn, fn_temps fn))) in Ef;
              cbn [fn_return fn_params fn_vars fn_temps] in Ef; discriminate Ef ] |]);
    contradiction.
Qed.

(** **CONSTRUCTIVE JOINT NON-VACUITY WITNESS (`op_save_file_complete_40_nonvacuous_witness`)**:
    Proves on ONE concrete inhabited `jrb_linked_core lp` and ONE concrete memory `m0`
    that ALL non-extcall hypotheses of `op_jrb_core_stageB_and_post_mpi_40_closed` are
    jointly satisfied for BOTH branches of `eval_funcall_save_safe`:
      - Branch 1 (`efss_internal_no_gsave`): real `save_file.f_stub_save_file_1` execution.
      - Branch 2 (`efss_internal_gsave`): real `save_file.f_save_file_get_sound_mode` execution
        reading `gSaveBuffer.menuData[0].soundMode` at offset `464`! *)
Theorem op_save_file_complete_40_nonvacuous_witness :
  exists lp b_save b_f1 b_f2 m0 m1,
    jrb_linked_core lp /\
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save /\
    Genv.find_funct_ptr (globalenv lp) b_f1 = Some (Internal save_file.f_stub_save_file_1) /\
    Genv.find_funct_ptr (globalenv lp) b_f2 = Some (Internal save_file.f_save_file_get_sound_mode) /\
    Mem.valid_block m0 b_save /\ mem_no_blk_ptr b_save m0 /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 /\
    eval_funcall_save_safe lp b_save m0 (Internal save_file.f_stub_save_file_1) nil E0 m1 Vundef /\
    eval_funcall_save_safe lp b_save m0 (Internal save_file.f_save_file_get_sound_mode) nil E0 m0 (Vint Int.zero).
Proof.
  destruct jrb_linked_core_inhabited as [lp Hcore].
  assert (Hsv_ex : exists b_save, Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save).
  { pose proof (jrb_core_LO_save_file lp Hcore) as [Hlo _].
    assert (Hdm : (prog_defmap save_file.prog) ! save_file._gSaveBuffer = Some (Gvar save_file.v_gSaveBuffer)) by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hs & _); exists b; exact Hs. }
  destruct Hsv_ex as [b_save Hsv].
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as ((b_f1 & _ & Hf1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (b_f2 & _ & Hf2) & _).
  cbn [Genv.find_funct] in Hf1, Hf2; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
  assert (Hme : mem_no_blk_ptr b_save Mem.empty)
    by (intros b o n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
        [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
        | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))]).
  destruct (sfc_alloc_n_blocks (Pos.to_nat b_save) Mem.empty b_save Hme) as (ma & Enba & Hma & _ & Hpa).
  assert (Hvb_a : Mem.valid_block ma b_save)
    by (unfold Mem.valid_block, Plt; rewrite Enba; change (Pos.to_nat (Mem.nextblock Mem.empty)) with 1%nat; apply Pos2Nat.inj_lt; rewrite Nat2Pos.id by lia; lia).
  assert (Hpw_a : forall o, 0 <= o < 512 -> Mem.perm ma b_save o Cur Writable)
    by (apply Hpa; [change (Mem.nextblock Mem.empty) with 1%positive; unfold Ple; lia | exact Hvb_a]).
  assert (Hst_b : forall o m, 0 <= o < 512 -> Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
            (forall o', 0 <= o' < 512 -> Mem.perm m b_save o' Cur Writable) ->
            exists m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' /\
                       Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
                       (forall o', 0 <= o' < 512 -> Mem.perm m' b_save o' Cur Writable)).
  { intros o m Ho Hvb Hm Hp; destruct (Mem.valid_access_store m Mint8unsigned b_save o (Vint Int.zero)) as [m' Hst];
      [split; [intros o' Ho'; cbn [size_chunk] in Ho'; exact (Hp o' ltac:(lia)) | exists o; cbn [align_chunk]; lia] |].
    exists m'; split; [exact Hst | split; [eapply Mem.store_valid_block_1; eassumption | split;
      [exact (osr_mem_store_no_blk _ _ _ _ _ (Vint Int.zero) _ Hm I Hst)
      | intros o' Ho'; eapply Mem.perm_store_1; [exact Hst | exact (Hp o' Ho')]]]]. }
  destruct (Hst_b 14 ma ltac:(lia) Hvb_a Hma Hpw_a) as (s1 & S1 & V1 & M1 & P1).
  destruct (Hst_b 70 s1 ltac:(lia) V1 M1 P1) as (s2 & S2 & V2 & M2 & P2).
  destruct (Hst_b 126 s2 ltac:(lia) V2 M2 P2) as (s3 & S3 & V3 & M3 & P3).
  destruct (Hst_b 182 s3 ltac:(lia) V3 M3 P3) as (s4 & S4 & V4 & M4 & P4).
  destruct (Hst_b 238 s4 ltac:(lia) V4 M4 P4) as (s5 & S5 & V5 & M5 & P5).
  destruct (Hst_b 294 s5 ltac:(lia) V5 M5 P5) as (s6 & S6 & V6 & M6 & P6).
  destruct (Hst_b 350 s6 ltac:(lia) V6 M6 P6) as (s7 & S7 & V7 & M7 & P7).
  destruct (Hst_b 406 s7 ltac:(lia) V7 M7 P7) as (s8 & S8 & V8 & M8 & P8).
  destruct (Mem.valid_access_store s8 Mint16unsigned b_save 464 (Vint Int.zero)) as [m0 S9];
    [split; [intros o' Ho'; cbn [size_chunk] in Ho'; exact (P8 o' ltac:(lia)) | exists 232; cbn [align_chunk]; lia] |].
  assert (Hvb0 : Mem.valid_block m0 b_save) by (eapply Mem.store_valid_block_1; eassumption).
  assert (Hm0 : mem_no_blk_ptr b_save m0) by (exact (osr_mem_store_no_blk _ _ _ _ _ (Vint Int.zero) _ M8 I S9)).
  assert (Hall0 : JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0).
  { intros fi cp Hfi Hcp; exists Int.zero; split; [| vm_compute; reflexivity].
    assert (Hld : forall o m m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' ->
                    Mem.load Mint8unsigned m' b_save o = Some (Vint Int.zero))
      by (intros o m m' S; rewrite (Mem.load_store_same _ _ _ _ _ _ S); f_equal; cbn; f_equal; apply Int.same_if_eq; vm_compute; reflexivity).
    assert (Hoth : forall ch o1 o2 m m', Mem.store ch m b_save o1 (Vint Int.zero) = Some m' ->
                     o2 + 1 <= o1 \/ o1 + size_chunk ch <= o2 ->
                     Mem.load Mint8unsigned m' b_save o2 = Mem.load Mint8unsigned m b_save o2)
      by (intros ch o1 o2 m m' S Hdisj; eapply Mem.load_store_other; [exact S | right; cbn [size_chunk] in *; exact Hdisj]).
    assert (Hcs : (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) /\ (cp = 0 \/ cp = 1)) by lia.
    destruct Hcs as [[-> | [-> | [-> | ->]]] [-> | ->]];
      [ replace (112 * 0 + 56 * 0 + 14) with 14  by lia | replace (112 * 0 + 56 * 1 + 14) with 70  by lia
      | replace (112 * 1 + 56 * 0 + 14) with 126 by lia | replace (112 * 1 + 56 * 1 + 14) with 182 by lia
      | replace (112 * 2 + 56 * 0 + 14) with 238 by lia | replace (112 * 2 + 56 * 1 + 14) with 294 by lia
      | replace (112 * 3 + 56 * 0 + 14) with 350 by lia | replace (112 * 3 + 56 * 1 + 14) with 406 by lia ];
      rewrite (Hoth _ _ _ _ _ S9) by (cbn [size_chunk]; lia);
      repeat (first [ exact (Hld _ _ _ S8) | exact (Hld _ _ _ S7) | exact (Hld _ _ _ S6) | exact (Hld _ _ _ S5)
                    | exact (Hld _ _ _ S4) | exact (Hld _ _ _ S3) | exact (Hld _ _ _ S2) | exact (Hld _ _ _ S1)
                    | rewrite (Hoth _ _ _ _ _ S8) by (cbn [size_chunk]; lia) | rewrite (Hoth _ _ _ _ _ S7) by (cbn [size_chunk]; lia)
                    | rewrite (Hoth _ _ _ _ _ S6) by (cbn [size_chunk]; lia) | rewrite (Hoth _ _ _ _ _ S5) by (cbn [size_chunk]; lia)
                    | rewrite (Hoth _ _ _ _ _ S4) by (cbn [size_chunk]; lia) | rewrite (Hoth _ _ _ _ _ S3) by (cbn [size_chunk]; lia)
                    | rewrite (Hoth _ _ _ _ _ S2) by (cbn [size_chunk]; lia) ]). }
  (* Branch 1 witness: `f_stub_save_file_1` via `efss_internal_no_gsave` *)
  destruct (Mem.alloc m0 0 (sizeof (globalenv lp) (tarray tuchar 4))) as [m_a1 b_loc1] eqn:Ea1.
  assert (Hsz4 : sizeof (globalenv lp) (tarray tuchar 4) = 4) by reflexivity.
  destruct (Mem.range_perm_free m_a1 b_loc1 0 4) as [m1 Efr1];
    [intros o Ho; rewrite Hsz4 in Ea1; exact (Mem.perm_alloc_2 _ _ _ _ _ Ea1 o Cur Ho) |].
  assert (Hfc1 : eval_funcall_save_safe lp b_save m0 (Internal save_file.f_stub_save_file_1) nil E0 m1 Vundef).
  { eapply efss_internal_no_gsave with (e := PTree.set save_file._filler (b_loc1, tarray tuchar 4) empty_env) (le1 := PTree.empty val) (le2 := PTree.empty val) (m1 := m_a1) (m2 := m_a1) (out := Out_normal).
    - vm_compute; reflexivity.
    - constructor; [constructor; [intro Hx; inv Hx | constructor] | constructor | intros x y Hx; inv Hx | | reflexivity].
      econstructor; [exact Ea1 | constructor].
    - constructor.
    - reflexivity.
    - rewrite sfc_blocks_of_singleton, Hsz4; cbn [Mem.free_list]; rewrite Efr1; reflexivity. }
  (* Branch 2 witness: `f_save_file_get_sound_mode` via `efss_internal_gsave` *)
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce1.
  pose proof (jrb_linked_core_has_save_extra_cenv lp Hcore) as Hce2.
  destruct Hce1 as (sb_co & _ & _ & _ & Hco_sb & _ & _ & _ & _ & _ & _ & _ & _ & Hsz_mm & _ & _ & Hfo_menu & _).
  destruct Hce2 as (_ & _ & mm_co & _ & _ & Hco_mm & _ & _ & _ & _ & _ & _ & _ & Hfo_sm).
  assert (Hfc2 : eval_funcall_save_safe lp b_save m0 (Internal save_file.f_save_file_get_sound_mode) nil E0 m0 (Vint Int.zero)).
  { eapply efss_internal_gsave.
    - vm_compute; reflexivity.
    - intros fid Hin; rewrite (sfc_sound_mode_fid_unique fid Hin); cbn [save_file_non_star3_call_ok Pos.eqb]; exact I.
    - eapply eval_funcall_internal with (e := empty_env) (le1 := PTree.set save_file._t'1 Vundef (PTree.empty val)) (m1 := m0) (m2 := m0) (out := Out_return (Some (Vint Int.zero, tushort))).
      + constructor; [constructor | constructor | intros x y Hx; inv Hx | constructor | reflexivity].
      + eapply exec_Sseq_1 with (t1 := E0) (t2 := E0).
        * apply exec_Sset; eapply eval_Elvalue.
          -- eapply eval_Efield_struct; [| reflexivity | exact Hco_mm | exact Hfo_sm].
             eapply eval_Elvalue; [eapply eval_Ederef | eapply deref_loc_copy; reflexivity].
             eapply eval_Ebinop;
               [ eapply eval_Elvalue;
                   [ eapply eval_Efield_struct;
                       [ eapply eval_Elvalue; [eapply eval_Evar_global; [reflexivity | exact Hsv] | eapply deref_loc_copy; reflexivity]
                       | reflexivity | exact Hco_sb | exact Hfo_menu ]
                   | eapply deref_loc_reference; reflexivity ]
               | apply eval_Econst_int
               | cbn [sem_binary_operation sem_add sem_add_ptr_int classify_add typeconv typeof ptrofs_of_int]; reflexivity ].
          -- eapply deref_loc_value; [reflexivity |].
             unfold Mem.loadv; rewrite Hsz_mm;
             lazymatch goal with |- Mem.load Mint16unsigned m0 b_save ?o = _ => replace o with 464 by (vm_compute; reflexivity) end;
             rewrite (Mem.load_store_same _ _ _ _ _ _ S9); f_equal; cbn; f_equal; apply Int.same_if_eq; vm_compute; reflexivity.
        * apply exec_Sreturn_some; apply eval_Etempvar; rewrite PTree.gss; reflexivity.
      + cbn [outcome_result_value fn_return]; split; [intro Hx; discriminate Hx | cbn; f_equal; f_equal; apply Int.same_if_eq; vm_compute; reflexivity].
      + reflexivity. }
  exists lp, b_save, b_f1, b_f2, m0, m1; repeat split; assumption.
Qed.

(** Master Export Certificate for Complete 40/40 `save_file.prog` Closure. *)
Definition op_save_file_complete_40_certified :=
  ( save_file_all40_exact_and_no_ptr_leak,
    op_vec3s_both_preserve_no_blk,
    op_save_file_all40_preserve_mem_no_blk_and_ret,
    op_save_file_all40_non_star3_complete,
    jrb_core_gsave_fn_in_save_file_40,
    eval_funcall_save_safe_sound,
    op_jrb_core_discharges_save_file_non_star3_contract_linked,
    op_jrb_core_stageB_and_post_mpi_40_closed,
    op_jrb_core_update_objects_frame_40_closed,
    op_save_file_complete_40_nonvacuous_witness ).
