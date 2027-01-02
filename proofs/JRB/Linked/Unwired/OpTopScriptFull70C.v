(* ======================================================================= *)
(* OpTopScriptFull70C.v -- Part 3/5 of full `level_script_execute` closure.*)
(* Shared `CMD_GET`/`CMD_NEXT` helpers, exact ROM decoding + target        *)
(* resolution (`ls70_rom_cmd_at_exact`, `ls70_call_target_exact`), and     *)
(* generic 70-TU call-closed no-write engine (`op_full70_closed_set_unch_  *)
(* ls14`). ZERO `JRBTopAssembly` dep, ZERO `Admitted`, ZERO custom axioms. *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_script level_update area memory save_file surface_collision object_list_processor level_main_scripts jrb_script title_screen file_select star_select.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA OpLevelScriptAndInitEval OpROMLevelScripts OpMainLevelScripts OpLevelScriptExecLoop OpFull69ReadOnlyTables OpFull70TuCallCollapse OpTopFull70Engine OpTopInit70 OpTopROTables70 OpTopLvlInitUpdateStep OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC OpTopScriptFull70A OpTopScriptFull70B.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

(* 1. Shared `ClightBigstep` Helpers (Exported for `OpTopScriptFull70D`) *)
Lemma ls70c_eval_cmd_process_offset :
  forall (ge : genv) le m k v, (k = 2 \/ k = 3 \/ k = 4 \/ k = 8 \/ k = 12) ->
    eval_expr ge empty_env le m
      (Ebinop Oor (Ebinop Oand (Econst_int (Int.repr k) tint) (Econst_int (Int.repr 3) tint) tint)
        (Ebinop Oshl (Ebinop Oand (Econst_int (Int.repr k) tint) (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tint)
          (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) tint) v -> v = Vint (Int.repr k).
Proof.
  intros ge le m k v Hk Hev; repeat match goal with
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in H; subst
  | H : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
  destruct Hk as [-> | [-> | [-> | [-> | ->]]]]; cbn [typeof tptr sizeof sem_binary_operation sem_unary_operation] in *; unfold Vptrofs in *; change Archi.ptr64 with false in *; cbn [sizeof] in *;
    repeat match goal with H : sem_notint _ _ = Some _ |- _ => cbn in H; inv H | H : sem_and _ _ _ _ _ = Some _ |- _ => cbn in H; inv H
    | H : sem_shr _ _ _ _ = Some _ |- _ => cbn in H; change (Int.ltu (Int.repr 3) Int.iwordsize) with true in H; inv H
    | H : sem_shl _ _ _ _ = Some _ |- _ => cbn in H; change (Int.ltu (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) Int.iwordsize) with true in H; inv H
    | H : sem_or _ _ _ _ _ = Some _ |- _ => cbn in H; inv H end; vm_compute; reflexivity.
Qed.

Lemma ls70c_eval_cmd_get_deref :
  forall (ge : genv) le m tid k ty ch vp v,
    le ! tid = Some vp -> (k = 2 \/ k = 3 \/ k = 4 \/ k = 8 \/ k = 12) -> access_mode ty = By_value ch ->
    eval_expr ge empty_env le m
      (Ederef (Ecast (Ebinop Oadd
        (Ebinop Oor (Ebinop Oand (Econst_int (Int.repr k) tint) (Econst_int (Int.repr 3) tint) tint)
          (Ebinop Oshl (Ebinop Oand (Econst_int (Int.repr k) tint) (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tint)
            (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) tint)
        (Ecast (Etempvar tid (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (tptr tuchar)) (tptr ty)) ty) v ->
    exists b_cmd o_cmd, vp = Vptr b_cmd o_cmd /\ Mem.load ch m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr k))) = Some v.
Proof.
  intros ge le m tid k ty ch vp v Hle Hk Ham Hev.
  inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try rewrite Ham in *; try discriminate; match goal with E : By_value _ = By_value _ |- _ => inv E end end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oadd _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hpo : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ => eapply ls70c_eval_cmd_process_offset in Hpo; [| exact Hk]; subst end.
  match goal with Hc2 : eval_expr _ _ _ _ (Ecast (Etempvar _ _) _) _ |- _ => inv Hc2; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite Hle in Ht; injection Ht as <- end.
  destruct vp as [| i | | | | b_cmd o_cmd];
    repeat match goal with
    | H : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tptr, tuchar in H; cbn [typeof] in H; try (change Archi.ptr64 with false in H); cbn in H; try discriminate H; inv H
    | H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int, tptr, tuchar in H; cbn [typeof sizeof] in H; try (change Archi.ptr64 with false in H); cbn in H; try discriminate H; inv H
    end; try congruence; try (match goal with H : Some (Vptr _ _) = Some (Vptr _ _) |- _ => inv H end).
  destruct Hk as [-> | [-> | [-> | [-> | ->]]]];
    match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add _ (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr ?n))))) = _ |- _ =>
      replace (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr n))) with (Ptrofs.repr n) in H by (vm_compute; reflexivity) end; (eexists _, _; split; [reflexivity | assumption]).
Qed.

Lemma ls70c_exec_cmd_next_stmt :
  forall (ge : genv) co b_curcmd t_a t_b t_c le m t le' m' out,
    (genv_cenv ge) ! level_script._LevelCommand = Some co ->
    field_offset (genv_cenv ge) level_script._type (co_members co) = OK (0, Full) ->
    field_offset (genv_cenv ge) level_script._size (co_members co) = OK (1, Full) ->
    Genv.find_symbol ge level_script._sCurrentCmd = Some b_curcmd -> t_a <> t_b -> t_a <> t_c ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sset t_a (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
        (Ssequence (Sset t_b (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
          (Ssequence (Sset t_c (Efield (Ederef (Etempvar t_b (tptr (Tstruct level_script._LevelCommand noattr)))
                                          (Tstruct level_script._LevelCommand noattr)) level_script._size tuchar))
            (Sassign (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr)))
              (Ecast (Ebinop Oadd (Ecast (Etempvar t_a (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar))
                (Ebinop Oshl (Etempvar t_c tuchar) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) (tptr tuchar))
                (tptr (Tstruct level_script._LevelCommand noattr))))))) t le' m' out ->
    t = E0 /\ out = Out_normal /\
    exists b_cmd o_cmd sz,
      Mem.load Mptr m b_curcmd 0 = Some (Vptr b_cmd o_cmd) /\
      Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) /\
      Mem.store Mptr m b_curcmd 0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m'.
Proof.
  intros ge co b_curcmd t_a t_b t_c le m t le' m' out Eco Hft Hfs Hs_cc Hab Hac Hexec.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Ha & Hexec & ->).
  apply ls_exec_Sset_inv in Ha as (va & Heva & -> & -> & -> & _); eapply ls_eval_global_load in Heva; [| exact Hs_cc | reflexivity].
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Hb & Hexec & ->).
  apply ls_exec_Sset_inv in Hb as (vb & Hevb & -> & -> & -> & _); eapply ls_eval_global_load in Hevb; [| exact Hs_cc | reflexivity]; rewrite Heva in Hevb; injection Hevb as <-.
  eapply ls_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hexec as (? & ? & ? & ? & Hc & Has & ->).
  apply ls_exec_Sset_inv in Hc as (vc & Hevc & -> & -> & -> & _).
  destruct va as [| | | | | b_cmd o_cmd]; try solve [exfalso; inv Hevc; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; cbn [typeof] in *; try discriminate end; match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end; match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end].
  eapply ls_eval_cmd_field_u8 in Hevc; [| exact Eco | exact Hft | exact Hfs | rewrite PTree.gss; reflexivity | right; split; reflexivity].
  eapply ls_exec_global_assign in Has; [| exact Hs_cc | reflexivity]; destruct Has as (v0 & v1 & Hev0 & Hc0 & Hst & -> & -> & ->).
  inv Hev0; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oadd _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast (Etempvar _ _) _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gso in Ht by exact Hac; rewrite PTree.gso in Ht by exact Hab; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oshl _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Hsr : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ => inv Hsr; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oshr _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hs : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv Hs; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  cbn [typeof tptr sizeof sem_binary_operation] in *; unfold Vptrofs in *; change Archi.ptr64 with false in *; cbn [sizeof] in *.
  match goal with Hsr : sem_shr _ _ _ _ = Some _ |- _ => cbn in Hsr; change (Int.ltu (Int.repr 3) Int.iwordsize) with true in Hsr; inv Hsr end.
  destruct vc as [| sz | | | |]; match goal with Hsh : sem_shl _ _ _ _ = Some _ |- _ => cbn in Hsh; try discriminate Hsh; change (Int.ltu (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) Int.iwordsize) with true in Hsh; inv Hsh end.
  change (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) with Int.zero in *; rewrite Int.shl_zero in *.
  repeat match goal with H : sem_add _ _ _ _ _ _ = Some _ |- _ => unfold sem_add, classify_add, sem_add_ptr_int, tuchar in H; cbn in H; inv H | H : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in H; cbn in H; inv H | H : Some _ = Some _ |- _ => inv H end; repeat match goal with H : match Vptr _ _ with _ => _ end = Some _ |- _ => inv H end.
  pose proof (ls_load_u8_bound _ _ _ _ Hevc) as [_ Hsz_sgn].
  replace (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints sz)) with (Ptrofs.repr (Int.unsigned sz)) in Hst
    by (unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Hsz_sgn, (Ptrofs.unsigned_repr 1) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Z.mul_1_l, Ptrofs.repr_unsigned; reflexivity).
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [reflexivity | exists b_cmd, o_cmd, sz; repeat split; assumption]].
Qed.

Local Ltac c70_inv_fn Hfc := inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *; match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end; match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac c70_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

(* 2. Exact ROM Command Decoding, `CMD_NEXT`, Target Resolution & Course Table *)
Lemma ls70c_rom_static_extra :
  forallb (fun '(id, gv) => (init_data_list_size (gvar_init gv) <? 65536)) ls70_linked_rom_scripts = true /\
  norepet_pos_b (prog_defs_names (program_of_program level_main_scripts.prog)) = true /\
  (let dm := prog_defmap jrb_script.prog in
   dm ! jrb_script._level_jrb_entry = Some (Gvar jrb_script.v_level_jrb_entry) /\ dm ! jrb_script._script_func_local_1 = Some (Gvar jrb_script.v_script_func_local_1) /\
   dm ! jrb_script._script_func_local_2 = Some (Gvar jrb_script.v_script_func_local_2) /\ dm ! jrb_script._script_func_local_3 = Some (Gvar jrb_script.v_script_func_local_3) /\
   dm ! jrb_script._script_func_local_4 = Some (Gvar jrb_script.v_script_func_local_4) /\ dm ! jrb_script._script_func_local_5 = Some (Gvar jrb_script.v_script_func_local_5)) /\
  (prog_defmap save_file.prog) ! save_file._gLevelToCourseNumTable = Some (Gvar save_file.v_gLevelToCourseNumTable) /\
  forallb (fun k => match nth_error (gvar_init save_file.v_gLevelToCourseNumTable) k with
    | Some (Init_int8 i) => let s := Int.signed (Int.sign_ext 8 i) in (0 <=? s) && (s <=? 25) && Bool.eqb (Z.eqb s 3) (Nat.eqb k 11) | _ => false end) (seq 0 38) = true /\
  forallb (fun d => Z.eqb (init_data_size d) 1) (gvar_init save_file.v_gLevelToCourseNumTable) = true /\
  gvar_volatile save_file.v_gLevelToCourseNumTable = false.
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.
Lemma ls70c_norepet_70 : forall lp, jrb_linked_full_70 lp -> list_norepet (prog_defs_names lp).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  assert (Hlk : forall p1 p2 p : Clight.program, link p1 p2 = Some p -> list_norepet (prog_defs_names p))
    by (intros p1 p2 p H; unfold link, Ctypes.Linker_program, Ctypes.link_program in H; destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate]; destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate]; destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv H; unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & _ & ->); exact (PTree.elements_keys_norepet _)).
  assert (Hc : forall l p q, l <> [] -> link_chain p l = Some q -> list_norepet (prog_defs_names q))
    by (induction l as [| a r IH]; intros p q Hne Hch; [contradiction | cbn [link_chain] in Hch; destruct (link p a) eqn:E; [destruct r; [inv Hch; exact (Hlk _ _ _ E) | exact (IH _ _ ltac:(discriminate) Hch)] | discriminate]]).
  intros lp H70; apply (Hc (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp); [intro E; apply (f_equal (@List.length _)) in E; rewrite !app_length in E; cbn in E; lia | exact H70].
Qed.
Local Opaque Ctypes.Linker_program Linking.Linker_prog.

Local Lemma ls70c_rom_gvar_in_lp :
  forall lp id gv b, jrb_linked_full_70 lp -> In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b ->
    exists gv', Genv.find_var_info (globalenv lp) b = Some gv' /\ gvar_init gv' = gvar_init gv /\ gvar_volatile gv' = false /\ init_data_list_size (gvar_init gv) < 65536.
Proof.
  intros lp id gv b H70 Hin Hs; pose proof (ls70c_norepet_70 lp H70) as Hnr.
  pose proof (proj1 (forallb_forall _ _) (proj1 ls70_rom_and_70tu_static_audits) (id, gv) Hin) as Hsc.
  unfold ls70_script_ok in Hsc; cbn [snd] in Hsc; destruct (decode_gvar_script gv) as [cmds|] eqn:Edec; [| discriminate Hsc].
  apply andb_prop in Hsc as [Hsc Hne_c]; apply andb_prop in Hsc as [Hsc _]; apply andb_prop in Hsc as [Hnv _]; apply negb_true_iff in Hnv.
  assert (Hne : gvar_init gv <> []) by (intro E; unfold decode_gvar_script in Edec; rewrite E in Edec; cbn in Edec; inv Edec; discriminate Hne_c).
  assert (Hns : forall sz, gvar_init gv <> [Init_space sz]) by (intros sz E; unfold decode_gvar_script in Edec; rewrite E in Edec; cbn in Edec; discriminate).
  destruct ls70c_rom_static_extra as (H65 & Hnrm & (Dj0 & Dj1 & Dj2 & Dj3 & Dj4 & Dj5) & _).
  pose proof (proj1 (Z.ltb_lt _ _) (proj1 (forallb_forall _ _) H65 (id, gv) Hin)) as Hlt65.
  unfold ls70_linked_rom_scripts in Hin; apply in_app_or in Hin as [Hm | Hj].
  - assert (Hdm : (prog_defmap level_main_scripts.prog) ! id = Some (Gvar gv))
      by (unfold main_defined_scripts in Hm; apply in_flat_map in Hm as ([i gd] & Hpd & Hw); destruct gd as [| g0]; [contradiction |]; destruct (gvar_init g0); [contradiction |]; destruct Hw as [E | []]; inv E;
          exact (prog_defmap_norepet (program_of_program level_main_scripts.prog) id (Gvar gv) (norepet_pos_b_sound _ Hnrm) Hpd)).
    destruct (lo_resolves_gvar_init_def level_main_scripts.prog lp id gv Hnr (jrb_full_70_LO_lms lp H70) Hdm Hne Hns) as (b0 & gv' & Sb0 & Vb0 & Gi & Gv); rewrite Hs in Sb0; inv Sb0; rewrite Hnv in Gv; exists gv'; repeat split; assumption.
  - assert (Hdm : (prog_defmap jrb_script.prog) ! id = Some (Gvar gv)) by (unfold jrb_6_scripts in Hj; cbn [In] in Hj; destruct Hj as [E | [E | [E | [E | [E | [E | []]]]]]]; inv E; assumption).
    destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo); destruct (lo_resolves_gvar_init_def jrb_script.prog lp id gv Hnr (linkorder_trans _ _ _ (jrb_core_LO_jrb_script lc Hc) Hlo) Hdm Hne Hns) as (b0 & gv' & Sb0 & Vb0 & Gi & Gv); rewrite Hs in Sb0; inv Sb0; rewrite Hnv in Gv; exists gv'; repeat split; assumption.
Qed.

Theorem ls70_rom_cmd_at_exact :
  forall lp m_init m b_cmd o_cmd op,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    ls70_valid_script_ptr (globalenv lp) m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    exists id gv cmds c hdr,
      In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol (globalenv lp) id = Some b_cmd /\
      decode_gvar_script gv = Some cmds /\ In (Ptrofs.unsigned o_cmd, c) (decoded_cmd_offsets cmds 0) /\
      ls70_cmd_ok ls70_linked_rom_script_ids ls70_unlinked_extern_level_ids c = true /\
      Int.unsigned op = dc_opcode c /\ 0 <= dc_opcode c < 61 /\ 4 <= 4 * Z.of_nat (dc_words c) < 256 /\
      Ptrofs.unsigned o_cmd + 4 * Z.of_nat (dc_words c) < 65536 /\
      Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint (Int.repr (4 * Z.of_nat (dc_words c)))) /\
      Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 2))) = Some (Vint (Int.repr (Z.land (Z.shiftr (Int.unsigned hdr) 8) 255))) /\
      nth_error (dc_args c) 0 = Some (Init_int32 hdr) /\
      ls70_valid_script_ptr (globalenv lp) m_init m (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat (dc_words c))))) /\
      (forall w sym o, nth_error (dc_args c) w = Some (Init_addrof sym o) ->
         exists bs, Genv.find_symbol (globalenv lp) sym = Some bs /\
           Mem.load Mptr m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat w)))) = Some (Vptr bs o)).
Proof.
  assert (Hfl : forall l a b, fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) l (a + b) = a + fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) l b)
    by (induction l as [| x r IH]; intros a b; cbn [fold_left]; [reflexivity | replace (a + b + 4 * Z.of_nat (dc_words x)) with (a + (b + 4 * Z.of_nat (dc_words x))) by lia; exact (IH _ _)]).
  assert (Hnx : forall cmds ofs c_ofs c, In (c_ofs, c) (decoded_cmd_offsets cmds ofs) ->
    (exists c2, In (c_ofs + 4 * Z.of_nat (dc_words c), c2) (decoded_cmd_offsets cmds ofs)) \/ c_ofs + 4 * Z.of_nat (dc_words c) = ofs + fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) cmds 0)
    by (induction cmds as [| x r IH]; intros ofs c_ofs c Hin; cbn [decoded_cmd_offsets In] in Hin; [contradiction | destruct Hin as [E | Hr]; [inv E; destruct r as [| y r']; cbn [decoded_cmd_offsets fold_left]; [right; lia | left; exists y; right; left; reflexivity] | destruct (IH _ _ _ Hr) as [[c2 H2] | Hend]; [left; exists c2; right; exact H2 | right; rewrite Hend; cbn [fold_left]; rewrite Z.add_0_l, <- (Z.add_0_r (4 * Z.of_nat (dc_words x))), Hfl; lia]]]).
  assert (Hbd : forall cmds ofs c_ofs c, In (c_ofs, c) (decoded_cmd_offsets cmds ofs) -> ofs <= c_ofs /\ c_ofs + 4 * Z.of_nat (dc_words c) <= ofs + fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) cmds 0).
  { assert (Hnn : forall l a, a <= fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) l a) by (induction l as [| x r IH]; intros a; cbn [fold_left]; [lia | eapply Z.le_trans; [| exact (IH _)]; lia]).
    induction cmds as [| x r IH]; intros ofs c_ofs c Hin; cbn [decoded_cmd_offsets In] in Hin; [contradiction | destruct Hin as [E | Hr]; [inv E; cbn [fold_left]; rewrite Z.add_0_l, <- (Z.add_0_r (4 * Z.of_nat (dc_words c))), Hfl; pose proof (Hnn r 0); lia | destruct (IH _ _ _ Hr); cbn [fold_left]; rewrite Z.add_0_l, <- (Z.add_0_r (4 * Z.of_nat (dc_words x))), Hfl; lia]]. }
  assert (Htk : forall n l h t, take_init n l = Some (h, t) -> l = h ++ t /\ List.length h = n) by (induction n; intros l h t H; cbn in H; [inv H; auto | destruct l; [discriminate | destruct (take_init n l) as [[h1 t1]|] eqn:E; [inv H; destruct (IHn _ _ _ E) as [-> <-]; auto | discriminate]]]).
  assert (Hsz4_l : forall l, (forall x, In x l -> init_data_size x = 4) -> init_data_list_size l = 4 * Z.of_nat (List.length l)) by (induction l; intros H; cbn; [lia | rewrite (H a (or_introl eq_refl)), (IHl (fun y Hy => H y (or_intror Hy))); lia]).
  assert (Happ_s : forall l1 l2, init_data_list_size (l1 ++ l2) = init_data_list_size l1 + init_data_list_size l2) by (induction l1; intros l2; cbn; [lia | rewrite IHl1; lia]).
  assert (Hts : forall fuel ds cmds, (forall x, In x ds -> init_data_size x = 4) -> decode_cmds fuel ds = Some cmds -> init_data_list_size ds = fold_left (fun acc x => acc + 4 * Z.of_nat (dc_words x)) cmds 0).
  { induction fuel as [| fuel IH]; intros ds cmds Hsz Hdec; [destruct ds as [| []]; cbn in Hdec; [inv Hdec; reflexivity | discriminate..] |].
    destruct ds as [| [| | i | | | | |] ds']; cbn [decode_cmds] in Hdec; [inv Hdec; reflexivity | discriminate | discriminate | | discriminate | discriminate | discriminate | discriminate | discriminate].
    set (sz_b := Z.land (Z.shiftr (Int.unsigned i) 16) 255) in *; destruct ((sz_b <? 4) || negb (Z.eqb (sz_b mod 4) 0)); [discriminate |].
    destruct (take_init (Z.to_nat (sz_b / 4)) (Init_int32 i :: ds')) as [[args rest]|] eqn:Et; [| discriminate]; destruct (decode_cmds fuel rest) as [rc|] eqn:Er; [| discriminate]; inv Hdec; destruct (Htk _ _ _ _ Et) as [Eapp Elen].
    rewrite Eapp, Happ_s, (Hsz4_l args ltac:(intros x Hx; apply Hsz; rewrite Eapp; apply in_or_app; left; exact Hx)), Elen, (IH rest rc ltac:(intros x Hx; apply Hsz; rewrite Eapp; apply in_or_app; right; exact Hx) Er).
    cbn [fold_left dc_words]; rewrite Z.add_0_l, <- (Z.add_0_r (4 * Z.of_nat (Z.to_nat (sz_b / 4)))), Hfl; clearbody sz_b; lia. }
  intros lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hld0.
  destruct Hvp as [(id & gv & b & o & cmds & c & Hin & Hs & Hff & Ev & Hunch & Edec & Hco) | (b & o & Ev & _ & Hnp)];
    [| injection Ev as <- <-; exfalso; eapply Hnp; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hld0) (Ptrofs.unsigned o_cmd) ltac:(cbn; lia))].
  injection Ev as <- <-; pose proof (proj1 (forallb_forall _ _) (proj1 ls70_rom_and_70tu_static_audits) (id, gv) Hin) as Hsc.
  unfold ls70_script_ok in Hsc; cbn [snd] in Hsc; rewrite Edec in Hsc; apply andb_prop in Hsc as [Hsc _]; apply andb_prop in Hsc as [Hsc Hall_c]; apply andb_prop in Hsc as [_ Hall_sz4].
  assert (Hsz4 : forall x, In x (gvar_init gv) -> init_data_size x = 4) by (intros x Hx; apply Z.eqb_eq; exact (proj1 (forallb_forall _ _) Hall_sz4 x Hx)).
  assert (Hc_in : In c cmds) by (clear -Hco; revert Hco; generalize 0; induction cmds as [| x r IH]; intros z H; cbn in H; [contradiction | destruct H as [E | Hr]; [inv E; left; reflexivity | right; exact (IH _ Hr)]]).
  pose proof (proj1 (forallb_forall _ _) Hall_c c Hc_in) as Hcok.
  assert (Hbnds : 0 <= dc_opcode c < 61 /\ 4 <= 4 * Z.of_nat (dc_words c) < 256)
    by (unfold ls70_cmd_ok in Hcok; apply andb_prop in Hcok as [Hcok _]; apply andb_prop in Hcok as [Hcok H4]; apply andb_prop in Hcok as [Hcok H3]; apply andb_prop in Hcok as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; apply Z.leb_le in H3; apply Z.ltb_lt in H4; lia).
  destruct (ls70c_rom_gvar_in_lp lp id gv b_cmd H70 Hin Hs) as (gv' & Hvi & Hgi & Hgv_nv & Hlt65).
  pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as (Hrp0 & Hpm0 & Hls0 & Hlb_all); specialize (Hls0 Hgv_nv); specialize (Hlb_all Hgv_nv); rewrite Hgi in Hrp0, Hpm0, Hls0, Hlb_all.
  destruct (ls70_decode_cmds_at _ _ _ 0 m_init (globalenv lp) b_cmd Hsz4 Edec Hls0 _ _ Hco) as [(hdr & Hnth0 & Eop & Esz & Hld32) Haddrof].
  assert (Hlb4 : exists b0 b1 b2 b3, Mem.loadbytes m_init b_cmd (Ptrofs.unsigned o_cmd) 4 = Some [Byte b0; Byte b1; Byte b2; Byte b3]).
  { assert (Hba : forall l1 l2, Genv.bytes_of_init_data_list (globalenv lp) (l1 ++ l2) = Genv.bytes_of_init_data_list (globalenv lp) l1 ++ Genv.bytes_of_init_data_list (globalenv lp) l2) by (induction l1; intros l2; cbn; [reflexivity | rewrite IHl1, app_assoc; reflexivity]).
    assert (Hbo : forall fuel ds0 ofs0 m0 b0, (forall x, In x ds0 -> init_data_size x = 4) -> Mem.loadbytes m0 b0 ofs0 (init_data_list_size ds0) = Some (Genv.bytes_of_init_data_list (globalenv lp) ds0) ->
      forall cmds0 c_ofs0 c0 hdr0, decode_cmds fuel ds0 = Some cmds0 -> In (c_ofs0, c0) (decoded_cmd_offsets cmds0 ofs0) -> nth_error (dc_args c0) 0 = Some (Init_int32 hdr0) ->
      exists by0 by1 by2 by3, Mem.loadbytes m0 b0 c_ofs0 4 = Some [Byte by0; Byte by1; Byte by2; Byte by3]).
    { induction fuel as [| f IH]; intros ds0 ofs0 m0 b0 Hsz0 Hlb0 cmds0 c_ofs0 c0 hdr0 Hd Hi Hn0;
        [destruct ds0 as [| []]; cbn [decode_cmds] in Hd; [inv Hd; contradiction | discriminate..] |].
      destruct ds0 as [| [| | i | | | | |] ds']; cbn [decode_cmds] in Hd; [inv Hd; contradiction | discriminate | discriminate | | discriminate | discriminate | discriminate | discriminate | discriminate].
      set (sz_b := Z.land (Z.shiftr (Int.unsigned i) 16) 255) in *; destruct ((sz_b <? 4) || negb (Z.eqb (sz_b mod 4) 0)); [discriminate |].
      destruct (take_init (Z.to_nat (sz_b / 4)) (Init_int32 i :: ds')) as [[args rest]|] eqn:Et; [| discriminate]; destruct (decode_cmds f rest) as [rc|] eqn:Er; [| discriminate]; inv Hd; destruct (Htk _ _ _ _ Et) as [Eapp Elen].
      cbn [decoded_cmd_offsets In] in Hi; destruct Hi as [Eq | Hrest].
      - inv Eq; cbn [init_data_list_size init_data_size Genv.bytes_of_init_data_list Genv.bytes_of_init_data] in Hlb0;
        destruct (Mem.loadbytes_split _ _ _ 4 (init_data_list_size ds') _ Hlb0 ltac:(lia) ltac:(pose proof (init_data_list_size_pos ds'); lia)) as (p1 & p2 & Hp1 & _ & Ecat);
        pose proof (Mem.loadbytes_length _ _ _ _ _ Hp1) as L1; pose proof (encode_int_length 4 (Int.unsigned i)) as Le4;
        destruct (encode_int 4 (Int.unsigned i)) as [| by0 [| by1 [| by2 [| by3 [|]]]]]; cbn in Le4; try lia;
        cbn [inj_bytes app] in Ecat; destruct p1 as [| x0 [| x1 [| x2 [| x3 [|]]]]]; cbn in L1; try lia; inv Ecat; exists by0, by1, by2, by3; exact Hp1.
      - rewrite Eapp, Happ_s, Hba in Hlb0; destruct (Mem.loadbytes_split _ _ _ (init_data_list_size args) (init_data_list_size rest) _ Hlb0 ltac:(apply init_data_list_size_pos) ltac:(apply init_data_list_size_pos)) as (p1 & p2 & Hp1 & Hp2 & Ecat).
        assert (Hbl : List.length (Genv.bytes_of_init_data_list (globalenv lp) args) = Z.to_nat (init_data_list_size args)).
        { clear; induction args as [| d r IHr]; [reflexivity | cbn [Genv.bytes_of_init_data_list init_data_list_size]; rewrite app_length, IHr;
            assert (Hdl : List.length (Genv.bytes_of_init_data (globalenv lp) d) = Z.to_nat (init_data_size d)) by (destruct d as [| | | | | | z | sym ofs]; cbn [Genv.bytes_of_init_data init_data_size]; unfold Mptr, inj_bytes; change Archi.ptr64 with false; try (rewrite !map_length, encode_int_length; reflexivity); [rewrite repeat_length; lia | destruct (Genv.find_symbol (globalenv lp) sym); reflexivity]);
            rewrite Hdl; pose proof (init_data_size_pos d); pose proof (init_data_list_size_pos r); lia]. }
        assert (Ep2 : p2 = Genv.bytes_of_init_data_list (globalenv lp) rest) by (pose proof (Mem.loadbytes_length _ _ _ _ _ Hp1) as L1; rewrite <- Hbl in L1; clear -Ecat L1; revert p1 Ecat L1; induction (Genv.bytes_of_init_data_list (globalenv lp) args) as [| a r IH]; intros [| b p1'] E L; cbn [app List.length] in E, L; try lia; [symmetry; exact E | inv E; exact (IH p1' H1 (eq_add_S _ _ L))]).
        rewrite Ep2, (Hsz4_l args ltac:(intros x Hx; apply Hsz0; rewrite Eapp; apply in_or_app; left; exact Hx)), Elen in Hp2; exact (IH rest (ofs0 + 4 * Z.of_nat (Z.to_nat (sz_b / 4))) m0 b0 ltac:(intros x Hx; apply Hsz0; rewrite Eapp; apply in_or_app; right; exact Hx) Hp2 rc c_ofs0 c0 hdr0 Er Hrest Hn0). }
    exact (Hbo _ _ 0 m_init b_cmd Hsz4 Hlb_all cmds (Ptrofs.unsigned o_cmd) c hdr Edec Hco Hnth0). }
  destruct Hlb4 as (b0 & b1 & b2 & b3 & Hlb).
  destruct (ls70_load_int32_be_bytes m_init b_cmd (Ptrofs.unsigned o_cmd) hdr b0 b1 b2 b3 Hlb Hld32) as (Lb0 & Lb1 & Lb2 & _).
  pose proof (Hbd _ _ _ _ Hco) as [Ho_ge Ho_le]; rewrite <- (Hts _ _ _ Hsz4 Edec) in Ho_le.
  assert (Hadd : forall k, 0 <= k <= 4 * Z.of_nat (dc_words c) -> Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr k)) = Ptrofs.unsigned o_cmd + k)
    by (intros k Hk; unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr k), Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); reflexivity).
  assert (Hu_ld : forall ch ofs v, Mem.load ch m_init b_cmd ofs = Some v -> Mem.load ch m b_cmd ofs = Some v) by (intros ch ofs v Hl; eapply Mem.load_unchanged_on; [exact Hunch | intros; reflexivity | exact Hl]).
  pose proof (Hu_ld _ _ _ Lb0) as Lb0'; rewrite Hld0 in Lb0'; inv Lb0'.
  assert (Eop_u : Int.unsigned (Int.repr (Z.shiftr (Int.unsigned hdr) 24)) = dc_opcode c) by (rewrite <- Eop; rewrite Int.unsigned_repr; [reflexivity | change Int.max_unsigned with 4294967295; lia]).
  assert (Ho65 : Ptrofs.unsigned o_cmd + 4 * Z.of_nat (dc_words c) < 65536) by lia.
  exists id, gv, cmds, c, hdr; refine (conj Hin (conj Hs (conj Edec (conj Hco (conj Hcok (conj Eop_u (conj (proj1 Hbnds) (conj (proj2 Hbnds) (conj Ho65 _))))))))).
  split; [rewrite Hadd by lia; rewrite Esz; exact (Hu_ld _ _ _ Lb1) | split; [rewrite Hadd by lia; exact (Hu_ld _ _ _ Lb2) | split; [exact Hnth0 | split]]].
  - destruct (Hnx _ _ _ _ Hco) as [[c2 Hc2] | Hend].
    + left; exists id, gv, b_cmd, (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat (dc_words c)))), cmds, c2; rewrite Hadd by lia; refine (conj Hin (conj Hs (conj Hff (conj eq_refl (conj Hunch (conj Edec Hc2)))))).
    + right; exists b_cmd, (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat (dc_words c)))); split; [reflexivity | split; [exact Hff |]]; rewrite Hadd by lia; rewrite Hend, Z.add_0_l, <- (Hts _ _ _ Hsz4 Edec); intros k p Hp;
      assert (Hvb0 : Mem.valid_block m_init b_cmd) by (eapply Mem.perm_valid_block; exact (Hrp0 0 ltac:(lia))); pose proof (proj1 (Hpm0 _ k p (proj2 (Mem.unchanged_on_perm _ _ _ Hunch b_cmd _ k p eq_refl Hvb0) Hp))); lia.
  - intros w sym o Hnw; destruct (Haddrof w sym o Hnw) as (bs0 & Hsb & Hlb0); exists bs0; split; [exact Hsb |].
    assert (Hw : (w < dc_words c)%nat).
    { pose proof (proj1 (nth_error_Some (dc_args c) w) ltac:(rewrite Hnw; discriminate)) as Hltw.
      assert (Hla : forall fuel ds0 cmds0 c0, decode_cmds fuel ds0 = Some cmds0 -> In c0 cmds0 -> List.length (dc_args c0) = dc_words c0).
      { clear; induction fuel as [| f IH]; intros ds0 cmds0 c0 Hd Hi; [destruct ds0 as [| []]; cbn [decode_cmds] in Hd; [inv Hd; contradiction | discriminate..] |];
        destruct ds0 as [| [| | i | | | | |] ds']; cbn [decode_cmds] in Hd; [inv Hd; contradiction | discriminate | discriminate | | discriminate | discriminate | discriminate | discriminate | discriminate];
        destruct ((_ <? 4) || _); [discriminate |]; destruct (take_init _ _) as [[a r]|] eqn:Et; [| discriminate]; destruct (decode_cmds f r) as [rc|] eqn:Er; [| discriminate]; inv Hd;
        destruct Hi as [<- | Hr]; [cbn; clear -Et; revert Et; generalize (Init_int32 i :: ds') a r; induction (Z.to_nat _); intros l a0 r0 E; cbn in E; [inv E; reflexivity | destruct l; [discriminate | destruct (take_init n l) as [[h t]|] eqn:E2; [inv E; cbn; f_equal; exact (IHn _ _ _ E2) | discriminate]]] | exact (IH _ _ _ Er Hr)]. }
      rewrite (Hla _ _ _ _ Edec Hc_in) in Hltw; exact Hltw. }
    rewrite Hadd by lia; exact (Hu_ld _ _ _ Hlb0).
Qed.

Lemma ls70_resolves_lvl_init_from_save_file : forall lp, jrb_linked_full_70 lp -> resolves_lp lp level_update._lvl_init_from_save_file (Internal level_update.f_lvl_init_from_save_file).
Proof. intros lp H; eapply linkorder_resolves_funct; [exact (ls70_LO_lu lp H) | vm_compute; reflexivity]. Qed.

Theorem ls70_call_target_exact :
  forall lp m_init m b_cmd o_cmd op vf fd,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    ls70_valid_script_ptr (globalenv lp) m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) -> (Int.unsigned op = 17 \/ Int.unsigned op = 18) ->
    Mem.load Mptr m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 4))) = Some vf -> Genv.find_funct (globalenv lp) vf = Some fd ->
    fd = Internal level_update.f_lvl_init_or_update \/ fd = Internal level_update.f_lvl_init_from_save_file.
Proof.
  intros lp m_init m b_cmd o_cmd op vf fd H70 Hinit Hvp Hld0 Hop Hld4 Hff.
  destruct (ls70_rom_cmd_at_exact lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hld0) as (id & gv & cmds & c & hdr & _ & _ & _ & _ & Hcok & Eop & _ & _ & _ & _ & _ & _ & _ & Had).
  unfold ls70_cmd_ok in Hcok; apply andb_prop in Hcok as [_ Htag].
  replace (Z.eqb (dc_opcode c) 0x11 || Z.eqb (dc_opcode c) 0x12) with true in Htag by (rewrite <- Eop; destruct Hop as [-> | ->]; reflexivity).
  unfold ls70_word_addrof_in in Htag; destruct (nth_error (dc_args c) 1) as [d1|] eqn:En1; [| discriminate Htag]; destruct d1; try discriminate Htag.
  apply andb_prop in Htag as [Ho0 Hin2]; pose proof (Ptrofs.eq_spec i0 Ptrofs.zero) as Hps; rewrite Ho0 in Hps; subst i0.
  destruct (Had 1%nat i Ptrofs.zero En1) as (bs & Hbs & Hld4'); change (4 * Z.of_nat 1) with 4 in Hld4'; rewrite Hld4 in Hld4'; inv Hld4'.
  cbn [existsb orb] in Hin2; rewrite orb_false_r in Hin2; apply orb_prop in Hin2 as [E1 | E2];
    [apply Pos.eqb_eq in E1; subst i; right; destruct (ls70_resolves_lvl_init_from_save_file lp H70) as (b0 & Hs0 & Hf0); rewrite Hbs in Hs0; inv Hs0; rewrite Hf0 in Hff; inv Hff; reflexivity
    | apply Pos.eqb_eq in E2; subst i; left; destruct (ls70_resolves_lvl_init_or_update lp H70) as (b0 & Hs0 & Hf0); rewrite Hbs in Hs0; inv Hs0; rewrite Hf0 in Hff; inv Hff; reflexivity].
Qed.


(* 3. Generic 70-TU Call-Closed No-Write Engine on `ls70_14_ids` *)
Fixpoint stmt_call_closed_nw (s_pt w_pt : PTree.t unit) (s : statement) : bool :=
  match s with
  | Sassign (Evar id _) _ => match w_pt ! id with Some _ => false | None => true end
  | Sassign lhs _ => expr_noblk_pt pt_ls70_14 lhs
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => match s_pt ! fid with Some _ => true | None => false end
  | Scall _ _ _ => false
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => stmt_call_closed_nw s_pt w_pt a && stmt_call_closed_nw s_pt w_pt b
  | Slabel _ a => stmt_call_closed_nw s_pt w_pt a | Sswitch _ ls => ls_call_closed_nw s_pt w_pt ls | _ => true
  end
with ls_call_closed_nw (s_pt w_pt : PTree.t unit) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_call_closed_nw s_pt w_pt a && ls_call_closed_nw s_pt w_pt r end.

Definition check_closed_set_nw (s_ids w_ids : list ident) : bool :=
  let s_pt := ids_to_ptree s_ids in let w_pt := ids_to_ptree w_ids in
  forallb (fun q => forallb (fun '(id, gd) => match gd with Gfun (Internal f) => match s_pt ! id with
    | Some _ => stmt_call_closed_nw s_pt w_pt (fn_body f) && forallb (fun '(vid, _) => match s_pt ! vid with Some _ => false | None => true end) (fn_vars f)
    | None => true end | _ => true end) (prog_defs q)) jrb_full_tus &&
  forallb (fun id0 => match w_pt ! id0 with Some _ => true | None => false end) w_ids.

Lemma ls70c_assign_loc_unch : forall (ge : genv) b0 ty m loc ofs bf v m', loc <> b0 -> assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof. intros ge b0 ty m loc ofs bf v m' Hne Ha; inv Ha; [eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] | lazymatch goal with H : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv H; eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] end]. Qed.
Theorem op_full70_closed_set_unch_ls14 :
  forall lp b_save bm b_pool s_ids w_ids id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    check_closed_set_nw s_ids w_ids = true -> In id0 ls70_14_ids -> In id0 w_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forall fid bf fd m vargs t m' vres,
      Genv.find_symbol (globalenv lp) fid = Some bf -> (ids_to_ptree s_ids) ! fid = Some tt -> Genv.find_funct_ptr (globalenv lp) bf = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool s_ids w_ids id0 b0 H70 Habi Hchk Hi14 Hiw Hsym; set (ge := globalenv lp) in *; set (s_pt := ids_to_ptree s_ids) in *; set (w_pt := ids_to_ptree w_ids) in *.
  unfold check_closed_set_nw in Hchk; cbv zeta in Hchk; apply andb_prop in Hchk as [Hcl Hw_in]; pose proof (proj1 (forallb_forall _ _) Hw_in id0 Hiw) as Hw0; change (ids_to_ptree w_ids) with w_pt in Hw0; destruct (w_pt ! id0) as [[]|] eqn:Ew0; [| cbn beta in Hw0; rewrite Ew0 in Hw0; discriminate Hw0].
  destruct ls70_14_noblk_70tu_audit as [Hall14 Hpt14]; pose proof (proj1 (forallb_forall _ _) Hpt14 id0 Hi14) as Hpt0; destruct (pt_ls70_14 ! id0) as [[]|] eqn:Ept0; [| cbn beta in Hpt0; rewrite Ept0 in Hpt0; discriminate Hpt0].
  pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Horig : forall id bf fn, Genv.find_symbol ge id = Some bf -> Genv.find_funct_ptr ge bf = Some (Internal fn) -> exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q)).
  { intros id bf fn Hs Hf; apply Genv.find_funct_ptr_iff in Hf; pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn))) (ex_intro _ bf (conj Hs Hf))) as Hdm.
    destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)]; [exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm)] |].
    apply in_app_or in Hq as [Hc | Htl]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)] |].
    apply in_app_or in Htl as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)] |].
    exfalso; assert (Hmem : In fn (prog_internal_fns_ls level_main_scripts.prog)) by (apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact (in_prog_defmap _ _ Hqdm) | left; reflexivity]); rewrite main_scripts_pure_data_tu in Hmem; contradiction. }
  assert (Hev : forall e le m, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m -> (forall a v, eval_expr ge e le m a v -> expr_noblk_pt pt_ls70_14 a = true -> val_no_blk b0 v) /\ (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_noblk_pt pt_ls70_14 a = true -> loc <> b0)).
  { clear -Hsym Ept0; intros e le m He Hle Hm; assert (Hu : forall op v1 t1 v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v) by (intros op v1 t1 v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H; repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv);
    assert (Hb : forall op v1 t1 v2 t2 v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v) by (intros op v1 t1 v2 t2 v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H; repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2);
    apply (eval_expr_lvalue_ind ge e le m (fun a v => expr_noblk_pt pt_ls70_14 a = true -> val_no_blk b0 v) (fun a loc ofs bf => lval_noblk_pt pt_ls70_14 a = true -> loc <> b0));
      intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1); try (eapply Hu; [apply H0; exact H2 | exact H1]); try (apply andb_prop in H4 as [A B]; eapply Hb; [apply H0; exact A | apply H2; exact B | exact H3]); try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption); try (match goal with IH : _ -> ?x <> b0, Hx : expr_noblk_pt _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate;
      [inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end); (destruct a; try (inv H; fail); cbn [expr_noblk_pt lval_noblk_pt typeof] in *; [inv H; [eapply He; eassumption | destruct (peq i id0) as [-> | Hn]; [rewrite Ept0 in H2; unfold is_by_value_ty in H2; match goal with Ham : access_mode _ = _ |- _ => rewrite Ham in H2; discriminate H2 end | eapply Genv.global_addresses_distinct; [exact Hn | eassumption | exact Hsym]]] | exact (H0 H2) | exact (H0 H2)])
      | destruct (peq id id0) as [-> | Hn]; [rewrite Ept0 in H1; discriminate | eapply Genv.global_addresses_distinct; [exact Hn | eassumption | exact Hsym]]]. }
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m -> eval_exprlist ge e le m al tys va -> forallb (expr_noblk_pt pt_ls70_14) al = true -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | cbn in Hfa; apply andb_prop in Hfa as [A B]; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (Hev _ _ _ He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hsw : forall s_ok (ls_ok : labeled_statements -> bool), (forall l, ls_ok l = true -> s_ok (seq_of_labeled_statement l) = true) -> (forall l n, ls_ok l = true -> ls_ok (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_ok l1 = true | None => True end) -> forall ls n, ls_ok ls = true -> s_ok (seq_of_labeled_statement (select_switch n ls)) = true)
    by (intros s_ok ls_ok Hsq Hc ls n H; apply Hsq; unfold select_switch; destruct (Hc ls n H); destruct (select_switch_case n ls); assumption).
  set (P_st := fun e le m s (_ : trace) le' m' out => stmt_no_bi_ext s = true -> stmt_noblk_pt pt_ls70_14 s = true -> stmt_call_closed_nw s_pt w_pt s = true ->
    (forall id, s_pt ! id = Some tt -> e ! id = None) -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\ Mem.unchanged_on (fun b _ => b = b0) m m' /\ match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun m fd vargs (_ : trace) m' vres => (exists fid bf, Genv.find_symbol ge fid = Some bf /\ s_pt ! fid = Some tt /\ Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; refine (conj _ (conj _ (conj _ (conj (Mem.unchanged_on_refl _ _) I)))); assumption.
  - intros e le m a1 a2 loc ofs bf v2 v m' Hlv Hex Hca Ha _ Hok Hcn _ Hvb Hm He Hle; cbn in Hok, Hcn;
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (Hev _ _ _ He Hle Hm) _ _ Hex Hok) Hca) Ha) as [Hv' Hm'];
      assert (Hne : loc <> b0) by (destruct a1; try (inv Hlv; fail); [inv Hlv; [exact (He _ _ _ ltac:(eassumption)) | destruct (peq i id0) as [-> | Hn]; [rewrite Ew0 in Hcn; discriminate | eapply Genv.global_addresses_distinct; [exact Hn | eassumption | exact Hsym]]] | inv Hlv; exact (proj1 (Hev _ _ _ He Hle Hm) _ _ ltac:(eassumption) Hcn) | inv Hlv; exact (proj1 (Hev _ _ _ He Hle Hm) _ _ ltac:(eassumption) Hcn)]);
      exact (conj Hv' (conj Hm' (conj Hle (conj (ls70c_assign_loc_unch _ _ _ _ _ _ _ _ _ Hne Ha) I)))).
  - intros e le m id a v Hex _ Hok _ _ Hvb Hm He Hle; pose proof (proj1 (Hev _ _ _ He Hle Hm) _ _ Hex Hok) as Hv; refine (conj Hvb (conj Hm (conj _ (conj (Mem.unchanged_on_refl _ _) I)))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
  - intros e le m oid a al ta tr cc vf va f t m' vres _ Hef Hal Hff _ _ IH _ Hok Hcn Henv Hvb Hm He Hle; cbn in Hok, Hcn; apply andb_prop in Hok as [_ Hal_ok];
      destruct a as [| | | | fid tf | | | | | | | | |]; try discriminate Hcn; destruct tf; try discriminate Hcn; destruct (s_pt ! fid) as [[]|] eqn:Esi; [| discriminate Hcn];
    assert (Hfp : exists fid0 bf, Genv.find_symbol ge fid0 = Some bf /\ s_pt ! fid0 = Some tt /\ Genv.find_funct_ptr ge bf = Some f) by (clear -Hef Hff Henv Esi; inv Hef; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite (Henv fid Esi) in *; discriminate | lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; rewrite Genv.find_funct_find_funct_ptr in Hff; lazymatch goal with Hs : Genv.find_symbol _ fid = Some ?bl |- _ => exists fid, bl; exact (conj Hs (conj Esi Hff)) end end] end);
      destruct (IH Hfp Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal Hal_ok)) as (Hv' & Hm' & Hvr & Hu'); refine (conj Hv' (conj Hm' (conj _ (conj Hu' I)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
  - intros e le m oid ef al ta va t m' vres Hal Hec Hnb Hok _ _ Hvb Hm He Hle; cbn in Hnb, Hok; destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vres m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal Hok)) as (Hv' & Hm' & Hvr & Hu'); refine (conj Hv' (conj Hm' (conj _ (conj Hu' I)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
  - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in Hcn as [C1 C2]; destruct (IH1 N1 O1 C1 Henv Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Hu1 & _); destruct (IH2 N2 O2 C2 Henv Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Hu2 & Ho2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Ho2)))).
  - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; exact (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) (proj1 (andb_prop _ _ Hcn)) Henv Hvb Hm He Hle).
  - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; apply andb_prop in Hcn as [C1 C2]; destruct b; [exact (IH N1 O1 C1 Henv Hvb Hm He Hle) | exact (IH N2 O2 C2 Henv Hvb Hm He Hle)].
  - intros; refine (conj _ (conj _ (conj _ (conj (Mem.unchanged_on_refl _ _) I)))); assumption.
  - intros e le m a v Hex _ Hok _ _ Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (conj (Mem.unchanged_on_refl _ _) (proj1 (Hev _ _ _ He Hle Hm) _ _ Hex Hok))))).
  - intros; refine (conj _ (conj _ (conj _ (conj (Mem.unchanged_on_refl _ _) I)))); assumption.
  - intros; refine (conj _ (conj _ (conj _ (conj (Mem.unchanged_on_refl _ _) I)))); assumption.
  - intros e le m s1 s2 t le' m' o1 o _ IH Hst Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; destruct (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) (proj1 (andb_prop _ _ Hcn)) Henv Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Hu1 & Ho1); refine (conj Hv1 (conj Hm1 (conj Hle1 (conj Hu1 _)))); inv Hst; exact Ho1.
  - intros e le m s1 s2 t1 le1 m1 o1 t2 le2 m2 o2 o _ IH1 _ _ IH2 Hst Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in Hcn as [C1 C2]; destruct (IH1 N1 O1 C1 Henv Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Hu1 & _); destruct (IH2 N2 O2 C2 Henv Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Hu2 & Ho2); refine (conj Hv2 (conj Hm2 (conj Hle2 (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) _)))); inv Hst; exact Ho2.
  - intros e le m s1 s2 t1 le1 m1 o1 t2 le2 m2 t3 le3 m3 o _ IH1 _ _ IH2 _ IH3 Hnb Hok Hcn Henv Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2]; pose proof (andb_prop _ _ Hcn) as [C1 C2]; destruct (IH1 N1 O1 C1 Henv Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Hu1 & _); destruct (IH2 N2 O2 C2 Henv Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Hu2 & _); destruct (IH3 Hnb Hok Hcn Henv Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Hu3 & Ho3); exact (conj Hv3 (conj Hm3 (conj Hle3 (conj (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Hu3) Ho3)))).
  - intros e le m a t v n sl le' m' out _ _ _ IH Hnb Hok Hcn Henv Hvb Hm He Hle; cbn in Hnb, Hok, Hcn; apply andb_prop in Hok as [_ Hok];
      assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true) by (clear -Hnb Hsw; eapply Hsw with (ls_ok := ls_no_bi_ext); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; intros n0 H0; cbn in *; auto; apply andb_prop in H0 as [A B]; destruct (IHr n0 B) as [Hd Hc]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n0); [cbn; rewrite A, B; reflexivity | exact Hc] | exact Hnb]);
      assert (Hok' : stmt_noblk_pt pt_ls70_14 (seq_of_labeled_statement (select_switch n sl)) = true) by (clear -Hok Hsw; eapply Hsw with (ls_ok := ls_noblk_pt pt_ls70_14); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; intros n0 H0; cbn in *; auto; apply andb_prop in H0 as [A B]; destruct (IHr n0 B) as [Hd Hc]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n0); [cbn; rewrite A, B; reflexivity | exact Hc] | exact Hok]);
      assert (Hcn' : stmt_call_closed_nw s_pt w_pt (seq_of_labeled_statement (select_switch n sl)) = true) by (clear -Hcn Hsw; eapply Hsw with (ls_ok := ls_call_closed_nw s_pt w_pt); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; intros n0 H0; cbn in *; auto; apply andb_prop in H0 as [A B]; destruct (IHr n0 B) as [Hd Hc]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n0); [cbn; rewrite A, B; reflexivity | exact Hc] | exact Hcn]);
      destruct (IH Hnb' Hok' Hcn' Henv Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Hu1 & Ho1); refine (conj Hv1 (conj Hm1 (conj Hle1 (conj Hu1 _)))); destruct out; cbn; exact Ho1.
  - intros m f va t e le1 le2 m1 m2 out vres m3 Hfe _ IH Horv Hfr (fid & bf & Hsf & Esf & Hff) Hvb Hm Hfa; destruct (Horig fid bf f Hsf Hff) as (q & Hq & Hf);
      assert (Hnb : stmt_no_bi_ext (fn_body f) = true) by (exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hnobe q Hq) f ltac:(apply in_flat_map; exists (fid, Gfun (Internal f)); split; [exact Hf | left; reflexivity])));
      assert (Hok : stmt_noblk_pt pt_ls70_14 (fn_body f) = true) by (cbv zeta in Hall14; exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hall14 q Hq) f ltac:(apply in_flat_map; exists (fid, Gfun (Internal f)); split; [exact Hf | left; reflexivity])));
      assert (Hfv : stmt_call_closed_nw s_pt w_pt (fn_body f) = true /\ forallb (fun '(vid, _) => match s_pt ! vid with Some _ => false | None => true end) (fn_vars f) = true) by (pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hcl q Hq) (fid, Gfun (Internal f)) Hf) as Hq0; cbn beta iota in Hq0; change (ids_to_ptree s_ids) with s_pt in Hq0; change (ids_to_ptree w_ids) with w_pt in Hq0; rewrite Esf in Hq0; exact (andb_prop _ _ Hq0));
      destruct Hfv as [Hcn Hnsh]; inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps _ _ _ = Some le1 |- _ =>
        assert (Henv : forall id, s_pt ! id = Some tt -> e ! id = None) by (assert (G : forall vs e0 m0 e' m', (forall id, s_pt ! id = Some tt -> e0 ! id = None) -> forallb (fun '(vid, _) => match s_pt ! vid with Some _ => false | None => true end) vs = true -> alloc_variables ge e0 m0 vs e' m' -> forall id, s_pt ! id = Some tt -> e' ! id = None) by (induction vs as [| [vi ty] r IHv]; intros e0 m0 e' m' Hz0 Hfa0 Hal0; inv Hal0; [exact Hz0 | cbn in Hfa0; apply andb_prop in Hfa0 as [Hv1 Hr]; eapply IHv; [| exact Hr | eassumption]; intros id1 Hid1; destruct (peq id1 vi) as [-> | Hn]; [rewrite Hid1 in Hv1; discriminate | rewrite PTree.gso by exact Hn; exact (Hz0 id1 Hid1)]]); exact (G _ _ _ _ _ (fun id _ => PTree.gempty _ id) Hnsh Hal));
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        assert (Hu_al : Mem.unchanged_on (fun b _ => b = b0) m m1) by (assert (G : forall vs e0 m0 e' m', Mem.valid_block m0 b0 -> alloc_variables ge e0 m0 vs e' m' -> Mem.unchanged_on (fun b _ => b = b0) m0 m') by (induction vs as [| [vi ty] r IHv]; intros e0 m0 e' m' Hv0 Hal0; inv Hal0; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | eapply IHv; [eapply Mem.valid_block_alloc; eassumption | eassumption]]]); exact (G _ _ _ _ _ Hvb Hal));
        destruct (IH Hnb Hok Hcn Henv Hv1 Hm1 He1 (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp)) as (Hv2 & Hm2 & _ & Hu2 & Ho2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        assert (Hu_fr : Mem.unchanged_on (fun b _ => b = b0) m2 m3) by (assert (G : forall l m0 m', (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m0 l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m0 m') by (induction l as [| [[b1 lo] hi] r IHf]; intros m0 m' Hne Hfl; cbn in Hfl; [inv Hfl; apply Mem.unchanged_on_refl | destruct (Mem.free m0 b1 lo hi) as [m0'|] eqn:Ef; [| discriminate]; eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)] | exact (IHf _ _ (fun b l0 h0 H => Hne b l0 h0 (or_intror H)) Hfl)]]); exact (G _ _ _ Hbl Hfr));
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ Hu_al Hu2) Hu_fr))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction; [destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I | destruct Horv as [_ Hc]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hc] | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I] end.
  - intros m ef ta tr cc va t vres m' Hec (fid & bf & _ & _ & Hff) Hvb Hm Hfa; exact (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vres m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros fid bf fd m va t m' vres Hsf Esf Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ fid (ex_intro _ bf (conj Hsf (conj Esf Hff)))) Hvb Hm Hfa).
Qed.
