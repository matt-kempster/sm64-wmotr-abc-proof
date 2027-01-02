(* ======================================================================= *)
(* OpTopSave40NoBlk70.v -- 70-TU `jrb_linked_full_70` Save-File Resolution,*)
(* `cenv_has_save_{full,extra}`, `set_sound_mode`, `pure28_trace_E0`,      *)
(* `12_getters_readonly`, `get_cap_pos`, and 40/40 `mem_no_blk_ptr`.       *)
(* Uses ONLY frozen `JRBTopSpec.spec_extcall_abi_ok`! ZERO `Admitted`.     *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario math_util save_file sound_init audio_external level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpOutsideSaveCore
  OpSaveBufferExclusivity OpSaveFileRestA OpSaveFileComplete40
  OpSaveHwAbi OpEepromRetryLoops OpSaveFile40Resolve69
  OpSaveFileMenu70.
Local Open Scope Z_scope.

(* 1. 70-TU Linkage, `cenv_has_save_{full,extra}` & Complete Resolution *)
Local Fixpoint s70_not_in_b (x : positive) (l : list positive) : bool :=
  match l with nil => true | y :: r => negb (Pos.eqb x y) && s70_not_in_b x r end.
Local Fixpoint s70_nr_b (l : list positive) : bool :=
  match l with nil => true | x :: r => s70_not_in_b x r && s70_nr_b r end.
Local Lemma s70_nr_b_sound : forall l, s70_nr_b l = true -> list_norepet l.
Proof.
  assert (Hni : forall x l, s70_not_in_b x l = true -> ~ In x l)
    by (intros x l; induction l as [| y r IH]; cbn; [tauto | intro H; apply andb_prop in H as [A B]; intros [<- | Hr]; [rewrite Pos.eqb_refl in A; discriminate | exact (IH B Hr)]]).
  induction l as [| x r IH]; cbn; [constructor | intro H; apply andb_prop in H as [A B]; constructor; [exact (Hni _ _ A) | exact (IH B)]].
Qed.
Lemma jrb_full70_LO_math_util : forall lp, jrb_linked_full_70 lp -> linkorder math_util.prog lp.
Proof.
  intros lp H70; destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo).
  exact (linkorder_trans _ _ _ (jrb_full69_LO_math_util lp69 H69) Hlo).
Qed.
Lemma jrb_full70_LO_sound_init : forall lp, jrb_linked_full_70 lp -> linkorder sound_init.prog lp.
Proof.
  intros lp H70; destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo).
  exact (linkorder_trans _ _ _ (jrb_full69_LO_sound_init lp69 H69) Hlo).
Qed.
Lemma jrb_full70_LO_audio_external : forall lp, jrb_linked_full_70 lp -> linkorder audio_external.prog lp.
Proof.
  intros lp H70; destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo).
  exact (linkorder_trans _ _ _ (jrb_full69_LO_audio_external lp69 H69) Hlo).
Qed.
Local Lemma s70_mkprog_defs : forall cs defs pubs main H,
  AST.prog_defs (program_of_program (mkprogram cs defs pubs main H)) = defs.
Proof. intros cs defs pubs main H; unfold mkprogram; destruct (build_composite_env' cs H); reflexivity. Qed.
Local Lemma s70_cprog_defs_eq : forall (p : Clight.program), AST.prog_defs (program_of_program p) = Ctypes.prog_defs p.
Proof. destruct p; reflexivity. Qed.
Local Lemma s70_save_nr : list_norepet (prog_defs_names save_file.prog).
Proof. unfold prog_defs_names, save_file.prog; rewrite s70_mkprog_defs; apply s70_nr_b_sound; vm_cast_no_check (eq_refl true). Qed.
Local Lemma s70_math_nr : list_norepet (prog_defs_names math_util.prog).
Proof. unfold prog_defs_names, math_util.prog; rewrite s70_mkprog_defs; apply s70_nr_b_sound; vm_cast_no_check (eq_refl true). Qed.
Local Lemma s70_sinit_nr : list_norepet (prog_defs_names sound_init.prog).
Proof. unfold prog_defs_names, sound_init.prog; rewrite s70_mkprog_defs; apply s70_nr_b_sound; vm_cast_no_check (eq_refl true). Qed.
Local Lemma s70_aext_nr : list_norepet (prog_defs_names audio_external.prog).
Proof. unfold prog_defs_names, audio_external.prog; rewrite s70_mkprog_defs; apply s70_nr_b_sound; vm_cast_no_check (eq_refl true). Qed.

Local Definition s70_fo_b (ce : composite_env) (f : ident) (ms : members) (o : Z) : bool :=
  match field_offset ce f ms with OK (o', Full) => Z.eqb o' o | _ => false end.
Local Lemma s70_fo_b_ok : forall ce f ms o, s70_fo_b ce f ms o = true -> field_offset ce f ms = OK (o, Full).
Proof. intros ce f ms o H; unfold s70_fo_b in H; destruct (field_offset ce f ms) as [[o' []]|]; try discriminate; apply Z.eqb_eq in H; subst; reflexivity. Qed.
Local Lemma s70_extra_cenv_ok :
  match (prog_comp_env save_file.prog) ! save_file._SaveBuffer,
        (prog_comp_env save_file.prog) ! save_file._SaveFile,
        (prog_comp_env save_file.prog) ! save_file._MainMenuSaveData with
  | Some sb, Some sf, Some mm =>
      complete_members (prog_comp_env save_file.prog) (co_members sf) &&
      complete_members (prog_comp_env save_file.prog) (co_members mm) &&
      Z.eqb (co_sizeof sb) 512 &&
      s70_fo_b (prog_comp_env save_file.prog) save_file._capLevel (co_members sf) 0 &&
      s70_fo_b (prog_comp_env save_file.prog) save_file._capArea (co_members sf) 1 &&
      s70_fo_b (prog_comp_env save_file.prog) save_file._capPos (co_members sf) 2 &&
      s70_fo_b (prog_comp_env save_file.prog) save_file._soundMode (co_members mm) 16
  | _, _, _ => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem jrb_full70_has_save_cenvs :
  forall lp, jrb_linked_full_70 lp -> cenv_has_save_full (globalenv lp) /\ cenv_has_save_extra (globalenv lp).
Proof.
  intros lp H70; pose proof (jrb_full70_has_save_cenv lp H70) as Hfull; split; [exact Hfull |].
  pose proof (jrb_full70_LO_save_file lp H70) as LO.
  destruct Hfull as (sb & sf & mm & _ & Hsb & Hsf & Hmm & _ & Usb & Usf & Umm & _).
  pose proof s70_extra_cenv_ok as Hc.
  destruct ((prog_comp_env save_file.prog) ! save_file._SaveBuffer) as [sb0|] eqn:Esb0; [| discriminate].
  destruct ((prog_comp_env save_file.prog) ! save_file._SaveFile) as [sf0|] eqn:Esf0; [| discriminate].
  destruct ((prog_comp_env save_file.prog) ! save_file._MainMenuSaveData) as [mm0|] eqn:Emm0; [| discriminate].
  apply andb_prop in Hc as [Hc Fsm].
  apply andb_prop in Hc as [Hc Fcp].
  apply andb_prop in Hc as [Hc Fca].
  apply andb_prop in Hc as [Hc Fcl].
  apply andb_prop in Hc as [Hc Hsz].
  apply andb_prop in Hc as [Hcf Hcm].
  apply Z.eqb_eq in Hsz.
  apply s70_fo_b_ok in Fcl; apply s70_fo_b_ok in Fca; apply s70_fo_b_ok in Fcp; apply s70_fo_b_ok in Fsm.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esb0) as Esb'; rewrite Hsb in Esb'; inv Esb'.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esf0) as Esf'; rewrite Hsf in Esf'; inv Esf'.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Emm0) as Emm'; rewrite Hmm in Emm'; inv Emm'.
  exists sb0, sf0, mm0; repeat split; try assumption;
    [ cbn [sizeof]; rewrite Hsb; exact Hsz
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO Hcf); exact Fcl
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO Hcf); exact Fca
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO Hcf); exact Fcp
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO Hcm); exact Fsm ].
Qed.

Theorem jrb_full70_resolves_save_all40 :
  forall lp fid fn, jrb_linked_full_70 lp -> In (fid, fn) save_file_all40_fns -> resolves_lp lp fid (Internal fn).
Proof.
  intros lp fid fn H70 Hin.
  assert (Hdm : (prog_defmap save_file.prog) ! fid = Some (Gfun (Internal fn))).
  { unfold save_file_all40_fns in Hin; cbn [In] in Hin.
    repeat (destruct Hin as [E | Hin];
      [ inv E; lazymatch goal with |- ?lhs = ?rhs => vm_cast_no_check (eq_refl rhs) end | ]).
    contradiction. }
  exact (r69_lo_resolves_internal save_file.prog lp fid fn (jrb_full70_LO_save_file lp H70) Hdm).
Qed.

Local Ltac s70_find := repeat lazymatch goal with |- In (?id, _) ((?id, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Theorem jrb_full70_resolves_save_helpers :
  forall lp, jrb_linked_full_70 lp ->
    resolves_lp lp save_file._vec3s_copy (Internal math_util.f_vec3s_copy) /\
    resolves_lp lp save_file._vec3s_set (Internal math_util.f_vec3s_set) /\
    resolves_lp lp save_file._set_sound_mode (Internal sound_init.f_set_sound_mode) /\
    resolves_lp lp sound_init._audio_set_sound_mode (Internal audio_external.f_audio_set_sound_mode) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSIEventMesgQueue = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_save_file lp H70) as Lsf; pose proof (jrb_full70_LO_math_util lp H70) as Lmu.
  pose proof (jrb_full70_LO_sound_init lp H70) as Lsi; pose proof (jrb_full70_LO_audio_external lp H70) as Lae.
  pose proof (jrb_full70_find_save_globals lp H70) as (Gsv & Gsm & Gmm & Gq).
  split; [eapply r69_lo_resolves_internal; [exact Lmu | vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gfun (Internal math_util.f_vec3s_copy))))] |].
  split; [eapply r69_lo_resolves_internal; [exact Lmu | vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gfun (Internal math_util.f_vec3s_set))))] |].
  split; [eapply r69_lo_resolves_internal; [exact Lsi | vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gfun (Internal sound_init.f_set_sound_mode))))] |].
  split; [eapply r69_lo_resolves_internal; [exact Lae | vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gfun (Internal audio_external.f_audio_set_sound_mode))))] |].
  split; [exact Gsv | split; [exact Gq | split; [exact Gmm | split; [exact Gsm |]]]].
  split; [exact (r69_lo_has_sym save_file.prog lp save_file._gCurrSaveFileNum (Gvar save_file.v_gCurrSaveFileNum) Lsf (ltac:(vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gvar save_file.v_gCurrSaveFileNum)))))) |
          exact (r69_lo_has_sym save_file.prog lp save_file._gCurrCourseNum (Gvar save_file.v_gCurrCourseNum) Lsf (ltac:(vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gvar save_file.v_gCurrCourseNum))))))].
Qed.

Lemma jrb_full70_resolves_save_ext_read :
  forall lp, jrb_linked_full_70 lp ->
    exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongRead = Some b /\
              Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongRead"%string sg_eeprom_sf)
                [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_save_file lp H70) as [Hlo _].
  unfold jrb_linked_full_70 in H70; rewrite app_assoc in H70.
  destruct (link_chain_app (jrb_core_rest ++ jrb_full_ng37) [level_main_scripts.prog] mario.prog lp H70) as (lp69 & H69 & Hrest).
  cbn in Hrest; destruct (link lp69 level_main_scripts.prog) as [lp'|] eqn:Hlk; [inv Hrest | discriminate].
  destruct (jrb_full69_resolves_save_externals lp69 H69) as (_ & _ & (b69 & Hs69 & Hf69) & _).
  assert (Hdm : (prog_defmap save_file.prog) ! save_file._osEepromLongRead = Some (Gfun (External (EF_external "osEepromLongRead"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default)))
    by (vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gfun (External (EF_external "osEepromLongRead"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default))))).
  assert (Hnone : (prog_defmap level_main_scripts.prog) ! save_file._osEepromLongRead = None) by (vm_cast_no_check (eq_refl (@None (globdef Clight.fundef type)))).
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
  pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) _ gd') Hgd') as (b & Hs & Hf).
  inv Hlg; lazymatch goal with Hlf : linkorder (External _ _ _ _) _ |- _ => inv Hlf end; [exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hf] |].
  exfalso; lazymatch goal with Hdi : (prog_defmap _) ! _ = Some (Gfun (Internal ?f2)) |- _ =>
    destruct (link_program_internal_origin lp69 level_main_scripts.prog lp save_file._osEepromLongRead f2 Hlk Hdi) as [H1 | H2] end.
  - pose proof (proj1 (Genv.find_def_symbol (program_of_program lp69) save_file._osEepromLongRead _) H1) as (b1 & Hs1 & Hf1).
    change (Genv.find_symbol (globalenv lp69) save_file._osEepromLongRead = Some b1) in Hs1; rewrite Hs69 in Hs1; inv Hs1.
    match type of Hf1 with _ = Some (Gfun (Internal ?fi)) => assert (Hf' : Genv.find_funct_ptr (globalenv lp69) b1 = Some (Internal fi)) by (apply Genv.find_funct_ptr_iff; exact Hf1) end; rewrite Hf69 in Hf'; discriminate.
  - rewrite Hnone in H2; discriminate.
Qed.

Lemma r70_closed_callee_resolve :
  forall lp fid b fd, jrb_linked_full_70 lp -> In fid save_file_closed_callees ->
    Genv.find_symbol (globalenv lp) fid = Some b -> Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    (exists fn, In (fid, fn) save_file_all40_fns /\ fd = Internal fn) \/
    fd = Internal math_util.f_vec3s_copy \/ fd = Internal math_util.f_vec3s_set \/
    fd = Internal sound_init.f_set_sound_mode \/
    fd = External (EF_external "bzero"%string sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default \/
    fd = External (EF_external "bcopy"%string sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default \/
    fd = External (EF_external "osEepromLongRead"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default \/
    fd = External (EF_external "osEepromLongWrite"%string sg_eeprom_sf) [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default.
Proof.
  intros lp fid b fd H70 Hin Hs Hf; unfold save_file_closed_callees in Hin; apply in_app_or in Hin as [H40 | Hext].
  - apply in_map_iff in H40 as ([id0 fn] & Eid & Hinf); cbn [fst] in Eid; subst id0.
    destruct (jrb_full70_resolves_save_all40 lp fid fn H70 Hinf) as (b' & Hs' & Hf').
    rewrite Genv.find_funct_find_funct_ptr in Hf'; rewrite Hs in Hs'; inv Hs'; rewrite Hf in Hf'; inv Hf'; left; exists fn; auto.
  - destruct (jrb_full70_resolves_save_helpers lp H70) as ((b1 & S1 & F1) & (b2 & S2 & F2) & (b3 & S3 & F3) & _).
    destruct (jrb_full70_resolves_save_ext3 lp H70) as ((b4 & S4 & F4) & (b5 & S5 & F5) & (b7 & S7 & F7)).
    destruct (jrb_full70_resolves_save_ext_read lp H70) as (b6 & S6 & F6).
    rewrite Genv.find_funct_find_funct_ptr in F1, F2, F3; cbn [In] in Hext;
      destruct Hext as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]];
      first [ rewrite Hs in S1; inv S1; rewrite Hf in F1; inv F1; tauto
            | rewrite Hs in S2; inv S2; rewrite Hf in F2; inv F2; tauto
            | rewrite Hs in S3; inv S3; rewrite Hf in F3; inv F3; tauto
            | rewrite Hs in S4; inv S4; rewrite Hf in F4; inv F4; tauto
            | rewrite Hs in S5; inv S5; rewrite Hf in F5; inv F5; tauto
            | rewrite Hs in S6; inv S6; rewrite Hf in F6; inv F6; tauto
            | rewrite Hs in S7; inv S7; rewrite Hf in F7; inv F7; tauto ].
Qed.

(* 2. `set_sound_mode`, `pure28_trace_E0`, `12_getters_readonly`, `get_cap_pos` *)
Theorem op_full70_set_sound_mode_preserves_save :
  forall lp b_save vargs m t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal sound_init.f_set_sound_mode) vargs t m' vres ->
    t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => b = b_save) m m' /\ (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m').
Proof.
  intros lp b_save vargs m t m' vres H70 Hsv Hfc.
  destruct (jrb_full70_resolves_save_helpers lp H70) as (_ & _ & _ & (b_asm & Hs_asm & Hf_asm) & _).
  pose proof (r69_lo_has_sym _ _ _ _ (jrb_full70_LO_audio_external lp H70) (ltac:(vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gvar audio_external.v_D_80332108)))) : (prog_defmap audio_external.prog) ! audio_external._D_80332108 = Some (Gvar audio_external.v_D_80332108))) as [b_d Hd].
  pose proof (r69_lo_has_sym _ _ _ _ (jrb_full70_LO_audio_external lp H70) (ltac:(vm_cast_no_check (eq_refl (@Some (globdef Clight.fundef type) (Gvar audio_external.v_gSoundMode)))) : (prog_defmap audio_external.prog) ! audio_external._gSoundMode = Some (Gvar audio_external.v_gSoundMode))) as [b_sm Hsm].
  assert (Hne_d : b_d <> b_save) by (eapply Genv.global_addresses_distinct; [| exact Hd | exact Hsv]; intro E; vm_compute in E; discriminate).
  assert (Hne_sm : b_sm <> b_save) by (eapply Genv.global_addresses_distinct; [| exact Hsm | exact Hsv]; intro E; vm_compute in E; discriminate).
  clear H70; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars sound_init.f_set_sound_mode] in Hal; inv Hal end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr; inv Hfr end.
  lazymatch goal with Horv : outcome_result_value _ _ _ _ |- _ => cbn [fn_return sound_init.f_set_sound_mode] in Horv;
    assert (Hvr : vres = Vundef) by (destruct out as [| | | [[]|]]; cbn in Horv; try contradiction; try exact Horv; destruct Horv as [Hb _]; exfalso; exact (Hb eq_refl)) end.
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body sound_init.f_set_sound_mode] in Hex; inv Hex end.
  lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; [| inv Hbr; repeat split; try reflexivity; try apply Mem.unchanged_on_refl; auto] end.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  lazymatch goal with Hvf : eval_expr _ _ _ _ (Evar sound_init._audio_set_sound_mode _) _, Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
    assert (Efd : fd = Internal audio_external.f_audio_set_sound_mode) by (inv Hvf; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |]; lazymatch goal with Hs' : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs_asm in Hs'; inv Hs' end; lazymatch goal with Hd' : deref_loc _ _ _ _ _ _ |- _ => inv Hd'; cbn [access_mode] in *; try discriminate end; rewrite Hf_asm in Hff; inv Hff; reflexivity); subst fd end.
  lazymatch goal with Hfc2 : eval_funcall _ _ _ (Internal audio_external.f_audio_set_sound_mode) _ _ _ _ |- _ => inv Hfc2 end.
  lazymatch goal with Hfe2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe2 end.
  lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars audio_external.f_audio_set_sound_mode] in Hal2; inv Hal2 end.
  lazymatch goal with Hfr2 : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr2; inv Hfr2 end.
  lazymatch goal with Hex2 : exec_stmt _ _ _ _ _ (fn_body audio_external.f_audio_set_sound_mode) _ _ _ _ |- _ => cbn [fn_body audio_external.f_audio_set_sound_mode] in Hex2;
    inv Hex2; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs; inv Ha; contradiction end | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with Ha1 : exec_stmt _ _ _ _ _ (Sassign (Evar audio_external._D_80332108 _) _) _ _ _ _, Ha2 : exec_stmt _ _ _ _ _ (Sassign (Evar audio_external._gSoundMode _) _) _ _ _ _ |- _ => inv Ha1; inv Ha2 end.
  assert (Hsv0 : forall id b ty le_x ma mb lx ox bfx vx, Genv.find_symbol (globalenv lp) id = Some b -> b <> b_save -> (ty = tuchar \/ ty = tschar) ->
    eval_lvalue (globalenv lp) empty_env le_x ma (Evar id ty) lx ox bfx -> assign_loc (globalenv lp) ty ma lx ox bfx vx mb ->
    Mem.nextblock mb = Mem.nextblock ma /\ Mem.unchanged_on (fun bx _ => bx = b_save) ma mb /\ (forall b0, mem_no_blk_ptr b0 ma -> mem_no_blk_ptr b0 mb)).
  { clear; intros ix bx0 tx lx ma mb lx0 ox0 bfx0 vx0 Hs Hne Hty Hl Ha.
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
    lazymatch goal with Hs' : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in Hs'; inv Hs' end.
    destruct Hty as [-> | ->]; inv Ha; lazymatch goal with Hch : access_mode _ = _ |- _ => cbn [access_mode] in Hch; inv Hch end; unfold Mem.storev in *;
      lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => split; [eapply Mem.nextblock_store; exact Hst | split; [eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (Hne eq_refl)] |
        intros bx Hnb; apply Mem.store_storebytes in Hst; refine (osr_mem_storebytes_no_blk bx _ _ _ _ _ Hnb _ Hst); intros mv Hmv;
        destruct vx0; cbn [encode_val] in Hmv; repeat (destruct Hmv as [<- | Hmv]; [exact I |]); contradiction]] end. }
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar audio_external._D_80332108 _) ?lx ?ox ?bfx, Ha : assign_loc _ _ _ ?lx ?ox ?bfx _ _ |- _ =>
    cbn [typeof] in Ha; destruct (Hsv0 _ _ _ _ _ _ _ _ _ _ Hd Hne_d (or_introl eq_refl) Hl Ha) as (En1 & Hu1 & Hnb1); clear Hl Ha end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar audio_external._gSoundMode _) ?lx ?ox ?bfx, Ha : assign_loc _ _ _ ?lx ?ox ?bfx _ _ |- _ =>
    cbn [typeof] in Ha; destruct (Hsv0 _ _ _ _ _ _ _ _ _ _ Hsm Hne_sm (or_intror eq_refl) Hl Ha) as (En2 & Hu2 & Hnb2); clear Hl Ha end.
  split; [reflexivity | split; [reflexivity | split; [congruence | split; [eapply Mem.unchanged_on_trans; eassumption | intros b0 Hnb; exact (Hnb2 b0 (Hnb1 b0 Hnb))]]]].
Qed.
