(* OpSaveFileRest20.v -- ClightBigstep Proofs for the Remaining 20/40 `save_file.prog` Functions *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpJRBGlueDischarge OpOutsideSaveCore
  OpOutsideSaveMutatorsA OpOutsideSaveEeprom OpSaveChainAndFraming.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Extra Cenv Offsets & Linked Symbol Resolution for Remaining 20 Fns   *)
(* ======================================================================= *)

Local Definition osr_fo_eq (ce : composite_env) (fld : ident) (ms : members) (ofs : Z) : bool :=
  match field_offset ce fld ms with OK (z, Full) => Z.eqb z ofs | _ => false end.

Local Lemma osr_fo_eq_ok : forall ce fld ms ofs, osr_fo_eq ce fld ms ofs = true -> field_offset ce fld ms = OK (ofs, Full).
Proof. intros ce fld ms ofs H; unfold osr_fo_eq in H; destruct (field_offset ce fld ms) as [[z [|]]|]; try discriminate; apply Z.eqb_eq in H; subst; reflexivity. Qed.

Local Definition osr_check_extra_cenv (ce : composite_env) : bool :=
  match ce ! save_file._SaveBuffer, ce ! save_file._SaveFile, ce ! save_file._MainMenuSaveData with
  | Some sb, Some sf, Some mm =>
      match co_su sb, co_su sf, co_su mm with
      | Struct, Struct, Struct =>
          complete_members ce (co_members sb) && complete_members ce (co_members sf) &&
          complete_members ce (co_members mm) && Z.eqb (co_sizeof sb) 512 &&
          osr_fo_eq ce save_file._capLevel (co_members sf) 0 &&
          osr_fo_eq ce save_file._capArea (co_members sf) 1 &&
          osr_fo_eq ce save_file._capPos (co_members sf) 2 &&
          osr_fo_eq ce save_file._soundMode (co_members mm) 16
      | _, _, _ => false end
  | _, _, _ => false end.

Local Lemma osr_extra_cenv_self_ok : osr_check_extra_cenv (prog_comp_env save_file.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition cenv_has_save_extra (ge : genv) : Prop :=
  exists sb sf mm,
    (genv_cenv ge) ! save_file._SaveBuffer = Some sb /\
    (genv_cenv ge) ! save_file._SaveFile = Some sf /\
    (genv_cenv ge) ! save_file._MainMenuSaveData = Some mm /\
    co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\
    sizeof ge (Tstruct save_file._SaveBuffer noattr) = 512 /\
    field_offset (genv_cenv ge) save_file._capLevel (co_members sf) = OK (0, Full) /\
    field_offset (genv_cenv ge) save_file._capArea (co_members sf) = OK (1, Full) /\
    field_offset (genv_cenv ge) save_file._capPos (co_members sf) = OK (2, Full) /\
    field_offset (genv_cenv ge) save_file._soundMode (co_members mm) = OK (16, Full).

Local Lemma osr_extra_cenv_of_check :
  forall ce, osr_check_extra_cenv ce = true ->
  exists sb sf mm,
    ce ! save_file._SaveBuffer = Some sb /\ ce ! save_file._SaveFile = Some sf /\ ce ! save_file._MainMenuSaveData = Some mm /\
    co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\
    complete_members ce (co_members sb) = true /\ complete_members ce (co_members sf) = true /\ complete_members ce (co_members mm) = true /\
    co_sizeof sb = 512 /\
    field_offset ce save_file._capLevel (co_members sf) = OK (0, Full) /\
    field_offset ce save_file._capArea (co_members sf) = OK (1, Full) /\
    field_offset ce save_file._capPos (co_members sf) = OK (2, Full) /\
    field_offset ce save_file._soundMode (co_members mm) = OK (16, Full).
Proof.
  intros ce H; unfold osr_check_extra_cenv in H.
  destruct (ce ! save_file._SaveBuffer) as [sb|] eqn:Esb; [| discriminate].
  destruct (ce ! save_file._SaveFile) as [sf|] eqn:Esf; [| discriminate].
  destruct (ce ! save_file._MainMenuSaveData) as [mm|] eqn:Emm; [| discriminate].
  destruct (co_su sb) eqn:U1, (co_su sf) eqn:U2, (co_su mm) eqn:U3; try discriminate.
  rewrite !andb_true_iff in H; destruct H as [[[[[[[C1 C2] C3] S1] F1] F2] F3] F4].
  apply Z.eqb_eq in S1; apply osr_fo_eq_ok in F1; apply osr_fo_eq_ok in F2; apply osr_fo_eq_ok in F3; apply osr_fo_eq_ok in F4.
  exists sb, sf, mm; repeat split; assumption.
Qed.

Lemma jrb_linked_core_has_save_extra_cenv : forall lp, jrb_linked_core lp -> cenv_has_save_extra (globalenv lp).
Proof.
  intros lp Hcore; pose proof (jrb_core_LO_save_file lp Hcore) as LO.
  destruct (osr_extra_cenv_of_check _ osr_extra_cenv_self_ok)
    as (sb & sf & mm & Esb & Esf & Emm & U1 & U2 & U3 & C1 & C2 & C3 & S1 & F1 & F2 & F3 & F4).
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esb) as Hsb.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esf) as Hsf.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Emm) as Hmm.
  exists sb, sf, mm; repeat split; try assumption;
    [ cbn [sizeof]; rewrite Hsb; exact S1
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2); exact F1
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2); exact F2
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2); exact F3
    | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C3); exact F4 ].
Qed.

Theorem jrb_core_resolves_save_rest20 :
  forall lp, jrb_linked_core lp ->
    resolves_lp lp save_file._stub_save_file_1 (Internal save_file.f_stub_save_file_1) /\
    resolves_lp lp save_file._read_eeprom_data (Internal save_file.f_read_eeprom_data) /\
    resolves_lp lp save_file._verify_save_block_signature (Internal save_file.f_verify_save_block_signature) /\
    resolves_lp lp save_file._restore_main_menu_data (Internal save_file.f_restore_main_menu_data) /\
    resolves_lp lp save_file._wipe_main_menu_data (Internal save_file.f_wipe_main_menu_data) /\
    resolves_lp lp save_file._restore_save_file_data (Internal save_file.f_restore_save_file_data) /\
    resolves_lp lp save_file._save_file_load_all (Internal save_file.f_save_file_load_all) /\
    resolves_lp lp save_file._save_file_reload (Internal save_file.f_save_file_reload) /\
    resolves_lp lp save_file._save_file_exists (Internal save_file.f_save_file_exists) /\
    resolves_lp lp save_file._save_file_get_course_star_count (Internal save_file.f_save_file_get_course_star_count) /\
    resolves_lp lp save_file._save_file_get_total_star_count (Internal save_file.f_save_file_get_total_star_count) /\
    resolves_lp lp save_file._save_file_is_cannon_unlocked (Internal save_file.f_save_file_is_cannon_unlocked) /\
    resolves_lp lp save_file._save_file_set_cap_pos (Internal save_file.f_save_file_set_cap_pos) /\
    resolves_lp lp save_file._save_file_get_cap_pos (Internal save_file.f_save_file_get_cap_pos) /\
    resolves_lp lp save_file._save_file_set_sound_mode (Internal save_file.f_save_file_set_sound_mode) /\
    resolves_lp lp save_file._save_file_get_sound_mode (Internal save_file.f_save_file_get_sound_mode) /\
    resolves_lp lp save_file._save_file_move_cap_to_default_location (Internal save_file.f_save_file_move_cap_to_default_location) /\
    resolves_lp lp save_file._disable_warp_checkpoint (Internal save_file.f_disable_warp_checkpoint) /\
    resolves_lp lp save_file._check_if_should_set_warp_checkpoint (Internal save_file.f_check_if_should_set_warp_checkpoint) /\
    resolves_lp lp save_file._check_warp_checkpoint (Internal save_file.f_check_warp_checkpoint) /\
    resolves_lp lp save_file._vec3s_copy (Internal math_util.f_vec3s_copy) /\
    resolves_lp lp save_file._vec3s_set (Internal math_util.f_vec3s_set).
Proof.
  intros lp Hcore; pose proof (jrb_core_LO_save_file lp Hcore) as LO; pose proof (jrb_core_LO_math_util lp Hcore) as LOm.
  do 20 (split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LO | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end] |]);
  split; eapply SymbolicLinking.linkorder_resolves_funct; [exact LOm | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end | exact LOm | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end].
Qed.

Definition sg_eeprom_rd : signature :=
  mksignature (AST.Xptr :: AST.Xint8unsigned :: AST.Xptr :: AST.Xint :: nil) AST.Xint cc_default.
Definition sg_set_sound_mode : signature :=
  mksignature (AST.Xint16unsigned :: nil) AST.Xvoid cc_default.

Local Lemma osr_no_internal_exts2 :
  forallb (fun p => JRBLinkCore.no_internal_ids p [save_file._osEepromLongRead; save_file._set_sound_mode])
          JRBLinkCore.jrb_core_tus = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma jrb_core_resolves_save_exts_extra :
  forall lp, jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongRead = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongRead" sg_eeprom_rd)
                 ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) :: tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._set_sound_mode = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "set_sound_mode" sg_set_sound_mode)
                 (tushort :: nil) tvoid cc_default)).
Proof.
  assert (Hext : forall lp id ef ta tr cc, jrb_linked_core lp ->
            In id [save_file._osEepromLongRead; save_file._set_sound_mode] ->
            (prog_defmap save_file.prog) ! id = Some (Gfun (External ef ta tr cc)) ->
            exists b, Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (External ef ta tr cc)).
  { intros lp id ef ta tr cc Hcore Hin Hdm; pose proof (jrb_core_LO_save_file lp Hcore) as [Hlo _].
    Local Transparent Linker_program Linker_def Linker_fundef.
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd).
    destruct gd' as [[f_int | ef' ta' tr' cc'] |]; [| | inv Hlo_gd].
    - exfalso; unfold jrb_linked_core in Hcore; pose proof osr_no_internal_exts2 as Hni; rewrite forallb_forall in Hni.
      destruct (link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)];
        [ exact (no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) Hin Hm0)
        | exact (no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) Hin Hqdm) ].
    - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
      apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hsym & Hdef); exists b; split; [exact Hsym | apply Genv.find_funct_ptr_iff; exact Hdef]. }
  intros lp Hcore; split; eapply Hext; first [exact Hcore | simpl; tauto | vm_compute; reflexivity].
Qed.

Lemma osr_cast_ptr_void : forall b o ty m v, sem_cast (Vptr b o) (tptr ty) (tptr tvoid) m = Some v -> v = Vptr b o.
Proof. intros b o ty m v H; cbn [sem_cast classify_cast] in H; inv H; reflexivity. Qed.

Lemma osr_cast_sizeof : forall ge ty sz ty2 m v,
  sizeof ge ty = sz -> 0 <= sz <= 4294967295 -> (ty2 = tint \/ ty2 = tuint) ->
  sem_cast (Vptrofs (Ptrofs.repr (sizeof ge ty))) tuint ty2 m = Some v -> v = Vint (Int.repr sz).
Proof.
  intros ge ty sz ty2 m v Hsz Hr [-> | ->] H; unfold Vptrofs, Ptrofs.to_int in H;
    rewrite obj_ptr64_false, Hsz, Ptrofs.unsigned_repr in H by (rewrite obj_ptrofs_max_unsigned; lia);
    cbn [sem_cast classify_cast] in H; inv H; reflexivity.
Qed.

Lemma osr_eval_menu_ptr :
  forall ge le m b_save cp_e cp v,
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof cp_e = tint -> (forall v0, eval_expr ge empty_env le m cp_e v0 -> v0 = Vint (Int.repr cp)) -> (cp = 0 \/ cp = 1) ->
    eval_expr ge empty_env le m
      (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
        save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2))
        cp_e (tptr (Tstruct save_file._MainMenuSaveData noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (448 + 32 * cp)).
Proof.
  intros ge le m b_save cp_e cp v Hce Hs Hty Hcpu Hcp Hv.
  destruct Hce as (sb & _ & mm & _ & Hsb & _ & Hmm & _ & Usb & _ & Umm & _ & _ & Hmm_sz & _ & _ & Hf_menu & _).
  inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  lazymatch goal with Hc : eval_expr _ _ _ _ cp_e _ |- _ => specialize (Hcpu _ Hc); subst end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._menuData _) _ |- _ =>
    inv Hf; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end end;
    lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._menuData _) _ _ _ |- _ => inv Hlf; [| cbn [typeof] in *; discriminate] end end.
  lazymatch goal with Hv0 : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ =>
    inv Hv0; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv Hlv; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsb in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
  rewrite Hf_menu in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  cbn [sizeof] in Hmm_sz; rewrite Hmm in Hmm_sz.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    rewrite Hty in Hbo; cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hbo; rewrite ?obj_ptr64_false in Hbo; cbn in Hbo; rewrite Hmm, Hmm_sz in Hbo; inv Hbo end.
  f_equal; unfold Ptrofs.of_ints, Ptrofs.mul; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
  rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr 32), (Ptrofs.unsigned_repr cp), ose_ptrofs_add_repr by (rewrite obj_ptrofs_max_unsigned; lia); reflexivity.
Qed.

Lemma osr_eval_files_cp_var :
  forall ge le m b_save fi_e fi cp_e cp v,
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof fi_e = tint -> (forall v0, eval_expr ge empty_env le m fi_e v0 -> v0 = Vint (Int.repr fi)) -> 0 <= fi < 4 ->
    typeof cp_e = tint -> (forall v0, eval_expr ge empty_env le m cp_e v0 -> v0 = Vint (Int.repr cp)) -> 0 <= cp < 2 ->
    eval_expr ge empty_env le m
      (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        fi_e (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2))
        cp_e (tptr (Tstruct save_file._SaveFile noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (112 * fi + 56 * cp)).
Proof.
  intros ge le m b_save fi_e fi cp_e cp v Hce Hs Hty_f Hf Hfr Hty_c Hc Hcr Hv.
  destruct Hce as (sb & sf & _ & _ & Hsb & _ & _ & _ & Usb & _ & _ & _ & Hsz_sf & _ & _ & Hf_files & _).
  inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  lazymatch goal with H1 : eval_expr _ _ _ _ cp_e _ |- _ => specialize (Hc _ H1); subst end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end end end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with H1 : eval_expr _ _ _ _ fi_e _ |- _ => specialize (Hf _ H1); subst end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Efield _ save_file._files _) _ _ _ |- _ => inv H2; [| cbn [typeof] in *; discriminate] end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end end end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv H2; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsb in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
  rewrite Hf_files in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  do 2 (match goal with H1 : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    rewrite ?Hty_f, ?Hty_c in H1; cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in H1; rewrite ?obj_ptr64_false in H1; inv H1 end).
  f_equal; cbn [sizeof] in Hsz_sf; rewrite Hsz_sf; change (56 * Z.max 0 2) with 112;
  change (Ptrofs.repr 0) with Ptrofs.zero; rewrite !Ptrofs.add_zero_l;
  unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints;
  rewrite !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
  rewrite (Ptrofs.unsigned_repr 112), (Ptrofs.unsigned_repr 56), (Ptrofs.unsigned_repr fi), (Ptrofs.unsigned_repr cp) by (rewrite obj_ptrofs_max_unsigned; lia);
  rewrite (Ptrofs.unsigned_repr (112 * fi)), (Ptrofs.unsigned_repr (56 * cp)) by (rewrite obj_ptrofs_max_unsigned; lia); reflexivity.
Qed.

Lemma osr_all4_valid_block : forall b_save m, all4_jrb_star3_bit0 b_save m -> Mem.valid_block m b_save.
Proof.
  intros b_save m Hall; destruct (Hall 0 0 ltac:(lia) ltac:(lia)) as (sb & Hld & _).
  eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hld) 14 ltac:(unfold jrb_star3_save_ofs; cbn [size_chunk]; lia)).
Qed.

(* ======================================================================= *)
(* 2. Group A: 7 Pure Read-Only Getters & Stub                             *)
(* ======================================================================= *)

Local Fixpoint osr_pure_s (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sset _ _ | Sreturn _ => true
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => osr_pure_s s1 && osr_pure_s s2
  | Slabel _ s1 => osr_pure_s s1
  | Sswitch _ ls => osr_pure_ls ls
  end
with osr_pure_ls (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s r => osr_pure_s s && osr_pure_ls r end.

Local Lemma osr_pure_ok : forall PS PA PC s, (forall id rhs, PS id rhs) -> osr_pure_s s = true -> stmt_ok PS PA PC s.
Proof.
  fix IH 4; intros PS PA PC s Hps; destruct s; cbn; intro H; try exact I; try apply Hps; try discriminate;
    try (apply andb_true_iff in H as [H1 H2]; split; [apply IH; assumption | apply IH; assumption]); try (apply IH; assumption).
  clear -IH Hps H; induction l; cbn in *; [exact I | apply andb_true_iff in H as [H1 H2]; split; [apply IH; assumption | exact (IHl H2)]].
Qed.

Local Lemma osr_blocks_of_singleton :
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

Theorem op_stub_save_file_1_unchanged :
  forall ge m vargs t m' vres,
    eval_funcall function_entry2 ge m (Internal save_file.f_stub_save_file_1) vargs t m' vres ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.
Proof.
  intros ge m vargs t m' vres Hfc; inv Hfc;
    lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [fn_vars save_file.f_stub_save_file_1] in Hal; inv Hal;
      lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2 end end;
    lazymatch goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
      cbn [fn_body save_file.f_stub_save_file_1] in Hex; inv Hex end;
    lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
      rewrite osr_blocks_of_singleton in Hfr; cbn [Mem.free_list] in Hfr; destruct (Mem.free _ _ _ _) as [m_fr|] eqn:Efr; [inv Hfr | discriminate] end.
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.alloc_unchanged_on; eassumption
    | eapply Mem.free_unchanged_on; [exact Efr | intros o Ho Hvb; eapply Mem.fresh_block_alloc; eassumption] ].
Qed.

Theorem op_save_rest_getters_readonly :
  forall lp m vargs t m' vres, jrb_linked_core lp ->
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_exists) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_is_cannon_unlocked) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_sound_mode) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_verify_save_block_signature) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_course_star_count) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_total_star_count) vargs t m' vres -> m' = m).
Proof.
  assert (Hleaf : forall ge f, fn_vars f = nil -> osr_pure_s (fn_body f) = true ->
            forall m vargs t m' vres, eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> m' = m).
  { intros ge f Hnv Hp m vargs t m' vres Hfc; destruct (eval_funcall_no_vars_body _ _ _ _ _ _ _ Hnv Hfc) as (? & ? & ? & _ & Hex).
    exact (exec_stmt_inv ge empty_env (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ => False)
             (fun _ _ _ _ _ H _ _ => H) (fun _ _ _ _ _ _ _ _ _ _ _ H => False_ind _ H) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => False_ind _ H)
             _ _ _ _ _ _ _ Hex (osr_pure_ok _ _ _ _ (fun _ _ => I) Hp) eq_refl). }
  assert (H1call : forall lp f cid ta tr cc cf, fn_vars f = nil ->
            resolves_lp lp cid (Internal cf) ->
            (forall m0 va0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0 (Internal cf) va0 t0 m1 vr0 -> m1 = m0) ->
            stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ fn _ => fn = Evar cid (Tfunction ta tr cc)) (fn_body f) ->
            forall m vargs t m' vres, eval_funcall function_entry2 (globalenv lp) m (Internal f) vargs t m' vres -> m' = m).
  { intros lp f cid ta tr cc cf Hnv Hres Hcf Hok m vargs t m' vres Hfc.
    destruct (eval_funcall_no_vars_body _ _ _ _ _ _ _ Hnv Hfc) as (? & ? & ? & _ & Hex).
    eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False)
              (fun _ fn _ => fn = Evar cid (Tfunction ta tr cc)));
      [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hex | exact Hok | reflexivity].
    intros le m0 opt fn args tyf tyr c0 vf fd va0 t0 m1 vr0 -> -> _ Hvf _ Hff Hfc0.
    pose proof (ose_call_resolve_lp Hres Hvf Hff) as ->; exact (Hcf _ _ _ _ _ Hfc0). }
  intros lp m vargs t m' vres Hcore.
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & Hr_gsf & _ & Hr_chk & _).
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_csc & _).
  assert (Hver : forall m0 va0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0 (Internal save_file.f_verify_save_block_signature) va0 t0 m1 vr0 -> m1 = m0).
  { eapply H1call; [reflexivity | exact Hr_chk | exact (fun m0 va0 t0 m1 vr0 => proj1 (proj2 (proj2 (proj2 (proj2 (sf_getters_readonly lp m0 va0 t0 m1 vr0 Hcore)))))) |].
    cbn [fn_body save_file.f_verify_save_block_signature stmt_ok]; repeat split; try exact I; reflexivity. }
  assert (Hcsc : forall m0 va0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0 (Internal save_file.f_save_file_get_course_star_count) va0 t0 m1 vr0 -> m1 = m0).
  { eapply H1call; [reflexivity | exact Hr_gsf | exact (fun m0 va0 t0 m1 vr0 => proj1 (proj2 (proj2 (sf_getters_readonly lp m0 va0 t0 m1 vr0 Hcore)))) |].
    cbn [fn_body save_file.f_save_file_get_course_star_count stmt_ok]; repeat split; try exact I; reflexivity. }
  assert (Htot : forall m0 va0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0 (Internal save_file.f_save_file_get_total_star_count) va0 t0 m1 vr0 -> m1 = m0).
  { eapply H1call; [reflexivity | exact Hr_csc | exact Hcsc |].
    cbn [fn_body save_file.f_save_file_get_total_star_count stmt_ok]; repeat split; try exact I; reflexivity. }
  repeat split; first [ exact (Hver _ _ _ _ _) | exact (Hcsc _ _ _ _ _) | exact (Htot _ _ _ _ _)
                      | apply Hleaf; [reflexivity | vm_cast_no_check (eq_refl true)] ].
Qed.

(* ======================================================================= *)
(* 3. Group B: 3 Zero-gSaveBuffer Warp-Checkpoint Functions                *)
(* ======================================================================= *)

Lemma warp_checkpoint_3fns_no_gsave :
  stmt_no_var save_file._gSaveBuffer (fn_body save_file.f_disable_warp_checkpoint) = true /\
  stmt_no_var save_file._gSaveBuffer (fn_body save_file.f_check_if_should_set_warp_checkpoint) = true /\
  stmt_no_var save_file._gSaveBuffer (fn_body save_file.f_check_warp_checkpoint) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem op_warp_checkpoint_3fns_preserve_all4 :
  forall (ge : genv) b_save m vargs t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    forall f,
      (f = save_file.f_disable_warp_checkpoint \/ f = save_file.f_check_if_should_set_warp_checkpoint \/ f = save_file.f_check_warp_checkpoint) ->
      eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres /\
      Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge b_save m vargs t m' vres Hsym Hvb Hm Hfa f Hf Hfc.
  destruct (clight_block_separation_core ge save_file._gSaveBuffer b_save (Some nil)
              (fun mx => Mem.unchanged_on (fun b _ => b = b_save) m mx) (fun fd _ => fd = Internal f)
              Hsym (fun m1 m2 Hu Hp => Mem.unchanged_on_trans _ _ _ _ Hp Hu))
    with (m := m) (fd := Internal f) (vargs := vargs) (t := t) (m0 := m') (vres := vres)
    as (Hv' & Hm' & Hvr & Hu');
    try exact Hfc; try assumption; try apply Mem.unchanged_on_refl; try reflexivity.
  - intros ? ? ? ? ? ? ? ? ? ? _ Hin; inversion Hin.
  - discriminate.
  - intros fn0 _ _ Heq; inv Heq; destruct Hf as [-> | [-> | ->]]; split; first [reflexivity | vm_compute; reflexivity].
  - intros ? ? ? ? ? ? [H | (? & ? & ? & H)]; discriminate H.
  - intros ? ? ? ? ? ? H; discriminate H.
  - auto.
Qed.

(* ======================================================================= *)
(* 4. Group C: `vec3s_copy`/`vec3s_set` + 4 Cap & Sound Mode Functions     *)
(* ======================================================================= *)

Lemma osr_decode_val_no_blk : forall b0 ch l,
  (forall mv, In mv l -> memval_no_blk b0 mv) -> val_no_blk b0 (decode_val ch l).
Proof.
  intros b0 ch l H; unfold decode_val; destruct (proj_bytes l) as [bs|].
  - destruct ch; unfold Val.norm_bool; cbn; try exact I; match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; exact I.
  - assert (Hpv : forall q, val_no_blk b0 (proj_value q l))
      by (intro q; unfold proj_value; destruct l as [| mv tl]; [exact I |]; destruct mv as [| | v q0 n]; try exact I;
          destruct (check_value (size_quantity_nat q) v q (Fragment v q0 n :: tl)); [| exact I];
          specialize (H (Fragment v q0 n) (or_introl eq_refl)); destruct v; cbn in *; auto).
    assert (Hlr : forall v, val_no_blk b0 v -> val_no_blk b0 (Val.load_result ch v))
      by (intros v Hv; unfold Val.load_result; destruct ch, v; try destruct Archi.ptr64; unfold Val.norm_bool; cbn in *;
          try match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; auto).
    destruct ch; try exact I; apply Hlr, Hpv.
Qed.

Lemma osr_encode_val_no_blk : forall b0 ch v mv,
  val_no_blk b0 v -> In mv (encode_val ch v) -> memval_no_blk b0 mv.
Proof.
  intros b0 ch v mv Hv Hin.
  assert (H1 : forall bs, In mv (inj_bytes bs) -> memval_no_blk b0 mv) by (induction bs as [| b r IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  assert (H2 : forall q n, In mv (inj_value_rec n v q) -> memval_no_blk b0 mv) by (intros q n; induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [destruct v; cbn in *; auto | exact (IH Hr)]]).
  assert (H3 : forall n, In mv (List.repeat Undef n) -> memval_no_blk b0 mv) by (induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  unfold encode_val in Hin; destruct v, ch; try destruct Archi.ptr64; first [ exact (H1 _ Hin) | unfold inj_value in Hin; exact (H2 _ _ Hin) | exact (H3 _ Hin) ].
Qed.

Lemma osr_mem_load_no_blk : forall b0 ch m b ofs v,
  mem_no_blk_ptr b0 m -> Mem.load ch m b ofs = Some v -> val_no_blk b0 v.
Proof. intros b0 ch m b ofs v Hm Hld; destruct (Mem.load_loadbytes _ _ _ _ _ Hld) as (bs & Hlb & ->); apply osr_decode_val_no_blk; intros mv Hin; exact (Hm _ _ _ _ _ Hlb Hin). Qed.

Local Lemma osr_loadbytes_in_single : forall m b ofs n bs mv,
  Mem.loadbytes m b ofs n = Some bs -> In mv bs -> exists o, ofs <= o < ofs + n /\ Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros m b ofs n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  remember (Z.to_nat n) as k eqn:Ek; assert (Hn : n = Z.of_nat k) by lia; subst n; clear Ek Hgt.
  revert ofs bs Hlb Hin; induction k as [| k IH]; intros ofs bs Hlb Hin;
    [cbn [Z.of_nat] in Hlb; rewrite (Mem.loadbytes_empty m b ofs 0 ltac:(lia)) in Hlb; inv Hlb; contradiction |].
  replace (Z.of_nat (S k)) with (1 + Z.of_nat k) in Hlb by lia; destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & ->).
  apply in_app_iff in Hin as [H1 | H2]; [pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as Hlen; destruct b1 as [| x [|]]; cbn in Hlen; try lia; destruct H1 as [<- | []]; exists ofs; split; [lia | exact Hb1] | destruct (IH (ofs + 1) b2 Hb2 H2) as (o & Ho & Hbo); exists o; split; [lia | exact Hbo]].
Qed.

Lemma osr_mem_storebytes_no_blk : forall b0 m b ofs bs m0,
  mem_no_blk_ptr b0 m -> (forall mv, In mv bs -> memval_no_blk b0 mv) -> Mem.storebytes m b ofs bs = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b ofs bs m0 Hm Hbs Hst b1 o1 n bs1 mv Hlb Hin; destruct (osr_loadbytes_in_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho); destruct (peq b1 b) as [-> | Hne].
  - destruct (Z_lt_ge_dec o ofs) as [Hlt | Hge]; [rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1 ltac:(lia) ltac:(right; left; lia)) in Ho; exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)) |].
    destruct (Z_lt_ge_dec o (ofs + Z.of_nat (length bs))) as [Hmid | Hhi]; [| rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1 ltac:(lia) ltac:(right; right; lia)) in Ho; exact (Hm _ _ _ _ _ Ho (or_introl eq_refl))].
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hs; replace (Z.of_nat (length bs)) with ((o - ofs) + (1 + (ofs + Z.of_nat (length bs) - o - 1))) in Hs by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hs ltac:(lia) ltac:(lia)) as (l1 & l23 & _ & H23 & E1); replace (ofs + (o - ofs)) with o in H23 by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ H23 ltac:(lia) ltac:(lia)) as (l2 & l3 & Hl2 & _ & E2); rewrite Ho in Hl2; injection Hl2 as <-; apply Hbs; rewrite E1, E2; apply in_or_app; right; left; reflexivity.
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b1 o 1 ltac:(lia) (or_introl Hne)) in Ho; exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Lemma osr_mem_store_no_blk : forall b0 ch m b ofs v m0,
  mem_no_blk_ptr b0 m -> val_no_blk b0 v -> Mem.store ch m b ofs v = Some m0 -> mem_no_blk_ptr b0 m0.
Proof. intros b0 ch m b ofs v m0 Hm Hv Hst; eapply osr_mem_storebytes_no_blk; [exact Hm | intros mv Hin; exact (osr_encode_val_no_blk b0 ch v mv Hv Hin) | exact (Mem.store_storebytes _ _ _ _ _ _ Hst)]. Qed.

Lemma osr_mem_alloc_no_blk : forall b0 m lo hi m0 b1,
  mem_no_blk_ptr b0 m -> Mem.alloc m lo hi = (m0, b1) -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m lo hi m0 b1 Hm Hal b2 o2 n bs mv Hlb Hin; destruct (peq b2 b1) as [-> | Hne]; [rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hal _ _ _ _ Hlb Hin); exact I |].
  destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  assert (Hvb : Mem.valid_block m b2) by (pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o2 ltac:(lia)) as Hp; apply Mem.perm_valid_block in Hp; destruct (Mem.valid_block_alloc_inv _ _ _ _ _ Hal _ Hp); [contradiction | assumption]).
  rewrite (Mem.loadbytes_alloc_unchanged _ _ _ _ _ Hal _ _ _ Hvb) in Hlb; exact (Hm _ _ _ _ _ Hlb Hin).
Qed.

Lemma osr_mem_free_no_blk : forall b0 m b lo hi m0,
  mem_no_blk_ptr b0 m -> Mem.free m b lo hi = Some m0 -> mem_no_blk_ptr b0 m0.
Proof. intros b0 m b lo hi m0 Hm Hfr b2 o2 n bs mv Hlb Hin; exact (Hm _ _ _ _ _ (Mem.loadbytes_free_2 _ _ _ _ _ Hfr _ _ _ _ Hlb) Hin). Qed.

Lemma osr_sem_cast_no_blk : forall b0 v1 t1 t2 m v,
  val_no_blk b0 v1 -> sem_cast v1 t1 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 v1 t1 t2 m v Hv Hc; unfold sem_cast in Hc; destruct (classify_cast t1 t2), v1; cbn in Hc;
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H end;
    cbn in *; try exact I; try exact Hv.
Qed.

Lemma osr_deref_loc_value_no_blk : forall b0 ty ch m b ofs bf v,
  mem_no_blk_ptr b0 m -> access_mode ty = By_value ch -> deref_loc ty m b ofs bf v -> val_no_blk b0 v.
Proof.
  intros b0 ty ch m b ofs bf v Hm Ham Hd; inv Hd; try (rewrite Ham in *; try discriminate);
    [ inv H; exact (osr_mem_load_no_blk _ _ _ _ _ _ Hm H0) | inv H; exact I ].
Qed.

Local Lemma osr_cast_tshort_int :
  forall v m v', sem_cast v tshort tshort m = Some v' -> exists i, v' = Vint i.
Proof. intros v m v' Hc; destruct v; cbn [sem_cast classify_cast tshort] in Hc; inv Hc; eauto. Qed.

Lemma op_vec3s_copy_preserves_save :
  forall ge m b_save vdst vsrc t m' vres,
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> val_no_blk b_save vdst ->
    eval_funcall function_entry2 ge m (Internal math_util.f_vec3s_copy) [vdst; vsrc] t m' vres ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge m b_save vdst vsrc t m' vres Hvb Hm Hvd Hfc.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [fn_vars math_util.f_vec3s_copy] in Hal; inv Hal;
    lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2 end end.
  lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    rewrite osr_blocks_of_singleton in Hfr; cbn [Mem.free_list] in Hfr; destruct (Mem.free m2 _ _ _) as [m_fr|] eqn:Efr; [inv Hfr | discriminate] end.
  rename b1 into b_loc; rename m1 into m_al.
  assert (Hne_loc : b_loc <> b_save) by (intro E; subst; eapply Mem.fresh_block_alloc; eassumption).
  assert (Hal_vb : Mem.valid_block m_al b_save) by (eapply Mem.valid_block_alloc; eassumption).
  assert (Hal_nb : mem_no_blk_ptr b_save m_al) by (eapply osr_mem_alloc_no_blk; eassumption).
  set (Inv := fun (le : temp_env) (mx : mem) =>
    Mem.valid_block mx b_save /\ mem_no_blk_ptr b_save mx /\ Mem.unchanged_on (fun b _ => b = b_save) m_al mx /\
    le ! math_util._dest = Some vdst /\
    (forall id v, (id = math_util._t'1 \/ id = math_util._t'3 \/ id = math_util._t'5) -> le ! id = Some v -> val_no_blk b_save v)).
  assert (Hinv : Inv le2 m2).
  { eapply (exec_stmt_inv ge (PTree.set math_util._dest (b_loc, tptr tshort) empty_env) Inv
      (fun id rhs => id <> math_util._dest /\ ((id = math_util._t'1 \/ id = math_util._t'3 \/ id = math_util._t'5) -> rhs = Evar math_util._dest (tptr tshort)))
      (fun lhs rhs => (lhs = Evar math_util._dest (tptr tshort) /\ rhs = Etempvar math_util._dest (tptr tshort)) \/
                      exists tid idx, (tid = math_util._t'1 \/ tid = math_util._t'3 \/ tid = math_util._t'5) /\
                        lhs = Ederef (Ebinop Oadd (Etempvar tid (tptr tshort)) (Econst_int (Int.repr idx) tint) (tptr tshort)) tshort /\ typeof rhs = tshort)
      (fun _ _ _ => False)); [| | intros; contradiction | eassumption | |].
    - intros le mx id rhs v (HvX & HnbX & HuX & HdX & Hids) (Hnd & Hps) Hv.
      split; [exact HvX | split; [exact HnbX | split; [exact HuX | split; [rewrite PTree.gso by (exact (not_eq_sym Hnd)); exact HdX |]]]].
      intros id0 v0 Hid0 E0; destruct (Pos.eq_dec id id0) as [-> | Hne]; [| rewrite PTree.gso in E0 by (exact (not_eq_sym Hne)); exact (Hids _ _ Hid0 E0)].
      rewrite PTree.gss in E0; inv E0; specialize (Hps Hid0); subst rhs.
      inv Hv; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => eapply osr_deref_loc_value_no_blk; [exact HnbX | | exact Hd]; reflexivity end.
    - intros le mx lhs rhs b o bf v v' my (HvX & HnbX & HuX & HdX & Hids) [[-> ->] | (tid & idx & Htid & -> & Htr)] Hl Hr Hc Ha.
      + inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | rewrite PTree.gss in *; discriminate].
        inv Hr; [rewrite HdX in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
        assert (Hv' : val_no_blk b_save v') by (eapply osr_sem_cast_no_blk; [exact Hvd | exact Hc]).
        inv Ha; cbn [typeof access_mode tptr] in *; try discriminate; rewrite ?obj_ptr64_false in *;
          lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
        split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply osr_mem_store_no_blk; [exact HnbX | exact Hv' | eassumption] | split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hne_loc eq_refl)]] | split; assumption]]].
      + inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hc0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
        lazymatch goal with E : le ! tid = Some ?vp, Hs : sem_binary_operation _ Oadd ?vp _ _ _ _ = Some (Vptr b o) |- _ =>
          pose proof (Hids _ _ Htid E) as Hvp; destruct vp as [| | | | | b0 o0];
          cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int] in Hs; rewrite ?obj_ptr64_false in Hs; try discriminate; inv Hs;
          assert (Hneb : b <> b_save) by exact Hvp end.
        cbn [typeof] in Hc; rewrite Htr in Hc; destruct (osr_cast_tshort_int _ _ _ Hc) as [vi ->].
        inv Ha; cbn [typeof access_mode tshort] in *; try discriminate;
          lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
        split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply osr_mem_store_no_blk; [exact HnbX | | eassumption]; exact I | split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hneb eq_refl)]] | split; assumption]]].
    - cbn [fn_body math_util.f_vec3s_copy stmt_ok]; repeat split;
        try (apply Pos.eqb_neq; reflexivity);
        try (intros [E|[E|E]]; exfalso; revert E; apply Pos.eqb_neq; reflexivity);
        try reflexivity;
        [ left; split; reflexivity
        | right; eexists _, _; split; [right; right; reflexivity | split; reflexivity]
        | right; eexists _, _; split; [right; left; reflexivity | split; reflexivity]
        | right; eexists _, _; split; [left; reflexivity | split; reflexivity] ].
    - split; [exact Hal_vb | split; [exact Hal_nb | split; [apply Mem.unchanged_on_refl | split; [rewrite !PTree.gso, PTree.gss by discriminate; reflexivity |]]]].
      intros id v [-> | [-> | ->]] E; rewrite !PTree.gso, ?PTree.gss in E by discriminate; inv E; exact I. }
  destruct Hinv as (Hv2 & Hnb2 & Hu2 & _).
  split; [eapply Mem.valid_block_free_1; eassumption | split; [eapply osr_mem_free_no_blk; eassumption |]].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.free_unchanged_on; [exact Efr | intros ? _ ->; exact (Hne_loc eq_refl)]]].
Qed.

Lemma op_vec3s_set_preserves_save :
  forall ge m b_save o_dst fi vx vy vz t m' vres,
    Mem.valid_block m b_save -> 0 <= fi < 4 -> Ptrofs.unsigned o_dst = 112 * fi + 2 ->
    eval_funcall function_entry2 ge m (Internal math_util.f_vec3s_set) [Vptr b_save o_dst; vx; vy; vz] t m' vres ->
    Mem.valid_block m' b_save /\
    (mem_no_blk_ptr b_save m -> mem_no_blk_ptr b_save m') /\
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (forall b0, b0 <> b_save -> Mem.valid_block m b0 -> Mem.unchanged_on (fun b _ => b = b0) m m').
Proof.
  intros ge m b_save o_dst fi vx vy vz t m' vres Hvb Hfi Ho Hfc.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [fn_vars math_util.f_vec3s_set] in Hal; inv Hal;
    lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2 end end.
  lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    rewrite osr_blocks_of_singleton in Hfr; cbn [Mem.free_list] in Hfr; destruct (Mem.free m2 _ _ _) as [m_fr|] eqn:Efr; [inv Hfr | discriminate] end.
  rename b1 into b_loc; rename m1 into m_al.
  assert (Hne_loc : b_loc <> b_save) by (intro E; subst; eapply Mem.fresh_block_alloc; eassumption).
  assert (Hloc_sz : sizeof ge (tptr tshort) = 4) by (cbn [sizeof tptr]; rewrite ?obj_ptr64_false; reflexivity).
  rewrite Hloc_sz in *.
  set (Inv := fun (le : temp_env) (mx : mem) =>
    Mem.valid_block mx b_save /\
    (mem_no_blk_ptr b_save m -> forall b o n bs mv, b <> b_loc -> Mem.loadbytes mx b o n = Some bs -> In mv bs -> memval_no_blk b_save mv) /\
    (forall o, Mem.perm mx b_loc o Cur Readable -> 0 <= o < 4) /\
    Mem.unchanged_on (is_jrb_star3_byte b_save) m_al mx /\
    (forall b0, b0 <> b_save -> Mem.valid_block m b0 -> Mem.unchanged_on (fun b _ => b = b0) m_al mx) /\
    (forall v, Mem.load Mint32 mx b_loc 0 = Some v -> v = Vundef \/ v = Vptr b_save o_dst) /\
    le ! math_util._dest = Some (Vptr b_save o_dst) /\
    (forall id, (id = math_util._t'1 \/ id = math_util._t'2 \/ id = math_util._t'3) ->
       le ! id = Some Vundef \/ le ! id = Some (Vptr b_save o_dst))).
  assert (Hinv : Inv le2 m2).
  { eapply (exec_stmt_inv ge (PTree.set math_util._dest (b_loc, tptr tshort) empty_env) Inv
      (fun id rhs => id <> math_util._dest /\ ((id = math_util._t'1 \/ id = math_util._t'2 \/ id = math_util._t'3) -> rhs = Evar math_util._dest (tptr tshort)))
      (fun lhs rhs => (lhs = Evar math_util._dest (tptr tshort) /\ rhs = Etempvar math_util._dest (tptr tshort)) \/
                      exists tid idx, (tid = math_util._t'1 \/ tid = math_util._t'2 \/ tid = math_util._t'3) /\ (idx = 0 \/ idx = 1 \/ idx = 2) /\
                        lhs = Ederef (Ebinop Oadd (Etempvar tid (tptr tshort)) (Econst_int (Int.repr idx) tint) (tptr tshort)) tshort /\ typeof rhs = tshort)
      (fun _ _ _ => False)); [| | intros; contradiction | eassumption | |].
    - intros le mx id rhs v (HvX & HnbX & HlpX & HuX & HoX & HlocX & HdX & Hids) (Hnd & Hps) Hv.
      split; [exact HvX | split; [exact HnbX | split; [exact HlpX | split; [exact HuX | split; [exact HoX | split; [exact HlocX | split; [rewrite PTree.gso by (exact (not_eq_sym Hnd)); exact HdX |]]]]]]].
      intros id0 Hid0; destruct (Pos.eq_dec id id0) as [-> | Hne]; [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact (Hids id0 Hid0)].
      specialize (Hps Hid0); subst rhs; inv Hv;
        lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.loadv, Mptr in *; rewrite ?obj_ptr64_false, Ptrofs.unsigned_zero in * end.
      lazymatch goal with Hld : Mem.load Mint32 mx b_loc 0 = Some v |- _ => destruct (HlocX _ Hld) as [-> | ->]; [left | right]; rewrite ?PTree.gss; reflexivity end.
    - intros le mx lhs rhs b o bf v v' my (HvX & HnbX & HlpX & HuX & HoX & HlocX & HdX & Hids) [[-> ->] | (tid & idx & Htid & Hidx & -> & Htr)] Hl Hr Hc Ha.
      + inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | rewrite PTree.gss in *; discriminate].
        inv Hr; [rewrite HdX in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
        cbn [typeof sem_cast classify_cast] in Hc; inv Hc; inv Ha; cbn [typeof access_mode tptr] in *; try discriminate;
          lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev, Mptr in *; rewrite ?obj_ptr64_false, Ptrofs.unsigned_zero in *.
        lazymatch goal with Hst : Mem.store Mint32 mx b_loc 0 _ = Some my |- _ =>
          split; [eapply Mem.store_valid_block_1; eassumption | split; [intros Hm b0 o0 n bs mv Hne Hlb Hin; rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst _ _ _ (or_introl Hne)) in Hlb; exact (HnbX Hm _ _ _ _ _ Hne Hlb Hin) | split; [intros o0 Hp; exact (HlpX o0 (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp)) | split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ [-> _]; exact (Hne_loc eq_refl)]] | split; [intros b0 Hns Hvb0; eapply Mem.unchanged_on_trans; [exact (HoX b0 Hns Hvb0) | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ E; subst; eapply Mem.fresh_block_alloc; eassumption]] | split; [intros v0 Hld; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld; cbn [Val.load_result] in Hld; rewrite ?obj_ptr64_false in Hld; inv Hld; right; reflexivity | split; assumption]]]]]] end.
      + assert (Ht : le ! tid = Some (Vptr b_save o_dst)).
        { destruct (Hids tid Htid) as [Hu | Hs]; [| exact Hs].
          exfalso; inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [rewrite Hu in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with Hs : sem_binary_operation _ Oadd Vundef _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int] in Hs; rewrite ?obj_ptr64_false in Hs; discriminate end. }
        inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Ht0 : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht0; [rewrite Ht in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hc0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof tshort] in Hs; rewrite ?obj_ptr64_false in Hs; injection Hs as <- <- end.
        cbn [typeof] in Hc; rewrite Htr in Hc; destruct (osr_cast_tshort_int _ _ _ Hc) as [vi ->].
        inv Ha; cbn [typeof access_mode tshort] in *; try discriminate;
          lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
        assert (Hofs_eq : Ptrofs.unsigned (Ptrofs.add o_dst (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr idx)))) = 112 * fi + 2 + 2 * idx).
        { unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
          rewrite Ho, (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr idx), (Ptrofs.unsigned_repr (2 * idx)), Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia. }
        lazymatch goal with Hst : Mem.store Mint16signed mx b_save _ (Vint vi) = Some my |- _ =>
          split; [eapply Mem.store_valid_block_1; eassumption | split; [| split; [intros o0 Hp; exact (HlpX o0 (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp)) | split; [| split; [| split; [| split; assumption]]]]]];
          [ intros Hm b0 o0 n bs mv Hne Hlb Hin;
            destruct (osr_loadbytes_in_single _ _ _ _ _ _ Hlb Hin) as (o1 & _ & Ho1);
            destruct (peq b0 b_save) as [-> | Hneb]; [| rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst _ _ _ (or_introl Hneb)) in Ho1; exact (HnbX Hm _ _ _ _ _ Hne Ho1 (or_introl eq_refl))];
            pose proof (Mem.store_storebytes _ _ _ _ _ _ Hst) as Hsb;
            set (ofs_w := Ptrofs.unsigned (Ptrofs.add o_dst (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr idx))))) in *;
            destruct (Z_lt_ge_dec o1 ofs_w) as [Hlt | Hge];
            [ rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b_save o1 1 ltac:(lia) ltac:(right; left; lia)) in Ho1; exact (HnbX Hm _ _ _ _ _ Hne Ho1 (or_introl eq_refl))
            | destruct (Z_lt_ge_dec o1 (ofs_w + Z.of_nat (length (encode_val Mint16signed (Vint vi))))) as [Hmid | Hhi];
              [ pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hsm;
                replace (Z.of_nat (length (encode_val Mint16signed (Vint vi)))) with ((o1 - ofs_w) + (1 + (ofs_w + Z.of_nat (length (encode_val Mint16signed (Vint vi))) - o1 - 1))) in Hsm by lia;
                destruct (Mem.loadbytes_split _ _ _ _ _ _ Hsm ltac:(lia) ltac:(lia)) as (l1 & l23 & _ & H23 & E1); replace (ofs_w + (o1 - ofs_w)) with o1 in H23 by lia;
                destruct (Mem.loadbytes_split _ _ _ _ _ _ H23 ltac:(lia) ltac:(lia)) as (l2 & l3 & Hl2 & _ & E2);
                rewrite Ho1 in Hl2; injection Hl2 as <-; eapply osr_encode_val_no_blk; [| rewrite E1, E2; apply in_or_app; right; left; reflexivity]; exact I
              | rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b_save o1 1 ltac:(lia) ltac:(right; right; lia)) in Ho1; exact (HnbX Hm _ _ _ _ _ Hne Ho1 (or_introl eq_refl)) ] ]
          | eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [exact Hst | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; rewrite Hofs_eq in Ho0; unfold jrb_star3_save_ofs in Ho0; lia]]
          | intros b0 Hns Hvb0; eapply Mem.unchanged_on_trans; [exact (HoX b0 Hns Hvb0) | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (Hns eq_refl)]]
          | intros v0 Hld; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst _ _ _ (or_introl Hne_loc)) in Hld; exact (HlocX _ Hld) ] end.
    - cbn [fn_body math_util.f_vec3s_set stmt_ok]; repeat split;
        try (apply Pos.eqb_neq; reflexivity);
        try (intros [E|[E|E]]; exfalso; revert E; apply Pos.eqb_neq; reflexivity);
        try reflexivity;
        [ left; split; reflexivity
        | right; eexists _, 0; split; [right; right; reflexivity | split; [left; reflexivity | split; reflexivity]]
        | right; eexists _, 1; split; [right; left; reflexivity | split; [right; left; reflexivity | split; reflexivity]]
        | right; eexists _, 2; split; [left; reflexivity | split; [right; right; reflexivity | split; reflexivity]] ].
    - split; [eapply Mem.valid_block_alloc; eassumption | split; [intros Hm b0 o0 n bs mv _ Hlb Hin; exact (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm ltac:(eassumption) _ _ _ _ _ Hlb Hin) | split; [intros o0 Hp; exact (Mem.perm_alloc_3 _ _ _ _ _ ltac:(eassumption) _ _ _ Hp) | split; [apply Mem.unchanged_on_refl | split; [intros; apply Mem.unchanged_on_refl | split; [intros v0 Hld; left; eapply Mem.load_alloc_same; [eassumption | exact Hld] | split; [rewrite !PTree.gso, PTree.gss by discriminate; reflexivity | intros id [-> | [-> | ->]]; left; rewrite !PTree.gso, ?PTree.gss by discriminate; reflexivity]]]]]]]. }
  destruct Hinv as (Hv2 & Hnb2 & Hlp2 & Hu2 & Ho2 & _).
  split; [eapply Mem.valid_block_free_1; eassumption | split; [| split]].
  - intros Hm b0 o0 n bs mv Hlb Hin.
    destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
    assert (Hne0 : b0 <> b_loc).
    { intro E; subst b0; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o0 ltac:(lia)) as Hpr.
      pose proof (Mem.perm_free_3 _ _ _ _ _ Efr _ _ _ _ Hpr) as Hpr2.
      exact (Mem.perm_free_2 _ _ _ _ _ Efr o0 Cur Readable (Hlp2 o0 Hpr2) Hpr). }
    eapply Hnb2; [exact Hm | exact Hne0 | | exact Hin]; eapply Mem.loadbytes_free_2; eassumption.
  - eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.free_unchanged_on; [exact Efr | intros ? _ [-> _]; exact (Hne_loc eq_refl)]]].
  - intros b0 Hns Hvb0; eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | eapply Mem.unchanged_on_trans; [exact (Ho2 b0 Hns Hvb0) | eapply Mem.free_unchanged_on; [exact Efr | intros ? _ E; subst; eapply Mem.fresh_block_alloc; eassumption]]].
Qed.

Theorem op_save_file_get_cap_pos_preserves_save :
  forall lp m b_save vcap t m' vres,
    jrb_linked_core lp -> Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> val_no_blk b_save vcap ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_cap_pos) [vcap] t m' vres ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros lp m b_save vcap t m' vres Hcore Hvb Hm Hvc Hfc.
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (Hr_gf & _).
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_vc & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_get_cap_pos _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.valid_block mx b_save /\ mem_no_blk_ptr b_save mx /\ Mem.unchanged_on (fun b _ => b = b_save) m mx /\
    le ! save_file._capPos = Some vcap).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id _ => id <> save_file._capPos) (fun _ _ => False)
      (fun opt fn args => (match opt with None => True | Some id => id <> save_file._capPos end) /\
         (fn = Evar save_file._save_file_get_flags (Tfunction nil tuint cc_default) \/
          (fn = Evar save_file._vec3s_copy (Tfunction ((tptr tshort) :: (tptr tshort) :: nil) (tptr tvoid) cc_default) /\
           exists e2, args = [Etempvar save_file._capPos (tptr tshort); e2]))));
      [| intros; contradiction | | exact Hex | |].
    - intros le mx id rhs v (HvX & HnbX & HuX & HcpX) Hne _; split; [exact HvX | split; [exact HnbX | split; [exact HuX | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HcpX]]].
    - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HvX & HnbX & HuX & HcpX) (Hopt & [-> | [-> (e2 & ->)]]) Hcf Hvf Hargs Hff Hfc0.
      + pose proof (ose_call_resolve_lp Hr_gf Hvf Hff) as ->; pose proof (proj1 (sf_getters_readonly _ _ _ _ _ _ Hcore) Hfc0) as ->.
        split; [exact HvX | split; [exact HnbX | split; [exact HuX | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact HcpX | exact HcpX]]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_vc Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._capPos _) _ |- _ => inv He; [rewrite HcpX in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        lazymatch goal with Hsc : sem_cast vcap _ _ _ = Some ?v1_ |- _ =>
          assert (Hv1 : val_no_blk b_save v1_) by (eapply osr_sem_cast_no_blk; [exact Hvc | exact Hsc]) end.
        destruct (op_vec3s_copy_preserves_save _ _ _ _ _ _ _ _ HvX HnbX Hv1 Hfc0) as (HvY & HnbY & HuY).
        split; [exact HvY | split; [exact HnbY | split; [eapply Mem.unchanged_on_trans; eassumption | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact HcpX | exact HcpX]]]].
    - cbn [fn_body save_file.f_save_file_get_cap_pos stmt_ok]; repeat split;
        try (apply Pos.eqb_neq; reflexivity); try exact Logic.I; [left; reflexivity | right; split; [reflexivity | eexists; reflexivity]].
    - split; [exact Hvb | split; [exact Hm | split; [apply Mem.unchanged_on_refl | cbn; reflexivity]]]. }
  destruct Hinv as (Hv' & Hnb' & Hu' & _); auto.
Qed.

Theorem op_save_file_set_cap_pos_preserves_all4 :
  forall lp m b_save b_sfn fn_z vx vy vz t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.valid_block m b_save -> Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_cap_pos) [vx; vy; vz] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn fn_z vx vy vz t m' vres Hcore Hs_sb Hs_fn Hvb Hfn Hfn_r Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof (jrb_linked_core_has_save_extra_cenv lp Hcore) as (_ & sf & _ & _ & Hsf & _ & _ & Usf & _ & _ & Hf_cl & Hf_ca & Hf_cp & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sf & _).
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_vs).
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hvb_sfn : Mem.valid_block m b_sfn) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hfn) 0 ltac:(cbn [size_chunk]; lia))).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_cap_pos _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_file_set_cap_pos] in Hex.
  set (base_ofs := 112 * (fn_z - 1)).
  assert (Hbase : base_ofs <= 112 * (fn_z - 1) /\ 112 * (fn_z - 1) <= base_ofs) by lia.
  clearbody base_ofs.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.valid_block mx b_save /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\
    Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    (le ! save_file._t'3 = Some Vundef \/ le ! save_file._t'3 = Some (Vint (Int.repr fn_z))) /\
    (le ! save_file._saveFile = Some Vundef \/ le ! save_file._saveFile = Some (Vptr b_save (Ptrofs.repr base_ofs)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => (id = save_file._t'3 -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
                     (id = save_file._saveFile -> rhs = Ebinop Oadd (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4)) (Ebinop Osub (Etempvar save_file._t'3 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr))))
      (fun lhs _ => exists fld fofs, (fld = save_file._capLevel /\ fofs = 0 \/ fld = save_file._capArea /\ fofs = 1) /\
                      lhs = Efield (Ederef (Etempvar save_file._saveFile (tptr (Tstruct save_file._SaveFile noattr))) (Tstruct save_file._SaveFile noattr)) fld tuchar)
      (fun opt fn args => opt = None /\
         ((fn = Evar save_file._vec3s_set (Tfunction ((tptr tshort) :: tshort :: tshort :: tshort :: nil) (tptr tvoid) cc_default) /\
           exists e1 e2 e3, args = [Efield (Ederef (Etempvar save_file._saveFile (tptr (Tstruct save_file._SaveFile noattr))) (Tstruct save_file._SaveFile noattr)) save_file._capPos (tarray tshort 3); e1; e2; e3]) \/
          (fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\
           args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint])))); [| | | exact Hex | |].
    - clear Hex Hcore; intros le mx id rhs v (HvX & HuX & HfnX & H3 & HsfL) (Hp3 & Hpsf) Hv.
      split; [exact HvX | split; [exact HuX | split; [exact HfnX | split]]].
      + destruct (Pos.eq_dec id save_file._t'3) as [-> | Hne]; [specialize (Hp3 eq_refl); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX Hv) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H3].
      + destruct (Pos.eq_dec id save_file._saveFile) as [-> | Hne]; [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HsfL].
        specialize (Hpsf eq_refl); subst rhs; right; rewrite PTree.gss; f_equal.
        assert (Ht3 : le ! save_file._t'3 = Some (Vint (Int.repr fn_z))).
        { destruct H3 as [Hu | Hs]; [| exact Hs].
          exfalso; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite Hu in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end. }
        eapply ose_files_cp_expr in Hv; [| apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (ose_sub1 _ _ _ _ _ Ht3 Hfn_r) | lia | lia].
        replace (112 * (fn_z - 1) + 56 * 0) with base_ofs in Hv by lia; exact Hv.
    - clear Hex Hcore; intros le mx lhs rhs b o bf v v' my (HvX & HuX & HfnX & H3 & HsfL) (fld & fofs & Hff & ->) Hl _ _ Ha.
      inv Hl; [| cbn [typeof] in *; discriminate];
        lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._saveFile _) _ |- _ => inv Ht; [destruct HsfL as [Hu | Hs]; [rewrite Hu in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end] | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end end.
      try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
      try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
      rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
      destruct Hff as [[-> ->] | [-> ->]];
        [ rewrite Hf_cl in * | rewrite Hf_ca in * ];
        (lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end;
         cbn [typeof] in Ha; pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst;
         rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr in Hst by (rewrite obj_ptrofs_max_unsigned; lia);
         split; [eapply Mem.store_valid_block_1; eassumption |
         split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [exact Hst | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; unfold jrb_star3_save_ofs in Ho0; lia]] |
         split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn] | split; [exact H3 | right; exact Hs]]]]).
    - clear Hex; intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HvX & HuX & HfnX & H3 & HsfL) (-> & [[-> (e1 & e2 & e3 & ->)] | [-> ->]]) Hcf Hvf Hargs Hff Hfc0.
      + clear Hcore; cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_vs Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Efield _ save_file._capPos _) _ |- _ =>
          inv He; lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._capPos _) _ _ _ |- _ => inv Hlf; [| lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate end] end;
          lazymatch goal with He2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He2; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._saveFile _) _ |- _ => inv Ht; [destruct HsfL as [Hu | Hs]; [rewrite Hu in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end] | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end end end.
        try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
        try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
        rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
        rewrite Hf_cp in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end.
        lazymatch goal with Hca : sem_cast _ _ (tptr tshort) _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
        do 3 (lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end);
        lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        assert (Hvb_fnX : Mem.valid_block mx b_sfn) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ HfnX) 0 ltac:(cbn [size_chunk]; lia))).
        eapply (op_vec3s_set_preserves_save _ _ b_save _ (fn_z - 1)) in Hfc0;
          [ destruct Hfc0 as (HvY & _ & HuY & HoY)
          | exact HvX | lia | rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia ].
        split; [exact HvY | split; [eapply Mem.unchanged_on_trans; eassumption | split; [eapply Mem.load_unchanged_on; [exact (HoY b_sfn Hne_sfn Hvb_fnX) | intros; reflexivity | exact HfnX] | split; [exact H3 | right; exact Hs]]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 16) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn HfnX Hfn_r Hfc0) as (HuY & _ & HoY).
        split; [eapply Plt_Ple_trans; [exact HvX | eapply Mem.unchanged_on_nextblock; exact HuY]
               | split; [eapply Mem.unchanged_on_trans; eassumption | split; [eapply Mem.load_unchanged_on; [exact (HoY _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros; reflexivity | exact HfnX] | split; assumption]]].
    - cbn [fn_body save_file.f_save_file_set_cap_pos stmt_ok]; repeat split;
        try reflexivity;
        try (intro E; exfalso; revert E; apply Pos.eqb_neq; reflexivity);
        try (intro E; reflexivity);
        [ eexists save_file._capLevel, 0; split; [left; auto | reflexivity]
        | eexists save_file._capArea, 1; split; [right; auto | reflexivity]
        | left; split; [reflexivity | eexists _, _, _; reflexivity]
        | right; split; reflexivity ].
    - split; [exact Hvb | split; [apply Mem.unchanged_on_refl | split; [exact Hfn | split; left; cbn; reflexivity]]]. }
  destruct Hinv as (_ & Hu & _); split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

Theorem op_save_file_set_sound_mode_preserves_all4 :
  forall lp m b_save bm b_pool vmode t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "set_sound_mode"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b = b_save) mx my) ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_sound_mode) [vmode] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save bm b_pool vmode t m' vres Hcore Habi Hsm_ext Hs_sb Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof (jrb_linked_core_has_save_extra_cenv lp Hcore) as (_ & _ & mm & _ & _ & Hmm & _ & _ & Umm & _ & _ & _ & _ & Hf_sm).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_menu & _).
  destruct (jrb_core_resolves_save_exts_extra lp Hcore) as (_ & (b_sm & Hs_sm & Hf_sm_f)).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_sound_mode _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hu : Mem.unchanged_on (is_jrb_star3_byte b_save) m m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => Mem.unchanged_on (is_jrb_star3_byte b_save) m mx)
      (fun _ _ => True)
      (fun lhs _ => lhs = Evar save_file._gMainMenuDataModified tschar \/
                    lhs = Efield (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr))) (Tstruct save_file._MainMenuSaveData noattr)) save_file._soundMode tushort)
      (fun _ fn args => fn = Evar save_file._set_sound_mode (Tfunction (tushort :: nil) tvoid cc_default) \/
                        (fn = Evar save_file._save_main_menu_data (Tfunction nil tvoid cc_default) /\ args = nil)));
      [exact (fun _ _ _ _ _ H _ _ => H) | | | exact Hex | | apply Mem.unchanged_on_refl].
    - clear Hex Hcore; intros le mx lhs rhs b o bf v v' my HuX [-> | ->] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gMainMenuDataModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & _).
        eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]].
      + inv Hl; [| lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate end];
          lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Hp : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in Hp; [symmetry in Hp; inv Hp | exact Hce | exact Hs_sb | reflexivity | intros v0 H0; inv H0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end end end.
        try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
        try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
        rewrite Hmm in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
        rewrite Hf_sm in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
        inv Ha; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tushort] in E; try discriminate; injection E as <- end; unfold Mem.storev in *.
        eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [eassumption | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr in Ho0 by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs in Ho0; lia]].
    - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 HuX [-> | [-> ->]] Hcf Hvf Hargs Hff Hfc0.
      + pose proof (ose_call_resolve Hs_sm Hf_sm_f Hvf Hff) as ->; inv Hfc0.
        pose proof (Hsm_ext _ _ _ _ _ _ ltac:(eassumption)) as Hu0.
        eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.unchanged_on_implies; [exact Hu0 | intros ? ? [-> _]; reflexivity]].
      + pose proof (ose_call_resolve_lp Hr_menu Hvf Hff) as ->; inv Hargs.
        eapply Mem.unchanged_on_trans; [exact HuX | exact (op_save_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hfc0)].
    - cbn [fn_body save_file.f_save_file_set_sound_mode stmt_ok]; repeat split; [left; reflexivity | right; reflexivity | left; reflexivity | right; split; reflexivity]. }
  split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

Theorem op_save_file_move_cap_to_default_preserves_all4 :
  forall lp m b_save b_sfn fn_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_move_cap_to_default_location) nil t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn fn_z t m' vres Hcore Hs_sb Hs_fn Hfn Hfn_r Hfc.
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (Hr_gf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sf & Hr_cf & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_move_cap_to_default_location _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_file_move_cap_to_default_location] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hc_gf & Hif) | [Hne Hc_gf]];
    [| destruct (exec_call_inv Hc_gf) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc_gf) as (vf0 & va0 & fd0 & vr0 & Ha0 & _ & Hff0 & Hfc0 & _ & _).
  pose proof (ose_call_resolve_lp Hr_gf Ha0 Hff0) as ->; pose proof (proj1 (sf_getters_readonly _ _ _ _ _ _ Hcore) Hfc0) as ->.
  destruct (exec_if_inv Hif) as (? & bif & _ & _ & Hbr).
  destruct bif; [| destruct (exec_skip_inv Hbr) as (_ & _ & -> & _); split; [apply Mem.unchanged_on_refl | exact (fun H => H)]].
  destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & _ & Hsw & Hc_cf) | [Hne Hsw]].
  - assert (Hsw_inv : Mem.unchanged_on (is_jrb_star3_byte b_save) m m2 /\ Mem.load Mint16signed m2 b_sfn 0 = Some (Vint (Int.repr fn_z))).
    { eapply (exec_stmt_inv (globalenv lp) empty_env
        (fun _ mx => Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)))
        (fun _ _ => True) (fun _ _ => False)
        (fun _ fn args => fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\
                          exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]));
        [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hsw | | split; [apply Mem.unchanged_on_refl | exact Hfn]].
      - intros le mx opt fn args tyf tyr cc vf fd va1 t1 my vr1 [HuX HfnX] [-> (sh & ->)] Hcf Hvf Hargs Hff Hfc1.
        cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr sh) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr sh) Int.iwordsize); inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn HfnX Hfn_r Hfc1) as (HuY & _ & HoY).
        split; [eapply Mem.unchanged_on_trans; eassumption | eapply Mem.load_unchanged_on; [exact (HoY _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros; reflexivity | exact HfnX]].
      - cbn [stmt_ok ls_ok]; repeat split; try exact I; eexists; reflexivity. }
    destruct Hsw_inv as [Hu1 Hfn2]; destruct (exec_call_var_inv Hc_cf) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & _ & _).
    pose proof (ose_call_resolve_lp Hr_cf Ha2 Hff2) as ->.
    inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
      inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 16) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; inv Hs end end;
      lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
      lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    destruct (op_save_file_clear_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn Hfn2 Hfn_r Hfc2) as [Hu2 _].
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) as Hu; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
  - assert (Hsw_inv : Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\ Mem.load Mint16signed m' b_sfn 0 = Some (Vint (Int.repr fn_z))).
    { eapply (exec_stmt_inv (globalenv lp) empty_env
        (fun _ mx => Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)))
        (fun _ _ => True) (fun _ _ => False)
        (fun _ fn args => fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\
                          exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]));
        [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hsw | | split; [apply Mem.unchanged_on_refl | exact Hfn]].
      - intros le mx opt fn args tyf tyr cc vf fd va1 t1 my vr1 [HuX HfnX] [-> (sh & ->)] Hcf Hvf Hargs Hff Hfc1.
        cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr sh) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr sh) Int.iwordsize); inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn HfnX Hfn_r Hfc1) as (HuY & _ & HoY).
        split; [eapply Mem.unchanged_on_trans; eassumption | eapply Mem.load_unchanged_on; [exact (HoY _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros; reflexivity | exact HfnX]].
      - cbn [stmt_ok ls_ok]; repeat split; try exact I; eexists; reflexivity. }
    destruct Hsw_inv as [Hu _]; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

(* ======================================================================= *)
(* 5. Group D: 6 EEPROM / Menu / Restore / Reload / Load-All Functions     *)
