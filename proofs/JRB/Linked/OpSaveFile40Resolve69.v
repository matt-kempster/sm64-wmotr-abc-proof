(* ======================================================================= *)
(* OpSaveFile40Resolve69.v -- 69-TU `jrb_linked_full` Resolution, Cenv,    *)
(* & `Internal sound_init.f_set_sound_mode` Soundness (`#378` item 1).     *)
(*                                                                         *)
(* Proves on 69-TU `JRBLinkFull.jrb_linked_full lp`:                       *)
(*   1. `jrb_full69_has_save_cenvs` (`cenv_has_save_full` & `extra`).      *)
(*   2. `jrb_full69_resolves_save_all40` (all 40 `save_file.prog` fns),    *)
(*      `jrb_full69_resolves_save_helpers`, & `r69_closed_callee_resolve`. *)
(*   3. `op_full69_set_sound_mode_preserves_save`: `Internal sound_init.   *)
(*      f_set_sound_mode` -> `Internal audio_external.f_audio_set_sound_   *)
(*      mode` emits `t = E0`, leaves `b_save` unchanged, preserves         *)
(*      `Mem.valid_block` & `mem_no_blk_ptr b0`, and returns `Vundef`      *)
(*      with ZERO external-call assumptions!                               *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require mario math_util save_file sound_init audio_external.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpSaveChainAndFraming OpOutsideSaveCore
  OpSaveBufferExclusivity OpSaveFileRestA OpSaveFileComplete40
  OpSaveHwAbi OpEepromRetryLoops.

Local Open Scope Z_scope.

Lemma jrb_full69_LO_save_file : forall lp, jrb_linked_full lp -> linkorder save_file.prog lp.
Proof.
  intros lp Hfull; exact (jrb_full_LO_core_member lp save_file.prog Hfull
    ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)).
Qed.

Lemma jrb_full69_LO_math_util : forall lp, jrb_linked_full lp -> linkorder math_util.prog lp.
Proof.
  intros lp Hfull; exact (jrb_full_LO_core_member lp math_util.prog Hfull
    ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)).
Qed.

Lemma jrb_full69_LO_sound_init : forall lp, jrb_linked_full lp -> linkorder sound_init.prog lp.
Proof.
  intros lp Hfull; exact (jrb_full_LO_ng37_member lp "sound_init"%string sound_init.prog Hfull
    ltac:(unfold jrb_full_ng37_named; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)).
Qed.

Lemma jrb_full69_LO_audio_external : forall lp, jrb_linked_full lp -> linkorder audio_external.prog lp.
Proof.
  intros lp Hfull; exact (jrb_full_LO_ng37_member lp "audio_external"%string audio_external.prog Hfull
    ltac:(unfold jrb_full_ng37_named; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)).
Qed.

Lemma r69_lo_resolves_internal :
  forall (p lp : Clight.program) fid fn,
    linkorder p lp ->
    (prog_defmap p) ! fid = Some (Gfun (Internal fn)) ->
    resolves_lp lp fid (Internal fn).
Proof.
  intros p lp fid fn [Hlo _] Hdm.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlg).
  inv Hlg; lazymatch goal with Hlf : linkorder (Internal _) _ |- _ => inv Hlf end.
  pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) fid (Gfun (Internal fn))) Hgd') as (b & Hs & Hf).
  exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hf].
Qed.

Lemma r69_lo_has_sym :
  forall (p lp : Clight.program) id gd,
    linkorder p lp ->
    (prog_defmap p) ! id = Some gd ->
    exists b, Genv.find_symbol (globalenv lp) id = Some b.
Proof.
  intros p lp id gd [Hlo _] Hdm; destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
  pose proof (proj1 (Genv.find_def_symbol (program_of_program lp) id gd') Hgd') as (b & Hs & _).
  exists b; exact Hs.
Qed.

Local Definition r69_fo_eq (ce : composite_env) (f : ident) (ms : members) (o : Z) : bool :=
  match field_offset ce f ms with OK (o', Full) => Z.eqb o' o | _ => false end.

Local Lemma r69_fo_eq_ok : forall ce f ms o,
  r69_fo_eq ce f ms o = true -> field_offset ce f ms = OK (o, Full).
Proof.
  intros ce f ms o H; unfold r69_fo_eq in H; destruct (field_offset ce f ms) as [[o' []]|] eqn:E; try discriminate.
  apply Z.eqb_eq in H; subst o'; reflexivity.
Qed.

Local Definition r69_check_cenv (ce : composite_env) : bool :=
  match ce ! save_file._SaveBuffer, ce ! save_file._SaveFile,
        ce ! save_file._MainMenuSaveData, ce ! save_file._SaveBlockSignature with
  | Some sb, Some sf, Some mm, Some sg =>
      match co_su sb, co_su sf, co_su mm, co_su sg with
      | Struct, Struct, Struct, Struct =>
          complete_members ce (co_members sb) && complete_members ce (co_members sf) &&
          complete_members ce (co_members mm) && complete_members ce (co_members sg) &&
          Z.eqb (co_sizeof sb) 512 && Z.eqb (co_sizeof sf) 56 &&
          Z.eqb (co_sizeof mm) 32 && Z.eqb (co_sizeof sg) 4 &&
          r69_fo_eq ce save_file._files (co_members sb) 0 &&
          r69_fo_eq ce save_file._menuData (co_members sb) 448 &&
          r69_fo_eq ce save_file._capLevel (co_members sf) 0 &&
          r69_fo_eq ce save_file._capArea (co_members sf) 1 &&
          r69_fo_eq ce save_file._capPos (co_members sf) 2 &&
          r69_fo_eq ce save_file._flags (co_members sf) 8 &&
          r69_fo_eq ce save_file._courseStars (co_members sf) 12 &&
          r69_fo_eq ce save_file._courseCoinScores (co_members sf) 37 &&
          r69_fo_eq ce save_file._coinScoreAges (co_members mm) 0 &&
          r69_fo_eq ce save_file._soundMode (co_members mm) 16 &&
          r69_fo_eq ce save_file._magic (co_members sg) 0 &&
          r69_fo_eq ce save_file._chksum (co_members sg) 2
      | _, _, _, _ => false
      end
  | _, _, _, _ => false
  end.

Local Lemma r69_cenv_full_check : r69_check_cenv (prog_comp_env save_file.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma r69_cenv_of_check :
  forall ce, r69_check_cenv ce = true ->
  exists sb sf mm sg,
    ce ! save_file._SaveBuffer = Some sb /\ ce ! save_file._SaveFile = Some sf /\
    ce ! save_file._MainMenuSaveData = Some mm /\ ce ! save_file._SaveBlockSignature = Some sg /\
    co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\ co_su sg = Struct /\
    complete_members ce (co_members sb) = true /\ complete_members ce (co_members sf) = true /\
    complete_members ce (co_members mm) = true /\ complete_members ce (co_members sg) = true /\
    co_sizeof sb = 512 /\ co_sizeof sf = 56 /\ co_sizeof mm = 32 /\ co_sizeof sg = 4 /\
    field_offset ce save_file._files (co_members sb) = OK (0, Full) /\
    field_offset ce save_file._menuData (co_members sb) = OK (448, Full) /\
    field_offset ce save_file._capLevel (co_members sf) = OK (0, Full) /\
    field_offset ce save_file._capArea (co_members sf) = OK (1, Full) /\
    field_offset ce save_file._capPos (co_members sf) = OK (2, Full) /\
    field_offset ce save_file._flags (co_members sf) = OK (8, Full) /\
    field_offset ce save_file._courseStars (co_members sf) = OK (12, Full) /\
    field_offset ce save_file._courseCoinScores (co_members sf) = OK (37, Full) /\
    field_offset ce save_file._coinScoreAges (co_members mm) = OK (0, Full) /\
    field_offset ce save_file._soundMode (co_members mm) = OK (16, Full) /\
    field_offset ce save_file._magic (co_members sg) = OK (0, Full) /\
    field_offset ce save_file._chksum (co_members sg) = OK (2, Full).
Proof.
  intros ce H; unfold r69_check_cenv in H.
  destruct (ce ! save_file._SaveBuffer) as [sb|] eqn:Esb; [| discriminate].
  destruct (ce ! save_file._SaveFile) as [sf|] eqn:Esf; [| discriminate].
  destruct (ce ! save_file._MainMenuSaveData) as [mm|] eqn:Emm; [| discriminate].
  destruct (ce ! save_file._SaveBlockSignature) as [sg|] eqn:Esg; [| discriminate].
  destruct (co_su sb) eqn:U1, (co_su sf) eqn:U2, (co_su mm) eqn:U3, (co_su sg) eqn:U4; try discriminate.
  apply andb_prop in H as [H F12]; apply andb_prop in H as [H F11]; apply andb_prop in H as [H F10];
  apply andb_prop in H as [H F9];  apply andb_prop in H as [H F8];  apply andb_prop in H as [H F7];
  apply andb_prop in H as [H F6];  apply andb_prop in H as [H F5];  apply andb_prop in H as [H F4];
  apply andb_prop in H as [H F3];  apply andb_prop in H as [H F2];  apply andb_prop in H as [H F1];
  apply andb_prop in H as [H S4];  apply andb_prop in H as [H S3];  apply andb_prop in H as [H S2];
  apply andb_prop in H as [H S1];  apply andb_prop in H as [H C4];  apply andb_prop in H as [H C3];
  apply andb_prop in H as [C1 C2].
  apply Z.eqb_eq in S1; apply Z.eqb_eq in S2; apply Z.eqb_eq in S3; apply Z.eqb_eq in S4.
  apply r69_fo_eq_ok in F1; apply r69_fo_eq_ok in F2; apply r69_fo_eq_ok in F3; apply r69_fo_eq_ok in F4;
  apply r69_fo_eq_ok in F5; apply r69_fo_eq_ok in F6; apply r69_fo_eq_ok in F7; apply r69_fo_eq_ok in F8;
  apply r69_fo_eq_ok in F9; apply r69_fo_eq_ok in F10; apply r69_fo_eq_ok in F11; apply r69_fo_eq_ok in F12.
  exists sb, sf, mm, sg; repeat split; assumption.
Qed.

Theorem jrb_full69_has_save_cenvs :
  forall lp, jrb_linked_full lp ->
    cenv_has_save_full (globalenv lp) /\ cenv_has_save_extra (globalenv lp).
Proof.
  intros lp Hfull; pose proof (jrb_full69_LO_save_file lp Hfull) as LO.
  destruct (r69_cenv_of_check _ r69_cenv_full_check)
    as (sb & sf & mm & sg & Esb & Esf & Emm & Esg & U1 & U2 & U3 & U4 & C1 & C2 & C3 & C4 &
        S1 & S2 & S3 & S4 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esb) as Hsb.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esf) as Hsf.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Emm) as Hmm.
  pose proof (linkorder_genv_cenv_extends lp _ _ _ LO Esg) as Hsg.
  split; [exists sb, sf, mm, sg | exists sb, sf, mm]; repeat split; try assumption;
    try (cbn [sizeof]; rewrite ?Hsb, ?Hsf, ?Hmm, ?Hsg; assumption);
    first [ rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C1); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C3); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C4); assumption ].
Qed.

Local Fixpoint r69_nr_tree (t : PTree.t unit) (l : list ident) : bool :=
  match l with
  | nil => true
  | x :: r => match t ! x with Some _ => false | None => r69_nr_tree (PTree.set x tt t) r end
  end.

Local Lemma r69_nr_tree_ok :
  forall l t, r69_nr_tree t l = true -> list_norepet l /\ (forall x, In x l -> t ! x = None).
Proof.
  induction l as [| x r IH]; intros t H; cbn in H; [split; [constructor | intros ? []] |].
  destruct (t ! x) eqn:Ex; [discriminate |].
  destruct (IH _ H) as [Hnr Hnone]; split.
  - constructor; [intro Hin; pose proof (Hnone x Hin) as Hx; rewrite PTree.gss in Hx; discriminate | exact Hnr].
  - intros y [<- | Hy]; [exact Ex | pose proof (Hnone y Hy) as Hy'; destruct (peq y x) as [-> | Hne]; [rewrite PTree.gss in Hy'; discriminate | rewrite PTree.gso in Hy' by exact Hne; exact Hy']].
Qed.

Local Lemma r69_nr_ok : forall l, r69_nr_tree (PTree.empty unit) l = true -> list_norepet l.
Proof. intros l H; exact (proj1 (r69_nr_tree_ok l _ H)). Qed.

Local Lemma r69_mkprogram_defs :
  forall cs defs pubs main H, AST.prog_defs (program_of_program (mkprogram cs defs pubs main H)) = defs.
Proof. intros cs defs pubs main H; unfold mkprogram; destruct (build_composite_env' cs H); reflexivity. Qed.

Local Lemma r69_save_defs_norepet : list_norepet (prog_defs_names save_file.prog).
Proof. unfold prog_defs_names, save_file.prog; rewrite r69_mkprogram_defs; apply r69_nr_ok; vm_cast_no_check (eq_refl true). Qed.

Local Lemma r69_math_defs_norepet : list_norepet (prog_defs_names math_util.prog).
Proof. unfold prog_defs_names, math_util.prog; rewrite r69_mkprogram_defs; apply r69_nr_ok; vm_cast_no_check (eq_refl true). Qed.

Local Lemma r69_sinit_defs_norepet : list_norepet (prog_defs_names sound_init.prog).
Proof. unfold prog_defs_names, sound_init.prog; rewrite r69_mkprogram_defs; apply r69_nr_ok; vm_cast_no_check (eq_refl true). Qed.

Local Lemma r69_aext_defs_norepet : list_norepet (prog_defs_names audio_external.prog).
Proof. unfold prog_defs_names, audio_external.prog; rewrite r69_mkprogram_defs; apply r69_nr_ok; vm_cast_no_check (eq_refl true). Qed.

Local Lemma r69_cprog_defs_eq :
  forall (p : Clight.program), AST.prog_defs (program_of_program p) = Ctypes.prog_defs p.
Proof. destruct p; reflexivity. Qed.

Local Lemma r69_in_prog_internal_fns_ex :
  forall (p : Clight.program) fid fn,
    In (fid, fn) (prog_internal_fns_ex p) ->
    In (fid, Gfun (Internal fn)) (AST.prog_defs (program_of_program p)).
Proof.
  intros p fid fn Hin; unfold prog_internal_fns_ex in Hin; rewrite in_flat_map in Hin.
  destruct Hin as ([id0 gd0] & Hin0 & Hmatch); destruct gd0 as [[f0 | ef0] | gv0]; cbn in Hmatch; try contradiction.
  destruct Hmatch as [E | []]; inv E; rewrite r69_cprog_defs_eq; exact Hin0.
Qed.

Theorem jrb_full69_resolves_save_all40 :
  forall lp fid fn,
    jrb_linked_full lp ->
    In (fid, fn) save_file_all40_fns ->
    resolves_lp lp fid (Internal fn).
Proof.
  intros lp fid fn Hfull Hin; pose proof (jrb_full69_LO_save_file lp Hfull) as LO.
  eapply (r69_lo_resolves_internal save_file.prog lp fid fn LO).
  apply prog_defmap_norepet; [exact r69_save_defs_norepet |].
  apply r69_in_prog_internal_fns_ex; rewrite (proj1 save_file_all40_exact_and_no_ptr_leak); exact Hin.
Qed.

Local Ltac r69_find_in_list :=
  repeat lazymatch goal with
  | |- In (?id, _) ((?id, _) :: _) => left; reflexivity
  | |- In _ (_ :: _) => right
  end.

Theorem jrb_full69_resolves_save_helpers :
  forall lp, jrb_linked_full lp ->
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
  intros lp Hfull.
  pose proof (jrb_full69_LO_save_file lp Hfull) as Lsf.
  pose proof (jrb_full69_LO_math_util lp Hfull) as Lmu.
  pose proof (jrb_full69_LO_sound_init lp Hfull) as Lsi.
  pose proof (jrb_full69_LO_audio_external lp Hfull) as Lae.
  repeat split.
  - eapply r69_lo_resolves_internal; [exact Lmu | apply prog_defmap_norepet; [exact r69_math_defs_norepet | unfold math_util.prog; rewrite r69_mkprogram_defs; change save_file._vec3s_copy with math_util._vec3s_copy; unfold math_util.global_definitions; r69_find_in_list]].
  - eapply r69_lo_resolves_internal; [exact Lmu | apply prog_defmap_norepet; [exact r69_math_defs_norepet | unfold math_util.prog; rewrite r69_mkprogram_defs; change save_file._vec3s_set with math_util._vec3s_set; unfold math_util.global_definitions; r69_find_in_list]].
  - eapply r69_lo_resolves_internal; [exact Lsi | apply prog_defmap_norepet; [exact r69_sinit_defs_norepet | unfold sound_init.prog; rewrite r69_mkprogram_defs; change save_file._set_sound_mode with sound_init._set_sound_mode; unfold sound_init.global_definitions; r69_find_in_list]].
  - eapply r69_lo_resolves_internal; [exact Lae | apply prog_defmap_norepet; [exact r69_aext_defs_norepet | unfold audio_external.prog; rewrite r69_mkprogram_defs; change sound_init._audio_set_sound_mode with audio_external._audio_set_sound_mode; unfold audio_external.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
  - eapply r69_lo_has_sym; [exact Lsf | apply prog_defmap_norepet; [exact r69_save_defs_norepet | unfold save_file.prog; rewrite r69_mkprogram_defs; unfold save_file.global_definitions; r69_find_in_list]].
Qed.

Lemma r69_closed_callee_resolve :
  forall lp fid b fd,
    jrb_linked_full lp ->
    In fid save_file_closed_callees ->
    Genv.find_symbol (globalenv lp) fid = Some b ->
    Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    (exists fn, In (fid, fn) save_file_all40_fns /\ fd = Internal fn) \/
    fd = Internal math_util.f_vec3s_copy \/
    fd = Internal math_util.f_vec3s_set \/
    fd = Internal sound_init.f_set_sound_mode \/
    fd = External (EF_external "bzero" sg_bzero_hw) [tptr tvoid; tuint] tvoid cc_default \/
    fd = External (EF_external "bcopy" sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default \/
    fd = External (EF_external "osEepromLongRead" sg_eeprom_sf)
            [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default \/
    fd = External (EF_external "osEepromLongWrite" sg_eeprom_sf)
            [tptr (Tstruct save_file._OSMesgQueue_s noattr); tuchar; tptr tuchar; tint] tint cc_default.
Proof.
  intros lp fid b fd Hfull Hin Hs Hf.
  assert (Hin_s : In fid save_file_all40_ids \/
                  In fid [save_file._bzero; save_file._bcopy; save_file._osEepromLongRead;
                          save_file._osEepromLongWrite; save_file._set_sound_mode;
                          save_file._vec3s_copy; save_file._vec3s_set])
    by (unfold save_file_closed_callees in Hin; apply in_app_or in Hin; exact Hin).
  destruct Hin_s as [H40 | Hext].
  - apply in_map_iff in H40 as ([id0 fn] & Eid & Hinf); cbn [fst] in Eid; subst id0.
    destruct (jrb_full69_resolves_save_all40 lp fid fn Hfull Hinf) as (b' & Hs' & Hf').
    rewrite Genv.find_funct_find_funct_ptr in Hf'; rewrite Hs in Hs'; inversion Hs'; subst b'; rewrite Hf in Hf'; inv Hf'; left; exists fn; split; [exact Hinf | reflexivity].
  - destruct (jrb_full69_resolves_save_helpers lp Hfull) as ((b1 & S1 & F1) & (b2 & S2 & F2) & (b3 & S3 & F3) & _).
    destruct (jrb_full69_resolves_save_externals lp Hfull) as ((b4 & S4 & F4) & (b5 & S5 & F5) & (b6 & S6 & F6) & (b7 & S7 & F7)).
    rewrite Genv.find_funct_find_funct_ptr in F1, F2, F3; cbn [In] in Hext;
      destruct Hext as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]];
      first [ rewrite Hs in S1; inversion S1; subst b1; rewrite Hf in F1; inv F1; right; left; reflexivity
            | rewrite Hs in S2; inversion S2; subst b2; rewrite Hf in F2; inv F2; right; right; left; reflexivity
            | rewrite Hs in S3; inversion S3; subst b3; rewrite Hf in F3; inv F3; right; right; right; left; reflexivity
            | rewrite Hs in S4; inversion S4; subst b4; rewrite Hf in F4; inv F4; right; right; right; right; left; reflexivity
            | rewrite Hs in S5; inversion S5; subst b5; rewrite Hf in F5; inv F5; right; right; right; right; right; left; reflexivity
            | rewrite Hs in S6; inversion S6; subst b6; rewrite Hf in F6; inv F6; right; right; right; right; right; right; left; reflexivity
            | rewrite Hs in S7; inversion S7; subst b7; rewrite Hf in F7; inv F7; right; right; right; right; right; right; right; reflexivity ].
Qed.

(** `Internal sound_init.f_set_sound_mode` Soundness (0 external calls, `t = E0`,
    leaves `b_save` unchanged, preserves `Mem.valid_block` & `mem_no_blk_ptr b0`). *)
Theorem op_full69_set_sound_mode_preserves_save :
  forall lp b_save vargs m t m' vres,
    jrb_linked_full lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal sound_init.f_set_sound_mode) vargs t m' vres ->
    t = E0 /\ vres = Vundef /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => b = b_save) m m' /\
    (forall b0, mem_no_blk_ptr b0 m -> mem_no_blk_ptr b0 m').
Proof.
  intros lp b_save vargs m t m' vres Hfull Hsv Hfc.
  destruct (jrb_full69_resolves_save_helpers lp Hfull) as (_ & _ & _ & (b_asm & Hs_asm & Hf_asm) & _).
  pose proof (r69_lo_has_sym _ _ _ _ (jrb_full69_LO_audio_external lp Hfull)
                (prog_defmap_norepet _ _ _ r69_aext_defs_norepet
                  (ltac:(unfold audio_external.prog; rewrite r69_mkprogram_defs; unfold audio_external.global_definitions; r69_find_in_list) : In (audio_external._D_80332108, Gvar audio_external.v_D_80332108) (AST.prog_defs (program_of_program audio_external.prog))))) as [b_d Hd].
  pose proof (r69_lo_has_sym _ _ _ _ (jrb_full69_LO_audio_external lp Hfull)
                (prog_defmap_norepet _ _ _ r69_aext_defs_norepet
                  (ltac:(unfold audio_external.prog; rewrite r69_mkprogram_defs; unfold audio_external.global_definitions; r69_find_in_list) : In (audio_external._gSoundMode, Gvar audio_external.v_gSoundMode) (AST.prog_defs (program_of_program audio_external.prog))))) as [b_sm Hsm].
  assert (Hne_d : b_d <> b_save) by (eapply Genv.global_addresses_distinct; [| exact Hd | exact Hsv]; intro E; vm_compute in E; discriminate E).
  assert (Hne_sm : b_sm <> b_save) by (eapply Genv.global_addresses_distinct; [| exact Hsm | exact Hsv]; intro E; vm_compute in E; discriminate E).
  clear Hfull.
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars sound_init.f_set_sound_mode] in Hal; inversion Hal; clear Hal; subst e m1 end.
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr; inversion Hfr; clear Hfr; subst m2 end.
  lazymatch goal with Horv : outcome_result_value _ _ _ _ |- _ =>
    cbn [fn_return sound_init.f_set_sound_mode] in Horv;
    assert (Hvr : vres = Vundef) by (destruct out as [| | | [[]|]]; cbn in Horv; try contradiction; try exact Horv; destruct Horv as [Hbad _]; exfalso; exact (Hbad eq_refl)) end.
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body sound_init.f_set_sound_mode] in Hex; inv Hex end.
  lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
    destruct b; [| inv Hbr; split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [apply Mem.unchanged_on_refl | intros ? Hnb; exact Hnb]]]] ] end.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  lazymatch goal with
  | Hvf : eval_expr _ _ _ _ (Evar sound_init._audio_set_sound_mode _) _,
    Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
    assert (Efd : fd = Internal audio_external.f_audio_set_sound_mode);
    [ inv Hvf; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
        [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |];
      lazymatch goal with Hs' : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs_asm in Hs'; inv Hs' end;
      lazymatch goal with Hd' : deref_loc _ _ _ _ _ _ |- _ => inv Hd'; cbn [access_mode] in *; try discriminate end;
      rewrite Hf_asm in Hff; inv Hff; reflexivity
    | subst fd ] end.
  lazymatch goal with Hfc2 : eval_funcall _ _ _ (Internal audio_external.f_audio_set_sound_mode) _ _ _ _ |- _ => inv Hfc2 end.
  lazymatch goal with Hfe2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe2 end.
  lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars audio_external.f_audio_set_sound_mode] in Hal2; inversion Hal2; clear Hal2; subst end.
  lazymatch goal with Hfr2 : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements map Mem.free_list] in Hfr2; inv Hfr2 end.
  lazymatch goal with Hex2 : exec_stmt _ _ _ _ _ (fn_body audio_external.f_audio_set_sound_mode) _ _ _ _ |- _ =>
    cbn [fn_body audio_external.f_audio_set_sound_mode] in Hex2;
    inv Hex2; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs; inv Ha; contradiction end
              | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with Ha1 : exec_stmt _ _ _ _ _ (Sassign (Evar audio_external._D_80332108 _) _) _ _ _ _,
                      Ha2 : exec_stmt _ _ _ _ _ (Sassign (Evar audio_external._gSoundMode _) _) _ _ _ _ |- _ =>
    inv Ha1; inv Ha2 end.
  assert (Hstore_var : forall id b ty le_x m_a m_b loc ofs bf v,
    Genv.find_symbol (globalenv lp) id = Some b -> b <> b_save -> (ty = tuchar \/ ty = tschar) ->
    eval_lvalue (globalenv lp) empty_env le_x m_a (Evar id ty) loc ofs bf ->
    assign_loc (globalenv lp) ty m_a loc ofs bf v m_b ->
    Mem.nextblock m_b = Mem.nextblock m_a /\
    Mem.unchanged_on (fun bx _ => bx = b_save) m_a m_b /\
    (forall b0, mem_no_blk_ptr b0 m_a -> mem_no_blk_ptr b0 m_b)).
  { clear; intros ix bx0 tx lx ma mb lx0 ox0 bfx0 vx0 Hs Hne Hty Hl Ha.
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
    lazymatch goal with Hs' : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in Hs'; inv Hs' end.
    destruct Hty as [-> | ->]; inv Ha;
      lazymatch goal with Hch : access_mode _ = _ |- _ => cbn [access_mode] in Hch; inv Hch end; unfold Mem.storev in *;
      lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
        split; [eapply Mem.nextblock_store; exact Hst | split; [eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (Hne eq_refl)] |
          intros bx Hnb; apply Mem.store_storebytes in Hst; refine (osr_mem_storebytes_no_blk bx _ _ _ _ _ Hnb _ Hst); intros mv Hmv;
            assert (Hib : forall bs, In mv (inj_bytes bs) -> memval_no_blk bx mv) by (induction bs as [| ? r IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]);
            assert (Hru : forall n, In mv (List.repeat Undef n) -> memval_no_blk bx mv) by (induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]);
            destruct vx0; cbn [encode_val] in Hmv; first [exact (Hib _ Hmv) | exact (Hru _ Hmv)]]] end. }
  lazymatch goal with
  | Hl : eval_lvalue _ _ _ _ (Evar audio_external._D_80332108 _) ?lx ?ox ?bfx,
    Ha : assign_loc _ _ _ ?lx ?ox ?bfx _ _ |- _ =>
    cbn [typeof] in Ha;
    destruct (Hstore_var _ _ _ _ _ _ _ _ _ _ Hd Hne_d (or_introl eq_refl) Hl Ha) as (En1 & Hu1 & Hnb1); clear Hl Ha
  end.
  lazymatch goal with
  | Hl : eval_lvalue _ _ _ _ (Evar audio_external._gSoundMode _) ?lx ?ox ?bfx,
    Ha : assign_loc _ _ _ ?lx ?ox ?bfx _ _ |- _ =>
    cbn [typeof] in Ha;
    destruct (Hstore_var _ _ _ _ _ _ _ _ _ _ Hsm Hne_sm (or_intror eq_refl) Hl Ha) as (En2 & Hu2 & Hnb2); clear Hl Ha
  end.
  split; [reflexivity | split; [first [exact Hvr | reflexivity] | split; [congruence | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros b0 Hnb; exact (Hnb2 b0 (Hnb1 b0 Hnb))]]]].
Qed.
