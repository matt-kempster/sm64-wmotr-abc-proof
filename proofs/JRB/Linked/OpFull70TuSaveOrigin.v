(* ======================================================================= *)
(* OpFull70TuSaveOrigin.v -- Part 1/3 of Full 69-TU `gSaveBuffer` Framing  *)
(* (`#370` item 5): 69-TU `Init_addrof` absence, `Genv.init_mem` block     *)
(* separation (`b_save`, `b_collect`, `b_set_sf`), 68/69 non-save TU       *)
(* exclusivity (`jrb_full69_gsave_fn_in_save_file_40`), and Star-3 origin. *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require mario save_file interaction debug_course.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpLevelScriptAndInitEval OpStar3CallGraphClosure
  OpNonGameplayRenderGeo OpNonGameplayAudio
  OpNonGameplayDebugMisc OpNonGameplayCameraMenu.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. 69-TU Exclusivity & Power-On `Genv.init_mem` Separation              *)
(* ======================================================================= *)

Local Lemma f70_ng37_in_ng38 : forall nm q,
  In (nm, q) jrb_full_ng37_named -> In (nm, q) nongameplay_38_named_tus.
Proof.
  intros nm q Hin.
  assert (Heq : jrb_full_ng37_named =
                filter (fun np => negb (String.eqb (fst np) "envfx_snow"%string)) nongameplay_38_named_tus)
    by reflexivity.
  rewrite Heq in Hin; exact (proj1 (proj1 (filter_In _ _ _) Hin)).
Qed.

Local Lemma f70_full69_in_all70 : forall q,
  In q jrb_full_tus -> exists nm, In (nm, q) all_70_named_tus.
Proof.
  intros q Hin; unfold jrb_full_tus in Hin; apply in_app_or in Hin as [Hc | Hng].
  - assert (Hmap_eq : map snd jrb_core_named_tus = jrb_core_tus) by reflexivity.
    rewrite <- Hmap_eq in Hc.
    apply in_map_iff in Hc as ([nm q0] & Eq0 & Hnm); cbn [snd] in Eq0; subst q0.
    exists nm; unfold all_70_named_tus; apply in_or_app; left; exact Hnm.
  - unfold jrb_full_ng37 in Hng; apply in_map_iff in Hng as ([nm q0] & Eq0 & Hnm); cbn [snd] in Eq0; subst q0.
    exists nm; unfold all_70_named_tus; apply in_or_app; right; exact (f70_ng37_in_ng38 _ _ Hnm).
Qed.

(** Zero-`vm_compute` composition of already-proved `.vo` theorems across all 69 linked TUs! *)
Theorem full69_tus_no_init_addrof_all3 :
  forallb (tu_no_init_addrof save_file._gSaveBuffer) jrb_full_tus = true /\
  forallb (tu_no_init_addrof save_file._save_file_collect_star_or_key) jrb_full_tus = true /\
  forallb (tu_no_init_addrof save_file._save_file_set_star_flags) jrb_full_tus = true.
Proof.
  split; [| split].
  - rewrite forallb_forall; intros q Hin; unfold jrb_full_tus in Hin; apply in_app_or in Hin as [Hc | Hng].
    + pose proof core_32_tus_no_init_addrof_gsave as H32; rewrite forallb_forall in H32; exact (H32 q Hc).
    + unfold jrb_full_ng37 in Hng; apply in_map_iff in Hng as ([nm q0] & Eq0 & Hnm); cbn [snd] in Eq0; subst q0.
      pose proof (f70_ng37_in_ng38 nm q Hnm) as H38; unfold nongameplay_38_named_tus in H38.
      apply in_app_or in H38 as [Hrg | H38]; [| apply in_app_or in H38 as [Hau | H38]; [| apply in_app_or in H38 as [Hdm | Hcm]]].
      * pose proof render_geo_14_tus_no_init_addrof_all4 as H0; rewrite forallb_forall in H0; specialize (H0 (nm, q) Hrg); cbn [snd] in H0; rewrite forallb_forall in H0; exact (H0 save_file._gSaveBuffer (or_introl eq_refl)).
      * apply (in_map snd) in Hau; cbn [snd] in Hau; rewrite (proj2 (proj2 (proj2 tu_counts_exact))) in Hau.
        pose proof (proj1 audio_10_tus_no_init_addrof_all4) as H0; rewrite forallb_forall in H0; exact (H0 q Hau).
      * pose proof debug_misc_9_tus_no_init_addrof_all4 as H0; rewrite forallb_forall in H0; specialize (H0 (nm, q) Hdm); cbn [snd] in H0; rewrite forallb_forall in H0; exact (H0 save_file._gSaveBuffer (or_introl eq_refl)).
      * pose proof camera_menu_5_tus_no_init_addrof_all4 as H0; rewrite forallb_forall in H0; specialize (H0 (nm, q) Hcm); cbn [snd] in H0; rewrite forallb_forall in H0; exact (H0 save_file._gSaveBuffer (or_introl eq_refl)).
  - rewrite forallb_forall; intros q Hin; destruct (f70_full69_in_all70 q Hin) as [nm H70].
    destruct (star3_mutators_zero_indirect_escape_70_tus nm q save_file._gSaveBuffer save_file.f_stub_save_file_1 H70) as [[_ H2] _]; exact H2.
  - rewrite forallb_forall; intros q Hin; destruct (f70_full69_in_all70 q Hin) as [nm H70].
    destruct (star3_mutators_zero_indirect_escape_70_tus nm q save_file._gSaveBuffer save_file.f_stub_save_file_1 H70) as [[H1 _] _]; exact H1.
Qed.

Local Lemma f70_ng38_stmt_no_gsave : forall nm q fid fn,
  In (nm, q) nongameplay_38_named_tus ->
  In (fid, Gfun (Internal fn)) (prog_defs q) ->
  stmt_no_var save_file._gSaveBuffer (fn_body fn) = true.
Proof.
  intros nm q fid fn Hin Hfn.
  unfold nongameplay_38_named_tus in Hin.
  apply in_app_or in Hin as [Hrg | Hin]; [| apply in_app_or in Hin as [Hau | Hin]; [| apply in_app_or in Hin as [Hdm | Hcm]]].
  - eapply render_geo_fn_no_var; [exact Hrg | apply in_flat_map; exists (fid, Gfun (Internal fn)); split; [exact Hfn | left; reflexivity] | left; reflexivity].
  - apply (in_map snd) in Hau; cbn [snd] in Hau; rewrite (proj2 (proj2 (proj2 tu_counts_exact))) in Hau.
    pose proof audio_10_tus_no_gsave as H0; rewrite forallb_forall in H0.
    pose proof (H0 q Hau) as Hq; unfold tu_stmt_no_var in Hq; rewrite forallb_forall in Hq; exact (Hq (fid, Gfun (Internal fn)) Hfn).
  - eapply debug_misc_fn_no_var; [exact Hdm | apply in_flat_map; exists (fid, Gfun (Internal fn)); split; [exact Hfn | left; reflexivity] | left; reflexivity].
  - exact (proj1 (cm_fn_no_var_gsave_gobjpool nm q fid fn Hcm ltac:(apply in_flat_map; exists (fid, Gfun (Internal fn)); split; [exact Hfn | left; reflexivity]))).
Qed.

Local Lemma f70_link_norepet : forall p q pq : Clight.program,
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

Local Lemma f70_link_chain_norepet : forall l p lp,
  l <> nil -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  induction l as [| q r IH]; intros p lp Hne Hlc; [contradiction |].
  cbn [link_chain] in Hlc; destruct (link p q) as [pq|] eqn:El; [| discriminate Hlc].
  destruct r as [| q2 r2]; [cbn [link_chain] in Hlc; inv Hlc; exact (f70_link_norepet _ _ _ El) |].
  exact (IH pq lp (fun E => ltac:(discriminate E)) Hlc).
Qed.

Local Lemma f70_full_fn_origin : forall lp b fn,
  jrb_linked_full lp ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists nm q fid,
    In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) /\
    (prog_defmap q) ! fid = Some (Gfun (Internal fn)) /\
    In (fid, Gfun (Internal fn)) (prog_defs q) /\
    (prog_defmap lp) ! fid = Some (Gfun (Internal fn)).
Proof.
  intros lp b fn Hfull Hff.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin_def].
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (eapply (f70_link_chain_norepet (jrb_core_rest ++ jrb_full_ng37) mario.prog lp); [intro E; unfold jrb_core_rest in E; cbn [app] in E; discriminate E | exact Hfull]).
  pose proof (prog_defmap_norepet (program_of_program lp) id (Gfun (Internal fn)) Hnr Hin_def) as Hdm.
  assert (Horig : exists q, In q jrb_full_tus /\ (prog_defmap q) ! id = Some (Gfun (Internal fn))).
  { destruct (link_chain_internal_origin _ _ _ _ _ Hfull Hdm) as [Hm0 | (q & Hq & Hqdm)].
    - exists mario.prog; split; [left; reflexivity | exact Hm0].
    - exists q; split; [right; exact Hq | exact Hqdm]. }
  destruct Horig as (q & Hq_in & Hq_dm).
  assert (Hmap_eq : map snd (jrb_core_named_tus ++ jrb_full_ng37_named) = jrb_full_tus)
    by (rewrite map_app; reflexivity).
  rewrite <- Hmap_eq in Hq_in; apply in_map_iff in Hq_in as ([nm q0] & Eq0 & Hnm_in); cbn [snd] in Eq0; subst q0.
  exists nm, q, id; repeat split; try assumption; exact (in_prog_defmap (program_of_program q) id Hq_dm).
Qed.

Local Lemma f70_link_clight_no_addrof : forall id0 (p1 p2 p : Clight.program),
  tu_no_init_addrof id0 p1 = true -> tu_no_init_addrof id0 p2 = true ->
  link p1 p2 = Some p -> tu_no_init_addrof id0 p = true.
Proof.
  Local Transparent Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.
  intros id0 p1 p2 p H1 H2 Hlk.
  assert (Hdm : forall q id gd, tu_no_init_addrof id0 q = true -> (prog_defmap q) ! id = Some gd -> globdef_no_init_addrof id0 gd = true)
    by (intros q id gd Htu Hg; apply in_prog_defmap in Hg; unfold tu_no_init_addrof in Htu; rewrite forallb_forall in Htu; exact (Htu (id, gd) Hg)).
  unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk.
  destruct (link (Ctypes.program_of_program p1) (Ctypes.program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|]; [| discriminate].
  destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [env [P _]]; inv Hlk.
  unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
  unfold tu_no_init_addrof; rewrite forallb_forall; intros [id gd] Hin; cbn [prog_defs] in Hin.
  apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity.
  destruct ((prog_defmap p1) ! id) as [g1|] eqn:Eg1, ((prog_defmap p2) ! id) as [g2|] eqn:Eg2;
    cbn [link_prog_merge] in Hin; try discriminate.
  - destruct (Hinv id g1 g2 Eg1 Eg2) as (_ & _ & gd' & Hgd'); rewrite Hgd' in Hin; inv Hin.
    pose proof (Hdm _ _ _ H1 Eg1) as D1; pose proof (Hdm _ _ _ H2 Eg2) as D2.
    destruct g1 as [f1 | v1], g2 as [f2 | v2]; unfold link, Linker_def, link_def in Hgd'; cbn in D1, D2, Hgd'; try discriminate.
    + destruct (link f1 f2); [inv Hgd'; reflexivity | discriminate].
    + unfold link, Linker_vardef, link_vardef in Hgd'; destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
      destruct (link (gvar_init v1) (gvar_init v2)) as [ini|] eqn:Ei; [| discriminate].
      destruct (eqb (gvar_readonly v1) (gvar_readonly v2)), (eqb (gvar_volatile v1) (gvar_volatile v2)); try discriminate.
      inv Hgd'; unfold link, Linker_varinit, link_varinit in Ei.
      destruct (classify_init (gvar_init v1)); try destruct (classify_init (gvar_init v2));
        try match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        try discriminate; inv Ei; assumption.
  - inv Hin; exact (Hdm _ _ _ H1 Eg1).
  - inv Hin; exact (Hdm _ _ _ H2 Eg2).
Qed.
Local Opaque Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.

Local Lemma f70_link_chain_no_addrof : forall id0 l p lp,
  tu_no_init_addrof id0 p = true -> forallb (tu_no_init_addrof id0) l = true ->
  link_chain p l = Some lp -> tu_no_init_addrof id0 lp = true.
Proof.
  intros id0; induction l as [| q r IH]; intros p lp Hp Hl Hc; cbn in Hl, Hc; [inv Hc; exact Hp |].
  apply andb_prop in Hl as [Hq Hr]; destruct (link p q) as [pq|] eqn:Epq; [| discriminate].
  exact (IH pq lp (f70_link_clight_no_addrof id0 p q pq Hp Hq Epq) Hr Hc).
Qed.

Local Lemma f70_init_mem_no_blk_of_no_addrof :
  forall (lp : Clight.program) id0 b0 m_init,
    tu_no_init_addrof id0 lp = true ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Mem.valid_block m_init b0 /\ mem_no_blk_ptr b0 m_init.
Proof.
  intros lp id0 b0 m_init Hna Hsym Hinit.
  split; [exact (Genv.find_symbol_not_fresh (Ctypes.program_of_program lp) id0 Hinit Hsym) |].
  assert (Hdrop : forall m b lo hi p m0, mem_no_blk_ptr b0 m -> Mem.drop_perm m b lo hi p = Some m0 -> mem_no_blk_ptr b0 m0).
  { intros m b lo hi p m0 Hm Hdr b2 o2 n bs mv Hlb Hin.
    destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
    destruct (In_nth_error _ _ Hin) as [k Hk]; pose proof (nth_error_Some bs k) as Hkl; assert (Hklt : (k < length bs)%nat) by (apply Hkl; congruence).
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
    replace n with (Z.of_nat k + (1 + (n - Z.of_nat k - 1))) in Hlb by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (bA & bB & HA & HB & Eab).
    destruct (Mem.loadbytes_split _ _ _ _ _ _ HB ltac:(lia) ltac:(lia)) as (bM & bR & HM & _ & Emr).
    pose proof (Mem.loadbytes_length _ _ _ _ _ HA) as HlA; pose proof (Mem.loadbytes_length _ _ _ _ _ HM) as HlM.
    subst; rewrite nth_error_app2 in Hk by lia; replace (k - length bA)%nat with 0%nat in Hk by lia.
    destruct bM as [| m1 [|]]; cbn in *; try lia; inv Hk.
    set (o := o2 + Z.of_nat k) in *; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ HM o ltac:(lia)) as Hp.
    assert (Hcond : b2 <> b \/ o + 1 <= lo \/ hi <= o \/ perm_order p Readable).
    { destruct (peq b2 b) as [-> | Hne]; [| left; exact Hne].
      destruct (Z_le_gt_dec (o + 1) lo) as [H1 | H1]; [right; left; exact H1 |].
      destruct (Z_le_gt_dec hi o) as [H2 | H2]; [right; right; left; exact H2 |].
      right; right; right; exact (Mem.perm_drop_2 _ _ _ _ _ _ Hdr o Cur Readable ltac:(lia) Hp). }
    rewrite (Mem.loadbytes_drop _ _ _ _ _ _ Hdr b2 o 1 Hcond) in HM; exact (Hm _ _ _ _ _ HM (or_introl eq_refl)). }
  assert (Hsz : forall m b p n m0, mem_no_blk_ptr b0 m -> store_zeros m b p n = Some m0 -> mem_no_blk_ptr b0 m0).
  { intros m b p n; pattern m, b, p, n, (store_zeros m b p n); apply store_zeros_ind; clear m b p n;
      [intros m b p n _ _ m0 Hm E; inv E; exact Hm
      | intros m b p n _ _ m' Hst IH m0 Hm E; exact (IH m0 (osr_mem_store_no_blk b0 Mint8unsigned m b p Vzero m' Hm I Hst) E)
      | intros; discriminate]. }
  set (ge := genv_genv (globalenv lp)) in *.
  assert (Hsidl : forall idl m b p m0, forallb (init_data_no_addrof id0) idl = true ->
            mem_no_blk_ptr b0 m -> Genv.store_init_data_list ge m b p idl = Some m0 -> mem_no_blk_ptr b0 m0).
  { induction idl as [| d r IH]; intros m b p m0 Hall Hm Hst; cbn [forallb Genv.store_init_data_list] in Hall, Hst; [inv Hst; exact Hm |].
    apply andb_prop in Hall as [Hd Hr]; destruct (Genv.store_init_data ge m b p d) as [m1|] eqn:E1; [| discriminate].
    apply (IH m1 b (p + init_data_size d) m0 Hr); [| exact Hst].
    destruct d; cbn [init_data_no_addrof Genv.store_init_data] in Hd, E1; try (eapply osr_mem_store_no_blk; [exact Hm | | exact E1]; exact I); [inv E1; exact Hm |].
    destruct (Genv.find_symbol ge i) as [b'|] eqn:Eb'; [| discriminate].
    apply negb_true_iff, Pos.eqb_neq in Hd.
    exact (osr_mem_store_no_blk b0 Mptr m b p (Vptr b' i0) m1 Hm (Genv.global_addresses_distinct ge Hd Eb' Hsym) E1). }
  assert (Hagl : forall gl m m0, forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) gl = true ->
            mem_no_blk_ptr b0 m -> Genv.alloc_globals ge m gl = Some m0 -> mem_no_blk_ptr b0 m0).
  { induction gl as [| [id gd] r IH]; intros m m0 Hall Hm Hal; cbn [forallb Genv.alloc_globals] in Hall, Hal; [inv Hal; exact Hm |].
    apply andb_prop in Hall as [Hgd Hr]; destruct (Genv.alloc_global ge m (id, gd)) as [m1|] eqn:Eg; [| discriminate].
    apply (IH m1 m0 Hr); [| exact Hal]; unfold Genv.alloc_global in Eg; destruct gd as [f | v].
    - destruct (Mem.alloc m 0 1) as [ma ba] eqn:Ea; exact (Hdrop _ _ _ _ _ _ (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Ea) Eg).
    - destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [ma ba] eqn:Ea.
      destruct (store_zeros ma ba 0 (init_data_list_size (gvar_init v))) as [mz|] eqn:Ez; [| discriminate].
      destruct (Genv.store_init_data_list ge mz ba 0 (gvar_init v)) as [mi|] eqn:Ei; [| discriminate].
      exact (Hdrop _ _ _ _ _ _ (Hsidl _ _ _ _ _ Hgd (Hsz _ _ _ _ _ (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Ea) Ez) Ei) Eg). }
  eapply Hagl; [exact Hna | | exact Hinit].
  intros b o n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
    | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))].
Qed.

(** **69-TU POWER-ON `Genv.init_mem` SEPARATION (`op_init_mem_full69_save_and_star3_fn_sep`)**:
    In ANY 69-TU CompCert-linked program `jrb_linked_full lp`, power-on `m_init`
    contains ZERO pointers to `b_save`, `b_collect`, or `b_set_sf`! *)
Theorem op_init_mem_full69_save_and_star3_fn_sep :
  forall lp b_save b_collect b_set_sf m_init,
    jrb_linked_full lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_collect ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_set_sf ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    (Mem.valid_block m_init b_save /\ mem_no_blk_ptr b_save m_init) /\
    (Mem.valid_block m_init b_collect /\ mem_no_blk_ptr b_collect m_init) /\
    (Mem.valid_block m_init b_set_sf /\ mem_no_blk_ptr b_set_sf m_init).
Proof.
  intros lp b_save b_collect b_set_sf m_init Hfull Hsv Hcol Hssf Hinit.
  destruct full69_tus_no_init_addrof_all3 as (H1 & H2 & H3).
  change jrb_full_tus with (mario.prog :: (jrb_core_rest ++ jrb_full_ng37)) in H1, H2, H3.
  cbn [forallb] in H1, H2, H3.
  apply andb_prop in H1 as [H1m H1r]; apply andb_prop in H2 as [H2m H2r]; apply andb_prop in H3 as [H3m H3r].
  split; [| split];
    [ exact (f70_init_mem_no_blk_of_no_addrof lp _ b_save m_init (f70_link_chain_no_addrof _ _ _ lp H1m H1r Hfull) Hsv Hinit)
    | exact (f70_init_mem_no_blk_of_no_addrof lp _ b_collect m_init (f70_link_chain_no_addrof _ _ _ lp H2m H2r Hfull) Hcol Hinit)
    | exact (f70_init_mem_no_blk_of_no_addrof lp _ b_set_sf m_init (f70_link_chain_no_addrof _ _ _ lp H3m H3r Hfull) Hssf Hinit) ].
Qed.

(** **69-TU `_gSaveBuffer` EXCLUSIVITY (`jrb_full69_gsave_fn_in_save_file_40`)**:
    Across ALL 69 linked TUs (32 core + 37 non-gameplay), EVERY internal function
    referencing `_gSaveBuffer` is strictly one of the 40 functions in `save_file_all40_fns`! *)
Theorem jrb_full69_gsave_fn_in_save_file_40 :
  forall lp b fn,
    jrb_linked_full lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
    exists fid, In (fid, fn) save_file_all40_fns.
Proof.
  intros lp b fn Hfull Hff Href.
  destruct (f70_full_fn_origin lp b fn Hfull Hff) as (nm & q & id & Hin_all & Hq_dm & Hq_in & _).
  apply in_app_or in Hin_all as [Hcore_in | Hng_in].
  - destruct (String.eqb nm "save_file"%string) eqn:Esv.
    + apply String.eqb_eq in Esv; subst nm.
      assert (Hq_sf : q = save_file.prog).
      { clear -Hcore_in; unfold jrb_core_named_tus in Hcore_in; cbn [In] in Hcore_in;
          repeat (destruct Hcore_in as [E | Hcore_in];
                  [ apply pair_equal_spec in E as [Es Eq]; first [discriminate Es | exact (eq_sym Eq)] |]);
          contradiction. }
      subst q; exists id; rewrite <- (proj1 save_file_all40_exact_and_no_ptr_leak).
      unfold prog_internal_fns_ex; apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hq_in | left; reflexivity].
    + exfalso; pose proof (proj2 (proj2 core_31_non_save_tus_stmt_no_gsave_b)) as H31.
      rewrite forallb_forall in H31.
      assert (Hin31 : In (nm, q) core_31_non_save_tus)
        by (unfold core_31_non_save_tus; apply filter_In; split; [exact Hcore_in | cbn [fst]; rewrite Esv; reflexivity]).
      specialize (H31 (nm, q) Hin31); cbn [snd] in H31; rewrite forallb_forall in H31.
      assert (Hin_ex : In (id, fn) (prog_internal_fns_ex q))
        by (unfold prog_internal_fns_ex; apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hq_in | left; reflexivity]).
      specialize (H31 (id, fn) Hin_ex); cbn [snd] in H31; congruence.
  - exfalso; pose proof (f70_ng38_stmt_no_gsave nm q id fn (f70_ng37_in_ng38 nm q Hng_in) Hq_in); congruence.
Qed.

(* ======================================================================= *)
(* 2. Operational `ClightBigstep` 69-TU Star-3 Call-Graph Collapse         *)
(* ======================================================================= *)

Theorem jrb_full69_star3_fn_origin_and_no_escape :
  forall lp b fn,
    jrb_linked_full lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_fn_escape save_file._save_file_set_star_flags (fn_body fn) = true /\
    stmt_no_fn_escape save_file._save_file_collect_star_or_key (fn_body fn) = true /\
    (stmt_calls_id save_file._save_file_set_star_flags (fn_body fn) = true ->
       fn = save_file.f_save_file_collect_star_or_key) /\
    (stmt_calls_id save_file._save_file_collect_star_or_key (fn_body fn) = true ->
       fn = interaction.f_interact_star_or_key).
Proof.
  intros lp b fn Hfull Hff.
  destruct (f70_full_fn_origin lp b fn Hfull Hff) as (nm & q & id & Hin_all & Hq_dm & Hq_in & Hlp_dm).
  assert (Hin70 : In (nm, q) all_70_named_tus).
  { unfold all_70_named_tus; apply in_or_app.
    apply in_app_or in Hin_all as [Hc | Hng]; [left; exact Hc | right; exact (f70_ng37_in_ng38 _ _ Hng)]. }
  destruct (star3_mutators_zero_indirect_escape_70_tus nm q id fn Hin70) as [_ Hf_ne].
  destruct (Hf_ne Hq_in) as [Hne1 Hne2].
  destruct star3_direct_caller_unique_70_tus as [Hu1 Hu2].
  split; [exact Hne1 | split; [exact Hne2 | split]].
  - intro Hc; destruct (Hu1 nm q id fn Hin70 Hq_in Hc) as [-> ->].
    pose proof (jrb_full_LO_core_member lp save_file.prog Hfull
                  ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) as [Hlo _].
    assert (Hsf : (prog_defmap save_file.prog) ! save_file._save_file_collect_star_or_key = Some (Gfun (Internal save_file.f_save_file_collect_star_or_key)))
      by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hsf) as (gd & Hgd & Hlg); rewrite Hlp_dm in Hgd; inv Hgd; inv Hlg;
      lazymatch goal with Hl : linkorder (Internal _) (Internal _) |- _ => inv Hl; reflexivity end.
  - intro Hc; destruct (Hu2 nm q id fn Hin70 Hq_in Hc) as [-> ->].
    pose proof (jrb_full_LO_core_member lp interaction.prog Hfull
                  ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) as [Hlo _].
    assert (Hin_i : (prog_defmap interaction.prog) ! interaction._interact_star_or_key = Some (Gfun (Internal interaction.f_interact_star_or_key)))
      by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hin_i) as (gd & Hgd & Hlg); rewrite Hlp_dm in Hgd; inv Hgd; inv Hlg;
      lazymatch goal with Hl : linkorder (Internal _) (Internal _) |- _ => inv Hl; reflexivity end.
Qed.
