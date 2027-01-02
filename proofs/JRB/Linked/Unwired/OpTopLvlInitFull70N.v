(* OpTopLvlInitFull70N.v -- Batch discharge of 70M/70M2 callees (`Hsfr`, `Hbgm`) *)
(* and top-level `update_level` / `lvl_init_or_update` dispatch composition.      *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera
  level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpSaveChainAndFraming OpOutsideSaveCore OpSaveFileRestA OpSaveFileMenu70 OpFull70TuCallCollapse OpTopFull70Engine OpTopSave40NoBlk70 OpTopSave40Eep70C OpTopSaveCollapse70B OpTopScriptFull70A OpTopScriptFull70K OpTopScriptFull70L OpTopLvlInitUpdateStep OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpTopLvlInitFull70L OpTopLvlInitFull70L2 OpTopLvlInitFull70L3 OpTopLvlInitFull70M OpTopLvlInitFull70M2 OpUnified0xAInvariant OpTopActionClosureRawA.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 ids_to_ptree level_update.prog area.prog
  audio_external.prog sound_init.prog ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module SI := sound_init. Module SF := save_file.

(* 1. Parameterized `pt_prot` Closed-Call-Graph Engine (reusing 70K checkers) *)
Definition n70_tu_audit (pt_prot pt_f pt_ext pt_c : PTree.t unit) : bool :=
  forallb (fun q => forallb (fun p => match snd p with
    | Gfun (Internal f) => negb (k70_mem pt_ext (fst p)) &&
        (if k70_mem pt_f (fst p) then k70_fn_ro pt_prot pt_c false f else true)
    | _ => true end) (prog_defs q)) jrb_full_tus.

Definition n70_lu_prot_ns : list ident := remove peq SF._gSaveBuffer lu_protected_syms.
Definition n70_pt_lu : PTree.t unit := ids_to_ptree lu_protected_syms.
Definition n70_pt_lu_ns : PTree.t unit := ids_to_ptree n70_lu_prot_ns.
Definition n70_bgm_ext_names : list string :=
  ["osAiSetFrequency"; "osCreateMesgQueue"; "osInvalDCache"; "osPiStartDma"; "osRecvMesg"; "osWritebackDCacheAll"]%string.
Definition n70_bgm_ext_ids : list ident := map k70_id n70_bgm_ext_names.
Definition n70_bgm_ids : list ident := map k70_id
  ["alloc_bank_or_seq"; "audio_dma_copy_async"; "audio_dma_copy_immediate"; "audio_dma_partial_copy_async";
   "audio_list_push_back"; "audio_list_push_front"; "audio_list_remove"; "audio_reset_session";
   "bank_load_async"; "bank_load_immediate"; "begin_background_music_fade"; "decrease_reverb_gain";
   "disable_all_sequence_players"; "discard_bank"; "discard_sequence"; "func_8031D690";
   "get_bank_or_seq"; "get_missing_bank"; "init_note_free_list"; "init_note_list"; "init_note_lists";
   "init_sample_dma_buffers"; "init_sequence_player"; "load_banks_immediate"; "load_sequence";
   "load_sequence_internal"; "note_disable"; "note_init_all"; "note_pool_clear"; "note_set_vel_pan_reverb";
   "patch_audio_bank"; "persistent_pool_clear"; "persistent_pools_init"; "play_music"; "preload_sequence";
   "reset_bank_and_seq_load_status"; "seq_and_bank_pool_init"; "seq_channel_layer_decay_release_internal";
   "seq_channel_layer_disable"; "seq_channel_layer_free"; "seq_channel_layer_note_decay"; "seq_player_fade_out";
   "seq_player_fade_to_normal_volume"; "seq_player_fade_to_target_volume"; "seq_player_fade_to_zero_volume";
   "seq_player_play_sequence"; "sequence_channel_disable"; "sequence_dma_async"; "sequence_dma_immediate";
   "sequence_player_disable"; "sequence_player_disable_channels"; "session_pools_init"; "set_background_music";
   "soundAlloc"; "sound_alloc_pool_init"; "sound_banks_enable"; "sound_init"; "sound_reset";
   "stop_background_music"; "temporary_pool_clear"; "temporary_pools_init"; "wait_for_audio_frames"]%string.
Definition n70_pt_bgm : PTree.t unit := ids_to_ptree n70_bgm_ids.
Definition n70_pt_bgm_ext : PTree.t unit := ids_to_ptree n70_bgm_ext_ids.
Definition n70_pt_bgm_c : PTree.t unit := ids_to_ptree (n70_bgm_ids ++ n70_bgm_ext_ids).
Definition n70_pt_sfr : PTree.t unit := ids_to_ptree [SF._save_file_reload].
Definition n70_pt_sfr_ext : PTree.t unit := ids_to_ptree [SF._bcopy].
Definition n70_pt_sfr_c : PTree.t unit := ids_to_ptree [SF._save_file_reload; SF._bcopy].

Theorem n70_static_audits :
  n70_tu_audit n70_pt_lu n70_pt_bgm n70_pt_bgm_ext n70_pt_bgm_c = true /\
  n70_tu_audit n70_pt_lu_ns n70_pt_sfr n70_pt_sfr_ext n70_pt_sfr_c = true /\
  forallb (fun s => existsb (String.eqb s) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    ("bcopy"%string :: n70_bgm_ext_names) = true /\
  (prog_defmap SI.prog) ! SI._set_background_music = Some (Gfun (Internal SI.f_set_background_music)) /\
  (prog_defmap SF.prog) ! SF._save_file_reload = Some (Gfun (Internal SF.f_save_file_reload)).
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

Local Lemma n70_in_pt : forall l x, In x l -> (ids_to_ptree l) ! x = Some tt.
Proof. intros l x H; destruct ((ids_to_ptree l) ! x) as [[]|] eqn:E; [reflexivity | exfalso; exact (ids_to_ptree_in _ _ E H)]. Qed.
Local Lemma n70_pt_in : forall l x, (ids_to_ptree l) ! x = Some tt -> In x l.
Proof.
  Local Transparent ids_to_ptree.
  intros l x H; destruct (in_dec peq x l) as [Hy | Hn]; [exact Hy | exfalso];
  assert (Haux : forall l0 t, t ! x = None -> ~ In x l0 -> (fold_left (fun acc y => PTree.set y tt acc) l0 t) ! x = None)
    by (induction l0 as [| a r IH]; intros t0 Ht0 Hni; cbn; [exact Ht0 | apply IH; [rewrite PTree.gso by (intro E; apply Hni; left; symmetry; exact E); exact Ht0 | intro Hr; apply Hni; right; exact Hr]]);
  unfold ids_to_ptree in H; rewrite (Haux l (PTree.empty unit) (PTree.gempty _ x) Hn) in H; discriminate.
Qed.
Local Opaque ids_to_ptree.

Local Lemma n70_sym_fn_origin : forall lp id b fn,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id = Some b ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q).
Proof.
  intros lp id b fn H70 Hs Hf.
  pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn)))
    (ex_intro _ b (conj Hs (proj1 (Genv.find_funct_ptr_iff (globalenv lp) b (Internal fn)) Hf)))) as Hdm.
  destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)];
    [exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm)] |].
  apply in_app_or in Hq as [Hc | Ht];
    [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)] |].
  apply in_app_or in Ht as [Hng | [<- | []]];
    [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)] |].
  assert (Hno : forallb (fun p => match snd p with Gfun (Internal _) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_cast_no_check (eq_refl true)).
  pose proof (proj1 (forallb_forall _ _) Hno (id, Gfun (Internal fn)) (in_prog_defmap _ _ Hqdm)) as Hbad; discriminate Hbad.
Qed.

Local Lemma n70_eval_ro_sound : forall (ge : genv) pt id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> pt ! id0 = Some tt ->
  env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> k70_expr_ro pt a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> k70_lval_no pt a = true -> loc <> b0).
Proof.
  intros ge pt id0 b0 e le m Hsym Hpt He Hle Hm.
  assert (Hu : forall op v1 t1 v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv).
  assert (Hb : forall op v1 t1 v2 t2 v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v2 t2 v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2).
  apply (eval_expr_lvalue_ind ge e le m (fun a v => k70_expr_ro pt a = true -> val_no_blk b0 v) (fun a loc ofs bf => k70_lval_no pt a = true -> loc <> b0));
    intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1); try (eapply Hu; [apply H0; exact H2 | exact H1]);
    try (apply andb_prop in H4 as [A B]; eapply Hb; [apply H0; exact A | apply H2; exact B | exact H3]);
    try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption);
    try (match goal with IH : _ -> ?x <> b0, Hx : k70_expr_ro _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate.
  - inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end);
    (destruct a; try (inv H; fail); cbn [k70_expr_ro k70_lval_no typeof] in *;
     [ destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | inv H; [exact (He _ _ _ ltac:(eassumption)) | destruct (peq i id0) as [-> | Hne]; [unfold k70_mem in H2; rewrite Hpt in H2; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]]]]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)] ]).
  - destruct (peq id id0) as [-> | Hne]; [unfold k70_mem in H1; rewrite Hpt in H1; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]].
Qed.

Theorem n70_closed_preserves_prot :
  forall lp b_save bm b_pool id0 b0 pt_prot pt_f pt_ext pt_c,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    pt_prot ! id0 = Some tt -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    n70_tu_audit pt_prot pt_f pt_ext pt_c = true ->
    (forall id, pt_c ! id = Some tt -> pt_f ! id = Some tt \/ pt_ext ! id = Some tt) ->
    forall id_r f_r m vargs t m' vres,
      pt_f ! id_r = Some tt -> (exists q, In q jrb_full_tus /\ In (id_r, Gfun (Internal f_r)) (prog_defs q)) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal f_r) vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 pt_prot pt_f pt_ext pt_c H70 Habi Hpt0 Hsym Haud Hcsub.
  set (ge := globalenv lp) in *; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hau : forall ty m loc ofs bf v m', loc <> b0 -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m')
    by (intros ty m loc ofs bf v m' Hne Ha; inv Ha;
        [cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | lazymatch goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]]).
  assert (Hal_u : forall l e0 m0 e1 m1, Mem.valid_block m0 b0 -> alloc_variables ge e0 m0 l e1 m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (intros l e0 m0 e1 m1 Hv Ha; induction Ha; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | exact (IHHa (Mem.valid_block_alloc _ _ _ _ _ H _ Hv))]]).
  assert (Hfr_u : forall l m0 m1, (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m0 l = Some m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (induction l as [| [[b lo] hi] r IH]; intros m0 m1 Hbl Hf; cbn in Hf; [inv Hf; apply Mem.unchanged_on_refl | destruct (Mem.free m0 b lo hi) as [m'|] eqn:Ef; [| discriminate]; eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ E; subst; exact (Hbl _ _ _ (or_introl eq_refl) eq_refl)] | exact (IH _ _ (fun b' lo' hi' Hin => Hbl b' lo' hi' (or_intror Hin)) Hf)]]).
  assert (Haud_fn : forall id f, pt_f ! id = Some tt -> (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
    k70_fn_ro pt_prot pt_c false f = true /\ stmt_no_bi_ext (fn_body f) = true)
    by (intros id f Hmf (q & Hq & Hf); split;
        [pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [_ Hx]; unfold k70_mem in Hx; rewrite Hmf in Hx; exact Hx
        | exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hnobe q Hq) f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hf | left; reflexivity]))]).
  assert (Hno_ext : forall id f, pt_ext ! id = Some tt -> ~ (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)))
    by (intros id f Hme (q & Hq & Hf); pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [Hne _]; unfold k70_mem in Hne; rewrite Hme in Hne; discriminate).
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
            eval_exprlist ge e le m al tys va -> Forall (fun x => k70_expr_ro pt_prot x = true) al -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? A B]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (n70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hfa_ok : forall al, forallb (k70_expr_ro pt_prot) al = true -> Forall (fun x => k70_expr_ro pt_prot x = true) al)
    by (intros al H; apply Forall_forall; intros x Hx; exact (proj1 (forallb_forall _ _) H x Hx)).
  set (P_st := fun e le m s (_ : trace) le' m' out =>
    stmt_no_bi_ext s = true -> k70_stmt_ro pt_prot pt_c false s = true -> (forall id, pt_c ! id = Some tt -> e ! id = None) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  set (P_fc := fun m fd va (_ : trace) m' vr =>
    ((exists id f, fd = Internal f /\ pt_f ! id = Some tt /\ exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) \/
     (exists ef ta tr cc, fd = External ef ta tr cc /\ exists bf, Genv.find_funct_ptr ge bf = Some fd)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha _ Hok _ Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (n70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex H2) Hca) Ha) as [Hv' Hm'];
      exact (conj Hv' (conj Hm' (conj Hle (conj I (Hau _ _ _ _ _ _ _ (proj2 (n70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ _ _ Hl H1) Ha))))).
    - intros e le m id a v Hex _ Hok _ Hvb Hm He Hle; pose proof (proj1 (n70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) as Hv;
      refine (conj Hvb (conj Hm (conj _ (conj I (Mem.unchanged_on_refl _ _))))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va fd t m' vr _ He Hal Hff _ Hfc IH _ Hok Hno_sh Hvb Hm Hev Hle.
      cbn [k70_stmt_ro] in Hok; destruct a; try (exact (False_ind _ (Bool.diff_false_true (eq_trans (eq_refl false) Hok)))); destruct t0; try (exact (False_ind _ (Bool.diff_false_true (eq_trans (eq_refl false) Hok)))).
      apply andb_prop in Hok as [Hm_c Hfa]; unfold k70_mem in Hm_c; destruct (pt_c ! i) as [[]|] eqn:Emc; [| discriminate].
      inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite (Hno_sh i Emc) in *; discriminate |] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; try discriminate Ha end end;
      try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn [Genv.find_funct] in Hff; discriminate Hff end);
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
      assert (Hres : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
      { destruct fd as [fi | ef ta0 tr0 cc0];
          [ destruct (Hcsub i Emc) as [Hfi | Hei];
            [exact (IH (or_introl (ex_intro _ i (ex_intro _ fi (conj eq_refl (conj Hfi (n70_sym_fn_origin lp i _ fi H70 ltac:(eassumption) Hff)))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa)))
            | exfalso; exact (Hno_ext i fi Hei (n70_sym_fn_origin lp i _ fi H70 ltac:(eassumption) Hff))]
          | exact (IH (or_intror (ex_intro _ ef (ex_intro _ ta0 (ex_intro _ tr0 (ex_intro _ cc0 (conj eq_refl (ex_intro _ _ Hff))))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa))) ]. }
      destruct Hres as (Hv' & Hm' & Hvr & Hu); refine (conj Hv' (conj Hm' (conj _ (conj I Hu))));
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vr Hal Hec Hnb Hok _ Hvb Hm Hev Hle;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hok))) as (Hv' & Hm' & Hvr & Hu);
      refine (conj Hv' (conj Hm' (conj _ (conj I Hu)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 N2 O2 Hns Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH _ Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; exact (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IH N1 O1 Hns Hvb Hm He Hle) | exact (IH N2 O2 Hns Hvb Hm He Hle)].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex _ Hok _ Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (n70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) (Mem.unchanged_on_refl _ _))))).
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; destruct (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hst; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 _ _ IH2 Hst Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 N2 O2 Hns Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hst; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 _ _ IH2 _ IH3 Hnb Hok Hns Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
      destruct (IH1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 N2 O2 Hns Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 Hnb Hok Hns Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m a t v n sl l1 m1 out _ _ _ IH Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hok as [_ Hok];
      assert (Hsel : forall (sk : statement -> bool) (lk : labeled_statements -> bool), (forall l, lk l = true -> sk (seq_of_labeled_statement l) = true) ->
        (forall l, lk l = true -> lk (select_switch_default l) = true /\ match select_switch_case n l with Some l' => lk l' = true | None => True end) -> lk sl = true -> sk (seq_of_labeled_statement (select_switch n sl)) = true)
        by (intros sk lk Hsq Hc Hl; apply Hsq; unfold select_switch; destruct (Hc sl Hl); destruct (select_switch_case n sl); assumption);
      assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := ls_no_bi_ext); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hnb]);
      assert (Hok' : k70_stmt_ro pt_prot pt_c false (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := k70_ls_ro pt_prot pt_c false); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hok]);
      destruct (IH Hnb' Hok' Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m f va t e l1 l2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [(id & fi & Efi & Hmf & Hq) | (? & ? & ? & ? & E & _)] Hvb Hm Hfa; [| discriminate E]; inv Efi;
      destruct (Haud_fn id fi Hmf Hq) as [Hfo Hnb]; unfold k70_fn_ro in Hfo; apply andb_prop in Hfo as [Hnv Hsb];
      inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars fi) e m1, Hbp : bind_parameter_temps _ _ _ = Some l1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars fi) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        assert (Hns : forall x, pt_c ! x = Some tt -> e ! x = None)
          by (assert (Hav : forall l e0 m0 e1 m1', alloc_variables ge e0 m0 l e1 m1' -> forall x, e0 ! x = None -> forallb (fun p => negb (k70_mem pt_c (fst p))) l = true -> pt_c ! x = Some tt -> e1 ! x = None)
                by (induction 1; intros x Hx Hf' Hm'; [exact Hx | cbn in Hf'; apply andb_prop in Hf' as [A B]; apply IHalloc_variables; [destruct (peq x id1) as [-> | Hn]; [unfold k70_mem in A; rewrite Hm' in A; discriminate | rewrite PTree.gso by exact Hn; exact Hx] | exact B | exact Hm']]);
              intros x Hx; exact (Hav _ _ _ _ _ Hal x (PTree.gempty _ x) Hnv Hx));
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps fi)) Hfa Hbp) as Hle1;
        destruct (IH Hnb Hsb Hns Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ (Hal_u _ _ _ _ _ Hvb Hal) (Mem.unchanged_on_trans _ _ _ _ Hu2 (Hfr_u _ _ _ Hbl Hfr))))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast] | destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I] end.
    - intros m ef ta tr cc va t vr m' Hec [(? & ? & E & _) | (_ & _ & _ & _ & _ & bf & Hff)] Hvb Hm Hfa; [discriminate E |];
      exact (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros id_r f_r m va t m' vr Hmf Hq Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (or_introl (ex_intro _ id_r (ex_intro _ f_r (conj eq_refl (conj Hmf Hq))))) Hvb Hm Hfa).
Qed.

(* 2. Exact `Hsfr` Discharge (`SF.f_save_file_reload`, ZERO extra hyps!) *)
Local Lemma n70_unch_ns_full : forall lp (f : LvlUpdFullBlocks) m m',
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  Mem.unchanged_on (fun b _ => b <> fb_save f /\ lu_fb_W f b 0) m m' ->
  Mem.valid_block m' (fb_save f) -> spec_all4_jrb_star3_bit0 (fb_save f) m' ->
  (Mem.valid_block m' (lb_dbgtxt (fb_lg f)) /\ Mem.valid_block m' (lb_dbgsel (fb_lg f)) /\
   Mem.valid_block m' (lb_cred (fb_lg f)) /\ Mem.valid_block m' (lb_demo (fb_lg f))) ->
  (spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m' /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m' /\
   spec_mem_no_blk (lb_cred (fb_lg f)) m' /\ spec_mem_no_blk (lb_demo (fb_lg f)) m') ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  LvlUpdFullInv f m -> LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m m' Hm Hu Hvs' Hs' Hvb4 Hnb4 Hv [He Hb Ha _].
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  Local Ltac ns_ne S1 S2 := eapply Genv.global_addresses_distinct; [| exact S1 | exact S2]; vm_compute; discriminate.
  assert (Hld : forall ch b o v, b <> fb_save f -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hns Hw Hl; eapply Mem.load_unchanged_on; [exact Hu | intros; exact (conj Hns Hw) | exact Hl]).
  assert (Hrev : forall ch b o v, b <> fb_save f -> lu_fb_W f b 0 -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v).
  { intros ch b o v Hns Hw Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
    destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
      [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hns Hw) (Hv b 0 Hw)) (Hp x Hx)) | exact Hal]
      | rewrite (Hld _ _ _ _ Hns Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  assert (Hvb' : forall b o, lu_fb_W f b o -> Mem.valid_block m' b)
    by (intros b o Hw; destruct (peq b (fb_save f)) as [-> | Hn]; [exact Hvs' | exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (Mem.unchanged_on_nextblock _ _ _ Hu))]).
  split; [constructor; [| | | exact Hs'] | exact Hvb'].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 _ _]; constructor;
      [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(ns_ne Sm Ssv) ltac:(h_in_prot) L) P)
      | exact (Hld _ _ _ _ ltac:(ns_ne Sdm Ssv) ltac:(h_in_prot) I2) | exact (Hld _ _ _ _ ltac:(ns_ne Sdt Ssv) ltac:(h_in_prot) I3)
      | exact (Hld _ _ _ _ ltac:(ns_ne Sds Ssv) ltac:(h_in_prot) I4) | exact (Hld _ _ _ _ ltac:(ns_ne Scr Ssv) ltac:(h_in_prot) I5)
      | destruct I6 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(ns_ne Sdw Ssv) ltac:(h_in_prot) L) P)
      | destruct I7 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(ns_ne Stu Ssv) ltac:(h_in_prot) L) P)
      | destruct I8 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(ns_ne Stt Ssv) ltac:(h_in_prot) L)
      | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(ns_ne Sca Ssv) ltac:(h_in_prot) L) P)
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; exact (conj (Hld _ _ _ _ ltac:(ns_ne Swd Ssv) ltac:(h_in_prot) L0) (conj (Hld _ _ _ _ ltac:(ns_ne Swd Ssv) ltac:(h_in_prot) L1) (conj (Hld _ _ _ _ ltac:(ns_ne Swd Ssv) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(ns_ne Swd Ssv) ltac:(h_in_prot) L3) P))))
      | destruct I11 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(ns_ne Ssp Ssv) ltac:(h_in_prot) L)
      | destruct I12 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(ns_ne Smn Ssv) ltac:(h_in_prot) L)
      | exact Hvb4 | exact Hnb4].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ ltac:(ns_ne Ssf Ssv) ltac:(h_in_prot) L1) H1)
      | exists crs, lvl; exact (conj (Hld _ _ _ _ ltac:(ns_ne Scrs Ssv) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(ns_ne Slv Ssv) ltac:(h_in_prot) L3) (conj H2 H3)))
      | exact (Hld _ _ _ _ ltac:(ns_ne Scc Ssv) ltac:(h_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ ltac:(ns_ne Sbm Ssv) ltac:(h_in_prot) (H5 aidx (Hrev _ _ _ _ ltac:(ns_ne Sar Ssv) ltac:(h_in_prot) La) (Hrev _ _ _ _ ltac:(ns_ne Scrs Ssv) ltac:(h_in_prot) Lc)))].
  - intros Lc La; destruct (Ha (Hrev _ _ _ _ ltac:(ns_ne Scrs Ssv) ltac:(h_in_prot) Lc) (Hrev _ _ _ _ ltac:(ns_ne Sar Ssv) ltac:(h_in_prot) La)) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; exact (conj (Hld _ _ _ _ ltac:(ns_ne Sbm Ssv) ltac:(h_in_prot) Lact) HR) |];
    split; [exists py; exact (conj (Hld _ _ _ _ ltac:(ns_ne Sbm Ssv) ltac:(h_in_prot) Lpy) Hpy) |];
    split; [exists bp,om,ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ ltac:(ns_ne Sbm Ssv) ltac:(h_in_prot) Lmo) | exact (Hld _ _ _ _ ltac:(ns_ne Spo Ssv) ltac:(h_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0&HR'&Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [ns_ne Sbm Ssv | h_in_prot | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

Local Lemma n70_sfr_frame_and_t0 :
  forall lp b_save b_sfm b_mmm b_sfn bm b_pool m fn_z t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) SF._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) SF._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) SF._gMainMenuDataModified = Some b_mmm ->
    Genv.find_symbol (globalenv lp) SF._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_reload) nil t m' vr ->
    t = E0 /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => b <> b_save /\ b <> b_sfm /\ b <> b_mmm) m m'.
Proof.
  intros lp b_save b_sfm b_mmm b_sfn bm b_pool m fn_z t m' vr H70 Habi Hs_sb Hs_sf Hs_mm Hs_fn Hfn Hfn_r Hfc.
  pose proof (proj1 (jrb_full70_has_save_cenvs lp H70)) as Hce.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ SF.f_save_file_reload _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body SF.f_save_file_reload] in Hex.
  assert (Hst_g : forall id b0 leA mA ta leB mB oB, Genv.find_symbol (globalenv lp) id = Some b0 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA (Sassign (Evar id tschar) (Econst_int (Int.repr 0) tint)) ta leB mB oB ->
    ta = E0 /\ leB = leA /\ oB = Out_normal /\ Mem.nextblock mB = Mem.nextblock mA /\ Mem.unchanged_on (fun b _ => b <> b0) mA mB).
  { intros id b0 leA mA ta leB mB oB Hs Ha.
    destruct (exec_assign_inv Ha) as (bx&ox&bfx&v0&vv&Hl&_&_&Has&->&->&->).
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; match goal with E : Some _ = Some _ |- _ => inv E end].
    inv Has; [match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst;
        repeat (split; [reflexivity || exact (Mem.nextblock_store _ _ _ _ _ _ Hst) | ]);
        eapply Mem.store_unchanged_on; [exact Hst | intros ? _ N; exact (N eq_refl)] end
      | cbn [typeof access_mode] in *; discriminate]. }
  assert (Hbc_ev : forall leA mA al ta leB mB oB,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA (Scall None (Evar SF._bcopy (Tfunction [tptr tvoid; tptr tvoid; tuint] tvoid cc_default)) al) ta leB mB oB ->
    forall dst, (exists a1 a3, al = [a1; dst; a3]) ->
    (forall vd, eval_expr (globalenv lp) empty_env leA mA dst vd -> exists od, Cop.sem_cast vd (typeof dst) (tptr tvoid) mA = Some (Vptr b_save od)) ->
    ta = E0 /\ leB = leA /\ oB = Out_normal /\ Mem.nextblock mB = Mem.nextblock mA /\ Mem.unchanged_on (fun b _ => b <> b_save) mA mB).
  { intros leA mA al ta leB mB oB Hc dst (a1&a3&->) Hdst.
    destruct (exec_call_var_inv Hc) as (vf&va&fd&vrs&Haf&Harg&Hff&Hfc0&->&->).
    pose proof (ose_call_resolve_lp (ex_intro _ b_bc (conj Hs_bc Hf_bc)) Haf Hff) as ->.
    inv Harg; match goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ dst _, Hca : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      destruct (Hdst _ He) as (od&Ed); rewrite Ed in Hca; inv Hca end.
    inv Hfc0; match goal with Hec : external_call _ _ _ _ _ _ _ |- _ =>
      destruct (proj1 (proj2 Habi) _ _ _ _ _ _ Hec) as (bs&os&bd&od'&ln&Eva&->&_&Hnb&Hu&_) end.
    injection Eva as E1 E2 E3 E4; repeat (split; [reflexivity || exact Hnb | ]);
      eapply Mem.unchanged_on_implies; [exact Hu | intros bx ox Hbx _; left; congruence]. }
  destruct (exec_seq_inv Hex) as [(t1 & le1 & m1 & ? & -> & Hb1 & Hr1) | [Hne Hb1]];
    [| exfalso; destruct (exec_seq_inv Hb1) as [(?&?&?&?&?&?&Hr0)|[_ Hs]];
       [destruct (exec_seq_inv Hr0) as [(?&?&?&?&?&?&Hc0)|[_ Hs]];
        [destruct (exec_call_inv Hc0) as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&Ho); exact (Hne Ho)
        | destruct (exec_set_inv Hs) as (?&_&_&_&_&Ho); exact (Hne Ho)]
       | destruct (exec_set_inv Hs) as (?&_&_&_&_&Ho); exact (Hne Ho)]].
  destruct (exec_seq_inv Hb1) as [(t1a & leA & mA & ? & -> & Hs1 & Hs1b) | [Hne Hs1]]; [| destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs1) as (v1&Hv1&->&->&->&_); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv1) as ->.
  destruct (exec_seq_inv Hs1b) as [(t1b & leB & mB & ? & -> & Hs2 & Hc1) | [Hne Hs2]]; [| destruct (exec_set_inv Hs2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs2) as (v2&Hv2&->&->&->&_); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv2) as ->.
  destruct (Hbc_ev _ _ _ _ _ _ _ Hc1 _ (ex_intro _ _ (ex_intro _ _ eq_refl)) ltac:(intros vd He; eapply ose_files_cp_expr in He; [eexists; rewrite He; cbn; reflexivity | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | intros ? Hx; eapply (ose_sub1 _ _ _ _ fn_z) in Hx; [exact Hx | cbn; reflexivity | exact Hfn_r] | lia | lia]))
    as (Ht1&->&_&Hnb1&Hu1).
  destruct (exec_seq_inv Hr1) as [(t2 & le2 & m2 & ? & -> & Hc2 & Hr2) | [Hne Hc2]];
    [| exfalso; destruct (exec_call_inv Hc2) as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&Ho); exact (Hne Ho)].
  destruct (Hbc_ev _ _ _ _ _ _ _ Hc2 _ (ex_intro _ _ (ex_intro _ _ eq_refl)) ltac:(intros vd He; eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in He; [eexists; rewrite He; cbn; reflexivity | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | inv H] | left; reflexivity]))
    as (Ht2&->&_&Hnb2&Hu2).
  destruct (exec_seq_inv Hr2) as [(t3 & le3 & m3 & ? & -> & Ha3 & Ha4) | [Hne Ha3]];
    [| exfalso; destruct (exec_assign_inv Ha3) as (?&?&?&?&?&_&_&_&_&_&_&Ho); exact (Hne Ho)].
  destruct (Hst_g _ _ _ _ _ _ _ _ Hs_mm Ha3) as (Ht3&_&_&Hnb3&Hu3).
  destruct (Hst_g _ _ _ _ _ _ _ _ Hs_sf Ha4) as (Ht4&_&_&Hnb4&Hu4).
  split; [rewrite Ht1, Ht2, Ht3, Ht4; reflexivity | split; [congruence |]].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros b _ (H1'&_) _; exact H1'] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu2 | intros b _ (H1'&_) _; exact H1'] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros b _ (_&_&H3') _; exact H3'] |].
  eapply Mem.unchanged_on_implies; [exact Hu4 | intros b _ (_&H2'&_) _; exact H2'].
Qed.

Theorem op_full70_save_file_reload_lu :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_reload) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m t m' vr H70 Habi Hm Hv Hfi Hfc.
  destruct n70_static_audits as (_ & Haud & _ & _ & Dsfr).
  assert (Hsf_in : In SF.prog jrb_full_tus) by (unfold jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; cbn; repeat (first [left; reflexivity | right])).
  assert (Hq : exists q, In q jrb_full_tus /\ In (SF._save_file_reload, Gfun (Internal SF.f_save_file_reload)) (prog_defs q))
    by (exists SF.prog; exact (conj Hsf_in (in_prog_defmap _ _ Dsfr))).
  destruct (jrb_full70_find_save_globals lp H70) as (_ & (b_sfm & Hsfm) & (b_mmm & Hmmm) & _).
  pose proof Hm as ((_&Sdm&_&_&_&_&_&Sds&Scr&_&Sdt&_)&Ssv&_&Ssf&_).
  assert (Hne_sfm : b_sfm <> fb_save f) by (ns_ne Hsfm Ssv).
  assert (Hne_mmm : b_mmm <> fb_save f) by (ns_ne Hmmm Ssv).
  destruct (proj1 (lfi_bnd _ _ Hfi)) as (sfn & Hsfn & Hfnr).
  destruct (n70_sfr_frame_and_t0 lp (fb_save f) b_sfm b_mmm (fb_sfn f) (fb_bm f) (fb_pool f) m (Int.signed sfn) t m' vr
    H70 Habi Ssv Hsfm Hmmm Ssf ltac:(rewrite Int.repr_signed; exact Hsfn) Hfnr Hfc) as (-> & Hnb' & Hu0).
  assert (Hep0 : spec_eeprom_jrb_star3_bit0 (fun _ => Byte.zero)) by (intros fi cp _ _; vm_compute; reflexivity).
  pose proof (op_full70_save_file_reload lp (fb_save f) b_sfm b_mmm (fb_sfn f) (fb_bm f) (fb_pool f) m m m' (Int.signed sfn) E0 vr (fun _ => Byte.zero) (fun _ => Byte.zero)
    H70 Habi Hne_sfm Hne_mmm Ssv Hsfm Hmmm Ssf ltac:(rewrite Int.repr_signed; exact Hsfn) Hfnr (Eep_nil _) Hfc (sf70_inv_refl _ _ _ m _ (lfi_st3 _ _ Hfi) Hep0)) as Hinv'.
  assert (Hz4 : forall id0 b0, In id0 n70_lu_prot_ns -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m').
  { intros id0 b0 Hin Hs Hv0 Hnb0.
    destruct (n70_closed_preserves_prot lp (fb_save f) (fb_bm f) (fb_pool f) id0 b0 n70_pt_lu_ns n70_pt_sfr n70_pt_sfr_ext n70_pt_sfr_c
      H70 Habi (n70_in_pt _ _ Hin) Hs Haud
      (fun id H => ltac:(apply n70_pt_in in H; cbn in H; destruct H as [<-|[<-|[]]]; [left; exact (n70_in_pt [SF._save_file_reload] _ (or_introl eq_refl)) | right; exact (n70_in_pt [SF._bcopy] _ (or_introl eq_refl))]))
      SF._save_file_reload SF.f_save_file_reload m nil E0 m' vr (n70_in_pt [SF._save_file_reload] _ (or_introl eq_refl)) Hq Hfc Hv0 (proj1 (spec_mem_no_blk_iff _ _) Hnb0) (Forall_nil _))
      as (Hv'&Hn'&_); exact (conj Hv' (proj2 (spec_mem_no_blk_iff _ _) Hn')). }
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4); destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  assert (Hz4_ok : forall id0 b0, Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    id0 <> SF._gSaveBuffer -> In id0 lu_protected_syms ->
    Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m')
    by (intros id0 b0 Hs Hne Hin Hv0 Hnb0; exact (Hz4 id0 b0 (in_in_remove peq lu_protected_syms Hne Hin) Hs Hv0 Hnb0)).
  Local Ltac in_lu := unfold lu_protected_syms; cbn [In]; tauto.
  Local Ltac ne_sb := apply Pos.eqb_neq; vm_compute; reflexivity.
  destruct (Hz4_ok _ _ Sdt ltac:(ne_sb) ltac:(in_lu) V1 N1) as [V1' N1'].
  destruct (Hz4_ok _ _ Sds ltac:(ne_sb) ltac:(in_lu) V2 N2) as [V2' N2'].
  destruct (Hz4_ok _ _ Scr ltac:(ne_sb) ltac:(in_lu) V3 N3) as [V3' N3'].
  destruct (Hz4_ok _ _ Sdm ltac:(ne_sb) ltac:(in_lu) V4 N4) as [V4' N4'].
  assert (Hvs' : Mem.valid_block m' (fb_save f)) by (unfold Mem.valid_block; rewrite Hnb'; exact (Hv (fb_save f) 0 ltac:(h_in_prot))).
  assert (Hgd : lu_prot_disj (globalenv lp) (lu_fb_W f) [SF._gSaveFileModified; SF._gMainMenuDataModified])
    by (eapply lu_fb_W_disj; [exact Hm | vm_compute; reflexivity]).
  assert (Hu_ns : Mem.unchanged_on (fun b _ => b <> fb_save f /\ lu_fb_W f b 0) m m')
    by (eapply Mem.unchanged_on_implies; [exact Hu0 | intros b o [Hns Hw] _; exact (conj Hns (conj (fun E => Hgd _ b (or_introl eq_refl) (eq_ind_r (fun x => Genv.find_symbol (globalenv lp) _ = Some x) Hsfm E) 0 Hw) (fun E => Hgd _ b (or_intror (or_introl eq_refl)) (eq_ind_r (fun x => Genv.find_symbol (globalenv lp) _ = Some x) Hmmm E) 0 Hw)))]).
  exact (n70_unch_ns_full lp f m m' Hm Hu_ns Hvs' (sfi_st _ _ _ _ _ _ Hinv') (conj V1' (conj V2' (conj V3' V4'))) (conj N1' (conj N2' (conj N3' N4'))) Hv Hfi).
Qed.

(* 3. `Hbgm` Discharge (`SI.f_set_background_music`) for `noblk` / `Vint` Args *)
Theorem op_full70_set_background_music_lu :
  forall lp (f : LvlUpdFullBlocks) p1 p2 p3 m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Forall (fun v => forall b, spec_val_no_blk b v) [p1; p2; p3] ->
    (forall id0 b0, In id0 lu_protected_syms -> Genv.find_symbol (globalenv lp) id0 = Some b0 -> spec_mem_no_blk b0 m) ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_set_background_music) [p1; p2; p3] t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f p1 p2 p3 m t m' vr H70 Habi Hm Hargs Hnb Hv Hfi Hfc.
  destruct n70_static_audits as (Haud & _ & _ & Dbgm & _).
  assert (Hsi_in : In SI.prog jrb_full_tus) by (unfold jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; right; cbn [map snd]; repeat (first [left; reflexivity | right])).
  assert (Hq : exists q, In q jrb_full_tus /\ In (SI._set_background_music, Gfun (Internal SI.f_set_background_music)) (prog_defs q))
    by (exists SI.prog; exact (conj Hsi_in (in_prog_defmap _ _ Dbgm))).
  assert (Hfa : forall b0, Forall (val_no_blk b0) [p1; p2; p3])
    by (intro b0; apply (proj1 (spec_forall_val_no_blk_iff _ _)); repeat match goal with H : Forall _ (_ :: _) |- _ => inv H end; repeat constructor; auto).
  assert (Hone : forall id0 b0, In id0 lu_protected_syms -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Mem.valid_block m b0 -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  { intros id0 b0 Hin Hs Hv0.
    destruct (n70_closed_preserves_prot lp (fb_save f) (fb_bm f) (fb_pool f) id0 b0 n70_pt_lu n70_pt_bgm n70_pt_bgm_ext n70_pt_bgm_c
      H70 Habi (n70_in_pt _ _ Hin) Hs Haud
      (fun id H => match in_app_or _ _ _ (n70_pt_in _ _ H) with or_introl h => or_introl (n70_in_pt _ _ h) | or_intror h => or_intror (n70_in_pt _ _ h) end)
      SI._set_background_music SI.f_set_background_music m [p1; p2; p3] t m' vr
      (ltac:(vm_cast_no_check (eq_refl (Some tt))) : n70_pt_bgm ! SI._set_background_music = Some tt) Hq Hfc Hv0 (proj1 (spec_mem_no_blk_iff _ _) (Hnb id0 b0 Hin Hs)) (Hfa b0))
      as (Hv'&Hn'&_&Hu'); exact (conj Hv' (conj (proj2 (spec_mem_no_blk_iff _ _) Hn') Hu')). }
  pose proof Hm as ((S1&S2&S3&S4&S5&S6&S7&S8&S9&S10&S11&S12&_)&S13&S14&S15&S16&S17&S18&S19&S20&S21).
  assert (Hnb_w : Ple (Mem.nextblock m) (Mem.nextblock m'))
    by (exact (Mem.unchanged_on_nextblock _ _ _ (proj2 (proj2 (Hone LU._sCurrPlayMode _ ltac:(in_lu) S1 (Hv _ 0 ltac:(h_in_prot))))))).
  assert (Hu_all : Mem.unchanged_on (lu_fb_W f) m m').
  { assert (Hsub : forall id0 b0, Genv.find_symbol (globalenv lp) id0 = Some b0 -> In id0 lu_protected_syms -> lu_fb_W f b0 0 -> Mem.unchanged_on (fun b _ => b = b0) m m')
      by (intros id0 b0 Hs Hi Hw; exact (proj2 (proj2 (Hone id0 b0 Hi Hs (Hv b0 0 Hw))))).
    assert (Hok : forall b, lu_fb_W f b 0 -> Mem.unchanged_on (fun b0 _ => b0 = b) m m').
    { intros b Hw; unfold lu_fb_W, lu_prot_W in Hw; cbn [In] in Hw;
      destruct Hw as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]]]]]]]];
      first [exact (Hsub _ _ S1 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S2 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S3 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S4 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S5 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S6 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S7 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S8 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S9 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S10 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S11 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S12 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S13 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S14 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S15 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S16 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S17 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S18 ltac:(in_lu) ltac:(h_in_prot))
            |exact (Hsub _ _ S19 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S20 ltac:(in_lu) ltac:(h_in_prot))|exact (Hsub _ _ S21 ltac:(in_lu) ltac:(h_in_prot))]. }
    constructor; [exact Hnb_w | intros b o k p Hw Hv0; exact (Mem.unchanged_on_perm _ _ _ (Hok b Hw) b o k p eq_refl Hv0) | intros b o Hw Hp; exact (Mem.unchanged_on_contents _ _ _ (Hok b Hw) b o eq_refl Hp)]. }
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  destruct (Hone game_init._gShowDebugText _ ltac:(in_lu) S11 V1) as [V1' [N1' _]].
  destruct (Hone debug._gDebugLevelSelect _ ltac:(in_lu) S8 V2) as [V2' [N2' _]].
  destruct (Hone LU._gCurrCreditsEntry _ ltac:(in_lu) S9 V3) as [V3' [N3' _]].
  destruct (Hone LU._gCurrDemoInput _ ltac:(in_lu) S2 V4) as [V4' [N4' _]].
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu_all (conj V1' (conj V2' (conj V3' V4'))) (conj N1' (conj N2' (conj N3' N4'))) (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f m m' He' Hu_all (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu_all)).
Qed.

(* 4. Top-Level `update_level` & `lvl_init_or_update` Dispatch (Hsfr Discharged!) *)
Local Lemma n70_fc_nb_le : forall (ge : genv) m fd va t m' vr,
  eval_funcall function_entry2 ge m fd va t m' vr -> Ple (Mem.nextblock m) (Mem.nextblock m').
Proof.
  intros ge m fd va t m' vr Hfc.
  set (Ps := fun (_ : env) (_ : temp_env) m0 (_ : statement) (_ : trace) (_ : temp_env) m1 (_ : outcome) => Ple (Mem.nextblock m0) (Mem.nextblock m1)).
  set (Pf := fun m0 (_ : fundef) (_ : list val) (_ : trace) m1 (_ : val) => Ple (Mem.nextblock m0) (Mem.nextblock m1)).
  assert (Hmut : forall m0 fd0 va0 t0 m1 vr0, eval_funcall function_entry2 ge m0 fd0 va0 t0 m1 vr0 -> Pf m0 fd0 va0 t0 m1 vr0).
  { apply (eval_funcall_ind2 function_entry2 ge Ps Pf); subst Ps Pf; cbn beta; intros;
      try apply Ple_refl; try assumption;
      try (match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha;
        [cbn in *; unfold Mem.storev in *; match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst); apply Ple_refl end
        | match goal with Hst : Mem.storebytes _ _ _ _ = Some _ |- _ => rewrite (Mem.nextblock_storebytes _ _ _ _ _ Hst); apply Ple_refl end
        | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst); apply Ple_refl end] end);
      try (match goal with Hec : external_call _ _ _ _ _ _ _ |- _ => apply (external_call_nextblock _ _ _ _ _ _ _ Hec) end);
      try (match goal with H1 : Ple (Mem.nextblock ?a) (Mem.nextblock ?b), H2 : Ple (Mem.nextblock ?b) (Mem.nextblock ?c), H3 : Ple (Mem.nextblock ?c) (Mem.nextblock ?d) |- Ple (Mem.nextblock ?a) (Mem.nextblock ?d) => exact (Ple_trans _ _ _ H1 (Ple_trans _ _ _ H2 H3)) end);
      try (eapply Ple_trans; eassumption).
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    assert (Hal : forall l e0 m0 e1 m1, alloc_variables ge e0 m0 l e1 m1 -> Ple (Mem.nextblock m0) (Mem.nextblock m1))
      by (induction 1; [apply Ple_refl | eapply Ple_trans; [| exact IHalloc_variables]; match goal with H : _ = (_, _) |- _ => pose proof (Mem.nextblock_alloc _ _ _ _ _ H) as E; unfold Ple; rewrite E; apply Ple_succ end]).
    assert (Hfl : forall l ma mb, Mem.free_list ma l = Some mb -> Ple (Mem.nextblock ma) (Mem.nextblock mb))
      by (induction l as [| [[b lo] hi] r IH]; intros ma mb Hf; cbn in Hf; [inv Hf; apply Ple_refl | destruct (Mem.free ma b lo hi) as [mx|] eqn:Ef; [| discriminate]; pose proof (IH _ _ Hf) as Hih; rewrite (Mem.nextblock_free _ _ _ _ _ Ef) in Hih; exact Hih]).
    eapply Ple_trans; [eapply Hal; eassumption | eapply Ple_trans; [eassumption | eapply Hfl; eassumption]]. }
  exact (Hmut _ _ _ _ _ _ Hfc).
Qed.

Local Lemma n70_upd_tail_full : forall lp (f : LvlUpdFullBlocks) le1 m1 v1 t2 le2 m' out,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  le1 ! LU._changeLevel = Some v1 ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b) -> LvlUpdFullInv f m1 ->
  exec_stmt function_entry2 (globalenv lp) empty_env le1 m1
    (Ssequence (Sifthenelse (Etempvar LU._changeLevel tint)
                  (Ssequence (Scall None (Evar LU._reset_volume (Tfunction nil tvoid cc_default)) nil)
                             (Scall None (Evar LU._enable_background_sound (Tfunction nil tvoid cc_default)) nil))
                  Sskip)
               (Sreturn (Some (Etempvar LU._changeLevel tint)))) t2 le2 m' out ->
  LvlUpdFullInv f m'.
Proof.
  intros lp f le1 m1 v1 t2 le2 m' out H70 Habi Hm Hcl Hv1 Hfi1 Htail.
  assert (LO_si : linkorder SI.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected) as Hgd.
  destruct (linkorder_resolves_internal lp SI.prog SI._reset_volume SI.f_reset_volume LO_si ltac:(vm_compute; reflexivity)) as [b_rv [Srv Hfrv]].
  destruct (linkorder_resolves_internal lp SI.prog SI._enable_background_sound SI.f_enable_background_sound LO_si ltac:(vm_compute; reflexivity)) as [b_eb [Seb Hfeb]].
  eapply lu_seq_n in Htail;
    [| intros ? ? ? ? Hif; inv Hif; destruct b;
       match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
         first [inv Hx; reflexivity | eapply lu_seq_n in Hx; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hx as (?&?&?&?&?&Hc&_); inv Hc; reflexivity] end].
  destruct Htail as (?&?&?&m2&Hif&Hret&_).
  assert (Hm2 : m' = m2) by (inv Hret; reflexivity); subst m2.
  inv Hif; destruct b; [| match goal with Hx : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hx; exact Hfi1 end].
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in Hx; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hx as (?&?&?&m1a&Hc1&Hc2&_) end.
  m_call Hc1 Srv Hfrv; m_call Hc2 Seb Hfeb.
  match goal with Hf1 : eval_funcall _ _ m1 (Internal SI.f_reset_volume) nil _ m1a _ |- _ =>
    pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd _ _ _ _ _ Hv1 (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl Hf1)))))))) as Hu1;
    destruct (l_inv_unch_full lp f m1 m1a b_rv _ nil _ _ H70 Habi Hm Hfrv (Forall_nil _) Hv1 Hfi1 Hu1 Hf1) as [Hf1a Hv1a] end.
  match goal with Hf2 : eval_funcall _ _ m1a (Internal SI.f_enable_background_sound) nil _ m' _ |- _ =>
    pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd _ _ _ _ _ Hv1a (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl Hf2))))))) as Hu2;
    exact (proj1 (l_inv_unch_full lp f m1a m' b_eb _ nil _ _ H70 Habi Hm Hfeb (Forall_nil _) Hv1a Hf1a Hu2 Hf2)) end.
Qed.

Theorem op_full70_lvl_init_or_update_dispatch_lu :
  forall lp (f : LvlUpdFullBlocks) b_gms b_dwt b_dwa b_swn io_arg unused m t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpTimer = Some b_dwt ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpArg = Some b_dwa ->
    Genv.find_symbol (globalenv lp) LU._sSourceWarpNodeId = Some b_swn ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (* `init_level` obligations (70M2) *)
    (forall wt wl wa wn,
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 0 = Some (Vint wt) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 1 = Some (Vint wl) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 2 = Some (Vint wa) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 3 = Some (Vint wn) ->
       wt = Int.zero \/ Int.unsigned wn < 248) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_warp_level) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_load_mario_area) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_init_mario) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal camera.f_reset_camera) [cam_p] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall pm act a2 m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_set_mario_action) [pm; Vint act; Vint a2] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall p1 p2 p3 m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal SI.f_set_background_music) [p1; p2; p3] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* `play_mode_normal` obligations (70M; `Hsfr` DISCHARGED!) *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_unload_mario_area) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall ai m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_load_area) [Vint ai] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_init_mario_after_warp) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 -> ciw_idle_cond lp f b_gms m0) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_area_update_objects) nil t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.valid_block m0 b_gms /\ Mem.load Mptr m0 b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero)) ->
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal camera.f_update_camera) [cam_p] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 -> ipw_idle_or_intangible_cond lp f b_gms m0) ->
    (forall m0 swn t0 m1 b_wn o_wn dl da dn,
       (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.load Mint16signed m0 b_swn 0 = Some (Vint swn) ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_area_get_warp_node) [Vint (Int.zero_ext 8 swn)] t0 m1 (Vptr b_wn o_wn) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 1))) = Some (Vint dl) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 2))) = Some (Vint da) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 3))) = Some (Vint dn) ->
       Int.unsigned (Int.zero_ext 8 (Int.and dl (Int.repr 127))) = 12 ->
       Int.unsigned (Int.zero_ext 8 da) = 1 -> Int.unsigned (Int.zero_ext 8 dn) = 10) ->
    (forall m0 v, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.load Mint32 m0 b_dwa 0 = Some v -> exists a3, v = Vint a3) ->
    (* `play_mode_change_{area,level}` obligation (70I/70G) *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_basic_update) [Vptr (lb_ttmr (fb_lg f)) Ptrofs.zero] t0 m1 vr1 -> LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_lvl_init_or_update) [Vint io_arg; unused] t m' vres ->
    LvlUpdFullInv f m'.
Proof.
  intros lp f b_gms b_dwt b_dwa b_swn io_arg unused m t m' vres H70 Habi Hm Sgms Sdwt Sdwa Sswn Hv Hfi
         Hnc Hwl Hlmd Him Hrc Hsma Hbgm Huma Hla Himaw Hciw Hauo Hgms Hcam Hipw Hdest Hdwa Hbu Hfc.
  assert (Hsfr : forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
            eval_funcall function_entry2 (globalenv lp) m0 (Internal SF.f_save_file_reload) nil t0 m1 vr1 ->
            LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b))
    by (intros m0 t0 m1 vr1 Hv0 Hf0 Hc0; exact (op_full70_save_file_reload_lu lp f m0 t0 m1 vr1 H70 Habi Hm Hv0 Hf0 Hc0)).
  assert (Hpmn : forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
            eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_play_mode_normal) nil t0 m1 vr1 -> LvlUpdFullInv f m1)
    by (intros m0 t0 m1 vr1 Hv0 Hf0 Hc0; exact (proj1 (op_full70_play_mode_normal_full lp f b_gms b_dwt b_dwa b_swn m0 t0 m1 vr1 H70 Habi Hm Sgms Sdwt Sdwa Sswn Hv0 Hf0 Huma Hla Himaw Hciw Hauo Hgms Hcam Hipw Hsfr Hdest Hdwa Hc0))).
  destruct (op_full70_lvl_init_or_update_dispatch_any lp io_arg unused m t m' vres H70 Hfc)
    as [[_ [vi [Hil _]]] | [[_ [vu [Hul _]]] | [_ [_ [_ [-> _]]]]]];
    [exact (proj1 (op_full70_init_level_full lp f b_gms m t m' vi H70 Habi Hm Sgms Hv Hfi Hnc Hwl Hlmd Him Hrc Hsma Hbgm Hil)) | | exact Hfi].
  (* Directly invert `LU.f_update_level` so the `reset_volume`+`enable_background_sound` tail is proved cleanly *)
  pose proof (proj1 Hm) as (Sm & _); destruct (lui_mode_ok _ _ _ _ (lfi_ext _ _ Hfi)) as [mode [Hmode _]].
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70.
  destruct (linkorder_resolves_internal lp LU.prog LU._play_mode_normal LU.f_play_mode_normal LO_lu ltac:(vm_compute; reflexivity)) as [b0 [S0 Hf0]].
  destruct (linkorder_resolves_internal lp LU.prog LU._play_mode_paused LU.f_play_mode_paused LO_lu ltac:(vm_compute; reflexivity)) as [b2 [S2 Hf2]].
  destruct (linkorder_resolves_internal lp LU.prog LU._play_mode_change_area LU.f_play_mode_change_area LO_lu ltac:(vm_compute; reflexivity)) as [b3 [S3 Hf3]].
  destruct (linkorder_resolves_internal lp LU.prog LU._play_mode_change_level LU.f_play_mode_change_level LO_lu ltac:(vm_compute; reflexivity)) as [b4 [S4 Hf4]].
  destruct (linkorder_resolves_internal lp LU.prog LU._play_mode_frame_advance LU.f_play_mode_frame_advance LO_lu ltac:(vm_compute; reflexivity)) as [b5 [S5 Hf5]].
  unfold LU.f_update_level in Hul; m_inv_fn Hul;
  match goal with H : LvlUpdFullInv f ?mm |- _ => try (rename mm into m) end.
  assert (Harm_ok : forall le0 m0 n ls fid t_dst bf fn t0 le_e m_e o_e,
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (seq_of_labeled_statement (select_switch n ls)) t0 le_e m_e o_e ->
    Genv.find_symbol (globalenv lp) fid = Some bf ->
    Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn) ->
    (exists r, select_switch n ls = LScons (Some n) (Ssequence (Ssequence (Scall (Some t_dst) (Evar fid (Tfunction nil tint cc_default)) nil) (Sset LU._changeLevel (Etempvar t_dst tint))) Sbreak) r) ->
    o_e = Out_break /\ exists vc, le_e ! LU._changeLevel = Some vc /\ eval_funcall function_entry2 (globalenv lp) m0 (Internal fn) nil t0 m_e vc).
  { intros le0 m0 n ls fid t_dst bf fn t0 le_e m_e o_e Hexec Sfn Hfn [r Hr].
    rewrite Hr in Hexec; cbn [seq_of_labeled_statement] in Hexec.
    assert (Hbr : exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Ssequence (Ssequence (Scall (Some t_dst) (Evar fid (Tfunction nil tint cc_default)) nil) (Sset LU._changeLevel (Etempvar t_dst tint))) Sbreak) t0 le_e m_e o_e /\ o_e = Out_break).
    { destruct r; cbn [seq_of_labeled_statement] in Hexec;
      (inv Hexec;
        [ exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ Out_normal |- _ =>
            inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end
                    | match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
                        eapply lu_seq_n in Hc0; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hc0 as (?&?&?&?&?&Hs&_); inv Hs; contradiction end] end
        | split; [assumption | match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
            inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; reflexivity end
                    | exfalso; match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
                        eapply lu_seq_n in Hc0; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hc0 as (?&?&?&?&?&Hs&_); inv Hs; contradiction end] end] ])
      || (split; [assumption | inv Hexec; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; reflexivity end
                                         | exfalso; match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
                                             eapply lu_seq_n in Hc0; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hc0 as (?&?&?&?&?&Hs&_); inv Hs; contradiction end]]). }
    destruct Hbr as [Hbr ->].
    inv Hbr; [| exfalso; match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hc0; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hc0 as (?&?&?&?&?&Hs&_); inv Hs; contradiction end].
    match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hc0; [| intros ? ? ? ? Hc; inv Hc; reflexivity]; destruct Hc0 as (?&?&?&m_c&Hc&Hs&->) end.
    m_call Hc Sfn Hfn; inv Hs;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; cbn [set_opttemp] in Ht; rewrite PTree.gss in Ht; inv Ht end.
    rewrite ?E0_right, ?E0_left in *; split; [reflexivity | eexists; split; [exact (PTree.gss _ _ _) | eassumption]]. }
  assert (Hsw_inv : forall le_s t_s le_e m_e o_e,
    le_s ! LU._changeLevel = Some Vundef ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_s m
      (Ssequence (Sset LU._t'6 (Evar LU._sCurrPlayMode tshort))
        (match fn_body LU.f_update_level with Ssequence (Ssequence _ sw) _ => sw | _ => Sskip end))
      t_s le_e m_e o_e ->
    o_e = Out_normal /\ exists vc, le_e ! LU._changeLevel = Some vc /\
      LvlUpdFullInv f m_e /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_e b)).
  { intros le_s t_s le_e m_e o_e Hcl0 Hsw0.
    cbn [LU.f_update_level fn_body] in Hsw0.
    inv Hsw0; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar LU._sCurrPlayMode _) _ |- _ => eapply lu_ev_gld in He; [| exact Sm | reflexivity]; rewrite Hmode in He; inv He end.
    match goal with Hsw1 : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw1 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'6 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ => unfold Cop.sem_switch_arg in Hcl; cbn in Hcl; inv Hcl end.
    subst.
    destruct (zeq (Int.unsigned mode) 0) as [E0'|N0]; [rewrite E0' in *;
      destruct (Harm_ok _ _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) S0 Hf0 ltac:(eexists; vm_compute; reflexivity)) as [-> [vc [Hvc Hfc0]]];
      split; [reflexivity | exists vc; split; [exact Hvc | exact (op_full70_play_mode_normal_full lp f b_gms b_dwt b_dwa b_swn _ _ m_e _ H70 Habi Hm Sgms Sdwt Sdwa Sswn Hv Hfi Huma Hla Himaw Hciw Hauo Hgms Hcam Hipw Hsfr Hdest Hdwa Hfc0)]] |].
    destruct (zeq (Int.unsigned mode) 2) as [E2|N2]; [rewrite E2 in *;
      destruct (Harm_ok _ _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) S2 Hf2 ltac:(eexists; vm_compute; reflexivity)) as [-> [vc [Hvc Hfc0]]];
      split; [reflexivity | exists vc; split; [exact Hvc | split; [exact (op_full70_play_mode_paused_full lp f _ _ m_e _ H70 Habi Hm Hv Hfi Hfc0) | intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (n70_fc_nb_le _ _ _ _ _ _ _ Hfc0))]]] |].
    destruct (zeq (Int.unsigned mode) 3) as [E3|N3]; [rewrite E3 in *;
      destruct (Harm_ok _ _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) S3 Hf3 ltac:(eexists; vm_compute; reflexivity)) as [-> [vc [Hvc Hfc0]]];
      split; [reflexivity | exists vc; split; [exact Hvc | split; [exact (op_full70_play_mode_change_area_full lp f _ _ m_e _ H70 Hm Hv Hfi Hbu Hcam Hfc0) | intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (n70_fc_nb_le _ _ _ _ _ _ _ Hfc0))]]] |].
    destruct (zeq (Int.unsigned mode) 4) as [E4|N4]; [rewrite E4 in *;
      destruct (Harm_ok _ _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) S4 Hf4 ltac:(eexists; vm_compute; reflexivity)) as [-> [vc [Hvc Hfc0]]];
      split; [reflexivity | exists vc; split; [exact Hvc | split; [exact (op_full70_play_mode_change_level_full lp f _ _ m_e _ H70 Hm Hv Hfi Hbu Hfc0) | intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (n70_fc_nb_le _ _ _ _ _ _ _ Hfc0))]]] |].
    destruct (zeq (Int.unsigned mode) 5) as [E5|N5]; [rewrite E5 in *;
      destruct (Harm_ok _ _ _ _ _ _ _ _ _ _ _ _ ltac:(eassumption) S5 Hf5 ltac:(eexists; vm_compute; reflexivity)) as [-> [vc [Hvc Hfc0]]];
      split; [reflexivity | exists vc; split; [exact Hvc | split; [exact (op_full70_play_mode_frame_advance_full lp f _ _ m_e _ H70 Habi Hm Hv Hfi Hpmn Hfc0) | intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (n70_fc_nb_le _ _ _ _ _ _ _ Hfc0))]]] |].
    match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ ?ls)) _ _ _ _ |- _ =>
      assert (Hnil : select_switch (Int.unsigned mode) ls = LSnil)
        by (unfold select_switch; cbn [select_switch_case select_switch_default];
            repeat match goal with |- context [zeq ?a ?b] => destruct (zeq a b); [congruence | ] end; reflexivity);
      rewrite Hnil in Hsb; cbn [seq_of_labeled_statement] in Hsb; inv Hsb;
      split; [reflexivity | exists Vundef; split; [rewrite PTree.gso by discriminate; exact Hcl0 | exact (conj Hfi Hv)]] end. }
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ _ |- _ =>
      pose proof (proj1 (Hsw_inv _ _ _ _ _ (PTree.gss _ _ _) Hs)); congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ Out_normal |- _ =>
    destruct (Hsw_inv _ _ _ _ _ (PTree.gss _ _ _) Hs) as (_ & vc & Hvc & Hfi1 & Hv1) end.
  eapply n70_upd_tail_full; [exact H70 | exact Habi | exact Hm | exact Hvc | exact Hv1 | exact Hfi1 | eassumption].
Qed.
