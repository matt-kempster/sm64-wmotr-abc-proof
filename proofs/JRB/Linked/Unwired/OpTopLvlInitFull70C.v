(* OpTopLvlInitFull70C.v -- 70-TU z4 no_blk, ptr-temp write-set engine, *)
(* and audio/menu/timer/checkpoint preservation closures for Stub #9.    *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu level_main_scripts.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopFull70Engine
  OpFull69ReadOnlyTables OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpUnified0xAInvariant
  OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

(* 1. Unconditional 70-TU `z4` `spec_mem_no_blk` Preservation (Even With Writes) *)
Fixpoint e_z4 (id0 : ident) (e : expr) : bool :=
  match e with
  | Evar id ty => if Pos.eqb id id0 then is_by_value_ty ty else true
  | Eaddrof a _ => l_z4 id0 a
  | Ederef x _ | Eunop _ x _ | Ecast x _ | Efield x _ _ => e_z4 id0 x
  | Ebinop _ x y _ => e_z4 id0 x && e_z4 id0 y | _ => true end
with l_z4 (id0 : ident) (a : expr) : bool :=
  match a with Evar id _ => negb (Pos.eqb id id0) | Ederef x _ | Efield x _ _ => e_z4 id0 x | _ => false end.
Fixpoint el_z4 (id0 : ident) (es : list expr) : bool := match es with [] => true | e :: r => e_z4 id0 e && el_z4 id0 r end.
Fixpoint s_z4 (id0 : ident) (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => e_z4 id0 e
  | Sassign l r => (match l with Evar id ty => if Pos.eqb id id0 then is_by_value_ty ty else true | _ => l_z4 id0 l end) && e_z4 id0 r
  | Scall _ f al => e_z4 id0 f && el_z4 id0 al | Sbuiltin _ _ _ al => el_z4 id0 al
  | Ssequence a b | Sloop a b => s_z4 id0 a && s_z4 id0 b
  | Sifthenelse c a b => e_z4 id0 c && s_z4 id0 a && s_z4 id0 b
  | Slabel _ a => s_z4 id0 a | Sswitch e ls => e_z4 id0 e && ls_z4 id0 ls | _ => true end
with ls_z4 (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => s_z4 id0 a && ls_z4 id0 r end.

Local Lemma z4_deref_bv : forall b0 ty m loc ofs bf v,
  mem_no_blk_ptr b0 m -> is_by_value_ty ty = true -> deref_loc ty m loc ofs bf v -> val_no_blk b0 v.
Proof.
  intros b0 ty m loc ofs bf v Hm Hbv Hd; unfold is_by_value_ty in Hbv.
  inv Hd; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]);
    try (match goal with H : access_mode _ = _ |- _ => rewrite H in Hbv; discriminate Hbv end);
    match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end.
Qed.
Local Lemma z4_sem_un : forall b0 op v1 t1 m v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.
Local Lemma z4_sem_bin : forall b0 (ge : genv) op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
    repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.
Local Lemma z4_eval_sound : forall (ge : genv) id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> e_z4 id0 a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> l_z4 id0 a = true -> loc <> b0).
Proof.
  intros ge id0 b0 e le m Hsym He Hle Hm; apply eval_expr_lvalue_ind; cbn [e_z4 l_z4]; intros;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H). - exact (H0 H1). - eapply z4_sem_un; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [Ha Hb]; eapply z4_sem_bin; [exact (H0 Ha) | exact (H2 Hb) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [e_z4 l_z4 typeof] in *.
    + destruct (Pos.eqb i id0) eqn:Eq; [exact (z4_deref_bv b0 t _ _ _ _ _ Hm H2 H1) |].
      assert (Hne : loc <> b0) by (inv H; [exact (He _ _ _ ltac:(eassumption)) | eapply Genv.global_addresses_distinct; [exact (proj1 (Pos.eqb_neq i id0) Eq) | eassumption | exact Hsym]]).
      inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
  - exact (He _ _ _ H). - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1). - match goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end. - match goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end.
Qed.
Local Lemma z4_all_fns_ok : forallb (fun id0 => forallb (fun q => forallb (fun f => s_z4 id0 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus) z4_ids = true.
Proof. vm_compute; reflexivity. Qed.
Local Lemma z4_storebytes_no_blk : forall b0 m0 loc ofs bytes m1,
  Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> loc <> b0 ->
  (forall mv, In mv bytes -> memval_no_blk b0 mv) ->
  Mem.storebytes m0 loc ofs bytes = Some m1 -> Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1.
Proof.
  intros b0 m0 loc ofs bytes m1 Hv0 Hm0 _ Hbs Hs; split; [eapply Mem.storebytes_valid_block_1; eassumption |].
  intros b1 o1 n1 bs1 mv1 Hlb1 Hin1; destruct (In_nth bs1 mv1 Undef Hin1) as (k & Hk & <-); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb1) as Hl1.
  assert (Hsp1 : Mem.loadbytes m1 b1 o1 (Z.of_nat k + (n1 - Z.of_nat k)) = Some bs1) by (replace (Z.of_nat k + (n1 - Z.of_nat k)) with n1 by lia; exact Hlb1).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n1 - Z.of_nat k) _ Hsp1 ltac:(lia) ltac:(lia)) as (p1 & p2 & Hp1 & Hp2 & E1).
  assert (Hsp2 : Mem.loadbytes m1 b1 (o1 + Z.of_nat k) (1 + (n1 - Z.of_nat k - 1)) = Some p2) by (replace (1 + (n1 - Z.of_nat k - 1)) with (n1 - Z.of_nat k) by lia; exact Hp2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n1 - Z.of_nat k - 1) _ Hsp2 ltac:(lia) ltac:(lia)) as (pm & p3 & Hpm & _ & E2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hp1) as Lp1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hpm) as Lpm.
  destruct pm as [| x0 [|]]; cbn in Lpm; try lia.
  replace (nth k bs1 Undef) with x0 by (rewrite E1, E2, app_nth2 by lia; replace (k - List.length p1)%nat with 0%nat by lia; reflexivity).
  destruct (peq b1 loc) as [-> | Hn1].
  - destruct (Z_le_gt_dec ofs (o1 + Z.of_nat k)) as [Hlo|Hlo];
    [destruct (Z_lt_ge_dec (o1 + Z.of_nat k) (ofs + Z.of_nat (length bytes))) as [Hhi|Hhi] |].
    + pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hs) as Hsame.
      assert (Hs1 : Mem.loadbytes m1 loc ofs ((o1 + Z.of_nat k - ofs) + (Z.of_nat (length bytes) - (o1 + Z.of_nat k - ofs))) = Some bytes) by (replace ((o1 + Z.of_nat k - ofs) + (Z.of_nat (length bytes) - (o1 + Z.of_nat k - ofs))) with (Z.of_nat (length bytes)) by lia; exact Hsame).
      destruct (Mem.loadbytes_split _ _ _ _ _ _ Hs1 ltac:(lia) ltac:(lia)) as (q1 & q2 & _ & Hq2 & Eq1).
      assert (Hs2 : Mem.loadbytes m1 loc (o1 + Z.of_nat k) (1 + (Z.of_nat (length bytes) - (o1 + Z.of_nat k - ofs) - 1)) = Some q2) by (replace (ofs + (o1 + Z.of_nat k - ofs)) with (o1 + Z.of_nat k) in Hq2 by lia; replace (1 + (Z.of_nat (length bytes) - (o1 + Z.of_nat k - ofs) - 1)) with (Z.of_nat (length bytes) - (o1 + Z.of_nat k - ofs)) by lia; exact Hq2).
      destruct (Mem.loadbytes_split _ _ _ 1 _ _ Hs2 ltac:(lia) ltac:(lia)) as (qm & q3 & Hqm & _ & Eq2).
      rewrite Hpm in Hqm; injection Hqm as <-; apply Hbs; rewrite Eq1, Eq2; apply in_or_app; right; apply in_or_app; left; left; reflexivity.
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hs loc (o1 + Z.of_nat k) 1 (Z.le_ge _ _ (Z.le_0_1)) (or_intror (or_intror (Z.ge_le _ _ Hhi)))) in Hpm; eapply Hm0; [exact Hpm | left; reflexivity].
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hs loc (o1 + Z.of_nat k) 1 (Z.le_ge _ _ (Z.le_0_1)) (or_intror (or_introl (Zlt_le_succ _ _ (Z.gt_lt _ _ Hlo))))) in Hpm; eapply Hm0; [exact Hpm | left; reflexivity].
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hs b1 (o1 + Z.of_nat k) 1 (Z.le_ge _ _ (Z.le_0_1)) (or_introl Hn1)) in Hpm; eapply Hm0; [exact Hpm | left; reflexivity].
Qed.
Local Lemma z4_assign_ok : forall (ce : composite_env) b0 ty m0 loc ofs bf v0 m1,
  Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> val_no_blk b0 v0 ->
  (loc <> b0 \/ match access_mode ty with By_copy => False | _ => True end) ->
  assign_loc ce ty m0 loc ofs bf v0 m1 -> Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1.
Proof.
  intros ce b0 ty m0 loc ofs bf v0 m1 Hv0 Hm0 Hvn Hsafe Ha; destruct Ha.
  - cbn [Mem.storev] in *; split; [eapply Mem.store_valid_block_1; eassumption | eapply osr_mem_store_no_blk; [exact Hm0 | exact Hvn | eassumption]].
  - destruct Hsafe as [Hne | Hbc]; [| match goal with E : access_mode _ = By_copy |- _ => rewrite E in Hbc; contradiction end].
    match goal with Hld : Mem.loadbytes _ _ _ _ = Some _, Hst : Mem.storebytes _ _ _ _ = Some _ |- _ =>
      exact (z4_storebytes_no_blk b0 m0 loc (Ptrofs.unsigned ofs) _ _ Hv0 Hm0 Hne (fun mv Hmv => Hm0 _ _ _ _ _ Hld Hmv) Hst) end.
  - inv H; cbn [Mem.storev] in *;
    split; [eapply Mem.store_valid_block_1; [eassumption | exact Hv0] | eapply osr_mem_store_no_blk; [exact Hm0 | | eassumption]; exact I].
Qed.
Local Lemma z4_lval_safe : forall (ge : genv) id0 b0 e le m0 a1 loc ofs bf,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m0 ->
  eval_lvalue ge e le m0 a1 loc ofs bf ->
  (match a1 with Evar id ty => if Pos.eqb id id0 then is_by_value_ty ty else true | _ => l_z4 id0 a1 end) = true ->
  loc <> b0 \/ (match access_mode (typeof a1) with By_copy => False | _ => True end).
Proof.
  intros ge id0 b0 e le m0 a1 loc ofs bf Hsym He Hle Hm0 Hl H1; destruct a1;
    try (left; exact (proj2 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ _ _ Hl H1)).
  destruct (Pos.eqb i id0) eqn:Eq.
  - right; unfold is_by_value_ty in H1; cbn [typeof]; destruct (access_mode t); try discriminate; exact I.
  - left; apply (proj2 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ _ _ Hl); cbn [l_z4]; rewrite Eq; reflexivity.
Qed.
Local Lemma z4_alloc_vars : forall (ge : genv) b0 e m vars e' m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> alloc_variables ge e m vars e' m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ env_no_blk b0 e'.
Proof.
  intros ge b0 e m vars e' m' Hv Hm He Ha; induction Ha.
  - exact (conj Hv (conj Hm He)).
  - apply IHHa; [exact (Mem.valid_block_alloc _ _ _ _ _ H _ Hv) | exact (osr_mem_alloc_no_blk b0 _ _ _ _ _ Hm H) |].
    intros k b2 ty1 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hv) | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg)].
Qed.
Local Lemma z4_free_list : forall b0 l m m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Mem.free_list m l = Some m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hv Hm Hf; cbn [Mem.free_list] in Hf; [inv Hf; exact (conj Hv Hm) |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate Hf].
  apply (IH m1 m'); [exact (Mem.valid_block_free_1 _ _ _ _ _ Ef _ Hv) | | exact Hf].
  intros b1 o1 n1 bs1 mv1 Hlb Hin;
  destruct (Z_le_gt_dec n1 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  assert (Hrp : Mem.range_perm m b1 o1 (o1 + n1) Cur Readable)
    by (intros x Hx; exact (Mem.perm_free_3 _ _ _ _ _ Ef b1 x Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb x Hx))).
  assert (Hlb0 : Mem.loadbytes m b1 o1 n1 = Some bs1).
  { Local Transparent Mem.loadbytes Mem.free.
    unfold Mem.loadbytes in Hlb |- *; destruct (Mem.range_perm_dec m1 b1 o1 (o1 + n1) Cur Readable) as [Hr1 |]; [| discriminate Hlb];
    destruct (Mem.range_perm_dec m b1 o1 (o1 + n1) Cur Readable) as [Hr0 | Hnr]; [| exfalso; exact (Hnr Hrp)];
    unfold Mem.free in Ef; destruct (Mem.range_perm_dec m b lo hi Cur Freeable); [inv Ef; cbn [Mem.unchecked_free Mem.mem_contents] in Hlb; exact Hlb | discriminate Ef]. }
  exact (Hm _ _ _ _ _ Hlb0 Hin).
Qed.
Local Lemma z4_bind_params : forall b0 ps vs le le',
  tenv_no_blk b0 le -> Forall (val_no_blk b0) vs -> bind_parameter_temps ps vs le = Some le' -> tenv_no_blk b0 le'.
Proof.
  induction ps as [| [id ty] r IH]; intros vs le le' Hle Hfa Hb; destruct vs as [| v vs']; cbn [bind_parameter_temps] in Hb; try discriminate Hb.
  - inv Hb; exact Hle.
  - inversion Hfa as [| ? ? Hv Hfa']; subst; apply (IH vs' (PTree.set id v le) le'); [| exact Hfa' | exact Hb].
    intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.
Local Lemma z4_create_undef : forall b0 ts, tenv_no_blk b0 (create_undef_temps ts).
Proof. induction ts as [| [id ty] r IH]; cbn [create_undef_temps]; intros k v0 Eg; [rewrite PTree.gempty in Eg; discriminate Eg | destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact I | rewrite PTree.gso in Eg by exact Hn; exact (IH _ _ Eg)]]. Qed.
Theorem op_full70_z4_preserves_noblk :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 z4_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hid Hsym b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa.
  set (ge := globalenv lp) in *; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  pose proof z4_all_fns_ok as Hz4; rewrite forallb_forall in Hz4; specialize (Hz4 id0 Hid); rewrite forallb_forall in Hz4.
  assert (Hel : forall e le m0 al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m0 ->
    eval_exprlist ge e le m0 al tys va -> el_z4 id0 al = true -> Forall (val_no_blk b0) va)
    by (intros e le m0 al tys va He Hle Hm0 Hex; induction Hex; intro Hok; [constructor | apply andb_prop in Hok as [H1 H2]; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ H H1) | exact H0] | exact (IHHex H2)]]).
  assert (Hsw : forall ls n, ls_z4 id0 ls = true -> s_z4 id0 (seq_of_labeled_statement (select_switch n ls)) = true).
  { assert (Hsq : forall l, ls_z4 id0 l = true -> s_z4 id0 (seq_of_labeled_statement l) = true) by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
    intros ls n H; apply Hsq; unfold select_switch.
    assert (Hc : forall l, ls_z4 id0 l = true -> ls_z4 id0 (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_z4 id0 l1 = true | None => True end)
      by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
    destruct (Hc ls H); destruct (select_switch_case n ls); assumption. }
  set (P_st := fun (e : env) (le : temp_env) (m0 : mem) (s : statement) (_ : trace) (le' : temp_env) (m1 : mem) (out : outcome) =>
    stmt_no_bi_ext s = true -> s_z4 id0 s = true -> Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ tenv_no_blk b0 le' /\ match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun (m0 : mem) (fd0 : fundef) (va : list val) (_ : trace) (m1 : mem) (vr : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd0) -> Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> Forall (val_no_blk b0) va ->
    Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vr).
  assert (Hmut : forall m0 fd0 va t0 m1 vr, eval_funcall function_entry2 ge m0 fd0 va t0 m1 vr -> P_fc m0 fd0 va t0 m1 vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; auto.
    - intros e le m0 a1 a2 loc ofs bf v2 v m1 Hl Hex Hca Ha _ Hok Hv0 Hm0 He Hle; apply andb_prop in Hok as [H1 H2].
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ Hex H2) Hca) as Hvn.
      pose proof (z4_lval_safe ge id0 b0 e le m0 a1 loc ofs bf Hsym He Hle Hm0 Hl H1) as Hsafe.
      destruct (z4_assign_ok (genv_cenv ge) b0 (typeof a1) m0 loc ofs bf v m1 Hv0 Hm0 Hvn Hsafe Ha) as [Hv1 Hm1]; exact (conj Hv1 (conj Hm1 (conj Hle I))).
    - intros e le m0 id a v Hex _ Hok Hv0 Hm0 He Hle; pose proof (proj1 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ Hex Hok) as Hv.
      split; [exact Hv0 | split; [exact Hm0 | split; [intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)] | exact I]]].
    - intros e le m0 oid a al ta tr cc vf va f0 t0 m1 vr _ _ Hal Hff0 _ _ IH _ Hok Hv0 Hm0 He Hle; apply andb_prop in Hok as [_ Halok].
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f0) by (unfold Genv.find_funct in Hff0; destruct vf; try discriminate Hff0; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff0 | discriminate Hff0]).
      destruct (IH Hfp Hv0 Hm0 (Hel _ _ _ _ _ _ He Hle Hm0 Hal Halok)) as (Hv1 & Hm1 & Hvr).
      split; [exact Hv1 | split; [exact Hm1 | split; [destruct oid as [id|]; cbn [set_opttemp]; [intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)] | exact Hle] | exact I]]].
    - intros e le m0 oid ef al ta va t0 m1 vr Hal Hec Hnb_ef Hok Hv0 Hm0 He Hle.
      assert (Hwl : match ef with EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls | _ => True end) by (destruct ef; cbn [negb] in Hnb_ef; try exact I; discriminate Hnb_ef).
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 (Hel _ _ _ _ _ _ He Hle Hm0 Hal Hok)) as (Hv1 & Hm1 & Hvr & _).
      split; [exact Hv1 | split; [exact Hm1 | split; [destruct oid as [id|]; cbn [set_opttemp]; [intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)] | exact Hle] | exact I]]].
    - intros e le m0 s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnb Hok Hv0 Hm0 He Hle; apply andb_prop in Hnb as [Nb1 Nb2]; apply andb_prop in Hok as [H1 H2]; destruct (IH1 Nb1 H1 Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 Nb2 H2 Hv1 Hm1 He Hle1).
    - intros e le m0 s1 s2 t1 le1 m1 out _ IH _ Hnb Hok Hv0 Hm0 He Hle; exact (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hv0 Hm0 He Hle).
    - intros e le m0 a s1 s2 v1 b1 t0 le' m1 out _ _ _ IH Hnb Hok Hv0 Hm0 He Hle; apply andb_prop in Hnb as [Nb1 Nb2]; apply andb_prop in Hok as [H1a H2]; apply andb_prop in H1a as [_ H1]; destruct b1; [exact (IH Nb1 H1 Hv0 Hm0 He Hle) | exact (IH Nb2 H2 Hv0 Hm0 He Hle)].
    - intros; auto. - intros e le m0 a v Hex _ Hok Hv0 Hm0 He Hle; exact (conj Hv0 (conj Hm0 (conj Hle (proj1 (z4_eval_sound ge id0 b0 e le m0 Hsym He Hle Hm0) _ _ Hex Hok)))).
    - intros; auto. - intros; auto.
    - intros e le m0 s1 s2 t0 le' m1 out1 out _ IH Hstop Hnb Hok Hv0 Hm0 He Hle; destruct (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | inv Hstop; exact Ho1]]].
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hnb Hok Hv0 Hm0 He Hle; apply andb_prop in Hnb as [Nb1 Nb2]; apply andb_prop in Hok as [H1 H2]; destruct (IH1 Nb1 H1 Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 Nb2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | inv Hstop; exact Ho2]]].
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hnb Hok Hv0 Hm0 He Hle; apply andb_prop in Hnb as [Nb1 Nb2]; apply andb_prop in Hok as [H1 H2]; destruct (IH1 Nb1 H1 Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 Nb2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _); exact (IH3 (proj2 (andb_true_iff _ _) (conj Nb1 Nb2)) (proj2 (andb_true_iff _ _) (conj H1 H2)) Hv2 Hm2 He Hle2).
    - intros e le m0 a t0 v n sl le' m1 out _ _ _ IH Hnb Hok Hv0 Hm0 He Hle; cbn [stmt_no_bi_ext] in Hnb; apply andb_prop in Hok as [_ Hls].
      assert (Hsel : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true).
      { assert (Hsq : forall l, ls_no_bi_ext l = true -> stmt_no_bi_ext (seq_of_labeled_statement l) = true) by (induction l; cbn [ls_no_bi_ext stmt_no_bi_ext seq_of_labeled_statement]; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
        apply Hsq; unfold select_switch; assert (Hc : forall l, ls_no_bi_ext l = true -> ls_no_bi_ext (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_no_bi_ext l1 = true | None => True end) by (induction l as [| oz s r IHr]; cbn [ls_no_bi_ext select_switch_default select_switch_case]; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IHr B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn [ls_no_bi_ext]; rewrite A, B; reflexivity | exact Hc] | split; [cbn [ls_no_bi_ext]; rewrite A, B; reflexivity | exact Hc]]). destruct (Hc sl Hnb); destruct (select_switch_case n sl); assumption. }
      destruct (IH Hsel (Hsw sl n Hls) Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | destruct out; exact Ho1]]].
    - intros m0 f0 va t0 e le1 le2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [bf Hff0] Hv0 Hm0 Hfa0.
      destruct (jrb_full70_fn_origin_in_69 lp bf f0 H70 Hff0) as (nm & q & id & Hin_q & Hin_f).
      assert (Hq69 : In q jrb_full_tus) by (replace jrb_full_tus with (map snd (jrb_core_named_tus ++ jrb_full_ng37_named)) by (rewrite map_app; reflexivity); exact (in_map snd _ _ Hin_q)).
      assert (Hnb_f : stmt_no_bi_ext (fn_body f0) = true) by (rewrite forallb_forall in Hnobe; pose proof (Hnobe q Hq69) as Hq; rewrite forallb_forall in Hq; exact (Hq f0 ltac:(apply in_flat_map; exists (id, Gfun (Internal f0)); split; [exact Hin_f | left; reflexivity]))).
      assert (Hz4_f : s_z4 id0 (fn_body f0) = true) by (specialize (Hz4 q Hq69); rewrite forallb_forall in Hz4; exact (Hz4 f0 ltac:(apply in_flat_map; exists (id, Gfun (Internal f0)); split; [exact Hin_f | left; reflexivity]))).
      inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env _ _ _ _, Hbp : bind_parameter_temps _ _ _ = Some _ |- _ =>
        destruct (z4_alloc_vars ge b0 empty_env _ _ _ _ Hv0 Hm0 (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate Eg)) Hal) as (Hv1 & Hm1 & He1);
        destruct (IH Hnb_f Hz4_f Hv1 Hm1 He1 (z4_bind_params b0 _ _ _ _ (z4_create_undef b0 (fn_temps f0)) Hfa0 Hbp)) as (Hv2 & Hm2 & _ & Ho2);
        destruct (z4_free_list b0 _ m2 m3 Hv2 Hm2 Hfr) as [Hv3 Hm3];
        split; [exact Hv3 | split; [exact Hm3 |]]; destruct out as [| | | [[v0 ty0]|]]; cbn [outcome_result_value] in Horv; try contradiction;
        [ destruct (fn_return f0); cbn [outcome_result_value] in Horv; try contradiction; subst vr; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f0); cbn [outcome_result_value] in Horv; try contradiction; subst vr; exact I ] end.
    - intros m0 ef ta tr cc va t0 vr m1 Hec [bf Hff0] Hv0 Hm0 Hfa0; pose proof (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff0) as Hwl.
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 Hfa0) as (Hv1 & Hm1 & Hvr & _); exact (conj Hv1 (conj Hm1 Hvr)). }
  exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.

(* 2. Ptr-Temp Write-Set Engine (Extends `OpTopMarioGeoInputsA` with Local *)
(*    Array-Element Pointers: `seqPlayer = &gSequencePlayers[player]`).    *)
Definition lu_arr_ptr_ok (av : list ident) (e : expr) : bool :=
  match e with
  | Ebinop Oadd (Evar id tv) idx _ => tmi_in_id id av && tmi_is_arr_ty tv && tmi_is_int_ty (typeof idx)
  | Ebinop Oadd (Ederef (Ebinop Oadd (Evar id tv) i1 _) t0) i2 _ =>
      tmi_in_id id av && tmi_is_arr_ty tv && tmi_is_arr_ty t0 && tmi_is_int_ty (typeof i1) && tmi_is_int_ty (typeof i2)
  | _ => false end.
Fixpoint lu_stmt_ok (av ap ff ac : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id rhs => if tmi_in_id id ap then lu_arr_ptr_ok av rhs else true
  | Sassign lhs _ => tmi_lhs_ok av ap ff lhs
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => lu_stmt_ok av ap ff ac a && lu_stmt_ok av ap ff ac b
  | Sswitch _ ls => lu_ls_ok av ap ff ac ls | Slabel _ a => lu_stmt_ok av ap ff ac a
  | Scall optid (Evar fid fty) _ =>
      match optid with Some id => negb (tmi_in_id id ap) | None => true end &&
      match fty with Tfunction _ _ _ => tmi_in_id fid ac | _ => false end
  | _ => false end
with lu_ls_ok (av ap ff ac : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => lu_stmt_ok av ap ff ac a && lu_ls_ok av ap ff ac r end.

Local Lemma lu_arr_ptr_disj : forall (ge : genv) e le m av (W : block -> Z -> Prop) rhs b o,
  lu_arr_ptr_ok av rhs = true -> (forall id bx ty, In id av -> e ! id = Some (bx, ty) -> forall x, ~ W bx x) ->
  (forall id bx, In id av -> Genv.find_symbol ge id = Some bx -> forall x, ~ W bx x) ->
  eval_expr ge e le m rhs (Vptr b o) -> forall x, ~ W b x.
Proof.
  intros ge e le m av W rhs b o Hok He Hs Hv x.
  assert (Hbin : forall (i : expr) t v1 v2 b' o', tmi_is_int_ty (typeof i) = true ->
    (match t with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) ->
    sem_binary_operation ge Oadd v1 t v2 (typeof i) m = Some (Vptr b' o') -> exists o1, v1 = Vptr b' o1).
  { intros i t v1 v2 b' o' Hi Ht Hs0; destruct (typeof i); cbn in Hi; try discriminate;
      destruct t; cbn in Ht; try contradiction; unfold sem_binary_operation, sem_add, classify_add in Hs0;
      try (destruct i0); try (destruct s); cbn in Hs0; unfold sem_add_ptr_int in Hs0;
      destruct v1; destruct v2; cbn [Archi.ptr64] in Hs0; try discriminate; inv Hs0; eauto. }
  assert (Hev_arr : forall id tv o0, eval_expr ge e le m (Evar id tv) (Vptr b o0) -> tmi_is_arr_ty tv = true ->
    (exists ty0, e ! id = Some (b, ty0)) \/ Genv.find_symbol ge id = Some b).
  { intros id tv o0 H0 Ht; destruct tv; cbn [tmi_is_arr_ty] in Ht; try discriminate Ht; inv H0;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [left; eauto | right; eauto] end. }
  destruct rhs; cbn [lu_arr_ptr_ok] in Hok; try discriminate Hok; destruct b0; try discriminate Hok; destruct rhs1; try discriminate Hok.
  - apply andb_true_iff in Hok as [Hia Hi]; apply andb_true_iff in Hia as [Hid Ht]; apply tmi_in_id_spec in Hid.
    inv Hv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    assert (Ht0 : match t0 with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) by (destruct t0; cbn [tmi_is_arr_ty] in Ht; try discriminate Ht; exact I).
    match goal with Hb : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => destruct (Hbin _ _ _ _ _ _ Hi Ht0 Hb) as (o1 & ->) end.
    match goal with He1 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (Hev_arr _ _ _ He1 Ht) as [(ty0 & E) | S]; [exact (He _ _ _ Hid E x) | exact (Hs _ _ Hid S x)] end.
  - destruct rhs1; try discriminate Hok; destruct b0; try discriminate Hok; destruct rhs1_1; try discriminate Hok.
    apply andb_true_iff in Hok as [Hia Hi2]; apply andb_true_iff in Hia as [Hib Hi1]; apply andb_true_iff in Hib as [Hic Ht0]; apply andb_true_iff in Hic as [Hid Ht]; apply tmi_in_id_spec in Hid.
    inv Hv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    assert (Htm : match typeof (Ederef (Ebinop Oadd (Evar i t2) rhs1_2 t1) t0) with Tpointer _ _ | Tarray _ _ _ => True | _ => False end)
      by (cbn [typeof]; destruct t0; cbn [tmi_is_arr_ty] in Ht0; try discriminate Ht0; exact I).
    match goal with Hb : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ => destruct (Hbin _ _ _ _ _ _ Hi2 Htm Hb) as (o1 & Hmid) end.
    match goal with Hx : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => rewrite Hmid in Hx; inv Hx;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [destruct t0; cbn [tmi_is_arr_ty] in Ht0; try discriminate Ht0; cbn [access_mode] in *; discriminate | | destruct t0; cbn [tmi_is_arr_ty] in Ht0; try discriminate Ht0; cbn [access_mode] in *; discriminate | match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end] end;
      match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end end.
    match goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hx; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    assert (Ht2 : match t2 with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) by (destruct t2; cbn [tmi_is_arr_ty] in Ht; try discriminate Ht; exact I).
    match goal with Hb : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ => destruct (Hbin _ _ _ _ _ _ Hi1 Ht2 Hb) as (o2 & Hv1); subst end.
    match goal with He1 : eval_expr _ _ _ _ (Evar _ _) (Vptr _ _) |- _ => destruct (Hev_arr _ _ _ He1 Ht) as [(ty0 & E) | S]; [exact (He _ _ _ Hid E x) | exact (Hs _ _ Hid S x)] end.
Qed.

Lemma lu_eval_funcall_ptr_writes_ok :
  forall (ge : genv) m (f : Clight.function) vargs t m' vres av ap ff ac (W : block -> Z -> Prop),
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    lu_stmt_ok av ap ff ac (fn_body f) = true ->
    forallb (fun id => negb (tmi_in_id id (map fst (fn_vars f)))) ac = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall le0 id b o, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
       In id ap -> le0 ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid b fd va t0 m0 m1 vr, In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr -> Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m f vargs t m' vres av ap ff ac W Hfc Hok Hnl_b Hval Hsym Hptr Hcall.
  assert (Hsel : forall n ls, lu_ls_ok av ap ff ac ls = true -> lu_stmt_ok av ap ff ac (seq_of_labeled_statement (select_switch n ls)) = true).
  { assert (Hsq : forall l, lu_ls_ok av ap ff ac l = true -> lu_stmt_ok av ap ff ac (seq_of_labeled_statement l) = true) by (induction l; cbn; auto; intro H; apply andb_true_iff in H as [A B]; rewrite A, (IHl B); reflexivity).
    intros n ls H; apply Hsq; unfold select_switch; assert (Hc : forall l, lu_ls_ok av ap ff ac l = true -> lu_ls_ok av ap ff ac (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => lu_ls_ok av ap ff ac l1 = true | None => True end) by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_true_iff in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]). destruct (Hc ls H); destruct (select_switch_case n ls); assumption. }
  assert (Hexec : forall e le m0 s t0 le' m1 out, exec_stmt function_entry2 ge e le m0 s t0 le' m1 out ->
    lu_stmt_ok av ap ff ac s = true -> (forall b o, W b o -> Mem.valid_block m0 b) ->
    (forall id b ty, In id av -> e ! id = Some (b, ty) -> forall o, ~ W b o) ->
    (forall id b o, In id ap -> le ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid, In fid ac -> e ! fid = None) -> Mem.unchanged_on W m0 m1 /\ (forall id b o, In id ap -> le' ! id = Some (Vptr b o) -> forall x, ~ W b x)).
  { intros e le m0 s t0 le' m1 out He; induction He; intros Hk Hv Henv Hp Hnl; cbn [lu_stmt_ok] in Hk; try discriminate; try (split; [apply Mem.unchanged_on_refl | exact Hp]).
    - unfold tmi_lhs_ok in Hk; apply andb_true_iff in Hk as [Hbv Hlhs].
      assert (Hd : forall x, ~ W loc x) by (eapply tmi_lhs_write_disjoint_W; [unfold tmi_lhs_ok; rewrite Hbv, Hlhs; reflexivity | exact Henv | exact Hsym | exact Hp | exact H]).
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
        [split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hd i Hw)] | exact Hp]
        | unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end
        | match goal with Hs : context [store_bitfield] |- _ => inv Hs end; split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hd i Hw)] | exact Hp]].
    - split; [apply Mem.unchanged_on_refl | intros id0 b0 o0 Hi Hl x].
      destruct (peq id0 id) as [-> | Hn]; [rewrite PTree.gss in Hl; inv Hl; rewrite (proj2 (tmi_in_id_spec id ap) Hi) in Hk; eapply lu_arr_ptr_disj; [exact Hk | exact Henv | exact Hsym | exact H] | rewrite PTree.gso in Hl by exact Hn; exact (Hp _ _ _ Hi Hl x)].
    - destruct a; try discriminate; destruct t1; try (rewrite andb_false_r in Hk; discriminate).
      apply andb_true_iff in Hk as [Hopt Hfid]; apply tmi_in_id_spec in Hfid.
      match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with E : e ! _ = Some _ |- _ => rewrite (Hnl _ Hfid) in E; discriminate end |] end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
      split; [eapply Hcall; [exact Hfid | eassumption | eassumption | exact Hv | eassumption] | intros id0 b0 o0 Hi Hl; destruct optid; cbn [set_opttemp] in Hl; [rewrite PTree.gso in Hl; [exact (Hp _ _ _ Hi Hl) | intro E; subst; apply negb_true_iff in Hopt; rewrite (proj2 (tmi_in_id_spec _ ap) Hi) in Hopt; discriminate] | exact (Hp _ _ _ Hi Hl)]].
    - apply andb_true_iff in Hk as [H1 H2]; destruct (IHHe1 H1 Hv Henv Hp Hnl) as [Hu1 Hp1]; destruct (IHHe2 H2 (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv b o Hw)) Henv Hp1 Hnl) as [Hu2 Hp2]; exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Hp2).
    - exact (IHHe (proj1 (proj1 (andb_true_iff _ _) Hk)) Hv Henv Hp Hnl).
    - apply andb_true_iff in Hk as [H1 H2]; destruct b; [exact (IHHe H1 Hv Henv Hp Hnl) | exact (IHHe H2 Hv Henv Hp Hnl)].
    - exact (IHHe (proj1 (proj1 (andb_true_iff _ _) Hk)) Hv Henv Hp Hnl).
    - apply andb_true_iff in Hk as [H1 H2]; destruct (IHHe1 H1 Hv Henv Hp Hnl) as [Hu1 Hp1]; destruct (IHHe2 H2 (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv b o Hw)) Henv Hp1 Hnl) as [Hu2 Hp2]; exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Hp2).
    - apply andb_true_iff in Hk as [H1 H2]; destruct (IHHe1 H1 Hv Henv Hp Hnl) as [Hu1 Hp1]; destruct (IHHe2 H2 (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv b o Hw)) Henv Hp1 Hnl) as [Hu2 Hp2]; destruct (IHHe3 (proj2 (andb_true_iff _ _) (conj H1 H2)) (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu2 (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv b o Hw))) Henv Hp2 Hnl) as [Hu3 Hp3]; exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)) Hp3).
    - exact (IHHe (Hsel _ _ Hk) Hv Henv Hp Hnl). }
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  destruct (tmi_alloc_vars_fresh_unch _ _ _ _ _ _ W Hal0 Hval) as [Hu_a He_a].
  assert (Hnl : forall fid, In fid ac -> e ! fid = None) by (intros fid Hf; eapply (tmi_alloc_vars_dom _ _ _ _ _ _ fid Hal0 (PTree.gempty _ fid)); rewrite forallb_forall in Hnl_b; pose proof (Hnl_b fid Hf) as Hb0; apply negb_true_iff in Hb0; intro Hin; rewrite (proj2 (tmi_in_id_spec fid _) Hin) in Hb0; discriminate).
  assert (Hfr : forall id b ty, e ! id = Some (b, ty) -> forall o, ~ W b o) by (intros id b ty H0 o Hw; destruct (He_a _ _ _ H0) as [Hm | Hnf]; [rewrite PTree.gempty in Hm; discriminate | exact (Hnf (Hval b o Hw))]).
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hbt into Hbt0 end.
  destruct (Hexec _ _ _ _ _ _ _ _ Hb0 Hok (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu_a (Hval b o Hw)) (fun id b ty _ He => Hfr id b ty He) (fun id b o Hi Hl => Hptr _ id b o Hbt0 Hi Hl) Hnl) as [Hu_b _].
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => exact (Mem.unchanged_on_trans _ _ _ _ Hu_a (Mem.unchanged_on_trans _ _ _ _ Hu_b (tmi_free_blocks_of_env_unch ge _ _ _ W Hfr Hf))) end.
Qed.

