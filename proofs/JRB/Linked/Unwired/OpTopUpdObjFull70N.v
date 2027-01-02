(* OpTopUpdObjFull70N.v -- Discharges `sObjectListUpdateOrder` initial/RO bytes *)
(* and `spawn_object.f_unload_object` preservation for `OpTopUpdObjFull70M`.   *)
(* ZERO `Admitted`, ZERO custom axioms.                                        *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor spawn_object graph_node audio_external.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopROTables70 OpTopUpdObjFull70A OpTopUpdObjFull70G OpTopUpdObjFull70J2 OpTopUpdObjFull70L OpTopUpdObjFull70M.
Local Open Scope Z_scope.

(* 1. `sObjectListUpdateOrder` initial bytes and 70-TU RO preservation. *)

Definition udo_update_order_list : list Z := [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1].

Definition updateOrder_intact (m : mem) (b_ord : block) : Prop :=
  forall k z, nth_error udo_update_order_list k = Some z ->
    Mem.load Mint8signed m b_ord (Z.of_nat k) = Some (Vint (Int.repr z)).

Local Lemma udo_load_init_int8s : forall (ge : Genv.t fundef type) zs m b base,
  Forall (fun z => Int.sign_ext 8 (Int.repr z) = Int.repr z) zs ->
  Genv.load_store_init_data ge m b base (map (fun z => Init_int8 (Int.repr z)) zs) ->
  forall k z, nth_error zs k = Some z ->
    Mem.load Mint8signed m b (base + Z.of_nat k) = Some (Vint (Int.repr z)).
Proof.
  intros ge zs; induction zs as [| z0 rest IH]; intros m b base Hse Hls k z Hnth; [destruct k; discriminate |].
  inv Hse; cbn [map Genv.load_store_init_data] in Hls; destruct Hls as [H0 Hrest].
  destruct k as [| k']; cbn in Hnth.
  - inv Hnth; replace (base + Z.of_nat 0) with base by lia.
    pose proof (Mem.load_int8_signed_unsigned m b base) as Hs; rewrite H0 in Hs; cbn in Hs.
    rewrite Int.sign_ext_zero_ext in Hs by lia; match goal with E : Int.sign_ext 8 _ = _ |- _ => rewrite E in Hs end; exact Hs.
  - replace (base + Z.of_nat (S k')) with ((base + 1) + Z.of_nat k') by lia.
    exact (IH m b (base + 1) ltac:(assumption) Hrest k' z Hnth).
Qed.

Theorem full70_init_mem_updateOrder_intact :
  forall lp m_init b_ord,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._sObjectListUpdateOrder = Some b_ord ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    updateOrder_intact m_init b_ord.
Proof.
  intros lp m_init b_ord H70 Sord Hinit.
  assert (Hdm : (prog_defmap object_list_processor.prog) ! object_list_processor._sObjectListUpdateOrder =
                Some (Gvar object_list_processor.v_sObjectListUpdateOrder))
    by (vm_cast_no_check (eq_refl (Some (@Gvar fundef type object_list_processor.v_sObjectListUpdateOrder)))).
  destruct (linkorder_resolves_gvar_definite lp object_list_processor.prog
              object_list_processor._sObjectListUpdateOrder object_list_processor.v_sObjectListUpdateOrder
              (po70_LO_olp lp H70) Hdm eq_refl) as (bo' & So' & Hdef).
  rewrite Sord in So'; inv So'.
  assert (Hvi : Genv.find_var_info (Genv.globalenv (program_of_program lp)) bo' =
                Some object_list_processor.v_sObjectListUpdateOrder)
    by (unfold Genv.find_var_info; exact (eq_trans (f_equal (fun o => match o with Some (Gvar v) => Some v | _ => None end) Hdef) eq_refl)).
  destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (_ & _ & Hls & _); specialize (Hls eq_refl).
  destruct uo70_debug_and_update_order_static_audits as (_ & _ & _ & _ & _ & _ & _ & Hinit_eq).
  rewrite Hinit_eq in Hls; intros k z Hnth; replace (Z.of_nat k) with (0 + Z.of_nat k) by lia.
  exact (udo_load_init_int8s _ udo_update_order_list m_init bo' 0
           ltac:(unfold udo_update_order_list; repeat constructor; vm_compute; reflexivity) Hls k z Hnth).
Qed.

Theorem full70_ro_preserves_updateOrder_intact :
  forall lp b_save bm b_pool b_ord b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) object_list_processor._sObjectListUpdateOrder = Some b_ord ->
    Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b_ord -> spec_mem_no_blk b_ord m -> Forall (spec_val_no_blk b_ord) vargs ->
    updateOrder_intact m b_ord ->
    Mem.valid_block m' b_ord /\ spec_mem_no_blk b_ord m' /\ updateOrder_intact m' b_ord.
Proof.
  intros lp b_save bm b_pool b_ord b fd m vargs t m' vres H70 Habi Sord Hff Hfc Hvb Hm Hfa Hint.
  destruct uo70_debug_and_update_order_static_audits as (_ & _ & Hord_tb & _).
  destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool
              object_list_processor._sObjectListUpdateOrder b_ord H70 Habi Sord Hord_tb
              b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa) as (Vb' & Nm' & _ & Unch).
  refine (conj Vb' (conj Nm' (fun k z Hnth => _))).
  eapply Mem.load_unchanged_on; [exact Unch | intros; reflexivity | exact (Hint k z Hnth)].
Qed.

(* 2. Preservation predicate & generic store/audio helpers. *)

Definition udo_range_disj (P : block -> Z -> Prop) (b : block) (lo hi : Z) : Prop :=
  forall i, lo <= i < hi -> ~ P b i.

Definition udo_ptr4_disj (P : block -> Z -> Prop) (b : block) (o : ptrofs) (ofs : Z) : Prop :=
  udo_range_disj P b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr ofs)))
                     (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr ofs)) + 4).

Definition udo_gn_disj (P : block -> Z -> Prop) (b : block) (o : ptrofs) : Prop :=
  udo_ptr4_disj P b o 4 /\ udo_ptr4_disj P b o 8 /\ udo_ptr4_disj P b o 12 /\ udo_ptr4_disj P b o 16.

Inductive doc_chain_k_node (b_pool : block) (omobj : Z) (m : mem) (sent : block * ptrofs)
  : nat -> block -> ptrofs -> block -> ptrofs -> Prop :=
| dckn_here : forall k b o b' o', doc_aligned_obj b_pool omobj b o ->
    Mem.load Mptr m b (Ptrofs.unsigned o + 96) = Some (Vptr b' o') ->
    doc_chain_k b_pool omobj m sent k b' o' ->
    doc_chain_k_node b_pool omobj m sent (S k) b o b o
| dckn_step : forall k b o b' o' bt ot, doc_aligned_obj b_pool omobj b o ->
    Mem.load Mptr m b (Ptrofs.unsigned o + 96) = Some (Vptr b' o') ->
    doc_chain_k_node b_pool omobj m sent k b' o' bt ot ->
    doc_chain_k_node b_pool omobj m sent (S k) b o bt ot.

Definition udo_unload_keep (b_pool b_ol b_ord : block) (omobj : Z)
    (m0 : mem) (sent : block * ptrofs) (k0 : nat) (b_n : block) (o_n : ptrofs)
    (b : block) (o : Z) : Prop :=
  udo_safe b_pool b_ol b_ord omobj b o \/
  exists bt ot, doc_chain_k_node b_pool omobj m0 sent k0 b_n o_n bt ot /\
    b = bt /\ Ptrofs.unsigned ot + 96 <= o < Ptrofs.unsigned ot + 100.

Local Lemma udo_keep_preserves_chain : forall bp bo br om m0 m1 sent k0 bn on,
  Mem.unchanged_on (udo_unload_keep bp bo br om m0 sent k0 bn on) m0 m1 ->
  doc_chain_k bp om m0 sent k0 bn on -> doc_chain_k bp om m1 sent k0 bn on.
Proof.
  intros bp bo br om m0 m1 sent k0 bn on Hu Hch.
  assert (Hsub : forall k b o,
    (forall bt ot, doc_chain_k_node bp om m0 sent k b o bt ot -> doc_chain_k_node bp om m0 sent k0 bn on bt ot) ->
    doc_chain_k bp om m0 sent k b o -> doc_chain_k bp om m1 sent k b o).
  { intros k b o Hinc Hc; induction Hc; [apply dck_nil |].
    eapply dck_cons; [exact H | | exact (IHHc (fun bt ot Hn => Hinc bt ot (dckn_step _ _ _ _ _ _ _ _ _ _ _ H H0 Hn)))].
    eapply Mem.load_unchanged_on; [exact Hu | | exact H0].
    intros i Hi; right; exists b, o; split; [exact (Hinc b o (dckn_here _ _ _ _ _ _ _ _ _ H H0 Hc)) |].
    change (size_chunk Mptr) with 4 in Hi; split; [reflexivity | lia]. }
  exact (Hsub k0 bn on (fun _ _ H => H) Hch).
Qed.

Local Lemma udo_keep_disj_aligned : forall bp bo br om m0 sent k0 bn on o lo hi,
  bp <> bo -> bp <> br -> (Ptrofs.unsigned o - om) mod 608 = 0 ->
  0 <= lo -> hi <= 608 -> (hi <= 96 \/ 100 <= lo) -> (hi <= 308 \/ 312 <= lo) ->
  udo_range_disj (udo_unload_keep bp bo br om m0 sent k0 bn on) bp (Ptrofs.unsigned o + lo) (Ptrofs.unsigned o + hi).
Proof.
  intros bp bo br om m0 sent k0 bn on o lo hi Hpo Hpr Hm Hlo Hhi H96 H308 i Hi Hk.
  assert (Hmid : (i - om) mod 608 = i - Ptrofs.unsigned o)
    by (replace (i - om) with ((Ptrofs.unsigned o - om) + (i - Ptrofs.unsigned o)) by lia;
        rewrite Z.add_mod, Hm, Z.add_0_l, Z.mod_mod, Z.mod_small by lia; reflexivity).
  destruct Hk as [[E | [E | [_ H3]]] | (bt & ot & Hnode & _ & Hot)]; [exact (Hpo E) | exact (Hpr E) | |].
  - assert ((i - om) mod 608 = i - om) by (replace (i - om) with (308 + (i - (om + 308))) by lia; rewrite Z.mod_small; lia); lia.
  - assert (Hal : doc_aligned_obj bp om bt ot) by (clear -Hnode; induction Hnode; [exact H | exact IHHnode]).
    destruct Hal as (_ & Hmt & _).
    assert ((i - om) mod 608 = i - Ptrofs.unsigned ot)
      by (replace (i - om) with ((Ptrofs.unsigned ot - om) + (i - Ptrofs.unsigned ot)) by lia;
          rewrite Z.add_mod, Hmt, Z.add_0_l, Z.mod_mod, Z.mod_small by lia; reflexivity); lia.
Qed.

Local Lemma udo_assign_step : forall (P : block -> Z -> Prop) ce ch ty m b o v m' bp,
  access_mode ty = By_value ch -> udo_range_disj P b (Ptrofs.unsigned o) (Ptrofs.unsigned o + size_chunk ch) ->
  assign_loc ce ty m b o Full v m' -> Mem.valid_block m bp -> Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros P ce ch ty m b o v m' bp Ham Hdis Ha Hv; inv Ha; [| congruence].
  rewrite Ham in H; inv H; split;
    [eapply Mem.store_valid_block_1; eassumption | eapply Mem.store_unchanged_on; [exact H0 | exact Hdis]].
Qed.

Fixpoint udo_ptr_root_ok (gids tids : list ident) (e : expr) : bool :=
  match e with
  | Evar id (Tarray _ _ _) => existsb (Pos.eqb id) gids
  | Etempvar id _ => existsb (Pos.eqb id) tids
  | Ederef a (Tarray _ _ _) => udo_ptr_root_ok gids tids a
  | Ebinop Oadd a _ _ =>
      match typeof a with Tpointer _ _ | Tarray _ _ _ => udo_ptr_root_ok gids tids a | _ => false end
  | _ => false
  end.

Fixpoint udo_lhs_root_ok (gids tids : list ident) (e : expr) : bool :=
  match e with
  | Evar id _ => existsb (Pos.eqb id) gids
  | Efield a _ _ => udo_lhs_root_ok gids tids a
  | Ederef a _ => udo_ptr_root_ok gids tids a
  | _ => false
  end.

Fixpoint udo_stmt_ok (gids tids cids : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (existsb (Pos.eqb id) tids)
  | Sassign lhs _ => udo_lhs_root_ok gids tids lhs
  | Scall opt (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) cids && match opt with Some id => negb (existsb (Pos.eqb id) tids) | None => true end
  | Scall _ _ _ | Sbuiltin _ _ _ _ | Sgoto _ | Sswitch _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => udo_stmt_ok gids tids cids s1 && udo_stmt_ok gids tids cids s2
  | Slabel _ s1 => udo_stmt_ok gids tids cids s1
  end.

Definition udo_audio_globals : list ident :=
  [audio_external._sSoundBanks; audio_external._sSoundBanksThatLowerBackgroundMusic; audio_external._gSequencePlayers].

Lemma udo_audio_static_ok :
  udo_stmt_ok udo_audio_globals [] [audio_external._update_background_music_after_sound] (fn_body audio_external.f_stop_sounds_from_source) = true /\
  udo_stmt_ok udo_audio_globals [] [audio_external._begin_background_music_fade] (fn_body audio_external.f_update_background_music_after_sound) = true /\
  udo_stmt_ok udo_audio_globals [] [audio_external._seq_player_fade_to_normal_volume; audio_external._seq_player_fade_to_target_volume] (fn_body audio_external.f_begin_background_music_fade) = true /\
  udo_stmt_ok [] [audio_external._seqPlayer] [] (match fn_body audio_external.f_seq_player_fade_to_normal_volume with Ssequence _ r => r | _ => Sskip end) = true /\
  udo_stmt_ok [] [audio_external._seqPlayer] [] (match fn_body audio_external.f_seq_player_fade_to_target_volume with Ssequence _ r => r | _ => Sskip end) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Lemma udo_lhs_root_blk : forall (ge : genv) le m gids tids (b_ok : block -> Prop) a b o bf,
  (forall id, In id gids -> forall bg, Genv.find_symbol ge id = Some bg -> b_ok bg) ->
  (forall id, In id tids -> forall bt ot, le ! id = Some (Vptr bt ot) -> b_ok bt) ->
  udo_lhs_root_ok gids tids a = true -> eval_lvalue ge empty_env le m a b o bf -> b_ok b.
Proof.
  intros ge le m gids tids b_ok a b o bf Hg Ht.
  assert (Hptr : forall e bx ox, udo_ptr_root_ok gids tids e = true -> eval_expr ge empty_env le m e (Vptr bx ox) -> b_ok bx).
  { induction e; intros bx ox Hok Hv; cbn in Hok; try discriminate.
    - destruct t; try discriminate.
      inv Hv; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
      apply existsb_exists in Hok as (id0 & Hin & Eq); apply Pos.eqb_eq in Eq; subst;
      match goal with Hgs : Genv.find_symbol _ _ = Some _ |- _ => exact (Hg _ Hin _ Hgs) end.
    - inv Hv; try (match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end).
      apply existsb_exists in Hok as (id0 & Hin & Eq); apply Pos.eqb_eq in Eq; subst;
      match goal with Hls : le ! _ = Some _ |- _ => exact (Ht _ Hin _ _ Hls) end.
    - destruct t; try discriminate.
      inv Hv; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
      exact (IHe _ _ Hok ltac:(eassumption)).
    - destruct b0; try discriminate.
      destruct (typeof e1) eqn:Et1; try discriminate;
      destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hv) as (v1 & v2 & Hv1 & _ & Hbo);
      unfold sem_binary_operation, sem_add in Hbo;
      replace (classify_add (typeof e1) (typeof e2)) with
        match typeconv (typeof e2) with Tint _ si _ => add_case_pi t0 si | Tlong _ _ => add_case_pl t0 | _ => add_default end in Hbo
        by (unfold classify_add; rewrite Et1; cbn [typeconv remove_attributes]; reflexivity);
      destruct (typeconv (typeof e2)); cbn [sem_add_ptr_int sem_add_ptr_long] in Hbo;
        try (unfold sem_binarith in Hbo;
             repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x end; discriminate);
        destruct v1; destruct v2; cbn in Hbo; try discriminate;
        inv Hbo; exact (IHe1 _ _ Hok Hv1). }
  clear -Hg Ht Hptr; revert b o bf; induction a; intros b1 o1 bf1 Hok Hl; cbn in Hok; try discriminate; inv Hl;
    try (rewrite PTree.gempty in *; discriminate).
  - apply existsb_exists in Hok as (id0 & Hin & Eq); apply Pos.eqb_eq in Eq; subst;
    match goal with Hgs : Genv.find_symbol _ _ = Some _ |- _ => exact (Hg _ Hin _ Hgs) end.
  - exact (Hptr _ _ _ Hok ltac:(eassumption)).
  - inv H2; try (cbn in Hok; discriminate); try (cbn in H3; discriminate).
    rewrite H3 in H0; inv H0; cbn [access_mode] in *; try discriminate; [exact (IHa _ _ _ Hok H) | inv H1].
  - inv H2; try (cbn in Hok; discriminate); try (cbn in H3; discriminate).
    rewrite H3 in H0; inv H0; cbn [access_mode] in *; try discriminate; [exact (IHa _ _ _ Hok H) | inv H1].
Qed.

Local Lemma udo_exec_stmt_ok : forall (ge : genv) P bp gids tids cids,
  (forall id, In id gids -> forall bg, Genv.find_symbol ge id = Some bg -> forall i, ~ P bg i) ->
  (forall fid, In fid cids -> exists bf fn, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some (Internal fn) /\
    (forall m0 va t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 ge m0 (Internal fn) va t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1)) ->
  forall e le m s t le' m' out, e = empty_env -> Mem.valid_block m bp ->
    (forall id, In id tids -> forall bt ot, le ! id = Some (Vptr bt ot) -> forall i, ~ P bt i) ->
    udo_stmt_ok gids tids cids s = true -> exec_stmt function_entry2 ge e le m s t le' m' out ->
    t = E0 /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m' /\
    (forall id, In id tids -> forall bt ot, le' ! id = Some (Vptr bt ot) -> forall i, ~ P bt i).
Proof.
  intros ge P bp gids tids cids Hg Hc e le m s t le' m' out He Hv Ht Hok Hx.
  revert He Hv Ht Hok; induction Hx; intros -> Hv Ht Hok; cbn in Hok; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H end.
  1: { exact (conj eq_refl (conj Hv (conj (Mem.unchanged_on_refl _ _) Ht))). }
  1: { match goal with Hl : eval_lvalue _ _ _ _ _ ?bl _ _ |- _ =>
      assert (Hnb : forall i, ~ P bl i) by exact (udo_lhs_root_blk ge le m gids tids (fun bx => forall i, ~ P bx i) _ _ _ _ Hg Ht Hok Hl) end.
    assert (Hau : Mem.valid_block m' bp /\ Mem.unchanged_on P m m').
    { match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
        try (match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
        unfold Mem.storev in *;
        first [ match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ =>
                  split; [eapply Mem.store_valid_block_1; [exact Hs | exact Hv] | eapply Mem.store_unchanged_on; [exact Hs | intros i _; exact (Hnb i)]] end
              | match goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ =>
                  split; [eapply Mem.storebytes_valid_block_1; [exact Hs | exact Hv] | eapply Mem.storebytes_unchanged_on; [exact Hs | intros i _; exact (Hnb i)]] end ]. }
    exact (conj eq_refl (conj (proj1 Hau) (conj (proj2 Hau) Ht))). }
  1: { apply negb_true_iff in Hok; split; [reflexivity | split; [exact Hv | split; [apply Mem.unchanged_on_refl |]]].
    intros id0 Hin bt ot Hl; rewrite PTree.gso in Hl; [exact (Ht _ Hin _ _ Hl) | intro E; rewrite E in Hin; rewrite (proj2 (existsb_exists _ _) (ex_intro _ _ (conj Hin (Pos.eqb_refl _)))) in Hok; discriminate]. }
  1: { destruct a; try discriminate; destruct t0; try discriminate; cbn in Hok;
      repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H end;
      match goal with Hex : existsb _ cids = true |- _ => apply existsb_exists in Hex as (fid & Hin & Eq); apply Pos.eqb_eq in Eq; subst fid end.
    destruct (Hc _ Hin) as (bf & fn & Hsf & Hff & Hcal).
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hl) as (Hgs & -> & ->); rewrite Hsf in Hgs; inv Hgs end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try congruence end.
    match goal with E : Genv.find_funct _ _ = Some ?f0 |- _ => match f0 with Internal _ => fail 1 | _ => rewrite Hff in E; inv E end end.
    match goal with Hfc0 : eval_funcall _ _ _ _ _ _ _ _ |- _ => revert Hfc0 end.
    intro Hfc0; destruct (Hcal _ _ _ _ _ Hv Hfc0) as (-> & Hv' & Hu).
    split; [reflexivity | split; [exact Hv' | split; [exact Hu |]]].
    destruct optid as [id_r |]; cbn [set_opttemp]; [| exact Ht].
    match goal with Hnb : negb _ = true |- _ =>
      apply negb_true_iff in Hnb; intros id0 Hin0 bt ot Hl; rewrite PTree.gso in Hl;
      [exact (Ht _ Hin0 _ _ Hl) | intro E; rewrite E in Hin0; rewrite (proj2 (existsb_exists _ _) (ex_intro _ _ (conj Hin0 (Pos.eqb_refl _)))) in Hnb; discriminate] end. }
  all: try exact (conj eq_refl (conj Hv (conj (Mem.unchanged_on_refl _ _) Ht)));
       try exact (IHHx eq_refl Hv Ht ltac:(assumption));
       try (destruct b; exact (IHHx eq_refl Hv Ht ltac:(assumption)));
       match goal with
       | H1 : _ -> _ -> _ -> _ -> _ /\ _ /\ _ /\ _,
         H2 : _ -> _ -> _ -> _ -> _ /\ _ /\ _ /\ _,
         H3 : _ -> _ -> _ -> _ -> _ /\ _ /\ _ /\ _ |- _ =>
           destruct (H1 eq_refl Hv Ht ltac:(assumption)) as (-> & Hv1 & Hu1 & Ht1);
           destruct (H2 eq_refl Hv1 Ht1 ltac:(assumption)) as (-> & Hv2 & Hu2 & Ht2);
           destruct (H3 eq_refl Hv2 Ht2 ltac:(cbn; apply andb_true_iff; split; assumption)) as (-> & Hv3 & Hu3 & Ht3);
           rewrite !E0_left;
           exact (conj eq_refl (conj Hv3 (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)) Ht3)))
       | H1 : _ -> _ -> _ -> _ -> _ /\ _ /\ _ /\ _,
         H2 : _ -> _ -> _ -> _ -> _ /\ _ /\ _ /\ _ |- _ =>
           destruct (H1 eq_refl Hv Ht ltac:(assumption)) as (-> & Hv1 & Hu1 & Ht1);
           destruct (H2 eq_refl Hv1 Ht1 ltac:(assumption)) as (-> & Hv2 & Hu2 & Ht2);
           rewrite !E0_left;
           exact (conj eq_refl (conj Hv2 (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Ht2)))
       end.
Qed.

Local Lemma udo_seq_fn_safe : forall lp P bp b_sp fn,
  Genv.find_symbol (globalenv lp) audio_external._gSequencePlayers = Some b_sp -> (forall i, ~ P b_sp i) ->
  (fn = audio_external.f_seq_player_fade_to_normal_volume \/ fn = audio_external.f_seq_player_fade_to_target_volume) ->
  forall m va t m' vr, Mem.valid_block m bp -> eval_funcall function_entry2 (globalenv lp) m (Internal fn) va t m' vr ->
    t = E0 /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros lp P bp b_sp fn Ssp Hnsp Hfn m va t m' vr Hv Hfc; destruct udo_audio_static_ok as (_ & _ & _ & Hn & Ht_ok).
  assert (Hrun : forall rhs rest,
    udo_stmt_ok [] [audio_external._seqPlayer] [] rest = true ->
    (forall le0 m0 v, eval_expr (globalenv lp) empty_env le0 m0 rhs v -> forall bt ot, v = Vptr bt ot -> forall i, ~ P bt i) ->
    forall le0 le' out, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Ssequence (Sset audio_external._seqPlayer rhs) rest) t le' m' out ->
    t = E0 /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m').
  { intros rhs rest Hrok Hr le0 le' out Hx.
    inv Hx; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ rhs ?vx |- _ =>
      assert (Ht0 : forall id, In id [audio_external._seqPlayer] -> forall bt ot, (PTree.set audio_external._seqPlayer vx le0) ! id = Some (Vptr bt ot) -> forall i, ~ P bt i)
        by (intros id [<- | []] bt ot Hl; rewrite PTree.gss in Hl; inv Hl; exact (Hr _ _ _ He _ _ eq_refl)) end.
    match goal with Hrest : exec_stmt _ _ _ _ _ rest _ _ _ _ |- _ =>
      eapply (udo_exec_stmt_ok (globalenv lp) P bp [] [audio_external._seqPlayer] []) in Hrest;
      [destruct Hrest as (-> & Hv1 & Hu1 & _); rewrite !E0_left; exact (conj eq_refl (conj Hv1 Hu1))
      | intros ? [] | intros ? [] | reflexivity | exact Hv | exact Ht0 | exact Hrok] end. }
  assert (Hsp_rhs : forall pl le0 m0 v,
    eval_expr (globalenv lp) empty_env le0 m0
      (Ebinop Oadd (Evar audio_external._gSequencePlayers (tarray (Tstruct audio_external._SequencePlayer noattr) 3))
        (Etempvar pl tint) (tptr (Tstruct audio_external._SequencePlayer noattr))) v ->
    forall bt ot, v = Vptr bt ot -> forall i, ~ P bt i).
  { intros pl le0 m0 v He bt ot ->.
    destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & _ & Hbo).
    inv Hv1; match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hl0) as (Hgs & -> & ->); rewrite Ssp in Hgs; inv Hgs end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try congruence end.
    cbn [typeof sem_binary_operation sem_add] in Hbo; unfold sem_add_ptr_int in Hbo;
    destruct v2; cbn in Hbo; try discriminate; inv Hbo; exact Hnsp. }
  destruct Hfn as [-> | ->]; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    cbn [audio_external.f_seq_player_fade_to_normal_volume audio_external.f_seq_player_fade_to_target_volume fn_vars fn_body] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end;
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end;
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      first [ exact (Hrun _ _ Hn (Hsp_rhs _) _ _ _ Hx) | exact (Hrun _ _ Ht_ok (Hsp_rhs _) _ _ _ Hx) ] end.
Qed.

Lemma udo_stop_sounds_safe : forall lp P bp b_sb b_sbl b_sp m va t m' vr,
  jrb_linked_full_70 lp ->
  Genv.find_symbol (globalenv lp) audio_external._sSoundBanks = Some b_sb ->
  Genv.find_symbol (globalenv lp) audio_external._sSoundBanksThatLowerBackgroundMusic = Some b_sbl ->
  Genv.find_symbol (globalenv lp) audio_external._gSequencePlayers = Some b_sp ->
  (forall i, ~ P b_sb i) -> (forall i, ~ P b_sbl i) -> (forall i, ~ P b_sp i) -> Mem.valid_block m bp ->
  eval_funcall function_entry2 (globalenv lp) m (Internal audio_external.f_stop_sounds_from_source) va t m' vr ->
  t = E0 /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros lp P bp b_sb b_sbl b_sp m va t m' vr H70 Ssb Ssbl Ssp Nsb Nsbl Nsp Hv Hfc.
  pose proof (po70_LO_ae lp H70) as Lae; destruct udo_audio_static_ok as (Hst & Hup & Hbg & _).
  assert (Hg : forall id, In id udo_audio_globals -> forall bg, Genv.find_symbol (globalenv lp) id = Some bg -> forall i, ~ P bg i)
    by (intros id [<- | [<- | [<- | []]]] bg Hgs; rewrite ?Ssb, ?Ssbl, ?Ssp in Hgs; inv Hgs; assumption).
  Local Ltac step_ae ok Hg Hcal :=
    intros m0 va0 t0 m1 vr0 Hv0 Hfc0; inv Hfc0; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    cbn [audio_external.f_begin_background_music_fade audio_external.f_update_background_music_after_sound audio_external.f_stop_sounds_from_source fn_vars fn_body] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end;
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end;
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      eapply (udo_exec_stmt_ok _ _ _ _ [] _) in Hx;
      [destruct Hx as (-> & Hv1 & Hu1 & _); exact (conj eq_refl (conj Hv1 Hu1))
      | exact Hg | exact Hcal | reflexivity | exact Hv0 | intros ? [] | exact ok] end.
  assert (Hcal_bg : forall fid, In fid [audio_external._seq_player_fade_to_normal_volume; audio_external._seq_player_fade_to_target_volume] ->
    exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct (globalenv lp) (Vptr bf Ptrofs.zero) = Some (Internal fn) /\
      (forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal fn) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1)).
  { intros fid [<- | [<- | []]].
    - destruct (linkorder_resolves_funct lp audio_external.prog audio_external._seq_player_fade_to_normal_volume audio_external.f_seq_player_fade_to_normal_volume Lae ltac:(vm_compute; reflexivity)) as (bf & Hs & Hf).
      exists bf, audio_external.f_seq_player_fade_to_normal_volume; exact (conj Hs (conj Hf (udo_seq_fn_safe lp P bp b_sp _ Ssp Nsp (or_introl eq_refl)))).
    - destruct (linkorder_resolves_funct lp audio_external.prog audio_external._seq_player_fade_to_target_volume audio_external.f_seq_player_fade_to_target_volume Lae ltac:(vm_compute; reflexivity)) as (bf & Hs & Hf).
      exists bf, audio_external.f_seq_player_fade_to_target_volume; exact (conj Hs (conj Hf (udo_seq_fn_safe lp P bp b_sp _ Ssp Nsp (or_intror eq_refl)))). }
  assert (Hbg_ok : forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal audio_external.f_begin_background_music_fade) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1)
    by (step_ae Hbg Hg Hcal_bg).
  assert (Hcal_up : forall fid, In fid [audio_external._begin_background_music_fade] ->
    exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct (globalenv lp) (Vptr bf Ptrofs.zero) = Some (Internal fn) /\
      (forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal fn) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1))
    by (intros fid [<- | []]; destruct (linkorder_resolves_funct lp audio_external.prog audio_external._begin_background_music_fade audio_external.f_begin_background_music_fade Lae ltac:(vm_compute; reflexivity)) as (bf & Hs & Hf); exists bf, audio_external.f_begin_background_music_fade; exact (conj Hs (conj Hf Hbg_ok))).
  assert (Hup_ok : forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal audio_external.f_update_background_music_after_sound) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1)
    by (step_ae Hup Hg Hcal_up).
  assert (Hcal_st : forall fid, In fid [audio_external._update_background_music_after_sound] ->
    exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct (globalenv lp) (Vptr bf Ptrofs.zero) = Some (Internal fn) /\
      (forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal fn) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1))
    by (intros fid [<- | []]; destruct (linkorder_resolves_funct lp audio_external.prog audio_external._update_background_music_after_sound audio_external.f_update_background_music_after_sound Lae ltac:(vm_compute; reflexivity)) as (bf & Hs & Hf); exists bf, audio_external.f_update_background_music_after_sound; exact (conj Hs (conj Hf Hup_ok))).
  assert (Hst_ok : forall m0 va0 t0 m1 vr0, Mem.valid_block m0 bp -> eval_funcall function_entry2 (globalenv lp) m0 (Internal audio_external.f_stop_sounds_from_source) va0 t0 m1 vr0 -> t0 = E0 /\ Mem.valid_block m1 bp /\ Mem.unchanged_on P m0 m1)
    by (step_ae Hst Hg Hcal_st).
  exact (Hst_ok _ _ _ _ _ Hv Hfc).
Qed.

(* 3. `unload_object` preservation and `OpTopUpdObjFull70M` corollary. *)

Definition udo_unload_disj (P : block -> Z -> Prop)
    (b_pool b_ol b_ord b_free b_opgn b_sb b_sbl b_sp b_c : block) (o_c : ptrofs) : Prop :=
  b_pool <> b_ol /\ b_pool <> b_ord /\
  (forall i, ~ P b_free i) /\ (forall i, ~ P b_opgn i) /\
  (forall i, ~ P b_sb i) /\ (forall i, ~ P b_sbl i) /\ (forall i, ~ P b_sp i) /\
  udo_ptr4_disj P b_c o_c 96 /\
  (forall m_r b_p o_p, Mem.load Mptr m_r b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr 100))) = Some (Vptr b_p o_p) -> udo_ptr4_disj P b_p o_p 96) /\
  (forall m_r b_n o_n, Mem.load Mptr m_r b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr 96))) = Some (Vptr b_n o_n) -> udo_ptr4_disj P b_n o_n 100) /\
  (forall m_r b_g o_g, (Mem.load Mptr m_r b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr 4))) = Some (Vptr b_g o_g) \/
                        Mem.load Mptr m_r b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr 8))) = Some (Vptr b_g o_g) \/
                        Mem.load Mptr m_r b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr 12))) = Some (Vptr b_g o_g)) -> udo_gn_disj P b_g o_g) /\
  (forall m_r b_fc o_fc, Mem.load Mptr m_r b_opgn 16 = Some (Vptr b_fc o_fc) -> udo_gn_disj P b_fc o_fc /\
    (forall b_lc o_lc, Mem.load Mptr m_r b_fc (Ptrofs.unsigned (Ptrofs.add o_fc (Ptrofs.repr 4))) = Some (Vptr b_lc o_lc) -> udo_gn_disj P b_lc o_lc)).

Local Lemma udo_chk_fields : forall ce sid fs,
  match ce ! sid with
  | Some c => complete_members ce (co_members c) &&
              forallb (fun '(f, ofs) => match field_offset ce f (co_members c) with OK (o, Full) => Z.eqb o ofs | _ => false end) fs
  | None => false
  end = true ->
  exists c, ce ! sid = Some c /\ complete_members ce (co_members c) = true /\
    Forall (fun '(f, ofs) => field_offset ce f (co_members c) = OK (ofs, Full)) fs.
Proof.
  intros ce sid fs H; destruct (ce ! sid) as [c|] eqn:E; [| discriminate].
  apply andb_true_iff in H as [Hcm Hf]; exists c; repeat split; [exact Hcm |].
  apply Forall_forall; intros [f ofs] Hin; rewrite forallb_forall in Hf; specialize (Hf _ Hin); cbn in Hf.
  destruct (field_offset ce f (co_members c)) as [[o [|]]|] eqn:Fo; try discriminate.
  apply Z.eqb_eq in Hf; subst; reflexivity.
Qed.

Local Lemma udo_ce_so_gn : forall lp, jrb_linked_full_70 lp ->
  let ce := genv_cenv (globalenv lp) in
  (exists c, ce ! spawn_object._Object = Some c /\ field_offset ce spawn_object._header (co_members c) = OK (0, Full) /\
     field_offset ce spawn_object._prevObj (co_members c) = OK (108, Full) /\ field_offset ce spawn_object._activeFlags (co_members c) = OK (116, Full)) /\
  (exists c, ce ! spawn_object._ObjectNode = Some c /\ field_offset ce spawn_object._gfx (co_members c) = OK (0, Full) /\
     field_offset ce spawn_object._next (co_members c) = OK (96, Full) /\ field_offset ce spawn_object._prev (co_members c) = OK (100, Full)) /\
  (exists c, ce ! spawn_object._GraphNodeObject = Some c /\ field_offset ce spawn_object._node (co_members c) = OK (0, Full) /\
     field_offset ce spawn_object._throwMatrix (co_members c) = OK (80, Full)) /\
  (exists c, ce ! graph_node._GraphNode = Some c /\ field_offset ce graph_node._flags (co_members c) = OK (2, Full) /\
     field_offset ce graph_node._prev (co_members c) = OK (4, Full) /\ field_offset ce graph_node._next (co_members c) = OK (8, Full) /\
     field_offset ce graph_node._parent (co_members c) = OK (12, Full) /\ field_offset ce graph_node._children (co_members c) = OK (16, Full)).
Proof.
  intros lp H70; pose proof (po70_LO_so lp H70) as Lso; pose proof (po70_LO_gn lp H70) as Lgn.
  pose proof (udo_chk_fields (prog_comp_env spawn_object.prog) spawn_object._Object
    [(spawn_object._header, 0); (spawn_object._prevObj, 108); (spawn_object._activeFlags, 116)] ltac:(vm_compute; reflexivity)) as (c1 & E1 & M1 & F1).
  pose proof (udo_chk_fields (prog_comp_env spawn_object.prog) spawn_object._ObjectNode
    [(spawn_object._gfx, 0); (spawn_object._next, 96); (spawn_object._prev, 100)] ltac:(vm_compute; reflexivity)) as (c2 & E2 & M2 & F2).
  pose proof (udo_chk_fields (prog_comp_env spawn_object.prog) spawn_object._GraphNodeObject
    [(spawn_object._node, 0); (spawn_object._throwMatrix, 80)] ltac:(vm_compute; reflexivity)) as (c3 & E3 & M3 & F3).
  pose proof (udo_chk_fields (prog_comp_env graph_node.prog) graph_node._GraphNode
    [(graph_node._flags, 2); (graph_node._prev, 4); (graph_node._next, 8); (graph_node._parent, 12); (graph_node._children, 16)] ltac:(vm_compute; reflexivity)) as (c4 & E4 & M4 & F4).
  repeat match goal with H : Forall _ (_ :: _) |- _ => inv H end; repeat match goal with H : Forall _ nil |- _ => clear H end.
  refine (conj (ex_intro _ c1 (conj (linkorder_genv_cenv_extends lp _ _ _ Lso E1) _))
         (conj (ex_intro _ c2 (conj (linkorder_genv_cenv_extends lp _ _ _ Lso E2) _))
         (conj (ex_intro _ c3 (conj (linkorder_genv_cenv_extends lp _ _ _ Lso E3) _))
               (ex_intro _ c4 (conj (linkorder_genv_cenv_extends lp _ _ _ Lgn E4) _)))));
    repeat split; first [rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lso M1) | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lso M2)
                        |rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lso M3) | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lgn M4)]; assumption.
Qed.

Local Lemma udo_f_load : forall (ge : genv) le m tid sid fid ty co ofs b o v,
  (genv_cenv ge) ! sid = Some co -> field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full) ->
  access_mode ty = By_value Mptr -> le ! tid = Some (Vptr b o) ->
  eval_expr ge empty_env le m (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid ty) v ->
  Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr ofs))) = Some v.
Proof.
  intros ge le m tid sid fid ty co ofs b o v Ec Ef Ham Hl He.
  inv He; match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Ec in *; match goal with E : Some _ = Some _ |- _ => inv E end; rewrite Ef in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; rewrite ?Ham in *; try discriminate; try congruence; match goal with E : By_value _ = By_value _ |- _ => inv E end end.
  match goal with Hde : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hde; match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end; match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hl in Ht; inv Ht end;
  match goal with Hm : Mem.loadv _ _ _ = _ |- _ => unfold Mem.loadv in Hm; exact Hm end.
Qed.

Local Lemma udo_f_load_ptr : forall (ge : genv) le m tid sid fid ty co ofs v,
  (genv_cenv ge) ! sid = Some co -> field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full) ->
  access_mode ty = By_value Mptr ->
  eval_expr ge empty_env le m (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid ty) v ->
  exists b o, le ! tid = Some (Vptr b o) /\ Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr ofs))) = Some v.
Proof.
  intros ge le m tid sid fid ty co ofs v Ec Ef Ham He.
  inv He; match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Ec in *; match goal with E : Some _ = Some _ |- _ => inv E end; rewrite Ef in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; rewrite ?Ham in *; try discriminate; try congruence; match goal with E : By_value _ = By_value _ |- _ => inv E end end.
  match goal with Hde : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hde; match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end; match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht end;
  match goal with Hm : Mem.loadv _ _ _ = _ |- _ => unfold Mem.loadv in Hm; eauto end.
Qed.

Local Lemma udo_f_store_gen : forall (ge : genv) P bp le m tid sid fid ty co ofs b o rhs t le' m' out,
  (genv_cenv ge) ! sid = Some co -> field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full) ->
  access_mode ty = By_value Mptr -> le ! tid = Some (Vptr b o) -> udo_ptr4_disj P b o ofs -> Mem.valid_block m bp ->
  exec_stmt function_entry2 ge empty_env le m (Sassign (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid ty) rhs) t le' m' out ->
  t = E0 /\ out = Out_normal /\ le' = le /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P bp le m tid sid fid ty co ofs b o rhs t le' m' out Ec Ef Ham Hl Hdis Hv Hx; inv Hx.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Ec in *; match goal with E : Some _ = Some _ |- _ => inv E end; rewrite Ef in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hde : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hde; match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end; match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hl in Ht; inv Ht end.
  destruct (udo_assign_step P _ Mptr _ _ _ _ _ _ bp Ham ltac:(change (size_chunk Mptr) with 4; exact Hdis) ltac:(eassumption) Hv) as [Hv' Hu'].
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hv' Hu')))).
Qed.

Local Lemma udo_f_store_opt : forall (ge : genv) P bp le m m_r tid sid fid ty co ofs b_s o_l rhs t le' m' out,
  (genv_cenv ge) ! sid = Some co -> field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full) ->
  access_mode ty = By_value Mptr ->
  (exists v, le ! tid = Some v /\ Mem.load Mptr m_r b_s o_l = Some v) ->
  (forall b o, Mem.load Mptr m_r b_s o_l = Some (Vptr b o) -> udo_ptr4_disj P b o ofs) ->
  Mem.valid_block m bp ->
  exec_stmt function_entry2 ge empty_env le m (Sassign (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid ty) rhs) t le' m' out ->
  t = E0 /\ out = Out_normal /\ le' = le /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P bp le m m_r tid sid fid ty co ofs b_s o_l rhs t le' m' out Ec Ef Ham (v & Hlt & Hld) Hdis Hv Hx.
  assert (Hvp : exists b o, v = Vptr b o).
  { inv Hx; match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv end;
    match goal with Hde : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hde; match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end; match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hlt in Ht; inv Ht end; eauto. }
  destruct Hvp as (b & o & ->); exact (udo_f_store_gen ge P bp le m tid sid fid ty co ofs b o rhs t le' m' out Ec Ef Ham Hlt (Hdis b o Hld) Hv Hx).
Qed.

Local Lemma udo_fc_addr : forall (ge : genv) co_g le0 mx b_p o_p v_fc,
  (genv_cenv ge) ! graph_node._GraphNode = Some co_g ->
  field_offset (genv_cenv ge) graph_node._children (co_members co_g) = OK (16, Full) ->
  le0 ! graph_node._parent = Some (Vptr b_p o_p) ->
  eval_expr ge empty_env le0 mx
    (Eaddrof (Efield (Ederef (Etempvar graph_node._parent (tptr (Tstruct graph_node._GraphNode noattr))) (Tstruct graph_node._GraphNode noattr)) graph_node._children (tptr (Tstruct graph_node._GraphNode noattr))) (tptr (tptr (Tstruct graph_node._GraphNode noattr)))) v_fc ->
  v_fc = Vptr b_p (Ptrofs.add o_p (Ptrofs.repr 16)).
Proof.
  intros ge co_g le0 mx bp0 op0 vfc Ec Ef Hp0 He0.
  inv He0; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; cbn [typeof] in *; try discriminate.
  match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  rewrite Ec in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Ef in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar graph_node._parent _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hp0 in Ht; inv Ht end; reflexivity.
Qed.

Local Lemma udo_firstChild_opt : forall (ge : genv) P bp le le_r m m_r b_s o_l v_pa v_fc co_g rhs t le' m' out,
  (genv_cenv ge) ! graph_node._GraphNode = Some co_g ->
  field_offset (genv_cenv ge) graph_node._children (co_members co_g) = OK (16, Full) ->
  le_r ! graph_node._parent = Some v_pa ->
  le ! graph_node._firstChild = Some v_fc ->
  eval_expr ge empty_env le_r m_r
    (Eaddrof (Efield (Ederef (Etempvar graph_node._parent (tptr (Tstruct graph_node._GraphNode noattr))) (Tstruct graph_node._GraphNode noattr)) graph_node._children (tptr (Tstruct graph_node._GraphNode noattr))) (tptr (tptr (Tstruct graph_node._GraphNode noattr)))) v_fc ->
  Mem.load Mptr m_r b_s o_l = Some v_pa ->
  (forall bp0 op0, Mem.load Mptr m_r b_s o_l = Some (Vptr bp0 op0) -> udo_ptr4_disj P bp0 op0 16) ->
  Mem.valid_block m bp ->
  exec_stmt function_entry2 ge empty_env le m
    (Sassign (Ederef (Etempvar graph_node._firstChild (tptr (tptr (Tstruct graph_node._GraphNode noattr)))) (tptr (Tstruct graph_node._GraphNode noattr))) rhs)
    t le' m' out ->
  t = E0 /\ out = Out_normal /\ le' = le /\ Mem.valid_block m' bp /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P bp le le_r m m_r b_s o_l v_pa v_fc co_g rhs t le' m' out Ec Ef Hp Hfc He_fc L_pa Hdis Hv Hx.
  assert (Hvp : exists bp0 op0, v_pa = Vptr bp0 op0).
  { inv He_fc; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; cbn [typeof] in *; try discriminate.
    match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd end.
    match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar graph_node._parent _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hp in Ht; inv Ht end; eauto. }
  destruct Hvp as (bp0 & op0 & ->).
  pose proof (udo_fc_addr ge co_g le_r m_r bp0 op0 v_fc Ec Ef Hp He_fc) as ->.
  inv Hx; match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar graph_node._firstChild _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hfc in Ht; inv Ht end.
  destruct (udo_assign_step P _ Mptr _ _ _ _ _ _ bp (eq_refl : access_mode (typeof (Ederef _ (tptr _))) = By_value Mptr) ltac:(change (size_chunk Mptr) with 4; exact (Hdis _ _ L_pa)) ltac:(eassumption) Hv) as [Hv' Hu'].
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hv' Hu')))).
Qed.

Local Ltac udo_seq :=
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply dl_seq_norm in H; [destruct H as (? & ? & ? & ? & ? & ? & ->) | vm_compute; reflexivity] end.

Local Ltac udo_trans :=
  repeat match goal with
  | H1 : Mem.unchanged_on ?P ?m0 ?m1, H2 : Mem.unchanged_on ?P ?m1 ?m2 |- _ =>
      let H := fresh "Hu" in pose proof (Mem.unchanged_on_trans P m0 m1 m2 H1 H2) as H; clear H1 H2
  end.

Local Lemma udo_lv_deref_obj : forall (ge : genv) le m b o bf oc bp,
  le ! spawn_object._obj = Some (Vptr bp oc) ->
  eval_lvalue ge empty_env le m (Ederef (Etempvar spawn_object._obj (tptr (Tstruct spawn_object._Object noattr))) (Tstruct spawn_object._Object noattr)) b o bf ->
  b = bp /\ o = oc /\ bf = Full.
Proof.
  intros ge le m b o bf oc bp Hl Hlv; inv Hlv.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hl in Ht; inv Ht end; auto.
Qed.

Local Lemma udo_expr_struct_lval : forall (ge : genv) le m e id att b o,
  (match e with Evar _ _ | Ederef _ _ | Efield _ _ _ => true | _ => false end = true) ->
  typeof e = Tstruct id att -> eval_expr ge empty_env le m e (Vptr b o) ->
  exists bf, eval_lvalue ge empty_env le m e b o bf.
Proof.
  intros ge le m e id att b o Hl Hty He; destruct e; try discriminate; inv He; try (cbn in Hty; discriminate).
  all: match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => rewrite Hty in Hd; inv Hd; cbn [access_mode] in *; try discriminate; [eauto | inv H1] end.
Qed.

Local Lemma udo_lv_field_s : forall (ge : genv) le m e fid sid co ofs ty b o bf,
  (match e with Evar _ _ | Ederef _ _ | Efield _ _ _ => true | _ => false end = true) ->
  typeof e = Tstruct sid noattr -> (genv_cenv ge) ! sid = Some co ->
  field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full) ->
  eval_lvalue ge empty_env le m (Efield e fid ty) b o bf ->
  exists o0 bf0, eval_lvalue ge empty_env le m e b o0 bf0 /\ o = Ptrofs.add o0 (Ptrofs.repr ofs) /\ bf = Full.
Proof.
  intros ge le m e fid sid co ofs ty b o bf Hle Hty Ec Ef Hlv.
  inv Hlv; rewrite Hty in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  rewrite Ec in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Ef in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with He : eval_expr _ _ _ _ e _ |- _ => eapply udo_expr_struct_lval in He; [destruct He as [bf0 Hl0] | exact Hle | exact Hty] end.
  eexists _, bf0; exact (conj Hl0 (conj eq_refl eq_refl)).
Qed.

Local Lemma udo_addrof_eq : forall (ge : genv) le m e ty v,
  eval_expr ge empty_env le m (Eaddrof e ty) v -> exists b o bf, v = Vptr b o /\ eval_lvalue ge empty_env le m e b o bf.
Proof.
  intros ge le m e ty v He; inv He; [eauto | match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
Qed.

Local Lemma udo_call_inv : forall (ge : genv) le m fid tyargs tyres al bf fn t le' m' out,
  Genv.find_symbol ge fid = Some bf ->
  Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some (Internal fn) ->
  exec_stmt function_entry2 ge empty_env le m (Scall None (Evar fid (Tfunction tyargs tyres cc_default)) al) t le' m' out ->
  exists vargs vr, eval_exprlist ge empty_env le m al tyargs vargs /\
    eval_funcall function_entry2 ge m (Internal fn) vargs t m' vr /\ le' = le /\ out = Out_normal.
Proof.
  intros ge le m fid tyargs tyres al bf fn t le' m' out Hs Hf Hc; inv Hc.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hl) as (Hgs & -> & ->); rewrite Hs in Hgs; inv Hgs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try congruence end.
  match goal with E : Genv.find_funct _ _ = Some ?f0 |- _ => match f0 with Internal _ => fail 1 | _ => rewrite Hf in E; inv E end end.
  eauto 8.
Qed.

Theorem udo_unload_object_preserves :
  forall lp b_pool b_ol b_ord b_free b_opgn b_sb b_sbl b_sp omobj m0 b_c o_c sent k0 b_n o_n t0 m1 vr0,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) spawn_object._gFreeObjectList = Some b_free ->
    Genv.find_symbol (globalenv lp) spawn_object._gObjParentGraphNode = Some b_opgn ->
    Genv.find_symbol (globalenv lp) audio_external._sSoundBanks = Some b_sb ->
    Genv.find_symbol (globalenv lp) audio_external._sSoundBanksThatLowerBackgroundMusic = Some b_sbl ->
    Genv.find_symbol (globalenv lp) audio_external._gSequencePlayers = Some b_sp ->
    doc_aligned_obj b_pool omobj b_c o_c ->
    doc_chain_k b_pool omobj m0 sent k0 b_n o_n ->
    Mem.valid_block m0 b_pool ->
    udo_unload_disj (udo_unload_keep b_pool b_ol b_ord omobj m0 sent k0 b_n o_n)
      b_pool b_ol b_ord b_free b_opgn b_sb b_sbl b_sp b_c o_c ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal spawn_object.f_unload_object) [Vptr b_c o_c] t0 m1 vr0 ->
    t0 = E0 /\ udo_post b_pool b_ol b_ord omobj m0 m1 /\ doc_chain_k b_pool omobj m1 sent k0 b_n o_n.
Proof.
  intros lp bp bo br bf bop bsb bsbl bsp om m0 bc oc sent k0 bn on t0 m1 vr0
         H70 Sfr Sop Ssb Ssbl Ssp Hal Hch Hv Hdis Hfc.
  set (P := udo_unload_keep bp bo br om m0 sent k0 bn on).
  destruct Hdis as (Hpo & Hpr & Nfr & Nop & Nsb & Nsbl & Nsp & Hc96 & Hdp & Hdn & Hgn & Hfc_d).
  destruct (udo_ce_so_gn lp H70) as [(co_o & Eco & Foh & Fopv & Foaf) [(co_n & Ecn & Fng & Fnn & Fnp) [(co_go & Ecgo & Fgon & Fgotm) (co_g & Ecg & Fgf & Fgp & Fgnx & Fgpa & Fgch)]]].
  destruct (linkorder_resolves_funct lp audio_external.prog audio_external._stop_sounds_from_source audio_external.f_stop_sounds_from_source (po70_LO_ae lp H70) ltac:(vm_compute; reflexivity)) as (bss & Sss & Fss).
  destruct (linkorder_resolves_funct lp graph_node.prog graph_node._geo_remove_child graph_node.f_geo_remove_child (po70_LO_gn lp H70) ltac:(vm_compute; reflexivity)) as (bgr & Sgr & Fgr).
  destruct (linkorder_resolves_funct lp graph_node.prog graph_node._geo_add_child graph_node.f_geo_add_child (po70_LO_gn lp H70) ltac:(vm_compute; reflexivity)) as (bga & Sga & Fga).
  destruct (linkorder_resolves_funct lp spawn_object.prog spawn_object._deallocate_object spawn_object.f_deallocate_object (po70_LO_so lp H70) ltac:(vm_compute; reflexivity)) as (bda & Sda & Fda).
  destruct Hal as [-> [Hm Hbd]].
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by reflexivity; assert (Hmod : Ptrofs.modulus = 4294967296) by reflexivity.
  assert (Hadd_ok : forall ofs, 0 <= ofs <= 120 -> Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr ofs)) = Ptrofs.unsigned oc + ofs)
    by (intros ofs Ho; pose proof (Ptrofs.unsigned_range oc); rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr ofs), (Ptrofs.unsigned_repr (Ptrofs.unsigned oc + ofs)) by lia; reflexivity).
  assert (Hdis_small : forall lo hi, 0 <= lo -> hi <= 608 -> (hi <= 96 \/ 100 <= lo) -> (hi <= 308 \/ 312 <= lo) ->
    udo_range_disj P bp (Ptrofs.unsigned oc + lo) (Ptrofs.unsigned oc + hi))
    by (intros; apply udo_keep_disj_aligned; assumption).
  assert (Hgn_c : udo_gn_disj P bp oc)
    by (repeat split; unfold udo_ptr4_disj; intros i Hi; rewrite Hadd_ok in Hi by lia;
        [exact (Hdis_small 4 8 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) i ltac:(lia))
        |exact (Hdis_small 8 12 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) i ltac:(lia))
        |exact (Hdis_small 12 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) i ltac:(lia))
        |exact (Hdis_small 16 20 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) i ltac:(lia))]).
  (* Inline helper tactics for Mptr field loads and assignments inside `exec_stmt`. *)
  Local Ltac step_fs P bp ec ef :=
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar _ _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & ? & ?) | exact ec | exact ef | exact eq_refl | cl_ptree_lookup; reflexivity | | assumption] end.
  Local Ltac step_fl ec ef :=
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ (Efield (Ederef (Etempvar _ _) _) _ _)) _ _ _ _ |- _ =>
      inv Hs; match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
        eapply udo_f_load in He; [| exact ec | exact ef | exact eq_refl | cl_ptree_lookup; reflexivity] end end.
  Local Ltac step_fs_load P bp ec ef ofs_z Hdis Hvb :=
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar _ _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_opt _ P bp) in Ha;
      [destruct Ha as (-> & _ & -> & ? & ?)
      | exact ec | exact ef | exact eq_refl
      | match goal with Hl : Mem.load Mptr _ _ ofs_z = _ |- _ => eexists; split; [cl_ptree_lookup; reflexivity | exact Hl] end
      | intros ? ? Hl; exact (Hdis _ _ _ Hl)
      | exact Hvb] end.
  (* 1. `deallocate_object` *)
  assert (Hda_ok : forall ma ta mb vrb, Mem.valid_block ma bp ->
    eval_funcall function_entry2 (globalenv lp) ma (Internal spawn_object.f_deallocate_object) [Vptr bf Ptrofs.zero; Vptr bp oc] ta mb vrb ->
    ta = E0 /\ Mem.valid_block mb bp /\ Mem.unchanged_on P ma mb).
  { intros ma ta mb vrb Hva Hf0; inv_fn_no_vars Hf0 spawn_object.f_deallocate_object; cbn [spawn_object.f_deallocate_object fn_body] in *; repeat udo_seq.
    repeat (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with H1 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar spawn_object._obj _) _) spawn_object._next _) _ |- _ =>
      eapply udo_f_load in H1; [| exact Ecn | exact Fnn | exact eq_refl | cl_ptree_lookup; reflexivity]; rename H1 into L_n end.
    match goal with H2 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar spawn_object._obj _) _) spawn_object._prev _) _ |- _ =>
      eapply udo_f_load in H2; [| exact Ecn | exact Fnp | exact eq_refl | cl_ptree_lookup; reflexivity]; rename H2 into L_p end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar spawn_object._t'4 _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_opt _ P bp) in Hx;
      [destruct Hx as (-> & _ & -> & Hv1 & Hu1) | exact Ecn | exact Fnp | exact eq_refl | eexists; split; [cl_ptree_lookup; reflexivity | exact L_n] | intros ? ? Hl; exact (Hdn _ _ _ Hl) | exact Hva] end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar spawn_object._t'2 _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_opt _ P bp) in Hx end.
    2: exact Ecn. 2: exact Fnn. 2: exact eq_refl.
    2: { eexists; split; [cl_ptree_lookup; reflexivity |
           match goal with H2 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar spawn_object._obj _) _) spawn_object._prev _) _ |- _ =>
             eapply udo_f_load in H2; [exact H2 | exact Ecn | exact Fnp | exact eq_refl | cl_ptree_lookup; reflexivity] end]. }
    2: intros ? ? Hl; exact (Hdp _ _ _ Hl). 2: exact Hv1.
    match goal with Hx : _ /\ _ /\ _ /\ _ /\ _ |- _ => destruct Hx as (-> & _ & -> & Hv2 & Hu2) end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar spawn_object._obj _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv3 & Hu3) | exact Ecn | exact Fnn | exact eq_refl | cl_ptree_lookup; reflexivity | exact Hc96 | exact Hv2] end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar spawn_object._freeList _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv4 & Hu4) | exact Ecn | exact Fnn | exact eq_refl | cl_ptree_lookup; reflexivity | intros i _; exact (Nfr i) | exact Hv3] end.
    rewrite !E0_left; exact (conj eq_refl (conj Hv4 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 (Mem.unchanged_on_trans _ _ _ _ Hu3 Hu4))))). }
  (* 2. `geo_remove_child` *)
  assert (Hgr_ok : forall ma ta mb vrb, Mem.valid_block ma bp ->
    eval_funcall function_entry2 (globalenv lp) ma (Internal graph_node.f_geo_remove_child) [Vptr bp oc] ta mb vrb ->
    ta = E0 /\ Mem.valid_block mb bp /\ Mem.unchanged_on P ma mb).
  { intros ma ta mb vrb Hva Hf0; inv_fn_no_vars Hf0 graph_node.f_geo_remove_child; cbn [graph_node.f_geo_remove_child fn_body] in *; repeat udo_seq.
    repeat (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
    match goal with Hpa : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._graphNode _) _) graph_node._parent _) _ |- _ =>
      eapply udo_f_load in Hpa; [| exact Ecg | exact Fgpa | exact eq_refl | cl_ptree_lookup; reflexivity]; rename Hpa into L_pa end.
    match goal with Hp : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._graphNode _) _) graph_node._prev _) _ |- _ =>
      eapply udo_f_load in Hp; [| exact Ecg | exact Fgp | exact eq_refl | cl_ptree_lookup; reflexivity]; rename Hp into L_p end.
    match goal with Hn : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._graphNode _) _) graph_node._next _) _ |- _ =>
      eapply udo_f_load in Hn; [| exact Ecg | exact Fgnx | exact eq_refl | cl_ptree_lookup; reflexivity]; rename Hn into L_n end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._t'6 _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_opt _ P bp) in Ha;
      [destruct Ha as (-> & _ & -> & Hv1 & Hu1) | exact Ecg | exact Fgnx | exact eq_refl | eexists; split; [cl_ptree_lookup; reflexivity | exact L_p] | intros ? ? Hl; exact (proj1 (proj2 (Hgn _ _ _ (or_introl Hl)))) | exact Hva] end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._t'4 _) _) _ _) _) _ _ _ _ |- _ =>
      eapply (udo_f_store_opt _ P bp) in Ha;
      [destruct Ha as (-> & _ & -> & Hv2 & Hu2) | exact Ecg | exact Fgp | exact eq_refl |
       eexists; split; [cl_ptree_lookup; reflexivity |
         match goal with Hn2 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._graphNode _) _) graph_node._next _) _ |- _ =>
           eapply udo_f_load in Hn2; [exact Hn2 | exact Ecg | exact Fgnx | exact eq_refl | cl_ptree_lookup; reflexivity] end] |
       intros ? ? Hl; exact (proj1 (Hgn _ _ _ (or_intror (or_introl Hl)))) | exact Hv1] end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with Hb0 : bool |- _ => destruct Hb0 end.
    - udo_seq; repeat (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Hif_b : bool |- _ => destruct Hif_b end;
        [| udo_seq; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end].
      all: match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Etempvar graph_node._firstChild _) _) _) _ _ _ _ |- _ =>
             eapply (udo_firstChild_opt _ P bp) in Ha;
             [destruct Ha as (-> & _ & -> & Hv3 & Hu3)
             | exact Ecg | exact Fgch | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity
             | match goal with He_fc : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => exact He_fc end
             | exact L_pa
             | intros ? ? Hl; exact (proj2 (proj2 (proj2 (Hgn _ _ _ (or_intror (or_intror Hl))))))
             | exact Hv2] end.
      all: match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      all: rewrite !E0_left; exact (conj eq_refl (conj Hv3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))).
    - match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip H end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      rewrite !E0_left; exact (conj eq_refl (conj Hv2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))). }
  (* 3. `geo_add_child` *)
  assert (Hga_ok : forall ma ta mb vrb, Mem.valid_block ma bp ->
    eval_funcall function_entry2 (globalenv lp) ma (Internal graph_node.f_geo_add_child) [Vptr bop Ptrofs.zero; Vptr bp oc] ta mb vrb ->
    ta = E0 /\ Mem.valid_block mb bp /\ Mem.unchanged_on P ma mb).
  { intros ma ta mb vrb Hva Hf0; inv_fn_no_vars Hf0 graph_node.f_geo_add_child; cbn [graph_node.f_geo_add_child fn_body] in *; repeat udo_seq.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with Hb : bool |- _ => destruct Hb end.
    - repeat udo_seq.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._childNode _) _) graph_node._parent _) _) _ _ _ _ |- _ =>
        eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv1 & Hu1) | exact Ecg | exact Fgpa | exact eq_refl | cl_ptree_lookup; reflexivity | exact (proj1 (proj2 (proj2 Hgn_c))) | exact Hva] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset graph_node._parentFirstChild _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hfc_e : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._parent _) _) graph_node._children _) _ |- _ =>
        eapply udo_f_load in Hfc_e; [| exact Ecg | exact Fgch | exact eq_refl | cl_ptree_lookup; reflexivity];
        rewrite Ptrofs.add_zero_l in Hfc_e; rename Hfc_e into L_fc end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Hb2 : bool |- _ => destruct Hb2 end.
      + repeat udo_seq.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._parent _) _) graph_node._children _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv2 & Hu2) | exact Ecg | exact Fgch | exact eq_refl | cl_ptree_lookup; reflexivity | intros i _; exact (Nop i) | exact Hv1] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._childNode _) _) graph_node._prev _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv3 & Hu3) | exact Ecg | exact Fgp | exact eq_refl | cl_ptree_lookup; reflexivity | exact (proj1 Hgn_c) | exact Hv2] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._childNode _) _) graph_node._next _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv4 & Hu4) | exact Ecg | exact Fgnx | exact eq_refl | cl_ptree_lookup; reflexivity | exact (proj1 (proj2 Hgn_c)) | exact Hv3] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        rewrite !E0_left; exact (conj eq_refl (conj Hv4 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 (Mem.unchanged_on_trans _ _ _ _ Hu3 Hu4))))).
      + repeat udo_seq.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset graph_node._parentLastChild _) _ _ _ _ |- _ => inv Hs end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._childNode _) _) graph_node._prev _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv2 & Hu2) | exact Ecg | exact Fgp | exact eq_refl | cl_ptree_lookup; reflexivity | exact (proj1 Hgn_c) | exact Hv1] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._childNode _) _) graph_node._next _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_gen _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv3 & Hu3) | exact Ecg | exact Fgnx | exact eq_refl | cl_ptree_lookup; reflexivity | exact (proj1 (proj2 Hgn_c)) | exact Hv2] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._parentFirstChild _) _) graph_node._prev _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_opt _ P bp) in Ha; [destruct Ha as (-> & _ & -> & Hv4 & Hu4) | exact Ecg | exact Fgp | exact eq_refl | eexists; split; [cl_ptree_lookup; reflexivity | exact L_fc] | intros ? ? Hl; exact (proj1 (proj1 (Hfc_d _ _ _ Hl))) | exact Hv3] end.
        match goal with Hlc_e : eval_expr _ _ _ _ (Efield (Ederef (Etempvar graph_node._parentFirstChild _) _) graph_node._prev _) _ |- _ =>
          eapply udo_f_load_ptr in Hlc_e; [destruct Hlc_e as (bfc & ofc & Hpfc & Hlc_ld) | exact Ecg | exact Fgp | exact eq_refl];
          repeat rewrite PTree.gso in Hpfc by cl_ident_neq; rewrite PTree.gss in Hpfc; inv Hpfc end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar graph_node._parentLastChild _) _) graph_node._next _) _) _ _ _ _ |- _ =>
          eapply (udo_f_store_opt _ P bp) in Ha;
          [destruct Ha as (-> & _ & -> & Hv5 & Hu5)
          | exact Ecg | exact Fgnx | exact eq_refl
          | eexists; split; [cl_ptree_lookup; reflexivity | exact Hlc_ld]
          | intros ? ? Hl; exact (proj1 (proj2 (proj2 (Hfc_d _ _ _ L_fc) _ _ Hl)))
          | exact Hv4] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        rewrite !E0_left; exact (conj eq_refl (conj Hv5 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 (Mem.unchanged_on_trans _ _ _ _ Hu3 (Mem.unchanged_on_trans _ _ _ _ Hu4 Hu5)))))).
    - match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip H end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      rewrite !E0_left; exact (conj eq_refl (conj Hva (Mem.unchanged_on_refl _ _))). }
  (* 4. Compose `spawn_object.f_unload_object` body! *)
  inv_fn_no_vars Hfc spawn_object.f_unload_object; cbn [spawn_object.f_unload_object fn_body] in *; repeat udo_seq.
  assert (Hstep_field : forall ch lo hi ma le_a ta le_b mb out_a s_lhs rhs,
    access_mode (typeof s_lhs) = By_value ch -> 0 <= lo -> hi <= 608 -> (hi <= 96 \/ 100 <= lo) -> (hi <= 308 \/ 312 <= lo) ->
    hi - lo = size_chunk ch ->
    (forall b o bf, eval_lvalue (globalenv lp) empty_env le_a ma s_lhs b o bf -> b = bp /\ Ptrofs.unsigned o = Ptrofs.unsigned oc + lo /\ bf = Full) ->
    Mem.valid_block ma bp -> exec_stmt function_entry2 (globalenv lp) empty_env le_a ma (Sassign s_lhs rhs) ta le_b mb out_a ->
    ta = E0 /\ out_a = Out_normal /\ le_b = le_a /\ Mem.valid_block mb bp /\ Mem.unchanged_on P ma mb).
  { intros ch lo hi ma lea ta leb mb outa slhs rhs Ham Hlo Hhi H96 H308 Hsz Hlv Hva Hx; inv Hx.
    match goal with Hl : eval_lvalue _ _ _ _ slhs _ _ _ |- _ => destruct (Hlv _ _ _ Hl) as (-> & Ho & ->) end.
    match goal with Hal0 : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      eapply (udo_assign_step P _ ch) in Hal0;
      [destruct Hal0 as [Hv' Hu']; exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hv' Hu'))))
      | exact Ham
      | rewrite Ho, <- Hsz; replace (Ptrofs.unsigned oc + lo + (hi - lo)) with (Ptrofs.unsigned oc + hi) by lia; exact (Hdis_small lo hi Hlo Hhi H96 H308)
      | exact Hva] end. }
  (* activeFlags (116,2), prevObj (108,4), throwMatrix (80,4), node.flags (2,2 x2), and 4 calls *)
  assert (Hlv_hdr : forall le0 m0 b o bf, le0 ! spawn_object._obj = Some (Vptr bp oc) ->
    eval_lvalue (globalenv lp) empty_env le0 m0
      (Efield (Ederef (Etempvar spawn_object._obj (tptr (Tstruct spawn_object._Object noattr))) (Tstruct spawn_object._Object noattr)) spawn_object._header (Tstruct spawn_object._ObjectNode noattr)) b o bf ->
    b = bp /\ o = oc /\ bf = Full).
  { intros le0 m0 b o bfx Hl Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Eco | exact Foh].
    destruct (udo_lv_deref_obj _ _ _ _ _ _ _ _ Hl Hl0) as (-> & -> & _); rewrite Ptrofs.add_zero; auto. }
  assert (Hlv_gfx : forall le0 m0 b o bf0, le0 ! spawn_object._obj = Some (Vptr bp oc) ->
    eval_lvalue (globalenv lp) empty_env le0 m0
      (Efield (Efield (Ederef (Etempvar spawn_object._obj (tptr (Tstruct spawn_object._Object noattr))) (Tstruct spawn_object._Object noattr)) spawn_object._header (Tstruct spawn_object._ObjectNode noattr)) spawn_object._gfx (Tstruct spawn_object._GraphNodeObject noattr)) b o bf0 ->
    b = bp /\ o = oc /\ bf0 = Full).
  { intros le0 m0 b o bfx Hl Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Ecn | exact Fng].
    destruct (Hlv_hdr _ _ _ _ _ Hl Hl0) as (-> & -> & _); rewrite Ptrofs.add_zero; auto. }
  assert (Hlv_node : forall le0 m0 b o bf0, le0 ! spawn_object._obj = Some (Vptr bp oc) ->
    eval_lvalue (globalenv lp) empty_env le0 m0
      (Efield (Efield (Efield (Ederef (Etempvar spawn_object._obj (tptr (Tstruct spawn_object._Object noattr))) (Tstruct spawn_object._Object noattr)) spawn_object._header (Tstruct spawn_object._ObjectNode noattr)) spawn_object._gfx (Tstruct spawn_object._GraphNodeObject noattr)) spawn_object._node (Tstruct spawn_object._GraphNode noattr)) b o bf0 ->
    b = bp /\ o = oc /\ bf0 = Full).
  { intros le0 m0 b o bfx Hl Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Ecgo | exact Fgon].
    destruct (Hlv_gfx _ _ _ _ _ Hl Hl0) as (-> & -> & _); rewrite Ptrofs.add_zero; auto. }
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ spawn_object._activeFlags _) _) _ _ _ _ |- _ =>
    eapply (Hstep_field Mint16signed 116 118) in Ha; [destruct Ha as (-> & _ & -> & Hv1 & Hu1) | exact eq_refl | lia | lia | lia | lia | reflexivity | | exact Hv] end.
  2: { intros b o bfx Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Eco | exact Foaf].
    destruct (udo_lv_deref_obj _ _ _ _ _ _ _ _ ltac:(cl_ptree_lookup; reflexivity) Hl0) as (-> & -> & _); rewrite Hadd_ok by lia; auto. }
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ spawn_object._prevObj _) _) _ _ _ _ |- _ =>
    eapply (Hstep_field Mptr 108 112) in Ha; [destruct Ha as (-> & _ & -> & Hv2 & Hu2) | exact eq_refl | lia | lia | lia | lia | reflexivity | | exact Hv1] end.
  2: { intros b o bfx Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Eco | exact Fopv].
    destruct (udo_lv_deref_obj _ _ _ _ _ _ _ _ ltac:(cl_ptree_lookup; reflexivity) Hl0) as (-> & -> & _); rewrite Hadd_ok by lia; auto. }
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ spawn_object._throwMatrix _) _) _ _ _ _ |- _ =>
    eapply (Hstep_field Mptr 80 84) in Ha; [destruct Ha as (-> & _ & -> & Hv3 & Hu3) | exact eq_refl | lia | lia | lia | lia | reflexivity | | exact Hv2] end.
  2: { intros b o bfx Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Ecgo | exact Fgotm].
    destruct (Hlv_gfx _ _ _ _ _ ltac:(cl_ptree_lookup; reflexivity) Hl0) as (-> & -> & _); rewrite Hadd_ok by lia; auto. }
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar spawn_object._stop_sounds_from_source _) _) _ _ _ _ |- _ =>
    eapply udo_call_inv in Hc; [destruct Hc as (va_s & vr_s & _ & Hf_s & -> & _) | exact Sss | exact Fss] end.
  destruct (udo_stop_sounds_safe lp P bp bsb bsbl bsp _ _ _ _ _ H70 Ssb Ssbl Ssp Nsb Nsbl Nsp Hv3 Hf_s) as (-> & Hv4 & Hu4).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar spawn_object._geo_remove_child _) _) _ _ _ _ |- _ =>
    eapply udo_call_inv in Hc; [destruct Hc as (va_r & vr_r & Hal_r & Hf_r & -> & _) | exact Sgr | exact Fgr] end.
  inv Hal_r; match goal with Hn : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hn end.
  eapply udo_addrof_eq in H7; destruct H7 as (br0 & or0 & bf_r & Er0 & Hlv_r); rewrite Er0 in *.
  destruct (Hlv_node _ _ _ _ _ ltac:(cl_ptree_lookup; reflexivity) Hlv_r) as (-> & -> & _).
  match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
  destruct (Hgr_ok _ _ _ _ Hv4 Hf_r) as (-> & Hv5 & Hu5).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar spawn_object._geo_add_child _) _) _ _ _ _ |- _ =>
    eapply udo_call_inv in Hc; [destruct Hc as (va_a & vr_a & Hal_a & Hf_a & -> & _) | exact Sga | exact Fga] end.
  inv Hal_a; match goal with H2 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H2 end; match goal with Hn : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hn end.
  repeat match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => let E := fresh "Ea" in let Hl := fresh "Hla" in eapply udo_addrof_eq in He; destruct He as (? & ? & ? & E & Hl); rewrite E in * end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar spawn_object._gObjParentGraphNode _) _ _ _ |- _ =>
    destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hl) as (Hgs & -> & ->); rewrite Sop in Hgs; inv Hgs end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ spawn_object._node _) _ _ _ |- _ =>
    destruct (Hlv_node _ _ _ _ _ ltac:(cl_ptree_lookup; reflexivity) Hl) as (-> & -> & _) end.
  repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
  destruct (Hga_ok _ _ _ _ Hv5 Hf_a) as (-> & Hv6 & Hu6).
  repeat match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ spawn_object._flags _) (Ebinop Oand (Etempvar spawn_object._t'2 _) _ _)) _ _ _ _ |- _ =>
    eapply (Hstep_field Mint16signed 2 4) in Ha; [destruct Ha as (-> & _ & -> & Hv7 & Hu7) | exact eq_refl | lia | lia | lia | lia | reflexivity | | exact Hv6] end.
  2: { intros b o bfx Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Ecg | exact Fgf].
    eapply Hlv_node in Hl0; [destruct Hl0 as (-> & -> & _); rewrite Hadd_ok by lia; auto | cl_ptree_lookup; reflexivity]. }
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ spawn_object._flags _) (Ebinop Oand (Etempvar spawn_object._t'1 _) _ _)) _ _ _ _ |- _ =>
    eapply (Hstep_field Mint16signed 2 4) in Ha; [destruct Ha as (-> & _ & -> & Hv8 & Hu8) | exact eq_refl | lia | lia | lia | lia | reflexivity | | exact Hv7] end.
  2: { intros b o bfx Hlv; eapply udo_lv_field_s in Hlv; [destruct Hlv as (o0 & bf0 & Hl0 & -> & ->) | exact eq_refl | exact eq_refl | exact Ecg | exact Fgf].
    eapply Hlv_node in Hl0; [destruct Hl0 as (-> & -> & _); rewrite Hadd_ok by lia; auto | cl_ptree_lookup; reflexivity]. }
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar spawn_object._deallocate_object _) _) _ _ _ _ |- _ =>
    eapply udo_call_inv in Hc; [destruct Hc as (va_d & vr_d & Hal_d & Hf_d & -> & _) | exact Sda | exact Fda] end.
  inv Hal_d; match goal with H2 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H2 end; match goal with Hn : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hn end.
  repeat match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => let E := fresh "Ed" in let Hl := fresh "Hld" in eapply udo_addrof_eq in He; destruct He as (? & ? & ? & E & Hl); rewrite E in * end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar spawn_object._gFreeObjectList _) _ _ _ |- _ =>
    destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hl) as (Hgs & -> & ->); rewrite Sfr in Hgs; inv Hgs end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ spawn_object._header _) _ _ _ |- _ =>
    eapply Hlv_hdr in Hl; [destruct Hl as (-> & -> & _) | cl_ptree_lookup; reflexivity] end.
  repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Esc; inv Esc end.
  destruct (Hda_ok _ _ _ _ Hv8 Hf_d) as (-> & Hv9 & Hu9).
  rewrite !E0_left.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1
    (Mem.unchanged_on_trans _ _ _ _ Hu2
    (Mem.unchanged_on_trans _ _ _ _ Hu3
    (Mem.unchanged_on_trans _ _ _ _ Hu4
    (Mem.unchanged_on_trans _ _ _ _ Hu5
    (Mem.unchanged_on_trans _ _ _ _ Hu6
    (Mem.unchanged_on_trans _ _ _ _ Hu7
    (Mem.unchanged_on_trans _ _ _ _ Hu8 Hu9)))))))) as Hu_all.
  split; [reflexivity | split; [split; [exact Hv9 | eapply Mem.unchanged_on_implies; [exact Hu_all | intros b0 o0 Hk; left; exact Hk]] |]].
  exact (udo_keep_preserves_chain bp bo br om _ m1 sent k0 bn on Hu_all Hch).
Qed.

Theorem op_full70_udo_unloaded_preserves_pool_and_istat :
  forall lp b_pool b_ola b_ol b_ord b_curr b_ts b_free b_opgn b_sb b_sbl b_sp omobj m t m' vr,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    Genv.find_symbol (globalenv lp) object_list_processor._sObjectListUpdateOrder = Some b_ord ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curr ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    Genv.find_symbol (globalenv lp) spawn_object._gFreeObjectList = Some b_free ->
    Genv.find_symbol (globalenv lp) spawn_object._gObjParentGraphNode = Some b_opgn ->
    Genv.find_symbol (globalenv lp) audio_external._sSoundBanks = Some b_sb ->
    Genv.find_symbol (globalenv lp) audio_external._sSoundBanksThatLowerBackgroundMusic = Some b_sbl ->
    Genv.find_symbol (globalenv lp) audio_external._gSequencePlayers = Some b_sp ->
    b_curr <> b_ol -> b_curr <> b_ord -> b_curr <> b_pool ->
    b_ts <> b_ol -> b_ts <> b_ord -> b_ts <> b_pool ->
    Mem.valid_block m b_pool ->
    Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    updateOrder_intact m b_ord ->
    (forall k, 0 <= k < 16 -> forall m0, udo_post b_pool b_ol b_ord omobj m m0 ->
      exists bf of_, Mem.load Mptr m0 b_ola (104 * k + 96) = Some (Vptr bf of_) /\
        exists kl, doc_chain_k b_pool omobj m0 (b_ola, Ptrofs.repr (104 * k)) kl bf of_) ->
    (forall m0 b_c o_c b_ri o_ri sz, (sz = 4 \/ sz = 2) ->
      (exists co_obj o_ri_f,
        (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj /\
        field_offset (genv_cenv (globalenv lp)) object_list_processor._respawnInfo (co_members co_obj) = OK (o_ri_f, Full) /\
        Mem.load Mptr m0 b_c (Ptrofs.unsigned (Ptrofs.add o_c (Ptrofs.repr o_ri_f))) = Some (Vptr b_ri o_ri)) ->
      udo_respawn_disjoint b_pool b_ol b_ord b_curr omobj b_ri o_ri sz) ->
    (forall k, 0 <= k < 16 -> forall m0 b_c o_c k0 b_n o_n,
      doc_aligned_obj b_pool omobj b_c o_c ->
      doc_chain_k b_pool omobj m0 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n ->
      udo_unload_disj (udo_unload_keep b_pool b_ol b_ord omobj m0 (b_ola, Ptrofs.repr (104 * k)) k0 b_n o_n)
        b_pool b_ol b_ord b_free b_opgn b_sb b_sbl b_sp b_c o_c) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_list_processor.f_unload_deactivated_objects) nil t m' vr ->
    t = E0 /\ udo_post b_pool b_ol b_ord omobj m m' /\
    (forall ist, Mem.load Mint32 m b_pool (omobj + 308) = Some (Vint ist) -> Mem.load Mint32 m' b_pool (omobj + 308) = Some (Vint ist)).
Proof.
  intros lp bp bola bo br bcurr bts bf bop bsb bsbl bsp om m t m' vr
         H70 Sol Sord Scurr Sts Sfr Sop Ssb Ssbl Ssp Hco Hcr Hcp Hto Htr Htp Hv Lol Hord Hch_all Hna Hunload Hfc.
  exact (op_full70_udo_preserves_pool_and_istat lp bp bola bo br bcurr bts om m t m' vr
           H70 Sol Sord Scurr Sts Hco Hcr Hcp Hto Htr Htp Hv Lol Hord Hch_all Hna
           (fun k Hk m0 bc oc k0 bn on t0 m1 vr0 Hal Hch Hv0 Hfc0 =>
             udo_unload_object_preserves lp bp bo br bf bop bsb bsbl bsp om m0 bc oc
               (bola, Ptrofs.repr (104 * k)) k0 bn on t0 m1 vr0
               H70 Sfr Sop Ssb Ssbl Ssp Hal Hch Hv0 (Hunload k Hk m0 bc oc k0 bn on Hal Hch) Hfc0)
           Hfc).
Qed.
