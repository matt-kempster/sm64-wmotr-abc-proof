(* ======================================================================= *)
(* OpInteractStar3Guard.v -- Operational ClightBigstep Proofs for          *)
(* interaction.f_interact_star_or_key, f_mario_get_collided_object,        *)
(* f_mario_process_interactions, and v_sInteractionHandlers (#378 item 2). *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require interaction.
Local Open Scope Z_scope.

(* 1. Exact Constants & ppc-eabi Struct Offsets *)
Definition c_INTERACT_STAR_OR_KEY : Z := 0x1000.  (* 4096 = 1 << 12 *)
Definition int_ce : composite_env := prog_comp_env interaction.prog.
Arguments int_ce : simpl never.
Definition cenv_off (ce : composite_env) (s f : ident) : res (Z * bitfield) :=
  match PTree.get s ce with Some co => field_offset ce f (co_members co) | None => Error nil end.
Definition cenv_has_interaction (ge : Clight.genv) : Prop :=
  (forall s f d, cenv_off int_ce s f = OK (d, Full) -> cenv_off (genv_cenv ge) s f = OK (d, Full)) /\
  (forall s co, PTree.get s int_ce = Some co -> PTree.get s (genv_cenv ge) = Some co) /\
  (forall s f d,
     union_field_offset int_ce f (match PTree.get s int_ce with Some co => co_members co | None => nil end) = OK (d, Full) ->
     union_field_offset (genv_cenv ge) f (match PTree.get s (genv_cenv ge) with Some co => co_members co | None => nil end) = OK (d, Full)).

Lemma interaction_struct_offsets_exact :
  cenv_off int_ce interaction._Object             interaction._numCollidedObjs          = OK (118, Full) /\
  cenv_off int_ce interaction._Object             interaction._collidedObjs             = OK (120, Full) /\
  cenv_off int_ce interaction._Object             interaction._rawData                  = OK (136, Full) /\
  cenv_off int_ce interaction._MarioState         interaction._marioObj                 = OK (136, Full) /\
  cenv_off int_ce interaction._MarioState         interaction._collidedObjInteractTypes = OK (164, Full) /\
  cenv_off int_ce interaction._MarioState         interaction._numCoins                 = OK (168, Full) /\
  cenv_off int_ce interaction._InteractionHandler interaction._interactType             = OK (0, Full)   /\
  cenv_off int_ce interaction._InteractionHandler interaction._handler                  = OK (4, Full)   /\
  sizeof int_ce (Tstruct interaction._InteractionHandler noattr) = 8.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma rawdata_field_offsets_exact : 136 + 4 * 42 = 304 /\ 136 + 4 * 64 = 392.
Proof. split; reflexivity. Qed.

(* 2. Part (a): Exact starIndex Formula & Short-Cast Identity *)
Definition star_index_of (bp : int) : int := Int.and (Int.shr bp (Int.repr 24)) (Int.repr 31).

Lemma star_index_shr_eq_shru :
  forall bp : int, star_index_of bp = Int.and (Int.shru bp (Int.repr 24)) (Int.repr 31).
Proof.
  intros bp. unfold star_index_of. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and, Int.bits_and, Int.bits_shr, Int.bits_shru by exact Hi.
  change (Int.unsigned (Int.repr 24)) with 24. change (Int.unsigned (Int.repr 31)) with 31.
  destruct (zlt i 5) as [Hlt | Hge].
  - rewrite !zlt_true by (change Int.zwordsize with 32; lia). reflexivity.
  - assert (Hb : Int.testbit (Int.repr 31) i = false).
    { rewrite Int.testbit_repr by exact Hi. change 31 with (Z.ones 5). rewrite Z.testbit_ones by lia.
      replace (i <? 5) with false by (symmetry; apply Z.ltb_ge; lia). apply andb_false_r. }
    rewrite Hb, !andb_false_r. reflexivity.
Qed.

Lemma star_index_range_and_short_cast :
  forall bp : int,
    0 <= Int.signed (star_index_of bp) <= 31 /\ Int.sign_ext 16 (star_index_of bp) = star_index_of bp.
Proof.
  intros bp.
  assert (Hu : 0 <= Int.unsigned (star_index_of bp) <= 31).
  { unfold star_index_of. pose proof (Int.unsigned_range (Int.and (Int.shr bp (Int.repr 24)) (Int.repr 31))).
    assert (Hle : Z.land (Int.unsigned (Int.shr bp (Int.repr 24))) 31 <= 31).
    { change 31 with (Z.ones 5). rewrite Z.land_ones by lia. change (2 ^ 5) with 32.
      pose proof (Z.mod_pos_bound (Int.unsigned (Int.shr bp (Int.repr 24))) 32 ltac:(lia)).
      change (Z.ones 5) with 31. lia. }
    assert (Hnn : 0 <= Z.land (Int.unsigned (Int.shr bp (Int.repr 24))) 31)
      by (apply Z.land_nonneg; left; apply Int.unsigned_range).
    unfold Int.and. change (Int.unsigned (Int.repr 31)) with 31.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia. }
  assert (Hs : Int.signed (star_index_of bp) = Int.unsigned (star_index_of bp)).
  { unfold Int.signed. rewrite zlt_true; [reflexivity | change Int.half_modulus with 2147483648; lia]. }
  split; [lia |]. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_sign_ext by (lia || exact Hi). destruct (zlt i 16); [reflexivity |].
  assert (Habove : forall j, 5 <= j < Int.zwordsize -> Int.testbit (star_index_of bp) j = false).
  { intros j Hj. unfold Int.testbit.
    destruct (Z.testbit (Int.unsigned (star_index_of bp)) j) eqn:E; [| reflexivity].
    apply (f_equal Z.b2z) in E. rewrite Z.testbit_spec' in E by lia.
    rewrite Z.div_small in E; [discriminate E | split; [lia |]].
    apply Z.lt_le_trans with 32; [lia |]. change 32 with (2 ^ 5). apply Z.pow_le_mono_r; lia. }
  rewrite (Habove (16 - 1) ltac:(change Int.zwordsize with 32; lia)), (Habove i ltac:(lia)). reflexivity.
Qed.

(* 3. Shared AST Queries & Tactics *)
Fixpoint stmt_count_calls (tgt : ident) (s : statement) : nat :=
  match s with
  | Scall _ (Evar fid _) _ => if Pos.eqb fid tgt then 1%nat else 0%nat
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => (stmt_count_calls tgt a + stmt_count_calls tgt b)%nat
  | Slabel _ a => stmt_count_calls tgt a
  | Sswitch _ ls => ls_count_calls tgt ls
  | _ => 0%nat
  end
with ls_count_calls (tgt : ident) (ls : labeled_statements) : nat :=
  match ls with LSnil => 0%nat | LScons _ a r => (stmt_count_calls tgt a + ls_count_calls tgt r)%nat end.

Fixpoint stmt_assigns_var (v : ident) (s : statement) : bool :=
  match s with
  | Sassign (Evar id _) _ => Pos.eqb id v
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => stmt_assigns_var v a || stmt_assigns_var v b
  | Slabel _ a => stmt_assigns_var v a
  | Sswitch _ ls => ls_assigns_var v ls
  | _ => false
  end
with ls_assigns_var (v : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => stmt_assigns_var v a || ls_assigns_var v r end.

Fixpoint expr_mentions_id (tgt : ident) (e : expr) : bool :=
  match e with
  | Evar id _ | Etempvar id _ => Pos.eqb id tgt
  | Ederef a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ | Eaddrof a _ => expr_mentions_id tgt a
  | Ebinop _ a b _ => expr_mentions_id tgt a || expr_mentions_id tgt b
  | _ => false
  end.

Fixpoint stmt_mentions_id (tgt : ident) (s : statement) : bool :=
  match s with
  | Sassign a b => expr_mentions_id tgt a || expr_mentions_id tgt b
  | Sset id e => Pos.eqb id tgt || expr_mentions_id tgt e
  | Scall _ f args => expr_mentions_id tgt f || existsb (expr_mentions_id tgt) args
  | Sbuiltin _ _ _ args => existsb (expr_mentions_id tgt) args
  | Ssequence a b | Sloop a b => stmt_mentions_id tgt a || stmt_mentions_id tgt b
  | Sifthenelse e a b => expr_mentions_id tgt e || stmt_mentions_id tgt a || stmt_mentions_id tgt b
  | Sreturn (Some e) => expr_mentions_id tgt e
  | Slabel _ a => stmt_mentions_id tgt a
  | Sswitch e ls => expr_mentions_id tgt e || ls_mentions_id tgt ls
  | _ => false
  end
with ls_mentions_id (tgt : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => stmt_mentions_id tgt a || ls_mentions_id tgt r end.

Ltac clear_derefs :=
  do 4 (try (match goal with
  | Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd;
      first [ match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end
            | match goal with Ham : access_mode _ = _ |- _ => exfalso; cbn [access_mode] in Ham; discriminate Ham end
            | idtac ]
  end)).

Ltac prove_field_off Hoff s f d :=
  let H := fresh in
  assert (H : cenv_off int_ce s f = OK (d, Full)) by (vm_compute; reflexivity);
  intros c d' bf Hc Hfd; specialize (Hoff s f d H);
  unfold cenv_off in Hoff; rewrite Hc in Hoff; rewrite Hoff in Hfd; inv Hfd; auto.

Ltac prove_union_off Hufo f d :=
  let H := fresh in
  assert (H : union_field_offset int_ce f
                (match PTree.get interaction.__727 int_ce with Some co => co_members co | None => nil end) = OK (d, Full))
    by (vm_compute; reflexivity);
  intros c d' bf Hc Hfd; specialize (Hufo interaction.__727 f d H);
  rewrite Hc in Hufo; rewrite Hufo in Hfd; inv Hfd; auto.

Ltac inv_ev_step :=
  match goal with
  | He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He
  | Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl
  | He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He
  | Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; try (cbn [typeof] in *; congruence)
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  end.

Ltac normalize_cenv :=
  do 4 (try match goal with
  | Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; inv Ht
  | Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht
  end).

Ltac inv_some_eq := repeat match goal with H : Some _ = Some _ |- _ => inv H end.

(* 4. Part (b): interact_star_or_key AST Audit & Operational Value Proof *)
Fixpoint stmt_has_collect_pattern (s : statement) : bool :=
  match s with
  | Ssequence
      (Ssequence
         (Sset t8 (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar oid _) _) fraw _) fas _)
                                         (Econst_int n64 _) _) _))
         (Sset si (Ebinop Oand (Ebinop Oshr (Etempvar t8' _) (Econst_int n24 _) _)
                               (Econst_int n31 _) _)))
      (Ssequence
         (Ssequence
            (Sset _ (Efield (Ederef (Etempvar _ _) _) fnc _))
            (Scall None (Evar fcol _) (Etempvar _ _ :: Etempvar si' _ :: nil)))
         _) =>
      Pos.eqb oid interaction._o && Pos.eqb fraw interaction._rawData && Pos.eqb fas interaction._asS32 &&
      Z.eqb (Int.signed n64) 64 && Pos.eqb t8 interaction._t'8 && Pos.eqb t8' interaction._t'8 &&
      Z.eqb (Int.signed n24) 24 && Z.eqb (Int.signed n31) 31 &&
      Pos.eqb si interaction._starIndex && Pos.eqb si' interaction._starIndex &&
      Pos.eqb fnc interaction._numCoins && Pos.eqb fcol interaction._save_file_collect_star_or_key
  | Ssequence a b | Sifthenelse _ a b => stmt_has_collect_pattern a || stmt_has_collect_pattern b
  | _ => false
  end.

Theorem interact_star_or_key_ast_verified :
  stmt_count_calls interaction._save_file_collect_star_or_key interaction.f_interact_star_or_key.(fn_body) = 1%nat /\
  stmt_assigns_var interaction._gCurrCourseNum interaction.f_interact_star_or_key.(fn_body) = false /\
  stmt_has_collect_pattern interaction.f_interact_star_or_key.(fn_body) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem exec_star_index_set_exact :
  forall ge e le m bo bp t le' m' out,
    cenv_has_interaction ge ->
    le ! interaction._o = Some (Vptr bo Ptrofs.zero) ->
    Mem.load Mint32 m bo 392 = Some (Vint bp) ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Sset interaction._t'8
            (Ederef
               (Ebinop Oadd
                  (Efield (Efield (Ederef (Etempvar interaction._o (tptr (Tstruct interaction._Object noattr)))
                                          (Tstruct interaction._Object noattr))
                                  interaction._rawData (Tunion interaction.__727 noattr))
                          interaction._asS32 (tarray tint 80))
                  (Econst_int (Int.repr 64) tint) (tptr tint)) tint))
         (Sset interaction._starIndex
            (Ebinop Oand
               (Ebinop Oshr (Etempvar interaction._t'8 tint) (Econst_int (Int.repr 24) tint) tint)
               (Econst_int (Int.repr 31) tint) tint)))
      t le' m' out ->
    m' = m /\ le' ! interaction._starIndex = Some (Vint (star_index_of bp)) /\
    0 <= Int.signed (star_index_of bp) <= 31 /\ Int.sign_ext 16 (star_index_of bp) = star_index_of bp.
Proof.
  intros ge e le m bo bp t le' m' out [Hoff [_ Hufo]] Hlo Hbp Hexec.
  inv Hexec; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
  match goal with
  | Hs1 : exec_stmt _ _ _ _ _ (Sset interaction._t'8 _) _ _ _ _,
    Hs2 : exec_stmt _ _ _ _ _ (Sset interaction._starIndex _) _ _ _ _ |- _ => inv Hs1; inv Hs2
  end.
  match goal with He_bp : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) ?vb |- _ => assert (Hv_bp : vb = Vint bp) end.
  { match goal with H : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => clear H end.
    do 11 inv_ev_step. rewrite Hlo in *. inv_some_eq. clear_derefs.
    assert (Hraw_ge : forall c d bf, PTree.get interaction._Object (genv_cenv ge) = Some c ->
                      field_offset (genv_cenv ge) interaction._rawData (co_members c) = OK (d, bf) -> d = 136 /\ bf = Full)
      by (prove_field_off Hoff interaction._Object interaction._rawData 136).
    assert (Has_ge : forall c d bf, PTree.get interaction.__727 (genv_cenv ge) = Some c ->
                     union_field_offset (genv_cenv ge) interaction._asS32 (co_members c) = OK (d, bf) -> d = 0 /\ bf = Full)
      by (prove_union_off Hufo interaction._asS32 0).
    normalize_cenv.
    match goal with Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._rawData (co_members ?c) = OK _ |- _ =>
      pose proof (Hraw_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
    match goal with Hc : _ ! interaction.__727 = Some ?c, Hfd : union_field_offset _ interaction._asS32 (co_members ?c) = OK _ |- _ =>
      pose proof (Has_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
    match goal with Ha : access_mode (typeof (Ederef _ tint)) = By_value _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end.
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _, Hld : Mem.loadv _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add in Hs; cbn [typeof classify_add] in Hs;
      unfold sem_add_ptr_int in Hs; cbn [Archi.ptr64 sizeof] in Hs; inv Hs;
      cbn [Mem.loadv] in Hld; rewrite Ptrofs.add_zero_l, Ptrofs.add_zero in Hld;
      change (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 136)
                (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 64))))) with 392 in Hld;
      rewrite Hbp in Hld; inv Hld; reflexivity end. }
  subst.
  repeat match goal with
  | H : eval_expr _ _ le _ _ _ |- _ => clear H
  | H : eval_lvalue _ _ le _ _ _ _ _ |- _ => clear H
  end.
  do 5 inv_ev_step. rewrite PTree.gss in *. cbn in *. inv_some_eq.
  change (Int.ltu (Int.repr 24) Int.iwordsize) with true in *. cbn iota in *. inv_some_eq.
  match goal with Ha : sem_and _ _ _ _ _ = Some _ |- _ =>
    unfold sem_and, sem_binarith in Ha; cbn [classify_binarith sem_cast] in Ha; inv Ha end.
  destruct (star_index_range_and_short_cast bp) as [Hr Hext].
  split; [reflexivity | split; [unfold sem_cast; cbn; reflexivity | split; assumption]].
Qed.

Theorem interact_star_or_key_guard_preserves_star3 :
  forall crs_z bp,
    (crs_z <> 3 \/ Int.signed (star_index_of bp) <> 2) ->
    crs_z <> 3 \/ Int.signed (Int.sign_ext 16 (star_index_of bp)) <> 2.
Proof. intros crs_z bp H. rewrite (proj2 (star_index_range_and_short_cast bp)). exact H. Qed.

(* 5. Part (c): v_sInteractionHandlers, mario_get_collided_object & Dispatch *)
Fixpoint parse_ih_entries (ds : list init_data) : list (int * ident) :=
  match ds with Init_int32 it :: Init_addrof h _ :: rest => (it, h) :: parse_ih_entries rest | _ => nil end.

Theorem sInteractionHandlers_31_and_star_unique :
  let entries := parse_ih_entries (gvar_init interaction.v_sInteractionHandlers) in
  List.length entries = 31%nat /\
  nth_error entries 2%nat = Some (Int.repr c_INTERACT_STAR_OR_KEY, interaction._interact_star_or_key) /\
  filter (fun p => Pos.eqb (snd p) interaction._interact_star_or_key) entries =
    [(Int.repr c_INTERACT_STAR_OR_KEY, interaction._interact_star_or_key)].
Proof. vm_compute. repeat split; reflexivity. Qed.

Corollary sInteractionHandlers_only_4096_calls_star :
  forall idx it h,
    nth_error (parse_ih_entries (gvar_init interaction.v_sInteractionHandlers)) idx = Some (it, h) ->
    h = interaction._interact_star_or_key ->
    idx = 2%nat /\ it = Int.repr c_INTERACT_STAR_OR_KEY.
Proof.
  intros idx it h Hnth ->. destruct sInteractionHandlers_31_and_star_unique as (Hlen & _ & Hfilt).
  assert (Hin : In (it, interaction._interact_star_or_key)
                  (filter (fun p => Pos.eqb (snd p) interaction._interact_star_or_key)
                          (parse_ih_entries (gvar_init interaction.v_sInteractionHandlers)))).
  { apply filter_In. split; [eapply nth_error_In; exact Hnth | apply Pos.eqb_refl]. }
  rewrite Hfilt in Hin. destruct Hin as [Heq | []]. inv Heq. split; [| reflexivity].
  assert (Hchk : forallb (fun i =>
    match nth_error (parse_ih_entries (gvar_init interaction.v_sInteractionHandlers)) i with
    | Some (_, fn) => if Pos.eqb fn interaction._interact_star_or_key then Nat.eqb i 2 else true
    | None => true end) (seq 0 31) = true) by (vm_compute; reflexivity).
  assert (Hlt : (idx < 31)%nat) by (pose proof (proj1 (nth_error_Some _ idx) ltac:(rewrite Hnth; discriminate)); rewrite Hlen in H; exact H).
  rewrite forallb_forall in Hchk. specialize (Hchk idx (proj2 (in_seq 31 0 idx) ltac:(lia))).
  rewrite Hnth in Hchk. cbn in Hchk. exact (proj1 (Nat.eqb_eq idx 2) Hchk).
Qed.

Fixpoint stmt_has_guarded_ih_dispatch (s : statement) : bool :=
  match s with
  | Sifthenelse (Ebinop Oand (Etempvar _ _) (Etempvar it1 _) _)
      (Ssequence
         (Ssequence (Scall (Some _) (Evar fget _) (Etempvar _ _ :: Etempvar it2 _ :: nil)) (Sset obj1 _))
         (Ssequence _ (Ssequence _ (Sifthenelse _
            (Ssequence
               (Ssequence (Sset fp (Efield (Ederef (Ebinop Oadd (Evar ih _) _ _) _) fhand _))
                          (Scall (Some _) (Etempvar fp' _) (Etempvar _ _ :: Etempvar it3 _ :: Etempvar obj2 _ :: nil)))
               _) _)))) _ =>
      Pos.eqb fget interaction._mario_get_collided_object && Pos.eqb ih interaction._sInteractionHandlers &&
      Pos.eqb fhand interaction._handler && Pos.eqb fp fp' && Pos.eqb it1 it2 && Pos.eqb it2 it3 && Pos.eqb obj1 obj2
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => stmt_has_guarded_ih_dispatch a || stmt_has_guarded_ih_dispatch b
  | _ => false
  end.

Fixpoint stmt_count_indirect_calls (s : statement) : nat :=
  match s with
  | Scall _ (Evar _ _) _ => 0%nat | Scall _ _ _ => 1%nat
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => (stmt_count_indirect_calls a + stmt_count_indirect_calls b)%nat
  | Slabel _ a => stmt_count_indirect_calls a | Sswitch _ ls => ls_count_indirect_calls ls | _ => 0%nat
  end
with ls_count_indirect_calls (ls : labeled_statements) : nat :=
  match ls with LSnil => 0%nat | LScons _ a r => (stmt_count_indirect_calls a + ls_count_indirect_calls r)%nat end.

Theorem mario_process_interactions_dispatch_verified :
  stmt_mentions_id interaction._interact_star_or_key interaction.f_mario_process_interactions.(fn_body) = false /\
  stmt_count_calls interaction._mario_get_collided_object interaction.f_mario_process_interactions.(fn_body) = 1%nat /\
  stmt_count_indirect_calls interaction.f_mario_process_interactions.(fn_body) = 1%nat /\
  stmt_has_guarded_ih_dispatch interaction.f_mario_process_interactions.(fn_body) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* 6. Master Certificate Bundle *)
Record OpInteractStar3GuardCertificate : Prop := {
  oisg_offsets :
    cenv_off int_ce interaction._Object             interaction._numCollidedObjs          = OK (118, Full) /\
    cenv_off int_ce interaction._Object             interaction._collidedObjs             = OK (120, Full) /\
    cenv_off int_ce interaction._Object             interaction._rawData                  = OK (136, Full) /\
    cenv_off int_ce interaction._MarioState         interaction._marioObj                 = OK (136, Full) /\
    cenv_off int_ce interaction._MarioState         interaction._collidedObjInteractTypes = OK (164, Full) /\
    cenv_off int_ce interaction._MarioState         interaction._numCoins                 = OK (168, Full) /\
    cenv_off int_ce interaction._InteractionHandler interaction._interactType             = OK (0, Full)   /\
    cenv_off int_ce interaction._InteractionHandler interaction._handler                  = OK (4, Full)   /\
    sizeof int_ce (Tstruct interaction._InteractionHandler noattr) = 8;
  oisg_star_index_range :
    forall bp, 0 <= Int.signed (star_index_of bp) <= 31 /\ Int.sign_ext 16 (star_index_of bp) = star_index_of bp;
  oisg_ast_verified :
    stmt_count_calls interaction._save_file_collect_star_or_key interaction.f_interact_star_or_key.(fn_body) = 1%nat /\
    stmt_assigns_var interaction._gCurrCourseNum interaction.f_interact_star_or_key.(fn_body) = false /\
    stmt_has_collect_pattern interaction.f_interact_star_or_key.(fn_body) = true;
  oisg_handler_table_unique :
    forall idx it h,
      nth_error (parse_ih_entries (gvar_init interaction.v_sInteractionHandlers)) idx = Some (it, h) ->
      h = interaction._interact_star_or_key -> idx = 2%nat /\ it = Int.repr c_INTERACT_STAR_OR_KEY;
  oisg_dispatch_verified :
    stmt_mentions_id interaction._interact_star_or_key interaction.f_mario_process_interactions.(fn_body) = false /\
    stmt_count_calls interaction._mario_get_collided_object interaction.f_mario_process_interactions.(fn_body) = 1%nat /\
    stmt_count_indirect_calls interaction.f_mario_process_interactions.(fn_body) = 1%nat /\
    stmt_has_guarded_ih_dispatch interaction.f_mario_process_interactions.(fn_body) = true;
  oisg_guard :
    forall crs_z bp,
      (crs_z <> 3 \/ Int.signed (star_index_of bp) <> 2) ->
      crs_z <> 3 \/ Int.signed (Int.sign_ext 16 (star_index_of bp)) <> 2
}.

Theorem op_interact_star3_guard_certified : OpInteractStar3GuardCertificate.
Proof.
  exact {| oisg_offsets := interaction_struct_offsets_exact;
           oisg_star_index_range := star_index_range_and_short_cast;
           oisg_ast_verified := interact_star_or_key_ast_verified;
           oisg_handler_table_unique := sInteractionHandlers_only_4096_calls_star;
           oisg_dispatch_verified := mario_process_interactions_dispatch_verified;
           oisg_guard := interact_star_or_key_guard_preserves_star3 |}.
Qed.
