(* ======================================================================= *)
(* OpTopROTables70.v -- Unconditional 70-TU Read-Only & Zero-Global        *)
(* Preservation via JRBTopSpec Clause 7 (`Mem.unchanged_on` for ANY b0).   *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario save_file interaction level_script debug game_init level_update level_main_scripts.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpLevelScriptAndInitEval OpFull69ReadOnlyTables OpTopFull70Engine.
Local Open Scope Z_scope.
(* 1. Upgraded External-Call Framing for ANY Valid Unreachable Block `b0` *)
Local Lemma ro_no_blk_from_1byte : forall b0 m',
  (forall b o mv, Mem.loadbytes m' b o 1 = Some [mv] -> memval_no_blk b0 mv) -> mem_no_blk_ptr b0 m'.
Proof.
  intros b0 m' H1 b ofs n bytes mv Hlb Hin; destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m' b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bytes) by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & E1).
  assert (Hb2' : Mem.loadbytes m' b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2) by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia)) as (bm & b3 & Hbm & _ & E2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
  destruct bm as [| m0 [|]]; cbn in Lm; try lia.
  assert (Em0 : nth k bytes Undef = m0) by (rewrite E1, E2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity).
  rewrite Em0; eapply H1; exact Hbm.
Qed.
Local Lemma ro_lb1_unch_rev : forall P m m' b o mv,
  Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> P b o ->
  Mem.loadbytes m' b o 1 = Some [mv] -> Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'.
  assert (Hrp' : Mem.range_perm m' b o (o + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hlb').
  assert (Hvb : Mem.valid_block m b) by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hrp : Mem.range_perm m b o (o + 1) Cur Readable)
    by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia)))).
  destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb].
  assert (Hlb2 : Mem.loadbytes m' b o 1 = Some bs) by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
  rewrite Hlb' in Hlb2; inv Hlb2; exact Hlb.
Qed.
Theorem spec_abi_extcall_preserves_any_noblk_unch :
  forall ge b_save bm b_pool b0 ef vargs m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    match ef with EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls | _ => True end ->
    external_call ef ge vargs m t vres m' ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b_save bm b_pool b0 ef vargs m t vres m' (Hb0 & Hbc & Hsq & Hsc & Her & Hew & Hn64 & Hbi) Hwl Hec Hvb Hm Hfa.
  assert (Hvb' : Mem.valid_block m' b0) by (eapply external_call_valid_block; eassumption).
  assert (Hub : forall (bd : block) (lo hi : Z) m1 m2, bd <> b0 ->
    Mem.unchanged_on (fun b o => b <> bd \/ o < lo \/ hi <= o) m1 m2 -> Mem.unchanged_on (fun b _ => b = b0) m1 m2)
    by (intros bd lo hi m1 m2 Hne Hu; exact (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Hu)
          (fun bx o k p Ex Hv0 => Mem.unchanged_on_perm _ _ _ Hu bx o k p (or_introl (eq_ind_r (fun y => y <> bd) (not_eq_sym Hne) Ex)) Hv0)
          (fun bx o Ex Hpm => Mem.unchanged_on_contents _ _ _ Hu bx o (or_introl (eq_ind_r (fun y => y <> bd) (not_eq_sym Hne) Ex)) Hpm))).
  destruct ef as [nm sg | | | | | | | | | | |].
  2-12: eapply Hbi in Hec; [| exact I]; destruct Hec as (_ & Hbi0); destruct (Hbi0 b0 Hvb Hm Hfa) as (Hu & Hm' & Hv'); exact (conj Hvb' (conj Hm' (conj Hv' Hu))).
  destruct Hwl as [Hmod | Hhw].
  - cbn [modeled_abi_extcalls In] in Hmod; destruct Hmod as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]].
    + destruct (Hb0 _ _ _ _ _ _ Hec) as (bd & od & len & -> & _ & -> & Enb & Hu & Hwr); inversion Hfa as [| ? ? Hne _]; subst; cbn in Hne.
      split; [exact Hvb' | split; [| exact (conj I (Hub bd _ _ m m' Hne Hu))]].
      apply ro_no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= o)) as [Ho | Hi];
        [eapply Hm; [exact (ro_lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity]
        | assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b; rewrite (Hwr o ltac:(lia)) in Hlb'; inv Hlb'; exact I].
    + destruct (Hbc _ _ _ _ _ _ Hec) as (bs & os & bd & od & len & -> & _ & -> & Enb & Hu & Hcp); inversion Hfa as [| ? ? _ Hfa1]; inversion Hfa1 as [| ? ? Hne _]; subst; cbn in Hne.
      split; [exact Hvb' | split; [| exact (conj I (Hub bd _ _ m m' Hne Hu))]].
      apply ro_no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= o)) as [Ho | Hi];
        [eapply Hm; [exact (ro_lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity]
        | assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b;
          pose proof (Hcp (o - Ptrofs.unsigned od) ltac:(lia)) as Ecp; replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ecp by lia; rewrite Ecp in Hlb'; eapply Hm; [exact Hlb' | left; reflexivity]].
    + destruct (Hsq _ _ _ _ _ _ Hec) as (-> & _ & [r ->] & _); exact (conj Hvb' (conj Hm (conj I (Mem.unchanged_on_refl _ _)))).
    + destruct (Hsc _ _ _ _ _ _ _ (or_introl eq_refl) Hec) as (-> & _ & [r ->]); exact (conj Hvb' (conj Hm (conj I (Mem.unchanged_on_refl _ _)))).
    + destruct (Hsc _ _ _ _ _ _ _ (or_intror eq_refl) Hec) as (-> & _ & [r ->]); exact (conj Hvb' (conj Hm (conj I (Mem.unchanged_on_refl _ _)))).
    + destruct (Her _ _ _ _ _ _ Hec) as (mq & addr & bd & od & nby & st & -> & -> & Enb & Hcase).
      inversion Hfa as [| ? ? _ Hfa1]; inversion Hfa1 as [| ? ? _ Hfa2]; inversion Hfa2 as [| ? ? Hne _]; subst; cbn in Hne.
      destruct Hcase as [[-> _] | (bs & Hlen & Hnn & _ & _ & Hu & Hwr)]; [exact (conj Hvb' (conj Hm (conj I (Mem.unchanged_on_refl _ _)))) |].
      split; [exact Hvb' | split; [| exact (conj I (Hub bd _ _ m m' Hne Hu))]].
      apply ro_no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.signed nby <= o)) as [Ho | Hi];
        [eapply Hm; [exact (ro_lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity]
        | assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b;
          assert (Hrng : Ptrofs.unsigned od <= o < Ptrofs.unsigned od + Int.signed nby) by
            (split; [destruct (Z_le_gt_dec (Ptrofs.unsigned od) o); [lia | exfalso; exact (Hi (or_intror (or_introl ltac:(lia))))]
                    | destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.signed nby)); [lia | exfalso; exact (Hi (or_intror (or_intror ltac:(lia))))]]);
          destruct (nth_error bs (Z.to_nat (o - Ptrofs.unsigned od))) as [by0|] eqn:En;
            [| exfalso; exact (proj2 (nth_error_Some bs (Z.to_nat (o - Ptrofs.unsigned od))) ltac:(lia) En)];
          pose proof (Hwr _ _ En) as Ewr; rewrite Z2Nat.id in Ewr by lia; replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ewr by lia; rewrite Ewr in Hlb'; inv Hlb'; exact I].
    + destruct (Hew _ _ _ _ _ _ Hec) as (_ & _ & _ & _ & _ & st & _ & -> & -> & _); exact (conj Hvb' (conj Hm (conj I (Mem.unchanged_on_refl _ _)))).
  - destruct (Hn64 _ _ _ _ _ _ _ Hhw Hec) as (_ & _ & Hany); destruct (Hany b0 Hvb Hm Hfa) as (Hu & Hm' & Hv'); exact (conj Hvb' (conj Hm' (conj Hv' Hu))).
Qed.
(* 2. Generic Expression Soundness & 70-TU `eval_funcall` RO Preservation *)
Local Lemma ro_sem_unary_no_blk : forall b0 op v1 t1 m v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.
Local Lemma ro_sem_binary_no_blk : forall b0 ge op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
    repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.
Definition is_by_value_ty (ty : type) : bool := match access_mode ty with By_value _ => true | _ => false end.
Local Lemma ro_deref_by_value_no_blk : forall b0 ty m loc ofs bf v,
  mem_no_blk_ptr b0 m -> is_by_value_ty ty = true -> deref_loc ty m loc ofs bf v -> val_no_blk b0 v.
Proof.
  intros b0 ty m loc ofs bf v Hm Hbv Hd; unfold is_by_value_ty in Hbv.
  inv Hd; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]);
    try (lazymatch goal with H : access_mode _ = _ |- _ => rewrite H in Hbv; discriminate Hbv end);
    lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end.
Qed.
Local Lemma ro_deref_ro_tbl_no_blk : forall b0 ty m loc ofs bf v,
  mem_no_blk_ptr b0 m -> is_readonly_table_load_ty ty = true -> deref_loc ty m loc ofs bf v -> val_no_blk b0 v.
Proof.
  intros b0 ty m loc ofs bf v Hm Hrt Hd; apply (ro_deref_by_value_no_blk b0 ty m loc ofs bf v Hm); [| exact Hd].
  destruct ty; cbn in Hrt; try discriminate; [destruct i, s | destruct f | destruct ty]; cbn in Hrt; try discriminate; reflexivity.
Qed.
Fixpoint expr_pv (id0 : ident) (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ | Esizeof _ _ | Ealignof _ _ => true
  | Evar id ty => if Pos.eqb id id0 then is_by_value_ty ty else true
  | Eaddrof a _ => lval_pv id0 a
  | Ederef e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ => expr_pv id0 e1
  | Ebinop _ e1 e2 _ => expr_pv id0 e1 && expr_pv id0 e2
  end
with lval_pv (id0 : ident) (a : expr) : bool :=
  match a with Evar id _ => negb (Pos.eqb id id0) | Ederef e1 _ | Efield e1 _ _ => expr_pv id0 e1 | _ => false end.
Fixpoint exprlist_pv (id0 : ident) (es : list expr) : bool := match es with [] => true | e :: r => expr_pv id0 e && exprlist_pv id0 r end.
Fixpoint stmt_pv (id0 : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn None => true
  | Sreturn (Some e) => expr_pv id0 e | Sset _ rhs => expr_pv id0 rhs
  | Sassign lhs rhs => lval_pv id0 lhs && expr_pv id0 rhs
  | Scall _ fn args => expr_pv id0 fn && exprlist_pv id0 args | Sbuiltin _ _ _ args => exprlist_pv id0 args
  | Ssequence a b | Sloop a b => stmt_pv id0 a && stmt_pv id0 b
  | Sifthenelse c a b => expr_pv id0 c && stmt_pv id0 a && stmt_pv id0 b
  | Slabel _ a => stmt_pv id0 a | Sswitch e ls => expr_pv id0 e && ls_pv id0 ls
  end
with ls_pv (id0 : ident) (ls : labeled_statements) : bool := match ls with LSnil => true | LScons _ a r => stmt_pv id0 a && ls_pv id0 r end.
Local Lemma ro_pv_eval_sound : forall (ge : genv) id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> expr_pv id0 a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_pv id0 a = true -> loc <> b0).
Proof.
  intros ge id0 b0 e le m Hsym He Hle Hm; apply eval_expr_lvalue_ind; cbn [expr_pv lval_pv]; intros;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H). - exact (H0 H1). - eapply ro_sem_unary_no_blk; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [Ha Hb]; eapply ro_sem_binary_no_blk; [exact (H0 Ha) | exact (H2 Hb) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [expr_pv lval_pv typeof] in *.
    + destruct (Pos.eqb i id0) eqn:Eq; [exact (ro_deref_by_value_no_blk b0 t _ _ _ _ _ Hm H2 H1) |].
      assert (Hne : loc <> b0) by (inv H; [exact (He _ _ _ ltac:(eassumption)) | eapply Genv.global_addresses_distinct; [exact (proj1 (Pos.eqb_neq i id0) Eq) | eassumption | exact Hsym]]).
      inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
  - exact (He _ _ _ H). - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1). - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end. - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end.
Qed.
Local Lemma ro_tbl_eval_sound : forall (ge : genv) id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> expr_table_ro id0 a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_table_wr_safe id0 a = true -> loc <> b0).
Proof.
  intros ge id0 b0 e le m Hsym He Hle Hm; apply eval_expr_lvalue_ind; cbn [expr_table_ro lval_table_wr_safe]; intros;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H). - exact (H0 H1). - eapply ro_sem_unary_no_blk; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [Ha Hb]; eapply ro_sem_binary_no_blk; [exact (H0 Ha) | exact (H2 Hb) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [expr_table_ro lval_table_wr_safe typeof] in *.
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + destruct (is_readonly_table_load_ty t) eqn:Hrt; [exact (ro_deref_ro_tbl_no_blk b0 t _ _ _ _ _ Hm Hrt H1) |].
      pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
    + destruct a; try (pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end]).
      destruct t0; try (pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end]).
      destruct (is_readonly_table_load_ty t) eqn:Hrt; [exact (ro_deref_ro_tbl_no_blk b0 t _ _ _ _ _ Hm Hrt H1) |].
      pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
  - exact (He _ _ _ H). - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1). - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end. - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end.
Qed.
Local Lemma ro_fa_of_pv : forall id0 l, exprlist_pv id0 l = true -> Forall (fun e => expr_pv id0 e = true) l.
Proof. induction l; cbn; [constructor | intro H; apply andb_prop in H as [A B]; constructor; [exact A | exact (IHl B)]]. Qed.
Local Lemma ro_fa_of_tbl : forall id0 l, exprlist_table_ro id0 l = true -> Forall (fun e => expr_table_ro id0 e = true) l.
Proof. induction l; cbn; [constructor | intro H; apply andb_prop in H as [A B]; constructor; [exact A | exact (IHl B)]]. Qed.
Theorem op_full70_eval_funcall_preserves_ro_ptrvar :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forallb (fun q => forallb (fun f => stmt_pv id0 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true ->
    forall b fd m vargs t m' vres, Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun bx _ => bx = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hsym Hall b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa.
  assert (Hsw : forall a ls, stmt_pv id0 (Sswitch a ls) = true -> forall n, stmt_pv id0 (seq_of_labeled_statement (select_switch n ls)) = true).
  { assert (Hsq : forall l, ls_pv id0 l = true -> stmt_pv id0 (seq_of_labeled_statement l) = true)
      by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
    intros a ls H n; apply andb_prop in H as [_ H]; apply Hsq; unfold select_switch.
    assert (Hc : forall l, ls_pv id0 l = true -> ls_pv id0 (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_pv id0 l1 = true | None => True end)
      by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
          destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
    destruct (Hc ls H); destruct (select_switch_case n ls); assumption. }
  assert (Hfn : forall fn nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) -> In (id, Gfun (Internal fn)) (prog_defs q) -> stmt_pv id0 (fn_body fn) = true).
  { intros fn nm q id Hin_q Hin_f; assert (Hq69 : In q jrb_full_tus) by (replace jrb_full_tus with (map snd (jrb_core_named_tus ++ jrb_full_ng37_named)) by (rewrite map_app; reflexivity); exact (in_map snd _ _ Hin_q)).
    assert (Hq70 : In q jrb_full_70_tus) by (apply in_or_app; left; exact Hq69).
    rewrite forallb_forall in Hall; specialize (Hall q Hq70); rewrite forallb_forall in Hall.
    exact (Hall fn ltac:(apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hin_f | left; reflexivity])). }
  pose proof (op_full70_eval_funcall_no_blk_generic lp id0 b0 true (expr_pv id0) (lval_pv id0) (stmt_pv id0) H70 Hsym Hfn
    (fun e le m0 He Hle Hm0 => ro_pv_eval_sound _ id0 b0 e le m0 Hsym He Hle Hm0)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ _ H => conj (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ H)))) (proj2 (andb_prop _ _ H))) (fun _ _ H => andb_prop _ _ H) (fun _ _ H => andb_prop _ _ H)
    (fun _ _ H => H) (fun _ H => H) (fun _ _ al H => ro_fa_of_pv id0 al (proj2 (andb_prop _ _ H))) (fun _ _ _ al H => ro_fa_of_pv id0 al H) Hsw (fun _ _ H => H)
    (fun ef va m0 t0 vr m1 Hwl Hec Hv0 Hm0 Hfa0 =>
      let H := spec_abi_extcall_preserves_any_noblk_unch (globalenv lp) b_save bm b_pool b0 ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 Hfa0 in
      conj (proj1 H) (conj (proj1 (proj2 H)) (conj (proj1 (proj2 (proj2 H))) (fun _ => proj2 (proj2 (proj2 H))))))
    b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa) as (A & B & C & D); exact (conj A (conj B (conj C (D eq_refl)))).
Qed.
Theorem op_full70_eval_funcall_preserves_ro_table :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forallb (fun q => forallb (fun f => stmt_table_ro id0 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true ->
    forall b fd m vargs t m' vres, Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun bx _ => bx = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hsym Hall b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa.
  assert (Hsw : forall a ls, stmt_table_ro id0 (Sswitch a ls) = true -> forall n, stmt_table_ro id0 (seq_of_labeled_statement (select_switch n ls)) = true).
  { assert (Hsq : forall l, ls_table_ro id0 l = true -> stmt_table_ro id0 (seq_of_labeled_statement l) = true)
      by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
    intros a ls H n; apply andb_prop in H as [_ H]; apply Hsq; unfold select_switch.
    assert (Hc : forall l, ls_table_ro id0 l = true -> ls_table_ro id0 (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_table_ro id0 l1 = true | None => True end)
      by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
          destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
    destruct (Hc ls H); destruct (select_switch_case n ls); assumption. }
  assert (Hfn : forall fn nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) -> In (id, Gfun (Internal fn)) (prog_defs q) -> stmt_table_ro id0 (fn_body fn) = true).
  { intros fn nm q id Hin_q Hin_f; assert (Hq69 : In q jrb_full_tus) by (replace jrb_full_tus with (map snd (jrb_core_named_tus ++ jrb_full_ng37_named)) by (rewrite map_app; reflexivity); exact (in_map snd _ _ Hin_q)).
    assert (Hq70 : In q jrb_full_70_tus) by (apply in_or_app; left; exact Hq69).
    rewrite forallb_forall in Hall; specialize (Hall q Hq70); rewrite forallb_forall in Hall.
    exact (Hall fn ltac:(apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hin_f | left; reflexivity])). }
  pose proof (op_full70_eval_funcall_no_blk_generic lp id0 b0 true (expr_table_ro id0) (lval_table_wr_safe id0) (stmt_table_ro id0) H70 Hsym Hfn
    (fun e le m0 He Hle Hm0 => ro_tbl_eval_sound _ id0 b0 e le m0 Hsym He Hle Hm0)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ _ H => conj (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ H)))) (proj2 (andb_prop _ _ H))) (fun _ _ H => andb_prop _ _ H) (fun _ _ H => andb_prop _ _ H)
    (fun _ _ H => H) (fun _ H => H) (fun _ _ al H => ro_fa_of_tbl id0 al (proj2 (andb_prop _ _ H))) (fun _ _ _ al H => ro_fa_of_tbl id0 al H) Hsw (fun _ _ H => H)
    (fun ef va m0 t0 vr m1 Hwl Hec Hv0 Hm0 Hfa0 =>
      let H := spec_abi_extcall_preserves_any_noblk_unch (globalenv lp) b_save bm b_pool b0 ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 Hfa0 in
      conj (proj1 H) (conj (proj1 (proj2 H)) (conj (proj1 (proj2 (proj2 H))) (fun _ => proj2 (proj2 (proj2 H))))))
    b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa) as (A & B & C & D); exact (conj A (conj B (conj C (D eq_refl)))).
Qed.
(* 3. Generic 70-TU `Genv.init_mem` Isolation *)
Local Lemma ro_link_chain_no_addrof : forall id0 l p lp,
  tu_no_init_addrof id0 p = true -> forallb (tu_no_init_addrof id0) l = true -> link_chain p l = Some lp -> tu_no_init_addrof id0 lp = true.
Proof.
  Local Transparent Linker_def Linker_vardef Linker_varinit Ctypes.Linker_program Linking.Linker_prog.
  assert (Hvi : forall id0 v1 v2 v, forallb (init_data_no_addrof id0) v1 = true -> forallb (init_data_no_addrof id0) v2 = true -> link_varinit v1 v2 = Some v -> forallb (init_data_no_addrof id0) v = true).
  { intros id0 v1 v2 v H1 H2 Hlk; unfold link_varinit in Hlk; destruct (classify_init v1); destruct (classify_init v2); inv Hlk; try assumption;
      repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c; inv H end; try assumption; reflexivity. }
  assert (Hstep : forall id0 (p1 p2 p : Clight.program), tu_no_init_addrof id0 p1 = true -> tu_no_init_addrof id0 p2 = true -> link p1 p2 = Some p -> tu_no_init_addrof id0 p = true).
  { intros id0 p1 p2 p H1 H2 Hlk; unfold tu_no_init_addrof; apply forallb_forall; intros [id gd] Hin.
    unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk.
    destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
    destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate].
    destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv Hlk.
    unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
    cbn [prog_defs AST.prog_defs program_of_program] in Hin; apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity.
    unfold link_prog_merge in Hin; destruct ((prog_defmap p1) ! id) as [g1|] eqn:E1; destruct ((prog_defmap p2) ! id) as [g2|] eqn:E2; cbn in Hin; try discriminate;
    [ pose proof (proj1 (forallb_forall _ _) H1 _ (in_prog_defmap _ _ E1)) as D1; pose proof (proj1 (forallb_forall _ _) H2 _ (in_prog_defmap _ _ E2)) as D2;
      destruct g1 as [f1|v1], g2 as [f2|v2]; unfold link, Linker_def, link_def in Hin; cbn in D1, D2, Hin; try discriminate;
      [ destruct (link f1 f2); [inv Hin; reflexivity | discriminate]
    | unfold link, Linker_vardef, link_vardef in Hin; destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate]; destruct (link (gvar_init v1) (gvar_init v2)) as [iv|] eqn:Ei; [| discriminate]; destruct (_ && _); [inv Hin | discriminate]; exact (Hvi id0 (gvar_init v1) (gvar_init v2) iv D1 D2 Ei) ]
    | inv Hin; exact (proj1 (forallb_forall _ _) H1 _ (in_prog_defmap _ _ E1))
    | inv Hin; exact (proj1 (forallb_forall _ _) H2 _ (in_prog_defmap _ _ E2)) ]. }
  clear Hvi; intros id0; induction l as [| q r IH]; intros p lp Hp Hl Hch; cbn [forallb link_chain] in Hl, Hch; [inv Hch; exact Hp |].
  apply andb_true_iff in Hl as [Hq Hr]; destruct (link p q) as [pq|] eqn:Hpq; [| discriminate Hch].
  exact (IH pq lp (Hstep id0 p q pq Hp Hq Hpq) Hr Hch).
Qed.
Local Lemma ro_drop_no_blk : forall b0 m b lo hi p m', mem_no_blk_ptr b0 m -> Mem.drop_perm m b lo hi p = Some m' -> mem_no_blk_ptr b0 m'.
Proof.
  intros b0 m b lo hi p m' Hm Hdr; apply ro_no_blk_from_1byte; intros b2 o mv Ho; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Ho o ltac:(lia)) as Hp.
  assert (Hc : b2 <> b \/ o + 1 <= lo \/ hi <= o \/ perm_order p Readable) by (destruct (peq b2 b) as [-> | Hn]; [| left; exact Hn]; destruct (Z_le_gt_dec (o + 1) lo); [right; left; lia |]; destruct (Z_le_gt_dec hi o); [right; right; left; lia |]; right; right; right; exact (Mem.perm_drop_2 _ _ _ _ _ _ Hdr o Cur Readable ltac:(lia) Hp)).
  rewrite (Mem.loadbytes_drop _ _ _ _ _ _ Hdr b2 o 1 Hc) in Ho; exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.
Local Lemma ro_alloc_globals_no_blk : forall (ge : Genv.t fundef type) id0 b0 gl m m',
  Genv.find_symbol ge id0 = Some b0 -> forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) gl = true ->
  mem_no_blk_ptr b0 m -> Genv.alloc_globals ge m gl = Some m' -> mem_no_blk_ptr b0 m'.
Proof.
  assert (Hsz : forall b0 m b p n m', mem_no_blk_ptr b0 m -> store_zeros m b p n = Some m' -> mem_no_blk_ptr b0 m').
  { intros b0 m b p n; pattern m, b, p, n, (store_zeros m b p n); apply store_zeros_ind; clear m b p n;
      [intros m b p n _ _ m' Hm E; inv E; exact Hm | intros m b p n _ _ m1 Hst IH m' Hm E; apply IH; [exact (osr_mem_store_no_blk b0 Mint8unsigned m b p Vzero m1 Hm I Hst) | exact E] | intros; discriminate]. }
  assert (Hid : forall (ge : Genv.t fundef type) id0 b0 idl m b p m', Genv.find_symbol ge id0 = Some b0 -> forallb (init_data_no_addrof id0) idl = true -> mem_no_blk_ptr b0 m -> Genv.store_init_data_list ge m b p idl = Some m' -> mem_no_blk_ptr b0 m').
  { intros ge id0 b0; induction idl as [| d r IH]; intros m b p m' Hs Ha Hm Hst; cbn in Ha, Hst; [inv Hst; exact Hm |].
    apply andb_true_iff in Ha as [Hd Hr]; destruct (Genv.store_init_data ge m b p d) as [m1|] eqn:E1; [| discriminate].
    apply (IH m1 b (p + init_data_size d) m' Hs Hr); [| exact Hst]; destruct d; cbn in Hd, E1; try (eapply osr_mem_store_no_blk; [exact Hm | | exact E1]; exact I); [inv E1; exact Hm |].
    destruct (Genv.find_symbol ge i) as [b'|] eqn:Eb'; [| discriminate]; apply negb_true_iff, Pos.eqb_neq in Hd; eapply osr_mem_store_no_blk; [exact Hm | | exact E1]; cbn; eapply Genv.global_addresses_distinct; [exact Hd | exact Eb' | exact Hs]. }
  intros ge id0 b0; induction gl as [| [id gd] r IH]; intros m m' Hs Ha Hm Hal; cbn [forallb Genv.alloc_globals] in Ha, Hal; [inv Hal; exact Hm |].
  apply andb_true_iff in Ha as [Hg Hr]; destruct (Genv.alloc_global ge m (id, gd)) as [m1|] eqn:Eg; [| discriminate]; apply (IH m1 m' Hs Hr); [| exact Hal]; unfold Genv.alloc_global in Eg; destruct gd as [f | v].
  - destruct (Mem.alloc m 0 1) as [ma ba] eqn:Ea; exact (ro_drop_no_blk b0 _ _ _ _ _ _ (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Ea) Eg).
  - destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [ma ba] eqn:Ea; destruct (store_zeros ma ba 0 (init_data_list_size (gvar_init v))) as [mz|] eqn:Ez; [| discriminate]; destruct (Genv.store_init_data_list ge mz ba 0 (gvar_init v)) as [mi|] eqn:Ei; [| discriminate].
    eapply ro_drop_no_blk; [| exact Eg]; eapply Hid; [exact Hs | exact Hg | | exact Ei]; eapply Hsz; [| exact Ez]; eapply osr_mem_alloc_no_blk; [exact Hm | exact Ea].
Qed.
Theorem full70_init_mem_no_blk_of_no_init_addrof :
  forall lp m_init id0 b0, jrb_linked_full_70 lp -> forallb (tu_no_init_addrof id0) jrb_full_70_tus = true ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 -> Genv.init_mem (program_of_program lp) = Some m_init ->
    Mem.valid_block m_init b0 /\ mem_no_blk_ptr b0 m_init.
Proof.
  intros lp m_init id0 b0 H70 Hall Hsym Hinit; split.
  - unfold Mem.valid_block; rewrite <- (Genv.init_mem_genv_next _ Hinit); exact (Genv.genv_symb_range _ _ Hsym).
  - rewrite forallb_forall in Hall.
    assert (Hlp : tu_no_init_addrof id0 lp = true) by (apply (ro_link_chain_no_addrof id0 (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp); [exact (Hall mario.prog (or_introl eq_refl)) | apply forallb_forall; intros q Hq; exact (Hall q (or_intror Hq)) | exact H70]).
    unfold Genv.init_mem in Hinit; eapply (ro_alloc_globals_no_blk (globalenv lp) id0 b0 (prog_defs lp) Mem.empty m_init Hsym Hlp);
      [intros b ofs n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction | exfalso; exact (Mem.perm_empty _ _ _ _ (Mem.loadbytes_range_perm _ _ _ _ _ Hlb ofs ltac:(lia)))] | exact Hinit].
Qed.
(* 4. 70-TU `vm_compute` Instantiations: 4 RO Tables + 4 Debug/Demo Globals *)
Definition ro_4_ids : list ident := [mario._gMarioState; save_file._gLevelToCourseNumTable; interaction._sInteractionHandlers; level_script._LevelScriptJumpTable].
Definition z4_ids : list ident := [game_init._gShowDebugText; debug._gDebugLevelSelect; level_update._gCurrCreditsEntry; level_update._gCurrDemoInput].
Local Lemma ro_all_fns_70_of_69 : forall P : Clight.function -> bool,
  forallb (fun q => forallb P (prog_internal_fns_ro q)) jrb_full_tus = true ->
  forallb (fun q => forallb P (prog_internal_fns_ro q)) jrb_full_70_tus = true.
Proof. intros P H69; unfold jrb_full_70_tus; rewrite forallb_app, H69; cbn; replace (prog_internal_fns_ro level_main_scripts.prog) with (@nil Clight.function) by (vm_compute; reflexivity); reflexivity. Qed.
Theorem full70_ro4_and_z4_no_init_addrof :
  forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) (ro_4_ids ++ z4_ids) = true.
Proof.
  assert (H1 : forallb (fun p => forallb (fun id0 => tu_no_init_addrof id0 p) z4_ids) jrb_full_70_tus = true) by (vm_compute; reflexivity).
  assert (H2 : forallb (fun id0 => tu_no_init_addrof id0 level_main_scripts.prog) ro_4_ids = true) by (vm_compute; reflexivity).
  pose proof full69_all5_no_init_addrof as H69; rewrite forallb_forall in H1, H2, H69.
  apply forallb_forall; intros id0 Hid; apply in_app_or in Hid as [Hr | Hz]; apply forallb_forall; intros p Hp.
  - unfold jrb_full_70_tus in Hp; apply in_app_or in Hp as [Hp69 | [<- | []]]; [exact (proj1 (forallb_forall _ _) (H69 p Hp69) id0 (ltac:(simpl in Hr |- *; tauto))) | exact (H2 id0 Hr)].
  - exact (proj1 (forallb_forall _ _) (H1 p Hp) id0 Hz).
Qed.
Theorem full70_ro4_static_checks :
  forallb (fun q => forallb (fun f => stmt_pv mario._gMarioState (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true /\
  forallb (fun id0 => forallb (fun q => forallb (fun f => stmt_table_ro id0 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus)
    [save_file._gLevelToCourseNumTable; interaction._sInteractionHandlers; level_script._LevelScriptJumpTable] = true.
Proof.
  split.
  - apply ro_all_fns_70_of_69; vm_compute; reflexivity.
  - pose proof full69_3_tables_no_write_or_escape as H69; rewrite forallb_forall in H69.
    apply forallb_forall; intros id0 Hid; apply ro_all_fns_70_of_69; apply forallb_forall; intros p Hp.
    exact (proj1 (forallb_forall _ _) (H69 p Hp) id0 Hid).
Qed.
(** Honest audit of the 4 zero-init globals: 1-pass `fold_left` checks 0 `Eaddrof` escapes & exact writer counts across all 70 TUs (`lms` has 0 fns). *)
Fixpoint e_na4 (e : expr) : bool :=
  match e with Eaddrof a _ => l_na4 a | Ederef x _ | Eunop _ x _ | Ecast x _ | Efield x _ _ => e_na4 x | Ebinop _ x y _ => e_na4 x && e_na4 y | _ => true end
with l_na4 (a : expr) : bool :=
  match a with Evar id _ => negb (Pos.eqb id game_init._gShowDebugText || Pos.eqb id debug._gDebugLevelSelect || Pos.eqb id level_update._gCurrCreditsEntry || Pos.eqb id level_update._gCurrDemoInput)
  | Ederef x _ | Efield x _ _ => e_na4 x | _ => false end.
Fixpoint s_na4 (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => e_na4 e | Sassign l r => e_na4 l && e_na4 r | Scall _ f al => e_na4 f && forallb e_na4 al
  | Sbuiltin _ _ _ al => forallb e_na4 al | Ssequence a b | Sloop a b => s_na4 a && s_na4 b | Sifthenelse c a b => e_na4 c && s_na4 a && s_na4 b
  | Slabel _ a => s_na4 a | Sswitch e ls => e_na4 e && ls_na4 ls | _ => true end
with ls_na4 (ls : labeled_statements) : bool := match ls with LSnil => true | LScons _ a r => s_na4 a && ls_na4 r end.
Definition z4_step (st : bool * (nat * nat * nat * nat)) (f : Clight.function) : bool * (nat * nat * nat * nat) :=
  let '(ok, (c1, c2, c3, c4)) := st in let b := fn_body f in
  (ok && s_na4 b, (if stmt_no_write_or_addr game_init._gShowDebugText b then c1 else S c1, if stmt_no_write_or_addr debug._gDebugLevelSelect b then c2 else S c2,
                   if stmt_no_write_or_addr level_update._gCurrCreditsEntry b then c3 else S c3, if stmt_no_write_or_addr level_update._gCurrDemoInput b then c4 else S c4)).
Theorem full70_z4_no_addrof_and_writer_counts :
  fold_left (fun st q => fold_left z4_step (prog_internal_fns_ro q) st) jrb_full_tus (true, (0%nat, 0%nat, 0%nat, 0%nat))
  = (true, (1%nat, 1%nat, 2%nat, 2%nat)).
Proof. vm_compute; reflexivity. Qed.
Theorem full70_ro4_init_and_eval_funcall_preserved :
  forall lp b_save bm b_pool gb_gm gb_tbl_crs gb_tbl_int gb_tbl_ls m_init,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some gb_gm ->
    Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some gb_tbl_crs ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some gb_tbl_int ->
    Genv.find_symbol (globalenv lp) level_script._LevelScriptJumpTable = Some gb_tbl_ls ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    let ro_inv b0 m := Mem.valid_block m b0 /\ spec_mem_no_blk b0 m in
    (ro_inv gb_gm m_init /\ ro_inv gb_tbl_crs m_init /\ ro_inv gb_tbl_int m_init /\ ro_inv gb_tbl_ls m_init) /\
    (forall b0, In b0 [gb_gm; gb_tbl_crs; gb_tbl_int; gb_tbl_ls] ->
      forall b fd m vargs t m' vres,
        Genv.find_funct_ptr (globalenv lp) b = Some fd ->
        eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
        ro_inv b0 m -> Forall (spec_val_no_blk b0) vargs ->
        ro_inv b0 m' /\ spec_val_no_blk b0 vres /\ Mem.unchanged_on (fun bx _ => bx = b0) m m').
Proof.
  intros lp b_save bm b_pool gb_gm gb_tbl_crs gb_tbl_int gb_tbl_ls m_init H70 Habi Hgm Hcrs Hint Hls Hinit.
  pose proof full70_ro4_and_z4_no_init_addrof as Hni; rewrite forallb_forall in Hni.
  pose proof full70_ro4_static_checks as [Hpv Htbl]; rewrite forallb_forall in Htbl.
  split; [exact (conj (full70_init_mem_no_blk_of_no_init_addrof lp m_init mario._gMarioState gb_gm H70 (Hni _ (ltac:(simpl; tauto))) Hgm Hinit)
                (conj (full70_init_mem_no_blk_of_no_init_addrof lp m_init save_file._gLevelToCourseNumTable gb_tbl_crs H70 (Hni _ (ltac:(simpl; tauto))) Hcrs Hinit)
                (conj (full70_init_mem_no_blk_of_no_init_addrof lp m_init interaction._sInteractionHandlers gb_tbl_int H70 (Hni _ (ltac:(simpl; tauto))) Hint Hinit)
                      (full70_init_mem_no_blk_of_no_init_addrof lp m_init level_script._LevelScriptJumpTable gb_tbl_ls H70 (Hni _ (ltac:(simpl; tauto))) Hls Hinit)))) |].
  intros b0 [<- | [<- | [<- | [<- | []]]]] b fd m vargs t m' vres Hff Hfc [Hv Hm] Hfa.
    + destruct (op_full70_eval_funcall_preserves_ro_ptrvar lp b_save bm b_pool mario._gMarioState gb_gm H70 Habi Hgm Hpv b fd m vargs t m' vres Hff Hfc Hv Hm Hfa) as (A & B & C & D); exact (conj (conj A B) (conj C D)).
    + destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool save_file._gLevelToCourseNumTable gb_tbl_crs H70 Habi Hcrs (Htbl _ (ltac:(simpl; tauto))) b fd m vargs t m' vres Hff Hfc Hv Hm Hfa) as (A & B & C & D); exact (conj (conj A B) (conj C D)).
    + destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool interaction._sInteractionHandlers gb_tbl_int H70 Habi Hint (Htbl _ (ltac:(simpl; tauto))) b fd m vargs t m' vres Hff Hfc Hv Hm Hfa) as (A & B & C & D); exact (conj (conj A B) (conj C D)).
    + destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool level_script._LevelScriptJumpTable gb_tbl_ls H70 Habi Hls (Htbl _ (ltac:(simpl; tauto))) b fd m vargs t m' vres Hff Hfc Hv Hm Hfa) as (A & B & C & D); exact (conj (conj A B) (conj C D)).
Qed.
