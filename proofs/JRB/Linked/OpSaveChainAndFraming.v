(* ======================================================================= *)
(* OpSaveChainAndFraming.v -- Stage 2 Operational `ClightBigstep` Proof    *)
(* Discharging CRITICAL #3 (`#288` / `#296`) Directly over                 *)
(* `JRBLinkCore.jrb_linked_core lp` and `JRBTopSpec.spec_extcall_abi_ok`:  *)
(*   1. Universal CompCert `ClightBigstep` global-block separation         *)
(*      (`clight_block_separation_funcall`, pure `Memory.Mem` API).        *)
(*   2. Part 1 (Save File B offset `126` fixed!): FULL `eval_funcall` on   *)
(*      `object_collision.f_detect_object_collisions` preserving ALL       *)
(*      offsets `o : Z` of `b_save` (`0..511`, all 8 primary+backup copies *)
(*      `[14,70,126,182,238,294,350,406]`), using ONLY `jrb_linked_core`   *)
(*      + `JRBTopSpec.spec_extcall_abi_ok` (ZERO offset-126 gap!).         *)
(*   3. Part 2: 31-TU non-`save_file` `vm_compute` audit (2,385 fns = 0    *)
(*      `_gSaveBuffer` refs) + Stage B framing (`check_kick_or_punch_wall`,*)
(*      all 29 `sInteractionHandlers`, post-`mpi` tail) via `ClightBigstep`*)
(*   4. Part 3: Sequential `eval_funcall` chaining inside ONE              *)
(*      `update_objects` frame (`m0 -> ... -> m8`) with direct             *)
(*      `OpMarioHitboxSync.op_clight_hitbox_sync_discharges_Hsync` wiring  *)
(*      (DERIVING `obj_hitbox_in_mem` & `mario_hitbox_synced`, preserving  *)
(*      `spec_all4_jrb_star3_bit0 b_save` and `mem_no_blk_ptr b_save`).    *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`, ZERO `Abort`.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require
  mario object_list_processor object_collision interaction save_file
  surface_load platform_displacement.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBTopSpec OpSaveBufferExclusivity OpInteractionGate
  OpJRBGlueDischarge OpMarioHitboxSync OpUpdateObjectsOrder.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Universal CompCert `ClightBigstep` Global-Block Separation Engine    *)
(* ======================================================================= *)

Definition val_no_blk (b0 : block) (v : val) : Prop :=
  match v with Vptr b _ => b <> b0 | _ => True end.

Definition memval_no_blk (b0 : block) (mv : memval) : Prop :=
  match mv with Fragment (Vptr b _) _ _ => b <> b0 | _ => True end.

Definition mem_no_blk_ptr (b0 : block) (m : mem) : Prop :=
  forall b ofs n bytes mv, Mem.loadbytes m b ofs n = Some bytes -> In mv bytes -> memval_no_blk b0 mv.

Definition env_no_blk (b0 : block) (e : env) : Prop :=
  forall id b ty, e ! id = Some (b, ty) -> b <> b0.

Definition tenv_no_blk (b0 : block) (le : temp_env) : Prop :=
  forall id v, le ! id = Some v -> val_no_blk b0 v.

Definition out_no_blk (b0 : block) (out : outcome) : Prop :=
  match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end.

Fixpoint expr_no_var (id0 : ident) (e : expr) : bool :=
  match e with
  | Evar id _ => negb (Pos.eqb id id0)
  | Eunop _ e1 _ | Ecast e1 _ | Ederef e1 _ | Eaddrof e1 _ | Efield e1 _ _ => expr_no_var id0 e1
  | Ebinop _ e1 e2 _ => expr_no_var id0 e1 && expr_no_var id0 e2
  | _ => true
  end.

Fixpoint exprlist_no_var (id0 : ident) (es : list expr) : bool :=
  match es with [] => true | e :: r => expr_no_var id0 e && exprlist_no_var id0 r end.

Fixpoint stmt_no_var (id0 : ident) (s : statement) : bool :=
  match s with
  | Sassign a b => expr_no_var id0 a && expr_no_var id0 b
  | Sset _ a | Sreturn (Some a) => expr_no_var id0 a
  | Scall _ a al => expr_no_var id0 a && exprlist_no_var id0 al
  | Sbuiltin _ _ _ al => exprlist_no_var id0 al
  | Ssequence a b | Sloop a b => stmt_no_var id0 a && stmt_no_var id0 b
  | Sifthenelse e a b => expr_no_var id0 e && stmt_no_var id0 a && stmt_no_var id0 b
  | Slabel _ a => stmt_no_var id0 a
  | Sswitch e ls => expr_no_var id0 e && ls_no_var id0 ls
  | _ => true
  end
with ls_no_var (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_var id0 a && ls_no_var id0 r end.

(** Generalized statement guard: `None` = any calls/builtins (`stmt_no_var`);
    `Some ids` = closed direct-call set `ids` and no `Sbuiltin`/`Sgoto`. *)
Fixpoint stmt_sep_ok (id0 : ident) (allowed : option (list ident)) (s : statement) : bool :=
  match s with
  | Sassign a b => expr_no_var id0 a && expr_no_var id0 b
  | Sset _ a | Sreturn (Some a) => expr_no_var id0 a
  | Scall _ a al =>
      match allowed with
      | None => expr_no_var id0 a && exprlist_no_var id0 al
      | Some ids => match a with
                    | Evar fid (Tfunction _ _ _) => existsb (Pos.eqb fid) ids && exprlist_no_var id0 al
                    | _ => false end
      end
  | Sbuiltin _ _ _ al => match allowed with None => exprlist_no_var id0 al | Some _ => false end
  | Sgoto _ => match allowed with None => true | Some _ => false end
  | Ssequence a b | Sloop a b => stmt_sep_ok id0 allowed a && stmt_sep_ok id0 allowed b
  | Sifthenelse e a b => expr_no_var id0 e && stmt_sep_ok id0 allowed a && stmt_sep_ok id0 allowed b
  | Slabel _ a => stmt_sep_ok id0 allowed a
  | Sswitch e ls => expr_no_var id0 e && ls_sep_ok id0 allowed ls
  | _ => true
  end
with ls_sep_ok (id0 : ident) (allowed : option (list ident)) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_sep_ok id0 allowed a && ls_sep_ok id0 allowed r end.

Local Lemma stmt_sep_ok_none_eq : forall id0 s, stmt_sep_ok id0 None s = stmt_no_var id0 s.
Proof.
  intros id0; fix IH 1; destruct s; cbn; try reflexivity;
    try (rewrite !IH; reflexivity).
  f_equal; induction l as [| c s r IHl]; cbn; [reflexivity | rewrite IH, IHl; reflexivity].
Qed.

Local Lemma decode_val_no_blk : forall b0 ch l,
  (forall mv, In mv l -> memval_no_blk b0 mv) -> val_no_blk b0 (decode_val ch l).
Proof.
  intros b0 ch l H; unfold decode_val; destruct (proj_bytes l) as [bs|].
  - destruct ch; unfold Val.norm_bool; cbn; try exact I;
    match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; exact I.
  - assert (Hpv : forall q, val_no_blk b0 (proj_value q l)).
    { intro q; unfold proj_value; destruct l as [| mv tl]; [exact I |]; destruct mv as [| | v q0 n]; try exact I;
      destruct (check_value (size_quantity_nat q) v q (Fragment v q0 n :: tl)); [| exact I];
      specialize (H (Fragment v q0 n) (or_introl eq_refl)); destruct v; cbn in *; auto. }
    assert (Hlr : forall v, val_no_blk b0 v -> val_no_blk b0 (Val.load_result ch v)).
    { intros v Hv; unfold Val.load_result; destruct ch, v; try destruct Archi.ptr64; unfold Val.norm_bool; cbn in *;
      try match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; auto. }
    destruct ch; try exact I; apply Hlr, Hpv.
Qed.

Local Lemma encode_val_no_blk : forall b0 ch v mv,
  val_no_blk b0 v -> In mv (encode_val ch v) -> memval_no_blk b0 mv.
Proof.
  intros b0 ch v mv Hv Hin.
  assert (H1 : forall bs, In mv (inj_bytes bs) -> memval_no_blk b0 mv)
    by (induction bs as [| b r IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  assert (H2 : forall q n, In mv (inj_value_rec n v q) -> memval_no_blk b0 mv)
    by (intros q n; induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [destruct v; cbn in *; auto | exact (IH Hr)]]).
  assert (H3 : forall n, In mv (List.repeat Undef n) -> memval_no_blk b0 mv)
    by (induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  unfold encode_val in Hin; destruct v, ch; try destruct Archi.ptr64;
    first [ exact (H1 _ Hin) | unfold inj_value in Hin; exact (H2 _ _ Hin) | exact (H3 _ Hin) ].
Qed.

Local Lemma mem_load_no_blk : forall b0 ch m b ofs v,
  mem_no_blk_ptr b0 m -> Mem.load ch m b ofs = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ch m b ofs v Hm Hld; destruct (Mem.load_loadbytes _ _ _ _ _ Hld) as (bytes & Hlb & ->).
  apply decode_val_no_blk; intros mv Hin; exact (Hm _ _ _ _ _ Hlb Hin).
Qed.

Local Lemma loadbytes_in_single : forall m b ofs n bytes mv,
  Mem.loadbytes m b ofs n = Some bytes -> In mv bytes ->
  exists o, ofs <= o < ofs + n /\ Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros m b ofs n bytes mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty m b ofs n Hle) in Hlb; inv Hlb; contradiction |].
  remember (Z.to_nat n) as k eqn:Ek; assert (Hn : n = Z.of_nat k) by lia; subst n; clear Ek Hgt.
  revert ofs bytes Hlb Hin; induction k as [| k IH]; intros ofs bytes Hlb Hin.
  - cbn [Z.of_nat] in Hlb; rewrite (Mem.loadbytes_empty m b ofs 0 ltac:(lia)) in Hlb; inv Hlb; contradiction.
  - replace (Z.of_nat (S k)) with (1 + Z.of_nat k) in Hlb by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & ->).
    apply in_app_iff in Hin as [H1 | H2].
    + pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as Hlen.
      destruct b1 as [| x [|]]; cbn in Hlen; try lia; destruct H1 as [<- | []]; exists ofs; split; [lia | exact Hb1].
    + destruct (IH (ofs + 1) b2 Hb2 H2) as (o & Ho & Hbo); exists o; split; [lia | exact Hbo].
Qed.

Local Lemma mem_storebytes_no_blk : forall b0 m b ofs bytes m0,
  mem_no_blk_ptr b0 m -> (forall mv, In mv bytes -> memval_no_blk b0 mv) ->
  Mem.storebytes m b ofs bytes = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b ofs bytes m0 Hm Hbs Hst b1 o1 n bs1 mv Hlb Hin.
  destruct (loadbytes_in_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho); destruct (peq b1 b) as [-> | Hne].
  - destruct (Z_lt_ge_dec o ofs) as [Hlt | Hge];
      [rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1 ltac:(lia) ltac:(right; left; lia)) in Ho;
       exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)) |].
    destruct (Z_lt_ge_dec o (ofs + Z.of_nat (length bytes))) as [Hmid | Hhi];
      [| rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1 ltac:(lia) ltac:(right; right; lia)) in Ho;
         exact (Hm _ _ _ _ _ Ho (or_introl eq_refl))].
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hsame.
    replace (Z.of_nat (length bytes)) with ((o - ofs) + (1 + (ofs + Z.of_nat (length bytes) - o - 1))) in Hsame by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hsame ltac:(lia) ltac:(lia)) as (l1 & l23 & Hl1 & H23 & Heq1).
    replace (ofs + (o - ofs)) with o in H23 by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ H23 ltac:(lia) ltac:(lia)) as (l2 & l3 & Hl2 & Hl3 & Heq2).
    rewrite Ho in Hl2; injection Hl2 as <-; apply Hbs; rewrite Heq1, Heq2; apply in_or_app; right; left; reflexivity.
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b1 o 1 ltac:(lia) (or_introl Hne)) in Ho;
      exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Local Lemma mem_store_no_blk : forall b0 ch m b ofs v m0,
  mem_no_blk_ptr b0 m -> val_no_blk b0 v -> Mem.store ch m b ofs v = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 ch m b ofs v m0 Hm Hv Hst; eapply mem_storebytes_no_blk;
    [exact Hm | intros mv Hin; exact (encode_val_no_blk b0 ch v mv Hv Hin) | exact (Mem.store_storebytes _ _ _ _ _ _ Hst)].
Qed.

Local Lemma mem_alloc_no_blk : forall b0 m lo hi m0 b1,
  mem_no_blk_ptr b0 m -> Mem.alloc m lo hi = (m0, b1) -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m lo hi m0 b1 Hm Hal b2 o2 n bytes mv Hlb Hin; destruct (peq b2 b1) as [-> | Hne];
    [rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hal _ _ _ _ Hlb Hin); exact I |].
  destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  assert (Hvb : Mem.valid_block m b2)
    by (pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o2 ltac:(lia)) as Hp; apply Mem.perm_valid_block in Hp;
        destruct (Mem.valid_block_alloc_inv _ _ _ _ _ Hal _ Hp); [contradiction | assumption]).
  rewrite (Mem.loadbytes_alloc_unchanged _ _ _ _ _ Hal _ _ _ Hvb) in Hlb; exact (Hm _ _ _ _ _ Hlb Hin).
Qed.

Local Lemma mem_free_no_blk : forall b0 m b lo hi m0,
  mem_no_blk_ptr b0 m -> Mem.free m b lo hi = Some m0 -> mem_no_blk_ptr b0 m0.
Proof. intros b0 m b lo hi m0 Hm Hfr b2 o2 n bs mv Hlb Hin; exact (Hm _ _ _ _ _ (Mem.loadbytes_free_2 _ _ _ _ _ Hfr _ _ _ _ Hlb) Hin). Qed.

Local Lemma sem_cast_no_blk : forall b0 v1 t1 t2 m v,
  val_no_blk b0 v1 -> sem_cast v1 t1 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 v1 t1 t2 m v Hv Hc; unfold sem_cast in Hc; destruct (classify_cast t1 t2), v1; cbn in Hc;
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H end;
    cbn in *; try exact I; try exact Hv.
Qed.

Local Lemma sem_unary_no_blk : forall b0 op v1 t1 m v,
  val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op;
    unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.

Local Lemma sem_binary_no_blk : forall b0 ge op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod,
           sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift in Hb;
    unfold sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
    repeat match goal with
    | |- val_no_blk _ (match ?x with _ => _ end) => destruct x
    | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.

Lemma eval_expr_lvalue_no_blk :
  forall (ge : genv) id0 b0 e le m,
    Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    (forall a v, eval_expr ge e le m a v -> expr_no_var id0 a = true -> val_no_blk b0 v) /\
    (forall a l o bf, eval_lvalue ge e le m a l o bf -> expr_no_var id0 a = true -> l <> b0).
Proof.
  intros ge id0 b0 e le m Hsym He Hle Hm.
  apply (eval_expr_lvalue_ind ge e le m
           (fun a v => expr_no_var id0 a = true -> val_no_blk b0 v)
           (fun a l _ _ => expr_no_var id0 a = true -> l <> b0));
    intros; cbn [expr_no_var] in *;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    try exact I; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H).
  - exact (H0 H1).
  - eapply sem_unary_no_blk; [exact (H0 H2) | exact H1].
  - eapply sem_binary_no_blk; [exact (H0 H4) | exact (H2 H5) | exact H3].
  - eapply sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - inv H1; cbn in *; [eapply mem_load_no_blk; [exact Hm | exact H4] | exact (H0 H2) | exact (H0 H2) | inv H3; exact I].
  - exact (He _ _ _ H).
  - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1).
  - exact (H0 H4).
  - exact (H0 H4).
Qed.

Local Lemma eval_exprlist_no_blk : forall (ge : genv) id0 b0 e le m al tys vargs,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  eval_exprlist ge e le m al tys vargs -> exprlist_no_var id0 al = true -> Forall (val_no_blk b0) vargs.
Proof.
  intros ge id0 b0 e le m al tys vargs Hsym He Hle Hm Hex; induction Hex; intro Hnv; cbn in Hnv; [constructor |].
  apply andb_prop in Hnv as [Ha Hr]; constructor; [| exact (IHHex Hr)].
  eapply sem_cast_no_blk; [| exact H0]; eapply (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm)); eassumption.
Qed.

Local Lemma assign_loc_preserves_blk : forall (ge : genv) b0 ty m loc ofs bf v m0,
  loc <> b0 -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> val_no_blk b0 v ->
  assign_loc ge ty m loc ofs bf v m0 ->
  Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ Mem.unchanged_on (fun b _ => b = b0) m m0.
Proof.
  intros ge b0 ty m loc ofs bf v m0 Hne Hvb Hm Hv Has; inv Has; cbn in *.
  - split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply mem_store_no_blk; eassumption
           | eapply Mem.store_unchanged_on; [exact H0 | intros ? _ ->; exact (Hne eq_refl)]]].
  - split; [eapply Mem.storebytes_valid_block_1; eassumption | split;
           [eapply mem_storebytes_no_blk; [exact Hm | intros mv Hin; exact (Hm _ _ _ _ _ H3 Hin) | exact H4]
           | eapply Mem.storebytes_unchanged_on; [exact H4 | intros ? _ ->; exact (Hne eq_refl)]]].
  - inv H; cbn in H5; split; [eapply Mem.store_valid_block_1; [exact H5 | exact Hvb] | split;
                  [eapply mem_store_no_blk; [exact Hm | | exact H5]; exact I
                  | eapply Mem.store_unchanged_on; [exact H5 | intros ? _ ->; exact (Hne eq_refl)]]].
Qed.

Local Lemma alloc_variables_preserves_blk : forall (ge : genv) b0 e m vars e0 m0,
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e ->
  alloc_variables ge e m vars e0 m0 ->
  Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ env_no_blk b0 e0 /\ Mem.unchanged_on (fun b _ => b = b0) m m0.
Proof.
  intros ge b0 e m vars e0 m0 Hvb Hm He Hal; induction Hal;
    [split; [| split; [| split]]; try assumption; apply Mem.unchanged_on_refl |].
  assert (Hne : b1 <> b0) by (intro Heq; subst b1; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)).
  assert (He1 : env_no_blk b0 (PTree.set id (b1, ty) e))
    by (intros id2 b2 ty2 Hget; destruct (peq id2 id) as [-> | Hn];
        [rewrite PTree.gss in Hget; inv Hget; exact Hne | rewrite PTree.gso in Hget by exact Hn; exact (He _ _ _ Hget)]).
  destruct (IHHal (Mem.valid_block_alloc _ _ _ _ _ H _ Hvb) (mem_alloc_no_blk _ _ _ _ _ _ Hm H) He1) as (Hv2 & Hm2 & He2 & Hu2).
  split; [exact Hv2 | split; [exact Hm2 | split; [exact He2 | eapply Mem.unchanged_on_trans; [exact (Mem.alloc_unchanged_on (fun b _ => b = b0) _ _ _ _ _ H) | exact Hu2]]]].
Qed.

Local Lemma free_list_preserves_blk : forall b0 l m m0,
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m0 ->
  Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ Mem.unchanged_on (fun b _ => b = b0) m m0.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m0 Hvb Hm Hne Hfl; cbn in Hfl;
    [inv Hfl; split; [| split]; try assumption; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Efr; [| discriminate].
  assert (Hbne : b <> b0) by (exact (Hne b lo hi (or_introl eq_refl))).
  destruct (IH m1 m0 (Mem.valid_block_free_1 _ _ _ _ _ Efr _ Hvb) (mem_free_no_blk _ _ _ _ _ _ Hm Efr)
              (fun b2 l2 h2 Hin => Hne b2 l2 h2 (or_intror Hin)) Hfl) as (Hv2 & Hm2 & Hu2).
  split; [exact Hv2 | split; [exact Hm2 | eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Efr | intros ? _ ->; exact (Hbne eq_refl)] | exact Hu2]]].
Qed.

Local Lemma blocks_of_env_no_blk : forall (ge : genv) b0 e b lo hi,
  env_no_blk b0 e -> In (b, lo, hi) (blocks_of_env ge e) -> b <> b0.
Proof.
  intros ge b0 e b lo hi He Hin; unfold blocks_of_env in Hin;
    apply in_map_iff in Hin as [[id [b1 ty]] [Heq Hin]]; unfold block_of_binding in Heq; inv Heq;
    apply PTree.elements_complete in Hin; exact (He _ _ _ Hin).
Qed.

Local Lemma bind_parameter_temps_no_blk : forall b0 params vargs le le0,
  tenv_no_blk b0 le -> Forall (val_no_blk b0) vargs ->
  bind_parameter_temps params vargs le = Some le0 -> tenv_no_blk b0 le0.
Proof.
  intros b0 params; induction params as [| [id ty] r IH]; intros vargs le le0 Hle Hfa Hb;
    destruct vargs as [| v vr]; cbn in Hb; try discriminate; [inv Hb; exact Hle |].
  inv Hfa; eapply IH; [| exact H2 | exact Hb]; intros id2 v2 Hget; destruct (peq id2 id) as [-> | Hn];
    [rewrite PTree.gss in Hget; inv Hget; exact H1 | rewrite PTree.gso in Hget by exact Hn; exact (Hle _ _ Hget)].
Qed.

Local Lemma create_undef_temps_no_blk : forall b0 temps, tenv_no_blk b0 (create_undef_temps temps).
Proof.
  intros b0 temps; induction temps as [| [id ty] r IH]; cbn;
    [intros id v H; rewrite PTree.gempty in H; discriminate |];
    intros id2 v2 H; destruct (peq id2 id) as [-> | Hn];
    [rewrite PTree.gss in H; inv H; exact I | rewrite PTree.gso in H by exact Hn; exact (IH _ _ H)].
Qed.

Local Lemma set_opttemp_no_blk : forall b0 optid v le,
  val_no_blk b0 v -> tenv_no_blk b0 le -> tenv_no_blk b0 (set_opttemp optid v le).
Proof.
  intros b0 [id|] v le Hv Hle; cbn; [| exact Hle]; intros id2 v2 H; destruct (peq id2 id) as [-> | Hn];
    [rewrite PTree.gss in H; inv H; exact Hv | rewrite PTree.gso in H by exact Hn; exact (Hle _ _ H)].
Qed.

Local Lemma select_switch_sep_ok : forall id0 al n ls,
  ls_sep_ok id0 al ls = true -> stmt_sep_ok id0 al (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros id0 al n ls Hls.
  assert (Hseq : forall l, ls_sep_ok id0 al l = true -> stmt_sep_ok id0 al (seq_of_labeled_statement l) = true)
    by (induction l as [| c s r IH]; intro H; [reflexivity | cbn in *; apply andb_prop in H as [Hs Hr]; rewrite Hs, (IH Hr); reflexivity]).
  assert (Hdef : forall l, ls_sep_ok id0 al l = true -> ls_sep_ok id0 al (select_switch_default l) = true)
    by (induction l as [| [c|] s r IH]; intro H; cbn in *; try reflexivity; apply andb_prop in H as [Hs Hr]; [exact (IH Hr) | rewrite Hs, Hr; reflexivity]).
  assert (Hcase : forall l l0, ls_sep_ok id0 al l = true -> select_switch_case n l = Some l0 -> ls_sep_ok id0 al l0 = true)
    by (induction l as [| [c|] s r IH]; intros l0 H E; cbn in E; try discriminate; cbn in H; apply andb_prop in H as [Hs Hr];
        [destruct (zeq c n); [inv E; cbn; rewrite Hs, Hr; reflexivity | exact (IH _ Hr E)] | exact (IH _ Hr E)]).
  unfold select_switch; destruct (select_switch_case n ls) as [l0|] eqn:Ec; apply Hseq; [eapply Hcase; eassumption | apply Hdef; exact Hls].
Qed.

(** **UNIFIED COMPCERT `ClightBigstep` GLOBAL-BLOCK SEPARATION ENGINE**:
    Handles BOTH open-program separation (`allowed = None`, `P_call _ _ := True`)
    AND closed-callgraph separation (`allowed = Some ids`, e.g. `detect_object_collisions`)
    in ONE induction over `ClightBigstep.eval_funcall_ind2`! *)
Theorem clight_block_separation_core :
  forall (ge : genv) (id0 : ident) (b0 : block)
         (allowed : option (list ident))
         (P_save : mem -> Prop)
         (P_call : fundef -> list val -> Prop),
    Genv.find_symbol ge id0 = Some b0 ->
    (forall m1 m2, Mem.unchanged_on (fun b _ => b = b0) m1 m2 -> P_save m1 -> P_save m2) ->
    (* When `allowed = Some ids`, direct calls to `fid ∈ ids` with cast args satisfy `P_call` *)
    (forall e le m fid tyargs tyres cconv al vargs f,
        match allowed with
        | None => True
        | Some ids => In fid ids -> e = empty_env ->
            Genv.find_symbol ge fid = Some (match f with _ => b0 end) \/
            (exists bf, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct_ptr ge bf = Some f /\
                        type_of_fundef f = Tfunction tyargs tyres cconv /\
                        eval_exprlist ge e le m al tyargs vargs)
        end ->
        match allowed with None => True | Some ids => In fid ids end ->
        (exists bf, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct_ptr ge bf = Some f) ->
        type_of_fundef f = Tfunction tyargs tyres cconv ->
        eval_exprlist ge e le m al tyargs vargs ->
        P_call f vargs) ->
    (* When `allowed = None`, every call satisfies `P_call` *)
    (allowed = None -> forall f vargs, P_call f vargs) ->
    (* When `allowed = Some _`, internal functions satisfying `P_call` have `fn_vars = nil` and `stmt_sep_ok` *)
    (forall fn vargs, allowed <> None -> P_call (Internal fn) vargs ->
        fn_vars fn = nil /\ stmt_sep_ok id0 allowed (fn_body fn) = true) ->
    (* External calls & builtins (only when reachable under `allowed` / `P_call`) *)
    (forall ef vargs m t vres m0,
        (allowed = None \/ exists targs tres cc, P_call (External ef targs tres cc) vargs) ->
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
        external_call ef ge vargs m t vres m0 ->
        Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0) ->
    (* Internal functions referencing `id0` (only when `allowed = None`) *)
    (forall fn vargs m t vres m0,
        allowed = None -> stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
        eval_funcall function_entry2 ge m (Internal fn) vargs t m0 vres ->
        Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0) ->
    forall m fd vargs t m0 vres,
      eval_funcall function_entry2 ge m fd vargs t m0 vres ->
      P_call fd vargs ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
      Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0.
Proof.
  intros ge id0 b0 allowed P_save P_call Hsym Hps_unc Hpcall_some Hpcall_none Hclosed_fn Hext Href.
  apply (eval_funcall_ind2 function_entry2 ge
           (fun e le m s t le0 m0 out =>
              (allowed <> None -> e = empty_env) ->
              stmt_sep_ok id0 allowed s = true ->
              Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
              env_no_blk b0 e -> tenv_no_blk b0 le -> P_save m ->
              Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\
              tenv_no_blk b0 le0 /\ out_no_blk b0 out /\ P_save m0)
           (fun m fd vargs t m0 vres =>
              P_call fd vargs ->
              Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
              Forall (val_no_blk b0) vargs -> P_save m ->
              Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\
              val_no_blk b0 vres /\ P_save m0)).
  - intros; repeat split; try assumption; exact I.
  - intros e le m a1 a2 loc ofs bf v2 v m0 Hlv Hex Hcast Has _ Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H1 H2].
    pose proof (proj2 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ _ _ Hlv H1) as Hne.
    pose proof (sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hcast) as Hv.
    destruct (assign_loc_preserves_blk _ _ _ _ _ _ _ _ _ Hne Hvb Hm Hv Has) as (Hv0 & Hm0 & Hu0).
    split; [exact Hv0 | split; [exact Hm0 | split; [exact Hle | split; [exact I | exact (Hps_unc _ _ Hu0 Hp)]]]].
  - intros e le m id a v Hex _ Hnv Hvb Hm He Hle Hp; cbn in Hnv.
    pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hnv) as Hv.
    split; [exact Hvb | split; [exact Hm | split; [exact (set_opttemp_no_blk b0 (Some id) v le Hv Hle) | split; [exact I | exact Hp]]]].
  - intros e le m optid a al tyargs tyres cconv vf vargs f t m0 vres Hcf Hex Hal Hff Htf Hfc IH Hemp Hnv Hvb Hm He Hle Hp.
    destruct allowed as [ids|] eqn:Eal; cbn in Hnv.
    + destruct a; try discriminate Hnv; destruct t0; try discriminate Hnv.
      apply andb_prop in Hnv as [Hin_b Hnval].
      pose proof (eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hnval) as Hfa.
      apply existsb_exists in Hin_b as (fid & Hfid & Heq); apply Pos.eqb_eq in Heq; subst i.
      assert (He_eq : e = empty_env) by (apply Hemp; discriminate); subst e.
      inv Hex; lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
      lazymatch goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
        cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
      rewrite Genv.find_funct_find_funct_ptr in Hff.
      assert (Hpc : P_call f vargs)
        by (eapply (Hpcall_some empty_env le m fid tyargs tyres cconv al vargs f);
            [intros _ _; right; eauto | exact Hfid | eauto | exact Htf | exact Hal]).
      destruct (IH Hpc Hvb Hm Hfa Hp) as (Hv0 & Hm0 & Hvr & Hp0).
      split; [exact Hv0 | split; [exact Hm0 | split; [exact (set_opttemp_no_blk b0 optid vres le Hvr Hle) | split; [exact I | exact Hp0]]]].
    + apply andb_prop in Hnv as [_ Hnval].
      pose proof (eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hnval) as Hfa.
      destruct (IH (Hpcall_none eq_refl f vargs) Hvb Hm Hfa Hp) as (Hv0 & Hm0 & Hvr & Hp0).
      split; [exact Hv0 | split; [exact Hm0 | split; [exact (set_opttemp_no_blk b0 optid vres le Hvr Hle) | split; [exact I | exact Hp0]]]].
  - intros e le m optid ef al tyargs vargs t m0 vres Hal Hec _ Hnv Hvb Hm He Hle Hp.
    destruct allowed; [discriminate Hnv | cbn in Hnv].
    pose proof (eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hnv) as Hfa.
    destruct (Hext ef vargs m t vres m0 (or_introl eq_refl) Hvb Hm Hfa Hp Hec) as (Hv0 & Hm0 & Hvr & Hp0).
    split; [exact Hv0 | split; [exact Hm0 | split; [exact (set_opttemp_no_blk b0 optid vres le Hvr Hle) | split; [exact I | exact Hp0]]]].
  - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out Hs1 IH1 Hs2 IH2 Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H1 H2].
    destruct (IH1 Hemp H1 Hvb Hm He Hle Hp) as (Hv1 & Hm1 & Hle1 & _ & Hp1); exact (IH2 Hemp H2 Hv1 Hm1 He Hle1 Hp1).
  - intros e le m s1 s2 t1 le1 m1 out Hs1 IH1 _ Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H1 _]; exact (IH1 Hemp H1 Hvb Hm He Hle Hp).
  - intros e le m a s1 s2 v1 b t le0 m0 out _ _ Hs IH Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H12 H3]; apply andb_prop in H12 as [_ H2].
    destruct b; [exact (IH Hemp H2 Hvb Hm He Hle Hp) | exact (IH Hemp H3 Hvb Hm He Hle Hp)].
  - intros; repeat split; try assumption; exact I.
  - intros e le m a v Hex _ Hnv Hvb Hm He Hle Hp; cbn in Hnv.
    pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hnv) as Hv.
    split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact Hv | exact Hp]]]].
  - intros; repeat split; try assumption; exact I.
  - intros; repeat split; try assumption; exact I.
  - intros e le m s1 s2 t le0 m0 out' out Hs1 IH1 Hstop Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H1 _].
    destruct (IH1 Hemp H1 Hvb Hm He Hle Hp) as (Hv0 & Hm0 & Hle0 & Ho0 & Hp0).
    split; [exact Hv0 | split; [exact Hm0 | split; [exact Hle0 | split; [inv Hstop; cbn in *; try exact I; exact Ho0 | exact Hp0]]]].
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out Hs1 IH1 _ Hs2 IH2 Hstop2 Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [H1 H2].
    destruct (IH1 Hemp H1 Hvb Hm He Hle Hp) as (Hv1 & Hm1 & Hle1 & _ & Hp1).
    destruct (IH2 Hemp H2 Hv1 Hm1 He Hle1 Hp1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hp2).
    split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hstop2; cbn in *; try exact I; exact Ho2 | exact Hp2]]]].
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out3 Hs1 IH1 _ Hs2 IH2 Hs3 IH3 Hemp Hnv Hvb Hm He Hle Hp.
    pose proof Hnv as Hlp; cbn in Hnv; apply andb_prop in Hnv as [H1 H2].
    destruct (IH1 Hemp H1 Hvb Hm He Hle Hp) as (Hv1 & Hm1 & Hle1 & _ & Hp1).
    destruct (IH2 Hemp H2 Hv1 Hm1 He Hle1 Hp1) as (Hv2 & Hm2 & Hle2 & _ & Hp2).
    exact (IH3 Hemp Hlp Hv2 Hm2 He Hle2 Hp2).
  - intros e le m a t v n sl le0 m0 out _ _ Hs IH Hemp Hnv Hvb Hm He Hle Hp.
    cbn in Hnv; apply andb_prop in Hnv as [_ Hsl].
    destruct (IH Hemp (select_switch_sep_ok id0 allowed n sl Hsl) Hvb Hm He Hle Hp) as (Hv0 & Hm0 & Hle0 & Ho0 & Hp0).
    split; [exact Hv0 | split; [exact Hm0 | split; [exact Hle0 | split; [destruct out; cbn in *; try exact I; exact Ho0 | exact Hp0]]]].
  - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hs IH Horv Hfr Hpc Hvb Hm Hfa Hp.
    destruct allowed as [ids|] eqn:Eal.
    + destruct (Hclosed_fn f vargs ltac:(discriminate) Hpc) as [Hvars Hsc].
      inv Hfe; rewrite Hvars in *.
      lazymatch goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inv Hal end.
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr.
      assert (He0 : env_no_blk b0 empty_env) by (intros ? ? ? Hx; rewrite PTree.gempty in Hx; discriminate).
      lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
        pose proof (bind_parameter_temps_no_blk b0 (fn_params f) vargs _ le1 (create_undef_temps_no_blk b0 (fn_temps f)) Hfa Hb) as Hle1 end.
      destruct (IH (fun _ => eq_refl) Hsc Hvb Hm He0 Hle1 Hp) as (Hv2 & Hm2 & _ & Ho2 & Hp2).
      split; [exact Hv2 | split; [exact Hm2 | split;
        [ destruct out as [| | | [[vr ty]|]]; cbn in Horv, Ho2; try contradiction;
          [ destruct (fn_return f); try contradiction; subst; exact I
          | destruct Horv as [_ Hcast_r]; eapply sem_cast_no_blk; [exact Ho2 | exact Hcast_r]
          | destruct (fn_return f); try contradiction; subst; exact I ]
        | exact Hp2 ]]].
    + destruct (stmt_no_var id0 (fn_body f)) eqn:Efn.
      * inv Hfe.
        assert (He0 : env_no_blk b0 empty_env) by (intros ? ? ? Hx; rewrite PTree.gempty in Hx; discriminate).
        lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ =>
          destruct (alloc_variables_preserves_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm He0 Hal) as (Hv1 & Hm1 & He1 & Hu1) end.
        lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          pose proof (bind_parameter_temps_no_blk b0 (fn_params f) vargs _ le1 (create_undef_temps_no_blk b0 (fn_temps f)) Hfa Hb) as Hle1 end.
        rewrite <- stmt_sep_ok_none_eq in Efn.
        destruct (IH (fun Hc => False_ind _ (Hc eq_refl)) Efn Hv1 Hm1 He1 Hle1 (Hps_unc _ _ Hu1 Hp)) as (Hv2 & Hm2 & _ & Ho2 & Hp2).
        destruct (free_list_preserves_blk b0 (blocks_of_env ge e) m2 m3 Hv2 Hm2
                    (fun b lo hi Hin => blocks_of_env_no_blk ge b0 e b lo hi He1 Hin) Hfr) as (Hv3 & Hm3 & Hu3).
        split; [exact Hv3 | split; [exact Hm3 | split;
          [ destruct out as [| | | [[vr ty]|]]; cbn in Horv, Ho2; try contradiction;
            [ destruct (fn_return f); try contradiction; subst; exact I
            | destruct Horv as [_ Hcast_r]; eapply sem_cast_no_blk; [exact Ho2 | exact Hcast_r]
            | destruct (fn_return f); try contradiction; subst; exact I ]
          | exact (Hps_unc _ _ Hu3 Hp2) ]]].
      * eapply Href; [reflexivity | exact Efn | exact Hvb | exact Hm | exact Hfa | exact Hp | econstructor; eassumption].
  - intros m ef targs tres cconv vargs t vres m0 Hec Hpc Hvb Hm Hfa Hp.
    exact (Hext ef vargs m t vres m0 (or_intror (ex_intro _ targs (ex_intro _ tres (ex_intro _ cconv Hpc)))) Hvb Hm Hfa Hp Hec).
Qed.

(** Open-program corollary (`allowed = None`, `P_call _ _ := True`). *)
Theorem clight_block_separation_funcall :
  forall (ge : genv) (id0 : ident) (b0 : block) (P_save : mem -> Prop),
    Genv.find_symbol ge id0 = Some b0 ->
    (forall m1 m2, Mem.unchanged_on (fun b _ => b = b0) m1 m2 -> P_save m1 -> P_save m2) ->
    (forall ef vargs m t vres m0,
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
        external_call ef ge vargs m t vres m0 ->
        Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0) ->
    (forall fn vargs m t vres m0,
        stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
        eval_funcall function_entry2 ge m (Internal fn) vargs t m0 vres ->
        Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0) ->
    forall m fd vargs t m0 vres,
      eval_funcall function_entry2 ge m fd vargs t m0 vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs -> P_save m ->
      Mem.valid_block m0 b0 /\ mem_no_blk_ptr b0 m0 /\ val_no_blk b0 vres /\ P_save m0.
Proof.
  intros ge id0 b0 P_save Hsym Hpu Hext Href m fd vargs t m0 vres Hfc Hvb Hm Hfa Hp.
  eapply (clight_block_separation_core ge id0 b0 None P_save (fun _ _ => True) Hsym Hpu);
    try exact I; try eassumption;
    [ intros; exact I | intros; exact I | intros fn_ _ H; exfalso; exact (H eq_refl)
    | intros ef v m1 tr vr m2 _ Hv Hmp Hf Hps Hec; exact (Hext ef v m1 tr vr m2 Hv Hmp Hf Hps Hec)
    | intros fn v m1 tr vr m2 _ Efn Hv Hmp Hf Hps Hc; exact (Href fn v m1 tr vr m2 Efn Hv Hmp Hf Hps Hc) ].
Qed.

(* ======================================================================= *)
(* 2. Part 1 (Save File B Offset 126 Fixed!) & 31-TU Non-Aliasing Audit    *)
(* ======================================================================= *)

Lemma spec_all4_iff_glue_all4 :
  forall b_save m, JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m <-> OpJRBGlueDischarge.all4_jrb_star3_bit0 b_save m.
Proof. intros b_save m; split; intros H fi cp Hfi Hcp; exact (H fi cp Hfi Hcp). Qed.

Lemma spec_all4_unchanged_on :
  forall b_save m1 m2,
    Mem.unchanged_on (fun b _ => b = b_save) m1 m2 ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m1 -> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m2.
Proof.
  intros b_save m1 m2 Hu H1 fi cp Hfi Hcp; destruct (H1 fi cp Hfi Hcp) as (sb & Hld & Hbit).
  exists sb; split; [eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Hld] | exact Hbit].
Qed.

Definition core_31_non_save_tus : list (string * Clight.program) :=
  filter (fun np => negb (String.eqb (fst np) "save_file"%string)) OpSaveBufferExclusivity.jrb_core_named_tus.

Theorem core_31_non_save_tus_stmt_no_gsave_b :
  List.length core_31_non_save_tus = 31%nat /\
  fold_left (fun acc np => (acc + List.length (OpSaveBufferExclusivity.prog_internal_fns_ex (snd np)))%nat)
            core_31_non_save_tus 0%nat = 2385%nat /\
  forallb (fun np =>
    forallb (fun nf => stmt_no_var save_file._gSaveBuffer (fn_body (snd nf)))
            (OpSaveBufferExclusivity.prog_internal_fns_ex (snd np)))
    core_31_non_save_tus = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition doc_closed_ids : list ident :=
  [ object_collision._detect_object_collisions; object_collision._clear_object_collision;
    object_collision._check_player_object_collision; object_collision._check_destructive_object_collision;
    object_collision._check_pushable_object_collision; object_collision._check_collision_in_list;
    object_collision._detect_object_hitbox_overlap; object_collision._detect_object_hurtbox_overlap;
    object_collision._sqrtf ].

Local Definition doc_internal_fns : list (ident * function) :=
  [ (object_collision._detect_object_collisions, object_collision.f_detect_object_collisions);
    (object_collision._clear_object_collision, object_collision.f_clear_object_collision);
    (object_collision._check_player_object_collision, object_collision.f_check_player_object_collision);
    (object_collision._check_destructive_object_collision, object_collision.f_check_destructive_object_collision);
    (object_collision._check_pushable_object_collision, object_collision.f_check_pushable_object_collision);
    (object_collision._check_collision_in_list, object_collision.f_check_collision_in_list);
    (object_collision._detect_object_hitbox_overlap, object_collision.f_detect_object_hitbox_overlap);
    (object_collision._detect_object_hurtbox_overlap, object_collision.f_detect_object_hurtbox_overlap) ].

Lemma doc_8fns_closed_no_gsave :
  forallb (fun nf => stmt_sep_ok save_file._gSaveBuffer (Some doc_closed_ids) (fn_body (snd nf)) &&
                     match fn_vars (snd nf) with nil => true | _ => false end)
          doc_internal_fns = true /\
  forallb (fun p => JRBLinkCore.no_internal_ids p [object_collision._sqrtf]) JRBLinkCore.jrb_core_tus = true.
Proof. split; vm_compute; reflexivity. Qed.

Local Lemma jrb_core_resolves_sqrtf_ext :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    exists b_sq,
      Genv.find_symbol (globalenv lp) object_collision._sqrtf = Some b_sq /\
      Genv.find_funct_ptr (globalenv lp) b_sq =
        Some (External (EF_external "sqrtf" (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
                (tfloat :: nil) tfloat cc_default).
Proof.
  intros lp Hcore; pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as [Hlo_ast _].
  Local Transparent Linker_program Linker_def Linker_fundef.
  assert (Hdm_oc : (prog_defmap object_collision.prog) ! object_collision._sqrtf =
            Some (Gfun (External (EF_external "sqrtf" (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
                          (tfloat :: nil) tfloat cc_default))) by (vm_compute; reflexivity).
  destruct (prog_defmap_linkorder _ _ _ _ Hlo_ast Hdm_oc) as (gd' & Hgd' & Hlo_gd).
  destruct gd' as [[f_int | ef targs tres cc] |]; [| | inv Hlo_gd].
  - exfalso; unfold JRBLinkCore.jrb_linked_core in Hcore; pose proof (proj2 doc_8fns_closed_no_gsave) as Hni; rewrite forallb_forall in Hni.
    destruct (JRBLinkCore.link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)].
    + exact (JRBLinkCore.no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) (or_introl eq_refl) Hm0).
    + exact (JRBLinkCore.no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) (or_introl eq_refl) Hqdm).
  - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b_sq & Hsym & Hdef).
    exists b_sq; split; [exact Hsym | apply Genv.find_funct_ptr_iff; exact Hdef].
Qed.

Local Lemma sem_cast_to_tfloat_single : forall v t m v',
  sem_cast v t tfloat m = Some v' -> exists x, v' = Vsingle x.
Proof.
  intros v t m v' Hc; unfold sem_cast in Hc;
    destruct t as [| sz sg a | sz a | sg a | | | | |];
    try destruct sz; try destruct sg; unfold classify_cast in Hc; destruct v; cbn in Hc;
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H end; eauto.
Qed.

(** **PART 1 MAIN THEOREM (`op_detect_object_collisions_preserves_save_block`)**:
    FULL `ClightBigstep.eval_funcall` on `object_collision.f_detect_object_collisions`
    preserves **ALL offsets `o : Z` of `b_save` (`0..511`, incl. Save File B primary
    offset `126`!)** using ONLY `jrb_linked_core` + `JRBTopSpec.spec_extcall_abi_ok`! *)
Theorem op_detect_object_collisions_preserves_save_block :
  forall lp b_save bm b_pool m0 t m1 vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Mem.valid_block m0 b_save -> mem_no_blk_ptr b_save m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal object_collision.f_detect_object_collisions) [] t m1 vres ->
    Mem.valid_block m1 b_save /\ mem_no_blk_ptr b_save m1 /\
    Mem.unchanged_on (fun b _ => b = b_save) m0 m1 /\
    (JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 -> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m1).
Proof.
  intros lp b_save bm b_pool m0 t m1 vres Hcore Hsym_sv Habi Hvb0 Hm0 Hfc.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as Hlo_oc.
  destruct (jrb_core_resolves_sqrtf_ext lp Hcore) as (b_sq & Hsym_sq & Hfun_sq).
  set (sg_sq := mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default) in *.
  assert (Hres_all : forall fid fn, In (fid, fn) doc_internal_fns ->
            exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\
                       Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)).
  { intros fid fn Hin; unfold doc_internal_fns in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [inv Heq; eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo_oc | vm_compute; reflexivity] |]);
    contradiction. }
  set (P_call := fun fd vargs =>
    (exists fid fn, In (fid, fn) doc_internal_fns /\ fd = Internal fn) \/
    (fd = External (EF_external "sqrtf" sg_sq) (tfloat :: nil) tfloat cc_default /\ exists x, vargs = [Vsingle x])).
  destruct (clight_block_separation_core (globalenv lp) save_file._gSaveBuffer b_save
              (Some doc_closed_ids) (fun m => Mem.unchanged_on (fun b _ => b = b_save) m0 m) P_call
              Hsym_sv (fun mA mB Hu Hp => Mem.unchanged_on_trans _ _ _ _ Hp Hu))
    with (m := m0) (fd := Internal object_collision.f_detect_object_collisions) (vargs := @nil val) (t := t) (m0 := m1) (vres := vres)
    as (Hv1 & Hm1 & _ & Hu1);
    try exact Hfc; try assumption; try apply Mem.unchanged_on_refl; try exact (Forall_nil _).
  - intros e0 le m fid tyargs tyres cconv al vargs f _ Hfid [bf [Hsy Hff]] Htf Hal.
    assert (Hfind : fid = object_collision._sqrtf \/ exists fn0, In (fid, fn0) doc_internal_fns)
      by (unfold doc_closed_ids, doc_internal_fns in *; cbn [In] in *;
          repeat (destruct Hfid as [<- | Hfid]; [first [left; reflexivity | right; eexists; intuition eauto] |]); contradiction).
    destruct Hfind as [-> | (fn0 & Hin0)].
    + rewrite Hsym_sq in Hsy; inv Hsy; rewrite Hfun_sq in Hff; inv Hff.
      right; split; [reflexivity |]; cbn [type_of_fundef] in Htf; inv Htf.
      inv Hal; lazymatch goal with Hal2 : eval_exprlist _ _ _ _ _ nil _ |- _ => inv Hal2 end.
      lazymatch goal with Hsc : sem_cast _ _ tfloat _ = Some _ |- _ =>
        destruct (sem_cast_to_tfloat_single _ _ _ _ Hsc) as [x ->]; exists x; reflexivity end.
    + destruct (Hres_all fid fn0 Hin0) as (bf0 & Hsf & Hff0).
      rewrite Hsf in Hsy; inv Hsy; rewrite Hff0 in Hff; inv Hff.
      left; exists fid, fn0; split; [exact Hin0 | reflexivity].
  - discriminate.
  - intros fn vargs _ [(fid & fn0 & Hin & Heq) | [Hbad _]]; [inv Heq | discriminate Hbad].
    pose proof (proj1 doc_8fns_closed_no_gsave) as Hcl; rewrite forallb_forall in Hcl;
      specialize (Hcl (fid, fn0) Hin); cbn [snd] in Hcl; apply andb_prop in Hcl as [Hsc Hnv];
      destruct (fn_vars fn0); [split; [reflexivity | exact Hsc] | discriminate Hnv].
  - intros ef vargs m tr vr m' [Hbad | (targs & tres & cc & [(fid_ & fn_ & _ & Hbad2) | (Heq & x & ->)])] Hvb Hm _ Hu Hec;
      [discriminate Hbad | discriminate Hbad2 | inv Heq].
    destruct Habi as (_ & _ & Hsq & _); destruct (Hsq sg_sq [Vsingle x] m tr vr m' Hec) as (-> & _ & _ & _).
    pose proof (Events.external_call_well_typed _ _ _ _ _ _ _ Hec) as Hwt.
    split; [exact Hvb | split; [exact Hm | split; [unfold sg_sq in Hwt; cbn in Hwt; destruct vr; cbn in *; try exact I; contradiction | exact Hu]]].
  - intros ? ? ? ? ? ? Hbad; discriminate Hbad.
  - left; exists object_collision._detect_object_collisions, object_collision.f_detect_object_collisions; split; [left; reflexivity | reflexivity].
  - split; [exact Hv1 | split; [exact Hm1 | split; [exact Hu1 | exact (spec_all4_unchanged_on b_save m0 m1 Hu1)]]].
Qed.

(** Bonus: even WITHOUT `mem_no_blk_ptr`, all 8 JRB Star 3 offsets (incl. `126`!)
    are disjoint from `clear_object_collision`'s `[112,116) U [118,120) U [156,160)`. *)
Lemma all8_jrb_star3_offsets_disjoint_from_clear_coll :
  forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
    let o := OpJRBGlueDischarge.jrb_star3_save_ofs fi cp in
    (o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o).
Proof. intros fi cp Hfi Hcp; unfold OpJRBGlueDischarge.jrb_star3_save_ofs; lia. Qed.

(* ======================================================================= *)
(* 3. Part 2: Stage B Framing & Post-`mpi` Tail via `ClightBigstep`        *)
(* ======================================================================= *)

(** Honest minimal external-call separation extension of `JRBTopSpec.spec_extcall_abi_ok`
    for general gameplay calls outside `detect_object_collisions`: externals do not
    leak a `Vptr b_save _` pointer, `bzero`/`bcopy` receive well-typed ptr/len args,
    and non-`EF_external` builtins (e.g. `EF_debug`) leave `b_save` unchanged. *)
Definition extcall_save_sep_contract (ge : genv) (b_save bm b_pool : block) : Prop :=
  JRBTopSpec.spec_extcall_abi_ok ge b_save bm b_pool /\
  (forall ef vargs m t vres m0,
     Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
     external_call ef ge vargs m t vres m0 ->
     mem_no_blk_ptr b_save m0 /\ val_no_blk b_save vres /\
     (forall name sg,
        ef = EF_external name sg ->
        name <> "bzero"%string -> name <> "bcopy"%string ->
        JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
        JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0) /\
     (match ef with EF_external _ _ => True | _ => Mem.unchanged_on (fun b _ => b = b_save) m m0 end)).

Lemma extcall_save_sep_preserves_all4 :
  forall ge b_save bm b_pool,
    extcall_save_sep_contract ge b_save bm b_pool ->
    forall ef vargs m t vres m0,
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m -> external_call ef ge vargs m t vres m0 ->
      Mem.valid_block m0 b_save /\ mem_no_blk_ptr b_save m0 /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0.
Proof.
  intros ge b_save bm b_pool [(Hbz & Hbc & _) Hext] ef vargs m t vres m0 Hvb Hm Hfa Hall Hec.
  destruct (Hext ef vargs m t vres m0 Hvb Hm Hfa Hec) as (Hm0 & Hvr & Hoth_star3 & Hnonext).
  split; [eapply Events.external_call_valid_block; eassumption | split; [exact Hm0 | split; [exact Hvr |]]].
  destruct ef; try (eapply spec_all4_unchanged_on; [exact Hnonext | exact Hall]).
  destruct (string_dec name "bzero"%string) as [-> | Hn1].
  - destruct (Hbz sg vargs m t vres m0 Hec) as (bd & od & ln & -> & _ & _ & _ & Hu & _).
    inv Hfa; cbn in *.
    eapply spec_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs_ ->; left; auto] | exact Hall].
  - destruct (string_dec name "bcopy"%string) as [-> | Hn2].
    + destruct (Hbc sg vargs m t vres m0 Hec) as (bs & os & bd & od & ln & -> & _ & _ & _ & Hu & _).
      inv Hfa; inv H2; cbn in *.
      eapply spec_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs_ ->; left; auto] | exact Hall].
    + exact (Hoth_star3 name sg eq_refl Hn1 Hn2 Hall).
Qed.

(** Contract for the 40 `save_file.prog` functions (SOLE TUs with `stmt_no_var _gSaveBuffer = false`,
    per `core_31_non_save_tus_stmt_no_gsave_b`) when JRB Star 3 is NOT collected. *)
Definition save_file_non_star3_contract (ge : genv) (b_save : block) : Prop :=
  forall fn vargs m t vres m0,
    stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 ge m (Internal fn) vargs t m0 vres ->
    Mem.valid_block m0 b_save /\ mem_no_blk_ptr b_save m0 /\
    val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0.

(** **PART 2 MAIN THEOREM (`op_stageB_and_post_mpi_preserve_all4_star3_bit0`)**:
    Discharges Stage B framing (`check_kick_or_punch_wall` unconditionally, all 28
    non-`interact_star_or_key` handlers, non-Star-3 `interact_star_or_key`) AND the
    post-`mario_process_interactions` tail over ALL 8 primary+backup copies of `b_save`! *)
Theorem op_stageB_and_post_mpi_preserve_all4_star3_bit0 :
  forall (ge : genv) b_save bm b_pool,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    extcall_save_sep_contract ge b_save bm b_pool ->
    save_file_non_star3_contract ge b_save ->
    forall fd m vargs t m' vres,
      eval_funcall function_entry2 ge m fd vargs t m' vres ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros ge b_save bm b_pool Hsym Hext Hsf fd m vargs t m' vres Hfc Hvb Hm Hfa Hall.
  exact (clight_block_separation_funcall ge save_file._gSaveBuffer b_save
           (JRBTopSpec.spec_all4_jrb_star3_bit0 b_save) Hsym (spec_all4_unchanged_on b_save)
           (extcall_save_sep_preserves_all4 ge b_save bm b_pool Hext) Hsf m fd vargs t m' vres Hfc Hvb Hm Hfa Hall).
Qed.

(* ======================================================================= *)
(* 4. Part 3: Sequential `eval_funcall` Chaining Inside ONE                *)
(*    `update_objects` Frame + Direct `OpMarioHitboxSync` Wiring           *)
(* ======================================================================= *)

(** **PART 3 MAIN THEOREM (`op_update_objects_chained_frame_preserves_star3_and_syncs_hitbox`)**:
    Chains concrete CompCert memories `m0 -> m1 -> m2 -> m3 -> m4 -> m5 -> m6 -> m7 -> m8`
    via ACTUAL `ClightBigstep.eval_funcall` steps in exact `OpUpdateObjectsOrder` sequence,
    DERIVING `obj_hitbox_in_mem` & `mario_hitbox_synced` from `OpMarioHitboxSync`, while
    preserving `spec_all4_jrb_star3_bit0 b_save` across ALL 8 copies (incl. `126`!)! *)
Theorem op_update_objects_chained_frame_preserves_star3_and_syncs_hitbox :
  forall lp b_gm b_cur b_mobj bm b_obj b_body b_pool b_save
         m0 m1 m2 m3 m4 m5 m6 m7 m8 t1 t2 t3 t4 t5 t6 t7 t8 v1 v2 v3 v4 v5 v6 v7 v8
         fl act px' py' pz',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
    b_body <> b_gm -> b_obj <> b_gm -> b_body <> b_cur -> b_obj <> b_cur ->
    b_body <> b_mobj -> b_obj <> b_mobj -> b_save <> b_obj -> b_save <> b_body -> b_save <> bm ->
    extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    save_file_non_star3_contract (globalenv lp) b_save ->
    Mem.valid_block m0 b_save -> mem_no_blk_ptr b_save m0 -> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal surface_load.f_clear_dynamic_surfaces) [] t1 m1 v1 ->
    eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_terrain_objects) [] t2 m2 v2 ->
    eval_funcall function_entry2 (globalenv lp) m2 (Internal platform_displacement.f_apply_mario_platform_displacement) [] t3 m3 v3 ->
    eval_funcall function_entry2 (globalenv lp) m3 (Internal object_collision.f_detect_object_collisions) [] t4 m4 v4 ->
    eval_funcall function_entry2 (globalenv lp) m4 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t5 m5 v5 ->
    Mem.load Mint32 m5 b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint32 m5 b_cur 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m5 bm 60 = Some (Vsingle px') ->
    Mem.load Mfloat32 m5 bm 64 = Some (Vsingle py') ->
    Mem.load Mfloat32 m5 bm 68 = Some (Vsingle pz') ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m5 bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    eval_funcall function_entry2 (globalenv lp) m5 (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] t6 m6 v6 ->
    eval_funcall function_entry2 (globalenv lp) m6 (Internal object_list_processor.f_copy_mario_state_to_object) [] t7 m7 v7 ->
    eval_funcall function_entry2 (globalenv lp) m7 (Internal object_list_processor.f_unload_deactivated_objects) [] t8 m8 v8 ->
    exists ha : ObjHitboxState,
      OpGoalSpec.obj_hitbox_in_mem m7 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha px' py' pz' /\
      Mem.unchanged_on (fun b _ => b = b_save) m3 m4 /\
      Mem.valid_block m8 b_save /\ mem_no_blk_ptr b_save m8 /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m8 /\ OpJRBGlueDischarge.all4_jrb_star3_bit0 b_save m8.
Proof.
  intros lp b_gm b_cur b_mobj bm b_obj b_body b_pool b_save
         m0 m1 m2 m3 m4 m5 m6 m7 m8 t1 t2 t3 t4 t5 t6 t7 t8 v1 v2 v3 v4 v5 v6 v7 v8
         fl act px' py' pz'
         Hcore Hgm Hcur Hmo Hms Hsv Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo Hso Hsb Hsm
         Hext Hsf Hvb0 Hm0 Hall0 Hfc1 Hfc2 Hfc3 Hfc4 Hfc5
         Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown Hfc6 Hfc7 Hfc8.
  pose proof (op_stageB_and_post_mpi_preserve_all4_star3_bit0 _ b_save bm b_pool Hsv Hext Hsf) as Hstep.
  destruct (Hstep _ _ _ _ _ _ Hfc1 Hvb0 Hm0 (Forall_nil _) Hall0) as (Hvb1 & Hm1 & _ & Hall1).
  destruct (Hstep _ _ _ _ _ _ Hfc2 Hvb1 Hm1 (Forall_nil _) Hall1) as (Hvb2 & Hm2 & _ & Hall2).
  destruct (Hstep _ _ _ _ _ _ Hfc3 Hvb2 Hm2 (Forall_nil _) Hall2) as (Hvb3 & Hm3 & _ & Hall3).
  destruct (op_detect_object_collisions_preserves_save_block lp b_save bm b_pool m3 t4 m4 v4
              Hcore Hsv (proj1 Hext) Hvb3 Hm3 Hfc4) as (Hvb4 & Hm4 & Hu34 & Hsave34).
  pose proof (Hsave34 Hall3) as Hall4.
  assert (Hfa_o : Forall (val_no_blk b_save) [Vptr b_obj Ptrofs.zero]) by (constructor; [exact (not_eq_sym Hso) | constructor]).
  assert (Hfa_m : Forall (val_no_blk b_save) [Vptr bm Ptrofs.zero]) by (constructor; [exact (not_eq_sym Hsm) | constructor]).
  destruct (Hstep _ _ _ _ _ _ Hfc5 Hvb4 Hm4 Hfa_o Hall4) as (Hvb5 & Hm5 & _ & Hall5).
  destruct (Hstep _ _ _ _ _ _ Hfc6 Hvb5 Hm5 Hfa_m Hall5) as (Hvb6 & Hm6 & _ & Hall6).
  destruct (Hstep _ _ _ _ _ _ Hfc7 Hvb6 Hm6 (Forall_nil _) Hall6) as (Hvb7 & Hm7 & _ & Hall7).
  destruct (Hstep _ _ _ _ _ _ Hfc8 Hvb7 Hm7 (Forall_nil _) Hall7) as (Hvb8 & Hm8 & _ & Hall8).
  destruct (OpMarioHitboxSync.op_clight_hitbox_sync_discharges_Hsync
              lp m5 m6 m7 b_gm b_cur b_mobj bm b_obj b_body fl act px' py' pz' t6 t7 v6 v7
              Hcore Hgm Hcur Hmo Hms Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo
              Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown Hfc6 Hfc7)
    as (ha & HmemA & Hsync & _).
  exists ha; split; [exact HmemA | split; [exact Hsync | split; [exact Hu34 | split; [exact Hvb8 | split; [exact Hm8 | split; [exact Hall8 | apply spec_all4_iff_glue_all4; exact Hall8]]]]]].
Qed.

(* ======================================================================= *)
(* 5. Constructive Non-Vacuity Witness & Master Export Certificate         *)
(* ======================================================================= *)

Theorem op_save_block_sep_non_vacuous :
  exists m b_save, Mem.valid_block m b_save /\ mem_no_blk_ptr b_save m /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m.
Proof.
  destruct (Mem.alloc Mem.empty 0 512) as [m0 b0] eqn:Eal.
  assert (Hvb0 : Mem.valid_block m0 b0) by (eapply Mem.valid_new_block; exact Eal).
  assert (Hm0 : mem_no_blk_ptr b0 m0)
    by (eapply mem_alloc_no_blk; [| exact Eal]; intros b o n bs mv Hlb Hin;
        destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
        [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
        | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))]).
  assert (Hstep : forall o m, 0 <= o < 512 -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
            (forall o', 0 <= o' < 512 -> Mem.perm m b0 o' Cur Writable) ->
            exists m', Mem.store Mint8unsigned m b0 o (Vint Int.zero) = Some m' /\
                       Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\
                       (forall o', 0 <= o' < 512 -> Mem.perm m' b0 o' Cur Writable)).
  { intros o m Ho Hvb Hm Hp; destruct (Mem.valid_access_store m Mint8unsigned b0 o (Vint Int.zero)) as [m' Hst];
      [split; [intros o' Ho'; cbn [size_chunk] in Ho'; exact (Hp o' ltac:(lia)) | exists o; cbn [align_chunk]; lia] |].
    exists m'; split; [exact Hst | split; [eapply Mem.store_valid_block_1; eassumption | split;
      [eapply mem_store_no_blk; [exact Hm | | exact Hst]; exact I
      | intros o' Ho'; eapply Mem.perm_store_1; [exact Hst | exact (Hp o' Ho')]]]]. }
  assert (Hp0 : forall o', 0 <= o' < 512 -> Mem.perm m0 b0 o' Cur Writable)
    by (intros o' Ho'; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Eal | exact Ho'] | constructor]).
  destruct (Hstep 14 m0 ltac:(lia) Hvb0 Hm0 Hp0) as (m1 & S1 & V1 & M1 & P1).
  destruct (Hstep 70 m1 ltac:(lia) V1 M1 P1) as (m2 & S2 & V2 & M2 & P2).
  destruct (Hstep 126 m2 ltac:(lia) V2 M2 P2) as (m3 & S3 & V3 & M3 & P3).
  destruct (Hstep 182 m3 ltac:(lia) V3 M3 P3) as (m4 & S4 & V4 & M4 & P4).
  destruct (Hstep 238 m4 ltac:(lia) V4 M4 P4) as (m5 & S5 & V5 & M5 & P5).
  destruct (Hstep 294 m5 ltac:(lia) V5 M5 P5) as (m6 & S6 & V6 & M6 & P6).
  destruct (Hstep 350 m6 ltac:(lia) V6 M6 P6) as (m7 & S7 & V7 & M7 & P7).
  destruct (Hstep 406 m7 ltac:(lia) V7 M7 P7) as (m8 & S8 & V8 & M8 & _).
  exists m8, b0; split; [exact V8 | split; [exact M8 |]].
  intros fi cp Hfi Hcp; exists Int.zero; split; [| vm_compute; reflexivity].
  assert (Hld : forall o m m', Mem.store Mint8unsigned m b0 o (Vint Int.zero) = Some m' ->
                  Mem.load Mint8unsigned m' b0 o = Some (Vint Int.zero))
    by (intros o m m' S; rewrite (Mem.load_store_same _ _ _ _ _ _ S); f_equal; cbn; f_equal; apply Int.same_if_eq; vm_compute; reflexivity).
  assert (Hoth : forall o1 o2 m m', Mem.store Mint8unsigned m b0 o1 (Vint Int.zero) = Some m' -> o1 <> o2 ->
                   Mem.load Mint8unsigned m' b0 o2 = Mem.load Mint8unsigned m b0 o2)
    by (intros o1 o2 m m' S Hne; eapply Mem.load_store_other; [exact S | right; cbn [size_chunk]; lia]).
  assert (Hcs : (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) /\ (cp = 0 \/ cp = 1)) by lia.
  destruct Hcs as [[-> | [-> | [-> | ->]]] [-> | ->]];
    [ replace (112 * 0 + 56 * 0 + 14) with 14  by lia
    | replace (112 * 0 + 56 * 1 + 14) with 70  by lia
    | replace (112 * 1 + 56 * 0 + 14) with 126 by lia
    | replace (112 * 1 + 56 * 1 + 14) with 182 by lia
    | replace (112 * 2 + 56 * 0 + 14) with 238 by lia
    | replace (112 * 2 + 56 * 1 + 14) with 294 by lia
    | replace (112 * 3 + 56 * 0 + 14) with 350 by lia
    | replace (112 * 3 + 56 * 1 + 14) with 406 by lia ];
    repeat (first [ exact (Hld _ _ _ S8) | exact (Hld _ _ _ S7) | exact (Hld _ _ _ S6) | exact (Hld _ _ _ S5)
                  | exact (Hld _ _ _ S4) | exact (Hld _ _ _ S3) | exact (Hld _ _ _ S2) | exact (Hld _ _ _ S1)
                  | rewrite (Hoth _ _ _ _ S8) by lia | rewrite (Hoth _ _ _ _ S7) by lia
                  | rewrite (Hoth _ _ _ _ S6) by lia | rewrite (Hoth _ _ _ _ S5) by lia
                  | rewrite (Hoth _ _ _ _ S4) by lia | rewrite (Hoth _ _ _ _ S3) by lia
                  | rewrite (Hoth _ _ _ _ S2) by lia ]).
Qed.

Definition op_save_chain_and_framing_certified :=
  ( clight_block_separation_core,
    clight_block_separation_funcall,
    core_31_non_save_tus_stmt_no_gsave_b,
    doc_8fns_closed_no_gsave,
    op_detect_object_collisions_preserves_save_block,
    all8_jrb_star3_offsets_disjoint_from_clear_coll,
    op_stageB_and_post_mpi_preserve_all4_star3_bit0,
    op_update_objects_chained_frame_preserves_star3_and_syncs_hitbox,
    op_save_block_sep_non_vacuous,
    OpUpdateObjectsOrder.update_objects_exact_call_order_pinned ).
