(* ======================================================================= *)
(* OpPhaseABuiltinSpec.v -- Phase A Prep #1: Honest Derivation of          *)
(* `JRBTopSpec.v` Clause 8 (Non-`EF_external` CompCert Builtins)           *)
(*                                                                         *)
(* Proves directly from CompCert 3.15 `Events.external_call` constructors: *)
(*   - UNCONDITIONAL Clause 8 for 7 constructors: `EF_vstore`, `EF_malloc`,*)
(*     `EF_free`, `EF_memcpy`, `EF_annot`, `EF_annot_val`, `EF_debug`.     *)
(*   - HONEST `EF_vload`: trace, `m' = m`, `unchanged_on`, `spec_mem_no_blk`*)
(*     hold unconditionally; `spec_val_no_blk b0 vres` holds for every     *)
(*     `volatile_load_nonvol` and every `volatile_load_vol` whose hardware *)
(*     `eventval` does not forge `EVptr_global id _` pointing to `b0`.     *)
(*   - HONEST `EF_builtin` / `EF_runtime`: known builtins (`lookup = Some`)*)
(*     are pure & readonly (`t = E0`, `m' = m`); unknown builtins and      *)
(*     `EF_inline_asm` delegate to CompCert's uninterpreted Parameters.    *)
(*   - 70-TU `vm_compute` AST audit over `JRBLinkFull.jrb_full_70_tus`:    *)
(*     * ONLY `EF_vload` (12) and `EF_vstore` (16) appear in `Sbuiltin`s!  *)
(*     * ZERO `Evar` references to `EF_builtin`/`EF_runtime`/`EF_inline_asm`*)
(*       declarations across all 70 TUs!                                   *)
(* 0 `Admitted`, 0 custom axioms. Does NOT touch frozen `JRBTopSpec.v`.    *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memdata
  Memory Globalenvs Builtins Ctypes Clight Events.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBTopSpec.
Local Open Scope Z_scope.

(* 1. Reusable `spec_mem_no_blk` / `spec_val_no_blk` Memory Helpers *)
Local Lemma loadbytes_1_extract : forall m b ofs n bs k,
  Mem.loadbytes m b ofs n = Some bs -> (k < List.length bs)%nat ->
  Mem.loadbytes m b (ofs + Z.of_nat k) 1 = Some [nth k bs Undef].
Proof.
  intros m b ofs n bs k Hlb Hk. pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hsp1 : Mem.loadbytes m b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bs)
    by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hsp1 ltac:(lia) ltac:(lia)) as (a & c & Ha & Hc & Eac).
  assert (Hsp2 : Mem.loadbytes m b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some c)
    by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hc).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hsp2 ltac:(lia) ltac:(lia)) as (x & y & Hx & _ & Eyc).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Ha) as La; pose proof (Mem.loadbytes_length _ _ _ _ _ Hx) as Lx.
  destruct x as [| m0 [|]]; cbn in Lx; try lia.
  replace (nth k bs Undef) with m0; [exact Hx |].
  rewrite Eac, Eyc, app_nth2 by lia; replace (k - List.length a)%nat with 0%nat by lia; reflexivity.
Qed.

Local Lemma spec_mem_no_blk_1byte : forall b0 m,
  (forall b o mv, Mem.loadbytes m b o 1 = Some [mv] ->
     match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end) ->
  spec_mem_no_blk b0 m.
Proof.
  intros b0 m H1 b ofs sz bytes mv Hlb Hin.
  destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-).
  exact (H1 b (ofs + Z.of_nat k) (nth k bytes Undef) (loadbytes_1_extract _ _ _ _ _ _ Hlb Hk)).
Qed.

Local Lemma encode_val_no_blk : forall b0 ch v mv,
  spec_val_no_blk b0 v -> In mv (encode_val ch v) ->
  match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end.
Proof.
  intros b0 ch v mv Hv Hin.
  destruct v; unfold encode_val in Hin; destruct ch; cbn in Hin;
    repeat match type of Hin with context [if Archi.ptr64 then _ else _] => destruct Archi.ptr64; cbn in Hin end;
    repeat match goal with
    | H : In _ (inj_bytes _) |- _ => apply in_map_iff in H as (? & <- & _); exact I
    | H : In _ (inj_value _ _) |- _ => apply in_map_iff in H as (? & <- & _); cbn; exact Hv
    | H : In _ (repeat Undef _) |- _ => apply repeat_spec in H; subst; exact I
    | H : _ \/ _ |- _ => destruct H as [H | H] end; subst; try exact I; cbn in *; try exact Hv; try contradiction.
Qed.

Local Lemma mem_store_preserves_spec_no_blk : forall b0 ch m b ofs v m',
  spec_val_no_blk b0 v -> Mem.store ch m b ofs v = Some m' ->
  spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m'.
Proof.
  intros b0 ch m b ofs v m' Hv Hst Hm; apply spec_mem_no_blk_1byte; intros b1 o mv Hlb.
  destruct (peq b1 b) as [-> | Hne].
  - destruct (Z_le_gt_dec ofs o) as [Hlo | Hlt].
    + destruct (Z_lt_ge_dec o (ofs + size_chunk ch)) as [Hhi | Hge].
      * pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ Hst) as Hsm.
        assert (Hk : (Z.to_nat (o - ofs) < List.length (encode_val ch v))%nat)
          by (rewrite encode_val_length; destruct ch; cbn in *; lia).
        pose proof (loadbytes_1_extract _ _ _ _ _ _ Hsm Hk) as Hsub.
        replace (ofs + Z.of_nat (Z.to_nat (o - ofs))) with o in Hsub by lia.
        rewrite Hsub in Hlb; inv Hlb; exact (encode_val_no_blk b0 ch v _ Hv (nth_In _ Undef Hk)).
      * rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b o 1) in Hlb by (right; first [left; lia | right; lia]).
        exact (Hm b o 1 [mv] mv Hlb (or_introl eq_refl)).
    + rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b o 1) in Hlb by (right; first [left; lia | right; lia]).
      exact (Hm b o 1 [mv] mv Hlb (or_introl eq_refl)).
  - rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b1 o 1) in Hlb by (left; exact Hne).
    exact (Hm b1 o 1 [mv] mv Hlb (or_introl eq_refl)).
Qed.

Local Lemma mem_storebytes_preserves_spec_no_blk : forall b0 m b ofs bs m',
  Forall (fun mv => match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end) bs ->
  Mem.storebytes m b ofs bs = Some m' -> spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m'.
Proof.
  intros b0 m b ofs bs m' Hbs Hst Hm; apply spec_mem_no_blk_1byte; intros b1 o mv Hlb.
  destruct (peq b1 b) as [-> | Hne].
  - destruct (Z_le_gt_dec ofs o) as [Hlo | Hlt].
    + destruct (Z_lt_ge_dec o (ofs + Z.of_nat (List.length bs))) as [Hhi | Hge].
      * pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hsm.
        assert (Hk : (Z.to_nat (o - ofs) < List.length bs)%nat) by lia.
        pose proof (loadbytes_1_extract _ _ _ _ _ _ Hsm Hk) as Hsub.
        replace (ofs + Z.of_nat (Z.to_nat (o - ofs))) with o in Hsub by lia.
        rewrite Hsub in Hlb; inv Hlb; rewrite Forall_forall in Hbs; exact (Hbs _ (nth_In _ Undef Hk)).
      * rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1) in Hlb; [| lia | right; right; lia].
        exact (Hm b o 1 [mv] mv Hlb (or_introl eq_refl)).
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b o 1) in Hlb; [| lia | right; left; lia].
      exact (Hm b o 1 [mv] mv Hlb (or_introl eq_refl)).
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hst b1 o 1) in Hlb; [| lia | left; exact Hne].
    exact (Hm b1 o 1 [mv] mv Hlb (or_introl eq_refl)).
Qed.

Local Lemma mem_alloc_preserves_spec_no_blk : forall b0 m lo hi m' b,
  Mem.alloc m lo hi = (m', b) -> spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m'.
Proof.
  intros b0 m lo hi m' b Ha Hm; apply spec_mem_no_blk_1byte; intros b1 o mv Hlb.
  destruct (peq b1 b) as [-> | Hne].
  - rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Ha _ _ _ _ Hlb (or_introl eq_refl)); exact I.
  - pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)) as Hp.
    pose proof (Mem.perm_alloc_4 _ _ _ _ _ Ha _ _ _ _ Hp Hne) as Hp0.
    assert (Hrp : Mem.range_perm m b1 o (o + 1) Cur Readable) by (intros x Hx; replace x with o by lia; exact Hp0).
    destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb0].
    assert (Heq : Mem.loadbytes m' b1 o 1 = Some bs)
      by (eapply Mem.loadbytes_unchanged_on; [exact (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha) | intros; exact I | exact Hlb0]).
    rewrite Hlb in Heq; inv Heq; exact (Hm b1 o 1 [mv] mv Hlb0 (or_introl eq_refl)).
Qed.

Local Lemma decode_val_no_blk_of_loadbytes : forall b0 ch m b ofs v,
  spec_mem_no_blk b0 m -> Mem.load ch m b ofs = Some v -> spec_val_no_blk b0 v.
Proof.
  intros b0 ch m b ofs v Hm Hld. apply Mem.load_loadbytes in Hld as (bs & Hlb & ->).
  assert (Hall : Forall (fun mv => match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end) bs)
    by (apply Forall_forall; intros mv Hin; exact (Hm _ _ _ _ _ Hlb Hin)).
  unfold decode_val; destruct (proj_bytes bs) as [bl|];
    [destruct ch; try exact I; unfold Val.norm_bool;
     repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I |].
  destruct ch; try exact I;
    destruct bs as [| mv rest]; try exact I;
    destruct mv as [| | v0 q n]; try exact I; inv Hall;
    cbn [proj_value];
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    try exact I; destruct v0; cbn in *; try exact I; try assumption;
    unfold Vptrofs; destruct Archi.ptr64; exact I.
Qed.

(* 2. Clause 8 Derived Directly from CompCert `Events.external_call` *)
Definition clause8_prop (ef : external_function) (ge : genv) : Prop :=
  forall vargs m t vres m',
    external_call ef ge vargs m t vres m' ->
    spec_trace_no_eeprom t /\
    (forall b0,
       Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
       Mem.unchanged_on (fun b _ => b = b0) m m' /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres).

(** **Unconditional Clause 8** for 7 of 11 non-`EF_external` constructors. *)
Theorem clause8_unconditional_7 : forall ef ge,
  (match ef with
   | EF_vstore _ | EF_malloc | EF_free | EF_memcpy _ _
   | EF_annot _ _ _ | EF_annot_val _ _ _ | EF_debug _ _ _ => True
   | _ => False end) ->
  clause8_prop ef ge.
Proof.
  intros ef ge Hkind vargs m t vres m' Hec.
  destruct ef; try contradiction; cbn [external_call] in Hec.
  - (* EF_vstore *)
    inv Hec; lazymatch goal with Hv : volatile_store _ _ _ _ _ _ _ _ |- _ => inv Hv end.
    + split; [intros ev0 [<- | []]; exact I | intros b0 _ Hm _; exact (conj (Mem.unchanged_on_refl _ _) (conj Hm I))].
    + split; [intros ev0 [] | intros b0 _ Hm Hfa].
      inversion Hfa as [| ? ? Hbne Hfa1]; inversion Hfa1 as [| ? ? Hv _]; subst; cbn in Hbne.
      split; [eapply Mem.store_unchanged_on; [eassumption | intros o _ ->; exact (Hbne eq_refl)] |].
      split; [eapply mem_store_preserves_spec_no_blk; eassumption | exact I].
  - (* EF_malloc *)
    inv Hec; split; [intros ev0 [] | intros b0 Hvb Hm _].
    assert (Hne : b <> b0) by (intro E; subst b0; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)).
    split.
    + eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | eapply Mem.store_unchanged_on; [eassumption | intros o _ E; exact (Hne E)]].
    + split; [eapply mem_store_preserves_spec_no_blk; [| exact H0 | eapply mem_alloc_preserves_spec_no_blk; eassumption]; unfold Vptrofs; destruct Archi.ptr64; exact I | exact Hne].
  - (* EF_free *)
    inv Hec.
    + split; [intros ev0 [] | intros b0 _ Hm Hfa].
      inversion Hfa as [| ? ? Hbne _]; subst; cbn in Hbne.
      split; [eapply Mem.free_unchanged_on; [eassumption | intros o _ ->; exact (Hbne eq_refl)] |].
      split; [intros bx ox sz0 bs mv Hlb Hin; exact (Hm bx ox sz0 bs mv (Mem.loadbytes_free_2 _ _ _ _ _ H0 _ _ _ _ Hlb) Hin) | exact I].
    + split; [intros ev0 [] | intros b0 _ Hm _; exact (conj (Mem.unchanged_on_refl _ _) (conj Hm I))].
  - (* EF_memcpy *)
    inv Hec; split; [intros ev0 [] | intros b0 _ Hm Hfa].
    inversion Hfa as [| ? ? Hbne _]; subst; cbn in Hbne.
    split; [eapply Mem.storebytes_unchanged_on; [eassumption | intros o _ ->; exact (Hbne eq_refl)] |].
    split; [eapply mem_storebytes_preserves_spec_no_blk; [apply Forall_forall; intros mv Hin; exact (Hm _ _ _ _ _ H5 Hin) | eassumption | exact Hm] | exact I].
  - (* EF_annot *)
    inv Hec; split; [intros ev0 [<- | []]; exact I | intros b0 _ Hm _; exact (conj (Mem.unchanged_on_refl _ _) (conj Hm I))].
  - (* EF_annot_val *)
    inv Hec; split; [intros ev0 [<- | []]; exact I | intros b0 _ Hm Hfa; inv Hfa; exact (conj (Mem.unchanged_on_refl _ _) (conj Hm H2))].
  - (* EF_debug *)
    inv Hec; split; [intros ev0 [] | intros b0 _ Hm _; exact (conj (Mem.unchanged_on_refl _ _) (conj Hm I))].
Qed.

(** **Honest `EF_vload` Lemma**: trace, `m' = m`, `unchanged_on`, `spec_mem_no_blk`
    hold unconditionally; `spec_val_no_blk b0 vres` holds for every non-volatile
    read AND every volatile read whose `eventval` does not point to `b0`. *)
Theorem clause8_vload_honest : forall chunk ge vargs m t vres m',
  external_call (EF_vload chunk) ge vargs m t vres m' ->
  spec_trace_no_eeprom t /\ m' = m /\
  (forall b0, spec_mem_no_blk b0 m ->
     Mem.unchanged_on (fun b _ => b = b0) m m' /\ spec_mem_no_blk b0 m' /\
     ((Senv.block_is_volatile ge (match vargs with Vptr b _ :: _ => b | _ => xH end) = false ->
       spec_val_no_blk b0 vres) /\
      (forall id ev ofs, t = Event_vload chunk id ofs ev :: nil ->
         (forall id2 ofs2, ev = EVptr_global id2 ofs2 -> Senv.find_symbol ge id2 <> Some b0) ->
         spec_val_no_blk b0 vres))).
Proof.
  intros chunk ge vargs m t vres m' Hec.
  inv Hec; lazymatch goal with Hv : volatile_load _ _ _ _ _ _ _ |- _ => inv Hv end.
  - split; [intros ev0 [<- | []]; exact I | split; [reflexivity |]].
    intros b0 Hm; split; [apply Mem.unchanged_on_refl | split; [exact Hm | split]].
    + intro Hnv; congruence.
    + intros id' ev' ofs' Heq Hnp; inv Heq.
      inv H2; unfold Val.load_result; destruct chunk; cbn; unfold Val.norm_bool;
        repeat match goal with |- context [if ?c then _ else _] => destruct c end; try exact I;
        intro E; subst; exact (Hnp _ _ eq_refl ltac:(eassumption)).
  - split; [intros ev0 [] | split; [reflexivity |]].
    intros b0 Hm; split; [apply Mem.unchanged_on_refl | split; [exact Hm | split]].
    + intros _; eapply decode_val_no_blk_of_loadbytes; eassumption.
    + intros id' ev' ofs' Heq _; discriminate Heq.
Qed.

(** **Honest `EF_builtin` / `EF_runtime` Lemma**: known builtins are pure and
    readonly (`t = E0`, `m' = m`). Unknown builtins and `EF_inline_asm` delegate
    to CompCert's uninterpreted `Parameter external_functions_sem` /
    `inline_assembly_sem` (`Events.v:1482,1489`). *)
Theorem clause8_known_builtin_mem_safe : forall ef name sg bf ge vargs m t vres m',
  (ef = EF_builtin name sg \/ ef = EF_runtime name sg) ->
  lookup_builtin_function name sg = Some bf ->
  external_call ef ge vargs m t vres m' ->
  t = E0 /\ spec_trace_no_eeprom t /\ m' = m /\
  (forall b0, spec_mem_no_blk b0 m ->
     Mem.unchanged_on (fun b _ => b = b0) m m' /\ spec_mem_no_blk b0 m').
Proof.
  intros ef name sg bf ge vargs m t vres m' [-> | ->] Hlk Hec;
    unfold external_call, builtin_or_external_sem in Hec; rewrite Hlk in Hec; inv Hec.
  - split; [reflexivity | split; [intros ev0 [] | split; [reflexivity | intros b0 Hm; exact (conj (Mem.unchanged_on_refl _ _) Hm)]]].
  - split; [reflexivity | split; [intros ev0 [] | split; [reflexivity | intros b0 Hm; exact (conj (Mem.unchanged_on_refl _ _) Hm)]]].
Qed.

(* 3. Exhaustive 70-TU `vm_compute` AST Audit of `Sbuiltin` & Opaque Builtins *)
Definition is_vload_or_vstore (ef : external_function) : bool :=
  match ef with EF_vload _ | EF_vstore _ => true | _ => false end.
Definition is_opaque_ef (ef : external_function) : bool :=
  match ef with EF_builtin _ _ | EF_runtime _ _ | EF_inline_asm _ _ _ => true | _ => false end.

Fixpoint stmt_sbuiltins_vls_only (s : statement) : bool :=
  match s with
  | Sbuiltin _ ef _ _ => is_vload_or_vstore ef
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_sbuiltins_vls_only a && stmt_sbuiltins_vls_only b
  | Slabel _ a => stmt_sbuiltins_vls_only a
  | Sswitch _ ls => ls_sbuiltins_vls_only ls
  | _ => true end
with ls_sbuiltins_vls_only (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_sbuiltins_vls_only a && ls_sbuiltins_vls_only r end.

Fixpoint stmt_sbuiltin_counts (s : statement) : nat * nat * nat :=
  match s with
  | Sbuiltin _ (EF_vload _) _ _ => (1%nat, 0%nat, 0%nat)
  | Sbuiltin _ (EF_vstore _) _ _ => (0%nat, 1%nat, 0%nat)
  | Sbuiltin _ _ _ _ => (0%nat, 0%nat, 1%nat)
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      let '(l1, s1, o1) := stmt_sbuiltin_counts a in
      let '(l2, s2, o2) := stmt_sbuiltin_counts b in
      ((l1 + l2)%nat, (s1 + s2)%nat, (o1 + o2)%nat)
  | Slabel _ a => stmt_sbuiltin_counts a
  | Sswitch _ ls => ls_sbuiltin_counts ls
  | _ => (0%nat, 0%nat, 0%nat) end
with ls_sbuiltin_counts (ls : labeled_statements) : nat * nat * nat :=
  match ls with
  | LSnil => (0%nat, 0%nat, 0%nat)
  | LScons _ a r =>
      let '(l1, s1, o1) := stmt_sbuiltin_counts a in
      let '(l2, s2, o2) := ls_sbuiltin_counts r in
      ((l1 + l2)%nat, (s1 + s2)%nat, (o1 + o2)%nat) end.

Definition tu_sbuiltins_vls_only (p : Clight.program) : bool :=
  forallb (fun '(_, gd) => match gd with Gfun (Internal fn) => stmt_sbuiltins_vls_only (fn_body fn) | _ => true end) (prog_defs p).
Definition tu_sbuiltin_counts (p : Clight.program) : nat * nat * nat :=
  fold_left (fun acc '(_, gd) => match gd with
    | Gfun (Internal fn) => let '(al, as_, ao) := acc in let '(l, s, o) := stmt_sbuiltin_counts (fn_body fn) in
        ((al + l)%nat, (as_ + s)%nat, (ao + o)%nat)
    | _ => acc end) (prog_defs p) (0%nat, 0%nat, 0%nat).

Fixpoint expr_no_id_set (ids : list ident) (e : expr) : bool :=
  match e with
  | Evar id _ => negb (existsb (Pos.eqb id) ids)
  | Ederef e1 _ | Eunop _ e1 _ | Ecast e1 _ | Eaddrof e1 _ | Efield e1 _ _ => expr_no_id_set ids e1
  | Ebinop _ e1 e2 _ => expr_no_id_set ids e1 && expr_no_id_set ids e2
  | _ => true end.
Fixpoint stmt_no_id_set (ids : list ident) (s : statement) : bool :=
  match s with
  | Sset _ e | Sreturn (Some e) => expr_no_id_set ids e
  | Sassign e1 e2 => expr_no_id_set ids e1 && expr_no_id_set ids e2
  | Scall _ e al => expr_no_id_set ids e && forallb (expr_no_id_set ids) al
  | Sbuiltin _ _ _ al => forallb (expr_no_id_set ids) al
  | Ssequence a b | Sloop a b => stmt_no_id_set ids a && stmt_no_id_set ids b
  | Sifthenelse e a b => expr_no_id_set ids e && stmt_no_id_set ids a && stmt_no_id_set ids b
  | Slabel _ a => stmt_no_id_set ids a
  | Sswitch e ls => expr_no_id_set ids e && ls_no_id_set ids ls
  | _ => true end
with ls_no_id_set (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_id_set ids a && ls_no_id_set ids r end.

Definition tu_no_opaque_ef_refs (p : Clight.program) : bool :=
  let opaque_ids := flat_map (fun '(id, gd) => match gd with
    | Gfun (External ef _ _ _) => if is_opaque_ef ef then [id] else [] | _ => [] end) (prog_defs p) in
  forallb (fun '(_, gd) => match gd with Gfun (Internal fn) => stmt_no_id_set opaque_ids (fn_body fn) | _ => true end) (prog_defs p).

(** **70-TU Audit Theorem 1**: Every `Sbuiltin` across ALL 70 TUs is strictly `EF_vload` or `EF_vstore`. *)
Theorem all_70_tus_builtins_safe : forallb tu_sbuiltins_vls_only jrb_full_70_tus = true.
Proof. vm_compute. reflexivity. Qed.

(** **70-TU Audit Theorem 2**: Exact `Sbuiltin` census: `(12 EF_vload, 16 EF_vstore, 0 other)`. *)
Theorem all_70_tus_sbuiltin_counts_exact :
  fold_left (fun acc p => let '(al, as_, ao) := acc in let '(l, s, o) := tu_sbuiltin_counts p in
    ((al + l)%nat, (as_ + s)%nat, (ao + o)%nat)) jrb_full_70_tus (0%nat, 0%nat, 0%nat) = (12%nat, 16%nat, 0%nat).
Proof. vm_compute. reflexivity. Qed.

(** **70-TU Audit Theorem 3**: ZERO `Evar` references to `EF_builtin`/`EF_runtime`/`EF_inline_asm` across ALL 70 TUs. *)
Theorem all_70_tus_zero_opaque_ef_refs : forallb tu_no_opaque_ef_refs jrb_full_70_tus = true.
Proof. vm_compute. reflexivity. Qed.
