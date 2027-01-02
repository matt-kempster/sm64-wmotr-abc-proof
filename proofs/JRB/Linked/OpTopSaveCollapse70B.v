(* ======================================================================= *)
(* OpTopSaveCollapse70B.v -- Part 2/3 of Stub #3 (`Remaining_3`):          *)
(*   1. Direct `JRBTopSpec.spec_extcall_abi_ok` 70-TU bridges (ZERO extra  *)
(*      external-call contracts!) for block isolation & EEPROM traces.     *)
(*   2. 70-TU Operational `ClightBigstep` Function-Pointer Isolation &     *)
(*      Call-Site Uniqueness for `{_save_file_collect_star_or_key,         *)
(*      _save_file_set_star_flags, _osEepromLongWrite}`.                   *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require save_file interaction.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec
  OpSaveChainAndFraming OpSaveFileRestA OpStar3CallGraphClosure
  OpFull70TuCallCollapse OpSaveHwAbi OpTopSaveCollapse70A.

Local Open Scope Z_scope.

Lemma spec_val_no_blk_iff : forall b0 v,
  JRBTopSpec.spec_val_no_blk b0 v <-> val_no_blk b0 v.
Proof. intros b0 []; cbn; tauto. Qed.

Lemma spec_mem_no_blk_iff : forall b0 m,
  JRBTopSpec.spec_mem_no_blk b0 m <-> mem_no_blk_ptr b0 m.
Proof. intros b0 m; split; intros H b ofs sz bs mv Hlb Hin; exact (H b ofs sz bs mv Hlb Hin). Qed.

Lemma spec_forall_val_no_blk_iff : forall b0 vs,
  Forall (JRBTopSpec.spec_val_no_blk b0) vs <-> Forall (val_no_blk b0) vs.
Proof.
  intros b0 vs; split; intro H; induction H; constructor; try exact IHForall;
    [apply spec_val_no_blk_iff | apply <- spec_val_no_blk_iff]; exact H.
Qed.

Lemma spec_eeprom_trace_app_inv :
  forall eep1 t1 t2 eep3,
    JRBTopSpec.spec_eeprom_trace eep1 (t1 ** t2) eep3 ->
    exists eep2, JRBTopSpec.spec_eeprom_trace eep1 t1 eep2 /\ JRBTopSpec.spec_eeprom_trace eep2 t2 eep3.
Proof.
  intros eep1 t1; generalize dependent eep1; induction t1 as [| ev r IH]; intros eep1 t2 eep3 Htr;
    [exists eep1; split; [constructor 1 | exact Htr] |].
  cbn in Htr; inv Htr;
    [ destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 2; assumption | exact Ht2]
    | destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 3; assumption | exact Ht2]
    | destruct (IH _ _ _ ltac:(eassumption)) as (eep2 & Ht1 & Ht2); exists eep2; split; [constructor 4; assumption | exact Ht2] ].
Qed.

Lemma spec_eeprom_trace_no_eeprom :
  forall eep t eep',
    JRBTopSpec.spec_trace_no_eeprom t -> JRBTopSpec.spec_eeprom_trace eep t eep' -> eep' = eep.
Proof.
  intros eep t eep' Hno Htr; induction Htr; [reflexivity | | |].
  - exfalso; destruct (Hno _ (or_introl eq_refl)) as [Hne _]; exact (Hne eq_refl).
  - exfalso; destruct (Hno _ (or_introl eq_refl)) as [_ Hne]; exact (Hne eq_refl).
  - exact (IHHtr (fun ev Hin => Hno ev (or_intror Hin))).
Qed.

(* ======================================================================= *)
(* 1. Direct `JRBTopSpec.spec_extcall_abi_ok` 70-TU Bridges                *)
(* ======================================================================= *)

Local Lemma s70_bzero_preserves_noblk :
  forall ge b0 vargs m t vres m',
    (forall sg vargs m t vres m',
       external_call (EF_external "bzero"%string sg) ge vargs m t vres m' ->
       exists b_dst o_dst len,
         vargs = Vptr b_dst o_dst :: Vint len :: nil /\ t = E0 /\ vres = Vundef /\
         Mem.nextblock m' = Mem.nextblock m /\
         Mem.unchanged_on (fun b ofs => b <> b_dst \/ ofs < Ptrofs.unsigned o_dst \/ Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
         (forall ofs, Ptrofs.unsigned o_dst <= ofs < Ptrofs.unsigned o_dst + Int.unsigned len -> Mem.loadbytes m' b_dst ofs 1 = Some [Byte Byte.zero])) ->
    forall sg, external_call (EF_external "bzero"%string sg) ge vargs m t vres m' ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    t = E0 /\ Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 vargs m t vres m' Hbz sg Hec Hvb Hm Hfa.
  destruct (Hbz sg vargs m t vres m' Hec) as (bd & od & ln & -> & -> & -> & Enb & Hu & Hz).
  inv Hfa; cbn in *.
  split; [reflexivity | split; [unfold Mem.valid_block in *; rewrite Enb; exact Hvb | split; [| split; [exact I | eapply Mem.unchanged_on_implies; [exact Hu | intros b1 o1 Eb1; subst b1; left; auto]]]]].
  apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
  destruct (peq b bd) as [-> | Hne];
    [destruct (Z_le_gt_dec (Ptrofs.unsigned od) o) as [Hlo | Hlo];
      [destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.unsigned ln)) as [Hhi | Hhi] |] |];
    try (eapply Hm; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
         first [left; exact Hne | right; left; lia | right; right; lia]).
  rewrite (Hz o (conj Hlo Hhi)) in Hlb'; inv Hlb'; exact I.
Qed.

Local Lemma s70_bcopy_preserves_noblk :
  forall ge b0 vargs m t vres m',
    (forall sg vargs m t vres m',
       external_call (EF_external "bcopy"%string sg) ge vargs m t vres m' ->
       exists b_src o_src b_dst o_dst len,
         vargs = Vptr b_src o_src :: Vptr b_dst o_dst :: Vint len :: nil /\ t = E0 /\ vres = Vundef /\
         Mem.nextblock m' = Mem.nextblock m /\
         Mem.unchanged_on (fun b ofs => b <> b_dst \/ ofs < Ptrofs.unsigned o_dst \/ Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
         (forall i, 0 <= i < Int.unsigned len -> Mem.loadbytes m' b_dst (Ptrofs.unsigned o_dst + i) 1 = Mem.loadbytes m b_src (Ptrofs.unsigned o_src + i) 1)) ->
    forall sg, external_call (EF_external "bcopy"%string sg) ge vargs m t vres m' ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    t = E0 /\ Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 vargs m t vres m' Hbc sg Hec Hvb Hm Hfa.
  destruct (Hbc sg vargs m t vres m' Hec) as (bs & os & bd & od & ln & -> & -> & -> & Enb & Hu & Hcp).
  inv Hfa; inv H2; cbn in *.
  split; [reflexivity | split; [unfold Mem.valid_block in *; rewrite Enb; exact Hvb | split; [| split; [exact I | eapply Mem.unchanged_on_implies; [exact Hu | intros b1 o1 Eb1; subst b1; left; auto]]]]].
  apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
  destruct (peq b bd) as [-> | Hne];
    [destruct (Z_le_gt_dec (Ptrofs.unsigned od) o) as [Hlo | Hlo];
      [destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.unsigned ln)) as [Hhi | Hhi] |] |];
    try (eapply Hm; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
         first [left; exact Hne | right; left; lia | right; right; lia]).
  pose proof (Hcp (o - Ptrofs.unsigned od) ltac:(lia)) as Hci;
    replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Hci by lia;
    rewrite Hlb' in Hci; eapply Hm; [symmetry; exact Hci | left; reflexivity].
Qed.

(** From ONLY `jrb_linked_full_70 lp` + `JRBTopSpec.spec_extcall_abi_ok` (ZERO
    extra axioms!), EVERY linked external (or non-`EF_external` `Sbuiltin`)
    preserves `Mem.valid_block`, `mem_no_blk_ptr`, and `val_no_blk` for ANY `b0`;
    and if `ef` is NOT `osEepromLongWrite` (and `b0 = b_save`), it ALSO preserves
    `spec_all4_jrb_star3_bit0 b_save` and leaves EEPROM unchanged (`eep' = eep`)! *)
Theorem spec_extcall_70_preserves_noblk_and_eep :
  forall lp b_save bm b_pool,
    jrb_linked_full_70 lp ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    forall ef vargs m t vres m',
      ((exists bf ta tr cc, Genv.find_funct_ptr (globalenv lp) bf = Some (External ef ta tr cc)) \/
       match ef with EF_external _ _ => False | _ => True end) ->
      external_call ef (globalenv lp) vargs m t vres m' ->
      (forall b0,
         Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
         Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres) /\
      ((forall sg, ef <> EF_external "osEepromLongWrite"%string sg) ->
       Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
       JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
       (forall eep eep', JRBTopSpec.spec_eeprom_trace eep t eep' -> eep' = eep) /\
       JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp b_save bm b_pool H70 (Hbz & Hbc & Hsq & Hsc & Her & Hew & Hn64 & Hbi) ef vargs m t vres m' Hsrc Hec.
  assert (Hnonext_go : (match ef with EF_external _ _ => False | _ => True end) ->
    (forall b0, Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres) /\
    ((forall sg, ef <> EF_external "osEepromLongWrite"%string sg) ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      (forall eep eep', JRBTopSpec.spec_eeprom_trace eep t eep' -> eep' = eep) /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m')).
  { intro Hnx; destruct (Hbi _ _ _ _ _ _ Hnx Hec) as [Hne Hk]; split.
    - intros b0 Hvb Hm Hfa; destruct (Hk b0 Hvb (proj2 (spec_mem_no_blk_iff _ _) Hm) (proj2 (spec_forall_val_no_blk_iff _ _) Hfa)) as (_ & Hm' & Hvr).
      split; [eapply Events.external_call_valid_block; eassumption | split; [apply spec_mem_no_blk_iff; exact Hm' | apply spec_val_no_blk_iff; exact Hvr]].
    - intros _ Hvb Hm Hfa Hall; destruct (Hk b_save Hvb (proj2 (spec_mem_no_blk_iff _ _) Hm) (proj2 (spec_forall_val_no_blk_iff _ _) Hfa)) as (Hu & _ & _).
      split; [intros eep eep' Htr; exact (spec_eeprom_trace_no_eeprom _ _ _ Hne Htr) | exact (spec_all4_unchanged_on _ _ _ Hu Hall)]. }
  destruct ef as [nm sg | | | | | | | | | | |]; try (exact (Hnonext_go I)).
  destruct Hsrc as [(bf & ta & tr & cc & Hff) | []].
  destruct (jrb_full70_ext_fn_in_allowed lp bf nm sg ta tr cc H70 Hff) as [Halw _].
  unfold s70_allowed_ext_names in Halw; cbn [In app] in Halw.
  destruct Halw as [<- | [<- | [<- | [<- | [<- | [<- | [<- | Hn64_in]]]]]]].
  - split; [intros b0 Hvb Hm Hfa; destruct (s70_bzero_preserves_noblk _ b0 _ _ _ _ _ Hbz sg Hec Hvb Hm Hfa) as (_ & Hv' & Hm' & Hvr & _); auto
           | intros _ Hvb Hm Hfa Hall; destruct (s70_bzero_preserves_noblk _ b_save _ _ _ _ _ Hbz sg Hec Hvb Hm Hfa) as (-> & _ & _ & _ & Hu);
             split; [intros eep eep' Htr; inv Htr; reflexivity | exact (spec_all4_unchanged_on _ _ _ Hu Hall)]].
  - split; [intros b0 Hvb Hm Hfa; destruct (s70_bcopy_preserves_noblk _ b0 _ _ _ _ _ Hbc sg Hec Hvb Hm Hfa) as (_ & Hv' & Hm' & Hvr & _); auto
           | intros _ Hvb Hm Hfa Hall; destruct (s70_bcopy_preserves_noblk _ b_save _ _ _ _ _ Hbc sg Hec Hvb Hm Hfa) as (-> & _ & _ & _ & Hu);
             split; [intros eep eep' Htr; inv Htr; reflexivity | exact (spec_all4_unchanged_on _ _ _ Hu Hall)]].
  - destruct (Hsq sg vargs m t vres m' Hec) as (-> & -> & [r0 ->] & _).
    split; [intros b0 Hvb Hm _; repeat split; auto | intros _ _ _ _ Hall; split; [intros eep eep' Htr; inv Htr; reflexivity | exact Hall]].
  - destruct (Hsc _ sg vargs m t vres m' (or_introl eq_refl) Hec) as (-> & -> & [r0 ->]).
    split; [intros b0 Hvb Hm _; repeat split; auto | intros _ _ _ _ Hall; split; [intros eep eep' Htr; inv Htr; reflexivity | exact Hall]].
  - destruct (Hsc _ sg vargs m t vres m' (or_intror eq_refl) Hec) as (-> & -> & [r0 ->]).
    split; [intros b0 Hvb Hm _; repeat split; auto | intros _ _ _ _ Hall; split; [intros eep eep' Htr; inv Htr; reflexivity | exact Hall]].
  - destruct (Her sg vargs m t vres m' Hec) as (mq & addr & bd & od & nb & st & -> & -> & Enb & [[-> ->] | (bs & Hlen & Hnn & _ & -> & Hu & Hdst)]).
    + split; [intros b0 Hvb Hm _; repeat split; auto | intros _ _ _ _ Hall; split; [intros eep eep' Htr; inv Htr; reflexivity | exact Hall]].
    + split.
      * intros b0 Hvb Hm _; split; [unfold Mem.valid_block in *; rewrite Enb; exact Hvb | split; [| exact I]].
        apply mem_no_blk_ptr_from_1byte; intros b o mv Hlb'.
        destruct (peq b bd) as [-> | Hne];
          [destruct (Z_le_gt_dec (Ptrofs.unsigned od) o) as [Hlo | Hlo];
            [destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.signed nb)) as [Hhi | Hhi] |] |];
          try (eapply Hm; [eapply loadbytes_1_unchanged_rev; [exact Hu | exact Enb | | exact Hlb'] | left; reflexivity];
               first [left; exact Hne | right; left; lia | right; right; lia]).
        destruct (nth_error bs (Z.to_nat (o - Ptrofs.unsigned od))) as [by0|] eqn:Enth;
          [| exfalso; exact (proj2 (nth_error_Some bs (Z.to_nat (o - Ptrofs.unsigned od))) ltac:(lia) Enth)].
        pose proof (Hdst _ _ Enth) as Hdb; replace (Ptrofs.unsigned od + Z.of_nat (Z.to_nat (o - Ptrofs.unsigned od))) with o in Hdb by lia;
          rewrite Hdb in Hlb'; inv Hlb'; exact I.
      * intros _ Hvb Hm Hfa Hall; inv Hfa; inv H2; inv H4; cbn in *.
        split; [intros eep eep' Htr; inv Htr;
                [ lazymatch goal with Ht : JRBTopSpec.spec_eeprom_trace _ nil _ |- _ => inv Ht; reflexivity end
                | lazymatch goal with H : _ <> _ /\ _ |- _ => exfalso; exact (proj1 H eq_refl) end ] |].
        eapply spec_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b1 o1 Eb1; subst b1; left; auto] | exact Hall].
  - destruct (Hew sg vargs m t vres m' Hec) as (mq & addr & bs & os & nb & st & -> & -> & -> & _).
    split; [intros b0 Hvb Hm _; repeat split; auto | intros Hne; exfalso; exact (Hne sg eq_refl)].
  - destruct (Hn64 nm sg vargs m t vres m' Hn64_in Hec) as (Hne & Hu & Hk).
    split.
    + intros b0 Hvb Hm Hfa; destruct (Hk b0 Hvb (proj2 (spec_mem_no_blk_iff _ _) Hm) (proj2 (spec_forall_val_no_blk_iff _ _) Hfa)) as (_ & Hm' & Hvr).
      split; [eapply Events.external_call_valid_block; eassumption | split; [apply spec_mem_no_blk_iff; exact Hm' | apply spec_val_no_blk_iff; exact Hvr]].
    + intros _ _ _ _ Hall; split; [intros eep eep' Htr; exact (spec_eeprom_trace_no_eeprom _ _ _ Hne Htr) |].
      eapply spec_all4_unchanged_on; [eapply Mem.unchanged_on_implies; [exact Hu | intros b1 o1 Eb1; subst b1; left; reflexivity] | exact Hall].
Qed.

(* ======================================================================= *)
(* 2. 70-TU Operational Function-Pointer Isolation & Call-Site Uniqueness  *)
(* ======================================================================= *)

Lemma s70_no_fn_escape_select_switch : forall id0 n ls,
  ls_no_fn_escape id0 ls = true ->
  stmt_no_fn_escape id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_no_fn_escape id0 l = true -> stmt_no_fn_escape id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_fn_escape id0 l = true -> ls_no_fn_escape id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_fn_escape id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc]
                             | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Lemma s70_no_ext_builtin_select_switch : forall n ls,
  ls_no_ext_builtin ls = true ->
  stmt_no_ext_builtin (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall l, ls_no_ext_builtin l = true -> stmt_no_ext_builtin (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_ext_builtin l = true -> ls_no_ext_builtin (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_ext_builtin l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc]
                             | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

(** **70-TU OPERATIONAL FUNCTION-POINTER ISOLATION** (ZERO extra extcall axioms!):
    Using ONLY `jrb_linked_full_70 lp` + `JRBTopSpec.spec_extcall_abi_ok`, NO raw
    `eval_funcall` over all 70 TUs can ever forge or leak a pointer to
    `b_collect`, `b_set_sf`, or `b_ew` (`_osEepromLongWrite`)! *)
Theorem op_full70_eval_funcall_preserves_fn_ptr_isolation :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (id0 = save_file._save_file_collect_star_or_key \/
     id0 = save_file._save_file_set_star_flags \/
     id0 = save_file._osEepromLongWrite) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hid0 Hsym.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_fn_escape id0 s = true -> stmt_no_ext_builtin s = true ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hne _ Hvb Hm He Hle.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [_ H2].
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm']; repeat split; auto.
    - intros e le m id a v Hex Hne _ Hvb Hm He Hle.
      cbn [stmt_no_fn_escape] in Hne; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| exact I]]].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ _ Hal Hff _ _ IH Hne _ Hvb Hm He Hle.
      assert (Hal_no : exprlist_no_var id0 al = true)
        by (destruct a; cbn [stmt_no_fn_escape] in Hne; try exact Hne; apply andb_prop in Hne as [_ H2]; exact H2).
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hal_no)) as (Hv' & Hm' & Hvr).
      split; [exact Hv' | split; [exact Hm' | split; [| exact I]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi.
      assert (Hnonext : match ef with EF_external _ _ => False | _ => True end) by (destruct ef; try discriminate Hbi; exact I).
      destruct (proj1 (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m' (or_intror Hnonext) Hec)
                  b0 Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hne)) as (Hv' & Hm' & Hvr).
      split; [exact Hv' | split; [exact Hm' | split; [| exact I]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2].
      destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 H2 B2 Hv1 Hm1 He Hle1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 _]; apply andb_prop in Hbi as [B1 _]; exact (IH H1 B1 Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H12 H3]; apply andb_prop in H12 as [_ H2]; apply andb_prop in Hbi as [B1 B2].
      destruct b; [exact (IH H2 B1 Hvb Hm He Hle) | exact (IH H3 B2 Hvb Hm He Hle)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hne _ Hvb Hm He Hle.
      cbn [stmt_no_fn_escape] in Hne; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 _]; apply andb_prop in Hbi as [B1 _].
      destruct (IH H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; inv Hstop; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2].
      destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 B2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2).
      repeat split; try assumption; inv Hstop; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2].
      destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 B2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _).
      apply IH3; [cbn [stmt_no_fn_escape]; rewrite H1, H2; reflexivity | cbn [stmt_no_ext_builtin]; rewrite B1, B2; reflexivity | exact Hv2 | exact Hm2 | exact He | exact Hle2].
    - intros e le m a t v n sl le' m' out _ _ _ IH Hne Hbi Hvb Hm He Hle.
      cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [_ Hsl].
      destruct (IH (s70_no_fn_escape_select_switch _ n sl Hsl) (s70_no_ext_builtin_select_switch n sl Hbi) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1).
      repeat split; try assumption; destruct out; cbn; exact Ho1.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr [bf Hff] Hvb Hm Hfa.
      pose proof (jrb_full70_star3_fn_origin_and_no_escape lp bf f H70 Hff) as (Hne_s & Hne_c & _).
      pose proof (jrb_full70_fn_ast_guards lp bf f H70 Hff) as (Hbi & Hne_e & _).
      assert (Hne : stmt_no_fn_escape id0 (fn_body f) = true) by (destruct Hid0 as [-> | [-> | ->]]; assumption).
      inv Hfe; lazymatch goal with
      | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
        Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm
                    (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Hne Hbi Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0)
          by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE);
              cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        split; [exact Hv3 | split; [exact Hm3 |]];
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ] end.
    - intros m ef targs tres cc vargs t vres m' Hec [bf Hff] Hvb Hm Hfa.
      exact (proj1 (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m'
                      (or_introl (ex_intro _ bf (ex_intro _ targs (ex_intro _ tres (ex_intro _ cc Hff))))) Hec) b0 Hvb Hm Hfa). }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.

Theorem op_full70_scall_star3_caller_unique :
  forall lp id0 b0 b_caller caller e le m optid a al vf,
    jrb_linked_full_70 lp ->
    (id0 = save_file._save_file_collect_star_or_key \/ id0 = save_file._save_file_set_star_flags) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.find_funct_ptr (globalenv lp) b_caller = Some (Internal caller) ->
    (stmt_calls_id id0 (Scall optid a al) = true -> stmt_calls_id id0 (fn_body caller) = true) ->
    stmt_no_fn_escape id0 (Scall optid a al) = true ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    eval_expr (globalenv lp) e le m a vf ->
    vf = Vptr b0 Ptrofs.zero ->
    (id0 = save_file._save_file_collect_star_or_key -> caller = interaction.f_interact_star_or_key) /\
    (id0 = save_file._save_file_set_star_flags -> caller = save_file.f_save_file_collect_star_or_key).
Proof.
  intros lp id0 b0 b_caller caller e le m optid a al vf H70 Hid0 Hsym Hff_c Hsub Hne He Hle Hm Hev ->.
  destruct (jrb_full70_star3_fn_origin_and_no_escape lp b_caller caller H70 Hff_c) as (_ & _ & Hu_ssf & Hu_col).
  destruct a;
    try (cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [Ha _];
         exfalso; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hev Ha eq_refl)).
  inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    try (exfalso; exact (He _ _ _ ltac:(eassumption) eq_refl));
    try (lazymatch goal with Hld : Mem.loadv _ _ _ = _ |- _ =>
           exfalso; unfold Mem.loadv in Hld; exact (osr_mem_load_no_blk b0 _ m _ _ (Vptr b0 Ptrofs.zero) Hm Hld eq_refl) end);
    try (lazymatch goal with Hlb : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hlb; discriminate end);
    lazymatch goal with Hs : Genv.find_symbol ?ge ?fid = Some b0 |- _ =>
      assert (Hfid : fid = id0) by (destruct (peq fid id0) as [-> | Hneq]; [reflexivity | exfalso; exact (Genv.global_addresses_distinct ge Hneq Hs Hsym eq_refl)]);
      subst fid; assert (Hcall_in : stmt_calls_id id0 (fn_body caller) = true) by (apply Hsub; cbn [stmt_calls_id]; apply Pos.eqb_refl);
      split; intros ->; [exact (Hu_col Hcall_in) | exact (Hu_ssf Hcall_in)] end.
Qed.
