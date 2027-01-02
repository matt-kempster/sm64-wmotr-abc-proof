(* ======================================================================= *)
(*  OpTopActionClosureRawA.v -- Part A of Stub #5 (70-TU Audits & ABI)     *)
(*  0 `Admitted`, 0 custom axioms, <= 400 lines.                           *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario object_list_processor level_main_scripts.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xATraceElim OpClight0xASetterDischarge
  OpClight0xAExecMarioClose OpActPickingUpClosure
  OpTopSaveCollapse70A.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Extended Action Predicate (`R_noA_JRB_ext`: 123 + `ACT_PICKING_UP`)  *)
(* ----------------------------------------------------------------------- *)

Definition R_noA_JRB_ext (a : int) : Prop :=
  R_noA_JRB a \/ a = Int.repr c_ACT_PICKING_UP_Z.

Definition ms_action_in_R_ext (bm : block) (o_ms : ptrofs) (m : mem) : Prop :=
  exists a : int,
    Mem.loadv Mint32 m (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a) /\
    R_noA_JRB_ext a.

Lemma ms_action_in_R_to_ext :
  forall bm o_ms m, ms_action_in_R bm o_ms m -> ms_action_in_R_ext bm o_ms m.
Proof. intros bm o_ms m (a & Hld & HR); exists a; split; [exact Hld | left; exact HR]. Qed.

Lemma ms_action_in_R_ext_valid_bm :
  forall bm o_ms m, ms_action_in_R_ext bm o_ms m -> Mem.valid_block m bm.
Proof.
  intros bm o_ms m (a & Hld & _); unfold Mem.loadv in Hld; cbn in Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hp _].
  exact (Mem.perm_valid_block m bm _ Cur Readable
           (Hp (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12))) ltac:(cbn; lia))).
Qed.

Lemma R_noA_JRB_ext_nonzero :
  forall a, R_noA_JRB_ext a -> a <> Int.zero.
Proof.
  intros a [HR | ->] Heq.
  - subst a; unfold R_noA_JRB in HR; rewrite Int.unsigned_zero in HR.
    assert (Hf : mem_Z 0 R_noA_JRB_list = false) by (vm_compute; reflexivity).
    pose proof (proj2 (mem_Z_in_iff 0 R_noA_JRB_list) HR); congruence.
  - apply (f_equal Int.unsigned) in Heq; vm_compute in Heq; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive 70-TU Action-Writer & `Sbuiltin` Audits (`vm_compute`)    *)
(* ----------------------------------------------------------------------- *)

Lemma jrb_70_LO_mario :
  forall lp, jrb_linked_full_70 lp -> linkorder mario.prog lp.
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lpc & Hc & Hlo).
  exact (linkorder_trans _ _ _ (jrb_core_LO_mario lpc Hc) Hlo).
Qed.

Lemma ng37_and_lms_action_writers_classified :
  forallb tu_action_writers_classified (jrb_full_ng37 ++ [level_main_scripts.prog]) = true.
Proof. vm_compute; reflexivity. Qed.

Theorem all_70_tus_action_writers_classified :
  forallb tu_action_writers_classified (jrb_full_tus ++ [level_main_scripts.prog]) = true.
Proof.
  unfold jrb_full_tus; rewrite <- app_assoc, forallb_app.
  unfold jrb_core_tus; rewrite all_32_tus_action_writers_classified, ng37_and_lms_action_writers_classified; reflexivity.
Qed.

Fixpoint stmt_builtins_safe_bm (s : statement) : bool :=
  match s with
  | Sbuiltin _ (EF_vload _) _ _ => true
  | Sbuiltin _ (EF_vstore _) _ (Eaddrof (Evar id _) _ :: _) =>
      negb (Pos.eqb id object_list_processor._gMarioStates)
  | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_builtins_safe_bm a && stmt_builtins_safe_bm b
  | Sswitch _ ls => ls_builtins_safe_bm ls
  | Slabel _ a => stmt_builtins_safe_bm a
  | _ => true
  end
with ls_builtins_safe_bm (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_builtins_safe_bm a && ls_builtins_safe_bm r
  end.

Definition tu_builtins_safe_bm (p : Clight.program) : bool :=
  forallb (fun '(_, gd) => match gd with Gfun (Internal f) => stmt_builtins_safe_bm (fn_body f) | _ => true end)
    (prog_defs p).

Theorem all_70_tus_builtins_safe_bm :
  forallb tu_builtins_safe_bm jrb_full_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem jrb_full_70_internal_fn_classified :
  forall lp b f,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) ->
    (f = mario.f_set_mario_action \/ f = mario.f_init_mario \/
     f = mario.f_init_mario_from_save_file \/ stmt_action_writes_all_R (fn_body f) = true) /\
    stmt_builtins_safe_bm (fn_body f) = true.
Proof.
  intros lp b f H70 Hff.
  destruct (jrb_full70_fn_origin lp b f H70 Hff) as (_ & _ & _ & _ & _ & q & id & Hq & Hfin & Hdm).
  assert (Hbs : stmt_builtins_safe_bm (fn_body f) = true).
  { pose proof all_70_tus_builtins_safe_bm as Hb; rewrite forallb_forall in Hb; specialize (Hb q Hq).
    unfold tu_builtins_safe_bm in Hb; rewrite forallb_forall in Hb; exact (Hb (id, Gfun (Internal f)) Hfin). }
  split; [| exact Hbs].
  pose proof all_70_tus_action_writers_classified as Hw; rewrite forallb_forall in Hw.
  specialize (Hw q (in_or_app _ _ _ (or_introl Hq))).
  unfold tu_action_writers_classified in Hw; rewrite forallb_forall in Hw; specialize (Hw (id, Gfun (Internal f)) Hfin).
  cbn [fst snd] in Hw.
  pose proof (jrb_70_LO_mario lp H70) as [Hlo_ast _].
  assert (Huniq : forall id0 fn0, (prog_defmap mario.prog) ! id0 = Some (Gfun (Internal fn0)) ->
    (prog_defmap lp) ! id0 = Some (Gfun (Internal f)) -> f = fn0).
  { intros id0 fn0 Hm0 Hlp0; destruct (prog_defmap_linkorder _ _ _ _ Hlo_ast Hm0) as (gd' & Hlp' & Hlg).
    rewrite Hlp0 in Hlp'; inv Hlp'; inv Hlg;
      match goal with Hlf : linkorder (Internal fn0) (Internal f) |- _ => inv Hlf; reflexivity end. }
  apply Bool.orb_true_iff in Hw as [Hw | Hok]; [| right; right; right; exact Hok].
  apply Bool.orb_true_iff in Hw as [Hw | Hsf];
    [| apply Pos.eqb_eq in Hsf; subst id; right; right; left;
       exact (Huniq mario._init_mario_from_save_file mario.f_init_mario_from_save_file ltac:(vm_compute; reflexivity) Hdm)].
  apply Bool.orb_true_iff in Hw as [Hs | Hi];
    [apply Pos.eqb_eq in Hs; subst id; left;
     exact (Huniq mario._set_mario_action mario.f_set_mario_action ltac:(vm_compute; reflexivity) Hdm)
    |apply Pos.eqb_eq in Hi; subst id; right; left;
     exact (Huniq mario._init_mario mario.f_init_mario ltac:(vm_compute; reflexivity) Hdm)].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Unconditional 70-TU `Sbuiltin` & `External` Preservation of `bm@12`  *)
(* ----------------------------------------------------------------------- *)

Lemma select_switch_preserves_builtins_safe_bm :
  forall n ls, ls_builtins_safe_bm ls = true ->
    stmt_builtins_safe_bm (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  exact (select_switch_preserves_ls_forall stmt_builtins_safe_bm ls_builtins_safe_bm
           eq_refl (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) eq_refl).
Qed.

Theorem sbuiltin_safe_bm_preserves_action_load :
  forall (ge : genv) bm e le m optid ef tyargs al vargs t vres m',
    Genv.find_symbol ge object_list_processor._gMarioStates = Some bm ->
    (forall id b ty, e ! id = Some (b, ty) -> b <> bm) ->
    stmt_builtins_safe_bm (Sbuiltin optid ef tyargs al) = true ->
    eval_exprlist ge e le m al tyargs vargs ->
    external_call ef ge vargs m t vres m' ->
    forall o_ms,
      Mem.loadv Mint32 m (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) =
      Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))).
Proof.
  intros ge bm e le m optid ef tyargs al vargs t vres m' Hsym Henv Hsafe Hal Hec o_ms.
  destruct ef; cbn [stmt_builtins_safe_bm] in Hsafe; try discriminate; [inv Hec; reflexivity |].
  destruct al as [| a0 ar]; try discriminate; destruct a0; try discriminate; destruct a0; try discriminate.
  apply Bool.negb_true_iff, Pos.eqb_neq in Hsafe.
  inv Hal; match goal with Hev : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Hev; [| inv H] end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) ?loc ?ofs _, Hsc : sem_cast (Vptr ?loc ?ofs) ?ta ?tb _ = Some ?v2 |- _ =>
    assert (Hne : loc <> bm) by (inv Hlv; [exact (Henv _ _ _ ltac:(eassumption)) | eapply Genv.global_addresses_distinct; [exact Hsafe | eassumption | exact Hsym]]);
    assert (Hne_cast : forall b o, v2 = Vptr b o -> b <> bm) by
      (intros b o ->; unfold sem_cast in Hsc; destruct (classify_cast ta tb); cbn in Hsc; try discriminate;
       repeat match goal with
       | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate
       | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end; inv Hsc; exact Hne) end.
  inv Hec; match goal with Hvs : volatile_store _ _ _ _ _ _ _ _ |- _ => inv Hvs end; [reflexivity |].
  unfold Mem.loadv; cbn; symmetry; eapply Mem.load_store_other; [eassumption | left; exact (not_eq_sym (Hne_cast _ _ eq_refl))].
Qed.

Theorem extcall_abi_70_preserves_action_load :
  forall lp b_save bm b_pool o_ms bf nm sg ta tr cc vargs m t vres m',
    jrb_linked_full_70 lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_funct_ptr (globalenv lp) bf = Some (External (EF_external nm sg) ta tr cc) ->
    (nm = "bzero"%string ->
       exists bd od len, vargs = [Vptr bd od; Vint len] /\
         (bd <> bm \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned od \/
          Ptrofs.unsigned od + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (nm = "bcopy"%string ->
       exists bs os bd od len, vargs = [Vptr bs os; Vptr bd od; Vint len] /\
         (bd <> bm \/ ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned od \/
          Ptrofs.unsigned od + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (nm = "osEepromLongRead"%string ->
       exists mq addr bd od nb, vargs = [mq; Vint addr; Vptr bd od; Vint nb] /\ bd <> bm) ->
    external_call (EF_external nm sg) (globalenv lp) vargs m t vres m' ->
    forall a,
      Mem.loadv Mint32 m (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some a ->
      Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some a.
Proof.
  intros lp b_save bm b_pool o_ms bf nm sg ta tr cc vargs m t vres m' H70
         (Hbzero & Hbcopy & Hsqrt & Hsincos & Heep_rd & Heep_wr & Hother & _)
         Hff Hbz Hbc Herd Hec a Hld.
  destruct (jrb_full70_ext_fn_in_allowed lp bf nm sg ta tr cc H70 Hff) as [Hkn _].
  assert (Hunch : Mem.unchanged_on (fun b ofs => b = bm /\ ms_action_addr bm o_ms <= ofs < ms_action_addr bm o_ms + 4) m m' ->
            Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some a).
  { intro Hu; unfold Mem.loadv in *; cbn in *; eapply Mem.load_unchanged_on; [exact Hu | intros i Hi; exact (conj eq_refl Hi) | exact Hld]. }
  unfold s70_allowed_ext_names in Hkn; cbn [In] in Hkn.
  destruct Hkn as [<- | [<- | [<- | [<- | [<- | [<- | [<- | Hn64]]]]]]].
  - destruct (Hbz eq_refl) as (bd & od & ln & -> & Hd).
    destruct (Hbzero sg _ m t vres m' Hec) as (bd' & od' & ln' & E & _ & _ & _ & Hu & _); inv E.
    apply Hunch; eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs [-> Hofs] _; destruct Hd as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; left; lia | right; right; lia]].
  - destruct (Hbc eq_refl) as (bs & os & bd & od & ln & -> & Hd).
    destruct (Hbcopy sg _ m t vres m' Hec) as (bs' & os' & bd' & od' & ln' & E & _ & _ & _ & Hu & _); inv E.
    apply Hunch; eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs [-> Hofs] _; destruct Hd as [Hne | [Hlo | Hhi]]; [left; exact (not_eq_sym Hne) | right; left; lia | right; right; lia]].
  - destruct (Hsqrt sg vargs m t vres m' Hec) as (-> & _); exact Hld.
  - destruct (Hsincos "sinf"%string sg vargs m t vres m' (or_introl eq_refl) Hec) as (-> & _); exact Hld.
  - destruct (Hsincos "cosf"%string sg vargs m t vres m' (or_intror eq_refl) Hec) as (-> & _); exact Hld.
  - destruct (Herd eq_refl) as (mq & addr & bd & od & nb & -> & Hne).
    destruct (Heep_rd sg _ m t vres m' Hec) as (? & ? & ? & ? & ? & ? & E & _ & _ & [[-> _] | (? & _ & _ & _ & _ & Hu & _)]); inv E; [exact Hld |].
    apply Hunch; eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs [-> _] _; left; exact (not_eq_sym Hne)].
  - destruct (Heep_wr sg vargs m t vres m' Hec) as (? & ? & ? & ? & ? & ? & _ & _ & -> & _); exact Hld.
  - destruct (Hother nm sg vargs m t vres m' Hn64 Hec) as (_ & Hu & _).
    apply Hunch; eapply Mem.unchanged_on_implies; [exact Hu | intros b _ [-> _] _; right; left; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. 70-TU Struct Field Offsets for `execute_mario_action`                *)
(* ----------------------------------------------------------------------- *)

Local Opaque mario.prog prog_comp_env.
Theorem jrb_70_mario_action_offsets :
  forall lp, jrb_linked_full_70 lp ->
    let ce := genv_cenv (globalenv lp) in
    field_offset_of ce mario._MarioState mario._action = Some 12 /\
    field_offset_of ce mario._MarioState mario._actionState = Some 24 /\
    field_offset_of ce mario._MarioState mario._actionTimer = Some 26 /\
    field_offset_of ce mario._MarioState mario._actionArg = Some 28 /\
    field_offset_of ce mario._MarioState mario._flags = Some 4 /\
    field_offset_of ce mario._MarioState mario._marioObj = Some 136 /\
    field_offset_of ce mario._MarioState mario._marioBodyState = Some 152.
Proof.
  intros lp H70; pose proof (jrb_70_LO_mario lp H70) as LO.
  assert (Hce : forall s f ofs, check_field_ce mario_ce s f ofs None = true ->
            field_offset_of (genv_cenv (globalenv lp)) s f = Some ofs).
  { intros s f ofs Hchk; destruct (check_field_ce_decode mario_ce s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp mario.prog s co LO Hco).
    rewrite (linkorder_field_offset_agree_ge lp mario.prog f (co_members co) LO Hcomp).
    unfold mario_ce in Hfo; rewrite Hfo; reflexivity. }
  repeat split; apply Hce; vm_compute; reflexivity.
Qed.
