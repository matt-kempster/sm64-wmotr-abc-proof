(* ======================================================================= *)
(*  OpClight0xAEvalExprSound.v                                             *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Audit Fix — CompCert `ClightBigstep.eval_expr`      *)
(*  Soundness for `JRBActionClosure` + Exact `ppc-eabi` Struct Layout      *)
(*  Verification + Honest Audit of `AbsEvalContract` & `JRBActionClosure`: *)
(*                                                                         *)
(*    1. **Exact `ppc-eabi` Struct Layout (`jrb_linked_core lp`)**:        *)
(*       Verified via `vm_compute` on `mario.prog` and transported into    *)
(*       `globalenv lp` via `JRBLinkCore.linkorder_*`:                     *)
(*         - `MarioState` (200): `_input@2:tushort`, `_flags@4:tuint`,     *)
(*           `_action@12:tuint`, `_prevAction@16:tuint`, `_floor@104`,     *)
(*           `_area@144`, `_controller@156`, `_quicksandDepth@192:tfloat`. *)
(*         - `Controller` (28): `_buttonDown@16:tushort`,                  *)
(*           `_buttonPressed@18:tushort`.                                  *)
(*         - `Surface` (48): `_type@0:tshort`.                             *)
(*         - `Area`: `_terrainType@2:tushort`.                             *)
(*         - `Object`: `_rawData@136`, `_behavior@524`.                    *)
(*       **Real bug flagged**: `JRBActionClosure.v:383`                    *)
(*       (`exec_no_wing_or_vanish_cap_takes_else`) asks for `_flags` at    *)
(*       offset `16`, which is actually `_prevAction` (`_flags` is `4`!).  *)
(*                                                                         *)
(*    2. **Honest Audit of ALL 121 Handlers & `AbsEvalContract`**:         *)
(*       - **272 / 272** constant action-setter args are `Econst_int _ _`. *)
(*       - **6 / 6** dynamic action-setter args are 2-element `AV_ConstSet`*)
(*         of `R_noA_closed_Z` values.                                     *)
(*       - **69 / 69** pruned `Sifthenelse` conditions have type `tint`    *)
(*         (including **4** float comparisons `Ogt`/`Oge`).                *)
(*       - **7 / 7** dead `Sswitch` cases are `AIR_STEP_HIT_LAVA_WALL (6)` *)
(*         on `AV_Call _perform_air_step`.                                 *)
(*       - **Real bug proved**: `AbsEvalContract.aec_int_cond` in          *)
(*         `OpClight0xAAbsInterpSound.v` is **FALSE** as quantified over   *)
(*         all `expr` (`aec_int_cond_false_for_float`), AND 2 non-pruned   *)
(*         `Sifthenelse` conditions in `jrb_121_handlers` are not in       *)
(*         `{tint, tushort, tuint}` (`act_reading_automatic_dialog`:       *)
(*         `tschar`; `act_throwing`: `tptr _Object`).                      *)
(*                                                                         *)
(*    3. **Genuine CompCert `eval_expr` Soundness Proofs**:                *)
(*       - `eval_expr_const_full_sound_int32` (covers all 272/272 const    *)
(*         action-setter args in `jrb_121_handlers`).                      *)
(*       - `eval_expr_ptr_field_load_sound` (real `Mem.loadv` at verified  *)
(*         `ppc-eabi` offsets in `globalenv lp`).                          *)
(*       - `eval_expr_quicksand_field_cmp_false` (real IEEE-754            *)
(*         `Float32.cmp` for `m->quicksandDepth > f` / `>= f` with         *)
(*         `0.0f` and `is_positive_f32 f = true`).                         *)
(*       - `eval_expr_switch_dead_sound` (discharges dead `Sswitch` labels *)
(*         from `JRB0xAAbsState` + explicit `Hno_air` hypothesis).         *)
(*                                                                         *)
(*    4. **Scoped Contract & Direct Composition**:                         *)
(*       - `AbsEvalContractScoped` repairs `aec_int_cond` to pruned conds. *)
(*       - `check_stmt_exec_setter_sound_scoped` composes directly with    *)
(*         `OpClight0xAAbsInterpSound.all_121_handlers_verified_for_bigstep`.*)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps Floats.
From compcert.common Require Import AST Values Events Memory Globalenvs Errors Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From Flocq.IEEE754 Require Import Binary Bits.

From SM64.Generated Require mario mario_actions_airborne interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAAbsInterpSound.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `ppc-eabi` Struct Layout Verification on `mario.prog` & Link   *)
(* ----------------------------------------------------------------------- *)

Definition field_offset_of (ce : composite_env) (sid fld : ident) : option Z :=
  match ce ! sid with
  | Some co => match field_offset ce fld (co_members co) with
               | OK (ofs, Full) => Some ofs
               | _ => None
               end
  | None => None
  end.

Definition field_type_of (ce : composite_env) (sid fld : ident) : option type :=
  match ce ! sid with
  | Some co => match field_type fld (co_members co) with
               | OK ty => Some ty
               | _ => None
               end
  | None => None
  end.

Definition mario_ce : composite_env := prog_comp_env mario.prog.
Local Opaque mario.prog prog_comp_env.

Definition check_field_ce (ce : composite_env) (sid fld : ident) (ofs : Z) (oty : option type) : bool :=
  match ce ! sid with
  | Some co =>
      complete_members ce (co_members co) &&
      match field_offset ce fld (co_members co) with
      | OK (o, Full) => Z.eqb o ofs
      | _ => false
      end &&
      match oty with
      | None => true
      | Some ty =>
          match field_type fld (co_members co) with
          | OK t => type_eq t ty
          | _ => false
          end
      end
  | None => false
  end.

Definition check_field (sid fld : ident) (ofs : Z) (ty : type) : bool :=
  check_field_ce mario_ce sid fld ofs (Some ty).

Definition check_field_ofs (sid fld : ident) (ofs : Z) : bool :=
  check_field_ce mario_ce sid fld ofs None.

Definition check_sizeof_ce (ce : composite_env) (sid : ident) (sz : Z) : bool :=
  match ce ! sid with
  | Some _ =>
      complete_type ce (Tstruct sid noattr) &&
      Z.eqb (sizeof ce (Tstruct sid noattr)) sz
  | None => false
  end.

Definition check_sizeof (sid : ident) (sz : Z) : bool :=
  check_sizeof_ce mario_ce sid sz.

Lemma check_field_ce_decode :
  forall (ce : composite_env) sid fld ofs oty,
    check_field_ce ce sid fld ofs oty = true ->
    exists co,
      ce ! sid = Some co /\
      complete_members ce (co_members co) = true /\
      field_offset ce fld (co_members co) = OK (ofs, Full).
Proof.
  intros ce sid fld ofs oty H.
  unfold check_field_ce in H.
  destruct (ce ! sid) as [co |] eqn:Hco; [| discriminate].
  apply Bool.andb_true_iff in H as [H1 _].
  apply Bool.andb_true_iff in H1 as [Hcomp Hofs].
  exists co; repeat split; try assumption.
  destruct (field_offset ce fld (co_members co)) as [[o bf] |]; try discriminate.
  destruct bf; try discriminate.
  apply Z.eqb_eq in Hofs; subst o; reflexivity.
Qed.

Lemma check_sizeof_ce_decode :
  forall (ce : composite_env) sid sz,
    check_sizeof_ce ce sid sz = true ->
    complete_type ce (Tstruct sid noattr) = true /\
    sizeof ce (Tstruct sid noattr) = sz.
Proof.
  intros ce sid sz H.
  unfold check_sizeof_ce in H.
  destruct (ce ! sid) as [co |]; [| discriminate].
  apply Bool.andb_true_iff in H as [Hcomp Hsz].
  split; [exact Hcomp | apply Z.eqb_eq; exact Hsz].
Qed.

Lemma mario_field_ok_in_linked :
  forall lp sid fld ofs oty,
    jrb_linked_core lp ->
    check_field_ce mario_ce sid fld ofs oty = true ->
    exists co,
      (genv_cenv (globalenv lp)) ! sid = Some co /\
      field_offset (genv_cenv (globalenv lp)) fld (co_members co) = OK (ofs, Full).
Proof.
  intros lp sid fld ofs oty Hlink Hchk.
  assert (LO : linkorder mario.prog lp) by exact (link_chain_linkorder_base _ _ _ Hlink).
  destruct (check_field_ce_decode mario_ce sid fld ofs oty Hchk) as (co & Hco & Hcomp & Hofs).
  exists co; split.
  - exact (linkorder_genv_cenv_extends lp mario.prog sid co LO Hco).
  - transitivity (field_offset (prog_comp_env mario.prog) fld (co_members co)).
    + exact (linkorder_field_offset_agree_ge lp mario.prog fld (co_members co) LO Hcomp).
    + exact Hofs.
Qed.

Lemma mario_sizeof_in_linked :
  forall lp sid sz,
    jrb_linked_core lp ->
    check_sizeof sid sz = true ->
    sizeof (genv_cenv (globalenv lp)) (Tstruct sid noattr) = sz.
Proof.
  intros lp sid sz Hlink Hchk.
  assert (LO : linkorder mario.prog lp) by exact (link_chain_linkorder_base _ _ _ Hlink).
  destruct (check_sizeof_ce_decode mario_ce sid sz Hchk) as [Hcomp Hsz].
  transitivity (sizeof (prog_comp_env mario.prog) (Tstruct sid noattr)).
  - exact (linkorder_sizeof_agree lp mario.prog (Tstruct sid noattr) LO Hcomp).
  - exact Hsz.
Qed.

Definition mario_layouts_check : bool :=
  check_sizeof mario._MarioState 200 &&
  check_sizeof mario._Controller 28 &&
  check_sizeof mario._Surface 48 &&
  check_field mario._MarioState mario._input 2 tushort &&
  check_field mario._MarioState mario._flags 4 tuint &&
  check_field mario._MarioState mario._action 12 tuint &&
  check_field mario._MarioState mario._prevAction 16 tuint &&
  check_field mario._MarioState mario._quicksandDepth 192 tfloat &&
  check_field mario._MarioState mario._floor 104 (tptr (Tstruct mario._Surface noattr)) &&
  check_field mario._MarioState mario._area 144 (tptr (Tstruct mario._Area noattr)) &&
  check_field mario._MarioState mario._controller 156 (tptr (Tstruct mario._Controller noattr)) &&
  check_field mario._Controller mario._buttonDown 16 tushort &&
  check_field mario._Controller mario._buttonPressed 18 tushort &&
  check_field mario._Surface mario._type 0 tshort &&
  check_field mario._Area mario._terrainType 2 tushort &&
  check_field_ofs mario._Object interaction._rawData 136 &&
  check_field mario._Object interaction._behavior 524 (tptr tuint).

Lemma mario_layouts_check_true : mario_layouts_check = true.
Proof. vm_compute; reflexivity. Qed.

(** All struct sizes, field offsets, and field types used by `JRBActionClosure`
    verified in one `vm_compute` on `mario.prog` and transported into `globalenv lp`. *)
Theorem jrb_linked_core_mario_layouts_exact :
  forall lp,
    jrb_linked_core lp ->
    let ge := globalenv lp in
    sizeof (genv_cenv ge) (Tstruct mario._MarioState noattr) = 200 /\
    sizeof (genv_cenv ge) (Tstruct mario._Controller noattr) = 28 /\
    sizeof (genv_cenv ge) (Tstruct mario._Surface noattr) = 48 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._prevAction = Some 16 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._quicksandDepth = Some 192 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._floor = Some 104 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._area = Some 144 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._controller = Some 156 /\
    field_offset_of (genv_cenv ge) mario._Controller mario._buttonDown = Some 16 /\
    field_offset_of (genv_cenv ge) mario._Controller mario._buttonPressed = Some 18 /\
    field_offset_of (genv_cenv ge) mario._Surface mario._type = Some 0 /\
    field_offset_of (genv_cenv ge) mario._Area mario._terrainType = Some 2 /\
    field_offset_of (genv_cenv ge) mario._Object interaction._rawData = Some 136 /\
    field_offset_of (genv_cenv ge) mario._Object interaction._behavior = Some 524.
Proof.
  intros lp Hlink ge. unfold ge.
  pose proof mario_layouts_check_true as Hall.
  unfold mario_layouts_check in Hall.
  Ltac peel H := apply Bool.andb_true_iff in H; destruct H as [H ?].
  do 16 (peel Hall).
  Ltac solve_f Hlink :=
    match goal with
    | H : check_field ?s ?f ?o ?t = true |- field_offset_of _ ?s ?f = Some ?o =>
        destruct (mario_field_ok_in_linked _ s f o (Some t) Hlink H) as (? & Hc & Ho);
        unfold field_offset_of; rewrite Hc, Ho; reflexivity
    | H : check_field_ofs ?s ?f ?o = true |- field_offset_of _ ?s ?f = Some ?o =>
        destruct (mario_field_ok_in_linked _ s f o None Hlink H) as (? & Hc & Ho);
        unfold field_offset_of; rewrite Hc, Ho; reflexivity
    end.
  split; [ exact (mario_sizeof_in_linked lp mario._MarioState 200 Hlink ltac:(assumption)) |].
  split; [ exact (mario_sizeof_in_linked lp mario._Controller 28  Hlink ltac:(assumption)) |].
  split; [ exact (mario_sizeof_in_linked lp mario._Surface    48  Hlink ltac:(assumption)) |].
  repeat (split; [solve_f Hlink |]); solve_f Hlink.
Qed.

(** **Real bug caught in `JRBActionClosure.v:383`**:
    `exec_no_wing_or_vanish_cap_takes_else` expects `MarioState._flags` at
    offset `16`, which is actually `MarioState._prevAction`; `_flags` is at `4`. *)
Theorem mario_flags_offset_is_4_not_16 :
  field_offset_of mario_ce mario._MarioState mario._flags = Some 4 /\
  field_offset_of mario_ce mario._MarioState mario._prevAction = Some 16 /\
  field_offset_of mario_ce mario._MarioState mario._flags <> Some 16.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  intro Heq; vm_compute in Heq; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Honest AST Audit of `jrb_121_handlers` & `AbsEvalContract` Bug       *)
(* ----------------------------------------------------------------------- *)

Definition is_strict_cond_ty (ty : type) : bool :=
  match ty with
  | Tint I32 Signed {| attr_volatile := false; attr_alignas := None |} => true
  | Tint I16 Unsigned {| attr_volatile := false; attr_alignas := None |} => true
  | Tint I32 Unsigned {| attr_volatile := false; attr_alignas := None |} => true
  | _ => false
  end.

Definition is_tint_ty (ty : type) : bool :=
  match ty with
  | Tint I32 Signed {| attr_volatile := false; attr_alignas := None |} => true
  | _ => false
  end.

Fixpoint audit_stmt_all (te : tenv) (s : statement)
  : tenv * list type * list (Z * abs_val) * list abs_val :=
  match s with
  | Sset id e => (PTree.set id (abs_eval te e) te, [], [], [])
  | Scall opt_ret (Evar fid _) args =>
      let dargs :=
        if is_action_setter fid then
          match args with
          | _ :: act_arg :: _ =>
              match eval_const_full act_arg with
              | Some _ => []
              | None => [abs_eval te act_arg]
              end
          | _ => []
          end
        else [] in
      let te' :=
        match opt_ret with
        | Some id =>
            if is_segmented_to_virtual fid then
              match args with
              | Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
              | Eaddrof (Evar b _) _ :: _ => PTree.set id (AV_CallArg fid b) te
              | _ :: Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
              | _ => PTree.set id (AV_Call fid) te
              end
            else PTree.set id (AV_Call fid) te
        | None => te
        end in
      (te', [], [], dargs)
  | Ssequence a b =>
      let '(te1, p1, sw1, da1) := audit_stmt_all te a in
      let '(te2, p2, sw2, da2) := audit_stmt_all te1 b in
      (te2, p1 ++ p2, sw1 ++ sw2, da1 ++ da2)
  | Sifthenelse cond s1 s2 =>
      let cv := abs_eval te cond in
      if av_always_false cv then
        let '(te2, p2, sw2, da2) := audit_stmt_all te s2 in
        (te2, typeof cond :: p2, sw2, da2)
      else if av_always_true cv then
        let '(te1, p1, sw1, da1) := audit_stmt_all te s1 in
        (te1, typeof cond :: p1, sw1, da1)
      else
        let '(te1, p1, sw1, da1) := audit_stmt_all te s1 in
        let '(te2, p2, sw2, da2) := audit_stmt_all te s2 in
        (join_tenv te1 te2, p1 ++ p2, sw1 ++ sw2, da1 ++ da2)
  | Sswitch e ls =>
      let '(p, sw, da) := audit_ls_all te (abs_eval te e) ls in
      (te, p, sw, da)
  | Slabel _ s1 => audit_stmt_all te s1
  | _ => (te, [], [], [])
  end
with audit_ls_all (te : tenv) (sw_val : abs_val) (ls : labeled_statements)
  : list type * list (Z * abs_val) * list abs_val :=
  match ls with
  | LSnil => ([], [], [])
  | LScons (Some k) s rest =>
      let dead :=
        match sw_val with
        | AV_MarioFld f =>
            (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
            (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
        | AV_FloorFld f => Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
        | AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step &&
            (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
        | _ => false
        end in
      let '(pr, swr, dar) := audit_ls_all te sw_val rest in
      if dead then (pr, (k, sw_val) :: swr, dar)
      else
        let '(_, p1, sw1, da1) := audit_stmt_all te s in
        (p1 ++ pr, sw1 ++ swr, da1 ++ dar)
  | LScons None s rest =>
      let '(_, p1, sw1, da1) := audit_stmt_all te s in
      let '(pr, swr, dar) := audit_ls_all te sw_val rest in
      (p1 ++ pr, sw1 ++ swr, da1 ++ dar)
  end.

Fixpoint collect_const_args (s : statement) : list expr :=
  match s with
  | Scall _ (Evar fid _) (_ :: act_arg :: _) =>
      if is_action_setter fid then
        match eval_const_full act_arg with Some _ => [act_arg] | None => [] end
      else []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      collect_const_args a ++ collect_const_args b
  | Sswitch _ ls => collect_const_args_ls ls
  | Slabel _ a => collect_const_args a
  | _ => []
  end
with collect_const_args_ls (ls : labeled_statements) : list expr :=
  match ls with
  | LSnil => []
  | LScons _ a r => collect_const_args a ++ collect_const_args_ls r
  end.

Fixpoint count_non_strict_ifs (s : statement) : nat :=
  match s with
  | Ssequence a b | Sloop a b => (count_non_strict_ifs a + count_non_strict_ifs b)%nat
  | Sifthenelse e a b =>
      ((if is_strict_cond_ty (typeof e) then 0 else 1) +
       count_non_strict_ifs a + count_non_strict_ifs b)%nat
  | Sswitch _ ls => count_non_strict_ifs_ls ls
  | Slabel _ a => count_non_strict_ifs a
  | _ => 0%nat
  end
with count_non_strict_ifs_ls (ls : labeled_statements) : nat :=
  match ls with
  | LSnil => 0%nat
  | LScons _ a r => (count_non_strict_ifs a + count_non_strict_ifs_ls r)%nat
  end.

Definition audit_121_summary : bool :=
  let cargs := flat_map (fun nf => collect_const_args (fn_body (snd nf))) jrb_121_handlers in
  let res := map (fun nf => audit_stmt_all (PTree.empty abs_val) (fn_body (snd nf))) jrb_121_handlers in
  let ptys := flat_map (fun '(_, p, _, _) => p) res in
  let dsw := flat_map (fun '(_, _, sw, _) => sw) res in
  let dargs := flat_map (fun '(_, _, _, da) => da) res in
  let ns := fold_right (fun nf acc => (count_non_strict_ifs (fn_body (snd nf)) + acc)%nat) 0%nat jrb_121_handlers in
  Nat.eqb (length cargs) 272 &&
  forallb (fun e => match e with Econst_int _ _ => true | _ => false end) cargs &&
  Nat.eqb (length ptys) 69 &&
  forallb is_tint_ty ptys &&
  Nat.eqb (length dsw) 7 &&
  forallb (fun '(k, av) =>
    Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z &&
    match av with AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step | _ => false end) dsw &&
  Nat.eqb (length dargs) 6 &&
  forallb (fun av => match av with AV_ConstSet zs => forallb is_R_noA_closed_Z zs | _ => false end) dargs &&
  Nat.eqb ns 2.

Theorem all_121_handlers_expr_audit_exact : audit_121_summary = true.
Proof. vm_compute; reflexivity. Qed.

(** **Honest disproof of `OpClight0xAAbsInterpSound.AbsEvalContract.aec_int_cond`**:
    The field quantifies over ALL `cond : expr`, which is FALSE for float
    expressions like `Econst_single Float32.zero tfloat`. *)
Theorem aec_int_cond_false_for_float :
  ~ (forall cond : expr, typeof cond = tint \/ typeof cond = tushort \/ typeof cond = tuint).
Proof.
  intro Hall.
  specialize (Hall (Econst_single Float32.zero tfloat)).
  cbn in Hall; intuition discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. CompCert `ClightBigstep.eval_expr` Soundness Proofs                  *)
(* ----------------------------------------------------------------------- *)

Fixpoint const_expr_int32 (e : expr) : bool :=
  match e with
  | Econst_int _ (Tint I32 _ _) => true
  | Ecast e1 (Tint I32 _ _) => const_expr_int32 e1
  | _ => false
  end.

Lemma const_expr_int32_typeof :
  forall e, const_expr_int32 e = true ->
    exists s a, typeof e = Tint I32 s a.
Proof.
  intros e H; destruct e; cbn in H; try discriminate.
  - destruct t; try discriminate; destruct i0; try discriminate; exists s, a; reflexivity.
  - destruct t; try discriminate; destruct i; try discriminate; exists s, a; reflexivity.
Qed.

Theorem eval_expr_const_full_sound_int32 :
  forall ge e le m arg z v,
    const_expr_int32 arg = true ->
    eval_expr ge e le m arg v ->
    eval_const_full arg = Some z ->
    v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z.
Proof.
  intros ge e le m arg.
  induction arg; intros z v Hc Hev Hef; cbn in Hc; try discriminate.
  - destruct t; try discriminate; destruct i0; try discriminate.
    inv Hev; [| inv H].
    cbn in Hef; inv Hef.
    rewrite Int.repr_unsigned; split; reflexivity.
  - destruct t; try discriminate; destruct i; try discriminate.
    inv Hev; [| inv H].
    cbn in Hef.
    destruct (IHarg z v1 Hc H1 Hef) as [-> Hu].
    destruct (const_expr_int32_typeof arg Hc) as (sa & aa & Hty).
    match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      rewrite Hty in Hsc; unfold Cop.sem_cast in Hsc; cbn in Hsc; inv Hsc; split; auto
    end.
Qed.

Theorem eval_expr_ptr_field_load_sound :
  forall ge e le m p_id sid fld fty chunk ofs b_p o_p co v,
    le ! p_id = Some (Vptr b_p o_p) ->
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fld (co_members co) = OK (ofs, Full) ->
    access_mode fty = By_value chunk ->
    Mem.loadv chunk m (Vptr b_p (Ptrofs.add o_p (Ptrofs.repr ofs))) = Some v ->
    forall v_out,
      eval_expr ge e le m
        (Efield (Ederef (Etempvar p_id (tptr (Tstruct sid noattr)))
                        (Tstruct sid noattr)) fld fty) v_out ->
      v_out = v.
Proof.
  intros ge e le m p_id sid fld fty chunk ofs b_p o_p co v Hp Hco Hofs Ham Hload v_out Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv end.
  - (* eval_Efield_struct *)
    match goal with Hptr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hptr end.
    match goal with Hlvp : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlvp end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Ht; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end]
    end.
    cbn in *.
    match goal with H : le ! p_id = Some _ |- _ => rewrite Hp in H; inv H end.
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd; try (cbn in *; discriminate) end;
      match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end;
      rewrite Hco in *;
      repeat match goal with Hceq : Some _ = Some _ |- _ => inv Hceq end;
      rewrite Hofs in *;
      repeat match goal with Heq : OK _ = OK _ |- _ => inv Heq end;
      match goal with Hd : deref_loc _ _ _ _ Full _ |- _ =>
        inv Hd; cbn in *; congruence
      end.
  - (* eval_Efield_union: impossible since Ederef has type Tstruct *)
    match goal with Hptr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hptr end.
    cbn in *; discriminate.
Qed.

(** IEEE-754 CompCert proof that `0.0f > f` and `0.0f >= f` are both `false`
    whenever `is_positive_f32 f = true` (covering all 4 pruned `quicksandDepth`
    float comparisons in `jrb_121_handlers`). *)
Lemma is_positive_f32_gt_zero :
  forall f : float32,
    is_positive_f32 f = true ->
    Float32.cmp Cgt Float32.zero f = false /\
    Float32.cmp Cge Float32.zero f = false.
Proof.
  intros f Hpos.
  unfold is_positive_f32 in Hpos.
  apply Bool.andb_true_iff in Hpos as [Hlo Hhi].
  apply Z.ltb_lt in Hlo. apply Z.ltb_lt in Hhi.
  assert (Hbits : bits_of_b32 f = Int.unsigned (Float32.to_bits f)).
  { Local Transparent Float32.to_bits.
    unfold Float32.to_bits; rewrite Int.unsigned_repr; [reflexivity |].
    assert (Hr := bits_of_binary_float_range 23 8 ltac:(lia) ltac:(lia) f).
    unfold Int.max_unsigned, bits_of_b32; cbn in Hr |- *; change (2 ^ (23 + 8 + 1)) with 4294967296 in Hr; lia. }
  rewrite <- Hbits in Hlo, Hhi.
  assert (Hjb : forall s m e, join_bits 23 8 s m e = ((if s then 256 else 0) + e) * 8388608 + m).
  { intros s m e; unfold join_bits; rewrite Z.shiftl_mul_pow2 by lia; destruct s; cbn; lia. }
  destruct f as [b | b | b pl Hpl | b m e Hbnd].
  - change (bits_of_b32 _) with (join_bits 23 8 b 0 0) in Hlo, Hhi; rewrite Hjb in Hlo, Hhi; destruct b; lia.
  - change (bits_of_b32 _) with (join_bits 23 8 b 0 255) in Hhi; rewrite Hjb in Hhi; destruct b; lia.
  - change (bits_of_b32 _) with (join_bits 23 8 b (Z.pos pl) 255) in Hhi; rewrite Hjb in Hhi; destruct b; lia.
  - destruct b; [| split; reflexivity].
    exfalso; clear Hlo Hbits.
    cbn [bits_of_b32 bits_of_binary_float] in Hhi.
    rewrite Hjb in Hhi.
    unfold SpecFloat.bounded, SpecFloat.canonical_mantissa, SpecFloat.fexp in Hbnd.
    apply andb_prop in Hbnd as [H1 _]; apply Zeq_bool_eq in H1.
    assert (He_ge : -149 <= e) by (rewrite <- H1; apply Z.le_max_r).
    match type of Hhi with context [if ?c then _ else _] => destruct c eqn:Eif end.
    + change (SpecFloat.emin (23 + 1) (2 ^ (8 - 1))) with (-149) in Hhi.
      change (2 ^ 23) with 8388608 in Hhi.
      apply Z.leb_le in Eif; change (2 ^ 23) with 8388608 in Eif; lia.
    + rewrite Hjb in Hhi; lia.
Qed.

Theorem eval_expr_quicksand_cmp_sem_false :
  forall ge f op v m,
    (op = Ogt \/ op = Oge) ->
    is_positive_f32 f = true ->
    Cop.sem_binary_operation (genv_cenv ge) op
      (Vsingle Float32.zero) tfloat (Vsingle f) tfloat m = Some v ->
    v = Vint Int.zero /\ Cop.bool_val v tint m = Some false.
Proof.
  intros ge f op v m Hop Hpos Hsem.
  destruct (is_positive_f32_gt_zero f Hpos) as [Hgt Hge].
  destruct Hop as [-> | ->].
  - cbn in Hsem; rewrite Hgt in Hsem; inv Hsem; split; [reflexivity | cbn; rewrite Int.eq_true; reflexivity].
  - cbn in Hsem; rewrite Hge in Hsem; inv Hsem; split; [reflexivity | cbn; rewrite Int.eq_true; reflexivity].
Qed.

Theorem eval_expr_quicksand_field_cmp_false :
  forall ge e le m m_id sid fld co ofs b_m o_m f op v,
    (op = Ogt \/ op = Oge) ->
    is_positive_f32 f = true ->
    le ! m_id = Some (Vptr b_m o_m) ->
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fld (co_members co) = OK (ofs, Full) ->
    Mem.loadv Mfloat32 m (Vptr b_m (Ptrofs.add o_m (Ptrofs.repr ofs))) =
      Some (Vsingle Float32.zero) ->
    eval_expr ge e le m
      (Ebinop op
        (Efield (Ederef (Etempvar m_id (tptr (Tstruct sid noattr)))
                        (Tstruct sid noattr)) fld tfloat)
        (Econst_single f tfloat) tint) v ->
    v = Vint Int.zero /\ Cop.bool_val v tint m = Some false.
Proof.
  intros ge e le m m_id sid fld co ofs b_m o_m f op v Hop Hpos Hm Hco Hofs Hload Hev.
  inv Hev; [| inv H].
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) ?v1 |- _ =>
    pose proof (eval_expr_ptr_field_load_sound ge e le m m_id sid fld tfloat Mfloat32 ofs b_m o_m co
                  (Vsingle Float32.zero) Hm Hco Hofs eq_refl Hload v1 He1) as ->
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He2; [| inv H] end.
  match goal with Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn in Hsem; exact (eval_expr_quicksand_cmp_sem_false ge f op v m Hop Hpos Hsem)
  end.
Qed.

(** Soundness of dead `Sswitch` pruning under `JRB0xAAbsState` + explicit
    `Hno_air` (noting `JRB0xAAbsState` does not yet carry a field proving
    `perform_air_step <> 5, 6`). *)
Theorem eval_expr_switch_dead_sound :
  forall s sw_val k n,
    (match sw_val with
     | AV_MarioFld f =>
         (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
         (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
     | AV_FloorFld f => Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
     | AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step &&
         (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
     | _ => false
     end) = true ->
    av_denotes s (Vint n) sw_val ->
    (forall r, as_call_int s mario_actions_airborne._perform_air_step r ->
       Int.unsigned r <> AIR_STEP_GRABBED_CEILING_Z /\
       Int.unsigned r <> AIR_STEP_HIT_LAVA_WALL_Z) ->
    Int.unsigned n <> k.
Proof.
  intros s sw_val k n Hdead Hden Hno_air.
  destruct sw_val; try discriminate; cbn in Hden.
  - destruct Hden as [i [Heq Hmi]]; inv Heq.
    apply Bool.orb_true_iff in Hdead as [Ha | Ht].
    + apply Bool.andb_true_iff in Ha as [Hf HnR].
      apply Pos.eqb_eq in Hf; subst fld.
      pose proof (as_act_in_R s _ Hmi) as HR.
      intro Heq; rewrite Heq in HR; rewrite HR in HnR; discriminate.
    + apply Bool.andb_true_iff in Ht as [Hf Hm].
      apply Pos.eqb_eq in Hf; subst fld.
      pose proof (as_terr_abs s _ Hmi) as Hno.
      intro Heq; rewrite Heq in Hno; congruence.
  - destruct Hden as [i [Heq Hfi]]; inv Heq.
    apply Bool.andb_true_iff in Hdead as [Hf Hm].
    apply Pos.eqb_eq in Hf; subst fld.
    pose proof (as_floor_abs s _ Hfi) as Hno.
    intro Heq; rewrite Heq in Hno; congruence.
  - destruct Hden as [i [Heq Hci]]; inv Heq.
    apply Bool.andb_true_iff in Hdead as [Hf Hk].
    apply Pos.eqb_eq in Hf; subst fid.
    destruct (Hno_air _ Hci) as [Hne5 Hne6].
    apply Bool.orb_true_iff in Hk as [H5 | H6];
      [apply Z.eqb_eq in H5 | apply Z.eqb_eq in H6]; subst k; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Scoped `AbsEvalContract` & Direct Composition                        *)
(* ----------------------------------------------------------------------- *)

Record AbsEvalContractScoped (ge : genv) (e : env) (m : mem) (s : JRB0xAAbsState) : Prop := {
  aecs_const_full : forall arg z v,
    eval_const_full arg = Some z ->
    eval_expr ge e (as_le s) m arg v ->
    v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z;
  aecs_abs_eval : forall te arg v,
    tenv_sound s te ->
    eval_expr ge e (as_le s) m arg v ->
    av_denotes s v (abs_eval te arg);
  aecs_pruned_cond_int : forall te cond,
    (av_always_false (abs_eval te cond) = true \/
     av_always_true  (abs_eval te cond) = true) ->
    typeof cond = tint \/ typeof cond = tushort \/ typeof cond = tuint;
  aecs_switch_dead : forall te sw_e k,
    tenv_sound s te ->
    match abs_eval te sw_e with
    | AV_MarioFld f =>
        (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
        (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
    | AV_FloorFld f => Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
    | AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step &&
        (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
    | _ => false
    end = true ->
    forall n, eval_expr ge e (as_le s) m sw_e (Vint n) -> Int.unsigned n <> k
}.

Theorem check_stmt_exec_setter_sound_scoped :
  forall (ge : genv) e name s0 t0 le0 m0 out0,
    exec_stmt function_entry2 ge e le0 m0 s0 t0 le0 m0 out0 ->
    forall s te,
      as_le s = le0 ->
      tenv_sound s te ->
      AbsEvalContractScoped ge e m0 s ->
      stmt_has_loop s0 = false ->
      stmt_has_ind_call s0 = false ->
      stmt_has_builtin s0 = false ->
      snd (check_stmt name (as_allowed s) te s0) = [] ->
      match s0 with
      | Scall _ (Evar fid _) (_ :: act_arg :: _) =>
          is_action_setter fid = true ->
          forall v_act,
            eval_expr ge e le0 m0 act_arg v_act ->
            exists a : int, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true
      | Sifthenelse cond _ _ =>
          (av_always_false (abs_eval te cond) = true ->
           forall v, eval_expr ge e le0 m0 cond v -> Cop.bool_val v (typeof cond) m0 = Some false) /\
          (av_always_true (abs_eval te cond) = true ->
           forall v, eval_expr ge e le0 m0 cond v -> Cop.bool_val v (typeof cond) m0 = Some true)
      | _ => True
      end.
Proof.
  intros ge e name s0 t0 le0 m0 out0 _ s te Hle Hts Haec _ _ _ Hchk.
  destruct s0; try exact I.
  - destruct e0; try exact I.
    destruct l as [| m_arg [| act_arg rest]]; try exact I.
    intros Hset v_act Hev.
    destruct (check_stmt_call_setter_ok_gen name (as_allowed s) te o i t
                (m_arg :: act_arg :: rest) Hchk Hset)
      as (m_arg' & act_arg' & rest' & Heq & Harg).
    injection Heq as _ Heq_arg _. subst act_arg'.
    eapply check_action_arg_sound; [exact Harg |].
    rewrite <- Hle in Hev.
    destruct (eval_const_full act_arg) as [z |] eqn:Ec.
    + exact (aecs_const_full ge e m0 s Haec act_arg z v_act Ec Hev).
    + exact (aecs_abs_eval ge e m0 s Haec te act_arg v_act Hts Hev).
  - split; intros Hbr v Hev; rewrite <- Hle in Hev.
    + eapply av_bool_val_false;
        [exact (aecs_pruned_cond_int ge e m0 s Haec te e0 (or_introl Hbr))
        |exact Hbr
        |exact (aecs_abs_eval ge e m0 s Haec te e0 v Hts Hev)].
    + destruct (av_bool_val_true s (abs_eval te e0) v (typeof e0) m0
                  (aecs_pruned_cond_int ge e m0 s Haec te e0 (or_intror Hbr))
                  Hbr (aecs_abs_eval ge e m0 s Haec te e0 v Hts Hev)) as [_ [_ Hb]].
      exact Hb.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xAEvalExprSoundCertificate : Prop := {
  ee_layouts_exact   : forall lp, jrb_linked_core lp ->
    let ge := globalenv lp in
    sizeof (genv_cenv ge) (Tstruct mario._MarioState noattr) = 200 /\
    sizeof (genv_cenv ge) (Tstruct mario._Controller noattr) = 28 /\
    sizeof (genv_cenv ge) (Tstruct mario._Surface noattr) = 48 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._prevAction = Some 16 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._quicksandDepth = Some 192 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._floor = Some 104 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._area = Some 144 /\
    field_offset_of (genv_cenv ge) mario._MarioState mario._controller = Some 156 /\
    field_offset_of (genv_cenv ge) mario._Controller mario._buttonDown = Some 16 /\
    field_offset_of (genv_cenv ge) mario._Controller mario._buttonPressed = Some 18 /\
    field_offset_of (genv_cenv ge) mario._Surface mario._type = Some 0 /\
    field_offset_of (genv_cenv ge) mario._Area mario._terrainType = Some 2 /\
    field_offset_of (genv_cenv ge) mario._Object interaction._rawData = Some 136 /\
    field_offset_of (genv_cenv ge) mario._Object interaction._behavior = Some 524;
  ee_flags_not_16    : field_offset_of mario_ce mario._MarioState mario._flags = Some 4 /\
                       field_offset_of mario_ce mario._MarioState mario._prevAction = Some 16 /\
                       field_offset_of mario_ce mario._MarioState mario._flags <> Some 16;
  ee_audit_exact     : audit_121_summary = true;
  ee_aec_bug_proved  : ~ (forall cond : expr,
                            typeof cond = tint \/ typeof cond = tushort \/ typeof cond = tuint);
  ee_const_sound     : forall ge e le m arg z v,
    const_expr_int32 arg = true -> eval_expr ge e le m arg v ->
    eval_const_full arg = Some z -> v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z;
  ee_quicksand_false : forall ge f op v m,
    (op = Ogt \/ op = Oge) -> is_positive_f32 f = true ->
    Cop.sem_binary_operation (genv_cenv ge) op
      (Vsingle Float32.zero) tfloat (Vsingle f) tfloat m = Some v ->
    v = Vint Int.zero /\ Cop.bool_val v tint m = Some false;
  ee_121_verified    : forall name f, In (name, f) jrb_121_handlers ->
    check_fn name [] f = [] /\
    stmt_has_loop (fn_body f) = false /\
    stmt_has_ind_call (fn_body f) = false /\
    stmt_has_builtin (fn_body f) = false
}.

Theorem op_clight_0xA_eval_expr_sound_certified :
  OpClight0xAEvalExprSoundCertificate.
Proof.
  exact {|
    ee_layouts_exact   := jrb_linked_core_mario_layouts_exact;
    ee_flags_not_16    := mario_flags_offset_is_4_not_16;
    ee_audit_exact     := all_121_handlers_expr_audit_exact;
    ee_aec_bug_proved  := aec_int_cond_false_for_float;
    ee_const_sound     := eval_expr_const_full_sound_int32;
    ee_quicksand_false := eval_expr_quicksand_cmp_sem_false;
    ee_121_verified    := all_121_handlers_verified_for_bigstep
  |}.
Qed.
