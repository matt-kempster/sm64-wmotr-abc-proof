(* ======================================================================= *)
(*  OpClightSetMarioAction.v                                               *)
(*                                                                         *)
(*  Full `ClightBigstep.eval_funcall` Composition for                      *)
(*  `mario.f_set_mario_action` and `mario.f_drop_and_set_mario_action`     *)
(*  inside `jrb_linked_core lp` (Board #315):                              *)
(*                                                                         *)
(*    1. Resolves ALL 5 internal `mario.prog` functions in `globalenv lp`: *)
(*       `_set_mario_action`, `_set_mario_action_moving`, `_set_mario_     *)
(*       action_airborne`, `_set_mario_action_submerged`, `_set_mario_     *)
(*       action_cutscene`.                                                 *)
(*    2. Transports exact `ppc-eabi` `MarioState` offsets into `globalenv  *)
(*       lp`: `_action@12`, `_actionState@24`, `_actionTimer@26`,          *)
(*       `_actionArg@28` (plus `_MarioState` size = `200`).                *)
(*    3. `set_mario_action_preserves_R`:                                   *)
(*       Composes all 4 helper `eval_funcall` theorems from                *)
(*       `OpClight0xASetterDischarge` (`moving`, `airborne`, `submerged`,  *)
(*       `cutscene`) + the `default` branch (`0x000`, `0x140`, `0x180`),   *)
(*       steps through `s1..s3` (preserving `_m`, `_action`, `_actionArg`  *)
(*       temps), proves statement 4 (`m->action = action`) establishes     *)
(*       `ms_action_in_R bm o_ms m4` (via `Mem.load_store_same`), proves   *)
(*       statements 5..7 (`_actionArg@28`, `_actionState@24`,              *)
(*       `_actionTimer@26`) preserve `ms_action_in_R` (via                 *)
(*       `Mem.load_store_other`, under non-wrapping `o_ms + 32 <= modulus`)*)
(*       and `return 1` + `free_list` (`fn_vars = []`) preserve it!        *)
(*    4. `drop_and_set_mario_action_preserves_R`:                          *)
(*       Proves `eval_funcall ... mario.f_drop_and_set_mario_action`       *)
(*       preserves `ms_action_in_R bm o_ms m'` by invoking                 *)
(*       `set_mario_action_preserves_R` on its tail call!                  *)
(*                                                                         *)
(*  Honest scope notes:                                                    *)
(*    - Requires `Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus` so that     *)
(*      writes to `_actionState@24`, `_actionTimer@26`, `_actionArg@28`    *)
(*      cannot wrap around 32-bit `ptrofs` onto `_action@12`.              *)
(*    - Statements 1..3 & 5..7 preserve temps `_m`/`_action`/`_actionArg`  *)
(*      and `_actionArg`/`_actionState`/`_actionTimer` are disjoint from   *)
(*      `[12, 16)`; `s4` overwrites `m->action` directly with `a' ∈ R`.    *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge.

Local Open Scope Z_scope.
Local Opaque mario.prog prog_comp_env.

(* ----------------------------------------------------------------------- *)
(* 1. Internal Function Resolution & Extra `MarioState` Field Offsets      *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_core_resolves_set_mario_action_family :
  forall lp,
    jrb_linked_core lp ->
    resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action) /\
    resolves_lp lp mario._set_mario_action_moving (Internal mario.f_set_mario_action_moving) /\
    resolves_lp lp mario._set_mario_action_airborne (Internal mario.f_set_mario_action_airborne) /\
    resolves_lp lp mario._set_mario_action_submerged (Internal mario.f_set_mario_action_submerged) /\
    resolves_lp lp mario._set_mario_action_cutscene (Internal mario.f_set_mario_action_cutscene).
Proof.
  intros lp Hcore.
  pose proof (jrb_core_LO_mario lp Hcore) as LO.
  repeat split; (eapply linkorder_resolves_funct; [exact LO | vm_compute; reflexivity]).
Qed.

Theorem jrb_core_mario_action_extra_offsets :
  forall lp,
    jrb_linked_core lp ->
    let ce := genv_cenv (globalenv lp) in
    field_offset_of ce mario._MarioState mario._action = Some 12 /\
    field_offset_of ce mario._MarioState mario._actionState = Some 24 /\
    field_offset_of ce mario._MarioState mario._actionTimer = Some 26 /\
    field_offset_of ce mario._MarioState mario._actionArg = Some 28.
Proof.
  intros lp Hcore.
  assert (Hce : forall s f ofs,
            check_field_ce mario_ce s f ofs None = true ->
            field_offset_of (genv_cenv (globalenv lp)) s f = Some ofs).
  { intros s f ofs Hchk.
    pose proof (jrb_core_LO_mario lp Hcore) as LO.
    destruct (check_field_ce_decode mario_ce s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    unfold field_offset_of.
    rewrite (linkorder_genv_cenv_extends lp mario.prog s co LO Hco).
    rewrite (linkorder_field_offset_agree_ge lp mario.prog f (co_members co) LO Hcomp).
    change mario_ce with (prog_comp_env mario.prog) in Hfo; rewrite Hfo; reflexivity. }
  repeat split; apply Hce; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Small `ClightBigstep` Helpers (Temp Preservation & Disjoint Store)   *)
(* ----------------------------------------------------------------------- *)

Lemma land_mask_not_64_implies_not_slides :
  forall a : int,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Z.land (Int.unsigned a) c_ACT_GROUP_MASK_Z <> 64 ->
    R_noA_JRB a.
Proof.
  intros a Hcl Hne.
  apply R_noA_closed_not_slide_implies_R; [exact Hcl | |].
  - intro E; apply Hne; rewrite E; vm_compute; reflexivity.
  - intro E; apply Hne; rewrite E; vm_compute; reflexivity.
Qed.

Lemma eval_temp_eq :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v ->
    le ! id = Some v.
Proof.
  intros ge e le m id ty v Hev.
  inv Hev; [assumption | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
Qed.

Lemma eval_field_deref_temp_addr :
  forall ge e le m ptr_id fld fty bm o_ms ofs b ofs' bf,
    le ! ptr_id = Some (Vptr bm o_ms) ->
    field_offset_of (genv_cenv ge) mario._MarioState fld = Some ofs ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar ptr_id (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr)) fld fty) b ofs' bf ->
    b = bm /\ ofs' = Ptrofs.add o_ms (Ptrofs.repr ofs) /\ bf = Full.
Proof.
  intros ge e le m ptr_id fld fty bm o_ms ofs b ofs' bf Hptr Hfo Hlv.
  inv Hlv; try (cbn in *; discriminate).
  match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => rename Hd into Hd0 end.
  inv Hd0.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => rename Hl into Hl0 end.
  inv Hl0.
  match goal with Hp : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in Hp; rewrite Hptr in Hp; inv Hp end.
  unfold field_offset_of in Hfo.
  destruct ((genv_cenv ge) ! mario._MarioState) as [co0 |] eqn:Hco; [| discriminate].
  destruct (field_offset (genv_cenv ge) fld (co_members co0)) as [[z [|]] |] eqn:Hf0; try discriminate.
  inv Hfo.
  match goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn in Ht; inv Ht end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; try (match goal with H : access_mode _ = _ |- _ => cbn in H; discriminate end); try discriminate end.
  match goal with Hc : _ ! mario._MarioState = Some ?c |- _ =>
    assert (c = co0) by congruence; subst c
  end;
  try (rewrite Hf0 in *; match goal with Hs : OK _ = OK _ |- _ => inv Hs end);
  auto.
Qed.

Lemma store_other_mario_field_preserves_R :
  forall ge bm o_ms m fty ofs v m' chunk,
    access_mode fty = By_value chunk ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    ofs = 24 \/ ofs = 26 \/ ofs = 28 ->
    (ofs = 24 -> chunk = Mint16unsigned) ->
    (ofs = 26 -> chunk = Mint16unsigned) ->
    (ofs = 28 -> chunk = Mint32) ->
    assign_loc ge fty m bm (Ptrofs.add o_ms (Ptrofs.repr ofs)) Full v m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge bm o_ms m fty ofs v m' chunk Ham Hwrap Hofs H24 H26 H28 Hal Hpre.
  inv Hal; try congruence.
  match goal with Hmv : Mem.storev _ _ _ _ = Some _ |- _ => cbn in Hmv; rename Hmv into Hst end.
  replace chunk0 with chunk in * by congruence.
  destruct Hpre as (a0 & Hld & HR); exists a0; split; [| exact HR].
  cbn [Mem.loadv] in Hld |- *.
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint32 bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12)))).
  - exact Hld.
  - right; left.
    assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
    assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
    assert (Ho_rng : 0 <= Ptrofs.unsigned o_ms < 4294967296)
      by (pose proof (Ptrofs.unsigned_range o_ms); rewrite Hmod in *; lia).
    rewrite Hmod in Hwrap.
    assert (H12 : Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12)) = Ptrofs.unsigned o_ms + 12).
    { rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 12) by (rewrite Hmax; lia).
      exact (Ptrofs.unsigned_repr (Ptrofs.unsigned o_ms + 12) ltac:(rewrite Hmax; lia)). }
    assert (Ho : Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr ofs)) = Ptrofs.unsigned o_ms + ofs).
    { rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr ofs) by (rewrite Hmax; destruct Hofs as [-> | [-> | ->]]; lia).
      exact (Ptrofs.unsigned_repr (Ptrofs.unsigned o_ms + ofs) ltac:(rewrite Hmax; destruct Hofs as [-> | [-> | ->]]; lia)). }
    rewrite H12, Ho; cbn [size_chunk]; destruct Hofs as [-> | [-> | ->]]; lia.
Qed.

Lemma exec_stmt_preserves_temp_gen :
  forall ge id e le m s t le' m' out v,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_temp_writes_in id [] s = true ->
    le ! id = Some v ->
    le' ! id = Some v.
Proof.
  intros ge id e le m s t le' m' out v Hexec.
  induction Hexec; intros Hw0 Hl0; cbn [stmt_temp_writes_in] in Hw0; try exact Hl0;
    repeat match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
  - destruct (Pos.eqb id0 id) eqn:Eq.
    + apply Pos.eqb_eq in Eq; subst id0; destruct a; cbn in Hw0; rewrite ?Pos.eqb_refl in Hw0; discriminate.
    + apply Pos.eqb_neq in Eq; rewrite PTree.gso by exact (not_eq_sym Eq); exact Hl0.
  - destruct optid as [id0 |]; [| exact Hl0].
    apply Bool.negb_true_iff, Pos.eqb_neq in Hw0; unfold set_opttemp; rewrite PTree.gso by exact (not_eq_sym Hw0); exact Hl0.
  - destruct optid as [id0 |]; [| exact Hl0].
    apply Bool.negb_true_iff, Pos.eqb_neq in Hw0; unfold set_opttemp; rewrite PTree.gso by exact (not_eq_sym Hw0); exact Hl0.
  - exact (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hl0)).
  - exact (IHHexec ltac:(assumption) Hl0).
  - exact (IHHexec ltac:(destruct b; assumption) Hl0).
  - exact (IHHexec ltac:(assumption) Hl0).
  - exact (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hl0)).
  - exact (IHHexec3 ltac:(cbn; apply Bool.andb_true_iff; auto) (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hl0))).
  - exact (IHHexec (select_switch_preserves_temp_writes _ _ _ _ Hw0) Hl0).
Qed.

Lemma sem_cast_tuint_tuint :
  forall a v m, sem_cast (Vint a) tuint tuint m = Some v -> v = Vint a.
Proof.
  intros a v m; unfold sem_cast, classify_cast; cbn.
  destruct Archi.ptr64; cbn; intro H; inv H; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Full `eval_funcall` Theorems for `set_mario_action` & `drop_and_set` *)
(* ----------------------------------------------------------------------- *)

Lemma set_mario_action_switch_in_R :
  forall lp bm o_ms a argv le1 m1 t le_sw m_sw out_sw ls,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    le1 ! mario._m = Some (Vptr bm o_ms) ->
    le1 ! mario._action = Some (Vint a) ->
    le1 ! mario._actionArg = Some argv ->
    ls = match fn_body mario.f_set_mario_action with
         | Ssequence (Sswitch _ l) _ => l | _ => LSnil end ->
    exec_stmt function_entry2 (globalenv lp) empty_env le1 m1
      (Sswitch (Ebinop Oand (Etempvar mario._action tuint)
                           (Econst_int (Int.repr c_ACT_GROUP_MASK_Z) tint) tuint) ls)
      t le_sw m_sw out_sw ->
    out_sw = Out_normal ->
    le_sw ! mario._m = Some (Vptr bm o_ms) /\
    le_sw ! mario._actionArg = Some argv /\
    exists a', le_sw ! mario._action = Some (Vint a') /\ R_noA_JRB a'.
Proof.
  intros lp bm o_ms a argv le1 m1 t le_sw m_sw out_sw ls Hcore Hcl Hm Ha Harg Hls Hsw Hout.
  subst out_sw.
  destruct (jrb_core_resolves_set_mario_action_family lp Hcore)
    as (_ & Hres_mv & Hres_ab & Hres_sb & Hres_cs).
  assert (Hpres_ma : forall st t' l' m' o',
    exec_stmt function_entry2 (globalenv lp) empty_env le1 m1 st t' l' m' o' ->
    stmt_temp_writes_in mario._m [] st = true ->
    stmt_temp_writes_in mario._actionArg [] st = true ->
    l' ! mario._m = Some (Vptr bm o_ms) /\ l' ! mario._actionArg = Some argv).
  { intros st t' l' m' o' Hex Hwm Hwa; split;
      [exact (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hex Hwm Hm)
      |exact (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hex Hwa Harg)]. }
  assert (Hsw_m : stmt_temp_writes_in mario._m []
    (Sswitch (Ebinop Oand (Etempvar mario._action tuint) (Econst_int (Int.repr c_ACT_GROUP_MASK_Z) tint) tuint) ls) = true)
    by (subst ls; vm_compute; reflexivity).
  assert (Hsw_a : stmt_temp_writes_in mario._actionArg []
    (Sswitch (Ebinop Oand (Etempvar mario._action tuint) (Econst_int (Int.repr c_ACT_GROUP_MASK_Z) tint) tuint) ls) = true)
    by (subst ls; vm_compute; reflexivity).
  destruct (Hpres_ma _ _ _ _ _ Hsw Hsw_m Hsw_a) as [Hm' Harg'].
  split; [exact Hm' |]; split; [exact Harg' |].
  inv Hsw.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => rename Hev into Hev0 end.
  inv Hev0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with H1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in H1; rewrite Ha in H1; inv H1 end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hbo : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_and, sem_binarith, classify_binarith, sem_cast, classify_cast in Hbo;
    cbn in Hbo; inv Hbo
  end.
  assert (Hssa : forall x n0, sem_switch_arg (Vint x) tuint = Some n0 -> n0 = Int.unsigned x)
    by (intros x n0 Hx; cbn in Hx; inv Hx; reflexivity).
  match goal with Hss : sem_switch_arg _ _ = Some _ |- _ => rename Hss into Hss0 end.
  cbn [typeof] in Hss0.
  pose proof (Hssa _ _ Hss0) as Hn; clear Hss0.
  set (grp := Int.unsigned (Int.and a (Int.repr c_ACT_GROUP_MASK_Z))).
  rewrite Hn in *.
  assert (Hgrp_eq : grp = Z.land (Int.unsigned a) c_ACT_GROUP_MASK_Z).
  { unfold grp; apply Z.bits_inj; intro i.
    destruct (zlt i 0) as [Hneg | Hpos].
    - rewrite !Z.testbit_neg_r by exact Hneg; reflexivity.
    - destruct (zlt i 32) as [Hlt | Hge].
      + change (Z.testbit (Int.unsigned (Int.and a (Int.repr c_ACT_GROUP_MASK_Z))) i)
          with (Int.testbit (Int.and a (Int.repr c_ACT_GROUP_MASK_Z)) i).
        rewrite Int.bits_and, Int.testbit_repr, Z.land_spec by (change Int.zwordsize with 32; lia); reflexivity.
      + rewrite Z.land_spec.
        assert (Hb1 : Z.testbit (Int.unsigned (Int.and a (Int.repr c_ACT_GROUP_MASK_Z))) i = false)
          by (change (Z.testbit _ i) with (Int.testbit (Int.and a (Int.repr c_ACT_GROUP_MASK_Z)) i);
              apply Int.bits_above; change Int.zwordsize with 32; lia).
        assert (Hb2 : Z.testbit c_ACT_GROUP_MASK_Z i = false).
        { apply Z.bits_above_log2; [vm_compute; discriminate |].
          assert (Z.log2 c_ACT_GROUP_MASK_Z < 32) by (vm_compute; reflexivity); lia. }
        rewrite Hb1, Hb2, Bool.andb_false_r; reflexivity. }
  match goal with Hbs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hbs into Hbs0 end.
  assert (Hrun_case : forall fid fd tid rest t' l' m' o',
    resolves_lp lp fid (Internal fd) ->
    fn_params fd = [(mario._m, tptr (Tstruct mario._MarioState noattr));
                    (mario._action, tuint); (mario._actionArg, tuint)] ->
    (forall argv' tc mc vres,
       eval_funcall function_entry2 (globalenv lp) m1 (Internal fd) [Vptr bm o_ms; Vint a; argv'] tc mc vres ->
       exists a', vres = Vint a' /\ R_noA_JRB a') ->
    exec_stmt function_entry2 (globalenv lp) empty_env le1 m1
      (Ssequence (Ssequence (Ssequence (Scall (Some tid)
        (Evar fid (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr));
         Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sset mario._action (Etempvar tid tuint))) Sbreak) rest) t' l' m' o' ->
    outcome_switch o' = Out_normal ->
    exists a', l' ! mario._action = Some (Vint a') /\ R_noA_JRB a').
  { clear -Hm Ha Harg.
    intros fid fd tid rest t' l' m' o' [bf [Hsym Hff]] Hparams Hfd Hex Hsw_o.
    inv Hex.
    - match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ Out_normal |- _ => rename Hbr into Hbr0 end.
      inv Hbr0; [match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hk end | congruence].
    - match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ => rename Hbr into Hbr0 end.
      inv Hbr0.
      + match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => rename Hi into Hi0 end.
        inv Hi0.
        * match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => rename Hc into Hc0 end.
          inv Hc0.
          match goal with Hf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rename Hf into Hf0 end.
          inv Hf0.
          match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => rename Hl into Hl0 end.
          inv Hl0; [rewrite PTree.gempty in *; discriminate |].
          match goal with Hg : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hg; inv Hg end.
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; try (match goal with H : access_mode _ = _ |- _ => cbn in H; discriminate end); try discriminate end.
          rewrite Hff in *.
          match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
          match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
          inv Hal0.
          match goal with H' : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => rename H' into Hal1 end; inv Hal1.
          match goal with H' : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => rename H' into Hal2 end; inv Hal2.
          match goal with H' : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H' end.
          repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in Hev end.
          rewrite Hm, Ha, Harg in *.
          repeat match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
          match goal with Htf : type_of_fundef (Internal fd) = Tfunction _ _ _ |- _ =>
            unfold type_of_fundef, type_of_function in Htf; rewrite Hparams in Htf; inv Htf
          end.
          repeat match goal with Hsc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
            unfold sem_cast, classify_cast in Hsc; cbn in Hsc;
            try (rewrite (eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc); inv Hsc
          end.
          repeat match goal with Hsc : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
            unfold sem_cast, classify_cast in Hsc; cbn in Hsc;
            try (rewrite (eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc); inv Hsc
          end.
          match goal with Hec : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Hec into Hec0 end.
          pose proof (Hfd _ _ _ _ Hec0) as [a' [-> HR']].
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._action _) _ _ _ _ |- _ => rename Hs into Hs0 end.
          inv Hs0.
          match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in Hev; cbn [set_opttemp] in Hev; rewrite PTree.gss in Hev; inv Hev end.
          match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hk end.
          rewrite PTree.gss; exists a'; split; [reflexivity | exact HR'].
        * match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end.
      + match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => rename Hi into Hi0 end.
        inv Hi0; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
                 | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end]. }
  assert (Hgrp_cases : grp = 64 \/ grp = 128 \/ grp = 192 \/ grp = 256 \/
                       (grp <> 64 /\ grp <> 128 /\ grp <> 192 /\ grp <> 256)).
  { destruct (Z.eq_dec grp 64); [auto |]; destruct (Z.eq_dec grp 128); [auto |];
    destruct (Z.eq_dec grp 192); [auto |]; destruct (Z.eq_dec grp 256); [auto |];
    right; right; right; right; auto. }
  fold grp in Hbs0.
  destruct Hgrp_cases as [E64 | [E128 | [E192 | [E256 | [N64 [N128 [N192 N256]]]]]]].
  - rewrite E64 in Hbs0.
    assert (Hcase : exists rest, seq_of_labeled_statement (select_switch 64
      (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) =
      Ssequence (Ssequence (Ssequence (Scall (Some 128%positive)
        (Evar mario._set_mario_action_moving (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sset mario._action (Etempvar 128%positive tuint))) Sbreak) rest).
    { exists (match seq_of_labeled_statement (select_switch 64 (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) with Ssequence _ r => r | _ => Sskip end); vm_compute; reflexivity. }
    destruct Hcase as [rest Hc]; rewrite Hc in Hbs0.
    eapply Hrun_case; [exact Hres_mv | vm_compute; reflexivity | | exact Hbs0 | assumption].
    intros argv' tc mc vres Hfc; eapply set_mario_action_moving_returns_in_R; [exact Hcl | eassumption].
  - rewrite E128 in Hbs0.
    assert (Hcase : exists rest, seq_of_labeled_statement (select_switch 128
      (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) =
      Ssequence (Ssequence (Ssequence (Scall (Some 129%positive)
        (Evar mario._set_mario_action_airborne (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sset mario._action (Etempvar 129%positive tuint))) Sbreak) rest).
    { exists (match seq_of_labeled_statement (select_switch 128 (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) with Ssequence _ r => r | _ => Sskip end); vm_compute; reflexivity. }
    destruct Hcase as [rest Hc]; rewrite Hc in Hbs0.
    eapply Hrun_case; [exact Hres_ab | vm_compute; reflexivity | | exact Hbs0 | assumption].
    intros argv' tc mc vres Hfc; pose proof (proj1 (set_mario_action_airborne_returns_in_R _ _ _ _ _ _ _ _ Hcl Hfc)) as ->.
    exists a; split; [reflexivity | apply land_mask_not_64_implies_not_slides; [exact Hcl | rewrite <- Hgrp_eq, E128; discriminate]].
  - rewrite E192 in Hbs0.
    assert (Hcase : exists rest, seq_of_labeled_statement (select_switch 192
      (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) =
      Ssequence (Ssequence (Ssequence (Scall (Some 130%positive)
        (Evar mario._set_mario_action_submerged (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sset mario._action (Etempvar 130%positive tuint))) Sbreak) rest).
    { exists (match seq_of_labeled_statement (select_switch 192 (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) with Ssequence _ r => r | _ => Sskip end); vm_compute; reflexivity. }
    destruct Hcase as [rest Hc]; rewrite Hc in Hbs0.
    eapply Hrun_case; [exact Hres_sb | vm_compute; reflexivity | | exact Hbs0 | assumption].
    intros argv' tc mc vres Hfc; pose proof (set_mario_action_submerged_returns_arg _ _ _ _ _ _ _ _ Hfc) as ->.
    exists a; split; [reflexivity | apply land_mask_not_64_implies_not_slides; [exact Hcl | rewrite <- Hgrp_eq, E192; discriminate]].
  - rewrite E256 in Hbs0.
    assert (Hcase : exists rest, seq_of_labeled_statement (select_switch 256
      (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) =
      Ssequence (Ssequence (Ssequence (Scall (Some 131%positive)
        (Evar mario._set_mario_action_cutscene (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sset mario._action (Etempvar 131%positive tuint))) Sbreak) rest).
    { exists (match seq_of_labeled_statement (select_switch 256 (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end)) with Ssequence _ r => r | _ => Sskip end); vm_compute; reflexivity. }
    destruct Hcase as [rest Hc]; rewrite Hc in Hbs0.
    eapply Hrun_case; [exact Hres_cs | vm_compute; reflexivity | | exact Hbs0 | assumption].
    intros argv' tc mc vres Hfc; pose proof (set_mario_action_cutscene_returns_arg _ _ _ _ _ _ _ _ Hfc) as ->.
    exists a; split; [reflexivity | apply land_mask_not_64_implies_not_slides; [exact Hcl | rewrite <- Hgrp_eq, E256; discriminate]].
  - assert (Hdef : select_switch grp
      (match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end) = LSnil).
    { unfold select_switch; cbn [select_switch_case select_switch_default fn_body mario.f_set_mario_action].
      repeat match goal with |- context [zeq ?x grp] => destruct (zeq x grp); [congruence |] end; reflexivity. }
    rewrite Hdef in Hbs0; cbn in Hbs0; inv Hbs0.
    exists a; split; [exact Ha | apply land_mask_not_64_implies_not_slides; [exact Hcl | rewrite <- Hgrp_eq; exact N64]].
Qed.

(** **MAIN THEOREM 1 (`set_mario_action_preserves_R`)**:
    For ANY `jrb_linked_core lp`, ANY `a` with `is_R_noA_closed_Z (Int.unsigned a) = true`
    (including `ACT_BEGIN_SLIDING = 0x50` and `ACT_HOLD_BEGIN_SLIDING = 0x51`!),
    and non-wrapping `o_ms`, CompCert `ClightBigstep.eval_funcall` of
    `mario.f_set_mario_action` establishes **`ms_action_in_R bm o_ms m'`**! *)
Theorem set_mario_action_preserves_R :
  forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap Hcall.
  destruct (jrb_core_mario_action_extra_offsets lp Hcore) as (Hfo_act & Hfo_st & Hfo_tm & Hfo_arg).
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars mario.f_set_mario_action = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  assert (Hfree_eq : m2 = m')
    by (cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf; reflexivity end).
  subst m'.
  assert (Hm0 : le1 ! mario._m = Some (Vptr bm o_ms))
    by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params mario.f_set_mario_action] in Hb; inv Hb;
          rewrite PTree.gso by (vm_compute; discriminate); rewrite PTree.gso by (vm_compute; discriminate);
          rewrite PTree.gss; reflexivity end).
  assert (Ha0 : le1 ! mario._action = Some (Vint a))
    by (eapply (bind_setter_params_action mario.f_set_mario_action); [vm_compute; reflexivity | eassumption]).
  assert (Harg0 : le1 ! mario._actionArg = Some argv)
    by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params mario.f_set_mario_action] in Hb; inv Hb; rewrite PTree.gss; reflexivity end).
  (* Unpack the exact 9-statement sequence verified in OpClight0xASetterDischarge *)
  set (ls := match fn_body mario.f_set_mario_action with Ssequence (Sswitch _ l) _ => l | _ => LSnil end).
  set (s1 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence x _) => x | _ => Sskip end).
  set (s2 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence _ (Ssequence x _)) => x | _ => Sskip end).
  set (s3 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence x _))) => x | _ => Sskip end).
  set (s5 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence x _))))) => x | _ => Sskip end).
  set (s6 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence x _)))))) => x | _ => Sskip end).
  set (s7 := match fn_body mario.f_set_mario_action with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence x _))))))) => x | _ => Sskip end).
  assert (Hbody : fn_body mario.f_set_mario_action =
    Ssequence (Sswitch (Ebinop Oand (Etempvar mario._action tuint)
                                   (Econst_int (Int.repr c_ACT_GROUP_MASK_Z) tint) tuint) ls)
      (Ssequence s1 (Ssequence s2 (Ssequence s3
        (Ssequence (Sassign (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                                            (Tstruct mario._MarioState noattr)) mario._action tuint)
                            (Etempvar mario._action tuint))
          (Ssequence s5 (Ssequence s6 (Ssequence s7 (Sreturn (Some (Econst_int Int.one tint)))))))))))
    by (vm_compute; reflexivity).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hbody in Hex; inv Hex end;
    [| exfalso; cbn [fn_return mario.f_set_mario_action outcome_result_value] in *;
       match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ ?o |- _ =>
         destruct o; try (match goal with H : _ /\ _ |- _ => destruct H; discriminate end);
         inv Hsw; match goal with Hb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?ob |- _ =>
           destruct ob; cbn in *; try congruence;
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hb
                    (select_switch_preserves_no_return _ ls ltac:(vm_compute; reflexivity)) _ eq_refl) end end].
  match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ Out_normal |- _ =>
    destruct (set_mario_action_switch_in_R lp bm o_ms a argv _ _ _ _ _ _ ls
                Hcore Hcl Hm0 Ha0 Harg0 eq_refl Hsw eq_refl)
      as (Hm1 & Harg1 & a' & Ha1 & HR')
  end.
  (* Step s1, s2, s3 preserving temps _m, _action, _actionArg *)
  assert (Hstep123 : forall st l1 m1' t' l2 m2' o,
    stmt_has_no_return st = true ->
    stmt_temp_writes_in mario._m [] st = true ->
    stmt_temp_writes_in mario._action [] st = true ->
    stmt_temp_writes_in mario._actionArg [] st = true ->
    l1 ! mario._m = Some (Vptr bm o_ms) ->
    l1 ! mario._action = Some (Vint a') ->
    l1 ! mario._actionArg = Some argv ->
    exec_stmt function_entry2 (globalenv lp) empty_env l1 m1' st t' l2 m2' o ->
    o = Out_normal ->
    l2 ! mario._m = Some (Vptr bm o_ms) /\ l2 ! mario._action = Some (Vint a') /\ l2 ! mario._actionArg = Some argv).
  { intros st l1 m1' t' l2 m2' o _ Hwm Hwa Hwag Hm' Ha' Harg' Hex _.
    repeat split; eapply exec_stmt_preserves_temp_gen; eassumption. }
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s1 _) _ _ _ _ |- _ => inv Hq end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H ltac:(vm_compute; reflexivity) _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s1 _ _ _ Out_normal |- _ => rename H into Hs1_exec end.
  destruct (Hstep123 s1 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hm1 Ha1 Harg1 Hs1_exec eq_refl)
    as (Hm2 & Ha2 & Harg2); clear Hs1_exec.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s2 _) _ _ _ _ |- _ => inv Hq end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s2 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H ltac:(vm_compute; reflexivity) _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s2 _ _ _ Out_normal |- _ => rename H into Hs2_exec end.
  destruct (Hstep123 s2 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hm2 Ha2 Harg2 Hs2_exec eq_refl)
    as (Hm3 & Ha3 & Harg3); clear Hs2_exec.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s3 _) _ _ _ _ |- _ => inv Hq end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s3 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H ltac:(vm_compute; reflexivity) _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s3 _ _ _ Out_normal |- _ => rename H into Hs3_exec end.
  destruct (Hstep123 s3 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hm3 Ha3 Harg3 Hs3_exec eq_refl)
    as (Hm4 & Ha4 & Harg4); clear Hs3_exec.
  (* Statement 4: `m->action = action;` establishes `ms_action_in_R`! *)
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hq end;
    [| match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H; congruence end].
  match goal with H4s : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ => inv H4s end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ Hm4 Hfo_act Hlv) as (-> & -> & ->)
  end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._action _) _ |- _ =>
    apply eval_temp_eq in Hev; rewrite Ha4 in Hev; inv Hev end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => rename Hsc into Hsc4 end.
  cbn [typeof] in Hsc4; unfold sem_cast, classify_cast in Hsc4; cbn in Hsc4;
    rewrite (eq_refl : Archi.ptr64 = false) in Hsc4; cbn in Hsc4; inv Hsc4.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ ?mp |- _ => rename Hal into Hal4 end.
  cbn [typeof] in Hal4.
  inv Hal4.
  match goal with H : access_mode tuint = By_value _ |- _ => cbn in H; inv H end.
  match goal with Hst : Mem.storev _ _ _ _ = Some ?mp |- _ =>
    cbn [Mem.storev] in Hst; assert (Hpost4 : ms_action_in_R bm o_ms mp) by
      (exists a'; split; [cbn [Mem.loadv]; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | exact HR'])
  end.
  (* Statements 5, 6, 7: `actionArg@28`, `actionState@24`, `actionTimer@26` are disjoint from `[12, 16)`! *)
  assert (Hs5_eq : s5 = Sassign (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                                                (Tstruct mario._MarioState noattr)) mario._actionArg tuint)
                                (Etempvar mario._actionArg tuint)) by (vm_compute; reflexivity).
  assert (Hs6_eq : s6 = Sassign (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                                                (Tstruct mario._MarioState noattr)) mario._actionState tushort)
                                (Econst_int Int.zero tint)) by (vm_compute; reflexivity).
  assert (Hs7_eq : s7 = Sassign (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                                                (Tstruct mario._MarioState noattr)) mario._actionTimer tushort)
                                (Econst_int Int.zero tint)) by (vm_compute; reflexivity).
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s5 _) _ _ _ _ |- _ => inv Hq end;
    [| match goal with H : exec_stmt _ _ _ _ _ s5 _ _ _ _ |- _ => rewrite Hs5_eq in H; inv H; congruence end].
  match goal with H5s : exec_stmt _ _ _ _ _ s5 _ _ _ Out_normal |- _ => rewrite Hs5_eq in H5s; inv H5s end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ Hm4 Hfo_arg Hlv) as (-> & -> & ->)
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal5 end.
  cbn [typeof] in Hal5.
  pose proof (store_other_mario_field_preserves_R _ _ _ _ tuint 28 _ _ Mint32
                eq_refl Hwrap (or_intror (or_intror eq_refl))
                ltac:(discriminate) ltac:(discriminate) (fun _ => eq_refl)
                Hal5 Hpost4) as Hpost5; clear Hal5 Hpost4.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s6 _) _ _ _ _ |- _ => inv Hq end;
    [| match goal with H : exec_stmt _ _ _ _ _ s6 _ _ _ _ |- _ => rewrite Hs6_eq in H; inv H; congruence end].
  match goal with H6s : exec_stmt _ _ _ _ _ s6 _ _ _ Out_normal |- _ => rewrite Hs6_eq in H6s; inv H6s end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ Hm4 Hfo_st Hlv) as (-> & -> & ->)
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal6 end.
  cbn [typeof] in Hal6.
  pose proof (store_other_mario_field_preserves_R _ _ _ _ tushort 24 _ _ Mint16unsigned
                eq_refl Hwrap (or_introl eq_refl)
                (fun _ => eq_refl) ltac:(discriminate) ltac:(discriminate)
                Hal6 Hpost5) as Hpost6; clear Hal6 Hpost5.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s7 _) _ _ _ _ |- _ => inv Hq end;
    [| match goal with H : exec_stmt _ _ _ _ _ s7 _ _ _ _ |- _ => rewrite Hs7_eq in H; inv H; congruence end].
  match goal with H7s : exec_stmt _ _ _ _ _ s7 _ _ _ Out_normal |- _ => rewrite Hs7_eq in H7s; inv H7s end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ Hm4 Hfo_tm Hlv) as (-> & -> & ->)
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal7 end.
  cbn [typeof] in Hal7.
  pose proof (store_other_mario_field_preserves_R _ _ _ _ tushort 26 _ _ Mint16unsigned
                eq_refl Hwrap (or_intror (or_introl eq_refl))
                ltac:(discriminate) (fun _ => eq_refl) ltac:(discriminate)
                Hal7 Hpost6) as Hpost7; clear Hal7 Hpost6.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; exact Hpost7 end.
Qed.

(** **MAIN THEOREM 2 (`drop_and_set_mario_action_preserves_R`)**:
    Inside `jrb_linked_core lp`, `eval_funcall` of
    `mario.f_drop_and_set_mario_action` with `is_R_noA_closed_Z` ALWAYS
    establishes **`ms_action_in_R bm o_ms m'`**! *)
Theorem drop_and_set_mario_action_preserves_R :
  forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap Hcall.
  destruct (jrb_core_resolves_set_mario_action_family lp Hcore) as ((bs & Hsym & Hff) & _).
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars mario.f_drop_and_set_mario_action = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  assert (Hfree_eq : m2 = m')
    by (cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf; reflexivity end).
  subst m'.
  assert (Hm0 : le1 ! mario._m = Some (Vptr bm o_ms))
    by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params mario.f_drop_and_set_mario_action] in Hb; inv Hb;
          rewrite PTree.gso by (vm_compute; discriminate); rewrite PTree.gso by (vm_compute; discriminate);
          rewrite PTree.gss; reflexivity end).
  assert (Ha0 : le1 ! mario._action = Some (Vint a))
    by (eapply (bind_setter_params_action mario.f_drop_and_set_mario_action); [vm_compute; reflexivity | eassumption]).
  assert (Harg0 : le1 ! mario._actionArg = Some argv)
    by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params mario.f_drop_and_set_mario_action] in Hb; inv Hb; rewrite PTree.gss; reflexivity end).
  set (c_drop := match fn_body mario.f_drop_and_set_mario_action with Ssequence x _ => x | _ => Sskip end).
  assert (Hbody : fn_body mario.f_drop_and_set_mario_action =
    Ssequence c_drop
      (Ssequence (Scall (Some 128%positive)
        (Evar mario._set_mario_action
          (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint] tuint cc_default))
        [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr));
         Etempvar mario._action tuint; Etempvar mario._actionArg tuint])
        (Sreturn (Some (Etempvar 128%positive tuint)))))
    by (vm_compute; reflexivity).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hbody in Hex; inv Hex end;
    [| match goal with Hc : exec_stmt _ _ _ _ _ c_drop _ _ _ _ |- _ =>
         assert (Hc_eq : exists f args, c_drop = Scall None f args) by (repeat eexists; vm_compute; reflexivity);
         destruct Hc_eq as [? [? Heq]]; rewrite Heq in Hc; inv Hc; congruence end].
  match goal with Hc : exec_stmt _ _ _ _ _ c_drop _ _ _ Out_normal |- _ =>
    assert (Hm1 : _ ! mario._m = Some (Vptr bm o_ms))
      by (exact (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Hm0));
    assert (Ha1 : _ ! mario._action = Some (Vint a))
      by (exact (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Ha0));
    assert (Harg1 : _ ! mario._actionArg = Some argv)
      by (exact (exec_stmt_preserves_temp_gen _ _ _ _ _ _ _ _ _ _ _ Hc ltac:(vm_compute; reflexivity) Harg0))
  end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Hq end;
    [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end].
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal |- _ => inv Hc end.
  match goal with Hf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hf end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hg : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hg; inv Hg end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd;
    [ match goal with H : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in H; discriminate end
    | idtac
    | match goal with H : access_mode _ = By_copy |- _ => cbn [typeof access_mode] in H; discriminate end ] end.
  rewrite Hff in *.
  match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
  match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  inv Hal0.
  match goal with H' : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => rename H' into Hal1 end; inv Hal1.
  match goal with H' : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => rename H' into Hal2 end; inv Hal2.
  match goal with H' : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H' end.
  repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in Hev end.
  rewrite Hm1, Ha1, Harg1 in *.
  repeat match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
  match goal with Htf : type_of_fundef (Internal mario.f_set_mario_action) = Tfunction _ _ _ |- _ =>
    unfold type_of_fundef, type_of_function in Htf;
    assert (Hps : fn_params mario.f_set_mario_action =
      [(mario._m, tptr (Tstruct mario._MarioState noattr)); (mario._action, tuint); (mario._actionArg, tuint)])
      by (vm_compute; reflexivity);
    rewrite Hps in Htf; inv Htf
  end.
  repeat match goal with Hsc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
    unfold sem_cast, classify_cast in Hsc; cbn in Hsc;
    try (rewrite (eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc); inv Hsc
  end.
  repeat match goal with Hsc : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
    unfold sem_cast, classify_cast in Hsc; cbn in Hsc;
    try (rewrite (eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc); inv Hsc
  end.
  match goal with Hec : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Hec into Hec0 end.
  pose proof (set_mario_action_preserves_R lp bm o_ms a _ _ _ _ _ Hcore Hcl Hwrap Hec0) as Hpost.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; exact Hpost end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClightSetMarioActionCertificate : Prop := {
  sma_resolves_family    : forall lp, jrb_linked_core lp ->
    resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action) /\
    resolves_lp lp mario._set_mario_action_moving (Internal mario.f_set_mario_action_moving) /\
    resolves_lp lp mario._set_mario_action_airborne (Internal mario.f_set_mario_action_airborne) /\
    resolves_lp lp mario._set_mario_action_submerged (Internal mario.f_set_mario_action_submerged) /\
    resolves_lp lp mario._set_mario_action_cutscene (Internal mario.f_set_mario_action_cutscene);
  sma_extra_offsets      : forall lp, jrb_linked_core lp ->
    let ce := genv_cenv (globalenv lp) in
    field_offset_of ce mario._MarioState mario._action = Some 12 /\
    field_offset_of ce mario._MarioState mario._actionState = Some 24 /\
    field_offset_of ce mario._MarioState mario._actionTimer = Some 26 /\
    field_offset_of ce mario._MarioState mario._actionArg = Some 28;
  sma_set_preserves_R    : forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
    ms_action_in_R bm o_ms m';
  sma_drop_preserves_R   : forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
    ms_action_in_R bm o_ms m'
}.

Theorem op_clight_set_mario_action_certified : OpClightSetMarioActionCertificate.
Proof.
  exact {|
    sma_resolves_family  := jrb_core_resolves_set_mario_action_family;
    sma_extra_offsets    := jrb_core_mario_action_extra_offsets;
    sma_set_preserves_R  := set_mario_action_preserves_R;
    sma_drop_preserves_R := drop_and_set_mario_action_preserves_R
  |}.
Qed.
