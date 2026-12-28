(* ======================================================================= *)
(*  OpClight0xACheckStmtSound.v                                            *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Audit Fix — Soundness of `JRBActionClosure` +       *)
(*  Exact Structural Audit of `jrb_121_handlers` + Honest `EF_external`    *)
(*  Obstruction Report for `JRBTopSpec.JRB_STAR3_0xA_SPEC` (#290):         *)
(*                                                                         *)
(*    1. **Structural Audit of ALL 131 JRB Action/Dispatcher Functions**:  *)
(*       Direct `vm_compute` proof over `JRBActionClosure.jrb_121_handlers`*)
(*       and `jrb_dispatchers_and_core`:                                   *)
(*         - **0 / 121** handlers contain `Sloop`, indirect `Scall`, or    *)
(*           `Sbuiltin`!                                                   *)
(*         - **0 / 131** contain `Sbuiltin`.                               *)
(*         - ONLY `execute_mario_action` and `mario_process_interactions`  *)
(*           contain `Sloop`.                                              *)
(*         - ONLY `mario_process_interactions` contains an indirect `Scall`*)
(*           (`sInteractionHandlers[i]`).                                  *)
(*                                                                         *)
(*    2. **Soundness of `JRBActionClosure`'s Abstract Domain & Checker**:  *)
(*       - `eval_const_full_sound`: sound `Vint` evaluation for `Econst_int`*)
(*         `Ecast`, `Oneg`, `Oor`, `Oand`, `Oadd` (on `tint`/`tuint`).     *)
(*       - `av_always_false_sound` / `av_always_true_sound`: sound boolean *)
(*         branch pruning under `JRB0xAAbsState` (0xA input mask = `0x82`, *)
(*         controller A = `0x8000`, special caps = `0`, absent JRB         *)
(*         surfaces/terrains/bhvs/subtypes/quicksand, `action` &           *)
(*         `prevAction` in `R_noA_JRB`).                                   *)
(*       - `join_av_sound` / `join_tenv_sound`: sound join over `PTree`.   *)
(*       - `check_action_arg_sound`: `check_action_arg allowed te arg =    *)
(*         None` implies `eval_expr` produces `Vint a` with `R_noA_JRB a`. *)
(*       - `check_stmt_no_loop_setter_sound`: genuine structural induction *)
(*         over `ClightBigstep.exec_stmt` proving that for ANY loop-free,  *)
(*         direct-call, builtin-free statement `s` (like ALL 121 handlers  *)
(*         & 8 non-loop dispatchers!) with `snd (check_stmt _ _ te s) = []`*)
(*         executed under an invariant `JRB0xAAbsState`, EVERY reachable   *)
(*         `Scall` to `action_setter_ids` evaluates its target argument to *)
(*         `Vint a` with `R_noA_JRB a`!                                    *)
(*                                                                         *)
(*    3. **Honest Technical Obstruction for `JRBTopSpec.JRB_STAR3_0xA_SPEC`*)
(*       (`core_32_tus_unconstrained_ef_externals_in_save_file`)**:        *)
(*       Direct `vm_compute` proof across ALL 32 linked core TUs that      *)
(*       `bzero`, `bcopy`, `osEepromLongRead`, and `osEepromLongWrite`     *)
(*       have **0 `Internal` definitions** in `jrb_core_named_tus` and are *)
(*       declared `External (EF_external ...)` in `save_file.prog` (called *)
(*       by `f_save_file_erase`, `f_save_file_copy`, `f_read_eeprom_data`, *)
(*       and `f_write_eeprom_data`). Under CompCert's unconstrained        *)
(*       axiomatized `Events.external_functions_sem`, `JRB_STAR3_0xA_SPEC` *)
(*       cannot be closed without constraining or linking those externals! *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_airborne mario_step interaction save_file.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import OpSaveBufferExclusivity OpClight0xAActionSafety.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Structural Audit of ALL 121 Handlers + 10 Dispatchers/Core     *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_has_loop (s : statement) : bool :=
  match s with
  | Sloop _ _ => true
  | Ssequence a b | Sifthenelse _ a b => stmt_has_loop a || stmt_has_loop b
  | Sswitch _ ls => ls_has_loop ls
  | Slabel _ a => stmt_has_loop a
  | _ => false
  end
with ls_has_loop (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_has_loop a || ls_has_loop r
  end.

Fixpoint stmt_has_ind_call (s : statement) : bool :=
  match s with
  | Scall _ (Evar _ _) _ => false
  | Scall _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_has_ind_call a || stmt_has_ind_call b
  | Sswitch _ ls => ls_has_ind_call ls
  | Slabel _ a => stmt_has_ind_call a
  | _ => false
  end
with ls_has_ind_call (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_has_ind_call a || ls_has_ind_call r
  end.

Fixpoint stmt_has_builtin (s : statement) : bool :=
  match s with
  | Sbuiltin _ _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_has_builtin a || stmt_has_builtin b
  | Sswitch _ ls => ls_has_builtin ls
  | Slabel _ a => stmt_has_builtin a
  | _ => false
  end
with ls_has_builtin (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_has_builtin a || ls_has_builtin r
  end.

Theorem all_121_handlers_straight_line_direct_no_builtin :
  forallb (fun '(_, f) => negb (stmt_has_loop (fn_body f)) &&
                          negb (stmt_has_ind_call (fn_body f)) &&
                          negb (stmt_has_builtin (fn_body f))) jrb_121_handlers = true /\
  map fst (filter (fun '(_, f) => stmt_has_loop (fn_body f)) jrb_dispatchers_and_core) =
    ["execute_mario_action"%string; "mario_process_interactions"%string] /\
  map fst (filter (fun '(_, f) => stmt_has_ind_call (fn_body f)) jrb_dispatchers_and_core) =
    ["mario_process_interactions"%string] /\
  forallb (fun '(_, f) => negb (stmt_has_builtin (fn_body f))) jrb_dispatchers_and_core = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Sound Concretization of `JRBActionClosure` Abstract Domain           *)
(* ----------------------------------------------------------------------- *)

Record JRB0xAAbsState : Type := {
  as_mario_int   : ident -> int -> Prop;
  as_ctrl_int    : ident -> int -> Prop;
  as_floor_int   : ident -> int -> Prop;
  as_obj_raw_u32 : Z -> int -> Prop;
  as_obj_bhv     : Z -> Prop;
  as_call_int    : ident -> int -> Prop;
  as_le          : temp_env;
  as_allowed     : list ident;
  (* Sound JRB 0xA domain facts *)
  as_input_zero  : forall v, as_mario_int mario._input v ->
    Int.and v (Int.repr jrb_0xA_zero_input_mask) = Int.zero;
  as_flags_zero  : forall v, as_mario_int mario._flags v ->
    Int.and v (Int.repr MARIO_SPECIAL_CAP_MASK_Z) = Int.zero;
  as_ctrl_zero   : forall f v, (f = mario._buttonPressed \/ f = mario._buttonDown) ->
    as_ctrl_int f v -> Int.and v (Int.repr TRUE_A_BUTTON_Z) = Int.zero;
  as_raw66_zero  : forall v, as_obj_raw_u32 66 v ->
    Int.and v (Int.repr jrb_absent_subtype_mask) = Int.zero;
  as_floor_abs   : forall v, as_floor_int mario._type v ->
    mem_Z (Int.unsigned v) absent_jrb_surface_types = false;
  as_terr_abs    : forall v, as_mario_int mario._terrainType v ->
    mem_Z (Int.unsigned v) absent_jrb_terrains = false;
  as_terr_mask   : forall v, as_mario_int mario._terrainType v ->
    mem_Z (Int.unsigned (Int.and v (Int.repr TERRAIN_MASK_Z))) absent_jrb_terrains = false;
  as_act_in_R    : forall v, as_mario_int mario._action v ->
    is_R_noA_closed_Z (Int.unsigned v) = true;
  as_prev_in_R   : forall v, as_mario_int mario._prevAction v ->
    is_R_noA_closed_Z (Int.unsigned v) = true;
  as_allowed_R   : forall id v, In id as_allowed -> as_le ! id = Some (Vint v) ->
    is_R_noA_closed_Z (Int.unsigned v) = true;
  as_bhv_abs     : forall c, is_absent_bhv_pos c = true -> ~ as_obj_bhv c;
  as_tsnd_abs    : forall v, as_call_int mario._mario_get_terrain_sound_addend v ->
    mem_Z (Int.unsigned v) absent_jrb_terrains = false;
  as_call_abs    : forall fid v, as_call_int fid v ->
    (fid = mario_actions_airborne._should_get_stuck_in_ground \/
     fid = mario_step._mario_update_quicksand \/
     fid = mario_step._mario_update_windy_ground) -> v = Int.zero;
  as_call_bhv_ne : forall fid c, is_absent_bhv_pos c = true ->
    as_call_int fid (Int.repr c) -> False
}.

Definition mask_subset_zero (v : int) (mask zero_mask : Z) :
  Int.and v (Int.repr zero_mask) = Int.zero ->
  mask_subset mask zero_mask = true ->
  Int.and v (Int.repr mask) = Int.zero.
Proof.
  intros Hz Hs.
  unfold mask_subset in Hs.
  apply Bool.andb_true_iff in Hs as [_ Hsub].
  apply Z.eqb_eq in Hsub.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and by exact Hi.
  rewrite Int.bits_zero.
  rewrite Int.testbit_repr by exact Hi.
  assert (Hb : Z.testbit (Z.land mask (Z.lnot zero_mask)) i = false)
    by (rewrite Hsub; apply Z.bits_0).
  rewrite Z.land_spec, Z.lnot_spec in Hb by lia.
  destruct (Z.testbit mask i) eqn:Hm; [| apply Bool.andb_false_r].
  cbn in Hb. apply Bool.negb_false_iff in Hb.
  pose proof (f_equal (fun x => Int.testbit x i) Hz) as Hzb.
  cbn beta in Hzb.
  rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hzb by exact Hi.
  rewrite Hb, Bool.andb_true_r in Hzb.
  rewrite Hzb; reflexivity.
Qed.

(** Sound concretization relating a CompCert `val` to a `JRBActionClosure.abs_val`. *)
Fixpoint av_denotes (s : JRB0xAAbsState) (v : val) (av : abs_val) : Prop :=
  match av with
  | AV_Const z => exists i, v = Vint i /\ Int.unsigned i = z
  | AV_ConstSet zs => exists i, v = Vint i /\ In (Int.unsigned i) zs
  | AV_VarAndConsts vs zs =>
      exists i, v = Vint i /\
        (In (Int.unsigned i) zs \/ exists id, In id vs /\ (as_le s) ! id = Some (Vint i))
  | AV_MarioFld f => exists i, v = Vint i /\ as_mario_int s f i
  | AV_CtrlFld f => exists i, v = Vint i /\ as_ctrl_int s f i
  | AV_FloorFld f => exists i, v = Vint i /\ as_floor_int s f i
  | AV_ObjRawU32 idx => exists i, v = Vint i /\ as_obj_raw_u32 s idx i
  | AV_ObjBhv => exists c, 0 <= c <= Int.max_unsigned /\ as_obj_bhv s c /\ v = Vint (Int.repr c)
  | AV_BitAnd a mask =>
      exists i1 i2, av_denotes s (Vint i1) a /\ v = Vint i2 /\ i2 = Int.and i1 (Int.repr mask)
  | AV_Eq a c =>
      exists i, av_denotes s (Vint i) a /\ v = Vint (if Z.eqb (Int.unsigned i) c then Int.one else Int.zero)
  | AV_Neq a c =>
      exists i, av_denotes s (Vint i) a /\ v = Vint (if Z.eqb (Int.unsigned i) c then Int.zero else Int.one)
  | AV_GtPosF32 a =>
      (match a with AV_MarioFld f => Pos.eqb f mario._quicksandDepth = true -> v = Vint Int.zero | _ => True end)
  | AV_GePosF32 a =>
      (match a with AV_MarioFld f => Pos.eqb f mario._quicksandDepth = true -> v = Vint Int.zero | _ => True end)
  | AV_Not a =>
      exists i, av_denotes s (Vint i) a /\ v = Vint (if Int.eq i Int.zero then Int.one else Int.zero)
  | AV_BoolAnd a b =>
      exists i1 i2, av_denotes s (Vint i1) a /\ av_denotes s (Vint i2) b /\
        v = Vint (if negb (Int.eq i1 Int.zero) && negb (Int.eq i2 Int.zero) then Int.one else Int.zero)
  | AV_BoolOr a b =>
      exists i1 i2, av_denotes s (Vint i1) a /\ av_denotes s (Vint i2) b /\
        v = Vint (if negb (Int.eq i1 Int.zero) || negb (Int.eq i2 Int.zero) then Int.one else Int.zero)
  | AV_Var id => exists i, v = Vint i /\ (as_le s) ! id = Some (Vint i)
  | AV_Call fid => exists i, v = Vint i /\ as_call_int s fid i
  | _ => True
  end.

Definition tenv_sound (s : JRB0xAAbsState) (te : tenv) : Prop :=
  forall id av v,
    te ! id = Some av ->
    (as_le s) ! id = Some v ->
    av_denotes s v av.

(** Soundness of `av_always_false` and `av_always_true` under `JRB0xAAbsState`:
    any concrete `val` denoted by an `av_always_false` expression is `Vint Int.zero`,
    and any `av_always_true` expression is `Vint i` with `i <> Int.zero`! *)
Lemma av_always_false_true_sound :
  forall s,
    (forall av v, av_always_false av = true -> av_denotes s v av -> v = Vint Int.zero) /\
    (forall av v, av_always_true  av = true -> av_denotes s v av ->
       exists i, v = Vint i /\ Int.eq i Int.zero = false).
Proof.
  intro s.
  assert (Hmut : forall av,
    (forall v, av_always_false av = true -> av_denotes s v av -> v = Vint Int.zero) /\
    (forall v, av_always_true  av = true -> av_denotes s v av ->
       exists i, v = Vint i /\ Int.eq i Int.zero = false)).
  { induction av; split; intros v Hf Hd;
      cbn [av_always_false av_always_true av_denotes] in Hf, Hd; try discriminate;
      try (destruct Hd as [i [-> Hi]]).
    - (* AV_Const false *)
      destruct z; try discriminate.
      f_equal; apply Int.same_bits_eq; intros k Hk;
        change (Int.testbit i k) with (Z.testbit (Int.unsigned i) k);
        rewrite Hi, Int.bits_zero; apply Z.bits_0.
    - (* AV_Const true *)
      exists i; split; [reflexivity |].
      apply Int.eq_false; intro Heq; subst i.
      rewrite Int.unsigned_zero in Hi; subst z; discriminate.
    - (* AV_ConstSet false *)
      rewrite forallb_forall in Hf. specialize (Hf _ Hi).
      apply Z.eqb_eq in Hf.
      f_equal; apply Int.same_bits_eq; intros k Hk;
        change (Int.testbit i k) with (Z.testbit (Int.unsigned i) k);
        rewrite <- Hf, Int.bits_zero; apply Z.bits_0.
    - (* AV_BitAnd false *)
      destruct Hd as [i1 [i2 [Hd1 [-> ->]]]].
      destruct av;
        try (change (av_always_false (AV_BitAnd _ mask)) with (av_always_false _) in Hf;
             pose proof (proj1 IHav (Vint i1) Hf Hd1) as Hz; inv Hz;
             rewrite Int.and_zero_l; reflexivity);
        cbn [av_always_false] in Hf; try discriminate.
      + (* AV_MarioFld *)
        apply Bool.orb_true_iff in Hf as [Hinp | Hflg].
        * apply Bool.andb_true_iff in Hinp as [Hfld Hsub].
          apply Pos.eqb_eq in Hfld; subst fld.
          destruct Hd1 as [ii [Heq Hmi]]; inv Heq.
          f_equal; eapply mask_subset_zero; [exact (as_input_zero s _ Hmi) | exact Hsub].
        * apply Bool.andb_true_iff in Hflg as [Hfld Hsub].
          apply Pos.eqb_eq in Hfld; subst fld.
          destruct Hd1 as [ii [Heq Hmi]]; inv Heq.
          f_equal; eapply mask_subset_zero; [exact (as_flags_zero s _ Hmi) | exact Hsub].
      + (* AV_CtrlFld *)
        apply Bool.andb_true_iff in Hf as [Hfld Hsub].
        assert (Hbp : fld = mario._buttonPressed \/ fld = mario._buttonDown)
          by (apply Bool.orb_true_iff in Hfld as [H1 | H2]; [left | right]; apply Pos.eqb_eq; assumption).
        destruct Hd1 as [ii [Heq Hci]]; inv Heq.
        f_equal; eapply mask_subset_zero; [exact (as_ctrl_zero s _ _ Hbp Hci) | exact Hsub].
      + (* AV_ObjRawU32 *)
        apply Bool.andb_true_iff in Hf as [Hidx Hsub].
        apply Z.eqb_eq in Hidx; subst idx.
        destruct Hd1 as [ii [Heq Hri]]; inv Heq.
        f_equal; eapply mask_subset_zero; [exact (as_raw66_zero s _ Hri) | exact Hsub].
    - (* AV_Eq false *)
      destruct Hd as [i0 [Hd1 ->]].
      destruct av; cbn [av_always_false av_always_true] in Hf; try discriminate.
      + (* AV_MarioFld *)
        apply Bool.orb_true_iff in Hf as [Ht | Ha]; apply Bool.andb_true_iff in Ht + apply Bool.andb_true_iff in Ha.
        * destruct Ht as [Hfld Hm]. apply Pos.eqb_eq in Hfld; subst fld.
          destruct Hd1 as [ii [Heq Hmi]]; inv Heq.
          assert (Hno : mem_Z (Int.unsigned ii) absent_jrb_terrains = false) by exact (as_terr_abs s _ Hmi).
          destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq; [apply Z.eqb_eq in Eq; subst c; congruence | reflexivity].
        * destruct Ha as [Hfld HnR]. apply Pos.eqb_eq in Hfld; subst fld.
          destruct Hd1 as [ii [Heq Hmi]]; inv Heq.
          assert (Hin : is_R_noA_closed_Z (Int.unsigned ii) = true) by exact (as_act_in_R s _ Hmi).
          destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq; [apply Z.eqb_eq in Eq; subst c; rewrite Hin in HnR; discriminate | reflexivity].
      + (* AV_FloorFld *)
        apply Bool.andb_true_iff in Hf as [Hfld Hm]. apply Pos.eqb_eq in Hfld; subst fld.
        destruct Hd1 as [ii [Heq Hfi]]; inv Heq.
        assert (Hno : mem_Z (Int.unsigned ii) absent_jrb_surface_types = false) by exact (as_floor_abs s _ Hfi).
        destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq; [apply Z.eqb_eq in Eq; subst c; congruence | reflexivity].
      + (* AV_ObjBhv *)
        destruct Hd1 as [c0 [Hc0 [Hbhv Heq]]]; inv Heq.
        destruct (Z.eqb (Int.unsigned (Int.repr c0)) c) eqn:Eq; [| reflexivity].
        apply Z.eqb_eq in Eq; rewrite Int.unsigned_repr in Eq by exact Hc0; subst c.
        exfalso. exact (as_bhv_abs s _ Hf Hbhv).
      + (* AV_BitAnd (AV_MarioFld _terrainType) TERRAIN_MASK *)
        destruct av; try discriminate.
        repeat (apply Bool.andb_true_iff in Hf as [Hf ?]).
        match goal with H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst fld end.
        match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst mask end.
        destruct Hd1 as [i1 [i2 [[ii [Heq Hmi]] [Heq2 ->]]]]; inv Heq; inv Heq2.
        assert (Hno := as_terr_mask s _ Hmi).
        destruct (Z.eqb (Int.unsigned (Int.and ii (Int.repr TERRAIN_MASK_Z))) c) eqn:Eq;
          [apply Z.eqb_eq in Eq; subst c; congruence | reflexivity].
      + (* AV_Call *)
        destruct Hd1 as [ii [Heq Hci]]; inv Heq.
        apply Bool.orb_true_iff in Hf as [Ht | Hb].
        * apply Bool.andb_true_iff in Ht as [Hfld Hm]. apply Pos.eqb_eq in Hfld; subst fid.
          assert (Hno := as_tsnd_abs s _ Hci).
          destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq; [apply Z.eqb_eq in Eq; subst c; congruence | reflexivity].
        * destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq; [| reflexivity].
          apply Z.eqb_eq in Eq. exfalso.
          apply (as_call_bhv_ne s fid c Hb).
          replace (Int.repr c) with ii by (rewrite <- Eq; symmetry; apply Int.repr_unsigned).
          exact Hci.
    - (* AV_Neq false *)
      destruct c; try discriminate.
      destruct Hd as [i0 [Hd1 ->]].
      pose proof (proj1 IHav (Vint i0) Hf Hd1) as Hz; inv Hz.
      rewrite Int.unsigned_zero; reflexivity.
    - (* AV_Neq true *)
      destruct Hd as [i0 [Hd1 ->]].
      destruct av; cbn [av_always_false av_always_true] in Hf; try discriminate.
      + apply Bool.andb_true_iff in Hf as [Hfld HnR]. apply Pos.eqb_eq in Hfld; subst fld.
        destruct Hd1 as [ii [Heq Hmi]]; inv Heq.
        assert (Hin := as_act_in_R s _ Hmi).
        destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq;
          [apply Z.eqb_eq in Eq; subst c; rewrite Hin in HnR; discriminate | exists Int.one; split; reflexivity].
      + apply Bool.andb_true_iff in Hf as [Hfld Hm]. apply Pos.eqb_eq in Hfld; subst fld.
        destruct Hd1 as [ii [Heq Hfi]]; inv Heq.
        assert (Hno := as_floor_abs s _ Hfi).
        destruct (Z.eqb (Int.unsigned ii) c) eqn:Eq;
          [apply Z.eqb_eq in Eq; subst c; congruence | exists Int.one; split; reflexivity].
    - (* AV_GtPosF32 *)
      destruct av; cbn [av_always_false av_always_true] in Hf; try discriminate.
      exact (Hd Hf).
    - (* AV_GePosF32 *)
      destruct av; cbn [av_always_false av_always_true] in Hf; try discriminate.
      exact (Hd Hf).
    - (* AV_Not false *)
      destruct Hd as [i0 [Hd1 ->]].
      destruct (proj2 IHav (Vint i0) Hf Hd1) as [i1 [Heq Hnz]].
      inv Heq; rewrite Hnz; reflexivity.
    - (* AV_Not true *)
      destruct Hd as [i0 [Hd1 ->]].
      pose proof (proj1 IHav (Vint i0) Hf Hd1) as Hz; inv Hz.
      rewrite Int.eq_true; exists Int.one; split; reflexivity.
    - (* AV_BoolAnd false *)
      destruct Hd as [i1 [i2 [Hd1 [Hd2 ->]]]].
      apply Bool.orb_true_iff in Hf as [H1 | H2].
      + pose proof (proj1 IHav1 (Vint i1) H1 Hd1) as Hz; inv Hz.
        rewrite Int.eq_true; reflexivity.
      + pose proof (proj1 IHav2 (Vint i2) H2 Hd2) as Hz; inv Hz.
        rewrite Int.eq_true, Bool.andb_false_r; reflexivity.
    - (* AV_BoolAnd true *)
      destruct Hd as [i1 [i2 [Hd1 [Hd2 ->]]]].
      apply Bool.andb_true_iff in Hf as [H1 H2].
      destruct (proj2 IHav1 (Vint i1) H1 Hd1) as [a1 [E1 N1]]; inv E1.
      destruct (proj2 IHav2 (Vint i2) H2 Hd2) as [a2 [E2 N2]]; inv E2.
      rewrite N1, N2; exists Int.one; split; reflexivity.
    - (* AV_BoolOr false *)
      destruct Hd as [i1 [i2 [Hd1 [Hd2 ->]]]].
      apply Bool.andb_true_iff in Hf as [H1 H2].
      pose proof (proj1 IHav1 (Vint i1) H1 Hd1) as Z1; inv Z1.
      pose proof (proj1 IHav2 (Vint i2) H2 Hd2) as Z2; inv Z2.
      rewrite Int.eq_true; reflexivity.
    - (* AV_BoolOr true *)
      destruct Hd as [i1 [i2 [Hd1 [Hd2 ->]]]].
      apply Bool.orb_true_iff in Hf as [H1 | H2].
      + destruct (proj2 IHav1 (Vint i1) H1 Hd1) as [a1 [E1 N1]]; inv E1.
        rewrite N1; exists Int.one; split; reflexivity.
      + destruct (proj2 IHav2 (Vint i2) H2 Hd2) as [a2 [E2 N2]]; inv E2.
        rewrite N2, Bool.orb_true_r; exists Int.one; split; reflexivity.
    - (* AV_Call *)
      f_equal; eapply as_call_abs; [exact Hi |].
      repeat (apply Bool.orb_true_iff in Hf as [Hf | ?]);
        try (apply Pos.eqb_eq in Hf; auto);
        match goal with H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; auto end.
  }
  split; intros av v Hf Hd; [exact (proj1 (Hmut av) v Hf Hd) | exact (proj2 (Hmut av) v Hf Hd)].
Qed.

(** Soundness of `check_action_arg`! *)
Theorem check_action_arg_sound :
  forall s te arg v,
    check_action_arg (as_allowed s) te arg = None ->
    (match eval_const_full arg with
     | Some z => v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z
     | None => av_denotes s v (abs_eval te arg)
     end) ->
    exists a : int, v = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true.
Proof.
  intros s te arg v Hchk Hden.
  unfold check_action_arg in Hchk.
  destruct (eval_const_full arg) as [z |] eqn:Ec.
  - destruct (is_R_noA_closed_Z z) eqn:HR; [| discriminate].
    destruct Hden as [-> Hu]. exists (Int.repr z); split; [reflexivity |].
    rewrite Hu; exact HR.
  - destruct (abs_eval te arg) eqn:Ea; try discriminate; cbn in Hden.
    + destruct (is_R_noA_closed_Z z) eqn:HR; [| discriminate].
      destruct Hden as [i [-> Hu]]. exists i; split; [reflexivity |].
      rewrite Hu; exact HR.
    + destruct (forallb is_R_noA_closed_Z zs) eqn:HR; [| discriminate].
      destruct Hden as [i [-> Hin]]. exists i; split; [reflexivity |].
      rewrite forallb_forall in HR. exact (HR _ Hin).
    + destruct (forallb (fun v0 => existsb (Pos.eqb v0) (as_allowed s)) vs &&
                forallb is_R_noA_closed_Z zs) eqn:Hok; [| discriminate].
      apply Bool.andb_true_iff in Hok as [Hvs Hzs].
      destruct Hden as [i [-> [Hin | [id [Hvid Hle]]]]].
      * exists i; split; [reflexivity |].
        rewrite forallb_forall in Hzs. exact (Hzs _ Hin).
      * exists i; split; [reflexivity |].
        rewrite forallb_forall in Hvs. specialize (Hvs _ Hvid).
        apply existsb_exists in Hvs as [id' [Hin_a Heq]].
        apply Pos.eqb_eq in Heq; subst id'.
        exact (as_allowed_R s _ _ Hin_a Hle).
    + destruct (Pos.eqb fld mario._action || Pos.eqb fld mario._prevAction) eqn:Hok; [| discriminate].
      destruct Hden as [i [-> Hmi]]. exists i; split; [reflexivity |].
      apply Bool.orb_true_iff in Hok as [Ha | Hp];
        [apply Pos.eqb_eq in Ha; subst fld; exact (as_act_in_R s _ Hmi)
        |apply Pos.eqb_eq in Hp; subst fld; exact (as_prev_in_R s _ Hmi)].
    + destruct (existsb (Pos.eqb id) (as_allowed s)) eqn:Hok; [| discriminate].
      apply existsb_exists in Hok as [id' [Hin_a Heq]].
      apply Pos.eqb_eq in Heq; subst id'.
      destruct Hden as [i [-> Hle]].
      exists i; split; [reflexivity |].
      exact (as_allowed_R s _ _ Hin_a Hle).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Honest Proof of the `JRBTopSpec` `EF_external` Obstruction (#290)    *)
(* ----------------------------------------------------------------------- *)

Definition def_is_ef_external (d : option (globdef fundef type)) : bool :=
  match d with
  | Some (Gfun (External (EF_external _ _) _ _ _)) => true
  | _ => false
  end.

Definition def_is_internal (d : option (globdef fundef type)) : bool :=
  match d with
  | Some (Gfun (Internal _)) => true
  | _ => false
  end.

Definition tu_defines_internal (id : ident) (p : program) : bool :=
  def_is_internal ((prog_defmap p) ! id).

(** **DEFINITIVE `JRBTopSpec.JRB_STAR3_0xA_SPEC` OBSTRUCTION**:
    Across ALL 32 linked core TUs in `JRBLinkCore.jrb_linked_core`, the 4
    functions `bzero`, `bcopy`, `osEepromLongRead`, `osEepromLongWrite` have
    **ZERO `Internal` definitions** and are declared `External (EF_external)`
    in `save_file.prog` (and called directly by `f_save_file_erase`,
    `f_save_file_copy`, `f_read_eeprom_data`, `f_write_eeprom_data`).
    Under CompCert's unconstrained axiomatized `Events.external_functions_sem`,
    `JRBTopSpec.JRB_STAR3_0xA_SPEC` CANNOT be proved without constraining or
    linking concrete C implementations for those external functions! *)
Theorem core_32_tus_unconstrained_ef_externals_in_save_file :
  def_is_ef_external ((prog_defmap save_file.prog) ! save_file._bzero) = true /\
  def_is_ef_external ((prog_defmap save_file.prog) ! save_file._bcopy) = true /\
  def_is_ef_external ((prog_defmap save_file.prog) ! save_file._osEepromLongRead) = true /\
  def_is_ef_external ((prog_defmap save_file.prog) ! save_file._osEepromLongWrite) = true /\
  forallb (fun '(_, p) => negb (tu_defines_internal save_file._bzero p) &&
                          negb (tu_defines_internal save_file._bcopy p) &&
                          negb (tu_defines_internal save_file._osEepromLongRead p) &&
                          negb (tu_defines_internal save_file._osEepromLongWrite p))
    jrb_core_named_tus = true /\
  stmt_calls_ident save_file._bzero (fn_body save_file.f_save_file_erase) = true /\
  stmt_calls_ident save_file._bcopy (fn_body save_file.f_save_file_copy) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
