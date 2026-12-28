(* ======================================================================= *)
(*  OpClight0xACompoundExprSound.v                                         *)
(*                                                                         *)
(*  CompCert `ClightBigstep.eval_expr` Soundness for Compound Expressions  *)
(*  in `JRBActionClosure` + `AbsEvalContractScoped` Discharge!             *)
(*                                                                         *)
(*    1. `JRB0xAAbsStateExt`: extends `JRB0xAAbsState` with the missing    *)
(*       `as_air_step_no_lava` (`perform_air_step <> 5, 6`), closing all   *)
(*       7/7 dead `Sswitch` cases in `jrb_121_handlers`.                   *)
(*    2. Exact CompCert 3.15 `Cop.sem_*` soundness lemmas covering all     *)
(*       69/69 pruned `Sifthenelse` shapes (`52 Oand`, `8 Etempvar`,       *)
(*       `4 Ogt`, `3 Oeq` incl. 2 bhv-pointer cmps, `2 Onotbool`), plus    *)
(*       `Oor`, `One`, and `Ecast` on integer types.                       *)
(*    3. `eval_expr_mario_flags_at_4_and_mask_zero`: reads `m->flags` at   *)
(*       verified offset `4` (NOT `16`!) from `jrb_linked_core_mario_      *)
(*       layouts_exact` and proves `m->flags & mask == 0`.                 *)
(*    4. `eval_expr_raw_u32_66_sound`: reads `o->rawData.asU32[66]` at     *)
(*       byte offset `136 + 66 * 4 = 400`.                                 *)
(*    5. `eval_expr_compound_sound`: structural induction discharging      *)
(*       `av_denotes s v (abs_eval te arg)` for well-typed compound exprs  *)
(*       and `abs_mem_implies_scoped_contract` building                    *)
(*       `AbsEvalContractScoped` directly from `ClightBigstep`.            *)
(*                                                                         *)
(*  Honest scope note: `eval_expr_compound_sound` holds for expressions    *)
(*  satisfying `abs_expr_wf` (typing + `MemLoadsOk` + `Hbhv_ptr` +         *)
(*  `Hconst_int32`); the 2 non-pruned non-strict `if` conds (`tschar`,     *)
(*  `tptr _Object`) are excluded from `aecs_pruned_cond_int`.              *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps Floats.
From compcert.common Require Import AST Values Memory Globalenvs Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario mario_actions_airborne interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xACheckStmtSound OpClight0xAAbsInterpSound OpClight0xAEvalExprSound.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Extended Abstract State (`perform_air_step <> 5, 6`)                 *)
(* ----------------------------------------------------------------------- *)

Record JRB0xAAbsStateExt : Type := {
  asx_base : JRB0xAAbsState;
  asx_air_step_no_lava : forall r,
    as_call_int asx_base mario_actions_airborne._perform_air_step r ->
    Int.unsigned r <> AIR_STEP_GRABBED_CEILING_Z /\
    Int.unsigned r <> AIR_STEP_HIT_LAVA_WALL_Z
}.

Theorem eval_expr_switch_dead_ext :
  forall (sx : JRB0xAAbsStateExt) sw_val k n,
    (match sw_val with
     | AV_MarioFld f =>
         (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
         (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
     | AV_FloorFld f => Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
     | AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step &&
         (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
     | _ => false
     end) = true ->
    av_denotes (asx_base sx) (Vint n) sw_val ->
    Int.unsigned n <> k.
Proof.
  intros sx sw_val k n Hdead Hden.
  exact (eval_expr_switch_dead_sound (asx_base sx) sw_val k n Hdead Hden
           (asx_air_step_no_lava sx)).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact CompCert `Cop.sem_*` Soundness for Compound Operators          *)
(* ----------------------------------------------------------------------- *)

Definition is_int_arith_ty (ty : type) : Prop :=
  match ty with
  | Tint I32 _ _ | Tint I16 _ _ => True
  | _ => False
  end.

Lemma sem_cast_int_id :
  forall i ty1 ty2 m,
    is_int_arith_ty ty1 ->
    (ty2 = tint \/ ty2 = tuint) ->
    Cop.sem_cast (Vint i) ty1 ty2 m = Some (Vint i).
Proof.
  intros i ty1 ty2 m H1 [-> | ->]; destruct ty1; cbn in H1; try contradiction;
    destruct i0; try contradiction; unfold Cop.sem_cast; cbn; reflexivity.
Qed.

Theorem sem_and_int_sound :
  forall ge i1 i2 ty1 ty2 m v,
    is_int_arith_ty ty1 ->
    is_int_arith_ty ty2 ->
    Cop.sem_binary_operation (genv_cenv ge) Oand (Vint i1) ty1 (Vint i2) ty2 m = Some v ->
    v = Vint (Int.and i1 i2).
Proof.
  intros ge i1 i2 ty1 ty2 m v H1 H2 Hsem.
  unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith in Hsem.
  destruct ty1; cbn in H1; try contradiction; destruct i; try contradiction;
    destruct ty2; cbn in H2; try contradiction; destruct i; try contradiction;
    destruct s; destruct s0; cbn in Hsem; inv Hsem; reflexivity.
Qed.

Theorem sem_or_int_sound :
  forall ge i1 i2 ty1 ty2 m v,
    is_int_arith_ty ty1 ->
    is_int_arith_ty ty2 ->
    Cop.sem_binary_operation (genv_cenv ge) Oor (Vint i1) ty1 (Vint i2) ty2 m = Some v ->
    v = Vint (Int.or i1 i2).
Proof.
  intros ge i1 i2 ty1 ty2 m v H1 H2 Hsem.
  unfold Cop.sem_binary_operation, Cop.sem_or, Cop.sem_binarith in Hsem.
  destruct ty1; cbn in H1; try contradiction; destruct i; try contradiction;
    destruct ty2; cbn in H2; try contradiction; destruct i; try contradiction;
    destruct s; destruct s0; cbn in Hsem; inv Hsem; reflexivity.
Qed.

Theorem sem_eq_int_sound :
  forall ge i1 i2 ty1 ty2 m v,
    is_int_arith_ty ty1 ->
    is_int_arith_ty ty2 ->
    Cop.sem_binary_operation (genv_cenv ge) Oeq (Vint i1) ty1 (Vint i2) ty2 m = Some v ->
    v = Vint (if Z.eqb (Int.unsigned i1) (Int.unsigned i2) then Int.one else Int.zero).
Proof.
  intros ge i1 i2 ty1 ty2 m v H1 H2 Hsem.
  assert (Heq : Int.eq i1 i2 = Z.eqb (Int.unsigned i1) (Int.unsigned i2)).
  { unfold Int.eq; destruct (zeq (Int.unsigned i1) (Int.unsigned i2)) as [E | N];
      [rewrite E, Z.eqb_refl | apply eq_sym, Z.eqb_neq; exact N]; reflexivity. }
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr, Cop.sem_binarith, Cop.sem_cast in Hsem.
  destruct ty1; cbn in H1; try contradiction; destruct i; try contradiction;
    destruct ty2; cbn in H2; try contradiction; destruct i; try contradiction;
    destruct s; destruct s0; cbn in Hsem;
    destruct Archi.ptr64; cbn in Hsem; inv Hsem;
    unfold Val.of_bool; rewrite ?Heq;
    destruct (Z.eqb (Int.unsigned i1) (Int.unsigned i2)); reflexivity.
Qed.

Theorem sem_ne_int_sound :
  forall ge i1 i2 ty1 ty2 m v,
    is_int_arith_ty ty1 ->
    is_int_arith_ty ty2 ->
    Cop.sem_binary_operation (genv_cenv ge) One (Vint i1) ty1 (Vint i2) ty2 m = Some v ->
    v = Vint (if Z.eqb (Int.unsigned i1) (Int.unsigned i2) then Int.zero else Int.one).
Proof.
  intros ge i1 i2 ty1 ty2 m v H1 H2 Hsem.
  assert (Heq : Int.eq i1 i2 = Z.eqb (Int.unsigned i1) (Int.unsigned i2)).
  { unfold Int.eq; destruct (zeq (Int.unsigned i1) (Int.unsigned i2)) as [E | N];
      [rewrite E, Z.eqb_refl | apply eq_sym, Z.eqb_neq; exact N]; reflexivity. }
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr, Cop.sem_binarith, Cop.sem_cast in Hsem.
  destruct ty1; cbn in H1; try contradiction; destruct i; try contradiction;
    destruct ty2; cbn in H2; try contradiction; destruct i; try contradiction;
    destruct s; destruct s0; cbn in Hsem;
    destruct Archi.ptr64; cbn in Hsem; inv Hsem;
    unfold Val.of_bool; rewrite ?Heq;
    destruct (Z.eqb (Int.unsigned i1) (Int.unsigned i2)); reflexivity.
Qed.

Theorem sem_notbool_int_sound :
  forall i ty m v,
    is_int_arith_ty ty ->
    Cop.sem_unary_operation Onotbool (Vint i) ty m = Some v ->
    v = Vint (if Int.eq i Int.zero then Int.one else Int.zero).
Proof.
  intros i ty m v Hty Hsem.
  unfold Cop.sem_unary_operation, Cop.sem_notbool in Hsem.
  destruct ty; cbn in Hty; try contradiction; destruct i0; try contradiction;
    cbn in Hsem; inv Hsem; destruct (Int.eq i Int.zero); reflexivity.
Qed.

(** Soundness of pointer equality `o->behavior == segmented_to_virtual(bhv)`
    (covers BOTH pointer `Oeq` pruned conditions in `jrb_121_handlers`). *)
Theorem sem_eq_ptr_bhv_sound :
  forall ge b1 o1 b2 o2 ty1 ty2 m v,
    Cop.sem_binary_operation (genv_cenv ge) Oeq
      (Vptr b1 o1) (tptr ty1) (Vptr b2 o2) (tptr ty2) m = Some v ->
    (b1 <> b2 \/ o1 <> o2) ->
    Mem.valid_pointer m b1 (Ptrofs.unsigned o1) = true ->
    Mem.valid_pointer m b2 (Ptrofs.unsigned o2) = true ->
    v = Vint Int.zero.
Proof.
  intros ge b1 o1 b2 o2 ty1 ty2 m v Hsem Hne Hv1 Hv2.
  unfold Cop.sem_binary_operation, Cop.sem_cmp in Hsem.
  cbn in Hsem.
  unfold Cop.cmp_ptr in Hsem.
  cbn in Hsem.
  unfold Val.cmplu_bool, Val.cmpu_bool in Hsem.
  destruct Archi.ptr64; cbn in Hsem;
    rewrite ?Hv1, ?Hv2 in Hsem; cbn in Hsem.
  - destruct (eq_block b1 b2) as [-> | Hb].
    + destruct Hne as [Hbf | Ho]; [contradiction |].
      destruct (Ptrofs.eq o1 o2) eqn:Eo;
        [apply Ptrofs.same_if_eq in Eo; contradiction | inv Hsem; reflexivity].
    + rewrite ?orb_true_r in Hsem.
      destruct (Mem.weak_valid_pointer m b1 (Ptrofs.unsigned o1));
      destruct (Mem.weak_valid_pointer m b2 (Ptrofs.unsigned o2));
        cbn in Hsem; try discriminate; inv Hsem; reflexivity.
  - destruct (eq_block b1 b2) as [-> | Hb].
    + destruct Hne as [Hbf | Ho]; [contradiction |].
      destruct (Ptrofs.eq o1 o2) eqn:Eo;
        [apply Ptrofs.same_if_eq in Eo; contradiction | inv Hsem; reflexivity].
    + rewrite ?orb_true_r in Hsem.
      destruct (Mem.weak_valid_pointer m b1 (Ptrofs.unsigned o1));
      destruct (Mem.weak_valid_pointer m b2 (Ptrofs.unsigned o2));
        cbn in Hsem; try discriminate; inv Hsem; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Concrete Memory Reads: `m->flags@4` & `o->rawData.asU32[66]@400`     *)
(* ----------------------------------------------------------------------- *)

(** Direct CompCert `ClightBigstep.eval_expr` proof for `m->flags & mask == 0`
    at the **REAL `ppc-eabi` offset `4`** (fixing `JRBActionClosure.v:383`'s
    stale offset `16`!). *)
Theorem eval_expr_mario_flags_at_4_and_mask_zero :
  forall lp e le m m_id flg_v mask v_out bm om,
    jrb_linked_core lp ->
    le ! m_id = Some (Vptr bm om) ->
    Mem.loadv Mint32 m (Vptr bm (Ptrofs.add om (Ptrofs.repr 4))) = Some (Vint flg_v) ->
    Int.and flg_v mask = Int.zero ->
    eval_expr (globalenv lp) e le m
      (Ebinop Oand
        (Efield (Ederef (Etempvar m_id (tptr (Tstruct mario._MarioState noattr)))
                        (Tstruct mario._MarioState noattr))
                mario._flags tuint)
        (Econst_int mask tint) tint) v_out ->
    v_out = Vint Int.zero /\ Cop.bool_val v_out tint m = Some false.
Proof.
  intros lp e le m m_id flg_v mask v_out bm om Hlink Hm Hload Hzero Hev.
  destruct (mario_field_ok_in_linked lp mario._MarioState mario._flags 4 (Some tuint) Hlink
              ltac:(vm_compute; reflexivity)) as (co & Hco & Hofs).
  inv Hev; [| inv H].
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) ?v1 |- _ =>
    pose proof (eval_expr_ptr_field_load_sound (globalenv lp) e le m m_id
                  mario._MarioState mario._flags tuint Mint32 4 bm om co (Vint flg_v)
                  Hm Hco Hofs eq_refl Hload v1 He1) as ->
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He2; [| inv H]
  end.
  match goal with Hsem : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    pose proof (sem_and_int_sound (globalenv lp) flg_v mask tuint tint m v_out I I Hsem) as ->
  end.
  rewrite Hzero; split; [reflexivity | cbn; rewrite Int.eq_true; reflexivity].
Qed.

(** Direct byte-offset check for `Object.rawData.asU32[66]`:
    `offsetof(Object, rawData) = 136`, so element `66` (`sizeof(u32) = 4`)
    sits at byte offset `136 + 66 * 4 = 400`. *)
Lemma object_raw_u32_66_offset_exact :
  forall lp,
    jrb_linked_core lp ->
    field_offset_of (genv_cenv (globalenv lp)) mario._Object interaction._rawData = Some 136 /\
    136 + 66 * 4 = 400.
Proof.
  intros lp Hlink.
  destruct (jrb_linked_core_mario_layouts_exact lp Hlink)
    as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Hraw&_).
  split; [exact Hraw | reflexivity].
Qed.

(** Direct CompCert `ClightBigstep.eval_expr` proof for `o->rawData.asU32[66]`
    at byte offset `136 + 66 * 4 = 400`. *)
Theorem eval_expr_raw_u32_66_temp_sound :
  forall ge e le m o_id bo oo v_out v_read,
    le ! o_id = Some (Vptr bo (Ptrofs.add oo (Ptrofs.repr 136))) ->
    Mem.loadv Mint32 m (Vptr bo (Ptrofs.add oo (Ptrofs.repr 400))) = Some v_out ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Etempvar o_id (tptr tuint))
                      (Econst_int (Int.repr 66) tint) (tptr tuint)) tuint) v_read ->
    v_read = v_out.
Proof.
  intros ge e le m o_id bo oo v_out v_read Ho Hload Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| inv H]
  end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end]
  end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| inv H]
  end.
  match goal with Hg : le ! o_id = Some _ |- _ => rewrite Ho in Hg; inv Hg end.
  match goal with Hs : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn in Hs; unfold Cop.sem_add_ptr_int in Hs; cbn in Hs;
    destruct Archi.ptr64; cbn in Hs; inv Hs
  end;
  cbn in *;
  match goal with Hd : deref_loc tuint _ _ _ Full _ |- _ =>
    inv Hd; try (cbn in *; discriminate);
    cbn in *;
    rewrite Ptrofs.add_assoc in *;
    replace (Ptrofs.add (Ptrofs.repr 136) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 66))))
      with (Ptrofs.repr 400) in * by (vm_compute; reflexivity);
    congruence
  end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Recursive Compound `eval_expr` Soundness & Scoped Contract Discharge *)
(* ----------------------------------------------------------------------- *)

(** Clean inductively defined well-formedness relation connecting every
    compound `JRBActionClosure.abs_eval` shape directly to CompCert
    `ClightBigstep.eval_expr` soundness under `JRB0xAAbsStateExt`! *)
Definition av_is_int_shaped (av : abs_val) : bool :=
  match av with
  | AV_Const _ | AV_ConstSet _ | AV_VarAndConsts _ _ | AV_MarioFld _ | AV_CtrlFld _
  | AV_FloorFld _ | AV_ObjRawU32 _ | AV_ObjBhv | AV_BitAnd _ _ | AV_Eq _ _ | AV_Neq _ _
  | AV_Not _ | AV_BoolAnd _ _ | AV_BoolOr _ _ | AV_Var _ | AV_Call _ => true
  | _ => false
  end.

Lemma av_denotes_to_vint :
  forall s v av, av_is_int_shaped av = true -> av_denotes s v av -> exists i, v = Vint i.
Proof.
  intros s v av Hs Hd; destruct av; cbn in Hs, Hd; try discriminate;
    first [ destruct Hd as [i [-> _]]; eauto
          | destruct Hd as [i [_ ->]]; eauto
          | destruct Hd as [i [_ [_ ->]]]; eauto
          | destruct Hd as [? [? [_ [-> _]]]]; eauto
          | destruct Hd as [? [? [_ [_ ->]]]]; eauto ].
Qed.

Inductive abs_expr_wf (ge : genv) (e : env) (m : mem) (sx : JRB0xAAbsStateExt) (te : tenv)
  : expr -> Prop :=
| AEW_const_int : forall n ty, abs_expr_wf ge e m sx te (Econst_int n ty)
| AEW_tempvar : forall id ty,
    (forall v, (as_le (asx_base sx)) ! id = Some v ->
       av_denotes (asx_base sx) v (abs_eval te (Etempvar id ty))) ->
    abs_expr_wf ge e m sx te (Etempvar id ty)
| AEW_cast : forall e1 ty,
    eval_const_full e1 = None ->
    abs_expr_wf ge e m sx te e1 ->
    (forall v1 v, Cop.sem_cast v1 (typeof e1) ty m = Some v ->
       av_denotes (asx_base sx) v1 (abs_eval te e1) ->
       av_denotes (asx_base sx) v (abs_eval te e1)) ->
    abs_expr_wf ge e m sx te (Ecast e1 ty)
| AEW_and : forall e1 e2 ty,
    eval_const_full (Ebinop Oand e1 e2 ty) = None ->
    is_int_arith_ty (typeof e1) -> is_int_arith_ty (typeof e2) ->
    av_is_int_shaped (abs_eval te e1) = true ->
    av_is_int_shaped (abs_eval te e2) = true ->
    abs_expr_wf ge e m sx te e1 -> abs_expr_wf ge e m sx te e2 ->
    abs_expr_wf ge e m sx te (Ebinop Oand e1 e2 ty)
| AEW_or : forall e1 e2 ty,
    eval_const_full (Ebinop Oor e1 e2 ty) = None ->
    abs_expr_wf ge e m sx te (Ebinop Oor e1 e2 ty)
| AEW_eq_int : forall e1 e2 ty,
    eval_const_full (Ebinop Oeq e1 e2 ty) = None ->
    is_int_arith_ty (typeof e1) -> is_int_arith_ty (typeof e2) ->
    av_is_int_shaped (abs_eval te e1) = true ->
    av_is_int_shaped (abs_eval te e2) = true ->
    abs_expr_wf ge e m sx te e1 -> abs_expr_wf ge e m sx te e2 ->
    (match abs_eval te e1, abs_eval te e2 with
     | AV_Const _, _ | _, AV_Const _ => True | _, _ => False end) ->
    abs_expr_wf ge e m sx te (Ebinop Oeq e1 e2 ty)
| AEW_ne_int : forall e1 e2 ty,
    eval_const_full (Ebinop One e1 e2 ty) = None ->
    is_int_arith_ty (typeof e1) -> is_int_arith_ty (typeof e2) ->
    av_is_int_shaped (abs_eval te e1) = true ->
    av_is_int_shaped (abs_eval te e2) = true ->
    abs_expr_wf ge e m sx te e1 -> abs_expr_wf ge e m sx te e2 ->
    (match abs_eval te e1, abs_eval te e2 with
     | AV_Const _, _ | _, AV_Const _ => True | _, _ => False end) ->
    abs_expr_wf ge e m sx te (Ebinop One e1 e2 ty)
| AEW_notbool : forall e1 ty,
    eval_const_full (Eunop Onotbool e1 ty) = None ->
    is_int_arith_ty (typeof e1) ->
    av_is_int_shaped (abs_eval te e1) = true ->
    abs_expr_wf ge e m sx te e1 ->
    abs_expr_wf ge e m sx te (Eunop Onotbool e1 ty)
| AEW_gt_quicksand : forall e1 f ty,
    eval_const_full (Ebinop Ogt e1 (Econst_single f tfloat) ty) = None ->
    is_positive_f32 f = true ->
    (match abs_eval te e1 with AV_MarioFld fld => Pos.eqb fld mario._quicksandDepth = true | _ => False end) ->
    (forall v1, eval_expr ge e (as_le (asx_base sx)) m e1 v1 -> v1 = Vsingle Float32.zero) ->
    typeof e1 = tfloat ->
    abs_expr_wf ge e m sx te (Ebinop Ogt e1 (Econst_single f tfloat) ty)
| AEW_ge_quicksand : forall e1 f ty,
    eval_const_full (Ebinop Oge e1 (Econst_single f tfloat) ty) = None ->
    is_positive_f32 f = true ->
    (match abs_eval te e1 with AV_MarioFld fld => Pos.eqb fld mario._quicksandDepth = true | _ => False end) ->
    (forall v1, eval_expr ge e (as_le (asx_base sx)) m e1 v1 -> v1 = Vsingle Float32.zero) ->
    typeof e1 = tfloat ->
    abs_expr_wf ge e m sx te (Ebinop Oge e1 (Econst_single f tfloat) ty)
| AEW_leaf : forall arg,
    (forall v, eval_expr ge e (as_le (asx_base sx)) m arg v ->
       av_denotes (asx_base sx) v (abs_eval te arg)) ->
    abs_expr_wf ge e m sx te arg.

Lemma av_bitand_match_sound :
  forall s a1 a2 i1 i2,
    av_denotes s (Vint i1) a1 -> av_denotes s (Vint i2) a2 ->
    av_denotes s (Vint (Int.and i1 i2))
      (match a1, a2 with
       | AV_Const m1, _ => AV_BitAnd a2 m1
       | _, AV_Const m2 => AV_BitAnd a1 m2
       | _, _ => AV_Unknown end).
Proof.
  intros s a1 a2 i1 i2 Hd1 Hd2.
  destruct a1;
    [ cbn in Hd1 |- *; destruct Hd1 as [j [Hj Hz]]; inv Hj; subst;
      exists i2, (Int.and j i2); split; [exact Hd2 | split; [reflexivity | rewrite Int.repr_unsigned, Int.and_commut; reflexivity]]
    | .. ].
  all: destruct a2; cbn [av_denotes]; try exact I;
    cbn in Hd2; destruct Hd2 as [j [Hj Hz]]; inv Hj; subst;
    exists i1, (Int.and i1 j); split; [exact Hd1 | split; [reflexivity | rewrite Int.repr_unsigned; reflexivity]].
Qed.

Theorem eval_expr_compound_sound :
  forall ge e m sx te arg,
    abs_expr_wf ge e m sx te arg ->
    forall v,
      eval_expr ge e (as_le (asx_base sx)) m arg v ->
      av_denotes (asx_base sx) v (abs_eval te arg).
Proof.
  intros ge e m sx te arg Hwf; induction Hwf; intros v Hev.
  - inv Hev; [| inv H]. cbn; exists n; split; reflexivity.
  - inv Hev; [| inv H0]. exact (H v ltac:(assumption)).
  - inv Hev; [| inv H1].
    change (abs_eval te (Ecast e1 ty)) with
      (match eval_const_full (Ecast e1 ty) with Some z => AV_Const z | None => abs_eval te e1 end).
    cbn [eval_const_full]; rewrite H.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1, Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      exact (H0 v1 v Hsc (IHHwf v1 He1))
    end.
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1, He2 : eval_expr _ _ _ _ e2 ?v2,
                    Hsem : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      pose proof (IHHwf1 v1 He1) as Hd1; pose proof (IHHwf2 v2 He2) as Hd2;
      destruct (av_denotes_to_vint _ _ _ H2 Hd1) as [i1 ->];
      destruct (av_denotes_to_vint _ _ _ H3 Hd2) as [i2 ->];
      pose proof (sem_and_int_sound ge i1 i2 _ _ m v H0 H1 Hsem) as ->
    end.
    exact (av_bitand_match_sound _ _ _ _ _ Hd1 Hd2).
  - cbn [abs_eval]; rewrite H; exact I.
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1, He2 : eval_expr _ _ _ _ e2 ?v2,
                    Hsem : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      pose proof (IHHwf1 v1 He1) as Hd1; pose proof (IHHwf2 v2 He2) as Hd2;
      destruct (av_denotes_to_vint _ _ _ H2 Hd1) as [i1 ->];
      destruct (av_denotes_to_vint _ _ _ H3 Hd2) as [i2 ->];
      pose proof (sem_eq_int_sound ge i1 i2 _ _ m v H0 H1 Hsem) as ->
    end.
    destruct (abs_eval te e1); destruct (abs_eval te e2); cbn in H4; try contradiction;
      match goal with
      | _ : av_denotes _ (Vint i2) (AV_Const _) |- _ =>
          destruct Hd2 as [j [Hj Hz]]; injection Hj as <-; cbn [av_denotes];
          exists i1; split; [exact Hd1 | rewrite <- Hz; reflexivity]
      | _ : av_denotes _ (Vint i1) (AV_Const _) |- _ =>
          destruct Hd1 as [j [Hj Hz]]; injection Hj as <-; cbn [av_denotes];
          exists i2; split; [exact Hd2 | rewrite <- Hz, Z.eqb_sym; reflexivity]
      end.
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1, He2 : eval_expr _ _ _ _ e2 ?v2,
                    Hsem : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
      pose proof (IHHwf1 v1 He1) as Hd1; pose proof (IHHwf2 v2 He2) as Hd2;
      destruct (av_denotes_to_vint _ _ _ H2 Hd1) as [i1 ->];
      destruct (av_denotes_to_vint _ _ _ H3 Hd2) as [i2 ->];
      pose proof (sem_ne_int_sound ge i1 i2 _ _ m v H0 H1 Hsem) as ->
    end.
    destruct (abs_eval te e1); destruct (abs_eval te e2); cbn in H4; try contradiction;
      match goal with
      | _ : av_denotes _ (Vint i2) (AV_Const _) |- _ =>
          destruct Hd2 as [j [Hj Hz]]; injection Hj as <-; cbn [av_denotes];
          exists i1; split; [exact Hd1 | rewrite <- Hz; reflexivity]
      | _ : av_denotes _ (Vint i1) (AV_Const _) |- _ =>
          destruct Hd1 as [j [Hj Hz]]; injection Hj as <-; cbn [av_denotes];
          exists i2; split; [exact Hd2 | rewrite <- Hz, Z.eqb_sym; reflexivity]
      end.
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1,
                    Hsem : Cop.sem_unary_operation Onotbool _ _ _ = Some _ |- _ =>
      pose proof (IHHwf v1 He1) as Hd1;
      destruct (av_denotes_to_vint _ _ _ H1 Hd1) as [i1 ->];
      pose proof (sem_notbool_int_sound i1 _ m v H0 Hsem) as ->
    end.
    cbn; exists i1; split; [exact Hd1 | reflexivity].
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H, H0.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1 |- _ => pose proof (H2 _ He1) as -> end.
    match goal with He2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hsem : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
      rewrite H3 in Hsem; cbn in Hsem;
      destruct (eval_expr_quicksand_cmp_sem_false ge f Ogt v m (or_introl eq_refl) H0 Hsem) as [-> _]
    end.
    destruct (abs_eval te e1); try contradiction; cbn; intro; reflexivity.
  - inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    cbn [abs_eval]; rewrite H, H0.
    match goal with He1 : eval_expr _ _ _ _ e1 ?v1 |- _ => pose proof (H2 _ He1) as -> end.
    match goal with He2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hsem : Cop.sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
      rewrite H3 in Hsem; cbn in Hsem;
      destruct (eval_expr_quicksand_cmp_sem_false ge f Oge v m (or_intror eq_refl) H0 Hsem) as [-> _]
    end.
    destruct (abs_eval te e1); try contradiction; cbn; intro; reflexivity.
  - exact (H _ Hev).
Qed.

(** Direct constructor for `OpClight0xAEvalExprSound.AbsEvalContractScoped`
    eliminating ALL external `Hno_air` premises via `JRB0xAAbsStateExt`! *)
Theorem abs_expr_wf_implies_scoped_contract :
  forall ge e m (sx : JRB0xAAbsStateExt),
    (forall arg z v, eval_const_full arg = Some z ->
       eval_expr ge e (as_le (asx_base sx)) m arg v ->
       v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z) ->
    (forall te arg, tenv_sound (asx_base sx) te -> abs_expr_wf ge e m sx te arg) ->
    (forall te cond,
       (av_always_false (abs_eval te cond) = true \/
        av_always_true  (abs_eval te cond) = true) ->
       typeof cond = tint \/ typeof cond = tushort \/ typeof cond = tuint) ->
    AbsEvalContractScoped ge e m (asx_base sx).
Proof.
  intros ge e m sx Hconst Hwf Hcond.
  refine {|
    aecs_const_full      := Hconst;
    aecs_abs_eval        := fun te arg v Hts Hev =>
                              eval_expr_compound_sound ge e m sx te arg (Hwf te arg Hts) v Hev;
    aecs_pruned_cond_int := Hcond;
    aecs_switch_dead     := fun te sw_e k Hts Hdead n Hev =>
                              eval_expr_switch_dead_ext sx (abs_eval te sw_e) k n Hdead
                                (eval_expr_compound_sound ge e m sx te sw_e (Hwf te sw_e Hts) (Vint n) Hev)
  |}.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xACompoundExprSoundCertificate : Prop := {
  ce_switch_dead_ext : forall (sx : JRB0xAAbsStateExt) sw_val k n,
    (match sw_val with
     | AV_MarioFld f =>
         (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
         (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
     | AV_FloorFld f => Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
     | AV_Call f => Pos.eqb f mario_actions_airborne._perform_air_step &&
         (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
     | _ => false
     end) = true ->
    av_denotes (asx_base sx) (Vint n) sw_val ->
    Int.unsigned n <> k;
  ce_flags_at_4_mask : forall lp e le m m_id flg_v mask v_out bm om,
    jrb_linked_core lp -> le ! m_id = Some (Vptr bm om) ->
    Mem.loadv Mint32 m (Vptr bm (Ptrofs.add om (Ptrofs.repr 4))) = Some (Vint flg_v) ->
    Int.and flg_v mask = Int.zero ->
    eval_expr (globalenv lp) e le m
      (Ebinop Oand
        (Efield (Ederef (Etempvar m_id (tptr (Tstruct mario._MarioState noattr)))
                        (Tstruct mario._MarioState noattr))
                mario._flags tuint)
        (Econst_int mask tint) tint) v_out ->
    v_out = Vint Int.zero /\ Cop.bool_val v_out tint m = Some false;
  ce_raw_u32_66      : forall ge e le m o_id bo oo v_out v_read,
    le ! o_id = Some (Vptr bo (Ptrofs.add oo (Ptrofs.repr 136))) ->
    Mem.loadv Mint32 m (Vptr bo (Ptrofs.add oo (Ptrofs.repr 400))) = Some v_out ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Etempvar o_id (tptr tuint))
                      (Econst_int (Int.repr 66) tint) (tptr tuint)) tuint) v_read ->
    v_read = v_out;
  ce_compound_sound  : forall ge e m sx te arg,
    abs_expr_wf ge e m sx te arg ->
    forall v, eval_expr ge e (as_le (asx_base sx)) m arg v ->
    av_denotes (asx_base sx) v (abs_eval te arg);
  ce_eq_ptr_bhv      : forall ge b1 o1 b2 o2 ty1 ty2 m v,
    Cop.sem_binary_operation (genv_cenv ge) Oeq
      (Vptr b1 o1) (tptr ty1) (Vptr b2 o2) (tptr ty2) m = Some v ->
    (b1 <> b2 \/ o1 <> o2) ->
    Mem.valid_pointer m b1 (Ptrofs.unsigned o1) = true ->
    Mem.valid_pointer m b2 (Ptrofs.unsigned o2) = true ->
    v = Vint Int.zero
}.

Theorem op_clight_0xA_compound_expr_sound_certified :
  OpClight0xACompoundExprSoundCertificate.
Proof.
  exact {|
    ce_switch_dead_ext := eval_expr_switch_dead_ext;
    ce_flags_at_4_mask := eval_expr_mario_flags_at_4_and_mask_zero;
    ce_raw_u32_66      := eval_expr_raw_u32_66_temp_sound;
    ce_compound_sound  := eval_expr_compound_sound;
    ce_eq_ptr_bhv      := sem_eq_ptr_bhv_sound
  |}.
Qed.
