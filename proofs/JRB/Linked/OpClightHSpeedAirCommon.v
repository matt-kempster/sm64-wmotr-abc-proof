(* ======================================================================= *)
(* OpClightHSpeedAir.v — Full `ClightBigstep.eval_funcall` Proofs Tying    *)
(* `OpHSpeedCeiling120` Directly to BOTH Airborne Speed Updaters inside    *)
(* `jrb_linked_core lp`:                                                   *)
(*   1. `mario_actions_airborne.f_update_air_with_turn`                    *)
(*   2. `mario_actions_airborne.f_update_air_without_turn`.                *)
(*                                                                         *)
(* Consumes ONLY `OpGSineTable.gSineTable_intact` (ZERO extra extcall or   *)
(* sine-table axioms!), and directly composes `OpClightHSpeedAirSwim`'s    *)
(* `hsp_air_fv_step_bound` (`OpHSpeedCeiling120.air_drag_one_step_drift_NE`)*)
(* with `OpHSpeedCeiling120.air_drag_concrete_frame_windows`!              *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_pred IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario_actions_moving mario_actions_airborne math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120
  OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Shared Air Clight & IEEE-754 Helpers                                 *)
(* ======================================================================= *)

Lemma hsp_f32_zero_bits : Float32.of_bits (Int.repr 0) = Float32.zero.
Proof. Local Transparent Float32.of_bits. vm_compute; reflexivity. Local Opaque Float32.of_bits. Qed.

Fixpoint stmt_is_normal (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => stmt_is_normal s1 && stmt_is_normal s2
  | _ => false
  end.

Lemma stmt_is_normal_sound :
  forall ge e le m s t le' m' out,
    stmt_is_normal s = true ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hn Hex; revert Hn; induction Hex; cbn [stmt_is_normal]; intros Hn;
    try reflexivity; try discriminate Hn; rewrite Bool.andb_true_iff in Hn; destruct Hn as [H1 H2].
  - exact (IHHex2 H2).
  - exact (False_ind _ (H (IHHex H1))).
  - destruct b; [exact (IHHex H1) | exact (IHHex H2)].
Qed.

Lemma hsp_sem_eq_tuint_tint :
  forall ge a b m,
    sem_binary_operation ge Oeq (Vint a) tuint (Vint b) tint m =
    Some (Val.of_bool (Int.eq a b)).
Proof.
  intros ge a b m; unfold sem_binary_operation, sem_cmp, classify_cmp;
    cbn [tuint tint Val.cmpu Val.cmpu_bool]; reflexivity.
Qed.

Lemma hsp_sem_notbool_tint :
  forall i m,
    sem_unary_operation Onotbool (Vint i) tint m =
    Some (Val.of_bool (Int.eq i Int.zero)).
Proof.
  intros i m; unfold sem_unary_operation, sem_notbool, bool_val, classify_bool;
    cbn [tint]; destruct (Int.eq i Int.zero); reflexivity.
Qed.

Lemma hsp_sem_neg_f32 :
  forall f m,
    sem_unary_operation Oneg (Vsingle f) tfloat m = Some (Vsingle (Float32.neg f)).
Proof.
  intros f m; unfold sem_unary_operation, sem_neg, classify_neg; cbn [tfloat]; reflexivity.
Qed.

Lemma hsp_eval_u32_field_read :
  forall ge le m tid sid fid bm om co delta v,
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
    0 <= delta <= 252 ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    le ! tid = Some (Vptr bm om) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid tuint) v ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + delta) = Some v.
Proof.
  intros ge le m tid sid fid bm om co delta v Hco Hfo Hd Hom Hle He; inv He.
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->).
  lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd0; cbn [typeof tuint access_mode Mem.loadv] in *; try discriminate;
    lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end end.
  rewrite hsp_ptrofs_add_small in * by lia; assumption.
Qed.

Lemma hsp_f32_mul_unit_exact :
  forall x s : float32,
    f32_fin x -> f32_fin s ->
    (Rabs (f32_R x) <= 128)%R -> (-1 <= f32_R s <= 1)%R ->
    f32_fin (Float32.mul x s) /\ (Rabs (f32_R (Float32.mul x s)) <= Rabs (f32_R x))%R.
Proof.
  intros x s Hfx Hfs Hx Hs.
  apply hsp_f32_mul_exact_bound; [exact Hfx | exact Hfs | | split; [apply Rabs_pos | exact Hx] |].
  - change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128); apply generic_format_abs, Binary.generic_format_B2R.
  - rewrite Rabs_mult; assert (Hs1 : (Rabs (f32_R s) <= 1)%R) by (apply Rabs_le; exact Hs);
      pose proof (Rabs_pos (f32_R x)); pose proof (Rabs_pos (f32_R s)); nra.
Qed.

Lemma hsp_f32_add_abs_bound :
  forall x y B : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x) + Rabs (f32_R y) <= 128)%R ->
    f32_fin (Float32.add x y) /\
    (Rabs (f32_R (Float32.add x y)) <= Rabs (f32_R x) + Rabs (f32_R y) + / 131072)%R.
Proof.
  intros x y _ Hfx Hfy Hsum.
  assert (Hxy : (Rabs (f32_R x + f32_R y) <= 128)%R) by (pose proof (Rabs_triang (f32_R x) (f32_R y)); lra).
  destruct (f32_add_err_128_NE x y Hfx Hfy Hxy) as [Hf He].
  pose proof (Rabs_triang (f32_R (Float32.add x y) - (f32_R x + f32_R y)) (f32_R x + f32_R y)) as Ht1.
  replace (f32_R (Float32.add x y) - (f32_R x + f32_R y) + (f32_R x + f32_R y))%R with (f32_R (Float32.add x y)) in Ht1 by lra.
  pose proof (Rabs_triang (f32_R x) (f32_R y)) as Ht2; split; [exact Hf | lra].
Qed.

(** Shared proof for the identical tail of `dragThreshold` + `approach_f32`
    in BOTH `f_update_air_with_turn` and `f_update_air_without_turn`! *)
Lemma hsp_exec_air_drag_setup :
  forall lp m bm om bsin cm act fv0 t_act t_fv t_a1 t_a2 t_dt t1 le0 le2 m2 out2,
    (genv_cenv (globalenv lp)) ! mario_actions_moving._MarioState = Some cm ->
    field_offset (genv_cenv (globalenv lp)) mario_actions_moving._action (co_members cm) = OK (12, Full) ->
    field_offset (genv_cenv (globalenv lp)) mario_actions_moving._forwardVel (co_members cm) = OK (84, Full) ->
    hspeed_resolves_fn lp mario_actions_airborne._approach_f32 (Internal math_util.f_approach_f32) ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    bsin <> bm ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 12) = Some (Vint act) ->
    Int.eq act (Int.repr 50333832) = false ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 ->
    le0 ! mario_actions_airborne._m = Some (Vptr bm om) ->
    mario_actions_airborne._m <> t_act -> mario_actions_airborne._m <> t_fv ->
    mario_actions_airborne._m <> t_a1 -> mario_actions_airborne._m <> t_a2 ->
    mario_actions_airborne._m <> t_dt ->
    t_dt <> t_fv -> t_dt <> t_a2 ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m
      (Ssequence
        (Ssequence
          (Ssequence
            (Sset t_act (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._action tuint))
            (Sifthenelse (Ebinop Oeq (Etempvar t_act tuint) (Econst_int (Int.repr 50333832) tint) tint)
              (Sset t_a1 (Ecast (Econst_single (Float32.of_bits (Int.repr 1111490560)) tfloat) tfloat))
              (Sset t_a1 (Ecast (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat))))
          (Sset t_dt (Etempvar t_a1 tfloat)))
        (Ssequence
          (Ssequence
            (Sset t_fv (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
            (Scall (Some t_a2)
              (Evar mario_actions_airborne._approach_f32 (Tfunction [tfloat; tfloat; tfloat; tfloat] tfloat cc_default))
              [Etempvar t_fv tfloat;
               Econst_single (Float32.of_bits (Int.repr 0)) tfloat;
               Econst_single (Float32.of_bits (Int.repr 1051931443)) tfloat;
               Econst_single (Float32.of_bits (Int.repr 1051931443)) tfloat]))
          (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat)
            (Etempvar t_a2 tfloat)))) t1 le2 m2 out2 ->
    out2 = Out_normal /\
    le2 ! mario_actions_airborne._m = Some (Vptr bm om) /\
    le2 ! t_dt = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) /\
    gSineTable_intact m2 bsin /\
    exists fv1 : float32,
      Mem.store Mfloat32 m bm (Ptrofs.unsigned om + 84) (Vsingle fv1) = Some m2 /\
      ((f32_R fv0 < 0)%R -> fv1 = if Float32.cmp Cgt (Float32.add fv0 (Float32.of_bits (Int.repr BITS_0_35))) Float32.zero then Float32.zero else Float32.add fv0 (Float32.of_bits (Int.repr BITS_0_35))) /\
      ((0 <= f32_R fv0)%R -> fv1 = if Float32.cmp Clt (Float32.sub fv0 (Float32.of_bits (Int.repr BITS_0_35))) Float32.zero then Float32.zero else Float32.sub fv0 (Float32.of_bits (Int.repr BITS_0_35))).
Proof.
  intros lp m bm om bsin cm act fv0 t_act t_fv t_a1 t_a2 t_dt t1 le0 le2 m2 out2
    Hcm Hfo_act Hfo_fv Hr_app Hom Hne_sin Hsin Hact Hact_ne Hfv0 Hffv0 Hm0
    Nm_act Nm_fv Nm_a1 Nm_a2 Nm_dt Ndt_fv Ndt_a2 Hst.
  destruct (exec_seq_inv Hst) as [(? & le1 & m1 & ? & _ & Hdt & Happ) | [Hn Hdt]].
  2:{ destruct (exec_seq_inv Hdt) as [(? & ? & ? & ? & _ & _ & Hs) | [Hn1 Hdt1]];
      [destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
      | destruct (exec_seq_inv Hdt1) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn2 Hs2]];
        [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]]. }
  assert (Hle1 : m1 = m /\ le1 ! mario_actions_airborne._m = Some (Vptr bm om) /\ le1 ! t_dt = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0)))).
  { destruct (exec_seq_inv Hdt) as [(? & ? & ? & ? & _ & Hdt1 & Hdt2) | [Hn Hdt1]];
      [| destruct (exec_seq_inv Hdt1) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn2 Hs2]];
         [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
         | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]].
    destruct (exec_seq_inv Hdt1) as [(? & ? & ? & ? & _ & Hs_act & Hif) | [Hn Hs_act]];
      [| destruct (exec_set_inv Hs_act) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs_act) as (va & Hva & _ & -> & -> & _).
    pose proof (hsp_eval_u32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_act ltac:(lia) Hom Hm0 Hva) as Hlda; rewrite Hact in Hlda; injection Hlda as <-.
    destruct (exec_if_inv Hif) as (vc & b & Hec & Hbc & Hbr).
    inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t_act _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tuint_tint, Hact_ne in Hs; injection Hs as <- end.
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; inv Hbc.
    destruct (exec_set_inv Hbr) as (v1 & Hv1 & _ & -> & -> & _).
    inv Hv1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
    destruct (exec_set_inv Hdt2) as (vdt & Hvdt & _ & -> & -> & _).
    inv Hvdt; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
    repeat match goal with |- _ /\ _ => split end; [reflexivity | rewrite !PTree.gso by assumption; exact Hm0 | reflexivity]. }
  destruct Hle1 as (-> & Hm1 & Hdt1).
  destruct (exec_seq_inv Happ) as [(? & ? & ? & ? & _ & Hcall & Hasg) | [Hn Hcall]].
  2:{ destruct (exec_seq_inv Hcall) as [(? & ? & ? & ? & _ & _ & Hc) | [Hn1 Hs]];
      [destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]. }
  destruct (exec_seq_inv Hcall) as [(? & ? & ? & ? & _ & Hs_fv & Hc) | [Hn Hs_fv]];
    [| destruct (exec_set_inv Hs_fv) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_fv) as (vfv & Hvfv & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm1 Hvfv) as Hldf; rewrite Hfv0 in Hldf; injection Hldf as <-.
  destruct (exec_call_inv Hc) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc & -> & _).
  cbn [typeof classify_fun] in Hcf; inv Hcf.
  pose proof (ose_call_resolve_lp Hr_app Ha Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar t_fv _) _ |- _ => inv Hx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
  repeat (lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; injection Hc0 as <- end).
  destruct hsp_f32_consts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Hf035 H035]);
    change 1051931443 with BITS_0_35 in Hf035, H035.
  assert (Hfc' : eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_f32)
    [Vsingle fv0; Vsingle Float32.zero; Vsingle (Float32.of_bits (Int.repr BITS_0_35)); Vsingle (Float32.of_bits (Int.repr BITS_0_35))] _ _ vr)
    by (rewrite hsp_f32_zero_bits in Hfc; exact Hfc).
  destruct (op_approach_f32_zero_exact (globalenv lp) m fv0 (Float32.of_bits (Int.repr BITS_0_35)) _ _ _ Hffv0 Hf035 ltac:(lra) Hfc') as (-> & fv1 & -> & Hneg & Hpos).
  destruct (exec_assign_inv Hasg) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
  cbn [set_opttemp] in *.
  assert (Hm_a : (PTree.set t_a2 (Vsingle fv1) (PTree.set t_fv (Vsingle fv0) le1)) ! mario_actions_airborne._m = Some (Vptr bm om))
    by (rewrite !PTree.gso by assumption; exact Hm1).
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_a Hla) as (-> & -> & ->).
  inv Hra; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia.
  repeat match goal with |- _ /\ _ => split end;
    [ reflexivity
    | exact Hm_a
    | rewrite !PTree.gso by assumption; exact Hdt1
    | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_fv | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
    | exists fv1; repeat match goal with |- _ /\ _ => split end; [exact Hst_fv | exact Hneg | exact Hpos] ].
Qed.

(** Shared proof for the identical `> dragThreshold` and `< -16.0f` clamps
    in BOTH `f_update_air_with_turn` and `f_update_air_without_turn`! *)
Lemma hsp_exec_air_drag_clamps :
  forall lp m bm om bsin cm fv2 t_dt t1 t2 t3 t4 tr le0 le2 m2 out2,
    (genv_cenv (globalenv lp)) ! mario_actions_moving._MarioState = Some cm ->
    field_offset (genv_cenv (globalenv lp)) mario_actions_moving._forwardVel (co_members cm) = OK (84, Full) ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    bsin <> bm ->
    gSineTable_intact m bsin ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) ->
    le0 ! mario_actions_airborne._m = Some (Vptr bm om) ->
    le0 ! t_dt = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) ->
    mario_actions_airborne._m <> t1 -> mario_actions_airborne._m <> t2 ->
    mario_actions_airborne._m <> t3 -> mario_actions_airborne._m <> t4 ->
    t_dt <> t1 ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m
      (Ssequence
        (Ssequence
          (Sset t1 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
          (Sifthenelse (Ebinop Ogt (Etempvar t1 tfloat) (Etempvar t_dt tfloat) tint)
            (Ssequence
              (Sset t2 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
              (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat)
                (Ebinop Osub (Etempvar t2 tfloat) (Econst_single (Float32.of_bits (Int.repr 1065353216)) tfloat) tfloat)))
            Sskip))
        (Ssequence
          (Sset t3 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
          (Sifthenelse (Ebinop Olt (Etempvar t3 tfloat) (Eunop Oneg (Econst_single (Float32.of_bits (Int.repr 1098907648)) tfloat) tfloat) tint)
            (Ssequence
              (Sset t4 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
              (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat)
                (Ebinop Oadd (Etempvar t4 tfloat) (Econst_single (Float32.of_bits (Int.repr 1073741824)) tfloat) tfloat)))
            Sskip))) tr le2 m2 out2 ->
    let fv3 := if Float32.cmp Cgt fv2 (Float32.of_bits (Int.repr BITS_32_0))
               then Float32.sub fv2 (Float32.of_bits (Int.repr BITS_1_0)) else fv2 in
    let fv4 := if Float32.cmp Clt fv3 (Float32.neg (Float32.of_bits (Int.repr BITS_16_0)))
               then Float32.add fv3 (Float32.of_bits (Int.repr BITS_2_0)) else fv3 in
    out2 = Out_normal /\
    le2 ! mario_actions_airborne._m = Some (Vptr bm om) /\
    (forall k, k <> t1 -> k <> t2 -> k <> t3 -> k <> t4 -> le2 ! k = le0 ! k) /\
    gSineTable_intact m2 bsin /\
    Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4).
Proof.
  intros lp m bm om bsin cm fv2 t_dt t1 t2 t3 t4 tr le0 le2 m2 out2
    Hcm Hfo_fv Hom Hne_sin Hsin Hfv2 Hm0 Hdt0 Nm1 Nm2 Nm3 Nm4 Ndt1 Hst fv3 fv4.
  destruct (exec_seq_inv Hst) as [(? & le1 & m1 & ? & _ & Hc1 & Hc2) | [Hn Hc1]].
  2:{ destruct (exec_seq_inv Hc1) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn1 Hs]];
      [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       [destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 Hs2]];
        [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_skip_inv Hb) as (_ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]. }
  assert (Hm1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv3) /\
                gSineTable_intact m1 bsin /\ le1 ! mario_actions_airborne._m = Some (Vptr bm om) /\
                (forall k, k <> t1 -> k <> t2 -> le1 ! k = le0 ! k)).
  { destruct (exec_seq_inv Hc1) as [(? & ? & ? & ? & _ & Hs1 & Hif1) | [Hn Hs1]];
      [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs1) as (v1 & Hv1 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm0 Hv1) as Hld1; rewrite Hfv2 in Hld1; injection Hld1 as <-.
    destruct (exec_if_inv Hif1) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
    inv Hec1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t1 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t_dt _) _ |- _ => inv He; [rewrite PTree.gso, Hdt0 in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; injection Hs as <- end.
    assert (Hb1 : Float32.cmp Cgt fv2 (Float32.of_bits (Int.repr BITS_32_0)) = b1)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc1; cbn in Hbc1; destruct (Float32.cmp Cgt fv2 _); cbn in Hbc1; inv Hbc1; reflexivity).
    unfold fv3; rewrite Hb1; destruct b1.
    - destruct (exec_seq_inv Hbr1) as [(? & ? & ? & ? & _ & Hs2 & Ha1) | [Hn Hs2]];
        [| destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Hs2) as (v2 & Hv2 & _ & -> & -> & _).
      assert (Hm_1 : (PTree.set t1 (Vsingle fv2) le0) ! mario_actions_airborne._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm0).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_1 Hv2) as Hld2; rewrite Hfv2 in Hld2; injection Hld2 as <-.
      destruct (exec_assign_inv Ha1) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
      assert (Hm_2 : (PTree.set t2 (Vsingle fv2) (PTree.set t1 (Vsingle fv2) le0)) ! mario_actions_airborne._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm_1).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_2 Hla) as (-> & -> & ->).
      inv Hra; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t2 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
      repeat match goal with |- _ /\ _ => split end;
        [ rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
        | exact Hm_2
        | intros k Hk1 Hk2; rewrite !PTree.gso by assumption; reflexivity ].
    - destruct (exec_skip_inv Hbr1) as (_ & -> & -> & _).
      repeat match goal with |- _ /\ _ => split end;
        [ exact Hfv2 | exact Hsin
        | rewrite PTree.gso by assumption; exact Hm0
        | intros k Hk1 _; rewrite PTree.gso by assumption; reflexivity ]. }
  destruct Hm1 as (Hfv3 & Hsin1 & Hm1 & Hk1).
  destruct (exec_seq_inv Hc2) as [(? & ? & ? & ? & _ & Hs3 & Hif2) | [Hn Hs3]];
    [| destruct (exec_set_inv Hs3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs3) as (v3 & Hv3 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm1 Hv3) as Hld3; rewrite Hfv3 in Hld3; injection Hld3 as <-.
  destruct (exec_if_inv Hif2) as (vc2 & b2 & Hec2 & Hbc2 & Hbr2).
  inv Hec2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t3 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with He : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
      inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hu : sem_unary_operation Oneg _ _ _ = Some _ |- _ => cbn [typeof] in Hu; rewrite hsp_sem_neg_f32 in Hu; injection Hu as <- end end;
    lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt) in Hs by auto; injection Hs as <- end.
  assert (Hb2 : Float32.cmp Clt fv3 (Float32.neg (Float32.of_bits (Int.repr BITS_16_0))) = b2)
    by (unfold bool_val, classify_bool, Val.of_bool in Hbc2; cbn in Hbc2; destruct (Float32.cmp Clt fv3 _); cbn in Hbc2; inv Hbc2; reflexivity).
  unfold fv4; rewrite Hb2; destruct b2.
  - destruct (exec_seq_inv Hbr2) as [(? & ? & ? & ? & _ & Hs4 & Ha2) | [Hn Hs4]];
      [| destruct (exec_set_inv Hs4) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs4) as (v4 & Hv4 & _ & -> & -> & _).
    assert (Hm_3 : (PTree.set t3 (Vsingle fv3) le1) ! mario_actions_airborne._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm1).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_3 Hv4) as Hld4; rewrite Hfv3 in Hld4; injection Hld4 as <-.
    destruct (exec_assign_inv Ha2) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
    assert (Hm_4 : (PTree.set t4 (Vsingle fv3) (PTree.set t3 (Vsingle fv3) le1)) ! mario_actions_airborne._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm_3).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4 Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar t4 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst2; rewrite hsp_ptrofs_add_small in Hst2 by lia.
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hm_4
      | intros k Hk1a Hk2a Hk3a Hk4a; rewrite !PTree.gso by assumption; exact (Hk1 k Hk1a Hk2a)
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst2 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin1]
      | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2); reflexivity ].
  - destruct (exec_skip_inv Hbr2) as (_ & -> & -> & ->).
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | rewrite PTree.gso by assumption; exact Hm1
      | intros k Hk1a Hk2a Hk3a _; rewrite PTree.gso by assumption; exact (Hk1 k Hk1a Hk2a)
      | exact Hsin1 | exact Hfv3 ].
Qed.

