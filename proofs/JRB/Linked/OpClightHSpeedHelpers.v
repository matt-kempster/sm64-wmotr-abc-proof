(* ======================================================================= *)
(* OpClightHSpeedHelpers.v — `ClightBigstep.eval_funcall` Helper Lemmas    *)
(* (8 Pure Getters Readonly, Exact `approach_f32`, No-Wind/No-Sand Guards) *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz String.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario mario_step mario_actions_moving mario_actions_airborne
  mario_actions_submerged math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120
  OpClightHSpeedCore.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 4. Pure-Getter Readonly Proofs (8 Helpers) + Exact `approach_f32`       *)
(* ======================================================================= *)

Lemma stmt_no_assign_no_call_readonly :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ _ _ => False) s ->
    m' = m.
Proof.
  intros ge e le m s t le' m' out Hex Hok.
  eapply (exec_stmt_inv ge e (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ => False));
    [intros; assumption | intros; contradiction | intros; contradiction | exact Hex | exact Hok | reflexivity].
Qed.

Lemma stmt_no_assign_only_call_readonly :
  forall (ge : genv) le m s t le' m' out (f_cal : ident) (fd_cal : fundef),
    (exists b, Genv.find_symbol ge f_cal = Some b /\ Genv.find_funct_ptr ge b = Some fd_cal) ->
    (forall m0 vargs t0 m1 vres, eval_funcall function_entry2 ge m0 fd_cal vargs t0 m1 vres -> m1 = m0) ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ fn _ => exists tya tyr cc, fn = Evar f_cal (Tfunction tya tyr cc)) s ->
    m' = m.
Proof.
  intros ge le m s t le' m' out f_cal fd_cal (b & Hs & Hfp) Hro Hex Hok.
  eapply (exec_stmt_inv ge empty_env (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False)
            (fun _ fn _ => exists tya tyr cc, fn = Evar f_cal (Tfunction tya tyr cc)));
    [intros; assumption | intros; contradiction | | exact Hex | exact Hok | reflexivity].
  intros le0 mx opt fn args tyf tyr cc vf fd vargs0 t0 my vres0 -> (tya0 & tyr0 & cc0 & ->) _ Ha _ Hff Hfc.
  pose proof (ose_call_resolve Hs Hfp Ha Hff) as ->; exact (Hro _ _ _ _ _ Hfc).
Qed.

Theorem op_hspeed_helpers_readonly :
  forall lp,
    jrb_linked_core lp ->
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_s32) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_f32) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2_lookup) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2s) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_swimming_near_surface) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_get_buoyancy) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_floor_is_slope) va t m' vr -> m' = m).
Proof.
  intros lp Hcore.
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_al & _ & Hr_sns & _ & Hr_fc & _).
  assert (Hro_s32 : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_s32) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_approach_s32 _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
        eapply stmt_no_assign_no_call_readonly; [exact Hex | clear; cbn [fn_body math_util.f_approach_s32 stmt_ok]; repeat split]).
  assert (Hro_f32 : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_f32) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_approach_f32 _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
        eapply stmt_no_assign_no_call_readonly; [exact Hex | clear; cbn [fn_body math_util.f_approach_f32 stmt_ok]; repeat split]).
  assert (Hro_al : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2_lookup) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_atan2_lookup _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
        eapply stmt_no_assign_no_call_readonly; [exact Hex | clear; cbn [fn_body math_util.f_atan2_lookup stmt_ok]; repeat split]).
  assert (Hro_sns : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_swimming_near_surface) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario_actions_submerged.f_swimming_near_surface _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
        eapply stmt_no_assign_no_call_readonly; [exact Hex | clear; cbn [fn_body mario_actions_submerged.f_swimming_near_surface stmt_ok]; repeat split]).
  assert (Hro_fc : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario.f_mario_get_floor_class _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
        eapply stmt_no_assign_no_call_readonly; [exact Hex | clear; cbn [fn_body mario.f_mario_get_floor_class stmt_ok ls_ok]; repeat split]).
  repeat split; try assumption.
  - intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_atan2s _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
      eapply stmt_no_assign_only_call_readonly; [exact Hr_al | exact Hro_al | exact Hex | clear; cbn [fn_body math_util.f_atan2s stmt_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])].
  - intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario_actions_submerged.f_get_buoyancy _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
      eapply stmt_no_assign_only_call_readonly; [exact Hr_sns | exact Hro_sns | exact Hex | clear; cbn [fn_body mario_actions_submerged.f_get_buoyancy stmt_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])].
  - intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario.f_mario_floor_is_slope _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex);
      eapply stmt_no_assign_only_call_readonly; [exact Hr_fc | exact Hro_fc | exact Hex | clear; cbn [fn_body mario.f_mario_floor_is_slope stmt_ok ls_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])].
Qed.

Lemma hsp_sem_cmp_f32 : forall ge op c x y m,
  (op = Olt /\ c = Clt) \/ (op = Ole /\ c = Cle) \/ (op = Ogt /\ c = Cgt) \/ (op = Oge /\ c = Cge) ->
  sem_binary_operation ge op (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Val.of_bool (Float32.cmp c x y)).
Proof. intros ge op c x y m [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]; reflexivity. Qed.

Lemma hsp_sem_add_f32 : forall ge x y m,
  sem_binary_operation ge Oadd (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Vsingle (Float32.add x y)).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_sub_f32 : forall ge x y m,
  sem_binary_operation ge Osub (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Vsingle (Float32.sub x y)).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_mul_f32 : forall ge x y m,
  sem_binary_operation ge Omul (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Vsingle (Float32.mul x y)).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_div_f32 : forall ge x y m,
  sem_binary_operation ge Odiv (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Vsingle (Float32.div x y)).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_cast_f32 : forall x m,
  sem_cast (Vsingle x) tfloat tfloat m = Some (Vsingle x).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_eq_tshort_tint : forall ge a b m,
  sem_binary_operation ge Oeq (Vint a) tshort (Vint b) tint m = Some (Val.of_bool (Int.eq a b)).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_eq_tint_tint : forall ge a b m,
  sem_binary_operation ge Oeq (Vint a) tint (Vint b) tint m = Some (Val.of_bool (Int.eq a b)).
Proof. intros; reflexivity. Qed.

Lemma eval_funcall_no_vars_ret :
  forall (ge : genv) m f vargs t m' vres,
    fn_vars f = nil ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    exists le0 le' out,
      bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 /\
      exec_stmt function_entry2 ge empty_env le0 m (fn_body f) t le' m' out /\
      outcome_result_value out (fn_return f) vres m'.
Proof.
  intros ge m f vargs t m' vres Hnv Hfc; inv Hfc;
    lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hnv in Hal; inv Hal end;
    lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
    eexists _, _, _; repeat split; eassumption.
Qed.

(** Exact `ClightBigstep.eval_funcall` return value for `math_util.f_approach_f32(cur, 0.0f, step, step)`. *)
Theorem op_approach_f32_zero_exact :
  forall (ge : genv) m cur step t m' vres,
    f32_fin cur -> f32_fin step -> (0 <= f32_R step)%R ->
    eval_funcall function_entry2 ge m (Internal math_util.f_approach_f32)
      [Vsingle cur; Vsingle Float32.zero; Vsingle step; Vsingle step] t m' vres ->
    m' = m /\
    exists r : float32,
      vres = Vsingle r /\
      ((f32_R cur < 0)%R ->
         r = if Float32.cmp Cgt (Float32.add cur step) Float32.zero then Float32.zero else Float32.add cur step) /\
      ((0 <= f32_R cur)%R ->
         r = if Float32.cmp Clt (Float32.sub cur step) Float32.zero then Float32.zero else Float32.sub cur step).
Proof.
  intros ge m cur step t m' vres Hfcur Hfstep Hstep0 Hfc.
  destruct (eval_funcall_no_vars_ret _ _ math_util.f_approach_f32 _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return math_util.f_approach_f32] in H6, H7.
  match type of H6 with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in H6 end.
  assert (Hl_cur : le0 ! math_util._current = Some (Vsingle cur)) by reflexivity.
  assert (Hl_tgt : le0 ! math_util._target = Some (Vsingle Float32.zero)) by reflexivity.
  assert (Hl_inc : le0 ! math_util._inc = Some (Vsingle step)) by reflexivity.
  assert (Hl_dec : le0 ! math_util._dec = Some (Vsingle step)) by reflexivity.
  assert (Hzfin : f32_fin Float32.zero) by reflexivity.
  assert (HzR : f32_R Float32.zero = 0%R) by reflexivity.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hif & Hret) | [Hne Hif]];
    [| exfalso; destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       (destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & Hif2) | [Hn1 Hs1]];
        [destruct (exec_if_inv Hif2) as (? & b2 & _ & _ & Hb2); destruct b2;
         [destruct (exec_set_inv Hb2) as (? & _ & _ & _ & _ & Ho); exact (Hne Ho)
         | destruct (exec_skip_inv Hb2) as (_ & _ & _ & Ho); exact (Hne Ho)]
        | destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (Hn1 Ho)])].
  destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr).
  inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite Hl_cur in *; lazymatch goal with E : Some (Vsingle cur) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._target _) _ |- _ => inv He; [rewrite Hl_tgt in *; lazymatch goal with E : Some (Vsingle Float32.zero) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt) in Hs by auto; injection Hs as <- end.
  assert (Hbc_eq : Float32.cmp Clt cur Float32.zero = bc)
    by (unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Clt cur Float32.zero); cbn in Hbc; inv Hbc; reflexivity).
  destruct bc.
  - (* cur < 0 *)
    destruct (exec_seq_inv Hbr) as [(? & le1a & m1a & ? & _ & Hs1 & Hif2) | [Hn Hs1]];
      [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs1) as (va & Hva & _ & -> & -> & _).
    inv Hva; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite Hl_cur in *; lazymatch goal with E : Some (Vsingle cur) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._inc _) _ |- _ => inv He; [rewrite Hl_inc in *; lazymatch goal with E : Some (Vsingle step) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    destruct (exec_if_inv Hif2) as (vc2 & bc2 & Hec2 & Hbc2 & Hbr2).
    inv Hec2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._target _) _ |- _ => inv He; [rewrite PTree.gso, Hl_tgt in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; injection Hs as <- end.
    assert (Hbc2_eq : Float32.cmp Cgt (Float32.add cur step) Float32.zero = bc2)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc2; cbn in Hbc2; destruct (Float32.cmp Cgt (Float32.add cur step) Float32.zero); cbn in Hbc2; inv Hbc2; reflexivity).
    destruct bc2.
    + destruct (exec_set_inv Hbr2) as (vz & Hvz & _ & -> & -> & _).
      inv Hvz; [rewrite PTree.gso, Hl_tgt in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
      inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
      inv H7; cbn [typeof] in *; rewrite hsp_sem_cast_f32 in *; lazymatch goal with E : Some (Vsingle _) = Some _ |- _ => injection E as <- end.
      split; [reflexivity | exists Float32.zero; repeat split; [rewrite Hbc2_eq; reflexivity |]].
      intro Hge; pose proof (proj1 (f32_cmp_iff_R Clt cur Float32.zero Hfcur Hzfin) Hbc_eq); lra.
    + destruct (exec_skip_inv Hbr2) as (_ & -> & -> & _).
      inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
      inv H7; cbn [typeof] in *; rewrite hsp_sem_cast_f32 in *; lazymatch goal with E : Some (Vsingle _) = Some _ |- _ => injection E as <- end.
      split; [reflexivity | exists (Float32.add cur step); repeat split; [rewrite Hbc2_eq; reflexivity |]].
      intro Hge; pose proof (proj1 (f32_cmp_iff_R Clt cur Float32.zero Hfcur Hzfin) Hbc_eq); lra.
  - (* cur >= 0 *)
    destruct (exec_seq_inv Hbr) as [(? & le1a & m1a & ? & _ & Hs1 & Hif2) | [Hn Hs1]];
      [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs1) as (va & Hva & _ & -> & -> & _).
    inv Hva; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite Hl_cur in *; lazymatch goal with E : Some (Vsingle cur) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._dec _) _ |- _ => inv He; [rewrite Hl_dec in *; lazymatch goal with E : Some (Vsingle step) = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
    destruct (exec_if_inv Hif2) as (vc2 & bc2 & Hec2 & Hbc2 & Hbr2).
    inv Hec2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._target _) _ |- _ => inv He; [rewrite PTree.gso, Hl_tgt in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt) in Hs by auto; injection Hs as <- end.
    assert (Hbc2_eq : Float32.cmp Clt (Float32.sub cur step) Float32.zero = bc2)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc2; cbn in Hbc2; destruct (Float32.cmp Clt (Float32.sub cur step) Float32.zero); cbn in Hbc2; inv Hbc2; reflexivity).
    destruct bc2.
    + destruct (exec_set_inv Hbr2) as (vz & Hvz & _ & -> & -> & _).
      inv Hvz; [rewrite PTree.gso, Hl_tgt in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
      inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
      inv H7; cbn [typeof] in *; rewrite hsp_sem_cast_f32 in *; lazymatch goal with E : Some (Vsingle _) = Some _ |- _ => injection E as <- end.
      split; [reflexivity | exists Float32.zero; repeat split; [| rewrite Hbc2_eq; reflexivity]].
      intro Hlt; pose proof (proj2 (f32_cmp_iff_R Clt cur Float32.zero Hfcur Hzfin) ltac:(lra)); rewrite Hbc_eq in *; discriminate.
    + destruct (exec_skip_inv Hbr2) as (_ & -> & -> & _).
      inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar math_util._current _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
      inv H7; cbn [typeof] in *; rewrite hsp_sem_cast_f32 in *; lazymatch goal with E : Some (Vsingle _) = Some _ |- _ => injection E as <- end.
      split; [reflexivity | exists (Float32.sub cur step); repeat split; [| rewrite Hbc2_eq; reflexivity]].
      intro Hlt; pose proof (proj2 (f32_cmp_iff_R Clt cur Float32.zero Hfcur Hzfin) ltac:(lra)); rewrite Hbc_eq in *; discriminate.
Qed.

(* ======================================================================= *)
(* 5. No-Wind / No-Moving-Sand Readonly Lemmas (All 17 JRB Meshes!)        *)
(* ======================================================================= *)

Lemma hsp_eval_ptr_field_read :
  forall ge le m tid sid fid fty bm om co delta bp op,
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
    0 <= delta <= 256 -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    le ! tid = Some (Vptr bm om) ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + delta) = Some (Vptr bp op) ->
    forall v,
      eval_expr ge empty_env le m
        (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid (tptr fty)) v ->
      v = Vptr bp op.
Proof.
  intros ge le m tid sid fid fty bm om co delta bp op Hco Hfo Hd Hom Hle Hld v He.
  inv He; destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->).
  lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd0 end.
  change Mptr with Mint32 in *; rewrite hsp_ptrofs_add_small in * by lia; rewrite Hld in *;
    lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; reflexivity end.
Qed.

Lemma hsp_eval_short_field_read :
  forall ge le m tid sid fid bm om co delta s,
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
    0 <= delta <= 256 -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    le ! tid = Some (Vptr bm om) ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + delta) = Some (Vint s) ->
    forall v,
      eval_expr ge empty_env le m
        (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid tshort) v ->
      v = Vint s.
Proof.
  intros ge le m tid sid fid bm om co delta s Hco Hfo Hd Hom Hle Hld v He.
  inv He; destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->).
  lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd0 end.
  rewrite hsp_ptrofs_add_small in * by lia; rewrite Hld in *;
    lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; reflexivity end.
Qed.

Lemma op_check_horizontal_wind_no_wind :
  forall lp m bm om bf of_ fty t m' vres,
    jrb_linked_core lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf of_) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned of_ + 0) = Some (Vint fty) ->
    Int.eq fty (Int.repr 44) = false ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_check_horizontal_wind)
      [Vptr bm om] t m' vres ->
    m' = m /\ vres = Vint Int.zero.
Proof.
  intros lp m bm om bf of_ fty t m' vres Hcore Hom Hof Hfl Hty Hne44 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & cv & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fl & _ & Hcs & Hfo_ty & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_airborne.f_check_horizontal_wind _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario_actions_airborne.f_check_horizontal_wind] in H6, H7.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hs1 & Hs2) | [Hn Hs1]];
    [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _).
  pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(? & le2 & m2 & ? & _ & Hs3 & Hret) | [Hn Hs3]].
  - destruct (exec_seq_inv Hs3) as [(? & le2a & m2a & ? & _ & Hs3a & Hif) | [Hn2 Hs3a]];
      [| destruct (exec_set_inv Hs3a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))].
    destruct (exec_set_inv Hs3a) as (vt & Hvt & _ & -> & -> & _).
    pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->.
    destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr).
    inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'3 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 44) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; first [rewrite hsp_sem_eq_tshort_tint in Hs | rewrite hsp_sem_eq_tint_tint in Hs]; rewrite ?Hne44, ?Hneq in Hs; injection Hs as <- end.
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc.
    destruct (exec_skip_inv Hbr) as (_ & -> & -> & _).
    inv Hret; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    inv H7; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn in Hsc; inv Hsc end; auto.
  - (* Impossible: `if (floor->type == 44)` is false so branch is `Sskip`, `out = Out_normal` *)
    exfalso; destruct (exec_seq_inv Hs3) as [(? & ? & ? & ? & _ & Hs3a & Hif) | [Hn2 Hs3a]];
      [| destruct (exec_set_inv Hs3a) as (? & _ & _ & _ & _ & Ho); exact (Hn2 Ho)].
    destruct (exec_set_inv Hs3a) as (vt & Hvt & _ & -> & -> & _).
    pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->.
    destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr).
    inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'3 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 44) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; first [rewrite hsp_sem_eq_tshort_tint in Hs | rewrite hsp_sem_eq_tint_tint in Hs]; rewrite ?Hne44, ?Hneq in Hs; injection Hs as <- end.
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc.
    destruct (exec_skip_inv Hbr) as (_ & _ & _ & Ho); exact (Hn Ho).
Qed.

Lemma op_mario_update_windy_ground_no_wind :
  forall lp m bm om bf of_ fty t m' vres,
    jrb_linked_core lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf of_) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned of_ + 0) = Some (Vint fty) ->
    Int.eq fty (Int.repr 44) = false ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_windy_ground)
      [Vptr bm om] t m' vres ->
    m' = m.
Proof.
  intros lp m bm om bf of_ fty t m' vres Hcore Hom Hof Hfl Hty Hne44 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & cv & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fl & _ & Hcs & Hfo_ty & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_step.f_mario_update_windy_ground _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario_step.f_mario_update_windy_ground] in H6, H7.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hs1 & Hs2) | [Hn Hs1]];
    [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _).
  pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(? & le2 & m2 & ? & _ & Hs3 & Hret) | [Hn Hs3]];
    [destruct (exec_seq_inv Hs3) as [(? & ? & ? & ? & _ & Hs3a & Hif) | [Hn2 Hs3a]]
    | destruct (exec_seq_inv Hs3) as [(? & ? & ? & ? & _ & Hs3a & Hif) | [Hn2 Hs3a]]];
    try (destruct (exec_set_inv Hs3a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho)));
    (destruct (exec_set_inv Hs3a) as (vt & Hvt & _ & -> & -> & _);
     pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->;
     destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr);
     inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
     lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_step._t'3 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 44) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tshort_tint, Hne44 in Hs; injection Hs as <- end;
     unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc;
     destruct (exec_skip_inv Hbr) as (_ & -> & -> & Ho)).
  - inv Hret; inv H7; reflexivity.
  - exact (False_ind _ (Hn Ho)).
Qed.

Lemma op_mario_update_moving_sand_no_sand :
  forall lp m bm om bf of_ fty t m' vres,
    jrb_linked_core lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf of_) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned of_ + 0) = Some (Vint fty) ->
    Int.eq fty (Int.repr 36) = false ->
    Int.eq fty (Int.repr 37) = false ->
    Int.eq fty (Int.repr 39) = false ->
    Int.eq fty (Int.repr 45) = false ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_moving_sand)
      [Vptr bm om] t m' vres ->
    m' = m.
Proof.
  intros lp m bm om bf of_ fty t m' vres Hcore Hom Hof Hfl Hty H36 H37 H39 H45 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & cv & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fl & _ & Hcs & Hfo_ty & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_step.f_mario_update_moving_sand _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario_step.f_mario_update_moving_sand] in H6, H7.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hs1 & Hs2) | [Hn Hs1]];
    [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _).
  pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(? & le2 & m2 & ? & _ & Hs2a & Hs3) | [Hn Hs2a]];
    [| destruct (exec_set_inv Hs2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs2a) as (vt & Hvt & _ & -> & -> & _).
  pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->.
  (* Helper: evaluate `(floorType == k)` -> false *)
  assert (Hcmp_f : forall leX k, leX ! mario_step._floorType = Some (Vint fty) -> Int.eq fty (Int.repr k) = false ->
    forall v, eval_expr (globalenv lp) empty_env leX m (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr k) tint) tint) v -> v = Vint Int.zero).
  { intros leX k Hlk Hneq v He.
    inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_step._floorType _) _ |- _ => inv H1; [rewrite Hlk in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tint_tint, Hneq in Hs; injection Hs as <-; reflexivity end. }
  assert (Hbody_skip : forall s_then leX mX tX leY mY outX,
    leX ! mario_step._floorType = Some (Vint fty) -> mX = m ->
    exec_stmt function_entry2 (globalenv lp) empty_env leX mX
      (Ssequence (Ssequence (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 36) tint) tint)
          (Sset mario_step._t'1 (Econst_int (Int.repr 1) tint))
          (Sset mario_step._t'1 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 37) tint) tint) tbool)))
        (Sifthenelse (Etempvar mario_step._t'1 tint)
          (Sset mario_step._t'2 (Econst_int (Int.repr 1) tint))
          (Sset mario_step._t'2 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 39) tint) tint) tbool))))
        (Sifthenelse (Etempvar mario_step._t'2 tint)
          (Sset mario_step._t'3 (Econst_int (Int.repr 1) tint))
          (Sset mario_step._t'3 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 45) tint) tint) tbool))))
        (Sifthenelse (Etempvar mario_step._t'3 tint) s_then Sskip)) tX leY mY outX ->
    mY = m /\ outX = Out_normal).
  { intros s_then leX mX tX leY mY outX Hft -> Hst.
    destruct (exec_seq_inv Hst) as [(? & leA & mA & ? & _ & Ha & Hif3) | [Hn Ha]].
    2:{ exfalso; destruct (exec_seq_inv Ha) as [(? & ? & ? & ? & _ & _ & H2) | [Hn1 H1]];
        [destruct (exec_if_inv H2) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (Hn Ho)
        | destruct (exec_seq_inv H1) as [(? & ? & ? & ? & _ & _ & H2) | [Hn2 H0]];
          [destruct (exec_if_inv H2) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (Hn1 Ho)
          | destruct (exec_if_inv H0) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (Hn2 Ho)]]. }
    destruct (exec_seq_inv Ha) as [(? & leB & mB & ? & _ & Hb & Hif2) | [Hn Hb]];
      [| exfalso; destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & H2) | [Hn2 H0]];
         [destruct (exec_if_inv H2) as (? & b & _ & _ & Hx); destruct b; destruct (exec_set_inv Hx) as (? & _ & _ & _ & _ & Ho); exact (Hn Ho)
         | destruct (exec_if_inv H0) as (? & b & _ & _ & Hx); destruct b; destruct (exec_set_inv Hx) as (? & _ & _ & _ & _ & Ho); exact (Hn2 Ho)]].
    destruct (exec_seq_inv Hb) as [(? & leC & mC & ? & _ & Hif0 & Hif1) | [Hn Hif0]];
      [| exfalso; destruct (exec_if_inv Hif0) as (? & b & _ & _ & Hx); destruct b; destruct (exec_set_inv Hx) as (? & _ & _ & _ & _ & Ho); exact (Hn Ho)].
    (* 36 & 37 *)
    destruct (exec_if_inv Hif0) as (v0 & b0 & He0 & Hb0 & Hbr0); pose proof (Hcmp_f _ 36 Hft H36 _ He0) as ->;
      unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite Int.eq_true in Hb0; inv Hb0.
    destruct (exec_set_inv Hbr0) as (v37 & He37 & _ & -> & -> & _);
      inv He37; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      pose proof (Hcmp_f _ 37 Hft H37 _ ltac:(eassumption)) as ->;
      lazymatch goal with Hc : sem_cast _ _ tbool _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; cbn in Hc; rewrite Int.eq_true in Hc; inv Hc end.
    (* 39 *)
    destruct (exec_if_inv Hif1) as (v1 & b1 & He1 & Hb1 & Hbr1);
      inv He1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      unfold bool_val, classify_bool in Hb1; cbn in Hb1; rewrite Int.eq_true in Hb1; inv Hb1.
    destruct (exec_set_inv Hbr1) as (v39 & He39 & _ & -> & -> & _);
      inv He39; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      pose proof (Hcmp_f (PTree.set mario_step._t'1 (Vint Int.zero) leX) 39 (ltac:(rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hft)) H39 _ ltac:(eassumption)) as ->;
      lazymatch goal with Hc : sem_cast _ _ tbool _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; cbn in Hc; rewrite Int.eq_true in Hc; inv Hc end.
    (* 45 *)
    destruct (exec_if_inv Hif2) as (v2 & b2 & He2 & Hb2 & Hbr2);
      inv He2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      unfold bool_val, classify_bool in Hb2; cbn in Hb2; rewrite Int.eq_true in Hb2; inv Hb2.
    destruct (exec_set_inv Hbr2) as (v45 & He45 & _ & -> & -> & _);
      inv He45; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      pose proof (Hcmp_f (PTree.set mario_step._t'2 (Vint Int.zero) (PTree.set mario_step._t'1 (Vint Int.zero) leX)) 45 (ltac:(repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hft)) H45 _ ltac:(eassumption)) as ->;
      lazymatch goal with Hc : sem_cast _ _ tbool _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; cbn in Hc; rewrite Int.eq_true in Hc; inv Hc end.
    (* Final if (_t'3) -> Sskip *)
    destruct (exec_if_inv Hif3) as (v3 & b3 & He3 & Hb3 & Hbr3);
      inv He3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      unfold bool_val, classify_bool in Hb3; cbn in Hb3; rewrite Int.eq_true in Hb3; inv Hb3.
    destruct (exec_skip_inv Hbr3) as (_ & -> & -> & ->); split; reflexivity. }
  destruct (exec_seq_inv Hs3) as [(? & ? & ? & ? & _ & Hbd & Hret) | [Hn Hbd]];
    destruct (Hbody_skip _ _ _ _ _ _ _ (PTree.gss _ _ _) eq_refl Hbd) as [-> Ho].
  - inv Hret; inv H7; reflexivity.
  - exact (False_ind _ (Hn Ho)).
Qed.
