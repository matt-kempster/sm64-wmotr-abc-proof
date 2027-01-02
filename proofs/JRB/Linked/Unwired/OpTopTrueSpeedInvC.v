(* OpTopTrueSpeedInvC.v -- Part C: `stationary_ground_step` & `act_freefall_land_stop`
   zero `fwd/vx/vz`; `update_sliding_angle` post-f1 `100.0f` clamp for `|sv| <= 380`.
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 400L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step mario_actions_stationary mario_actions_moving math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpTopTrueSpeedInvB.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core mario.prog mario_step.prog mario_actions_stationary.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
(* 1. `mario_update_windy_ground` & `mario_update_moving_sand` Return `0` on JRB Floors *)
Local Lemma op_wind_no_wind_ret0 : forall lp m bm om bf of_ fty t m' vres,
  jrb_linked_core lp -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
  Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf of_) -> Mem.load Mint16signed m bf (Ptrofs.unsigned of_ + 0) = Some (Vint fty) ->
  Int.eq fty (Int.repr 44) = false -> eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_windy_ground) [Vptr bm om] t m' vres ->
  m' = m /\ vres = Vint Int.zero.
Proof.
  intros lp m bm om bf of_ fty t m' vres Hcore Hom Hof Hfl Hty H44 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & _ & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fl & _ & Hcs & Hfo_ty & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_step.f_mario_update_windy_ground _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp; cbn [fn_body fn_return mario_step.f_mario_update_windy_ground] in H6, H7.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hs1 & Hs2) | [Hn Hs1]]; [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(? & le2 & m2 & ? & _ & Hs3 & Hret) | [Hn Hs3]];
    [destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hs3a & Hif) | [Hn2 Hs3a]] | destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hs3a & Hif) | [Hn2 Hs3a]]];
    try (destruct (exec_set_inv Hs3a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho)));
    (destruct (exec_set_inv Hs3a) as (vt & Hvt & _ & -> & -> & _); pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->;
     destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr); inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
     lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_step._t'3 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 44) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tshort_tint, H44 in Hs; injection Hs as <- end;
     unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc; destruct (exec_skip_inv Hbr) as (_ & -> & -> & Ho));
    [| exact (False_ind _ (Hn Ho))].
  inv Hret; inv H7; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; split; reflexivity.
Qed.
Local Lemma op_sand_no_sand_ret0 : forall lp m bm om bf of_ fty t m' vres,
  jrb_linked_core lp -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
  Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf of_) -> Mem.load Mint16signed m bf (Ptrofs.unsigned of_ + 0) = Some (Vint fty) ->
  Int.eq fty (Int.repr 36) = false -> Int.eq fty (Int.repr 37) = false -> Int.eq fty (Int.repr 39) = false -> Int.eq fty (Int.repr 45) = false ->
  eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_moving_sand) [Vptr bm om] t m' vres -> m' = m /\ vres = Vint Int.zero.
Proof.
  intros lp m bm om bf of_ fty t m' vres Hcore Hom Hof Hfl Hty H36 H37 H39 H45 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & _ & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fl & _ & Hcs & Hfo_ty & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_step.f_mario_update_moving_sand _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp; cbn [fn_body fn_return mario_step.f_mario_update_moving_sand] in H6, H7.
  destruct (exec_seq_inv H6) as [(? & le1 & m1 & ? & _ & Hs1 & Hs2) | [Hn Hs1]]; [| destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(? & le2 & m2 & ? & _ & Hs2a & Hs3) | [Hn Hs2a]]; [| destruct (exec_set_inv Hs2a) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs2a) as (vt & Hvt & _ & -> & -> & _); pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hof (PTree.gss _ _ _) Hty _ Hvt) as ->.
  assert (Hcmp : forall leX k, leX ! mario_step._floorType = Some (Vint fty) -> Int.eq fty (Int.repr k) = false ->
    forall v, eval_expr (globalenv lp) empty_env leX m (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr k) tint) tint) v -> v = Vint Int.zero)
    by (intros leX k Hlk Hnq v He; inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_step._floorType _) _ |- _ => inv H1; [rewrite Hlk in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tint_tint, Hnq in Hs; injection Hs as <-; reflexivity end).
  assert (Hskip : forall s_t leX tX leY mY outX, leX ! mario_step._floorType = Some (Vint fty) ->
    exec_stmt function_entry2 (globalenv lp) empty_env leX m (Ssequence (Ssequence (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 36) tint) tint) (Sset mario_step._t'1 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'1 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 37) tint) tint) tbool)))
      (Sifthenelse (Etempvar mario_step._t'1 tint) (Sset mario_step._t'2 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'2 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 39) tint) tint) tbool))))
      (Sifthenelse (Etempvar mario_step._t'2 tint) (Sset mario_step._t'3 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'3 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 45) tint) tint) tbool))))
      (Sifthenelse (Etempvar mario_step._t'3 tint) s_t Sskip)) tX leY mY outX -> mY = m /\ outX = Out_normal).
  { intros s_t leX tX leY mY outX Hft Hst; destruct (exec_seq_inv Hst) as [(?&leA&mA&?& _ & Ha & Hif3) | [Hn Ha]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Ha]; reflexivity].
    destruct (exec_seq_inv Ha) as [(?&leB&mB&?& _ & Hb & Hi2) | [Hn Hb]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hb]; reflexivity].
    destruct (exec_seq_inv Hb) as [(?&leC&mC&?& _ & Hi0 & Hi1) | [Hn Hi0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hi0]; reflexivity].
    destruct (exec_if_inv Hi0) as (v0 & b0 & He0 & Hb0 & Hbr0); pose proof (Hcmp _ _ Hft H36 _ He0) as ->; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite Int.eq_true in Hb0; inv Hb0;
      destruct (exec_set_inv Hbr0) as (vs0 & Hvs0 & _ & -> & -> & _); inv Hvs0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft H37 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end.
    assert (Hft1 : (PTree.set mario_step._t'1 (Vint Int.zero) leX) ! mario_step._floorType = Some (Vint fty)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hft).
    destruct (exec_if_inv Hi1) as (v1 & b1 & He1 & Hb1 & Hbr1); inv He1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      unfold bool_val, classify_bool in Hb1; cbn in Hb1; rewrite Int.eq_true in Hb1; inv Hb1;
      destruct (exec_set_inv Hbr1) as (vs1 & Hvs1 & _ & -> & -> & _); inv Hvs1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft1 H39 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end.
    assert (Hft2 : (PTree.set mario_step._t'2 (Vint Int.zero) (PTree.set mario_step._t'1 (Vint Int.zero) leX)) ! mario_step._floorType = Some (Vint fty)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hft1).
    destruct (exec_if_inv Hi2) as (v2 & b2 & He2 & Hb2 & Hbr2); inv He2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      unfold bool_val, classify_bool in Hb2; cbn in Hb2; rewrite Int.eq_true in Hb2; inv Hb2;
      destruct (exec_set_inv Hbr2) as (vs2 & Hvs2 & _ & -> & -> & _); inv Hvs2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft2 H45 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end.
    destruct (exec_if_inv Hif3) as (v3 & b3 & He3 & Hb3 & Hbr3); inv He3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      unfold bool_val, classify_bool in Hb3; cbn in Hb3; rewrite Int.eq_true in Hb3; inv Hb3; destruct (exec_skip_inv Hbr3) as (_ & -> & -> & ->); split; reflexivity. }
  destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hbody & Hret) | [Hn Hbody]];
    [destruct (Hskip _ _ _ _ _ _ (PTree.gss _ _ _) Hbody) as [-> _]; inv Hret; inv H7;
     lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
     lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; split; reflexivity
    |destruct (Hskip _ _ _ _ _ _ (PTree.gss _ _ _) Hbody) as [_ Ho]; exact (False_ind _ (Hn Ho))].
Qed.
(* 2. `stationary_ground_step` & `act_freefall_land_stop` Zero `fwd`/`vx`/`vz` *)
Theorem op_stationary_ground_step_zeros_vel :
  forall lp m bm b_o om_o bf ofl bsin ftype t m' vres,
    jrb_linked_core lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> b_o <> bm -> bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin -> Mem.valid_block m b_o ->
    Mem.load Mptr m bm 136 = Some (Vptr b_o om_o) -> Mem.load Mptr m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_stationary_ground_step) [Vptr bm Ptrofs.zero] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm 72 = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm 80 = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_R fv' = 0%R /\ f32_fin vx' /\ f32_R vx' = 0%R /\ f32_fin vz' /\ f32_R vz' = 0%R.
Proof.
  intros lp m bm b_o om_o bf ofl bsin ftype t m' vres Hcore Hsym Hne_sin Hne_o Hne_fl Hofl Hsin Hvbo Lmo Lfl Lft (H36 & H37 & H39 & H44 & H45) Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & _ & _ & Hcm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sfv & _ & Hr_sand & Hr_wind & _).
  assert (Hr_vc : resolves_lp lp math_util._vec3f_copy (Internal math_util.f_vec3f_copy)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_math_util lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal math_util.f_vec3f_copy))))]).
  assert (Hr_vs : resolves_lp lp math_util._vec3s_set (Internal math_util.f_vec3s_set)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_math_util lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal math_util.f_vec3s_set))))]).
  destruct (check_ms_mo_pos_elim _ _ _ (fun id co H => linkorder_genv_cenv_extends lp mario_actions_moving.prog id co (jrb_core_LO_moving lp Hcore) H) check_ms_mo_pos_true Hcm) as [Hfo_mo Hfo_pos].
  destruct (eval_funcall_no_vars_ret _ _ mario_step.f_stationary_ground_step _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp; cbn [fn_body mario_step.f_stationary_ground_step] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_mo & Hex1) | [Hn Hs_mo]]; [| destruct (exec_set_inv Hs_mo) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_mo) as (vmo & Hvmo & _ & -> & -> & _); unfold Mptr in Lmo, Lfl; change Archi.ptr64 with false in Lmo, Lfl.
  assert (H0 : Ptrofs.unsigned Ptrofs.zero + 256 <= Ptrofs.max_unsigned) by (change (Ptrofs.unsigned Ptrofs.zero) with 0; change Ptrofs.max_unsigned with 4294967295; lia).
  pose proof (hsp_eval_ptr_field_read _ _ _ mario_step._m _ _ _ bm Ptrofs.zero _ _ _ _ Hcm Hfo_mo ltac:(lia) H0 (PTree.gss _ _ _) ltac:(change (Ptrofs.unsigned Ptrofs.zero + 136) with 136; exact Lmo) _ Hvmo) as ->.
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hs_sr & Hex2) | [Hn Hs_sr]]; [| destruct (exec_set_inv Hs_sr) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_sr) as (? & _ & _ & -> & -> & _).
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hc_sfv & Hex3) | [Hn Hc_sfv]]; [| destruct (exec_call_inv Hc_sfv) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_sfv) as (?&?&?& vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sfv & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sfv Ha Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hx; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (op_mario_set_forward_vel_zero_full lp m bm Ptrofs.zero bsin _ _ _ Hcore Hsym Hne_sin H0 Hsin Hfc_sfv)
    as (fv' & vx' & vz' & Lfv3 & Lvx3 & Lvz3 & Hffv & Hrfv & Hfvx & Hrvx & Hfvz & Hrvz & Hu3);
    change (Ptrofs.unsigned Ptrofs.zero + 84) with 84 in Lfv3; change (Ptrofs.unsigned Ptrofs.zero + 72) with 72 in Lvx3; change (Ptrofs.unsigned Ptrofs.zero + 80) with 80 in Lvz3.
  assert (Lfl3 : Mem.load Mint32 m3 bm (Ptrofs.unsigned Ptrofs.zero + 104) = Some (Vptr bf ofl)) by (change (Ptrofs.unsigned Ptrofs.zero + 104) with 104; eapply Mem.load_unchanged_on; [exact Hu3 | intros i Hi; right; right; change (Ptrofs.unsigned Ptrofs.zero) with 0; cbn [size_chunk] in Hi; lia | exact Lfl]).
  assert (Lft3 : Mem.load Mint16signed m3 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (eapply Mem.load_unchanged_on; [exact Hu3 | intros; left; exact Hne_fl | exact Lft]).
  assert (Hvbm3 : Mem.valid_block m3 bm) by (eapply Mem.load_valid_access in Lfv3 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 84 ltac:(cbn; lia))).
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hsand & Hex4) | [Hn Hsand]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsand]; reflexivity].
  destruct (exec_seq_inv Hsand) as [(?&?&?&?& _ & Hc_s & Hs_s) | [Hn Hc_s]]; [| destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_s) as (?&?&?& vf1 & va1 & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc_s & -> & _); cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_sand Ha1 Hff1) as ->.
  inv Hargs1; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (op_sand_no_sand_ret0 lp m3 bm Ptrofs.zero bf ofl ftype _ _ _ Hcore H0 Hofl Lfl3 Lft3 H36 H37 H39 H45 Hfc_s) as [-> ->].
  destruct (exec_set_inv Hs_s) as (vs & Hvs & _ & -> & -> & _); inv Hvs; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hwind & Hex5) | [Hn Hwind]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hwind]; reflexivity].
  destruct (exec_seq_inv Hwind) as [(?&?&?&?& _ & Hc_w & Hs_w) | [Hn Hc_w]]; [| destruct (exec_call_inv Hc_w) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_w) as (?&?&?& vf2 & va2 & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc_w & -> & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->.
  inv Hargs2; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (op_wind_no_wind_ret0 lp m3 bm Ptrofs.zero bf ofl ftype _ _ _ Hcore H0 Hofl Lfl3 Lft3 H44 Hfc_w) as [-> ->].
  destruct (exec_set_inv Hs_w) as (vw & Hvw & _ & -> & -> & _); inv Hvw; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_step._takeStep _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gso, PTree.gss in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_step._t'2 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => cbn in Hs; rewrite ?Int.or_zero in Hs; inv Hs end.
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Hif & Hret) | [Hn Hif]]; [| exfalso; apply Hn; destruct (exec_if_inv Hif) as (v0 & b0 & He0 & Hb0 & Hbr);
    inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; eapply stmt_is_normal_sound; [| exact Hbr]; reflexivity].
  destruct (exec_if_inv Hif) as (v0 & b0 & He0 & Hb0 & Helse); inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; inv Hret.
  assert (Hmo_else : forall leX mX f tf vv, leX ! mario_step._marioObj = Some (Vptr b_o om_o) ->
    eval_expr (globalenv lp) empty_env leX mX (Efield (Efield (Efield (Ederef (Etempvar mario_step._marioObj (tptr (Tstruct mario_step._Object noattr))) (Tstruct mario_step._Object noattr)) mario_step._header (Tstruct mario_step._ObjectNode noattr)) mario_step._gfx (Tstruct mario_step._GraphNodeObject noattr)) f tf) vv ->
    (match tf with Tarray _ _ _ => True | _ => False end) -> exists o_d, vv = Vptr b_o o_d).
  { intros leX mX f tf vv Hlo He Htf; clear -Hlo He Htf; destruct tf; try contradiction;
    repeat match goal with
    | H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end
    | H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end
    | H1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H1; [rewrite Hlo in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
    end; eexists; reflexivity. }
  assert (Hu_fin : Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 96) m3 m').
  { destruct (exec_seq_inv Helse) as [(? & le5a & m5a & ? & _ & Hpy_set & Helse2) | [Hn Hpy_set]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hpy_set]; reflexivity].
    assert (Hu5a : Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 96) m3 m5a).
    { eapply proj1, (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m3 _ _ _ _ _ bm Ptrofs.zero mario_step._m [] [mario_step._pos] [] Hpy_set);
        [vm_cast_no_check (eq_refl true) | cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss | exact H0
        | intros ? ? ? ? [] | intros f co ofs bf0 [<- | []] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_pos in Hfo; inv Hfo; repeat split; try lia; intros i Hi [_ Hw]; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hi; lia | intros ? ? ? ? ? ? ? ? []]. }
    assert (Hlo5a : le5a ! mario_step._marioObj = Some (Vptr b_o om_o)) by (destruct (exec_seq_inv Hpy_set) as [(?&?&?&?& _ & S0 & Ha_py) | [Hn S0]]; [destruct (exec_set_inv S0) as (?&_&_&->&->&_); destruct (exec_assign_inv Ha_py) as (?&?&?&?&?& _&_&_&_&_&->&_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss | destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]).
    destruct (exec_seq_inv Helse2) as [(? & le5b & m5b & ? & _ & Hc_vc & Helse3) | [Hn Hc_vc]]; [| destruct (exec_call_inv Hc_vc) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc_vc) as (?&?&?& vf3 & va3 & fd3 & vr3 & Hcf3 & Ha3 & Hargs3 & Hff3 & _ & Hfc_vc & -> & _); cbn [typeof classify_fun] in Hcf3; inv Hcf3; pose proof (ose_call_resolve_lp Hr_vc Ha3 Hff3) as ->.
    inv Hargs3; lazymatch goal with He1 : eval_expr _ _ _ _ (Efield _ mario_step._pos _) _ |- _ => destruct (Hmo_else _ _ _ _ _ Hlo5a He1 I) as (od1 & ->) end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
    assert (Hvbm5a : Mem.valid_block m5a bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu5a | exact Hvbm3]).
    assert (Hvbo5a : Mem.valid_block m5a b_o) by (eapply Mem.valid_block_unchanged_on; [exact Hu5a | eapply Mem.valid_block_unchanged_on; [exact Hu3 | exact Hvbo]]).
    pose proof (vec3_ptr_arg_unchanged_other (globalenv lp) _ m5a b_o od1 _ _ _ _ bm (or_introl eq_refl) Hne_o Hvbm5a Hvbo5a Hfc_vc) as Hu5b.
    destruct (exec_seq_inv Helse3) as [(? & le5c & m5c & ? & _ & Hs_fa & Hc_vs) | [Hn Hs_fa]]; [| destruct (exec_set_inv Hs_fa) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs_fa) as (v_fa & _ & _ & -> & -> & _).
    destruct (exec_call_inv Hc_vs) as (?&?&?& vf4 & va4 & fd4 & vr4 & Hcf4 & Ha4 & Hargs4 & Hff4 & _ & Hfc_vs & -> & _); cbn [typeof classify_fun] in Hcf4; inv Hcf4; pose proof (ose_call_resolve_lp Hr_vs Ha4 Hff4) as ->.
    assert (Hlo5c : (PTree.set mario_step._t'4 v_fa (set_opttemp None vr3 le5a)) ! mario_step._marioObj = Some (Vptr b_o om_o)) by (cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlo5a).
    inv Hargs4; lazymatch goal with He1 : eval_expr _ _ _ _ (Efield _ mario_step._angle _) _ |- _ => destruct (Hmo_else _ _ _ _ _ Hlo5c He1 I) as (od2 & ->) end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
    assert (Hvbm5b : Mem.valid_block m5b bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu5b | exact Hvbm5a]).
    assert (Hvbo5b : Mem.valid_block m5b b_o) by (eapply Mem.valid_block_unchanged_on; [exact Hu5b | exact Hvbo5a]).
    pose proof (vec3_ptr_arg_unchanged_other (globalenv lp) _ m5b b_o od2 _ _ _ _ bm (or_intror eq_refl) Hne_o Hvbm5b Hvbo5b Hfc_vs) as Hu5c.
    eapply Mem.unchanged_on_trans; [exact Hu5a | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu5b | intros b _ [-> _] _; reflexivity] | eapply Mem.unchanged_on_implies; [exact Hu5c | intros b _ [-> _] _; reflexivity]]]. }
  exists fv', vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption; (eapply Mem.load_unchanged_on; [exact Hu_fin | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]).
Qed.
(* 3. `act_freefall_land_stop` -> `landing_step` -> `stationary_ground_step` Zeros `fwd/vx/vz` *)
Theorem op_act_freefall_land_stop_zeros_vel :
  forall lp m bm b_o om_o bf ofl bsin ftype t m' vres,
    jrb_linked_core lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> b_o <> bm -> bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin -> Mem.valid_block m b_o ->
    Mem.load Mptr m bm 136 = Some (Vptr b_o om_o) -> Mem.load Mptr m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    (forall m0 t0 m1 v1, eval_funcall function_entry2 (globalenv lp) m0 (Internal mario_actions_stationary.f_check_common_landing_cancels) [Vptr bm Ptrofs.zero; Vint Int.zero] t0 m1 v1 -> v1 = Vint Int.zero /\ m1 = m0) ->
    (forall m0 a0 t0 m1 v1, eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_set_mario_animation) [Vptr bm Ptrofs.zero; a0] t0 m1 v1 -> Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 88) m0 m1) ->
    (forall m0 a0 a1 t0 m1 v1, eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_set_mario_action) [Vptr bm Ptrofs.zero; a0; a1] t0 m1 v1 -> Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 88) m0 m1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_stationary.f_act_freefall_land_stop) [Vptr bm Ptrofs.zero] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm 72 = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm 80 = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_R fv' = 0%R /\ f32_fin vx' /\ f32_R vx' = 0%R /\ f32_fin vz' /\ f32_R vz' = 0%R.
Proof.
  intros lp m bm b_o om_o bf ofl bsin ftype t m' vres Hcore Hsym Hns Hno Hnf Hofl Hsin Hvbo Lmo Lfl Lft Hnsw Hcanc Hanim Hsma Hfc.
  assert (Hr_c : resolves_lp lp mario_actions_stationary._check_common_landing_cancels (Internal mario_actions_stationary.f_check_common_landing_cancels)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_stationary lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario_actions_stationary.f_check_common_landing_cancels))))]).
  assert (Hr_ls : resolves_lp lp mario_actions_stationary._landing_step (Internal mario_actions_stationary.f_landing_step)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_stationary lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario_actions_stationary.f_landing_step))))]).
  assert (Hr_sgs : resolves_lp lp mario_step._stationary_ground_step (Internal mario_step.f_stationary_ground_step)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario_step lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario_step.f_stationary_ground_step))))]).
  assert (Hr_an : resolves_lp lp mario._set_mario_animation (Internal mario.f_set_mario_animation)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_set_mario_animation))))]).
  assert (Hr_end : resolves_lp lp mario._is_anim_at_end (Internal mario.f_is_anim_at_end)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_is_anim_at_end))))]).
  assert (Hr_sma : resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action)) by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_set_mario_action))))]).
  assert (Hro_end : forall m0 va0 t0 m1 v1, eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_is_anim_at_end) va0 t0 m1 v1 -> m1 = m0)
    by (intros m0 va0 t0 m1 v1 Hfe; destruct (eval_funcall_no_vars_ret _ _ mario.f_is_anim_at_end _ _ _ _ eq_refl Hfe) as (?&?&?& _ & Hx & _); eapply stmt_no_assign_no_call_readonly; [exact Hx | cbn [fn_body mario.f_is_anim_at_end stmt_ok]; repeat split]).
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_stationary.f_act_freefall_land_stop _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp; cbn [fn_body mario_actions_stationary.f_act_freefall_land_stop] in Hex.
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hchk & Hex1) | [Hn Hchk]];
    [| destruct (exec_seq_inv Hchk) as [(?&?&?&?& _ & Hc0 & Hif0) | [Hn0 Hc0]]; [| destruct (exec_call_inv Hc0) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn0 Ho))];
       destruct (exec_call_inv Hc0) as (?&?&?&?&?&?&?& Hcf & Ha & Hargs & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_c Ha Hff) as ->;
       inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hx; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
       repeat match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc | Hc : sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end;
       destruct (Hcanc _ _ _ _ Hfc0) as [-> ->]; destruct (exec_if_inv Hif0) as (?&b0&He0&Hb0&Hbr0);
       inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
       unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; destruct (exec_skip_inv Hbr0) as (_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  assert (Hm1 : m1 = m /\ le1 ! mario_actions_stationary._m = Some (Vptr bm Ptrofs.zero)).
  { destruct (exec_seq_inv Hchk) as [(?&?&?&?& _ & Hc0 & Hif0) | [Hn0 Hc0]]; [| destruct (exec_call_inv Hc0) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn0 Ho))].
    destruct (exec_call_inv Hc0) as (?&?&?&?&?&?&?& Hcf & Ha & Hargs & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_c Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hx; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
      repeat match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc | Hc : sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
    destruct (Hcanc _ _ _ _ Hfc0) as [-> ->]; destruct (exec_if_inv Hif0) as (?&b0&He0&Hb0&Hbr0);
      inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; destruct (exec_skip_inv Hbr0) as (_&->&->&_); split; [reflexivity | cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); apply PTree.gss]. }
  destruct Hm1 as [-> Hlm1]; destruct (exec_seq_inv Hex1) as [(?&?&m2&?& _ & Hcls & Hret) | [Hn Hcls]]; [| destruct (exec_call_inv Hcls) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  inv Hret; destruct (exec_call_inv Hcls) as (?&?&?&?&?&?&?& Hcf & Ha & Hargs & Hff & _ & Hfc_ls & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_ls Ha Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite Hlm1 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_stationary.f_landing_step _ _ _ _ eq_refl Hfc_ls) as (la0 & la' & oa & Hbpa & Hexa & _); cbn in Hbpa; inv Hbpa; cbn [fn_body mario_actions_stationary.f_landing_step] in Hexa.
  destruct (exec_seq_inv Hexa) as [(?&la1&m_sgs&?& _ & Hc_sgs & Hexa1) | [Hn Hc_sgs]]; [| destruct (exec_call_inv Hc_sgs) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_sgs) as (?&?&?&?&?&?&?& Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc_sgs & -> & _); cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_sgs Ha1 Hff1) as ->.
  inv Hargs1; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  destruct (op_stationary_ground_step_zeros_vel lp m bm b_o om_o bf ofl bsin ftype _ _ _ Hcore Hsym Hns Hno Hnf Hofl Hsin Hvbo Lmo Lfl Lft Hnsw Hfc_sgs)
    as (fv' & vx' & vz' & Lfv1 & Lvx1 & Lvz1 & Hffv & Hrfv & Hfvx & Hrvx & Hfvz & Hrvz).
  destruct (exec_seq_inv Hexa1) as [(?&la2&m_an&?& _ & Hc_an & Hexa2) | [Hn Hc_an]]; [| destruct (exec_call_inv Hc_an) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_an) as (?&?&?&?&?&?&?& Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc_an & -> & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_an Ha2 Hff2) as ->.
  inv Hargs2; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  pose proof (Hanim _ _ _ _ _ Hfc_an) as Hu_an.
  assert (Hu_tail : Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 88) m_an m').
  { destruct (exec_seq_inv Hexa2) as [(?&?&?&?& _ & Hs0 & Hr0) | [_ Hs0]]; [inv Hr0 |];
    (destruct (exec_seq_inv Hs0) as [(?&?&?&?& _ & Hc_e & Hif_e) | [Hn Hc_e]]; [| destruct (exec_call_inv Hc_e) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
     destruct (exec_call_inv Hc_e) as (?&?&?&?&?&?&?& Hcf3 & Ha3 & _ & Hff3 & _ & Hfc_e & -> & _); cbn [typeof classify_fun] in Hcf3; inv Hcf3; pose proof (ose_call_resolve_lp Hr_end Ha3 Hff3) as ->; rewrite (Hro_end _ _ _ _ _ Hfc_e) in *;
     destruct (exec_if_inv Hif_e) as (?&be&_&_&Hbre); destruct be; [| destruct (exec_skip_inv Hbre) as (_&->&->&_); apply Mem.unchanged_on_refl];
     destruct (exec_seq_inv Hbre) as [(?&?&?&?& _ & Hc_s & Hr_s) | [Hn Hc_s]]; [| destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; inv Hr_s;
     destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& Hcf4 & Ha4 & Hargs4 & Hff4 & _ & Hfc_s & -> & _); cbn [typeof classify_fun] in Hcf4; inv Hcf4; pose proof (ose_call_resolve_lp Hr_sma Ha4 Hff4) as ->;
     inv Hargs4; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
     lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
     lazymatch goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; exact (Hsma _ _ _ _ _ _ Hfc_s)). }
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_an Hu_tail) as Hu_all.
  exists fv', vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption; (eapply Mem.load_unchanged_on; [exact Hu_all | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]).
Qed.
