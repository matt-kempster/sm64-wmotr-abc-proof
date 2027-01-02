(* ======================================================================= *)
(* OpClightHSpeedEval.v — Final ClightBigstep Speed-Update Capstone        *)
(*                                                                         *)
(* Completes Deliverable (c) by tying `OpHSpeedCeiling120` Flocq bounds    *)
(* via `ClightBigstep.eval_funcall` directly to ALL 6 lifted VERSION_JP C  *)
(* speed-update functions inside `jrb_linked_core lp`:                     *)
(*   1. `mario_actions_submerged.f_update_swimming_speed`                  *)
(*   2. `mario_actions_airborne.f_update_air_with_turn`                    *)
(*   3. `mario_actions_airborne.f_update_air_without_turn`                 *)
(*   4. `mario_actions_moving.f_update_walking_speed` (+ `apply_slope_accel`)*)
(*   5. `mario_actions_moving.f_update_sliding_angle`                      *)
(*   6. `mario_actions_moving.f_update_sliding`                            *)
(* Consumes ONLY `JRBTopSpec.spec_extcall_abi_ok` + `gSineTable_intact`.   *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario mario_actions_moving mario_actions_airborne mario_actions_submerged
  math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpPerformStepLoops
  OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers
  OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedAirTurn
  OpClightHSpeedAirNoTurn OpClightHSpeedSlope OpClightHSpeedWalk
  OpClightHSpeedSlideAngle OpClightHSpeedSlideHelpers.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Full `ClightBigstep.eval_funcall` on `f_update_sliding`              *)
(* ======================================================================= *)

Theorem op_update_sliding_eval_funcall :
  forall lp m b_save bm om b_pool bf ofl bsin ftype im fv0 svx0 svz0 nx nz stopSpd t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 120)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_sliding)
      [Vptr bm om; Vsingle stopSpd] t m' vres ->
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 111)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 111)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype im fv0 svx0 svz0 nx nz stopSpd t m' vres
    Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl Hsin Hfl Hft Hnsw Hnx Hnz Hfnx Hfnz Hn_le
    Him Hfim Him_rg Hfv0 Hffv0 Hfv0_b Hsvx0 Hsvz0 Hfsvx0 Hfsvz0 Hnorm0 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & _ & _ & Hfo_im & _ & _ & _ & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & _ & _ & Hr_usa & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_gfc & Hr_fis & Hr_sfv & _ & _ & _ & Hr_sqrtf).
  destruct (op_hspeed_helpers_readonly lp Hcore)
    as (_ & _ & _ & _ & _ & _ & Hro_gfc & Hro_fis).
  pose proof (fun mX HsinX HflX HftX HnxX HnzX svxX svzX accX lossX HsvxX HsvzX HfsvxX HfsvzX HxbX HzbX HfaX HarX HflsX HlrX tX mX' vX =>
    op_update_sliding_angle_eval_funcall_gen lp mX b_save bm om b_pool bf ofl bsin ftype
      svxX svzX accX lossX nx nz (1005 / 10)%R 10%R (10005 / 10000)%R 111%R tX mX' vX
      Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl HsinX HflX HftX Hnsw HnxX HnzX Hfnx Hfnz Hn_le
      HsvxX HsvzX HfsvxX HfsvzX HxbX HzbX ltac:(lra) HfaX HarX ltac:(lra) HflsX HlrX ltac:(lra) ltac:(lra) ltac:(lra)) as Husa_gen.
  pose proof (fun mX HsinX tX mX' vX =>
    op_mario_set_forward_vel_zero lp mX bm om bsin tX mX' vX Hcore Hsym_sin Hne_sin Hom HsinX) as Hsfv_zero.
  clear Hcore.
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_update_sliding _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_update_sliding] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  assert (Hsin_st : forall ch mA ofs v mB,
    Mem.store ch mA bm ofs v = Some mB -> gSineTable_intact mA bsin -> gSineTable_intact mB bsin)
    by (intros ch mA ofs v mB Hst Hs; eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hs]).
  (* 1-2. `stopped = 0; intendedDYaw = m->intendedYaw - m->slideYaw;` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_st & Hex1) | [Hn Hs_st]];
    [| destruct (exec_set_inv Hs_st) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_st) as (? & _ & _ & -> & -> & _).
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hs_dy & Hex2) | [Hn Hs_dy]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs_dy]; reflexivity].
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hs_dy ltac:(reflexivity)) as (-> & _ & Hm_le2);
    rewrite PTree.gso, Hle0_m in Hm_le2 by (apply Pos.eqb_neq; reflexivity).
  (* 3-4. `forward = coss(intendedDYaw); sideward = sins(intendedDYaw);` *)
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hs_fwd & Hex3) | [Hn Hs_fwd]];
    [| destruct (exec_set_inv Hs_fwd) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_fwd) as (vfwd0 & Hvfwd0 & _ & -> & -> & _).
  assert (Hfwd0_u : exists s, vfwd0 = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R)
    by (eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin | | exact Hvfwd0]; left; reflexivity);
    destruct Hfwd0_u as (fwd0 & -> & Hffwd0 & Hfwd0_rg).
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hs_sw & Hex4) | [Hn Hs_sw]];
    [| destruct (exec_set_inv Hs_sw) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_sw) as (vsw & Hvsw & _ & -> & -> & _).
  assert (Hsw_u : exists s, vsw = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R)
    by (eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin | | exact Hvsw]; left; reflexivity);
    destruct Hsw_u as (sw & -> & Hfsw & Hsw_rg).
  assert (Hm_le4 : (PTree.set mario_actions_moving._sideward (Vsingle sw) (PTree.set mario_actions_moving._forward (Vsingle fwd0) le2)) ! mario_actions_moving._m = Some (Vptr bm om))
    by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le2).
  assert (Hfwd_le4 : (PTree.set mario_actions_moving._sideward (Vsingle sw) (PTree.set mario_actions_moving._forward (Vsingle fwd0) le2)) ! mario_actions_moving._forward = Some (Vsingle fwd0))
    by (rewrite PTree.gso, PTree.gss by (apply Pos.eqb_neq; reflexivity); reflexivity).
  assert (Hsw_le4 : (PTree.set mario_actions_moving._sideward (Vsingle sw) (PTree.set mario_actions_moving._forward (Vsingle fwd0) le2)) ! mario_actions_moving._sideward = Some (Vsingle sw))
    by (rewrite PTree.gss; reflexivity).
  (* 5. Optional `if (forward < 0 && m->forwardVel >= 0) forward *= 0.5 + 0.5*fv/100;` *)
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hif_fwd & Hex5) | [Hn Hif_fwd]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hif_fwd]; reflexivity].
  assert (Hstep5 : m5 = m /\ le5 ! mario_actions_moving._m = Some (Vptr bm om) /\
                   le5 ! mario_actions_moving._sideward = Some (Vsingle sw) /\
                   exists fwd1 : float32, le5 ! mario_actions_moving._forward = Some (Vsingle fwd1) /\
                     f32_fin fwd1 /\ (-12 / 10 <= f32_R fwd1 <= 1)%R).
  { destruct (exec_seq_inv Hif_fwd) as [(? & le4a & m4a & ? & _ & Hcond & Hact) | [Hn Hcond]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcond]; reflexivity].
    destruct (exec_if_inv Hcond) as (vc0 & b0 & Hec0 & Hbc0 & Hbr0).
    inv Hec0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._forward _) _ |- _ => inv H1; [rewrite Hfwd_le4 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt _ _ _ ltac:(auto)) in Hs; injection Hs as <- end.
    destruct hsp_f32_consts as ([Hf0 Hv0] & _).
    unfold bool_val, classify_bool, Val.of_bool in Hbc0; cbn in Hbc0;
      destruct (Float32.cmp Clt fwd0 (Float32.of_bits (Int.repr 0))) eqn:Hcmp0; cbn in Hbc0; inv Hbc0.
    - (* `forward < 0` *)
      assert (Hfwd_neg : (f32_R fwd0 < 0)%R) by (pose proof (proj1 (f32_cmp_iff_R Clt _ _ Hffwd0 Hf0) Hcmp0); lra).
      destruct (exec_seq_inv Hbr0) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S0) as (v31 & Hv31 & _ & -> & -> & _).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le4 Hv31) as Hld31; rewrite Hfv0 in Hld31; injection Hld31 as <-.
      destruct (exec_set_inv S1) as (vt1 & Hvt1 & _ & -> & -> & _).
      inv Hvt1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
          inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'31 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Oge Cge _ _ _ ltac:(auto)) in Hs; injection Hs as <- end end;
        lazymatch goal with Hc : sem_cast _ _ tbool _ = Some _ |- _ =>
          cbn [typeof sem_cast classify_cast] in Hc; unfold Val.of_bool in Hc;
          destruct (Float32.cmp Cge fv0 (Float32.of_bits (Int.repr 0))) eqn:Ec_ge; cbn in Hc; rewrite ?Int.eq_false, ?Int.eq_true in Hc by discriminate; inv Hc end.
      + (* `fv0 >= 0` -> scale `forward`! *)
        assert (Hfv_nn : (0 <= f32_R fv0)%R) by (pose proof (proj1 (f32_cmp_iff_R Cge _ _ Hffv0 Hf0) Ec_ge); lra).
        destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
        inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
        unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_false in Hbc1 by discriminate; inv Hbc1.
        destruct (exec_seq_inv Hbr1) as [(? & ? & ? & ? & _ & Sa & Sb) | [Hn Sa]]; [| destruct (exec_set_inv Sa) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv Sa) as (v30 & Hv30 & _ & -> & -> & _).
        assert (Hm_4a : (PTree.set mario_actions_moving._t'1 (Vint Int.one) (PTree.set mario_actions_moving._t'31 (Vsingle fv0) (PTree.set mario_actions_moving._sideward (Vsingle sw) (PTree.set mario_actions_moving._forward (Vsingle fwd0) le2)))) ! mario_actions_moving._m = Some (Vptr bm om))
          by (rewrite PTree.gso, PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4a Hv30) as Hld30; rewrite Hfv0 in Hld30; injection Hld30 as <-.
        destruct (exec_set_inv Sb) as (vf1 & Hvf1 & _ & -> & -> & _).
        inv Hvf1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._forward _) _ |- _ => inv H1; [lazymatch goal with E : (PTree.set mario_actions_moving._t'30 _ _) ! mario_actions_moving._forward = Some _ |- _ => rewrite PTree.gso, PTree.gso, PTree.gso, Hfwd_le4 in E by (apply Pos.eqb_neq; reflexivity); injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
            inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
              inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H3 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
                inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
                lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H4; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
                lazymatch goal with H4 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'30 _) _ |- _ => inv H4; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
                lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
              lazymatch goal with H3 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
        pose proof (Rabs_le_inv _ _ Hfv0_b).
        destruct (hsp_f32_slide_fwd_scale fwd0 fv0 Hffwd0 Hffv0 ltac:(lra) ltac:(lra)) as [Hff1 Hbf1].
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | rewrite PTree.gso, PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4a
          | rewrite PTree.gso, PTree.gso, PTree.gso, PTree.gso, PTree.gss by (apply Pos.eqb_neq; reflexivity); reflexivity
          | eexists; repeat match goal with |- _ /\ _ => split end; [rewrite ?PTree.gss; reflexivity | exact Hff1 | lra | lra] ].
      + (* `fv0 < 0` -> skip *)
        destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
        inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
        unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_true in Hbc1; inv Hbc1.
        destruct (exec_skip_inv Hbr1) as (_ & -> & -> & _).
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | rewrite PTree.gso, PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4
          | rewrite PTree.gso, PTree.gso, PTree.gss by (apply Pos.eqb_neq; reflexivity); reflexivity
          | exists fwd0; repeat match goal with |- _ /\ _ => split end; [rewrite PTree.gso, PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfwd_le4 | exact Hffwd0 | lra | lra] ].
    - (* `forward >= 0` -> `_t'1 = 0` -> skip *)
      destruct (exec_set_inv Hbr0) as (vt1 & Hvt1 & _ & -> & -> & _).
      inv Hvt1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
      inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_true in Hbc1; inv Hbc1.
      destruct (exec_skip_inv Hbr1) as (_ & -> & -> & _).
      repeat match goal with |- _ /\ _ => split end;
        [ reflexivity
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4
        | rewrite PTree.gso, ?PTree.gss by (apply Pos.eqb_neq; reflexivity); reflexivity
        | exists fwd0; repeat match goal with |- _ /\ _ => split end; [rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfwd_le4 | exact Hffwd0 | lra | lra] ]. }
  destruct Hstep5 as (-> & Hm_le5 & Hsw_le5 & fwd1 & Hfwd_le5 & Hffwd1 & Hfwd1_rg).
  (* 6. `switch (mario_get_floor_class(m))`: all 4 branches yield `0 <= accel <= 10`, `|loss| <= 10005/10000`, `m` unchanged! *)
  assert (Hsw_case : forall c_acc c_loss tid0 leA mA tA leB mB outA,
    f32_fin c_acc -> (0 <= f32_R c_acc <= 10)%R ->
    f32_fin c_loss -> (9199 / 10000 <= f32_R c_loss <= 9801 / 10000)%R ->
    leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    leA ! mario_actions_moving._forward = Some (Vsingle fwd1) ->
    leA ! mario_actions_moving._sideward = Some (Vsingle sw) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    mario_actions_moving._m <> tid0 -> mario_actions_moving._forward <> tid0 ->
    mario_actions_moving._sideward <> tid0 -> mario_actions_moving._accel <> tid0 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset mario_actions_moving._accel (Econst_single c_acc tfloat))
        (Ssequence
          (Ssequence
            (Sset tid0 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._intendedMag tfloat))
            (Sset mario_actions_moving._lossFactor
              (Ebinop Oadd
                (Ebinop Omul
                  (Ebinop Omul
                    (Ebinop Odiv (Etempvar tid0 tfloat) (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat)
                    (Etempvar mario_actions_moving._forward tfloat) tfloat)
                  (Econst_single (Float32.of_bits (Int.repr 1017370378)) tfloat) tfloat)
                (Econst_single c_loss tfloat) tfloat)))
          Sbreak)) tA leB mB outA ->
    mB = mA /\ outA = Out_break /\
    leB ! mario_actions_moving._m = Some (Vptr bm om) /\
    leB ! mario_actions_moving._sideward = Some (Vsingle sw) /\
    leB ! mario_actions_moving._accel = Some (Vsingle c_acc) /\
    exists loss : float32,
      leB ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
      f32_fin loss /\ (0 <= Rabs (f32_R loss) <= 10005 / 10000)%R).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hex5 Hfc.
    intros c_acc c_loss tid0 leA mA tA leB mB outA Hfca Hca Hfcl Hcl HmA HfwdA HswA HimA Nmt Nft Nst Nat Hst.
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & Sa & R1) | [Hn Sa]]; [| destruct (exec_set_inv Sa) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Sa) as (va & Hva & _ & -> & -> & _); inv Hva; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & Sl & Hbrk) | [Hn Sl]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Sl]; reflexivity].
    destruct (exec_seq_inv Sl) as [(? & ? & ? & ? & _ & Sim & Slf) | [Hn Sim]]; [| destruct (exec_set_inv Sim) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Sim) as (vim & Hvim & _ & -> & -> & _).
    assert (HmA1 : (PTree.set mario_actions_moving._accel (Vsingle c_acc) leA) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact HmA).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom HmA1 Hvim) as Hld_im; rewrite HimA in Hld_im; injection Hld_im as <-.
    destruct (exec_set_inv Slf) as (vlf & Hvlf & _ & -> & -> & _).
    inv Hvlf; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H3 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
            inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H4 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H4; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H4; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._forward _) _ |- _ => inv H3; [rewrite PTree.gso, PTree.gso, HfwdA in * by (try assumption; apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    inv Hbrk.
    destruct (hsp_f32_slide_loss_bound im fwd1 c_loss Hfim Him_rg Hffwd1 Hfwd1_rg Hfcl Hcl) as [Hfls Hbls].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | reflexivity
      | repeat (rewrite PTree.gso by (try assumption; apply Pos.eqb_neq; reflexivity)); exact HmA
      | repeat (rewrite PTree.gso by (try assumption; apply Pos.eqb_neq; reflexivity)); exact HswA
      | rewrite PTree.gso, PTree.gso, PTree.gss by (try assumption; apply Pos.eqb_neq; reflexivity); reflexivity
      | eexists; repeat match goal with |- _ /\ _ => split end; [rewrite ?PTree.gss; reflexivity | exact Hfls | exact (proj1 Hbls) | exact (proj2 Hbls)] ]. }
  assert (Hstep6 : forall t6 le6 m6 out6,
    exec_stmt function_entry2 (globalenv lp) empty_env le5 m
      (Ssequence
        (Scall (Some mario_actions_moving._t'2)
          (Evar mario_actions_moving._mario_get_floor_class (Tfunction ((tptr (Tstruct mario_actions_moving._MarioState noattr)) :: nil) tint cc_default))
          ((Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) :: nil))
        (Sswitch (Etempvar mario_actions_moving._t'2 tint)
          (LScons (Some 19)
            (Ssequence (Sset mario_actions_moving._accel (Econst_single (Float32.of_bits (Int.repr 1092616192)) tfloat))
              (Ssequence (Ssequence (Sset mario_actions_moving._t'29 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._intendedMag tfloat))
                (Sset mario_actions_moving._lossFactor (Ebinop Oadd (Ebinop Omul (Ebinop Omul (Ebinop Odiv (Etempvar mario_actions_moving._t'29 tfloat) (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat) (Etempvar mario_actions_moving._forward tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1017370378)) tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1065017672)) tfloat) tfloat))) Sbreak))
            (LScons (Some 20)
              (Ssequence (Sset mario_actions_moving._accel (Econst_single (Float32.of_bits (Int.repr 1090519040)) tfloat))
                (Ssequence (Ssequence (Sset mario_actions_moving._t'28 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._intendedMag tfloat))
                  (Sset mario_actions_moving._lossFactor (Ebinop Oadd (Ebinop Omul (Ebinop Omul (Ebinop Odiv (Etempvar mario_actions_moving._t'28 tfloat) (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat) (Etempvar mario_actions_moving._forward tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1017370378)) tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1064682127)) tfloat) tfloat))) Sbreak))
              (LScons None
                (Ssequence (Sset mario_actions_moving._accel (Econst_single (Float32.of_bits (Int.repr 1088421888)) tfloat))
                  (Ssequence (Ssequence (Sset mario_actions_moving._t'27 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._intendedMag tfloat))
                    (Sset mario_actions_moving._lossFactor (Ebinop Oadd (Ebinop Omul (Ebinop Omul (Ebinop Odiv (Etempvar mario_actions_moving._t'27 tfloat) (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat) (Etempvar mario_actions_moving._forward tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1017370378)) tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1064011039)) tfloat) tfloat))) Sbreak))
                (LScons (Some 21)
                  (Ssequence (Sset mario_actions_moving._accel (Econst_single (Float32.of_bits (Int.repr 1084227584)) tfloat))
                    (Ssequence (Ssequence (Sset mario_actions_moving._t'26 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._intendedMag tfloat))
                      (Sset mario_actions_moving._lossFactor (Ebinop Oadd (Ebinop Omul (Ebinop Omul (Ebinop Odiv (Etempvar mario_actions_moving._t'26 tfloat) (Econst_single (Float32.of_bits (Int.repr 1107296256)) tfloat) tfloat) (Etempvar mario_actions_moving._forward tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1017370378)) tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1064011039)) tfloat) tfloat))) Sbreak))
                  LSnil)))))) t6 le6 m6 out6 ->
    m6 = m /\ out6 = Out_normal /\
    le6 ! mario_actions_moving._m = Some (Vptr bm om) /\
    le6 ! mario_actions_moving._sideward = Some (Vsingle sw) /\
    exists acc loss : float32,
      le6 ! mario_actions_moving._accel = Some (Vsingle acc) /\
      le6 ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
      f32_fin acc /\ (0 <= f32_R acc <= 10)%R /\
      f32_fin loss /\ (0 <= Rabs (f32_R loss) <= 10005 / 10000)%R).
  { intros t6 le6 m6 out6 Hst.
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & Hc & Hsw) | [Hn Hc]];
      [| destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
    pose proof (ose_call_resolve_lp Hr_gfc Ha Hff) as ->; pose proof (Hro_gfc _ _ _ _ _ Hfc0) as ->; cbn [set_opttemp] in *.
    assert (Hm5a : (PTree.set mario_actions_moving._t'2 vr le5) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le5).
    assert (Hfwd5a : (PTree.set mario_actions_moving._t'2 vr le5) ! mario_actions_moving._forward = Some (Vsingle fwd1)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfwd_le5).
    assert (Hsw5a : (PTree.set mario_actions_moving._t'2 vr le5) ! mario_actions_moving._sideward = Some (Vsingle sw)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hsw_le5).
    destruct hsp_slide_f32_consts as (_ & _ & [Hf92 H92] & [Hf96 H96] & [Hf98 H98] & [Hf5 H5] & [Hf7 H7] & [Hf8 H8] & [Hf10 H10] & _).
    inv Hsw; cbn [typeof tint sem_switch_arg classify_switch] in *;
      lazymatch goal with H : match ?v with _ => _ end = Some _ |- _ => destruct v; inv H end;
      unfold select_switch in *; cbn [select_switch_case select_switch_default] in *;
      destruct (zeq 19 (Int.unsigned i)) as [? | ?];
      [| destruct (zeq 20 (Int.unsigned i)) as [? | ?];
        [| destruct (zeq 21 (Int.unsigned i)) as [? | ?]]];
      cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
      lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Econst_single ?CA _)) (Ssequence (Ssequence (Sset ?TID _) (Sset _ (Ebinop Oadd _ (Econst_single ?CL _) _))) Sbreak)) _) _ _ _ _ |- _ =>
        destruct (exec_seq_inv Hx) as [(? & ? & ? & ? & _ & Hb & _) | [_ Hb]];
        [ destruct (Hsw_case CA CL TID _ _ _ _ _ _ ltac:(assumption) ltac:(lra) ltac:(assumption) ltac:(lra) Hm5a Hfwd5a Hsw5a Him
            ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hb) as (_ & Ho & _); discriminate Ho
        | destruct (Hsw_case CA CL TID _ _ _ _ _ _ ltac:(assumption) ltac:(lra) ltac:(assumption) ltac:(lra) Hm5a Hfwd5a Hsw5a Him
            ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hb)
            as (-> & -> & Hmk & Hswk & Hack & loss & Hlsk & Hfls & Hbls);
          repeat match goal with |- _ /\ _ => split end;
          [ reflexivity | reflexivity | exact Hmk | exact Hswk
          | exists CA, loss; repeat match goal with |- _ /\ _ => split end; try assumption; lra ] ] end. }
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Hsw6 & Hex6) | [Hn Hsw6]];
    [| destruct (Hstep6 _ _ _ _ Hsw6) as (_ & Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hstep6 _ _ _ _ Hsw6) as (-> & _ & Hm_le6 & Hsw_le6 & accel & loss & Hacc_le6 & Hloss_le6 & Hfacc & Hacc_rg & Hfloss & Hloss_rg).
  (* Helper for `sqrtf(svX^2 + svZ^2)` *)
  assert (Hsqrt_norm : forall svx svz t1 t2 t3 t4 tr tid_out leA mA tA leB mB outA,
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz) ->
    f32_fin svx -> f32_fin svz -> (Rabs (f32_R svx) <= 120)%R -> (Rabs (f32_R svz) <= 120)%R ->
    leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    t1 <> t2 -> t1 <> t3 -> t1 <> t4 -> t2 <> t3 -> t2 <> t4 -> t3 <> t4 ->
    mario_actions_moving._m <> t1 -> mario_actions_moving._m <> t2 ->
    mario_actions_moving._m <> t3 -> mario_actions_moving._m <> t4 ->
    mario_actions_moving._m <> tr -> mario_actions_moving._m <> tid_out ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence
        (Ssequence (Sset t1 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._slideVelX tfloat))
          (Ssequence (Sset t2 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._slideVelX tfloat))
            (Ssequence (Sset t3 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._slideVelZ tfloat))
              (Ssequence (Sset t4 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._slideVelZ tfloat))
                (Scall (Some tr) (Evar mario_actions_moving._sqrtf (Tfunction (tfloat :: nil) tfloat cc_default))
                  ((Ebinop Oadd (Ebinop Omul (Etempvar t1 tfloat) (Etempvar t2 tfloat) tfloat) (Ebinop Omul (Etempvar t3 tfloat) (Etempvar t4 tfloat) tfloat) tfloat) :: nil))))))
        (Sset tid_out (Etempvar tr tfloat))) tA leB mB outA ->
    mB = mA /\
    (forall k, k <> t1 -> k <> t2 -> k <> t3 -> k <> t4 -> k <> tr -> k <> tid_out -> leB ! k = leA ! k) /\
    exists spd : float32,
      leB ! tid_out = Some (Vsingle spd) /\ f32_fin spd /\ (0 <= f32_R spd)%R /\
      f32_R spd = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                    (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz))))).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hex5 Hex6 Hfc.
    intros svx svz t1 t2 t3 t4 tr tid_out leA mA tA leB mB outA Hlx Hlz Hfx Hfz Hbx Hbz HmA N12 N13 N14 N23 N24 N34 Nm1 Nm2 Nm3 Nm4 Nmr Nmo Hst.
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & Hsq & Hs_out) | [Hn Hsq]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq]; reflexivity].
    destruct (exec_seq_inv Hsq) as [(? & ? & ? & ? & _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom HmA Hv1) as E1; rewrite Hlx in E1; injection E1 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _).
    assert (HmA1 : (PTree.set t1 (Vsingle svx) leA) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact HmA).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom HmA1 Hv2) as E2; rewrite Hlx in E2; injection E2 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S3 & R3) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v3 & Hv3 & _ & -> & -> & _).
    assert (HmA2 : (PTree.set t2 (Vsingle svx) (PTree.set t1 (Vsingle svx) leA)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact HmA1).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom HmA2 Hv3) as E3; rewrite Hlz in E3; injection E3 as <-.
    destruct (exec_seq_inv R3) as [(? & ? & ? & ? & _ & S4 & Hc) | [Hn S4]]; [| destruct (exec_set_inv S4) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S4) as (v4 & Hv4 & _ & -> & -> & _).
    assert (HmA3 : (PTree.set t3 (Vsingle svz) (PTree.set t2 (Vsingle svx) (PTree.set t1 (Vsingle svx) leA))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact HmA2).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom HmA3 Hv4) as E4; rewrite Hlz in E4; injection E4 as <-.
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _).
    cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar t1 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar t1 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by assumption); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar t2 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by assumption); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar t3 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar t3 _) _ |- _ => inv H2; [rewrite PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar t4 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end end.
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; injection Hc0 as <- end.
    inv Hfc_sq.
    destruct (hsp_f32_sq_sum_fin_nonneg svx svz Hfx Hfz Hbx Hbz) as [Hfsq [Hnn _]].
    destruct (op_sqrtf_eval_exact (globalenv lp) b_save bm b_pool _ _ mA _ _ _ Habi ltac:(eassumption) Hfsq Hnn) as (-> & -> & spd & -> & Hfspd & Hspd0 & Hspd_eq).
    destruct (exec_set_inv Hs_out) as (vo & Hvo & _ & -> & -> & _); cbn [set_opttemp] in *.
    inv Hvo; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity
      | intros k ? ? ? ? ? ?; repeat (rewrite PTree.gso by assumption); reflexivity
      | exists spd; repeat match goal with |- _ /\ _ => split end; [rewrite ?PTree.gss; reflexivity | exact Hfspd | exact Hspd0 | exact Hspd_eq] ]. }
  (* 7. `oldSpeed = sqrtf(svx0^2 + svz0^2)` *)
  assert (Hx0_100 : (Rabs (f32_R svx0) <= 100)%R) by (apply Rabs_le; nra).
  assert (Hz0_100 : (Rabs (f32_R svz0) <= 100)%R) by (apply Rabs_le; nra).
  destruct (exec_seq_inv Hex6) as [(? & le7 & m7 & ? & _ & Hsq_old & Hex7) | [Hn Hsq_old]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_old]; reflexivity].
  destruct (Hsqrt_norm svx0 svz0 mario_actions_moving._t'22 mario_actions_moving._t'23 mario_actions_moving._t'24 mario_actions_moving._t'25 mario_actions_moving._t'3 mario_actions_moving._oldSpeed _ _ _ _ _ _
      Hsvx0 Hsvz0 Hfsvx0 Hfsvz0 ltac:(lra) ltac:(lra) Hm_le6
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsq_old)
    as (-> & Hk7 & oldSpd & Hold_le7 & Hfold & Hold0 & Hold_eq).
  assert (Hm_le7 : le7 ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite Hk7; try exact Hm_le6; apply Pos.eqb_neq; reflexivity).
  assert (Hsw_le7 : le7 ! mario_actions_moving._sideward = Some (Vsingle sw)) by (rewrite Hk7; try exact Hsw_le6; apply Pos.eqb_neq; reflexivity).
  assert (Hacc_le7 : le7 ! mario_actions_moving._accel = Some (Vsingle accel)) by (rewrite Hk7; try exact Hacc_le6; apply Pos.eqb_neq; reflexivity).
  assert (Hloss_le7 : le7 ! mario_actions_moving._lossFactor = Some (Vsingle loss)) by (rewrite Hk7; try exact Hloss_le6; apply Pos.eqb_neq; reflexivity).
  (* Bound `oldSpd <= 100 + / 1000` directly from `Hold_eq` + `svx0^2 + svz0^2 <= 10000` *)
  assert (Hold_hi : (f32_R oldSpd <= 100 + / 1000)%R).
  { clear - Hfsvx0 Hfsvz0 Hnorm0 Hx0_100 Hz0_100 Hold_eq.
    destruct (hsp_f32_sq_sum_fin_nonneg svx0 svz0 Hfsvx0 Hfsvz0 ltac:(lra) ltac:(lra)) as [Hfsq [Hnn _]].
    assert (Hsum_b : (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) <= (100 + / 2000) * (100 + / 2000))%R).
    { destruct (hsp_f32_sq_nonneg svx0 Hfsvx0 ltac:(lra)) as [Hfx2 _]; destruct (hsp_f32_sq_nonneg svz0 Hfsvz0 ltac:(lra)) as [Hfz2 _].
      assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
      assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | assert (H20 : (bpow radix2 (-20) = / 1048576)%R) by (compute; lra); lra]).
      assert (Hsq_up : forall u, f32_fin u -> (Rabs (f32_R u) <= 100)%R -> (f32_R (Float32.mul u u) <= (1 + / 16777216) * (f32_R u * f32_R u) + bpow radix2 (-149))%R).
      { intros u Hfu Hu. Local Transparent Float32.mul.
        pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u u) as Hbm.
        set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R u)%R) in Hbm.
        pose proof (hsp_f32_round_NE_err_any (f32_R u * f32_R u)%R) as Herr;
          change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr; fold q in Herr.
        pose proof (Rabs_le_inv _ _ Herr); rewrite Rabs_pos_eq in * by nra.
        assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (Rabs_le_inv _ _ Hu); unfold Rabs; destruct (Rcase_abs q); nra).
        rewrite Hlt, Hfu in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); assert (Hq : f32_R (Float32.mul u u) = q) by exact Hb2r; rewrite Hq; nra.
        Local Opaque Float32.mul. }
      pose proof (Hsq_up svx0 Hfsvx0 Hx0_100) as Hux; pose proof (Hsq_up svz0 Hfsvz0 Hz0_100) as Huz.
      Local Transparent Float32.add.
      pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx0 svx0) (Float32.mul svz0 svz0) Hfx2 Hfz2) as Hbp.
      set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0))%R) in Hbp.
      pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0))%R) as Herr;
        change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr; fold q in Herr.
      destruct (hsp_f32_sq_nonneg svx0 Hfsvx0 ltac:(lra)) as [_ ?]; destruct (hsp_f32_sq_nonneg svz0 Hfsvz0 ltac:(lra)) as [_ ?].
      pose proof (Rabs_le_inv _ _ Herr); rewrite Rabs_pos_eq in * by lra.
      assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs q); nra).
      rewrite Hlt in Hbp; destruct Hbp as (Hb2r & _); assert (Hq : f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) = q) by exact Hb2r; rewrite Hq; nra.
      Local Opaque Float32.add. }
    assert (Hsr : (0 <= R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0))) <= 100 + / 2000)%R)
      by (split; [apply R_sqrt.sqrt_pos | replace (100 + / 2000)%R with (R_sqrt.sqrt ((100 + / 2000) * (100 + / 2000))) by (rewrite R_sqrt.sqrt_square; lra); apply R_sqrt.sqrt_le_1; nra]).
    rewrite Hold_eq; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE.
    pose proof (hsp_f32_round_NE_err_any (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0))))) as Herr.
    assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
    assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | assert (H20 : (bpow radix2 (-20) = / 1048576)%R) by (compute; lra); lra]).
    pose proof (Rabs_le_inv _ _ Herr); rewrite Rabs_pos_eq in * by (apply R_sqrt.sqrt_pos); nra. }
  (* 8-9. Sideward steering: `svX += svZ * (im/32) * sw * 0.05f`, `svZ -= svX * (im/32) * sw * 0.05f` *)
  destruct (hsp_f32_div_32_unit im Hfim Him_rg) as [Hfd32 Hd32].
  destruct (exec_seq_inv Hex7) as [(? & le8 & m8 & ? & _ & Hstx & Hex8) | [Hn Hstx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hstx]; reflexivity].
  assert (Hstep8 : exists svx1 : float32,
    Mem.store Mfloat32 m bm (Ptrofs.unsigned om + 88) (Vsingle svx1) = Some m8 /\
    f32_fin svx1 /\ (Rabs (f32_R svx1) <= 106)%R /\
    (Rabs (f32_R svx1 - f32_R svx0) <= 51 / 1000 * Rabs (f32_R svz0) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svx0))%R /\
    le8 ! mario_actions_moving._m = Some (Vptr bm om) /\
    le8 ! mario_actions_moving._sideward = Some (Vsingle sw) /\
    le8 ! mario_actions_moving._accel = Some (Vsingle accel) /\
    le8 ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
    le8 ! mario_actions_moving._oldSpeed = Some (Vsingle oldSpd)).
  { destruct (exec_seq_inv Hstx) as [(? & ? & ? & ? & _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v19 & Hv19 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le7 Hv19) as E1; rewrite Hsvx0 in E1; injection E1 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v20 & Hv20 & _ & -> & -> & _).
    assert (Hm7a : (PTree.set mario_actions_moving._t'19 (Vsingle svx0) le7) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le7).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm7a Hv20) as E2; rewrite Hsvz0 in E2; injection E2 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S3 & Ha) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v21 & Hv21 & _ & -> & -> & _).
    assert (Hm7b : (PTree.set mario_actions_moving._t'20 (Vsingle svz0) (PTree.set mario_actions_moving._t'19 (Vsingle svx0) le7)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm7a).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom Hm7b Hv21) as E3; rewrite Him in E3; injection E3 as <-.
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm8 : (PTree.set mario_actions_moving._t'21 (Vsingle im) (PTree.set mario_actions_moving._t'20 (Vsingle svz0) (PTree.set mario_actions_moving._t'19 (Vsingle svx0) le7))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le7).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx Hm8 Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'19 _) _ |- _ => inv H1; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H3 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
            inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H4 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'20 _) _ |- _ => inv H4; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H4 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
              inv H4; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H5 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'21 _) _ |- _ => inv H5; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with H5 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H5; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._sideward _) _ |- _ => inv H3; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._sideward = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hsw_le7 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
    destruct (hsp_f32_steer_step_bound svx0 svz0 (Float32.div im (Float32.of_bits (Int.repr 1107296256))) sw Hfsvx0 Hfsvz0 Hfd32 Hfsw ltac:(lra) ltac:(lra) Hd32 Hsw_rg) as [[Hfx1 Hdx] _].
    assert (H120 : (bpow radix2 (-120) <= / 100)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | assert (H10 : (bpow radix2 (-10) = / 1024)%R) by (compute; lra); lra]).
    eexists; repeat match goal with |- _ /\ _ => split end;
      [ exact Hst1 | exact Hfx1
      | pose proof (Rabs_triang (f32_R (Float32.add svx0 (Float32.mul (Float32.mul (Float32.mul svz0 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341)))) - f32_R svx0) (f32_R svx0)) as Ht;
        replace (f32_R (Float32.add svx0 (Float32.mul (Float32.mul (Float32.mul svz0 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341)))) - f32_R svx0 + f32_R svx0)%R with (f32_R (Float32.add svx0 (Float32.mul (Float32.mul (Float32.mul svz0 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341))))) in Ht by lra; lra
      | exact Hdx | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le7
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hsw_le7
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hacc_le7
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hloss_le7
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hold_le7 ]. }
  destruct Hstep8 as (svx1 & Hst_x1 & Hfsvx1 & Hx1_b & Hdx & Hm_le8 & Hsw_le8 & Hacc_le8 & Hloss_le8 & Hold_le8).
  assert (Hsvx8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx1)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x1); reflexivity).
  assert (Hsvz8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Hsvz0 | right; cbn [size_chunk]; lia]).
  assert (Him8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 32) = Some (Vsingle im)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Him | right; cbn [size_chunk]; lia]).
  destruct (exec_seq_inv Hex8) as [(? & le9 & m9 & ? & _ & Hstz & Hex9) | [Hn Hstz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hstz]; reflexivity].
  assert (Hstep9 : exists svz1 : float32,
    Mem.store Mfloat32 m8 bm (Ptrofs.unsigned om + 92) (Vsingle svz1) = Some m9 /\
    f32_fin svz1 /\ (Rabs (f32_R svz1) <= 112)%R /\
    (Rabs (f32_R svz1 - f32_R svz0) <= 51 / 1000 * Rabs (f32_R svx1) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svz0))%R /\
    le9 ! mario_actions_moving._m = Some (Vptr bm om) /\
    le9 ! mario_actions_moving._accel = Some (Vsingle accel) /\
    le9 ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
    le9 ! mario_actions_moving._oldSpeed = Some (Vsingle oldSpd)).
  { destruct (exec_seq_inv Hstz) as [(? & ? & ? & ? & _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v16 & Hv16 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm_le8 Hv16) as E1; rewrite Hsvz8 in E1; injection E1 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v17 & Hv17 & _ & -> & -> & _).
    assert (Hm8a : (PTree.set mario_actions_moving._t'16 (Vsingle svz0) le8) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le8).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm8a Hv17) as E2; rewrite Hsvx8 in E2; injection E2 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S3 & Ha) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v18 & Hv18 & _ & -> & -> & _).
    assert (Hm8b : (PTree.set mario_actions_moving._t'17 (Vsingle svx1) (PTree.set mario_actions_moving._t'16 (Vsingle svz0) le8)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm8a).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom Hm8b Hv18) as E3; rewrite Him8 in E3; injection E3 as <-.
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm9 : (PTree.set mario_actions_moving._t'18 (Vsingle im) (PTree.set mario_actions_moving._t'17 (Vsingle svx1) (PTree.set mario_actions_moving._t'16 (Vsingle svz0) le8))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le8).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz Hm9 Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'16 _) _ |- _ => inv H1; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H3 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
            inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H4 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'17 _) _ |- _ => inv H4; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H4 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
              inv H4; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H5 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'18 _) _ |- _ => inv H5; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with H5 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H5; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._sideward _) _ |- _ => inv H3; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._sideward = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hsw_le8 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
    destruct (hsp_f32_steer_step_bound svz0 svx1 (Float32.div im (Float32.of_bits (Int.repr 1107296256))) sw Hfsvz0 Hfsvx1 Hfd32 Hfsw ltac:(lra) ltac:(lra) Hd32 Hsw_rg) as [_ [Hfz1 Hdz]].
    assert (H120 : (bpow radix2 (-120) <= / 100)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | assert (H10 : (bpow radix2 (-10) = / 1024)%R) by (compute; lra); lra]).
    eexists; repeat match goal with |- _ /\ _ => split end;
      [ exact Hst1 | exact Hfz1
      | pose proof (Rabs_triang (f32_R (Float32.sub svz0 (Float32.mul (Float32.mul (Float32.mul svx1 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341)))) - f32_R svz0) (f32_R svz0)) as Ht;
        replace (f32_R (Float32.sub svz0 (Float32.mul (Float32.mul (Float32.mul svx1 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341)))) - f32_R svz0 + f32_R svz0)%R with (f32_R (Float32.sub svz0 (Float32.mul (Float32.mul (Float32.mul svx1 (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) sw) (Float32.of_bits (Int.repr 1028443341))))) in Ht by lra; lra
      | exact Hdz | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le8
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hacc_le8
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hloss_le8
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hold_le8 ]. }
  destruct Hstep9 as (svz1 & Hst_z1 & Hfsvz1 & Hz1_b & Hdz & Hm_le9 & Hacc_le9 & Hloss_le9 & Hold_le9).
  assert (Hsvx9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx1)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z1); [exact Hsvx8 | right; cbn [size_chunk]; lia]).
  assert (Hsvz9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz1)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z1); reflexivity).
  assert (Hsin9 : gSineTable_intact m9 bsin) by exact (Hsin_st _ _ _ _ _ Hst_z1 (Hsin_st _ _ _ _ _ Hst_x1 Hsin)).
  assert (Hfl9 : Mem.load Mint32 m9 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z1), (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Hfl | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hft9 : Mem.load Mint16signed m9 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z1), (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Hft | left; exact Hne_fl | left; exact Hne_fl]).
  assert (Hnx9 : Mem.load Mfloat32 m9 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z1), (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Hnx | left; exact Hne_fl | left; exact Hne_fl]).
  assert (Hnz9 : Mem.load Mfloat32 m9 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z1), (Mem.load_store_other _ _ _ _ _ _ Hst_x1); [exact Hnz | left; exact Hne_fl | left; exact Hne_fl]).
  (* 10. `newSpeed = sqrtf(svx1^2 + svz1^2)` *)
  destruct (exec_seq_inv Hex9) as [(? & le10 & m10 & ? & _ & Hsq_new & Hex10) | [Hn Hsq_new]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_new]; reflexivity].
  destruct (Hsqrt_norm svx1 svz1 mario_actions_moving._t'12 mario_actions_moving._t'13 mario_actions_moving._t'14 mario_actions_moving._t'15 mario_actions_moving._t'4 mario_actions_moving._newSpeed _ _ _ _ _ _
      Hsvx9 Hsvz9 Hfsvx1 Hfsvz1 ltac:(lra) ltac:(lra) Hm_le9
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsq_new)
    as (-> & Hk10 & newSpd & Hnew_le10 & Hfnew & Hnew0 & Hnew_eq).
  assert (Hm_le10 : le10 ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite Hk10; try exact Hm_le9; apply Pos.eqb_neq; reflexivity).
  assert (Hacc_le10 : le10 ! mario_actions_moving._accel = Some (Vsingle accel)) by (rewrite Hk10; try exact Hacc_le9; apply Pos.eqb_neq; reflexivity).
  assert (Hloss_le10 : le10 ! mario_actions_moving._lossFactor = Some (Vsingle loss)) by (rewrite Hk10; try exact Hloss_le9; apply Pos.eqb_neq; reflexivity).
  assert (Hold_le10 : le10 ! mario_actions_moving._oldSpeed = Some (Vsingle oldSpd)) by (rewrite Hk10; try exact Hold_le9; apply Pos.eqb_neq; reflexivity).
  (* 11. `if (oldSpeed > 0 && newSpeed > 0)` rescale -> `|svx2|, |svz2| <= 1005/10` in BOTH branches! *)
  destruct (hsp_f32_sliding_steer_and_rescale svx0 svz0 svx1 svz1 oldSpd newSpd
      Hfsvx0 Hfsvz0 Hfsvx1 Hfsvz1 Hfold Hfnew Hnorm0 (conj Hold0 Hold_hi) Hnew0 Hold_eq Hnew_eq Hx1_b Hz1_b Hdx Hdz)
    as [Hres_pos Hres_nonpos].
  destruct (exec_seq_inv Hex10) as [(? & le11 & m11 & ? & _ & Hif_res & Hex11) | [Hn Hif_res]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hif_res]; reflexivity].
  assert (Hstep11 : gSineTable_intact m11 bsin /\
                    Mem.load Mint32 m11 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
                    Mem.load Mint16signed m11 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
                    Mem.load Mfloat32 m11 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) /\
                    Mem.load Mfloat32 m11 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) /\
                    le11 ! mario_actions_moving._m = Some (Vptr bm om) /\
                    le11 ! mario_actions_moving._accel = Some (Vsingle accel) /\
                    le11 ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
                    exists svx2 svz2 : float32,
                      Mem.load Mfloat32 m11 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx2) /\
                      Mem.load Mfloat32 m11 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz2) /\
                      f32_fin svx2 /\ (Rabs (f32_R svx2) <= 1005 / 10)%R /\
                      f32_fin svz2 /\ (Rabs (f32_R svz2) <= 1005 / 10)%R).
  { destruct (exec_seq_inv Hif_res) as [(? & le10a & m10a & ? & _ & Hc & Hact) | [Hn Hc]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc]; reflexivity].
    destruct (exec_if_inv Hc) as (vc0 & b0 & Hec0 & Hbc0 & Hbr0).
    inv Hec0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._oldSpeed _) _ |- _ => inv H1; [rewrite Hold_le10 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt _ _ _ ltac:(auto)) in Hs; injection Hs as <- end.
    destruct hsp_f32_consts as ([Hf0 Hv0] & _).
    unfold bool_val, classify_bool, Val.of_bool in Hbc0; cbn in Hbc0;
      destruct (Float32.cmp Cgt oldSpd (Float32.of_bits (Int.repr 0))) eqn:Hcmp0; cbn in Hbc0; inv Hbc0.
    - assert (Ho_pos : (0 < f32_R oldSpd)%R) by (pose proof (proj1 (f32_cmp_iff_R Cgt _ _ Hfold Hf0) Hcmp0); lra).
      destruct (exec_set_inv Hbr0) as (vt5 & Hvt5 & _ & -> & -> & _).
      inv Hvt5; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
          inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._newSpeed _) _ |- _ => inv H2; [rewrite Hnew_le10 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt _ _ _ ltac:(auto)) in Hs; injection Hs as <- end end;
        lazymatch goal with Hc0 : sem_cast _ _ tbool _ = Some _ |- _ =>
          cbn [typeof sem_cast classify_cast] in Hc0; unfold Val.of_bool in Hc0;
          destruct (Float32.cmp Cgt newSpd (Float32.of_bits (Int.repr 0))) eqn:Ec_gt; cbn in Hc0; rewrite ?Int.eq_false, ?Int.eq_true in Hc0 by discriminate; inv Hc0 end.
      + (* Both `oldSpd > 0` and `newSpd > 0` -> execute rescale! *)
        assert (Hn_pos : (0 < f32_R newSpd)%R) by (pose proof (proj1 (f32_cmp_iff_R Cgt _ _ Hfnew Hf0) Ec_gt); lra).
        destruct (Hres_pos (conj Ho_pos Hn_pos)) as (Hfqx & Hbqx & Hfqz & Hbqz).
        destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
        inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
        unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_false in Hbc1 by discriminate; inv Hbc1.
        destruct (exec_seq_inv Hbr1) as [(? & le10b & m10b & ? & _ & Hrx & Hrz) | [Hn Hrx]];
          [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hrx]; reflexivity].
        destruct (exec_seq_inv Hrx) as [(? & ? & ? & ? & _ & Sx & Hax) | [Hn Sx]]; [| destruct (exec_set_inv Sx) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv Sx) as (v11 & Hv11 & _ & -> & -> & _).
        assert (Hm10a : (PTree.set mario_actions_moving._t'5 (Vint Int.one) le10) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le10).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm10a Hv11) as E11; rewrite Hsvx9 in E11; injection E11 as <-.
        destruct (exec_assign_inv Hax) as (bx & ox & bfx & vx1 & vx2 & Hlx & Hrx0 & Hcx & Hasx & _ & -> & _).
        assert (Hm10b : (PTree.set mario_actions_moving._t'11 (Vsingle svx1) (PTree.set mario_actions_moving._t'5 (Vint Int.one) le10)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm10a).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx Hm10b Hlx) as (-> & -> & ->).
        inv Hrx0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
            inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'11 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._oldSpeed _) _ |- _ => inv H2; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._oldSpeed = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hold_le10 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._newSpeed _) _ |- _ => inv H1; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._newSpeed = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hnew_le10 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end.
        cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; injection Hcx as <-.
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hst_rx; rewrite hsp_ptrofs_add_small in Hst_rx by lia.
        destruct (exec_seq_inv Hrz) as [(? & ? & ? & ? & _ & Sz & Haz) | [Hn Sz]]; [| destruct (exec_set_inv Sz) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv Sz) as (v10 & Hv10 & _ & -> & -> & _).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm10b Hv10) as E10;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rx), Hsvz9 in E10 by (right; cbn [size_chunk]; lia); injection E10 as <-.
        destruct (exec_assign_inv Haz) as (bz & oz & bfz & vz1 & vz2 & Hlz & Hrz0 & Hcz & Hasz & _ & -> & _).
        assert (Hm11 : (PTree.set mario_actions_moving._t'10 (Vsingle svz1) (PTree.set mario_actions_moving._t'11 (Vsingle svx1) (PTree.set mario_actions_moving._t'5 (Vint Int.one) le10))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm10b).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz Hm11 Hlz) as (-> & -> & ->).
        inv Hrz0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
            inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'10 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._oldSpeed _) _ |- _ => inv H2; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._oldSpeed = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hold_le10 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._newSpeed _) _ |- _ => inv H1; [lazymatch goal with E : (PTree.set _ _ _) ! mario_actions_moving._newSpeed = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hnew_le10 in E; injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end.
        cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; injection Hcz as <-.
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hst_rz; rewrite hsp_ptrofs_add_small in Hst_rz by lia.
        repeat match goal with |- _ /\ _ => split end;
          [ exact (Hsin_st _ _ _ _ _ Hst_rz (Hsin_st _ _ _ _ _ Hst_rx Hsin9))
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rz), (Mem.load_store_other _ _ _ _ _ _ Hst_rx); [exact Hfl9 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rz), (Mem.load_store_other _ _ _ _ _ _ Hst_rx); [exact Hft9 | left; exact Hne_fl | left; exact Hne_fl]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rz), (Mem.load_store_other _ _ _ _ _ _ Hst_rx); [exact Hnx9 | left; exact Hne_fl | left; exact Hne_fl]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rz), (Mem.load_store_other _ _ _ _ _ _ Hst_rx); [exact Hnz9 | left; exact Hne_fl | left; exact Hne_fl]
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le10
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hacc_le10
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hloss_le10
          | eexists _, _; repeat match goal with |- _ /\ _ => split end;
            [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rz), (Mem.load_store_same _ _ _ _ _ _ Hst_rx); [reflexivity | right; cbn [size_chunk]; lia]
            | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_rz); reflexivity
            | exact Hfqx | exact Hbqx | exact Hfqz | exact Hbqz ] ].
      + (* `newSpd <= 0` -> skip *)
        assert (Hn_le0 : (f32_R newSpd <= 0)%R) by (destruct (Rle_lt_dec (f32_R newSpd) 0); [exact r | pose proof (proj2 (f32_cmp_iff_R Cgt _ _ Hfnew Hf0) ltac:(lra)); congruence]).
        destruct (Hres_nonpos (or_intror Hn_le0)) as [Hbx1 Hbz1].
        destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
        inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
        unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_true in Hbc1; inv Hbc1.
        destruct (exec_skip_inv Hbr1) as (_ & -> & -> & _).
        repeat match goal with |- _ /\ _ => split end;
          [ exact Hsin9 | exact Hfl9 | exact Hft9 | exact Hnx9 | exact Hnz9
          | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le10
          | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hacc_le10
          | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hloss_le10
          | exists svx1, svz1; repeat match goal with |- _ /\ _ => split end; assumption ].
    - (* `oldSpd <= 0` -> skip *)
      assert (Ho_le0 : (f32_R oldSpd <= 0)%R) by (destruct (Rle_lt_dec (f32_R oldSpd) 0); [exact r | pose proof (proj2 (f32_cmp_iff_R Cgt _ _ Hfold Hf0) ltac:(lra)); congruence]).
      destruct (Hres_nonpos (or_introl Ho_le0)) as [Hbx1 Hbz1].
      destruct (exec_set_inv Hbr0) as (vt5 & Hvt5 & _ & -> & -> & _).
      inv Hvt5; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      destruct (exec_if_inv Hact) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
      inv Hec1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      unfold bool_val, classify_bool in Hbc1; cbn in Hbc1; rewrite Int.eq_true in Hbc1; inv Hbc1.
      destruct (exec_skip_inv Hbr1) as (_ & -> & -> & _).
      repeat match goal with |- _ /\ _ => split end;
        [ exact Hsin9 | exact Hfl9 | exact Hft9 | exact Hnx9 | exact Hnz9
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le10
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hacc_le10
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hloss_le10
        | exists svx1, svz1; repeat match goal with |- _ /\ _ => split end; assumption ]. }
  destruct Hstep11 as (Hsin11 & Hfl11 & Hft11 & Hnx11 & Hnz11 & Hm_le11 & Hacc_le11 & Hloss_le11 & svx2 & svz2 & Hsvx11 & Hsvz11 & Hfsvx2 & Hx2_b & Hfsvz2 & Hz2_b).
  (* 12. `update_sliding_angle(m, accel, lossFactor)` -> `|vx'|, |vz'| <= 111 < 120` AND `gSineTable_intact` preserved! *)
  destruct (exec_seq_inv Hex11) as [(? & le12 & m12 & ? & _ & Hc_usa & Hex12) | [Hn Hc_usa]];
    [| destruct (exec_call_inv Hc_usa) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_usa) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_usa & -> & _).
  cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_usa Ha Hff) as ->.
  inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le11 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._accel _) _ |- _ => inv H1; [rewrite Hacc_le11 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._lossFactor _) _ |- _ => inv H1; [rewrite Hloss_le11 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
  cbn [set_opttemp] in *.
  destruct (Husa_gen m11 Hsin11 Hfl11 Hft11 Hnx11 Hnz11 svx2 svz2 accel loss Hsvx11 Hsvz11 Hfsvx2 Hfsvz2 Hx2_b Hz2_b Hfacc Hacc_rg Hfloss Hloss_rg _ _ _ Hfc_usa)
    as (Hsin12 & vx' & vz' & Hvx12 & Hvz12 & Hfvx & Hbvx & Hvx120 & Hfvz & Hbvz & Hvz120).
  (* 13. Optional `if (!mario_floor_is_slope(m) && fv*fv < stopSpeed*stopSpeed) { mario_set_forward_vel(m, 0.0f); stopped = 1; }` + `return stopped;` *)
  destruct (exec_seq_inv Hex12) as [(? & le13 & m13 & ? & _ & Hstop & Hret) | [Hn Hstop]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hstop]; reflexivity].
  inv Hret.
  destruct (exec_seq_inv Hstop) as [(? & le12a & m12a & ? & _ & Hcond_s & Hact_s) | [Hn Hcond_s]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcond_s]; reflexivity].
  destruct (exec_seq_inv Hcond_s) as [(? & ? & ? & ? & _ & Hc_fis & Hif_fis) | [Hn Hc_fis]];
    [| destruct (exec_call_inv Hc_fis) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_fis) as (? & ? & ? & vf2 & ? & fd2 & vr2 & _ & Ha2 & _ & Hff2 & _ & Hfc_fis & -> & _).
  pose proof (ose_call_resolve_lp Hr_fis Ha2 Hff2) as ->; pose proof (Hro_fis _ _ _ _ _ Hfc_fis) as ->; cbn [set_opttemp] in *.
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hif_fis ltac:(reflexivity)) as (-> & _ & Hm_le12a);
    rewrite PTree.gso, Hm_le11 in Hm_le12a by (apply Pos.eqb_neq; reflexivity).
  destruct (exec_if_inv Hact_s) as (? & b_stop & _ & _ & Hbr_s); destruct b_stop.
  - (* Stopped: `mario_set_forward_vel(m, 0.0f)` -> `vx' = 0, vz' = 0`, `|0| <= 111 < 120`! *)
    destruct (exec_seq_inv Hbr_s) as [(? & ? & ? & ? & _ & Hc_sfv & Hs_1) | [Hn Hc_sfv]];
      [| destruct (exec_call_inv Hc_sfv) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc_sfv) as (? & ? & ? & vf3 & vargs3 & fd3 & vr3 & Hcf3 & Ha3 & Hargs3 & Hff3 & _ & Hfc_sfv & -> & _).
    cbn [typeof classify_fun] in Hcf3; inv Hcf3; pose proof (ose_call_resolve_lp Hr_sfv Ha3 Hff3) as ->.
    inv Hargs3; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le12a in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end;
      lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end;
      lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    destruct (exec_set_inv Hs_1) as (? & _ & _ & -> & -> & _).
    destruct (Hsfv_zero m12 Hsin12 _ _ _ Hfc_sfv) as (vx0 & vz0 & Hvx0 & Hvz0 & Hfv0x & Hv0x & Hfv0z & Hv0z).
    exists vx0, vz0; repeat match goal with |- _ /\ _ => split end;
      try assumption; rewrite ?Hv0x, ?Hv0z, Rabs_R0; lra.
  - (* Not stopped: `Sskip`, preserves `vx', vz'` from `update_sliding_angle`! *)
    destruct (exec_skip_inv Hbr_s) as (_ & -> & -> & _).
    exists vx', vz'; repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(* ======================================================================= *)
(* 2. Master Deliverable (c) Certificate Bundle                            *)
(* ======================================================================= *)

(** Complete machine-checked ClightBigstep speed-update certificate covering
    ALL 6 lifted `-DVERSION_JP=1` C speed-update functions inside
    `jrb_linked_core lp` + `OpHSpeedCeiling120` Flocq bounds. *)
Theorem op_clight_hspeed_eval_certified :
  (* (1) `mario_actions_submerged.f_update_swimming_speed` *)
  (forall lp m bm om bsin decel fv0 t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 1000000)%R ->
    f32_fin decel -> (0 <= f32_R decel)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_update_swimming_speed)
      [Vptr bm om; Vsingle decel] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (-1 <= f32_R fv' <= 28)%R /\ (Rabs (f32_R fv') <= 28)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 28)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 28)%R /\ (Rabs (f32_R vz') < 120)%R) /\
  (* (2) `mario_actions_airborne.f_update_air_with_turn` *)
  (forall lp m bm om bf ofl bsin act ftype fv0 im t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 12) = Some (Vint act) ->
    Int.eq act (Int.repr 50333832) = false ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    Int.eq ftype (Int.repr 44) = false ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 120)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_update_air_with_turn)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_fin vx' /\ f32_fin vz' /\
      ((32 < f32_R fv0 <= 120)%R -> (28 <= f32_R fv' <= f32_R fv0 + 1502 / 10000)%R) /\
      ((-48 <= f32_R fv0 <= 32)%R -> (-48 <= f32_R fv' <= 3352 / 100)%R) /\
      (Rabs (f32_R vx') <= Rabs (f32_R fv'))%R /\
      (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R) /\
  (* (3) `mario_actions_airborne.f_update_air_without_turn` *)
  (forall lp m bm om bf ofl bsin act ftype fv0 im t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 12) = Some (Vint act) ->
    Int.eq act (Int.repr 50333832) = false ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    Int.eq ftype (Int.repr 44) = false ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 108)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_update_air_without_turn)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_fin vx' /\ f32_fin vz' /\
      ((32 < f32_R fv0 <= 108)%R -> (28 <= f32_R fv' <= f32_R fv0 + 1502 / 10000)%R) /\
      ((-48 <= f32_R fv0 <= 32)%R -> (-48 <= f32_R fv' <= 3352 / 100)%R) /\
      (Rabs (f32_R vx') <= Rabs (f32_R fv') + 10 + / 131072)%R /\
      (Rabs (f32_R vz') <= Rabs (f32_R fv') + 10 + / 131072)%R /\
      (Rabs (f32_R vx') < 120)%R /\
      (Rabs (f32_R vz') < 120)%R) /\
  (* (4a) `mario_actions_moving.f_apply_slope_accel` *)
  (forall lp m b_save bm om b_pool bf ofl bsin ftype fv0 nx nz t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 48)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_apply_slope_accel)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (Rabs (f32_R fv') < 54)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') < 54)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') < 54)%R /\ (Rabs (f32_R vz') < 120)%R) /\
  (* (4b) `mario_actions_moving.f_update_walking_speed` *)
  (forall lp m b_save bm om b_pool bf ofl bsin ftype fv0 im qd nx nz t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 192) = Some (Vsingle qd) ->
    f32_fin qd -> (f32_R qd <= 10)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 120)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_walking_speed)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (Rabs (f32_R fv') < 54)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') < 54)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') < 54)%R /\ (Rabs (f32_R vz') < 120)%R) /\
  (* (5) `mario_actions_moving.f_update_sliding_angle` *)
  (forall lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (Rabs (f32_R svx0) <= 100)%R -> (Rabs (f32_R svz0) <= 100)%R ->
    f32_fin accel -> (0 <= f32_R accel <= 10)%R ->
    f32_fin loss -> (0 <= Rabs (f32_R loss) <= 10002 / 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_sliding_angle)
      [Vptr bm om; Vsingle accel; Vsingle loss] t m' vres ->
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 11012 / 100)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 11012 / 100)%R /\ (Rabs (f32_R vz') < 120)%R) /\
  (* (6) `mario_actions_moving.f_update_sliding` *)
  (forall lp m b_save bm om b_pool bf ofl bsin ftype im fv0 svx0 svz0 nx nz stopSpd t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 120)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_sliding)
      [Vptr bm om; Vsingle stopSpd] t m' vres ->
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 111)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 111)%R /\ (Rabs (f32_R vz') < 120)%R) /\
  (* (7) Full `OpHSpeedCeiling120Certificate` (110-writer census, NE+ZR Flocq bounds, air-drag windows, JRB surfaces) *)
  OpHSpeedCeiling120Certificate.
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - exact op_update_swimming_speed_eval_funcall.
  - exact op_update_air_with_turn_eval_funcall.
  - exact op_update_air_without_turn_eval_funcall.
  - exact op_apply_slope_accel_eval_funcall.
  - exact op_update_walking_speed_eval_funcall.
  - exact op_update_sliding_angle_eval_funcall.
  - exact op_update_sliding_eval_funcall.
  - exact op_hspeed_ceiling_120_certified.
Qed.
