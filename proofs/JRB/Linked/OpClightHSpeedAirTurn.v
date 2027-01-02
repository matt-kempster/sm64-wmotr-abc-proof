(* OpClightHSpeedAirTurn.v — `ClightBigstep.eval_funcall` on `f_update_air_with_turn` *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_pred IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario_actions_moving mario_actions_airborne math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120
  OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim
  OpClightHSpeedAirCommon.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 2. Full `ClightBigstep.eval_funcall` on `f_update_air_with_turn`        *)
(* ======================================================================= *)

Theorem op_update_air_with_turn_eval_funcall :
  forall lp m bm om bf ofl bsin act ftype fv0 im t m' vres,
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
      (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R.
Proof.
  intros lp m bm om bf ofl bsin act ftype fv0 im t m' vres
    Hcore Hsym_sin Hne_sin Hom Hofl Hsin Hact Hact_ne Hfl Hft Hft_ne Him Hfim Him_rg Hfv0 Hffv0 Hfv0_rg Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & Hfo_act & _ & Hfo_im & _ & Hfo_fa & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hr_app & _ & _ & _ & _ & _ & _ & _ & Hr_chw & _).
  assert (Hchw : forall t0 m0 v0,
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_check_horizontal_wind) [Vptr bm om] t0 m0 v0 ->
    m0 = m /\ v0 = Vint Int.zero)
    by (intros t0 m0 v0; exact (op_check_horizontal_wind_no_wind lp m bm om bf ofl ftype t0 m0 v0 Hcore Hom Hofl Hfl Hft Hft_ne)).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_airborne.f_update_air_with_turn _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_airborne.f_update_air_with_turn] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_airborne._m = Some (Vptr bm om)) by reflexivity.
  destruct hsp_f32_consts as (_ & _ & [Hf1 Hv1] & [Hf15 Hv15] & _).
  pose proof (hsp_f32_exact_const _ _ (conj Hf15 Hv15)) as [F15 _].
  (* 1. `check_horizontal_wind(m)` returns 0 (`m' = m`), entering `!0` branch *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hc_w & Hif_w) | [Hn Hc_w]];
    [| destruct (exec_call_inv Hc_w) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_w) as (? & ? & ? & vf & vargs & fd & vr & Hcf_w & Ha_w & Hargs & Hff & _ & Hfc_w & -> & _).
  cbn [typeof classify_fun] in Hcf_w; inv Hcf_w.
  pose proof (ose_call_resolve_lp Hr_chw Ha_w Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite Hle0_m in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc0; injection Hc0 as <- end.
  destruct (Hchw _ _ _ Hfc_w) as (-> & ->).
  destruct (exec_if_inv Hif_w) as (vcw & bw & Hecw & Hbcw & Hbody).
  cbn [set_opttemp] in *.
  inv Hecw; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
    lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'5 _) _ |- _ => inv Hx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hu : sem_unary_operation Onotbool _ _ _ = Some _ |- _ => cbn [typeof] in Hu; rewrite hsp_sem_notbool_tint in Hu; injection Hu as <- end.
  unfold bool_val, classify_bool, Val.of_bool in Hbcw; cbn in Hbcw; inv Hbcw.
  (* 2. `dragThreshold = 32.0f` + `m->forwardVel = approach_f32(fv0, 0, 0.35, 0.35)` *)
  destruct (exec_seq_inv Hbody) as [(? & le2 & m2 & ? & _ & Hdt & Hrest1) | [Hn Hdt]];
    [| destruct (exec_seq_inv Hdt) as [(? & ? & ? & ? & _ & _ & Hs) | [Hn1 Hdt1]];
       [destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
       | destruct (exec_seq_inv Hdt1) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn2 Hs2]];
         [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b; destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))
         | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]]].
  destruct (exec_seq_inv Hrest1) as [(? & le3 & m3 & ? & _ & Happ & Hrest2) | [Hn Happ]].
  2:{ destruct (exec_seq_inv Happ) as [(? & ? & ? & ? & _ & _ & Ha0) | [Hn1 Hc0]];
      [destruct (exec_assign_inv Ha0) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
      | destruct (exec_seq_inv Hc0) as [(? & ? & ? & ? & _ & _ & Hc1) | [Hn2 Hs2]];
        [destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]]. }
  pose proof (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdt Happ) as Hsetup.
  (* Reconstruct via `hsp_exec_air_drag_setup` *)
  assert (Hm_le1 : (PTree.set mario_actions_airborne._t'5 (Vint Int.zero) le0) ! mario_actions_airborne._m = Some (Vptr bm om))
    by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hle0_m).
  destruct (hsp_exec_air_drag_setup lp m bm om bsin cm act fv0
      mario_actions_airborne._t'25 mario_actions_airborne._t'24 mario_actions_airborne._t'1
      mario_actions_airborne._t'2 mario_actions_airborne._dragThreshold _ _ _ _ _
      Hcm Hfo_act Hfo_fv Hr_app Hom Hne_sin Hsin Hact Hact_ne Hfv0 Hffv0 Hm_le1
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) Hsetup)
    as (_ & Hm_le3 & Hdt_le3 & Hsin3 & fv1 & Hst_fv1 & Hneg1 & Hpos1).
  assert (Hfv1_ld : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv1); reflexivity).
  assert (Him3_ld : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 32) = Some (Vsingle im))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv1); [exact Him | right; cbn [size_chunk]; lia]).
  (* 3. Stick block (`m->input & 1`): either skip or `fv += (1.5f * cos(dYaw)) * (im / 32.0f)` + `faceAngle[1] += ...` *)
  destruct (exec_seq_inv Hrest2) as [(? & le4 & m4 & ? & _ & Hstick & Hrest3) | [Hn Hstick]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hstick]; reflexivity].
  assert (Hm4 : exists fv2 acc,
    f32_fin acc /\ (Rabs (f32_R acc) <= 3 / 2)%R /\ (fv2 = fv1 \/ fv2 = Float32.add fv1 acc) /\
    Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\
    gSineTable_intact m4 bsin /\ le4 ! mario_actions_airborne._m = Some (Vptr bm om) /\
    le4 ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0)))).
  { destruct (exec_seq_inv Hstick) as [(? & ? & ? & ? & _ & Hs_in & Hif_in) | [Hn Hs_in]];
      [| destruct (exec_set_inv Hs_in) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs_in) as (vin & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif_in) as (? & b_in & _ & _ & Hbr_in); destruct b_in.
    - (* Stick held *)
      destruct (exec_seq_inv Hbr_in) as [(? & le4a & m4a & ? & _ & Hdyaw & Hst_b1) | [Hn Hdyaw]];
        [| destruct (exec_seq_inv Hdyaw) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & S2) | [Hn2 S1a]];
            [destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
            | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H4a : m4a = m3 /\ le4a ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le4a ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0)))).
      { destruct (exec_seq_inv Hdyaw) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]];
          [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
        destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]];
          [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S1a) as (? & _ & _ & -> & -> & _).
        destruct (exec_set_inv S2) as (? & _ & _ & -> & -> & _).
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_le3 ]. }
      destruct H4a as (-> & Hm_4a & Hdt_4a).
      destruct (exec_seq_inv Hst_b1) as [(? & le4b & m4b & ? & _ & Hmag & Hst_b2) | [Hn Hmag]];
        [| destruct (exec_seq_inv Hmag) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H4b : m4b = m3 /\ le4b ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le4b ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) /\
                    le4b ! mario_actions_airborne._intendedMag = Some (Vsingle (Float32.div im (Float32.of_bits (Int.repr 1107296256))))).
      { destruct (exec_seq_inv Hmag) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]];
          [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (vim & Hvim & _ & -> & -> & _).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom Hm_4a Hvim) as Hldim; rewrite Him3_ld in Hldim; injection Hldim as <-.
        destruct (exec_set_inv S1) as (vd & Hvd & _ & -> & -> & _).
        inv Hvd; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'21 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end.
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_4a
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_4a
          | reflexivity ]. }
      destruct H4b as (-> & Hm_4b & Hdt_4b & Him_4b).
      destruct (hsp_f32_div_32_unit im Hfim Him_rg) as [Hfdiv Hdiv_rg].
      destruct (exec_seq_inv Hst_b2) as [(? & le4c & m4c & ? & _ & Hfv_add & Hfa_add) | [Hn Hfv_add]];
        [| destruct (exec_seq_inv Hfv_add) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 S1a]];
            [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
            | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H4c : exists acc, f32_fin acc /\ (Rabs (f32_R acc) <= 3 / 2)%R /\
                    Mem.load Mfloat32 m4c bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.add fv1 acc)) /\
                    gSineTable_intact m4c bsin /\ le4c ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le4c ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0)))).
      { destruct (exec_seq_inv Hfv_add) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]];
          [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (v19 & Hv19 & _ & -> & -> & _).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4b Hv19) as Hld19; rewrite Hfv1_ld in Hld19; injection Hld19 as <-.
        destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & Ha) | [Hn S1a]];
          [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S1a) as (v20 & Hv20 & _ & -> & -> & _).
        assert (Hcos : exists c, v20 = Vsingle c /\ f32_fin c /\ (-1 <= f32_R c <= 1)%R)
          by (eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin3 | | exact Hv20]; left; reflexivity).
        destruct Hcos as (c & -> & Hfc_c & Hbc_c).
        destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
        assert (Hm_4c : (PTree.set mario_actions_airborne._t'20 (Vsingle c) (PTree.set mario_actions_airborne._t'19 (Vsingle fv1) le4b)) ! mario_actions_airborne._m = Some (Vptr bm om))
          by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_4b).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4c Hla) as (-> & -> & ->).
        inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'19 _) _ |- _ => inv He; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Omul (Ebinop Omul _ _ _) _ _) _ |- _ =>
            inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
              inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'20 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._intendedMag _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite Him_4b in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
        cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_c; rewrite hsp_ptrofs_add_small in Hst_c by lia.
        destruct (hsp_f32_mul_exact_bound (Float32.of_bits (Int.repr 1069547520)) c (3 / 2)%R Hf15 Hfc_c F15 ltac:(lra)
          ltac:(rewrite Rabs_mult, Hv15; assert (Hc1 : (Rabs (f32_R c) <= 1)%R) by (apply Rabs_le; exact Hbc_c); pose proof (Rabs_pos (f32_R c)); unfold Rabs at 1; destruct (Rcase_abs (3 / 2)); nra)) as [Hfp1 Hbp1].
        destruct (hsp_f32_mul_exact_bound _ (Float32.div im (Float32.of_bits (Int.repr 1107296256))) (3 / 2)%R Hfp1 Hfdiv F15 ltac:(lra)
          ltac:(rewrite Rabs_mult; assert (Hd1 : (Rabs (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) <= 1)%R) by (apply Rabs_le; lra); pose proof (Rabs_pos (f32_R (Float32.mul (Float32.of_bits (Int.repr 1069547520)) c))); pose proof (Rabs_pos (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256))))); nra)) as [Hfp2 Hbp2].
        eexists; repeat match goal with |- _ /\ _ => split end;
          [ exact Hfp2 | exact Hbp2
          | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_c); reflexivity
          | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_c | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin3]
          | exact Hm_4c
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_4b ]. }
      destruct H4c as (acc & Hfacc & Hbacc & Hfv_4c & Hsin_4c & Hm_4c & Hdt_4c).
      (* `faceAngle[1] += ...`: writes `Mint16signed` at `om + 46` (disjoint from `om + 84` and `bsin`!) *)
      destruct (exec_seq_inv Hfa_add) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]];
        [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S0) as (v17 & _ & _ & -> & -> & _).
      destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & Ha) | [Hn S1a]];
        [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S1a) as (v18 & _ & _ & -> & -> & _).
      destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
      assert (Hm_4d : (PTree.set mario_actions_airborne._t'18 v18 (PTree.set mario_actions_airborne._t'17 v17 le4c)) ! mario_actions_airborne._m = Some (Vptr bm om))
        by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_4c).
      inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1;
          destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hm_4d ltac:(eassumption)) as (-> & -> & ->);
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof] in Hs;
          rewrite ?obj_ptr64_false in Hs; cbn in Hs; injection Hs as <- <- end end.
      inv Hasa; cbn [tshort access_mode Mem.storev] in *; try discriminate;
        lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end.
      assert (Hof46 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 44)) (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) = Ptrofs.unsigned om + 46).
      { unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & ?); lia);
        rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add;
        rewrite (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (2 * 1)), (Ptrofs.unsigned_repr 44), (Ptrofs.unsigned_repr (44 + 2 * 1)) by (rewrite obj_ptrofs_max_unsigned; lia);
        apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia. }
      lazymatch goal with Hst_fa : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rewrite Hof46 in Hst_fa;
        exists (Float32.add fv1 acc), acc; repeat match goal with |- _ /\ _ => split end;
          [ exact Hfacc | exact Hbacc | right; reflexivity
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hfv_4c | right; cbn [size_chunk]; lia]
          | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_fa | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin_4c]
          | exact Hm_4d
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_4c ] end.
    - (* Stick not held -> skip *)
      destruct (exec_skip_inv Hbr_in) as (_ & -> & -> & _).
      exists fv1, Float32.zero; repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | cbn [Binary.B2R Float32.zero]; rewrite Rabs_R0; lra | left; reflexivity
        | exact Hfv1_ld | exact Hsin3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdt_le3 ]. }
  destruct Hm4 as (fv2 & acc & Hfacc & Hbacc & Hfv2_disj & Hfv2_ld & Hsin4 & Hm_le4 & Hdt_le4).
  (* 4-5. `> dragThreshold` (`-1.0f`) and `< -16.0f` (`+2.0f`) clamps *)
  destruct (exec_seq_inv Hrest3) as [(? & le5 & m5 & ? & _ & Hcl1 & Hrest4) | [Hn Hcl1]].
  2:{ destruct (exec_seq_inv Hcl1) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn1 Hs]];
      [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       [destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 Hs2]];
        [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_skip_inv Hb) as (_ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]. }
  destruct (exec_seq_inv Hrest4) as [(? & le6 & m6 & ? & _ & Hcl2 & Hvels) | [Hn Hcl2]].
  2:{ destruct (exec_seq_inv Hcl2) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn1 Hs]];
      [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       [destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 Hs2]];
        [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_skip_inv Hb) as (_ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]. }
  pose proof (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcl1 Hcl2) as Hcl_both.
  destruct (hsp_exec_air_drag_clamps lp m4 bm om bsin cm fv2
      mario_actions_airborne._dragThreshold mario_actions_airborne._t'14 mario_actions_airborne._t'15
      mario_actions_airborne._t'12 mario_actions_airborne._t'13 _ _ _ _ _
      Hcm Hfo_fv Hom Hne_sin Hsin4 Hfv2_ld Hm_le4 Hdt_le4
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) Hcl_both)
    as (_ & Hm_le6 & _ & Hsin6 & Hfv4_ld).
  set (fv3 := if Float32.cmp Cgt fv2 (Float32.of_bits (Int.repr BITS_32_0)) then Float32.sub fv2 (Float32.of_bits (Int.repr BITS_1_0)) else fv2) in *.
  set (fv4 := if Float32.cmp Clt fv3 (Float32.neg (Float32.of_bits (Int.repr BITS_16_0))) then Float32.add fv3 (Float32.of_bits (Int.repr BITS_2_0)) else fv3) in *.
  destruct (hsp_air_fv_step_bound fv0 fv1 fv2 fv3 fv4 acc Hffv0 Hfacc Hbacc Hneg1 Hpos1 Hfv2_disj eq_refl eq_refl) as [HcaseA HcaseB].
  assert (Hfv4_fin_128 : f32_fin fv4 /\ (Rabs (f32_R fv4) <= 128)%R).
  { destruct (Rle_lt_dec (f32_R fv0) 32) as [Hle | Hgt].
    - destruct (HcaseB ltac:(lra)) as [Hf Hrg]; split; [exact Hf | apply Rabs_le; lra].
    - destruct (HcaseA ltac:(lra)) as [Hf Hrg]; split; [exact Hf | apply Rabs_le; lra]. }
  destruct Hfv4_fin_128 as [Hffv4 Hfv4_128].
  (* 6-7. `slideVelX = vel[0] = fv4 * sin(yaw)` and `slideVelZ = vel[2] = fv4 * cos(yaw)` *)
  assert (Hsv_vel_step : forall idx sv_fid sv_ofs e_tr tid0 tid1 tid2 tid3 leA mA tA leB mB outA,
    (idx = 0 /\ sv_fid = mario_actions_airborne._slideVelX /\ sv_ofs = 88) \/
    (idx = 2 /\ sv_fid = mario_actions_airborne._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) ->
    gSineTable_intact mA bsin ->
    leA ! mario_actions_airborne._m = Some (Vptr bm om) ->
    tid0 <> tid1 -> tid0 <> tid2 -> tid1 <> tid2 ->
    mario_actions_airborne._m <> tid0 -> mario_actions_airborne._m <> tid1 ->
    mario_actions_airborne._m <> tid2 -> mario_actions_airborne._m <> tid3 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence
        (Ssequence
          (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
            (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
              (Ssequence (Sset tid2 e_tr)
                (Sset tid3 (Ecast (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar tid2 tfloat) tfloat) tfloat)))))
          (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) sv_fid tfloat) (Etempvar tid3 tfloat)))
        (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._vel (tarray tfloat 3)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) (Etempvar tid3 tfloat))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    outA = Out_normal /\
    leB ! mario_actions_airborne._m = Some (Vptr bm om) /\
    gSineTable_intact mB bsin /\
    Mem.load Mfloat32 mB bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) /\
    exists vv mMid,
      Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle vv) = Some mMid /\
      Mem.store Mfloat32 mMid bm (Ptrofs.unsigned om + (72 + 4 * idx)) (Vsingle vv) = Some mB /\
      f32_fin vv /\ (Rabs (f32_R vv) <= Rabs (f32_R fv4))%R).
  { clear Hex Hbody Hrest1 Hrest2 Hrest3 Hrest4 Hvels Hfc Hsetup Hcl_both;
    intros idx sv_fid sv_ofs e_tr tid0 tid1 tid2 tid3 leA mA tA leB mB outA Hcase HfvA HsinA HmA N01 N02 N12 Nm0 Nm1 Nm2 Nm3 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full))
      by (destruct Hcase as [(-> & -> & ->) | (-> & -> & ->)]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & Hsv & Hvl) | [Hn Hsv]];
      [| destruct (exec_seq_inv Hsv) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn1 Hcomp]];
         [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
         | destruct (exec_seq_inv Hcomp) as [(? & ? & ? & ? & _ & _ & S1) | [Hn2 S0]];
           [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & S2) | [Hn3 S1a]];
            [destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & _ & S3) | [Hn4 S2a]];
             [destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))
             | destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn4 Ho))]
            | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn3 Ho))]
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]]].
    destruct (exec_seq_inv Hsv) as [(? & ? & ? & ? & _ & Hcomp & Ha_sv) | [Hn Hcomp]];
      [| destruct (exec_seq_inv Hcomp) as [(? & ? & ? & ? & _ & _ & S1) | [Hn2 S0]];
         [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & S2) | [Hn3 S1a]];
          [destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & _ & S3) | [Hn4 S2a]];
           [destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
           | destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn4 Ho))]
          | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn3 Ho))]
         | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]].
    destruct (exec_seq_inv Hcomp) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom HmA Hv0) as Hld0; rewrite HfvA in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (v1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & S2a & S3) | [Hn S2a]]; [| destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2a) as (v2 & Hv2 & _ & -> & -> & _); destruct (Htr _ _ Hv2) as (s & -> & Hfs & Hbs).
    destruct (exec_set_inv S3) as (v3 & Hv3 & _ & -> & -> & _).
    inv Hv3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
    assert (Hm_B : (PTree.set tid3 (Vsingle (Float32.mul fv4 s)) (PTree.set tid2 (Vsingle s) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle fv4) leA)))) ! mario_actions_airborne._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by assumption; exact HmA).
    destruct (exec_assign_inv Ha_sv) as (b1 & o1 & bf1 & va1 & va2 & Hl1 & Hr1 & Hc1 & Has1 & _ & -> & _).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hl1) as (-> & -> & ->).
    inv Hr1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    cbn [typeof] in Hc1; rewrite hsp_sem_cast_f32 in Hc1; injection Hc1 as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has1) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [(? & ? & ?) | (? & ? & ?)]; lia).
    destruct (exec_assign_inv Hvl) as (b2 & o2 & bf2 & vb1 & vb2 & Hl2 & Hr2 & Hc2 & Has2 & _ & -> & ->).
    destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ idx _ _ _ Hcm Hfo_vel ltac:(destruct Hcase as [(? & ? & ?) | (? & ? & ?)]; lia) Hm_B Hl2) as (-> & -> & ->).
    inv Hr2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    cbn [typeof] in Hc2; rewrite hsp_sem_cast_f32 in Hc2; injection Hc2 as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has2) as Hst2; rewrite hsp_vel_ofs in Hst2 by (destruct Hcase as [(? & ? & ?) | (? & ? & ?)]; lia).
    destruct (hsp_f32_mul_unit_exact fv4 s Hffv4 Hfs Hfv4_128 Hbs) as [Hfp Hbp].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hm_B
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst2 | intros ? ? ->; exact (Hne_sin eq_refl)] | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]]
      | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2), (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact HfvA | right; cbn [size_chunk]; destruct Hcase as [(? & ? & ?) | (? & ? & ?)]; lia | right; cbn [size_chunk]; destruct Hcase as [(? & ? & ?) | (? & ? & ?)]; lia]
      | eexists (Float32.mul fv4 s), _; repeat match goal with |- _ /\ _ => split end; [exact Hst1 | exact Hst2 | exact Hfp | exact Hbp] ]. }
  destruct (exec_seq_inv Hvels) as [(? & le7 & m7 & ? & _ & Hvx & Hvz) | [Hn Hvx]].
  2:{ destruct (Hsv_vel_step 0 mario_actions_airborne._slideVelX 88 _
        mario_actions_airborne._t'9 mario_actions_airborne._t'10 mario_actions_airborne._t'11 mario_actions_airborne._t'3
        _ _ _ _ _ _ (or_introl (conj eq_refl (conj eq_refl eq_refl))) Hfv4_ld Hsin6 Hm_le6
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) Hvx
        (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity))) as (Ho & _); exact (False_ind _ (Hn Ho)). }
  destruct (Hsv_vel_step 0 mario_actions_airborne._slideVelX 88 _
        mario_actions_airborne._t'9 mario_actions_airborne._t'10 mario_actions_airborne._t'11 mario_actions_airborne._t'3
        _ _ _ _ _ _ (or_introl (conj eq_refl (conj eq_refl eq_refl))) Hfv4_ld Hsin6 Hm_le6
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) Hvx
        (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity)))
    as (_ & Hm_le7 & Hsin7 & Hfv7 & vx' & mMidX & _ & Hst_vx & Hfvx & Hbvx).
  replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  assert (Hld_vx7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx'))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vx); reflexivity).
  destruct (Hsv_vel_step 2 mario_actions_airborne._slideVelZ 92 _
        mario_actions_airborne._t'6 mario_actions_airborne._t'7 mario_actions_airborne._t'8 mario_actions_airborne._t'4
        _ _ _ _ _ _ (or_intror (conj eq_refl (conj eq_refl eq_refl))) Hfv7 Hsin7 Hm_le7
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) Hvz
        (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin7 | | exact He]; left; reflexivity)))
    as (_ & _ & _ & Hfv8 & vz' & mMidZ & Hst_svz & Hst_vz & Hfvz & Hbvz).
  replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  exists fv4, vx', vz'; repeat match goal with |- _ /\ _ => split end;
    try assumption;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_svz); [exact Hld_vx7 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity
    | intro H32; exact (proj2 (HcaseA H32))
    | intro H48; exact (proj2 (HcaseB H48)) ].
Qed.

