(* OpClightHSpeedAirNoTurn.v — `ClightBigstep.eval_funcall` on `f_update_air_without_turn` *)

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
(* 3. Full `ClightBigstep.eval_funcall` on `f_update_air_without_turn`     *)
(* ======================================================================= *)

Theorem op_update_air_without_turn_eval_funcall :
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
      (Rabs (f32_R vz') < 120)%R.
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
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_airborne.f_update_air_without_turn _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_airborne.f_update_air_without_turn] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_airborne._m = Some (Vptr bm om)) by reflexivity.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _ & [Hf1 Hv1] & [Hf15 Hv15] & _ & [Hf10 Hv10] & _).
  pose proof (hsp_f32_exact_const _ _ (conj Hf1 Hv1)) as [F1 _].
  pose proof (hsp_f32_exact_const _ _ (conj Hf15 Hv15)) as [F15 _].
  pose proof (hsp_f32_exact_const _ _ (conj Hf10 Hv10)) as [F10 _].
  (* 0. `sidewaysSpeed = 0.0f` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hsw0 & Hex1) | [Hn Hsw0]];
    [| destruct (exec_set_inv Hsw0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hsw0) as (vsw0 & Hvsw0 & _ & -> & -> & _);
    inv Hvsw0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  (* 1. `check_horizontal_wind(m)` -> 0, entering `!0` branch *)
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hc_w & Hif_w) | [Hn Hc_w]];
    [| destruct (exec_call_inv Hc_w) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_w) as (? & ? & ? & vf & vargs & fd & vr & Hcf_w & Ha_w & Hargs & Hff & _ & Hfc_w & -> & _).
  cbn [typeof classify_fun] in Hcf_w; inv Hcf_w.
  pose proof (ose_call_resolve_lp Hr_chw Ha_w Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [rewrite PTree.gso, Hle0_m in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc0; injection Hc0 as <- end.
  destruct (Hchw _ _ _ Hfc_w) as (-> & ->).
  destruct (exec_if_inv Hif_w) as (vcw & bw & Hecw & Hbcw & Hbody).
  cbn [set_opttemp] in *.
  inv Hecw; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
    lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'3 _) _ |- _ => inv Hx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hu : sem_unary_operation Onotbool _ _ _ = Some _ |- _ => cbn [typeof] in Hu; rewrite hsp_sem_notbool_tint in Hu; injection Hu as <- end.
  unfold bool_val, classify_bool, Val.of_bool in Hbcw; cbn in Hbcw; inv Hbcw.
  (* 2. `dragThreshold = 32.0f` + `approach_f32` *)
  destruct (exec_seq_inv Hbody) as [(? & le3 & m3 & ? & _ & Hdt & Hrest1) | [Hn Hdt]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hdt]; reflexivity].
  destruct (exec_seq_inv Hrest1) as [(? & le4 & m4 & ? & _ & Happ & Hrest2) | [Hn Happ]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Happ]; reflexivity].
  pose proof (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdt Happ) as Hsetup.
  assert (Hm_le2 : (PTree.set mario_actions_airborne._t'3 (Vint Int.zero) (PTree.set mario_actions_airborne._sidewaysSpeed (Vsingle (Float32.of_bits (Int.repr 0))) le0)) ! mario_actions_airborne._m = Some (Vptr bm om))
    by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m).
  destruct (hsp_exec_air_drag_setup lp m bm om bsin cm act fv0
      mario_actions_airborne._t'30 mario_actions_airborne._t'29 mario_actions_airborne._t'1
      mario_actions_airborne._t'2 mario_actions_airborne._dragThreshold _ _ _ _ _
      Hcm Hfo_act Hfo_fv Hr_app Hom Hne_sin Hsin Hact Hact_ne Hfv0 Hffv0 Hm_le2
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) Hsetup)
    as (_ & Hm_le4 & Hdt_le4 & Hsin4 & fv1 & Hst_fv1 & Hneg1 & Hpos1).
  (* Track `sidewaysSpeed` across `Hdt` + `Happ` *)
  assert (Hsw_le4 : le4 ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle (Float32.of_bits (Int.repr 0)))).
  { destruct (exec_seq_inv Hdt) as [(? & ? & ? & ? & _ & Hdt1 & Hdt2) | [Hn Hdt1]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hdt1]; reflexivity].
    destruct (exec_seq_inv Hdt1) as [(? & ? & ? & ? & _ & Hs_a & Hif_a) | [Hn Hs_a]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs_a]; reflexivity].
    destruct (exec_set_inv Hs_a) as (? & _ & _ & -> & -> & _).
    destruct (exec_set_inv Hdt2) as (? & _ & _ & -> & -> & _).
    destruct (exec_seq_inv Happ) as [(? & ? & ? & ? & _ & Hca & Has) | [Hn Hca]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hca]; reflexivity].
    destruct (exec_seq_inv Hca) as [(? & ? & ? & ? & _ & Hs_f & Hc_f) | [Hn Hs_f]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs_f]; reflexivity].
    destruct (exec_set_inv Hs_f) as (? & _ & _ & -> & -> & _).
    destruct (exec_call_inv Hc_f) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & -> & _).
    destruct (exec_assign_inv Has) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & -> & _).
    destruct (exec_if_inv Hif_a) as (? & ba & _ & _ & Hba); destruct ba;
      destruct (exec_set_inv Hba) as (? & _ & _ & -> & -> & _);
      cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss. }
  assert (Hfv1_ld : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv1); reflexivity).
  assert (Him4_ld : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 32) = Some (Vsingle im))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv1); [exact Him | right; cbn [size_chunk]; lia]).
  (* 3. Stick block (`m->input & 1`): updates `forwardVel` (+acc, |acc|<=1.5) & `sidewaysSpeed` (|sw|<=10) *)
  destruct (exec_seq_inv Hrest2) as [(? & le5 & m5 & ? & _ & Hstick & Hrest3) | [Hn Hstick]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hstick]; reflexivity].
  assert (Hm5 : exists fv2 acc sw,
    f32_fin acc /\ (Rabs (f32_R acc) <= 3 / 2)%R /\ (fv2 = fv1 \/ fv2 = Float32.add fv1 acc) /\
    f32_fin sw /\ (Rabs (f32_R sw) <= 10)%R /\
    Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\
    gSineTable_intact m5 bsin /\ le5 ! mario_actions_airborne._m = Some (Vptr bm om) /\
    le5 ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) /\
    le5 ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw)).
  { destruct (exec_seq_inv Hstick) as [(? & ? & ? & ? & _ & Hs_in & Hif_in) | [Hn Hs_in]];
      [| destruct (exec_set_inv Hs_in) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs_in) as (vin & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif_in) as (? & b_in & _ & _ & Hbr_in); destruct b_in.
    - destruct (exec_seq_inv Hbr_in) as [(? & le5a & m5a & ? & _ & Hdyaw & Hst_b1) | [Hn Hdyaw]];
        [| destruct (exec_seq_inv Hdyaw) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & S2) | [Hn2 S1a]];
            [destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
            | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H5a : m5a = m4 /\ le5a ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le5a ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0)))).
      { destruct (exec_seq_inv Hdyaw) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
        destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S1a) as (? & _ & _ & -> & -> & _).
        destruct (exec_set_inv S2) as (? & _ & _ & -> & -> & _).
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le4
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_le4 ]. }
      destruct H5a as (-> & Hm_5a & Hdt_5a).
      destruct (exec_seq_inv Hst_b1) as [(? & le5b & m5b & ? & _ & Hmag & Hst_b2) | [Hn Hmag]];
        [| destruct (exec_seq_inv Hmag) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H5b : m5b = m4 /\ le5b ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le5b ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) /\
                    le5b ! mario_actions_airborne._intendedMag = Some (Vsingle (Float32.div im (Float32.of_bits (Int.repr 1107296256))))).
      { destruct (exec_seq_inv Hmag) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (vim & Hvim & _ & -> & -> & _).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom Hm_5a Hvim) as Hldim; rewrite Him4_ld in Hldim; injection Hldim as <-.
        destruct (exec_set_inv S1) as (vd & Hvd & _ & -> & -> & _).
        inv Hvd; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'26 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end.
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_5a
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_5a
          | reflexivity ]. }
      destruct H5b as (-> & Hm_5b & Hdt_5b & Him_5b).
      destruct (hsp_f32_div_32_unit im Hfim Him_rg) as [Hfdiv Hdiv_rg].
      destruct (exec_seq_inv Hst_b2) as [(? & le5c & m5c & ? & _ & Hfv_add & Hsw_set) | [Hn Hfv_add]];
        [| destruct (exec_seq_inv Hfv_add) as [(? & ? & ? & ? & _ & _ & S1) | [Hn1 S0]];
           [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 S1a]];
            [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
            | destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
           | destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
      assert (H5c : exists acc, f32_fin acc /\ (Rabs (f32_R acc) <= 3 / 2)%R /\
                    Mem.load Mfloat32 m5c bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.add fv1 acc)) /\
                    gSineTable_intact m5c bsin /\ le5c ! mario_actions_airborne._m = Some (Vptr bm om) /\
                    le5c ! mario_actions_airborne._dragThreshold = Some (Vsingle (Float32.of_bits (Int.repr BITS_32_0))) /\
                    le5c ! mario_actions_airborne._intendedMag = Some (Vsingle (Float32.div im (Float32.of_bits (Int.repr 1107296256))))).
      { destruct (exec_seq_inv Hfv_add) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (v24 & Hv24 & _ & -> & -> & _).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_5b Hv24) as Hld24; rewrite Hfv1_ld in Hld24; injection Hld24 as <-.
        destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & Ha) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S1a) as (v25 & Hv25 & _ & -> & -> & _).
        assert (Hcos : exists c, v25 = Vsingle c /\ f32_fin c /\ (-1 <= f32_R c <= 1)%R)
          by (eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin4 | | exact Hv25]; left; reflexivity).
        destruct Hcos as (c & -> & Hfc_c & Hbc_c).
        destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
        assert (Hm_5c : (PTree.set mario_actions_airborne._t'25 (Vsingle c) (PTree.set mario_actions_airborne._t'24 (Vsingle fv1) le5b)) ! mario_actions_airborne._m = Some (Vptr bm om))
          by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_5b).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_5c Hla) as (-> & -> & ->).
        inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'24 _) _ |- _ => inv He; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Omul (Ebinop Omul _ _ _) _ _) _ |- _ =>
            inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
              inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._intendedMag _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite Him_5b in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'25 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
        cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_c; rewrite hsp_ptrofs_add_small in Hst_c by lia.
        destruct (hsp_f32_mul_exact_bound (Float32.div im (Float32.of_bits (Int.repr 1107296256))) c 1%R Hfdiv Hfc_c F1 ltac:(lra)
          ltac:(rewrite Rabs_mult; assert (Hd1 : (Rabs (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) <= 1)%R) by (apply Rabs_le; lra); assert (Hc1 : (Rabs (f32_R c) <= 1)%R) by (apply Rabs_le; exact Hbc_c); pose proof (Rabs_pos (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256))))); pose proof (Rabs_pos (f32_R c)); nra)) as [Hfp1 Hbp1].
        destruct (hsp_f32_mul_exact_bound _ (Float32.of_bits (Int.repr 1069547520)) (3 / 2)%R Hfp1 Hf15 F15 ltac:(lra)
          ltac:(rewrite Rabs_mult, Hv15; pose proof (Rabs_pos (f32_R (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) c))); unfold Rabs at 2; destruct (Rcase_abs (3 / 2)); nra)) as [Hfp2 Hbp2].
        eexists; repeat match goal with |- _ /\ _ => split end;
          [ exact Hfp2 | exact Hbp2
          | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_c); reflexivity
          | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_c | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin4]
          | exact Hm_5c
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_5b
          | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); reflexivity ]. }
      destruct H5c as (acc & Hfacc & Hbacc & Hfv_5c & Hsin_5c & Hm_5c & Hdt_5c & Him_5c).
      (* `sidewaysSpeed = (intendedMag * sin(dYaw)) * 10.0f` *)
      destruct (exec_seq_inv Hsw_set) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S0) as (v23 & Hv23 & _ & -> & -> & _).
      assert (Hsn : exists s, v23 = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R)
        by (eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin_5c | | exact Hv23]; left; reflexivity).
      destruct Hsn as (s & -> & Hfs & Hbs).
      destruct (exec_set_inv S1) as (vsw & Hvsw & _ & -> & -> & _).
      inv Hvsw; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._intendedMag _) _ |- _ => inv H2; [rewrite PTree.gso, Him_5c in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._t'23 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
      destruct (hsp_f32_mul_exact_bound (Float32.div im (Float32.of_bits (Int.repr 1107296256))) s 1%R Hfdiv Hfs F1 ltac:(lra)
        ltac:(rewrite Rabs_mult; assert (Hd1 : (Rabs (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256)))) <= 1)%R) by (apply Rabs_le; lra); assert (Hs1 : (Rabs (f32_R s) <= 1)%R) by (apply Rabs_le; exact Hbs); pose proof (Rabs_pos (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256))))); pose proof (Rabs_pos (f32_R s)); nra)) as [Hfp1 Hbp1].
      destruct (hsp_f32_mul_exact_bound _ (Float32.of_bits (Int.repr 1092616192)) 10%R Hfp1 Hf10 F10 ltac:(lra)
        ltac:(rewrite Rabs_mult, Hv10; pose proof (Rabs_pos (f32_R (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) s))); unfold Rabs at 2; destruct (Rcase_abs 10); nra)) as [Hfsw Hbsw].
      exists (Float32.add fv1 acc), acc, (Float32.mul (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) s) (Float32.of_bits (Int.repr 1092616192))); repeat match goal with |- _ /\ _ => split end;
        [ exact Hfacc | exact Hbacc | right; reflexivity | exact Hfsw | exact Hbsw
        | exact Hfv_5c | exact Hsin_5c
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_5c
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdt_5c
        | reflexivity ].
    - destruct (exec_skip_inv Hbr_in) as (_ & -> & -> & _).
      exists fv1, Float32.zero, (Float32.of_bits (Int.repr 0)); repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | cbn [Binary.B2R Float32.zero]; rewrite Rabs_R0; lra | left; reflexivity
        | exact Hf0 | rewrite Hv0, Rabs_R0; lra | exact Hfv1_ld | exact Hsin4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdt_le4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hsw_le4 ]. }
  destruct Hm5 as (fv2 & acc & sw & Hfacc & Hbacc & Hfv2_disj & Hfsw & Hbsw & Hfv2_ld & Hsin5 & Hm_le5 & Hdt_le5 & Hsw_le5).
  (* 4-5. `> dragThreshold` and `< -16.0f` clamps *)
  destruct (exec_seq_inv Hrest3) as [(? & le6 & m6 & ? & _ & Hcl1 & Hrest4) | [Hn Hcl1]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl1]; reflexivity].
  destruct (exec_seq_inv Hrest4) as [(? & le7 & m7 & ? & _ & Hcl2 & Hvels) | [Hn Hcl2]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl2]; reflexivity].
  pose proof (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcl1 Hcl2) as Hcl_both.
  destruct (hsp_exec_air_drag_clamps lp m5 bm om bsin cm fv2
      mario_actions_airborne._dragThreshold mario_actions_airborne._t'20 mario_actions_airborne._t'21
      mario_actions_airborne._t'18 mario_actions_airborne._t'19 _ _ _ _ _
      Hcm Hfo_fv Hom Hne_sin Hsin5 Hfv2_ld Hm_le5 Hdt_le5
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) Hcl_both)
    as (_ & Hm_le7 & Hk_le7 & Hsin7 & Hfv4_ld).
  assert (Hsw_le7 : le7 ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw))
    by (rewrite Hk_le7 by (apply Pos.eqb_neq; reflexivity); exact Hsw_le5).
  set (fv3 := if Float32.cmp Cgt fv2 (Float32.of_bits (Int.repr BITS_32_0)) then Float32.sub fv2 (Float32.of_bits (Int.repr BITS_1_0)) else fv2) in *.
  set (fv4 := if Float32.cmp Clt fv3 (Float32.neg (Float32.of_bits (Int.repr BITS_16_0))) then Float32.add fv3 (Float32.of_bits (Int.repr BITS_2_0)) else fv3) in *.
  destruct (hsp_air_fv_step_bound fv0 fv1 fv2 fv3 fv4 acc Hffv0 Hfacc Hbacc Hneg1 Hpos1 Hfv2_disj eq_refl eq_refl) as [HcaseA HcaseB].
  assert (Hfv4_fin_109 : f32_fin fv4 /\ (Rabs (f32_R fv4) <= 109)%R).
  { destruct (Rle_lt_dec (f32_R fv0) 32) as [Hle | Hgt].
    - destruct (HcaseB ltac:(lra)) as [Hf Hrg]; split; [exact Hf | apply Rabs_le; lra].
    - destruct (HcaseA ltac:(lra)) as [Hf Hrg]; split; [exact Hf | apply Rabs_le; lra]. }
  destruct Hfv4_fin_109 as [Hffv4 Hfv4_109].
  (* 6-11. `slideVelX = fv4*sin`, `slideVelZ = fv4*cos`, `slideVelX += sw*sin(+0x4000)`, `slideVelZ += sw*cos(+0x4000)`, `vel[0]=svX`, `vel[2]=svZ` *)
  assert (Hsv_init : forall sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA,
    (sv_fid = mario_actions_airborne._slideVelX /\ sv_ofs = 88) \/
    (sv_fid = mario_actions_airborne._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) ->
    gSineTable_intact mA bsin ->
    leA ! mario_actions_airborne._m = Some (Vptr bm om) ->
    tid0 <> tid1 -> tid0 <> tid2 ->
    mario_actions_airborne._m <> tid0 -> mario_actions_airborne._m <> tid1 -> mario_actions_airborne._m <> tid2 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._forwardVel tfloat))
        (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
          (Ssequence (Sset tid2 e_tr)
            (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) sv_fid tfloat)
              (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar tid2 tfloat) tfloat))))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    outA = Out_normal /\
    leB ! mario_actions_airborne._m = Some (Vptr bm om) /\
    (forall k, k <> tid0 -> k <> tid1 -> k <> tid2 -> leB ! k = leA ! k) /\
    gSineTable_intact mB bsin /\
    exists sv : float32,
      Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle sv) = Some mB /\
      f32_fin sv /\ (Rabs (f32_R sv) <= Rabs (f32_R fv4))%R).
  { clear Hex Hex1 Hbody Hrest1 Hrest2 Hrest3 Hrest4 Hvels Hfc Hsetup Hcl_both;
    intros sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA Hcase HfvA HsinA HmA N01 N02 Nm0 Nm1 Nm2 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full))
      by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0_e & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom HmA Hv0_e) as Hld0; rewrite HfvA in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (v1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & S2a & Ha) | [Hn S2a]]; [| destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2a) as (v2 & Hv2 & _ & -> & -> & _); destruct (Htr _ _ Hv2) as (s & -> & Hfs & Hbs).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
    assert (Hm_B : (PTree.set tid2 (Vsingle s) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle fv4) leA))) ! mario_actions_airborne._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by assumption; exact HmA).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [[? ?] | [? ?]]; lia).
    destruct (hsp_f32_mul_unit_exact fv4 s Hffv4 Hfs ltac:(lra) Hbs) as [Hfp Hbp].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hm_B | intros k Hk0 Hk1 Hk2; rewrite !PTree.gso by assumption; reflexivity
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | exists (Float32.mul fv4 s); auto ]. }
  assert (Hsv_add : forall sv_fid sv_ofs sv0 e_tr tid0 tid1 tid2 leA mA tA leB mB outA,
    (sv_fid = mario_actions_airborne._slideVelX /\ sv_ofs = 88) \/
    (sv_fid = mario_actions_airborne._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) = Some (Vsingle sv0) ->
    f32_fin sv0 -> (Rabs (f32_R sv0) <= Rabs (f32_R fv4))%R ->
    gSineTable_intact mA bsin ->
    leA ! mario_actions_airborne._m = Some (Vptr bm om) ->
    leA ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw) ->
    tid0 <> tid1 -> tid0 <> tid2 ->
    mario_actions_airborne._m <> tid0 -> mario_actions_airborne._m <> tid1 -> mario_actions_airborne._m <> tid2 ->
    mario_actions_airborne._sidewaysSpeed <> tid0 -> mario_actions_airborne._sidewaysSpeed <> tid1 -> mario_actions_airborne._sidewaysSpeed <> tid2 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) sv_fid tfloat))
        (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) mario_actions_airborne._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
          (Ssequence (Sset tid2 e_tr)
            (Sassign (Efield (Ederef (Etempvar mario_actions_airborne._m (tptr (Tstruct mario_actions_airborne._MarioState noattr))) (Tstruct mario_actions_airborne._MarioState noattr)) sv_fid tfloat)
              (Ebinop Oadd (Etempvar tid0 tfloat) (Ebinop Omul (Etempvar mario_actions_airborne._sidewaysSpeed tfloat) (Etempvar tid2 tfloat) tfloat) tfloat))))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    outA = Out_normal /\
    leB ! mario_actions_airborne._m = Some (Vptr bm om) /\
    leB ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw) /\
    gSineTable_intact mB bsin /\
    exists sv' : float32,
      Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle sv') = Some mB /\
      f32_fin sv' /\ (Rabs (f32_R sv') <= Rabs (f32_R fv4) + 10 + / 131072)%R).
  { clear Hex Hex1 Hbody Hrest1 Hrest2 Hrest3 Hrest4 Hvels Hfc Hsetup Hcl_both;
    intros sv_fid sv_ofs sv0 e_tr tid0 tid1 tid2 leA mA tA leB mB outA Hcase Hsv0 Hfsv0 Hbsv0 HsinA HmA HswA N01 N02 Nm0 Nm1 Nm2 Nsw0 Nsw1 Nsw2 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full))
      by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0_e & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv ltac:(destruct Hcase as [[? ?] | [? ?]]; lia) Hom HmA Hv0_e) as Hld0; rewrite Hsv0 in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (v1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & S2a & Ha) | [Hn S2a]]; [| destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2a) as (v2 & Hv2 & _ & -> & -> & _); destruct (Htr _ _ Hv2) as (s & -> & Hfs & Hbs).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
    assert (Hm_B : (PTree.set tid2 (Vsingle s) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle sv0) leA))) ! mario_actions_airborne._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by assumption; exact HmA).
    assert (Hsw_B : (PTree.set tid2 (Vsingle s) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle sv0) leA))) ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw))
      by (rewrite !PTree.gso by assumption; exact HswA).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_airborne._sidewaysSpeed _) _ |- _ => inv H2; [lazymatch goal with Hlk : _ ! mario_actions_airborne._sidewaysSpeed = Some _ |- _ => rewrite !PTree.gso, Hsw_B in Hlk by assumption; injection Hlk as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [[? ?] | [? ?]]; lia).
    destruct (hsp_f32_mul_unit_exact sw s Hfsw Hfs ltac:(lra) Hbs) as [Hfms Hbms].
    destruct (hsp_f32_add_abs_bound sv0 (Float32.mul sw s) Float32.zero Hfsv0 Hfms ltac:(lra)) as [Hfa Hba].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hm_B | exact Hsw_B
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | exists (Float32.add sv0 (Float32.mul sw s)); repeat match goal with |- _ /\ _ => split end; [exact Hst1 | exact Hfa | lra] ]. }
  (* Step through the 6 sequential tail blocks *)
  destruct (exec_seq_inv Hvels) as [(? & le8 & m8 & ? & _ & Hsvx1 & Hvl1) | [Hn Hsvx1]];
    [| destruct (Hsv_init mario_actions_airborne._slideVelX 88 _ mario_actions_airborne._t'15 mario_actions_airborne._t'16 mario_actions_airborne._t'17
         _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hfv4_ld Hsin7 Hm_le7
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx1
         (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin7 | | exact He]; left; reflexivity))) as (Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hsv_init mario_actions_airborne._slideVelX 88 _ mario_actions_airborne._t'15 mario_actions_airborne._t'16 mario_actions_airborne._t'17
         _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hfv4_ld Hsin7 Hm_le7
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx1
         (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin7 | | exact He]; left; reflexivity)))
    as (_ & Hm_le8 & Hk_le8 & Hsin8 & svx0 & Hst_svx0 & Hfsvx0 & Hbsvx0).
  assert (Hsw_le8 : le8 ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw)) by (rewrite Hk_le8 by (apply Pos.eqb_neq; reflexivity); exact Hsw_le7).
  assert (Hfv8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx0); [exact Hfv4_ld | right; cbn [size_chunk]; lia]).
  assert (Hsvx8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svx0); reflexivity).
  destruct (exec_seq_inv Hvl1) as [(? & le9 & m9 & ? & _ & Hsvz1 & Hv2) | [Hn Hsvz1]];
    [| destruct (Hsv_init mario_actions_airborne._slideVelZ 92 _ mario_actions_airborne._t'12 mario_actions_airborne._t'13 mario_actions_airborne._t'14
         _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hfv8 Hsin8 Hm_le8
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz1
         (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin8 | | exact He]; left; reflexivity))) as (Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hsv_init mario_actions_airborne._slideVelZ 92 _ mario_actions_airborne._t'12 mario_actions_airborne._t'13 mario_actions_airborne._t'14
         _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hfv8 Hsin8 Hm_le8
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz1
         (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin8 | | exact He]; left; reflexivity)))
    as (_ & Hm_le9 & Hk_le9 & Hsin9 & svz0 & Hst_svz0 & Hfsvz0 & Hbsvz0).
  assert (Hsw_le9 : le9 ! mario_actions_airborne._sidewaysSpeed = Some (Vsingle sw)) by (rewrite Hk_le9 by (apply Pos.eqb_neq; reflexivity); exact Hsw_le8).
  assert (Hfv9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz0); [exact Hfv8 | right; cbn [size_chunk]; lia]).
  assert (Hsvx9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz0); [exact Hsvx8 | right; cbn [size_chunk]; lia]).
  assert (Hsvz9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz0); reflexivity).
  destruct (exec_seq_inv Hv2) as [(? & le10 & m10 & ? & _ & Hsvx2 & Hv3) | [Hn Hsvx2]];
    [| destruct (Hsv_add mario_actions_airborne._slideVelX 88 svx0 _ mario_actions_airborne._t'9 mario_actions_airborne._t'10 mario_actions_airborne._t'11
         _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hsvx9 Hfsvx0 Hbsvx0 Hsin9 Hm_le9 Hsw_le9
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx2
         (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin9 | | exact He]; right; reflexivity))) as (Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hsv_add mario_actions_airborne._slideVelX 88 svx0 _ mario_actions_airborne._t'9 mario_actions_airborne._t'10 mario_actions_airborne._t'11
         _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hsvx9 Hfsvx0 Hbsvx0 Hsin9 Hm_le9 Hsw_le9
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx2
         (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin9 | | exact He]; right; reflexivity)))
    as (_ & Hm_le10 & Hsw_le10 & Hsin10 & vx' & Hst_svx1 & Hfvx & Hbvx).
  assert (Hfv10 : Mem.load Mfloat32 m10 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx1); [exact Hfv9 | right; cbn [size_chunk]; lia]).
  assert (Hsvx10 : Mem.load Mfloat32 m10 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svx1); reflexivity).
  assert (Hsvz10 : Mem.load Mfloat32 m10 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx1); [exact Hsvz9 | right; cbn [size_chunk]; lia]).
  destruct (exec_seq_inv Hv3) as [(? & le11 & m11 & ? & _ & Hsvz2 & Hv4) | [Hn Hsvz2]];
    [| destruct (Hsv_add mario_actions_airborne._slideVelZ 92 svz0 _ mario_actions_airborne._t'6 mario_actions_airborne._t'7 mario_actions_airborne._t'8
         _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hsvz10 Hfsvz0 Hbsvz0 Hsin10 Hm_le10 Hsw_le10
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz2
         (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin10 | | exact He]; right; reflexivity))) as (Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hsv_add mario_actions_airborne._slideVelZ 92 svz0 _ mario_actions_airborne._t'6 mario_actions_airborne._t'7 mario_actions_airborne._t'8
         _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hsvz10 Hfsvz0 Hbsvz0 Hsin10 Hm_le10 Hsw_le10
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
         ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz2
         (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin10 | | exact He]; right; reflexivity)))
    as (_ & Hm_le11 & _ & _ & vz' & Hst_svz1 & Hfvz & Hbvz).
  assert (Hfv11 : Mem.load Mfloat32 m11 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz1); [exact Hfv10 | right; cbn [size_chunk]; lia]).
  assert (Hsvx11 : Mem.load Mfloat32 m11 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz1); [exact Hsvx10 | right; cbn [size_chunk]; lia]).
  assert (Hsvz11 : Mem.load Mfloat32 m11 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz1); reflexivity).
  (* Final copies `m->vel[0] = m->slideVelX; m->vel[2] = m->slideVelZ;` *)
  destruct (exec_seq_inv Hv4) as [(? & le12 & m12 & ? & _ & Hcp_x & Hcp_z) | [Hn Hcp_x]];
    [| destruct (exec_seq_inv Hcp_x) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn1 Hs]];
       [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))
       | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]].
  destruct (exec_seq_inv Hcp_x) as [(? & ? & ? & ? & _ & Hs_x & Ha_x) | [Hn Hs_x]]; [| destruct (exec_set_inv Hs_x) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_x) as (vx0 & Hvx0 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le11 Hvx0) as Hld_x; rewrite Hsvx11 in Hld_x; injection Hld_x as <-.
  destruct (exec_assign_inv Ha_x) as (bx & ox & bfx & vx1 & vx2 & Hlx & Hrx & Hcx & Hasx & _ & -> & _).
  assert (Hm_le12 : (PTree.set mario_actions_airborne._t'5 (Vsingle vx') le11) ! mario_actions_airborne._m = Some (Vptr bm om))
    by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le11).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le12 Hlx) as (-> & -> & ->).
  inv Hrx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; injection Hcx as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hst_vx; rewrite hsp_vel_ofs in Hst_vx by lia; replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  destruct (exec_seq_inv Hcp_z) as [(? & ? & ? & ? & _ & Hs_z & Ha_z) | [Hn Hs_z]]; [| destruct (exec_set_inv Hs_z) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_z) as (vz0 & Hvz0 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm_le12 Hvz0) as Hld_z;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vx), Hsvz11 in Hld_z by (right; cbn [size_chunk]; lia); injection Hld_z as <-.
  destruct (exec_assign_inv Ha_z) as (bz & oz & bfz & vz1 & vz2 & Hlz & Hrz & Hcz & Hasz & _ & -> & _).
  assert (Hm_le13 : (PTree.set mario_actions_airborne._t'4 (Vsingle vz') (PTree.set mario_actions_airborne._t'5 (Vsingle vx') le11)) ! mario_actions_airborne._m = Some (Vptr bm om))
    by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le12).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le13 Hlz) as (-> & -> & ->).
  inv Hrz; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; injection Hcz as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hst_vz; rewrite hsp_vel_ofs in Hst_vz by lia; replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  exists fv4, vx', vz'; repeat match goal with |- _ /\ _ => split end;
    try assumption;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hfv11 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_same _ _ _ _ _ _ Hst_vx); [reflexivity | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity
    | intro H32; exact (proj2 (HcaseA ltac:(lra)))
    | intro H48; exact (proj2 (HcaseB H48))
    | lra | lra ].
Qed.
