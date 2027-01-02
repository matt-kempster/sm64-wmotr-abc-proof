(* OpCoreHelpersD0.v -- Euclidean sliding-vector Flocq step + 70-TU `s_usa_clamp_tail`
   for `|vx'|, |vz'| <= 380` (Frame-1 `<= 320` AND post-f1 `100.0f` clamp).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 200L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving math_util.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpTopTrueSpeedInvB OpTopTrueSpeedInv OpCoreHelpersA OpCoreHelpersB0.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Lemma f32_neg1_70 : f32_fin (Float32.neg (Float32.of_bits (Int.repr 1065353216))) /\
  f32_R (Float32.neg (Float32.of_bits (Int.repr 1065353216))) = (-1)%R.
Proof. Local Transparent Float32.of_bits Float32.neg. split; [vm_compute; reflexivity | vm_compute; field]. Local Opaque Float32.of_bits Float32.neg. Qed.

Local Transparent Float32.mul Float32.add.
(* 1. Pure-Flocq Euclidean Sliding Vector Step (`R0 <= 350`, `A <= 11`, `0 <= loss <= L <= 1001/1000`) *)
Lemma hsp_f32_slide_vec_step : forall svx0 svz0 dvx dvz loss (R0 A L : R),
  f32_fin svx0 -> f32_fin svz0 -> f32_fin dvx -> f32_fin dvz -> f32_fin loss ->
  (0 <= R0 <= 350)%R -> (0 <= A <= 11)%R -> (0 <= L <= 1001 / 1000)%R ->
  (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= R0 * R0)%R ->
  (f32_R dvx * f32_R dvx + f32_R dvz * f32_R dvz <= A * A)%R ->
  (0 <= f32_R loss <= L)%R ->
  let vx' := Float32.mul (Float32.add svx0 dvx) loss in
  let vz' := Float32.mul (Float32.add svz0 dvz) loss in
  let Rout := ((R0 + A + / 8192) * L + / 8192)%R in
  f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= 380)%R /\ (Rabs (f32_R vz') <= 380)%R /\
  (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= Rout * Rout)%R.
Proof.
  intros svx0 svz0 dvx dvz loss R0 A L Hfx0 Hfz0 Hfdx Hfdz Hfl HR0 HA HL Hn0 Hd Hlr vx' vz' Rout.
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 24) with 16777216; reflexivity).
  assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | unfold bpow, radix2, radix_val; change (Z.pow_pos 2 20) with 1048576; lra]).
  assert (Hadd_b : forall a b, f32_fin a -> f32_fin b -> (Rabs (f32_R a + f32_R b) <= 370)%R ->
    f32_fin (Float32.add a b) /\ (Rabs (f32_R (Float32.add a b) - (f32_R a + f32_R b)) <= / 32768)%R).
  { clear -H24 H149; intros a b Hfa Hfb Hsum;
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b Hfa Hfb) as Hbp;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a + f32_R b)%R) in Hbp;
    pose proof (hsp_f32_round_NE_err_any (f32_R a + f32_R b)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24 in Eq;
    pose proof (Rabs_le_inv _ _ Eq); pose proof (Rabs_le_inv _ _ Hsum);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; unfold Rabs in *; destruct (Rcase_abs q); destruct (Rcase_abs (f32_R a + f32_R b)); lra);
    rewrite Hlt in Hbp; destruct Hbp as (Heq & Hfq & _); assert (Hr : f32_R (Float32.add a b) = q) by exact Heq; rewrite Hr; split; [exact Hfq | apply Rabs_le; unfold Rabs in *; destruct (Rcase_abs (f32_R a + f32_R b)); lra]. }
  assert (Hmul_b : forall a b, f32_fin a -> f32_fin b -> (Rabs (f32_R a * f32_R b) <= 375)%R ->
    f32_fin (Float32.mul a b) /\ (Rabs (f32_R (Float32.mul a b) - f32_R a * f32_R b) <= / 32768)%R).
  { clear -H24 H149; intros a b Hfa Hfb Hp;
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a * f32_R b)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R a * f32_R b)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24 in Eq;
    pose proof (Rabs_le_inv _ _ Eq); pose proof (Rabs_le_inv _ _ Hp);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; unfold Rabs in *; destruct (Rcase_abs q); destruct (Rcase_abs (f32_R a * f32_R b)); lra);
    rewrite Hlt, Hfa, Hfb in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfq & _); assert (Hr : f32_R (Float32.mul a b) = q) by exact Heq; rewrite Hr; split; [exact Hfq | apply Rabs_le; unfold Rabs in *; destruct (Rcase_abs (f32_R a * f32_R b)); lra]. }
  set (x0 := f32_R svx0) in *; set (z0 := f32_R svz0) in *; set (dx := f32_R dvx) in *; set (dz := f32_R dvz) in *.
  assert (Hcs : (x0 * dx + z0 * dz <= R0 * A)%R).
  { assert (Hid : ((x0 * x0 + z0 * z0) * (dx * dx + dz * dz) - (x0 * dx + z0 * dz) * (x0 * dx + z0 * dz) = (x0 * dz - z0 * dx) * (x0 * dz - z0 * dx))%R) by ring.
    assert (Hnn1 : (0 <= x0 * x0 + z0 * z0)%R) by (clearbody x0 z0; nra).
    assert (Hnn2 : (0 <= dx * dx + dz * dz)%R) by (clearbody dx dz; nra).
    assert (Hp2 : ((x0 * x0 + z0 * z0) * (dx * dx + dz * dz) <= (R0 * R0) * (A * A))%R) by (apply Rmult_le_compat; assumption).
    assert (Hsq : ((x0 * dx + z0 * dz) * (x0 * dx + z0 * dz) <= (R0 * A) * (R0 * A))%R).
    { replace ((R0 * R0) * (A * A))%R with ((R0 * A) * (R0 * A))%R in Hp2 by ring.
      assert (Hc2 : (0 <= (x0 * dz - z0 * dx) * (x0 * dz - z0 * dx))%R) by (set (c := (x0 * dz - z0 * dx)%R); clearbody c; nra). lra. }
    assert (Hra : (0 <= R0 * A)%R) by nra.
    set (p := (x0 * dx + z0 * dz)%R) in *; set (ra := (R0 * A)%R) in *; clearbody p ra; nra. }
  assert (Hle_sq : forall a b R, (0 <= R -> a * a + b * b <= R * R -> Rabs a <= R /\ Rabs b <= R)%R)
    by (intros a b R ? ?; split; apply Rabs_le; nra).
  assert (Hpert : forall u v e1 e2 R, (0 <= R -> u * u + v * v <= R * R -> Rabs e1 <= / 32768 -> Rabs e2 <= / 32768 -> (u + e1) * (u + e1) + (v + e2) * (v + e2) <= (R + / 8192) * (R + / 8192))%R).
  { clear -Hle_sq; intros u v e1 e2 R HR Huv He1 He2; destruct (Hle_sq u v R HR Huv) as [Hu Hv]; pose proof (Rabs_le_inv _ _ Hu); pose proof (Rabs_le_inv _ _ Hv); pose proof (Rabs_le_inv _ _ He1); pose proof (Rabs_le_inv _ _ He2); nra. }
  assert (Hu_sq : ((x0 + dx) * (x0 + dx) + (z0 + dz) * (z0 + dz) <= (R0 + A) * (R0 + A))%R) by (clearbody x0 z0 dx dz; nra).
  destruct (Hle_sq (x0 + dx)%R (z0 + dz)%R (R0 + A)%R ltac:(lra) Hu_sq) as [Hux_b Huz_b].
  destruct (Hadd_b svx0 dvx Hfx0 Hfdx ltac:(unfold x0, dx in Hux_b; lra)) as [Hfax Heax]; destruct (Hadd_b svz0 dvz Hfz0 Hfdz ltac:(unfold z0, dz in Huz_b; lra)) as [Hfaz Heaz].
  set (ax := f32_R (Float32.add svx0 dvx)) in *; set (az := f32_R (Float32.add svz0 dvz)) in *.
  assert (Ha_sq : (ax * ax + az * az <= (R0 + A + / 8192) * (R0 + A + / 8192))%R)
    by (replace ax with ((x0 + dx) + (ax - (x0 + dx)))%R by ring; replace az with ((z0 + dz) + (az - (z0 + dz)))%R by ring; apply Hpert; try assumption; lra).
  destruct (Hle_sq ax az (R0 + A + / 8192)%R ltac:(lra) Ha_sq) as [Hax_b Haz_b].
  set (ls := f32_R loss) in *; pose proof (Rabs_le_inv _ _ Hax_b); pose proof (Rabs_le_inv _ _ Haz_b).
  destruct (Hmul_b (Float32.add svx0 dvx) loss Hfax Hfl ltac:(apply Rabs_le; fold ax ls; clearbody ax ls; nra)) as [Hfvx Hevx].
  destruct (Hmul_b (Float32.add svz0 dvz) loss Hfaz Hfl ltac:(apply Rabs_le; fold az ls; clearbody az ls; nra)) as [Hfvz Hevz].
  set (rx := f32_R vx') in *; set (rz := f32_R vz') in *.
  assert (Hla_sq : ((ax * ls) * (ax * ls) + (az * ls) * (az * ls) <= ((R0 + A + / 8192) * L) * ((R0 + A + / 8192) * L))%R)
    by (replace ((ax * ls) * (ax * ls) + (az * ls) * (az * ls))%R with ((ax * ax + az * az) * (ls * ls))%R by ring; replace (((R0 + A + / 8192) * L) * ((R0 + A + / 8192) * L))%R with (((R0 + A + / 8192) * (R0 + A + / 8192)) * (L * L))%R by ring; apply Rmult_le_compat; try assumption; clearbody ax az ls; nra).
  assert (Hsq_out : (rx * rx + rz * rz <= Rout * Rout)%R)
    by (unfold Rout; replace rx with ((ax * ls) + (rx - ax * ls))%R by ring; replace rz with ((az * ls) + (rz - az * ls))%R by ring; apply Hpert; [clearbody ls; nra | exact Hla_sq | exact Hevx | exact Hevz]).
  assert (HRout : (0 <= Rout <= 380)%R) by (unfold Rout; nra).
  destruct (Hle_sq rx rz Rout (proj1 HRout) Hsq_out) as [Hrx_b Hrz_b].
  repeat match goal with |- _ /\ _ => split end; try assumption; lra.
Qed.

(* 2. 70-TU `s_usa_clamp_tail` for `|svx|, |svz| <= 380` (with `Mem.unchanged_on` + `|fv'|^2` bound!) *)
Local Transparent Float32.mul Float32.add.
Theorem op_70_usa_clamp_tail_380 :
  forall lp m b_save bm om b_pool le svx svz t le' m' out,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> le ! mario_actions_moving._m = Some (Vptr bm om) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx) -> Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz) ->
    f32_fin svx -> f32_fin svz -> (Rabs (f32_R svx) <= 380)%R -> (Rabs (f32_R svz) <= 380)%R ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m s_usa_clamp_tail t le' m' out ->
    Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 96 <= o) m m' /\
    exists svx' svz' fv' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\ f32_fin svx' /\ f32_fin svz' /\ f32_fin fv' /\
      (f32_R svx' * f32_R svx' + f32_R svz' * f32_R svz' <= 10001)%R /\ (Rabs (f32_R svx') <= 10001 / 100)%R /\ (Rabs (f32_R svz') <= 10001 / 100)%R /\
      (Rabs (f32_R fv') * Rabs (f32_R fv') <= (1 + / 100000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) + / 1000)%R.
Proof.
  intros lp m b_save bm om b_pool le svx svz t le' m' out H70 Habi Hom Hlm Lx Lz Hfx Hfz Hbx Hbz Hex.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _ & _ & _ & _ & _ & _ & _ & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hr_sqrtf).
  clear H70; unfold s_usa_clamp_tail in Hex; cbv zeta beta in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hsq_fv & Hex1) | [Hn Hsq_fv]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_fv]; reflexivity].
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 24) with 16777216; reflexivity).
  assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | unfold bpow, radix2, radix_val; change (Z.pow_pos 2 20) with 1048576; lra]).
  assert (Hfv_step : exists fv : float32, Mem.store Mfloat32 m bm (Ptrofs.unsigned om + 84) (Vsingle fv) = Some m1 /\
    le1 ! mario_actions_moving._m = Some (Vptr bm om) /\ f32_fin fv /\ (0 <= f32_R fv <= 541)%R /\
    (f32_R fv * f32_R fv <= (1 + / 100000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) + / 1000)%R /\
    (((f32_R svx * f32_R svx + f32_R svz * f32_R svz <= 1 /\ f32_R fv <= 10) \/ (1 - / 100000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) <= f32_R fv * f32_R fv)%R)).
  { clear -Hcm Hfo_fv Hfo_svx Hfo_svz Hr_sqrtf Habi Hom Hlm Lx Lz Hfx Hfz Hbx Hbz H24 H149 Hsq_fv.
    destruct (exec_seq_inv Hsq_fv) as [(?&?&?&?& _ & Hc_sq & Ha_fv) | [Hn Hc_sq]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_sq]; reflexivity].
    destruct (exec_seq_inv Hc_sq) as [(?&?&?&?& _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hlm Hv1) as E1; rewrite Lx in E1; inv E1.
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _); assert (Hm1 : (PTree.set mario_actions_moving._t'20 (Vsingle svx) le) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlm); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm1 Hv2) as E2; rewrite Lx in E2; inv E2.
    destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S3 & R3) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v3 & Hv3 & _ & -> & -> & _); assert (Hm2 : (PTree.set mario_actions_moving._t'21 (Vsingle svx) (PTree.set mario_actions_moving._t'20 (Vsingle svx) le)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm1); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm2 Hv3) as E3; rewrite Lz in E3; inv E3.
    destruct (exec_seq_inv R3) as [(?&?&?&?& _ & S4 & Hc) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S4) as (v4 & Hv4 & _ & -> & -> & _); assert (Hm3 : (PTree.set mario_actions_moving._t'22 (Vsingle svz) (PTree.set mario_actions_moving._t'21 (Vsingle svx) (PTree.set mario_actions_moving._t'20 (Vsingle svx) le))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm2); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm3 Hv4) as E4; rewrite Lz in E4; inv E4.
    destruct (exec_call_inv Hc) as (?&?&?& vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
      lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hx; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'20 _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'20 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'21 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'22 _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'22 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'23 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; inv Hs end end;
      lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; inv Hc0 end; inv Hfc_sq.
    assert (Hsq1 : forall u : float32, f32_fin u -> (Rabs (f32_R u) <= 380)%R ->
      f32_fin (Float32.mul u u) /\ (0 <= f32_R (Float32.mul u u) <= 145000)%R /\ ((1 - / 10000000) * (f32_R u * f32_R u) - / 1000000 <= f32_R (Float32.mul u u))%R /\ (f32_R (Float32.mul u u) <= (1 + / 10000000) * (f32_R u * f32_R u) + / 1000000)%R).
    { clear -H24 H149; intros u Hfu Hu; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u u) as Hbm;
      set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R u)%R) in Hbm;
      pose proof (hsp_f32_round_NE_err_any (f32_R u * f32_R u)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, (Rabs_pos_eq (f32_R u * f32_R u)) in Eq by nra; pose proof (Rabs_le_inv _ _ Eq); pose proof (Rabs_le_inv _ _ Hu);
      assert (Hqnn : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE; apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | apply valid_rnd_N | apply generic_format_0 | nra]);
      assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hqnn; nra);
      rewrite Hlt, Hfu in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfq & _); assert (Hr : f32_R (Float32.mul u u) = q) by exact Heq; rewrite Hr; repeat match goal with |- _ /\ _ => split end; try assumption; nra. }
    destruct (Hsq1 svx Hfx Hbx) as (Hfx2 & Hx2r & Hx2lo & Hx2hi); destruct (Hsq1 svz Hfz Hbz) as (Hfz2 & Hz2r & Hz2lo & Hz2hi).
    assert (Hadd : f32_fin (Float32.add (Float32.mul svx svx) (Float32.mul svz svz)) /\ (0 <= f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz)) <= 291000)%R /\
      ((1 - / 5000000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) - / 300000 <= f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz)))%R /\
      (f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz)) <= (1 + / 1000000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) + / 100000)%R).
    { clear -H24 H149 Hfx2 Hfz2 Hx2r Hz2r Hx2lo Hz2lo Hx2hi Hz2hi; pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx svx) (Float32.mul svz svz) Hfx2 Hfz2) as Hbp;
      set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx svx) + f32_R (Float32.mul svz svz))%R) in Hbp;
      pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul svx svx) + f32_R (Float32.mul svz svz))%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, (Rabs_pos_eq (f32_R (Float32.mul svx svx) + f32_R (Float32.mul svz svz))) in Eq by lra; pose proof (Rabs_le_inv _ _ Eq);
      assert (Hqnn : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE; apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | apply valid_rnd_N | apply generic_format_0 | lra]);
      assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hqnn; lra);
      rewrite Hlt in Hbp; destruct Hbp as (Heq & Hfq & _); assert (Hr : f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz)) = q) by exact Heq; rewrite Hr; repeat match goal with |- _ /\ _ => split end; try assumption; lra. }
    destruct Hadd as (Hfsum & Hsumr & Hsumlo & Hsumhi).
    destruct (op_sqrtf_eval_exact (globalenv lp) b_save bm b_pool _ _ m _ _ _ Habi ltac:(eassumption) Hfsum (proj1 Hsumr)) as (-> & -> & fv & -> & Hffv & Hfv0 & Hfv_eq).
    destruct (exec_assign_inv Ha_fv) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm4 : (set_opttemp (Some mario_actions_moving._t'12) (Vsingle fv) (PTree.set mario_actions_moving._t'23 (Vsingle svz) (PTree.set mario_actions_moving._t'22 (Vsingle svz) (PTree.set mario_actions_moving._t'21 (Vsingle svx) (PTree.set mario_actions_moving._t'20 (Vsingle svx) le))))) ! mario_actions_moving._m = Some (Vptr bm om))
      by (cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm4 Hla) as (-> & -> & ->).
    inv Hra; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia.
    pose proof (hsp_f32_round_NE_err_any (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz))))) as Efv;
      change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Efv; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Efv; rewrite <- Hfv_eq in Efv;
      set (S := (f32_R svx * f32_R svx + f32_R svz * f32_R svz)%R) in *; set (T := f32_R (Float32.add (Float32.mul svx svx) (Float32.mul svz svz))) in *; set (r := R_sqrt.sqrt T) in *;
      assert (Hr_nn : (0 <= r)%R) by apply R_sqrt.sqrt_pos; assert (Hr_sq : (r * r = T)%R) by (apply R_sqrt.sqrt_sqrt; lra); assert (Hr_hi : (r <= 540)%R) by (clearbody r; nra);
      rewrite H24, (Rabs_pos_eq r) in Efv by exact Hr_nn; pose proof (Rabs_le_inv _ _ Efv).
    exists fv; repeat match goal with |- _ /\ _ => split end; try assumption; [lra | set (rf := f32_R fv) in *; clearbody r rf; nra | destruct (Rle_lt_dec S 1) as [Hsm | Hbg]; [left; split; [exact Hsm | assert (Hr2 : (r <= 2)%R) by (clearbody r; nra); lra] | right; assert (Hr_lo : (1 / 2 <= r)%R) by (clearbody r; nra); set (rf := f32_R fv) in *; clearbody r rf; nra]]. }
  destruct Hfv_step as (fv & Hst_fv & Hm_le1 & Hffv & Hfv_rng & Hfv_up & Hnorm_disj).
  assert (Lfv1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity).
  assert (Lx1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Lx | right; cbn; lia]).
  assert (Lz1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Lz | right; cbn; lia]).
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hcl & Hsign) | [Hn Hcl]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl]; reflexivity].
  set (f100 := Float32.of_bits (Int.repr 1120403456)) in *; destruct hsp_slide_f32_consts as (_&_&_&_&_&_&_&_&_&[Hf100 H100]); fold f100 in Hf100, H100.
  assert (Hstep2 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 96 <= o) m1 m2 /\
    exists svx' svz' : float32, le2 ! mario_actions_moving._m = Some (Vptr bm om) /\
    Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx') /\ Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz') /\
    Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv) /\ f32_fin svx' /\ f32_fin svz' /\
    (f32_R svx' * f32_R svx' + f32_R svz' * f32_R svz' <= 10001)%R /\ (Rabs (f32_R svx') <= 10001 / 100)%R /\ (Rabs (f32_R svz') <= 10001 / 100)%R).
  { clear -Hcm Hfo_fv Hfo_svx Hfo_svz Hom Hm_le1 Lfv1 Lx1 Lz1 Hfx Hfz Hbx Hbz Hffv Hfv_rng Hnorm_disj Hf100 H100 Hcl.
    destruct (exec_seq_inv Hcl) as [(?&?&?&?& _ & Hs15 & Hif) | [Hn Hs15]]; [| destruct (exec_set_inv Hs15) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs15) as (v15 & Hv15 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le1 Hv15) as E15; rewrite Lfv1 in E15; inv E15.
    destruct (exec_if_inv Hif) as (vc & bc & Hec & Hbc & Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'15 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt _ _ _ ltac:(auto)) in Hs; inv Hs end;
      unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Cgt fv f100) eqn:Hgt; cbn in Hbc; inv Hbc.
    - assert (Hnorm : ((1 - / 100000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) <= f32_R fv * f32_R fv)%R)
        by (destruct Hnorm_disj as [[_ Hle10] | Hn0]; [exfalso; pose proof (proj1 (f32_cmp_iff_R Cgt fv f100 Hffv Hf100) Hgt); lra | exact Hn0]).
      pose proof (f32_slide_100_clamp_sound svx svz fv Hfx Hfz Hffv ltac:(lra) ltac:(lra) (proj1 Hfv_rng) Hnorm) as Hcl_ok; cbv zeta in Hcl_ok; fold f100 in Hcl_ok; rewrite Hgt in Hcl_ok; destruct Hcl_ok as (Hfx' & Hfz' & Hsq' & Hbx' & Hbz').
      destruct (exec_seq_inv Hbr) as [(? & le2a & m2a & ? & _ & Hsx & Hsz) | [Hn Hsx]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsx]; reflexivity].
      assert (Hupd1 : forall sv_fid sv_ofs sv0 tid_a tid_b leA mA tA leB mB oA, (sv_fid = mario_actions_moving._slideVelX /\ sv_ofs = 88) \/ (sv_fid = mario_actions_moving._slideVelZ /\ sv_ofs = 92) ->
        leA ! mario_actions_moving._m = Some (Vptr bm om) -> Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) = Some (Vsingle sv0) -> Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv) ->
        tid_a <> tid_b -> mario_actions_moving._m <> tid_a -> mario_actions_moving._m <> tid_b ->
        exec_stmt function_entry2 (globalenv lp) empty_env leA mA (Ssequence (Sset tid_a (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat))
          (Ssequence (Sset tid_b (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat))
            (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat) (Ebinop Odiv (Ebinop Omul (Etempvar tid_a tfloat) (Econst_single f100 tfloat) tfloat) (Etempvar tid_b tfloat) tfloat)))) tA leB mB oA ->
        leB ! mario_actions_moving._m = Some (Vptr bm om) /\ Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle (Float32.div (Float32.mul sv0 f100) fv)) = Some mB).
      { clear -Hcm Hfo_fv Hfo_svx Hfo_svz Hom; intros sv_fid sv_ofs sv0 tid_a tid_b leA mA tA leB mB oA Hc HmA Lsv Lfv0 Nab Nma Nmb Hst;
        assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full)) by (destruct Hc as [[-> ->]|[-> ->]]; assumption);
        destruct (exec_seq_inv Hst) as [(?&?&?&?& _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (va & Hva & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv ltac:(destruct Hc as [[? ?]|[? ?]]; lia) Hom HmA Hva) as Ea; rewrite Lsv in Ea; inv Ea;
        destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S2 & Ha) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (vb & Hvb & _ & -> & -> & _); assert (Hm1 : (PTree.set tid_a (Vsingle sv0) leA) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact HmA); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm1 Hvb) as Eb; rewrite Lfv0 in Eb; inv Eb;
        destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm2 : (PTree.set tid_b (Vsingle fv) (PTree.set tid_a (Vsingle sv0) leA)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm1);
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm2 Hla) as (-> & -> & ->); inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid_a _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by assumption; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid_b _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; inv Hs end;
        cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hc as [[? ?]|[? ?]]; lia); exact (conj Hm2 Hst1). }
      assert (Hm15 : (PTree.set mario_actions_moving._t'15 (Vsingle fv) le1) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le1).
      destruct (Hupd1 _ 88 svx mario_actions_moving._t'18 mario_actions_moving._t'19 _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hm15 Lx1 Lfv1 ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsx) as [Hm2a Hst_x].
      assert (Lz2a : Mem.load Mfloat32 m2a bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Lz1 | right; cbn; lia]).
      assert (Lfv2a : Mem.load Mfloat32 m2a bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Lfv1 | right; cbn; lia]).
      destruct (Hupd1 _ 92 svz mario_actions_moving._t'16 mario_actions_moving._t'17 _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hm2a Lz2a Lfv2a ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsz) as [Hm2b Hst_z].
      split; [eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_x | intros i Hi [Hne|[Hlo|Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | eapply Mem.store_unchanged_on; [exact Hst_z | intros i Hi [Hne|[Hlo|Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]] |].
      exists (Float32.div (Float32.mul svx f100) fv), (Float32.div (Float32.mul svz f100) fv); repeat match goal with |- _ /\ _ => split end; try assumption; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x); reflexivity | right; cbn; lia] | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z); reflexivity | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact Lfv2a | right; cbn; lia]].
    - destruct (exec_skip_inv Hbr) as (_ & -> & -> & _); assert (Hm2 : (PTree.set mario_actions_moving._t'15 (Vsingle fv) le1) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le1).
      split; [apply Mem.unchanged_on_refl |]; destruct Hnorm_disj as [[Hsm _] | Hn0];
        [exists svx, svz; repeat match goal with |- _ /\ _ => split end; try assumption; try lra; [apply Rabs_le; set (sx := f32_R svx) in *; set (sz := f32_R svz) in *; clearbody sx sz; nra | apply Rabs_le; set (sx := f32_R svx) in *; set (sz := f32_R svz) in *; clearbody sx sz; nra]
        |pose proof (f32_slide_100_clamp_sound svx svz fv Hfx Hfz Hffv ltac:(lra) ltac:(lra) (proj1 Hfv_rng) Hn0) as Hcl_ok; cbv zeta in Hcl_ok; fold f100 in Hcl_ok; rewrite Hgt in Hcl_ok; destruct Hcl_ok as (_&_&Hsq'&Hbx'&Hbz'); exists svx, svz; repeat match goal with |- _ /\ _ => split end; assumption]. }
  destruct Hstep2 as (Hu2 & svx' & svz' & Hm_le2 & Lx2 & Lz2 & Lfv2 & Hfx' & Hfz' & Hsq' & Hbx' & Hbz').
  assert (Hu3 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m2 m').
  { eapply proj1, (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m2 _ _ _ _ _ bm om mario_actions_moving._m [mario_actions_moving._forwardVel] [] [] Hsign);
      [vm_cast_no_check (eq_refl true) | exact Hm_le2 | exact Hom
      | intros f co ofs bf0 [<- | []] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_fv in Hfo; inv Hfo; repeat split; try lia; intros i Hi [Hne|[Hlo|Hhi]]; try (exact (Hne eq_refl)); lia
      | intros ? ? ? ? [] | intros ? ? ? ? ? ? ? ? []]. }
  assert (Hfv_end : exists fv', Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\ f32_fin fv' /\ Rabs (f32_R fv') = f32_R fv).
  { clear -Hcm Hfo_fv Hom Hm_le2 Lfv2 Hffv Hfv_rng Hsign.
    destruct (exec_seq_inv Hsign) as [(? & le3 & m3 & ? & _ & Hc3 & Hif3) | [Hn Hc3]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc3]; reflexivity].
    assert (Hm3 : m3 = m2 /\ le3 ! mario_actions_moving._m = Some (Vptr bm om))
      by (destruct (exec_if_inv Hc3) as (?&[]&_&_&Hb3); (destruct (exec_set_inv Hb3) as (?&_&_&->&->&_); split; [reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le2])).
    destruct Hm3 as (-> & Hm_le3); destruct (exec_if_inv Hif3) as (?&[]&_&_&Hb4);
    [| destruct (exec_skip_inv Hb4) as (_&->&->&_); exists fv; repeat match goal with |- _ /\ _ => split end; [exact Lfv2 | exact Hffv | rewrite Rabs_pos_eq; lra]].
    destruct (exec_seq_inv Hb4) as [(?&?&?&?& _ & S14 & Ha14) | [Hn S14]]; [| destruct (exec_set_inv S14) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S14) as (v14 & Hv14 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le3 Hv14) as E14; rewrite Lfv2 in E14; inv E14.
    destruct (exec_assign_inv Ha14) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
      assert (Hm14 : (PTree.set mario_actions_moving._t'14 (Vsingle fv) le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3);
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm14 Hla) as (-> & -> & ->);
      inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'14 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hu : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Hu; inv Hu end end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst14; rewrite hsp_ptrofs_add_small in Hst14 by lia.
    set (fm1 := Float32.neg (Float32.of_bits (Int.repr 1065353216))); destruct f32_neg1_70 as [Hfn1 Hrn1]; fold fm1 in Hfn1, Hrn1.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv fm1) as Hbm;
    rewrite Hrn1, Rmult_comm in Hbm; replace (-1 * f32_R fv)%R with (- f32_R fv)%R in Hbm by lra;
    assert (Hfmt : generic_format radix2 (SpecFloat.fexp 24 128) (- f32_R fv)%R) by (apply generic_format_opp; apply Binary.generic_format_B2R);
    rewrite Generic_fmt.round_generic in Hbm by (try apply valid_rnd_N; exact Hfmt);
    assert (Hlt : Rlt_bool (Rabs (- f32_R fv)) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_Ropp, Rabs_pos_eq by lra; lra);
    rewrite Hlt, Hffv, Hfn1 in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfm & _).
    fold fm1 in Hst14; exists (Float32.mul fv fm1); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst14); reflexivity | exact Hfm | assert (Hr : f32_R (Float32.mul fv fm1) = (- f32_R fv)%R) by exact Heq; rewrite Hr, Rabs_Ropp, Rabs_pos_eq; lra]. }
  destruct Hfv_end as (fv' & Lfv' & Hffv' & Hfv'_eq).
  split; [eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_fv | intros i Hi [Hne|[Hlo|Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.unchanged_on_implies; [exact Hu3 | intros b o [Hne|[Hlo|Hhi]] _; [left; exact Hne | right; lia | right; lia]]]] |].
  exists svx', svz', fv'; repeat match goal with |- _ /\ _ => split end; try assumption;
    [eapply Mem.load_unchanged_on; [exact Hu3 | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | exact Lx2]
    |eapply Mem.load_unchanged_on; [exact Hu3 | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | exact Lz2]
    |rewrite Hfv'_eq; exact Hfv_up].
Qed.
Local Opaque Float32.mul Float32.add.
