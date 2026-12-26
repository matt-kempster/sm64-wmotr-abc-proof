(* ===================================================================== *)
(* SurfNy (GOAL 2): the normal's y of a triangle that is a line seen from  *)
(* above (read_surface_data).  Its integer ny is 0; the code then          *)
(* multiplies by 1.0 / sqrtf(nx*nx + ny*ny + nz*nz), so the stored y is    *)
(* +-0 unless that factor is infinite or NaN.                              *)
(*   sq_arg     the sum of squares is in sqrtf's domain (FpuValue.sqrt_in) *)
(*   ny_flat    past the test mag < 0.0001 the stored y is +-0             *)
(*   sqrtf_must FpuValue.sqrtf_value says a call may return Float32.sqrt x; *)
(*              CompCert's determinism of external calls makes that the     *)
(*              only result.  So no new clause about sqrtf is needed.      *)
(* ===================================================================== *)
From Coq Require Import ZArith Reals Lra Lia String List.
From compcert Require Import Coqlib Floats Integers Values AST Events Globalenvs IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From Flocq Require Import BinarySingleNaN.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat FpuValue.
Import ListNotations.

Theorem sqrtf_must : sqrtf_value -> forall (ge : Senv.t) x m t v m', sqrt_in x = true ->
  external_functions_sem "sqrtf" sqrtf_sig ge [Vsingle x] m t v m' -> v = Vsingle (Float32.sqrt x).
Proof.
  intros SV ge x m t v m' I H. pose proof (SV ge x m I) as K.
  destruct (ec_determ (external_functions_properties "sqrtf" sqrtf_sig) _ _ _ _ _ _ _ _ _ H K) as (M & D).
  inversion M. subst t. exact (proj1 (D eq_refl)).
Qed.

Local Open Scope R_scope.
Local Transparent Float32.add Float32.mul Float32.sqrt Float32.of_int Float32.cmp Float32.compare
  Float.div Float.of_single Float.to_single Float.cmp Float.compare Float.of_bits.

(* zero, or at least one: what a sum of integer squares is, rounded *)
Definition pz (e : Z) (f : float32) : Prop := F32 f = true /\ (R2 f = 0 \/ 1 <= R2 f) /\ R2 f <= bpow radix2 e.

Lemma rnd_bp : forall e, (0 <= e <= 100)%Z -> rnd (bpow radix2 e) = bpow radix2 e.
Proof.
  intros e H. apply round_generic; [ exact _ | ]. apply generic_format_bpow. unfold SpecFloat.fexp, SpecFloat.emin. lia.
Qed.
Lemma rnd_pz : forall e x, (0 <= e <= 100)%Z -> x = 0 \/ 1 <= x -> x <= bpow radix2 e -> (rnd x = 0 \/ 1 <= rnd x) /\ rnd x <= bpow radix2 e.
Proof.
  intros e x He H U. split.
  - destruct H as [-> | H]; [ left; exact rnd_0 | right; apply (rnd_ge_int x 1); [ lia | exact H ] ].
  - rewrite <- (rnd_bp e He). apply rnd_mono. exact U.
Qed.
Lemma pz_ovf : forall e x, (0 <= e <= 100)%Z -> x = 0 \/ 1 <= x -> x <= bpow radix2 e -> Rabs x <= bpow radix2 100.
Proof.
  intros e x He H U. rewrite Rabs_pos_eq by (destruct H; lra). eapply Rle_trans; [ exact U | apply bpow_le; lia ].
Qed.
Lemma add_pz : forall e f g, (0 <= e < 100)%Z -> pz e f -> pz e g -> pz (e + 1) (Float32.add f g).
Proof.
  intros e f g He (Ff & Hf & Uf) (Fg & Hg & Ug).
  assert (S : R2 f + R2 g = 0 \/ 1 <= R2 f + R2 g) by (destruct Hf, Hg; first [ left; lra | right; lra ]).
  assert (U : R2 f + R2 g <= bpow radix2 (e + 1)) by (rewrite bpow_plus; change (bpow radix2 1) with 2; lra).
  destruct (f32_add_val f g Ff Fg (pz_ovf (e + 1) _ ltac:(lia) S U)) as (V & F).
  destruct (rnd_pz (e + 1) _ ltac:(lia) S U) as (A & B). split; [ exact F | rewrite V; exact (conj A B) ].
Qed.

Definition si (z : Z) : float32 := Float32.of_int (Int.repr z).
Lemma si_val : forall z, (Z.abs z <= 4194304)%Z -> F32 (si z) = true /\ R2 (si z) = IZR z.
Proof.
  intros z H. assert (E : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; unfold Int.min_signed, Int.max_signed; cbn; lia).
  destruct (of_int_val (Int.repr z)) as (R & F).
  - rewrite E, <- abs_IZR. apply IZR_le. lia.
  - rewrite E in R. split; assumption.
Qed.
Lemma sq_pz : forall z, (Z.abs z <= 4194304)%Z -> pz 44 (Float32.mul (si z) (si z)).
Proof.
  intros z H. destruct (si_val z H) as (F & V).
  assert (S : R2 (si z) * R2 (si z) = 0 \/ 1 <= R2 (si z) * R2 (si z)).
  { rewrite V, <- mult_IZR. destruct (Z.eq_dec z 0) as [-> | N]; [ left; reflexivity | right; apply IZR_le; nia ]. }
  assert (U : R2 (si z) * R2 (si z) <= bpow radix2 44).
  { rewrite V, <- mult_IZR. change (bpow radix2 44) with (IZR 17592186044416). apply IZR_le. nia. }
  destruct (rnd_pz 44 _ ltac:(lia) S U) as (A & B). unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md ?x ?y] => pose proof (Binary.Bmult_correct p e g1 g2 nan md x y) as HB end.
  rewrite (no_overflow _ (pz_ovf 44 _ ltac:(lia) S U)) in HB. destruct HB as (W & G & _).
  split; [ rewrite G, F; reflexivity | rewrite W; exact (conj A B) ].
Qed.

Lemma pz_in : forall e f, pz e f -> sqrt_in f = true.
Proof.
  intros e f (F & H & _). destruct f as [s | s | s pl Hp | s m x Hb]; try discriminate F; [ reflexivity | ].
  cbn [sqrt_in]. destruct s.
  - exfalso. assert (N : R2 (Binary.B754_finite 24 128 true m x Hb) < 0) by (apply F2R_lt_0; reflexivity). lra.
  - cbn [negb andb]. apply Z.leb_le. destruct (Z_le_gt_dec (2 ^ 23) (Z.pos m)) as [L | L]; [ exact L | exfalso ].
    assert (P : 0 < R2 (Binary.B754_finite 24 128 false m x Hb)) by (apply F2R_gt_0; reflexivity).
    assert (D : (Zdigits radix2 (Z.pos m) <= 23)%Z) by (apply Zdigits_le_Zpower; change (Zpower radix2 23) with (2 ^ 23)%Z; rewrite Z.abs_eq by lia; lia).
    pose proof Hb as Hc. unfold SpecFloat.bounded in Hc. apply andb_prop in Hc as (Hc & _). unfold SpecFloat.canonical_mantissa in Hc.
    apply Zeq_bool_eq in Hc. rewrite Zpos_digits2_pos in Hc. unfold SpecFloat.fexp, SpecFloat.emin in Hc.
    assert (x = -149)%Z by lia. subst x.
    assert (R2 (Binary.B754_finite 24 128 false m (-149) Hb) < 1).
    { cbn [Binary.B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
      apply Rlt_le_trans with (bpow radix2 23 * bpow radix2 (-149)).
      - apply Rmult_lt_compat_r; [ apply bpow_gt_0 | ]. change (bpow radix2 23) with (IZR (2 ^ 23)). apply IZR_lt. lia.
      - rewrite <- bpow_plus. change 1 with (bpow radix2 0). apply bpow_le. lia. }
    lra.
Qed.

Definition sumsq (a b c : Z) : float32 :=
  Float32.add (Float32.add (Float32.mul (si a) (si a)) (Float32.mul (si b) (si b))) (Float32.mul (si c) (si c)).
Definition B22 (z : Z) : Prop := (Z.abs z <= 4194304)%Z.
Lemma sumsq_pz : forall a b c, B22 a -> B22 b -> B22 c -> pz 46 (sumsq a b c).
Proof.
  intros a b c A B C. pose proof (add_pz 44 _ _ ltac:(lia) (sq_pz a A) (sq_pz b B)) as S.
  apply (add_pz 45); [ lia | exact S | ]. destruct (sq_pz c C) as (F & H & U).
  split; [ exact F | split; [ exact H | eapply Rle_trans; [ exact U | apply bpow_le; lia ] ] ].
Qed.
Theorem sq_arg : forall a b c, B22 a -> B22 b -> B22 c -> sqrt_in (sumsq a b c) = true.
Proof. intros a b c A B C. exact (pz_in _ _ (sumsq_pz a b c A B C)). Qed.

(* the root of a number of at least one is at least one *)
Lemma sqrt_ge1 : forall f, F32 f = true -> 1 <= R2 f -> F32 (Float32.sqrt f) = true /\ 1 <= R2 (Float32.sqrt f).
Proof.
  intros f F H. unfold Float32.sqrt.
  match goal with |- context [Binary.Bsqrt ?p ?e ?g1 ?g2 ?nan ?md f] => pose proof (Binary.Bsqrt_correct p e g1 g2 nan md f) as (V & G & _) end.
  split.
  - rewrite G. destruct f as [s | s | s pl Hp | s m x Hb]; try discriminate F; [ reflexivity | ]. destruct s; [ | reflexivity ].
    exfalso. assert (N : R2 (Binary.B754_finite 24 128 true m x Hb) < 0) by (apply F2R_lt_0; reflexivity). lra.
  - rewrite V. apply (rnd_ge_int _ 1); [ lia | ]. rewrite <- sqrt_1 at 1. apply sqrt_le_1_alt. exact H.
Qed.

(* the two double constants of the code: 1.0 and 0.0001 *)
Definition done : Floats.float := Float.of_bits (Int64.repr 4607182418800017408).
Definition dtiny : Floats.float := Float.of_bits (Int64.repr 4547007122018943789).
Lemma done_val : Binary.B2R 53 1024 done = 1 /\ Binary.is_finite 53 1024 done = true.
Proof.
  split; [ | vm_compute; reflexivity ].
  unfold done. vm_compute (Float.of_bits _). unfold Binary.B2R, F2R. simpl. lra.
Qed.
Notation rnd53 := (round radix2 (SpecFloat.fexp 53 1024) (round_mode mode_NE)).
Lemma rnd53_01 : forall x, 0 <= x <= 1 -> 0 <= rnd53 x <= 1.
Proof.
  intros x (A & B).
  assert (V : Valid_exp (SpecFloat.fexp 53 1024)) by (apply (@FLT_exp_valid (-1074) 53); red; lia).
  split.
  - rewrite <- (round_0 radix2 (SpecFloat.fexp 53 1024) (round_mode mode_NE)). apply round_le; [ exact _ | exact _ | exact A ].
  - assert (E : rnd53 1 = 1).
    { apply round_generic; [ exact _ | ]. change 1 with (bpow radix2 0). apply generic_format_bpow. unfold SpecFloat.fexp, SpecFloat.emin. lia. }
    apply Rle_trans with (rnd53 1); [ | right; exact E ]. apply round_le; [ exact _ | exact _ | exact B ].
Qed.
Definition recip (f : float32) : float32 := Float.to_single (Float.div done (Float.of_single f)).
Lemma recip_fin : forall f, F32 f = true -> 1 <= R2 f -> F32 (recip f) = true.
Proof.
  intros f F H. destruct done_val as (D1 & D2).
  assert (W : Binary.B2R 53 1024 (Float.of_single f) = R2 f).
  { unfold Float.of_single. match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md f] =>
      exact (proj1 (Bconv_widen_exact p e p2 e2 g1 eq_refl g2 ltac:(lia) ltac:(lia) nan md f F)) end. }
  assert (I : 0 <= 1 / R2 f <= 1).
  { split; [ apply Rmult_le_pos; [ lra | left; apply Rinv_0_lt_compat; lra ] | ].
    apply (Rmult_le_reg_r (R2 f)); [ lra | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  apply rnd53_01 in I.
  assert (Q : 0 <= Binary.B2R 53 1024 (Float.div done (Float.of_single f)) <= 1 /\ Binary.is_finite 53 1024 (Float.div done (Float.of_single f)) = true).
  { unfold Float.div. match goal with |- context [Binary.Bdiv ?p ?e ?g1 ?g2 ?nan ?md ?x ?y] =>
      pose proof (Binary.Bdiv_correct p e g1 g2 nan md x y ltac:(rewrite W; lra)) as HB end.
    rewrite W, D1 in HB. rewrite Rlt_bool_true in HB.
    - destruct HB as (V & G & _). rewrite V. split; [ exact I | rewrite G; exact D2 ].
    - rewrite Rabs_pos_eq by apply I. apply Rle_lt_trans with 1; [ apply I | ]. change 1 with (bpow radix2 0). apply bpow_lt. lia. }
  destruct Q as (Q & Fq). unfold recip, Float.to_single. fold done.
  match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md ?x] => pose proof (Bconv_correct p e p2 e2 g1 g2 nan md x Fq) as HB end.
  rewrite no_overflow in HB; [ exact (proj1 (proj2 HB)) | ].
  rewrite Rabs_pos_eq by apply Q. apply Rle_trans with 1; [ apply Q | ]. change 1 with (bpow radix2 0). apply bpow_le. lia.
Qed.

Lemma zero_mul : forall g, F32 g = true -> Float32.cmp Ceq (Float32.mul (si 0) g) (Float32.of_bits (Int.repr 0)) = true.
Proof.
  intros g F. assert (E : si 0 = Binary.B754_zero 24 128 false) by (vm_compute; reflexivity). rewrite E.
  assert (E0 : Float32.of_bits (Int.repr 0) = Binary.B754_zero 24 128 false) by (vm_compute; reflexivity). rewrite E0.
  destruct g; try discriminate F; reflexivity.
Qed.

(* past the test, a normal with integer y 0 is stored with y = +-0 *)
Theorem ny_flat : forall a c, B22 a -> B22 c ->
  Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq a 0 c))) dtiny = false ->
  Float32.cmp Ceq (Float32.mul (si 0) (recip (Float32.sqrt (sumsq a 0 c)))) (Float32.of_bits (Int.repr 0)) = true.
Proof.
  intros a c A C H. destruct (sumsq_pz a 0 c A ltac:(unfold B22; cbn; lia) C) as (F & [Z | G] & _).
  - exfalso. destruct (sumsq a 0 c) as [s | s | s pl Hp | s m x Hb]; try discriminate F.
    + destruct s; vm_compute in H; discriminate H.
    + cbn [Binary.B2R] in Z; apply eq_0_F2R in Z; destruct s; discriminate Z.
  - destruct (sqrt_ge1 _ F G) as (F1 & G1). apply zero_mul. exact (recip_fin _ F1 G1).
Qed.
