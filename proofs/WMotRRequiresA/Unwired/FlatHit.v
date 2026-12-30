(* FlatHit.v -- find_floor's height on a horizontal triangle: the plane equation gives the vertices' own y, within 1 *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Relative.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat SurfFloat SurfNy WallProj.
From SM64.Proofs.WMotRRequiresA Require FloorList.
Local Open Scope R_scope.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
#[local] Transparent Float32.add Float32.mul Float32.div Float32.neg Float.cmp Float.compare Float32.sqrt.

(* originOffset as read_surface_data computes it *)
Definition orig (x y z : Z) (nx ny nz : float32) : float32 :=
  Float32.neg (Float32.add (Float32.add (Float32.mul nx (si x)) (Float32.mul ny (si y))) (Float32.mul nz (si z))).

Notation BIG := (IZR 1152921504606846976).
Lemma lt_big : forall x, Rabs x <= BIG -> Rlt_bool (Rabs x) (bpow radix2 128) = true.
Proof.
  intros x H. apply Rlt_bool_true. eapply Rle_lt_trans; [ exact H | ]. change BIG with (bpow radix2 60). apply bpow_lt. lia.
Qed.
Lemma neg_v : forall f, F32 (Float32.neg f) = F32 f /\ R2 (Float32.neg f) = - R2 f.
Proof. intros f. unfold Float32.neg. split; [ apply Binary.is_finite_Bopp | apply Binary.B2R_Bopp ]. Qed.
Lemma add_v : forall f g, F32 f = true -> F32 g = true -> Rabs (rnd (R2 f + R2 g)) <= BIG ->
  F32 (Float32.add f g) = true /\ R2 (Float32.add f g) = rnd (R2 f + R2 g).
Proof.
  intros f g Ff Fg B. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bplus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite (lt_big _ B) in HB. destruct HB as (V & F & _). exact (conj F V).
Qed.
Lemma mul_v : forall f g, F32 f = true -> F32 g = true -> Rabs (rnd (R2 f * R2 g)) <= BIG ->
  F32 (Float32.mul f g) = true /\ R2 (Float32.mul f g) = rnd (R2 f * R2 g).
Proof.
  intros f g Ff Fg B. unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite (lt_big _ B) in HB. destruct HB as (V & F & _). rewrite Ff, Fg in F. exact (conj F V).
Qed.
Lemma div_v : forall f g, F32 f = true -> R2 g <> 0 -> Rabs (rnd (R2 f / R2 g)) <= BIG ->
  F32 (Float32.div f g) = true /\ R2 (Float32.div f g) = rnd (R2 f / R2 g).
Proof.
  intros f g Ff Ng B. unfold Float32.div.
  match goal with |- context [Binary.Bdiv ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bdiv_correct p e g1 g2 nan md f g Ng) as HB end.
  rewrite (lt_big _ B) in HB. destruct HB as (V & F & _). rewrite Ff in F. exact (conj F V).
Qed.
Lemma zero_v : forall f, fb 0 f -> F32 f = true /\ R2 f = 0.
Proof.
  intros f (Ff & Bf). split; [ exact Ff | ]. pose proof (Rabs_pos (R2 f)) as P.
  destruct (Req_dec (R2 f) 0) as [E | E]; [ exact E | pose proof (Rabs_pos_lt _ E); lra ].
Qed.
Lemma mul_0 : forall a b, F32 a = true -> F32 b = true -> R2 a = 0 \/ R2 b = 0 -> F32 (Float32.mul a b) = true /\ R2 (Float32.mul a b) = 0.
Proof.
  intros a b Fa Fb E0. assert (E : rnd (R2 a * R2 b) = 0) by (destruct E0 as [-> | ->]; [ rewrite Rmult_0_l | rewrite Rmult_0_r ]; exact rnd_0).
  destruct (mul_v a b Fa Fb) as (A & B); [ rewrite E, Rabs_R0; lra | ]. rewrite E in B. exact (conj A B).
Qed.
Lemma rnd_R2 : forall f, rnd (R2 f) = R2 f.
Proof. intros f. apply round_generic; [ exact _ | apply Binary.generic_format_B2R ]. Qed.

Theorem flat_plane : forall X Z x y z nx ny nz, (Z.abs (Int.signed X) <= 32768)%Z -> (Z.abs (Int.signed Z) <= 32768)%Z ->
  (Z.abs x <= 32768)%Z -> (Z.abs y <= 20000)%Z -> (Z.abs z <= 32768)%Z -> fb 0 nx -> fb 0 nz -> F32 ny = true -> / 200 <= R2 ny <= 4194304 ->
  let h := FloorList.plane_h X Z nx ny nz (orig x y z nx ny nz) in F32 h = true /\ IZR y - 1 <= R2 h <= IZR y + 1.
Proof.
  intros X Z x y z nx ny nz HX HZ Hx Hy Hz Nx Nz Fn Bn. cbv zeta.
  pose proof (Int.repr_signed X) as EX. pose proof (Int.repr_signed Z) as EZ.
  assert (V : forall k, (Z.abs k <= 32768)%Z -> F32 (si k) = true /\ R2 (si k) = IZR k) by (intros k Hk; apply si_val; lia).
  destruct (zero_v _ Nx) as (Fx & Zx). destruct (zero_v _ Nz) as (Fz & Zz). destruct (V y ltac:(lia)) as (Fy & Vy).
  assert (HY : Rabs (IZR y) <= 20000) by (rewrite <- abs_IZR; apply IZR_le; exact Hy).
  set (p := R2 ny * IZR y). set (q := rnd p).
  assert (U : TB.uR <= / 1000000) by (unfold TB.uR; change (bpow radix2 (-24)) with (/ IZR 16777216); lra).
  assert (U0 : 0 <= TB.uR) by (unfold TB.uR; apply bpow_ge_0). pose proof eR_s as (E0 & E1).
  assert (Py : Rabs p <= R2 ny * 20000) by (unfold p; rewrite Rabs_mult, (Rabs_pos_eq (R2 ny)) by lra; apply Rmult_le_compat_l; lra).
  assert (Q : Rabs (q - p) <= R2 ny * (/ 50) + / 1000000).
  { eapply Rle_trans; [ exact (TB.rnd_rel p) | ]. pose proof (Rmult_le_compat _ _ _ _ U0 (Rabs_pos p) U Py). lra. }
  assert (Bq : Rabs q <= BIG) by (apply Rabs_le; apply Rabs_le_inv in Q, Py; lra).
  assert (Iq : rnd q = q).
  { destruct (mul_v ny (si y) Fn Fy) as (_ & W); [ rewrite Vy; exact Bq | ]. rewrite Vy in W. change (rnd (R2 ny * IZR y)) with q in W. rewrite <- W. exact (rnd_R2 _). }
  assert (RO : F32 (orig x y z nx ny nz) = true /\ R2 (orig x y z nx ny nz) = - q).
  { unfold orig. destruct (V x Hx) as (F1 & _). destruct (V z Hz) as (F3 & _).
    destruct (mul_0 _ _ Fx F1 (or_introl Zx)) as (G1 & W1). destruct (mul_0 _ _ Fz F3 (or_introl Zz)) as (G3 & W3).
    destruct (mul_v ny (si y) Fn Fy) as (G2 & W2); [ rewrite Vy; exact Bq | ]. rewrite Vy in W2. change (rnd (R2 ny * IZR y)) with q in W2.
    destruct (add_v _ _ G1 G2) as (G4 & W4); [ rewrite W1, W2, Rplus_0_l, Iq; exact Bq | ]. rewrite W1, W2, Rplus_0_l, Iq in W4.
    destruct (add_v _ _ G4 G3) as (G5 & W5); [ rewrite W4, W3, Rplus_0_r, Iq; exact Bq | ]. rewrite W4, W3, Rplus_0_r, Iq in W5.
    destruct (neg_v (Float32.add (Float32.add (Float32.mul nx (si x)) (Float32.mul ny (si y))) (Float32.mul nz (si z)))) as (A & B). rewrite A, B, W5. auto. }
  destruct RO as (Fo & Vo). generalize dependent (orig x y z nx ny nz). intros o Fo Vo.
  replace (FloorList.plane_h X Z nx ny nz o) with (FloorList.plane_h (Int.repr (Int.signed X)) (Int.repr (Int.signed Z)) nx ny nz o) by (rewrite EX, EZ; reflexivity).
  unfold FloorList.plane_h.
  change (Float32.of_int (Int.repr (Int.signed X))) with (si (Int.signed X)). change (Float32.of_int (Int.repr (Int.signed Z))) with (si (Int.signed Z)).
  destruct (V _ HX) as (F1 & _). destruct (V _ HZ) as (F3 & _).
  destruct (mul_0 _ _ F1 Fx (or_intror Zx)) as (G1 & W1). destruct (mul_0 _ _ Fz F3 (or_introl Zz)) as (G3 & W3).
  destruct (add_v _ _ G1 G3) as (G4 & W4); [ rewrite W1, W3, Rplus_0_l, rnd_0, Rabs_R0; lra | ]. rewrite W1, W3, Rplus_0_l, rnd_0 in W4.
  assert (Inq : rnd (- q) = - q) by (rewrite <- Vo; exact (rnd_R2 _)).
  destruct (add_v _ _ G4 Fo) as (G5 & W5); [ rewrite W4, Vo, Rplus_0_l, Inq, Rabs_Ropp; exact Bq | ]. rewrite W4, Vo, Rplus_0_l, Inq in W5.
  match goal with |- context [Float32.neg ?a] => destruct (neg_v a) as (G6 & W6) end. rewrite W5, Ropp_involutive in W6. rewrite G5 in G6.
  assert (Dq : Rabs (q / R2 ny - IZR y) <= / 10).
  { replace (q / R2 ny - IZR y) with ((q - p) * / R2 ny) by (unfold p; field; lra). rewrite Rabs_mult, (Rabs_pos_eq (/ R2 ny)) by (left; apply Rinv_0_lt_compat; lra).
    assert (I2 : 0 < / R2 ny <= 200) by (split; [ apply Rinv_0_lt_compat; lra | rewrite <- (Rinv_inv 200); apply Rinv_le_contravar; lra ]).
    eapply Rle_trans; [ apply Rmult_le_compat_r; [ lra | exact Q ] | ]. replace ((R2 ny * / 50 + / 1000000) * / R2 ny) with (/ 50 + / 1000000 * / R2 ny) by (field; lra). lra. }
  assert (R : Rabs (rnd (q / R2 ny) - q / R2 ny) <= / 10).
  { eapply Rle_trans; [ exact (TB.rnd_rel _) | ]. assert (B : Rabs (q / R2 ny) <= 20001) by (apply Rabs_le; apply Rabs_le_inv in Dq, HY; lra).
    pose proof (Rmult_le_compat _ _ _ _ U0 (Rabs_pos _) U B). lra. }
  apply Rabs_le_inv in Dq, R, HY.
  destruct (div_v _ ny G6 ltac:(lra)) as (G7 & W7); [ rewrite W6; apply Rabs_le; lra | ]. rewrite W6 in W7. rewrite W7. split; [ exact G7 | lra ].
Qed.

(* the normal read_surface_data stores for a horizontal triangle: the projected area b is all of it *)
Lemma recip_ok : forall a b c, B22 a -> B22 b -> B22 c -> Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq a b c))) dtiny = false ->
  F32 (recip (Float32.sqrt (sumsq a b c))) = true /\ 0 <= R2 (recip (Float32.sqrt (sumsq a b c))) <= 1.
Proof.
  intros a b c A B C H. destruct (sumsq_pz a b c A B C) as (F & [Z | G] & U).
  { exfalso. destruct (sumsq a b c) as [s | s | s pl Hp | s m x Hb]; try discriminate F.
    + destruct s; vm_compute in H; discriminate H.
    + cbn [Binary.B2R] in Z; apply eq_0_F2R in Z; destruct s; discriminate Z. }
  destruct (sqrt_ge1 _ F G) as (F1 & G1).
  assert (Vs : R2 (Float32.sqrt (sumsq a b c)) = rnd (sqrt (R2 (sumsq a b c)))).
  { unfold Float32.sqrt. match goal with |- context [Binary.Bsqrt ?p ?e ?g1 ?g2 ?nan ?md ?f] => exact (proj1 (Binary.Bsqrt_correct p e g1 g2 nan md f)) end. }
  assert (S24 : sqrt (R2 (sumsq a b c)) <= bpow radix2 23).
  { rewrite <- (sqrt_Rsqr (bpow radix2 23)) by apply bpow_ge_0. apply sqrt_le_1_alt. unfold Rsqr. rewrite <- bpow_plus. exact U. }
  assert (U1 : R2 (Float32.sqrt (sumsq a b c)) <= bpow radix2 24).
  { rewrite Vs. apply Rle_trans with (rnd (bpow radix2 23)); [ apply rnd_mono; exact S24 | rewrite rnd_bp by lia; apply bpow_le; lia ]. }
  destruct (recip_v _ F1 (conj G1 U1)) as (Fg & Rg & _). exact (conj Fg Rg).
Qed.
Lemma flat_nrm : forall b, B22 b -> Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq 0 b 0))) dtiny = false ->
  fb 0 (nrm 0 b 0 0) /\ F32 (nrm 0 b 0 b) = true /\ Rabs (R2 (nrm 0 b 0 b)) <= 4194304.
Proof.
  intros b B H. assert (B0 : B22 0) by (unfold B22; lia). destruct (recip_ok 0 b 0 B0 B B0 H) as (Fg & Rg). unfold nrm. set (g := recip _) in *.
  destruct (si_val 0 B0) as (F0 & V0). destruct (si_val b B) as (Fb & Vb). split.
  - destruct (mul_0 (si 0) g F0 Fg (or_introl V0)) as (A & E). split; [ exact A | rewrite E, Rabs_R0; lra ].
  - assert (HB : Rabs (IZR b) <= 4194304) by (rewrite <- abs_IZR; apply IZR_le; exact B).
    assert (HP : Rabs (IZR b * R2 g) <= 4194304).
    { rewrite Rabs_mult, (Rabs_pos_eq (R2 g)) by lra. replace 4194304 with (4194304 * 1) by ring. apply Rmult_le_compat; try apply Rabs_pos; lra. }
    assert (R : Rabs (rnd (IZR b * R2 g)) <= 4194304).
    { apply Rabs_le_inv in HP. apply Rabs_le. pose proof (rnd_ge_int (IZR b * R2 g) (-4194304) ltac:(lia) ltac:(lra)). pose proof (rnd_le_int (IZR b * R2 g) 4194304 ltac:(lia) ltac:(lra)). lra. }
    destruct (mul_v (si b) g Fb Fg) as (A & E); [ rewrite Vb; lra | ]. rewrite E, Vb. exact (conj A R).
Qed.
Lemma k01_lo : / 200 <= D2 k01.
Proof. unfold k01. vm_compute (Float.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
(* a loaded horizontal triangle on a floor list (normal.y > 0.01, SurfWhich.cls) gives its own y, within 1 *)
Theorem flat_hit : forall X Z x y z b, (Z.abs (Int.signed X) <= 32768)%Z -> (Z.abs (Int.signed Z) <= 32768)%Z ->
  (Z.abs x <= 32768)%Z -> (Z.abs y <= 20000)%Z -> (Z.abs z <= 32768)%Z -> B22 b ->
  Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq 0 b 0))) dtiny = false -> Float.cmp Cgt (Float.of_single (nrm 0 b 0 b)) k01 = true ->
  let nx := nrm 0 b 0 0 in let ny := nrm 0 b 0 b in let h := FloorList.plane_h X Z nx ny nx (orig x y z nx ny nx) in
  F32 h = true /\ IZR y - 1 <= R2 h <= IZR y + 1.
Proof.
  intros X Z x y z b HX HZ Hx Hy Hz B H C. cbv zeta. destruct (flat_nrm b B H) as (N0 & Fn & Un).
  apply flat_plane; try assumption. pose proof k01_lo as K. destruct k01_v as (Fk & _). destruct (sgl _ Fn) as (V & G).
  unfold Float.cmp, Float.compare in C. rewrite Binary.Bcompare_correct in C by assumption. rewrite V in C.
  destruct (Rcompare_spec (R2 (nrm 0 b 0 b)) (D2 k01)) as [L | L | L]; try discriminate C. apply Rabs_le_inv in Un. lra.
Qed.
