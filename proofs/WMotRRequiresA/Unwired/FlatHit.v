(* FlatHit.v -- find_floor's height on a horizontal triangle: the plane equation gives the vertices' own y, within 1 *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Relative.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat SurfFloat SurfNy WallProj.
From SM64.Proofs.WMotRRequiresA Require FloorList.
From SM64.Proofs.WMotRRequiresA Require SurfFull.
From Coq Require Import List.
Local Open Scope R_scope.
Local Transparent Float32.cmp.
Notation orig := SurfFull.orig.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
#[local] Transparent Float32.add Float32.mul Float32.div Float32.neg Float.cmp Float.compare Float32.sqrt Float.div Float.to_single Float.of_single.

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
  let h := FloorList.plane_h X Z nx ny nz (orig x y z nx ny nz) in F32 h = true /\ IZR y - 1 <= R2 h <= IZR y + 1 /\ R2 h = rnd (rnd (R2 ny * IZR y) / R2 ny).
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
  { unfold SurfFull.orig. destruct (V x Hx) as (F1 & _). destruct (V z Hz) as (F3 & _).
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
  destruct (div_v _ ny G6 ltac:(lra)) as (G7 & W7); [ rewrite W6; apply Rabs_le; lra | ]. rewrite W6 in W7. rewrite W7. split; [ exact G7 | split; [ lra | reflexivity ] ].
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
  F32 h = true /\ IZR y - 1 <= R2 h <= IZR y + 1 /\ R2 h = rnd (rnd (R2 ny * IZR y) / R2 ny).
Proof.
  intros X Z x y z b HX HZ Hx Hy Hz B H C. cbv zeta. destruct (flat_nrm b B H) as (N0 & Fn & Un).
  apply flat_plane; try assumption. pose proof k01_lo as K. destruct k01_v as (Fk & _). destruct (sgl _ Fn) as (V & G).
  unfold Float.cmp, Float.compare in C. rewrite Binary.Bcompare_correct in C by assumption. rewrite V in C.
  destruct (Rcompare_spec (R2 (nrm 0 b 0 b)) (D2 k01)) as [L | L | L]; try discriminate C. apply Rabs_le_inv in Un. lra.
Qed.

(* the normal's y takes few values, and with each the height is the vertices' y exactly *)
Notation u := TB.uR.
Lemma u_v : u = / 16777216. Proof. reflexivity. Qed.
Lemma eR_u : TB.eR <= / 1000000000000000000.
Proof. unfold TB.eR. apply Rle_trans with (bpow radix2 (-60)); [ apply bpow_le; lia | ]. change (bpow radix2 (-60)) with (/ IZR 1152921504606846976). apply Rinv_le_contravar; lra. Qed.
Lemma sq_b : forall b, B22 b -> (1 <= b)%Z -> Rabs (R2 (sumsq 0 b 0) - IZR b * IZR b) <= 11 / 10 * u * (IZR b * IZR b) /\ F32 (sumsq 0 b 0) = true.
Proof.
  intros b B P. assert (B0 : B22 0) by (unfold B22; lia). destruct (sq_int b B) as (Vb & Fb). destruct (sumsq_pz 0 b 0 B0 B B0) as (F & _ & _). split; [ | exact F ].
  assert (E0 : Float32.mul (si 0) (si 0) = Binary.B754_zero 24 128 false) by (vm_compute; reflexivity).
  assert (Bd : 1 <= IZR b <= 4194304) by (unfold B22 in B; split; apply IZR_le; lia).
  assert (Q : 1 <= IZR b * IZR b <= 4194304 * 4194304) by (split; [ replace 1 with (1 * 1) by ring | ]; apply Rmult_le_compat; lra).
  pose proof (TB.rnd_rel (IZR b * IZR b)) as R. rewrite (Rabs_pos_eq (IZR b * IZR b)) in R by lra. rewrite u_v in *. pose proof eR_u as E.
  set (w := Float32.mul (si b) (si b)) in *.
  assert (W : Rabs (R2 w) <= BIG) by (rewrite Vb; apply Rabs_le_inv in R; apply Rabs_le; lra).
  destruct (add_v (Binary.B754_zero 24 128 false) w eq_refl Fb) as (F1 & V1); [ cbn [Binary.B2R]; rewrite Rplus_0_l, rnd_R2; exact W | ].
  cbn [Binary.B2R] in V1. rewrite Rplus_0_l, rnd_R2 in V1.
  destruct (add_v _ (Binary.B754_zero 24 128 false) F1 eq_refl) as (F2 & V2); [ rewrite V1; cbn [Binary.B2R]; rewrite Rplus_0_r, rnd_R2; exact W | ].
  rewrite V1 in V2. cbn [Binary.B2R] in V2. rewrite Rplus_0_r, rnd_R2 in V2.
  unfold sumsq. rewrite E0. fold w. rewrite V2, Vb. lra.
Qed.
Lemma sqrt_near : forall b S, 1 <= b -> Rabs (S - b * b) <= 11 / 10 * u * (b * b) -> Rabs (sqrt S - b) <= 6 / 10 * u * b.
Proof.
  intros b S Hb H. rewrite u_v in *. set (e := 6 / 10 * / 16777216) in *. assert (He : e = 6 / 10 * / 16777216) by reflexivity. clearbody e.
  assert (Q : 1 <= b * b) by nra. apply Rabs_le_inv in H.
  assert (L : (b * (1 - e)) * (b * (1 - e)) <= S) by (replace (b * (1 - e) * (b * (1 - e))) with (b * b * (1 - 2 * e + e * e)) by ring; nra).
  assert (U : S <= (b * (1 + e)) * (b * (1 + e))) by (replace (b * (1 + e) * (b * (1 + e))) with (b * b * (1 + 2 * e + e * e)) by ring; nra).
  assert (P1 : 0 <= b * (1 - e)) by nra. assert (P2 : 0 <= b * (1 + e)) by nra.
  apply sqrt_le_1_alt in L, U. rewrite sqrt_square in L by exact P1. rewrite sqrt_square in U by exact P2. apply Rabs_le. lra.
Qed.
Lemma rel53b : forall x, bpow radix2 (-100) <= x -> Rabs (rnd53 x - x) <= / 100 * u * x.
Proof.
  intros x H. pose proof (bpow_gt_0 radix2 (-100)) as P0.
  assert (R : Rabs (rnd53 x - x) <= / 2 * bpow radix2 (- 53 + 1) * Rabs x).
  { apply (@relative_error_N_FLT radix2 (-1074) 53 ltac:(reflexivity) (fun z => negb (Z.even z))). rewrite Rabs_pos_eq by lra.
    eapply Rle_trans; [ | exact H ]. apply bpow_le. lia. }
  rewrite (Rabs_pos_eq x) in R by lra. eapply Rle_trans; [ exact R | ]. apply Rmult_le_compat_r; [ lra | ].
  apply Rle_trans with (/ 2 * bpow radix2 (-32)); [ apply Rmult_le_compat_l; [ lra | apply bpow_le; lia ] | ]. rewrite u_v. change (bpow radix2 (-32)) with (/ IZR 4294967296). lra.
Qed.
Lemma recip_e : forall f, F32 f = true -> 1 <= R2 f <= bpow radix2 24 -> R2 (recip f) = rnd (rnd53 (1 / R2 f)).
Proof.
  intros f F (H & HU). destruct done_val as (D1 & D2'). destruct (sgl f F) as (W & _).
  assert (I : 0 <= 1 / R2 f <= 1).
  { split; [ apply Rmult_le_pos; [ lra | left; apply Rinv_0_lt_compat; lra ] | ].
    apply (Rmult_le_reg_r (R2 f)); [ lra | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  pose proof (rnd53_01 _ I) as I'.
  assert (Q : D2 (Float.div done (Float.of_single f)) = rnd53 (1 / R2 f) /\ FD (Float.div done (Float.of_single f)) = true).
  { unfold Float.div. match goal with |- context [Binary.Bdiv ?p ?e ?g1 ?g2 ?nan ?md ?x ?y] =>
      pose proof (Binary.Bdiv_correct p e g1 g2 nan md x y ltac:(rewrite W; lra)) as HB end.
    rewrite W, D1 in HB. rewrite Rlt_bool_true in HB.
    - destruct HB as (V & G & _). rewrite V. split; [ reflexivity | rewrite G; exact D2' ].
    - rewrite Rabs_pos_eq by apply I'. apply Rle_lt_trans with 1; [ apply I' | ]. change 1 with (bpow radix2 0). apply bpow_lt. lia. }
  destruct Q as (Q & Fq). unfold recip, Float.to_single. fold done.
  match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md ?x] => pose proof (Bconv_correct p e p2 e2 g1 g2 nan md x Fq) as HB end.
  rewrite no_overflow in HB.
  2: { rewrite Q, Rabs_pos_eq by apply I'. apply Rle_trans with 1; [ apply I' | ]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
  destruct HB as (V & _ & _). rewrite V, Q. reflexivity.
Qed.
Definition cf (k : Z) : float32 := Float32.of_bits (Int.repr k).
Lemma cf_v : R2 (cf 1065353213) = 1 - 3 * u /\ R2 (cf 1065353218) = 1 + 4 * u.
Proof.
  assert (E : forall f m e, Binary.B2FF 24 128 f = Binary.F754_finite false m e -> R2 f = IZR (Z.pos m) * bpow radix2 e).
  { intros f m e H. rewrite <- Binary.FF2R_B2FF, H. reflexivity. }
  rewrite (E (cf 1065353213) 16777213%positive (-24)%Z) by (vm_compute; reflexivity). rewrite (E (cf 1065353218) 8388610%positive (-23)%Z) by (vm_compute; reflexivity).
  rewrite u_v. change (bpow radix2 (-24)) with (/ IZR 16777216). change (bpow radix2 (-23)) with (/ IZR 8388608). split; lra.
Qed.
Lemma ny_near : forall b, B22 b -> (1 <= b)%Z -> 1 - 3 * u <= R2 (nrm 0 b 0 b) <= 1 + 4 * u.
Proof.
  intros b B P. destruct (sq_b b B P) as (S & F). assert (Bd : 1 <= IZR b <= 4194304) by (unfold B22 in B; split; apply IZR_le; lia).
  set (s := R2 (sumsq 0 b 0)) in *. pose proof (sqrt_near (IZR b) s ltac:(lra) S) as T.
  assert (S1 : 1 <= s). { assert (B0 : B22 0) by (unfold B22; lia). destruct (sumsq_pz 0 b 0 B0 B B0) as (_ & [Z | G] & _); [ | exact G ].
    exfalso. unfold s in S. rewrite Z in S. rewrite u_v in S. apply Rabs_le_inv in S. assert (1 <= IZR b * IZR b) by nra. lra. }
  destruct (sqrt_ge1 _ F S1) as (F1 & G1). set (f := Float32.sqrt (sumsq 0 b 0)) in *.
  assert (Vs : R2 f = rnd (sqrt s)).
  { unfold f, Float32.sqrt. match goal with |- context [Binary.Bsqrt ?p ?e ?g1 ?g2 ?nan ?md ?f] => exact (proj1 (Binary.Bsqrt_correct p e g1 g2 nan md f)) end. }
  pose proof (TB.rnd_rel (sqrt s)) as R1. rewrite <- Vs in R1. rewrite (Rabs_pos_eq (sqrt s)) in R1 by apply sqrt_pos. pose proof eR_u as E.
  assert (R2f : Rabs (R2 f - IZR b) <= 17 / 10 * u * IZR b).
  { rewrite u_v in *. apply Rabs_le_inv in R1, T. apply Rabs_le. lra. }
  assert (Fb : R2 f <= bpow radix2 24) by (change (bpow radix2 24) with 16777216; rewrite u_v in R2f; apply Rabs_le_inv in R2f; lra).
  pose proof (recip_e f F1 (conj G1 Fb)) as Vg. destruct (recip_v f F1 (conj G1 Fb)) as (Fg & Rg & _).
  set (r := R2 f) in *. set (g := recip f) in *.
  assert (Ir : / 16777216 <= 1 / r) by (unfold Rdiv; rewrite Rmult_1_l; apply Rinv_le_contravar; [ lra | exact Fb ]).
  assert (Ir2 : 1 / r * r = 1) by (field; lra).
  pose proof (rel53b (1 / r) ltac:(eapply Rle_trans; [ | exact Ir ]; change (/ 16777216) with (bpow radix2 (-24)); apply bpow_le; lia)) as R53.
  pose proof (TB.rnd_rel (rnd53 (1 / r))) as R3. rewrite <- Vg in R3. set (d := rnd53 (1 / r)) in *. clearbody d.
  assert (Gr : Rabs (R2 g - 1 / r) <= 102 / 100 * u * (1 / r)).
  { set (q := 1 / r) in *. clearbody q. assert (D0 : 0 <= d) by (rewrite u_v in R53; apply Rabs_le_inv in R53; lra). rewrite (Rabs_pos_eq d D0) in R3. rewrite u_v in *. apply Rabs_le_inv in R53, R3. apply Rabs_le. lra. }
  assert (Gr1 : Rabs (R2 g * r - 1) <= 102 / 100 * u).
  { replace (R2 g * r - 1) with ((R2 g - 1 / r) * r) by (field; lra). rewrite Rabs_mult, (Rabs_pos_eq r) by lra.
    eapply Rle_trans; [ apply Rmult_le_compat_r; [ lra | exact Gr ] | ]. right. rewrite Rmult_assoc, Ir2. ring. }
  assert (Pb : Rabs (IZR b * R2 g - 1) <= 28 / 10 * u).
  { set (p := IZR b * R2 g). assert (P0 : 0 <= p) by (unfold p; apply Rmult_le_pos; lra).
    assert (K : Rabs (R2 g * (r - IZR b)) <= 17 / 10 * u * p).
    { rewrite Rabs_mult, (Rabs_pos_eq (R2 g)) by lra. eapply Rle_trans; [ apply Rmult_le_compat_l; [ lra | exact R2f ] | ]. right. unfold p. ring. }
    replace (R2 g * (r - IZR b)) with (R2 g * r - p) in K by (unfold p; ring). clearbody p. set (gr := R2 g * r) in *. clearbody gr. clear - K Gr1 P0.
    rewrite u_v in *. apply Rabs_le_inv in K, Gr1. apply Rabs_le. lra. }
  destruct (si_val b B) as (Fsb & Vsb). destruct cf_v as (C1 & C2).
  assert (RR : 1 - 3 * u <= rnd (IZR b * R2 g) <= 1 + 4 * u).
  { rewrite <- C1, <- C2. rewrite <- (rnd_R2 (cf 1065353213)), <- (rnd_R2 (cf 1065353218)). rewrite u_v in *. apply Rabs_le_inv in Pb. split; apply rnd_mono; [ rewrite C1 | rewrite C2 ]; lra. }
  unfold nrm. fold f. fold g. destruct (mul_v (si b) g Fsb Fg) as (_ & V); [ rewrite Vsb; rewrite u_v in RR; apply Rabs_le; lra | ].
  rewrite V, Vsb. exact RR.
Qed.
(* a binary32 value in [2^e0, ..) is a whole multiple of 2^(e0 - 23) *)
Lemma grid : forall f e0, (-100 <= e0)%Z -> bpow radix2 e0 <= R2 f -> exists n : Z, R2 f * bpow radix2 (23 - e0) = IZR n.
Proof.
  intros f e0 He H. pose proof (Binary.generic_format_B2R 24 128 f) as GF. unfold generic_format in GF.
  assert (P0 : 0 < bpow radix2 e0) by apply bpow_gt_0.
  assert (C : (e0 - 23 <= cexp radix2 (SpecFloat.fexp 24 128) (R2 f))%Z).
  { unfold cexp, SpecFloat.fexp, SpecFloat.emin. pose proof (mag_ge_bpow radix2 (R2 f) (e0 + 1)) as M. replace (e0 + 1 - 1)%Z with e0 in M by lia.
    rewrite Rabs_pos_eq in M by lra. specialize (M H). lia. }
  set (k := cexp radix2 (SpecFloat.fexp 24 128) (R2 f)) in *. set (mt := Ztrunc (scaled_mantissa radix2 (SpecFloat.fexp 24 128) (R2 f))) in *.
  exists (mt * Zpower radix2 (k + (23 - e0)))%Z. rewrite GF at 1. unfold F2R. cbn [Fnum Fexp]. rewrite mult_IZR, IZR_Zpower by lia. rewrite Rmult_assoc, <- bpow_plus. reflexivity.
Qed.
Definition ny_vals : list float32 := map cf (1065353213 :: 1065353214 :: 1065353215 :: 1065353216 :: 1065353217 :: 1065353218 :: nil)%Z.
Lemma cf_e : forall k m e, Binary.B2FF 24 128 (cf k) = Binary.F754_finite false m e -> R2 (cf k) = IZR (Z.pos m) * bpow radix2 e.
Proof. intros k m e H. rewrite <- Binary.FF2R_B2FF, H. reflexivity. Qed.
Lemma ny_enum : forall f, F32 f = true -> 1 - 3 * u <= R2 f <= 1 + 4 * u -> In f ny_vals.
Proof.
  intros f F H. rewrite u_v in H.
  assert (EQ : forall k m e, Binary.B2FF 24 128 (cf k) = Binary.F754_finite false m e -> R2 f = IZR (Z.pos m) * bpow radix2 e -> f = cf k).
  { intros k m e K V. apply Binary.B2R_inj.
    - destruct f as [| | | s m1 e1 Hb]; try discriminate F; [ cbn [Binary.B2R] in H; lra | reflexivity ].
    - destruct (cf k); try discriminate K. reflexivity.
    - rewrite (cf_e _ _ _ K). exact V. }
  assert (B24 : bpow radix2 24 = 16777216) by reflexivity. assert (B23 : bpow radix2 23 = 8388608) by reflexivity.
  assert (M24 : bpow radix2 (-24) = / 16777216) by reflexivity. assert (M23 : bpow radix2 (-23) = / 8388608) by reflexivity.
  unfold ny_vals. cbn [map In]. destruct (Rlt_le_dec (R2 f) 1) as [L | L].
  - destruct (grid f (-1) ltac:(lia)) as (n & Hn); [ change (bpow radix2 (-1)) with (/ 2); lra | ]. change (23 - -1)%Z with 24%Z in Hn. rewrite B24 in Hn.
    assert (N1 : (16777213 <= n)%Z) by (apply le_IZR; lra). assert (N2 : (n < 16777216)%Z) by (apply lt_IZR; lra).
    assert (E : n = 16777213%Z \/ n = 16777214%Z \/ n = 16777215%Z) by lia. destruct E as [-> | [-> | ->]].
    + left. symmetry. apply (EQ _ 16777213%positive (-24)%Z); [ vm_compute; reflexivity | rewrite M24; lra ].
    + right. left. symmetry. apply (EQ _ 16777214%positive (-24)%Z); [ vm_compute; reflexivity | rewrite M24; lra ].
    + right. right. left. symmetry. apply (EQ _ 16777215%positive (-24)%Z); [ vm_compute; reflexivity | rewrite M24; lra ].
  - destruct (grid f 0 ltac:(lia) L) as (n & Hn). change (23 - 0)%Z with 23%Z in Hn. rewrite B23 in Hn.
    assert (N1 : (8388608 <= n)%Z) by (apply le_IZR; lra). assert (N2 : (n <= 8388610)%Z) by (apply le_IZR; lra).
    assert (E : n = 8388608%Z \/ n = 8388609%Z \/ n = 8388610%Z) by lia. do 3 right. destruct E as [-> | [-> | ->]].
    + left. symmetry. apply (EQ _ 8388608%positive (-23)%Z); [ vm_compute; reflexivity | rewrite M23; lra ].
    + right. left. symmetry. apply (EQ _ 8388609%positive (-23)%Z); [ vm_compute; reflexivity | rewrite M23; lra ].
    + right. right. left. symmetry. apply (EQ _ 8388610%positive (-23)%Z); [ vm_compute; reflexivity | rewrite M23; lra ].
Qed.
(* so the height is exact, for the few y a loaded lid's or box's floor can have: the caller's check by vm *)
Definition ex_y (y : Z) (ny : float32) : bool :=
  let h := Float32.div (Float32.neg (Float32.neg (Float32.mul ny (si y)))) ny in Float32.cmp Ceq h (si y).
Definition ex_ok (y : Z) : bool := forallb (ex_y y) ny_vals.
Lemma ex_v : forall y ny, (Z.abs y <= 20000)%Z -> In ny ny_vals -> ex_ok y = true -> rnd (rnd (R2 ny * IZR y) / R2 ny) = IZR y.
Proof.
  intros y ny Hy I E. pose proof (proj1 (forallb_forall _ _) E ny I) as Q. unfold ex_y in Q. cbv zeta in Q. clear E.
  assert (N : F32 ny = true /\ 1 / 2 <= R2 ny <= 2).
  { assert (M24 : bpow radix2 (-24) = / 16777216) by reflexivity. assert (M23 : bpow radix2 (-23) = / 8388608) by reflexivity.
    destruct cf_v as (C1 & C2). rewrite u_v in C1, C2. unfold ny_vals in I. cbn [map In] in I.
    destruct I as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; (split; [ vm_compute; reflexivity | ]).
    - rewrite C1. lra.
    - rewrite (cf_e _ 16777214%positive (-24)%Z), M24 by (vm_compute; reflexivity). lra.
    - rewrite (cf_e _ 16777215%positive (-24)%Z), M24 by (vm_compute; reflexivity). lra.
    - rewrite (cf_e _ 8388608%positive (-23)%Z), M23 by (vm_compute; reflexivity). lra.
    - rewrite (cf_e _ 8388609%positive (-23)%Z), M23 by (vm_compute; reflexivity). lra.
    - rewrite C2. lra. }
  destruct N as (Fn & Bn). destruct (si_val y ltac:(lia)) as (Fy & Vy).
  assert (HY : Rabs (IZR y) <= 20000) by (rewrite <- abs_IZR; apply IZR_le; exact Hy).
  assert (Bq : Rabs (rnd (R2 ny * IZR y)) <= 50000).
  { assert (P : Rabs (R2 ny * IZR y) <= 40000) by (rewrite Rabs_mult, (Rabs_pos_eq (R2 ny)) by lra; replace 40000 with (2 * 20000) by ring; apply Rmult_le_compat; try apply Rabs_pos; lra).
    pose proof (TB.rnd_rel (R2 ny * IZR y)) as R. rewrite u_v in R. pose proof eR_u. apply Rabs_le_inv in R, P. apply Rabs_le.
    set (p := R2 ny * IZR y) in *. assert (Rabs p <= 40000) by (apply Rabs_le; lra). lra. }
  destruct (mul_v ny (si y) Fn Fy) as (G1 & W1); [ rewrite Vy; lra | ]. rewrite Vy in W1.
  destruct (neg_v (Float32.mul ny (si y))) as (G2 & W2). destruct (neg_v (Float32.neg (Float32.mul ny (si y)))) as (G3 & W3). rewrite G2, G1 in G3. rewrite W2, W1, Ropp_involutive in W3.
  assert (Bd : Rabs (rnd (rnd (R2 ny * IZR y) / R2 ny)) <= BIG).
  { set (q := rnd (R2 ny * IZR y)) in *. assert (P : Rabs (q / R2 ny) <= 100000).
    { unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ R2 ny)) by (left; apply Rinv_0_lt_compat; lra). replace 100000 with (50000 * 2) by ring.
      apply Rmult_le_compat; [ apply Rabs_pos | left; apply Rinv_0_lt_compat; lra | exact Bq | ]. rewrite <- (Rinv_inv 2). apply Rinv_le_contravar; lra. }
    pose proof (TB.rnd_rel (q / R2 ny)) as R. rewrite u_v in R. pose proof eR_u. set (p := q / R2 ny) in *. apply Rabs_le_inv in R. pose proof P as P'. apply Rabs_le_inv in P. apply Rabs_le. lra. }
  destruct (div_v _ ny G3 ltac:(lra)) as (G4 & W4); [ rewrite W3; exact Bd | ]. rewrite W3 in W4.
  unfold Float32.cmp, Float32.compare in Q. rewrite Binary.Bcompare_correct in Q by assumption. rewrite W4, Vy in Q.
  destruct (Rcompare_spec (rnd (rnd (R2 ny * IZR y) / R2 ny)) (IZR y)) as [L | L | L]; try discriminate Q. exact L.
Qed.
Lemma pos_b : forall b, B22 b -> Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq 0 b 0))) dtiny = false -> Float.cmp Cgt (Float.of_single (nrm 0 b 0 b)) k01 = true -> (1 <= b)%Z.
Proof.
  intros b B H C. destruct (Z_le_gt_dec 1 b) as [L | L]; [ exact L | exfalso ]. assert (B0 : B22 0) by (unfold B22; lia).
  destruct (recip_ok 0 b 0 B0 B B0 H) as (Fg & Rg). destruct (flat_nrm b B H) as (_ & Fn & _). destruct (sgl _ Fn) as (V & G). destruct k01_v as (Fk & K1 & _).
  unfold Float.cmp, Float.compare in C. rewrite Binary.Bcompare_correct in C by assumption. rewrite V in C.
  destruct (Rcompare_spec (R2 (nrm 0 b 0 b)) (D2 k01)) as [M | M | M]; try discriminate C.
  destruct (si_val b B) as (Fb & Vb). assert (P : IZR b * R2 (recip (Float32.sqrt (sumsq 0 b 0))) <= 0) by (assert (IZR b <= 0) by (apply IZR_le; lia); nra).
  assert (HB : -4194304 <= IZR b) by (unfold B22 in B; apply IZR_le; lia).
  pose proof (rnd_le_int _ 0 ltac:(lia) P) as R0. unfold nrm in M. destruct (mul_v (si b) _ Fb Fg) as (_ & E).
  { rewrite Vb. pose proof (rnd_ge_int (IZR b * R2 (recip (Float32.sqrt (sumsq 0 b 0)))) (-4194304) ltac:(lia) ltac:(nra)) as R1. apply Rabs_le. lra. }
  rewrite E, Vb in M. lra.
Qed.
Theorem flat_exact : forall X Z x y z b, (Z.abs (Int.signed X) <= 32768)%Z -> (Z.abs (Int.signed Z) <= 32768)%Z ->
  (Z.abs x <= 32768)%Z -> (Z.abs y <= 20000)%Z -> (Z.abs z <= 32768)%Z -> B22 b -> ex_ok y = true ->
  Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq 0 b 0))) dtiny = false -> Float.cmp Cgt (Float.of_single (nrm 0 b 0 b)) k01 = true ->
  let nx := nrm 0 b 0 0 in let ny := nrm 0 b 0 b in let h := FloorList.plane_h X Z nx ny nx (orig x y z nx ny nx) in F32 h = true /\ R2 h = IZR y.
Proof.
  intros X Z x y z b HX HZ Hx Hy Hz B Ex H C. cbv zeta. destruct (flat_hit X Z x y z b HX HZ Hx Hy Hz B H C) as (F & _ & V). split; [ exact F | ].
  rewrite V. destruct (flat_nrm b B H) as (_ & Fn & _). exact (ex_v y _ Hy (ny_enum _ Fn (ny_near b B (pos_b b B H C))) Ex).
Qed.
