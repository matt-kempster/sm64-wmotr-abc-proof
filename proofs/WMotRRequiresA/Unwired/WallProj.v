(* ======================================================================= *)
(* WallProj.v -- a triangle the loader puts on a WALL list is not a line in  *)
(* the projection its flag picks.                                            *)
(* read_surface_data's integer normal is (a, b, c); it is stored as          *)
(* a * g, b * g, c * g with g = 1.0 / sqrtf(a*a + b*b + c*c).                *)
(* add_surface_to_cell: a wall is |ny| <= 0.01; the flag "x projection" is    *)
(* |nx| > 0.707.                                                             *)
(*   wall_proj   on a wall list, a <> 0 with the flag and c <> 0 without it   *)
(* So a triangle level in y (a = c = 0) is on no wall list, and WallOut's     *)
(* area hypothesis needs no exact normal: a and c ARE the doubled areas.     *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Relative.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat SurfNy.
From SM64.Proofs.WMotRRequiresA Require TerrainBound.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WallOff WallOut.
Local Open Scope R_scope.
Module TB := TerrainBound.

Definition k01 : Floats.float := Float.of_bits (Int64.repr 4576918229304087675).
Definition k707 : Floats.float := Float.of_bits (Int64.repr 4604543309418378297).
Definition on_wall (ny : float32) : Prop := Float.cmp Cgt (Float.of_single ny) k01 = false /\ Float.cmp Clt (Float.of_single ny) (Float.neg k01) = false.
Definition xflag (nx : float32) : bool := Float.cmp Clt (Float.of_single nx) (Float.neg k707) || Float.cmp Cgt (Float.of_single nx) k707.

Notation D2 := (Binary.B2R 53 1024).
Notation FD := (Binary.is_finite 53 1024).
Local Transparent Float.cmp Float.compare Float.neg Float.div Float.of_single Float.to_single.
Lemma k01_v : FD k01 = true /\ 0 < D2 k01 <= / 90.
Proof. split; [ vm_compute; reflexivity | ]. unfold k01. vm_compute (Float.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma k707_v : FD k707 = true /\ / 2 <= D2 k707 <= 71 / 100.
Proof. split; [ vm_compute; reflexivity | ]. unfold k707. vm_compute (Float.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma sgl : forall f, F32 f = true -> D2 (Float.of_single f) = R2 f /\ FD (Float.of_single f) = true.
Proof.
  intros f F. unfold Float.of_single. match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md f] =>
    destruct (Bconv_widen_exact p e p2 e2 g1 eq_refl g2 ltac:(lia) ltac:(lia) nan md f F) as (V & G & _) end. split; [ exact V | exact G ].
Qed.
Lemma dcmp : forall x k, F32 x = true -> FD k = true -> Float.cmp Cgt (Float.of_single x) k = false -> Float.cmp Clt (Float.of_single x) (Float.neg k) = false ->
  Rabs (R2 x) <= D2 k.
Proof.
  intros x k Fx Fk A B. destruct (sgl x Fx) as (V & G). unfold Float.cmp, Float.compare in A, B.
  assert (Fn : FD (Float.neg k) = true) by (unfold Float.neg; rewrite Binary.is_finite_Bopp; exact Fk).
  assert (Vn : D2 (Float.neg k) = - D2 k) by (unfold Float.neg; apply Binary.B2R_Bopp).
  rewrite Binary.Bcompare_correct in A by assumption. rewrite Binary.Bcompare_correct in B by assumption. rewrite V in A, B. rewrite Vn in B.
  apply Rabs_le. split.
  - destruct (Raux.Rcompare_spec (R2 x) (- D2 k)) as [L | L | L]; cbn in B; try discriminate B; lra.
  - destruct (Raux.Rcompare_spec (R2 x) (D2 k)) as [L | L | L]; cbn in A; try discriminate A; lra.
Qed.

(* ---- relative error ---- *)
Lemma eR_s : 0 <= TB.eR <= / 1000000.
Proof.
  unfold TB.eR. split; [ apply bpow_ge_0 | ]. apply Rle_trans with (bpow radix2 (-20)); [ apply bpow_le; lia | ]. cbn. lra.
Qed.
Lemma rel : forall x, Rabs (rnd x - x) <= / 1000 * Rabs x + / 1000000.
Proof.
  intros x. pose proof (TB.rnd_rel x) as H. pose proof eR_s as E. pose proof TB.uR_small as U.
  assert (TB.uR * Rabs x <= / 1000 * Rabs x) by (apply Rmult_le_compat_r; [ apply Rabs_pos | lra ]). lra.
Qed.
Lemma rel53 : forall x, bpow radix2 (-100) <= x -> 999 / 1000 * x <= rnd53 x.
Proof.
  intros x H. pose proof (bpow_gt_0 radix2 (-100)) as P0.
  assert (R : Rabs (rnd53 x - x) <= / 2 * bpow radix2 (- 53 + 1) * Rabs x).
  { apply (@relative_error_N_FLT radix2 (-1074) 53 ltac:(reflexivity) (fun z => negb (Z.even z))). rewrite Rabs_pos_eq by lra.
    eapply Rle_trans; [ | exact H ]. apply bpow_le. lia. }
  rewrite (Rabs_pos_eq x) in R by lra.
  assert (bpow radix2 (- 53 + 1) <= / 1000) by (apply Rle_trans with (bpow radix2 (-10)); [ apply bpow_le; lia | cbn; lra ]).
  assert (/ 2 * bpow radix2 (- 53 + 1) * x <= / 2 * / 1000 * x) by (apply Rmult_le_compat_r; lra).
  apply Rabs_le_inv in R. lra.
Qed.
Lemma bp23 : bpow radix2 24 = 16777216. Proof. cbn. lra. Qed.

(* g = recip s : at most 1, at least 0.99 / s *)
Lemma recip_v : forall f, F32 f = true -> 1 <= R2 f <= bpow radix2 24 -> F32 (recip f) = true /\ 0 <= R2 (recip f) <= 1 /\ 99 / 100 <= R2 (recip f) * R2 f.
Proof.
  intros f F (H & HU). destruct done_val as (D1 & D2'). destruct (sgl f F) as (W & _). rewrite bp23 in HU.
  assert (I : 0 <= 1 / R2 f <= 1).
  { split; [ apply Rmult_le_pos; [ lra | left; apply Rinv_0_lt_compat; lra ] | ].
    apply (Rmult_le_reg_r (R2 f)); [ lra | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  assert (LO : / 16777216 <= 1 / R2 f) by (unfold Rdiv; rewrite Rmult_1_l; apply Rinv_le_contravar; lra).
  assert (MU : 1 / R2 f * R2 f = 1) by (field; lra).
  assert (L53 : 999 / 1000 * (1 / R2 f) <= rnd53 (1 / R2 f)).
  { apply rel53. eapply Rle_trans; [ | exact LO ]. rewrite <- bp23, <- bpow_opp. apply bpow_le. lia. }
  pose proof (rnd53_01 _ I) as I'.
  assert (Q : D2 (Float.div done (Float.of_single f)) = rnd53 (1 / R2 f) /\ FD (Float.div done (Float.of_single f)) = true).
  { unfold Float.div. match goal with |- context [Binary.Bdiv ?p ?e ?g1 ?g2 ?nan ?md ?x ?y] =>
      pose proof (Binary.Bdiv_correct p e g1 g2 nan md x y ltac:(rewrite W; lra)) as HB end.
    rewrite W, D1 in HB. rewrite Rlt_bool_true in HB.
    - destruct HB as (V & G & _). rewrite V. split; [ reflexivity | rewrite G; exact D2' ].
    - rewrite Rabs_pos_eq by apply I'. apply Rle_lt_trans with 1; [ apply I' | ]. change 1 with (bpow radix2 0). apply bpow_lt. lia. }
  destruct Q as (Q & Fq). set (d := rnd53 (1 / R2 f)) in *. clearbody d. unfold recip, Float.to_single. fold done.
  match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md ?x] => pose proof (Bconv_correct p e p2 e2 g1 g2 nan md x Fq) as HB end.
  rewrite no_overflow in HB.
  2: { rewrite Q, Rabs_pos_eq by apply I'. apply Rle_trans with 1; [ apply I' | ]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
  destruct HB as (V & G & _). split; [ exact G | ]. rewrite V, Q.
  assert (N : / 2 * bpow radix2 (- 24 + 1) <= / 1000) by (cbn; lra).
  assert (dL : 999 / 1000 * / 16777216 <= d) by lra.
  assert (R : 999 / 1000 * d <= rnd d).
  { assert (R : Rabs (rnd d - d) <= / 2 * bpow radix2 (- 24 + 1) * Rabs d).
    { apply (@relative_error_N_FLT radix2 (-149) 24 ltac:(reflexivity) (fun z => negb (Z.even z))). rewrite Rabs_pos_eq by lra.
      eapply Rle_trans; [ | exact dL ]. apply Rle_trans with (bpow radix2 (-25)); [ apply bpow_le; lia | cbn; lra ]. }
    rewrite (Rabs_pos_eq d) in R by lra.
    assert (/ 2 * bpow radix2 (- 24 + 1) * d <= / 1000 * d) by (apply Rmult_le_compat_r; lra). apply Rabs_le_inv in R. lra. }
  assert (R1 : rnd 1 = 1) by (change 1 with (bpow radix2 0); apply rnd_bp; lia).
  change (0 <= rnd d <= 1 /\ 99 / 100 <= rnd d * R2 f).
  split; [ split; [ lra | rewrite <- R1; apply rnd_mono; apply I' ] | ].
  apply Rle_trans with (999 / 1000 * (999 / 1000 * (1 / R2 f)) * R2 f); [ | apply Rmult_le_compat_r; lra ].
  replace (999 / 1000 * (999 / 1000 * (1 / R2 f)) * R2 f) with (999 / 1000 * (999 / 1000) * (1 / R2 f * R2 f)) by ring. rewrite MU. lra.
Qed.

(* ---- the integer normal (a, b, 0) ---- *)
Lemma sq_int : forall a, B22 a -> R2 (Float32.mul (si a) (si a)) = rnd (IZR a * IZR a) /\ F32 (Float32.mul (si a) (si a)) = true.
Proof.
  intros a A. destruct (si_val a A) as (F & V).
  assert (B : bk 22 (si a)) by (split; [ exact F | rewrite V, <- abs_IZR; change (bpow radix2 22) with (IZR 4194304); apply IZR_le; exact A ]).
  destruct (mul_v 22 22 (si a) (si a) ltac:(unfold kr; lia) B B) as ((F1 & _) & V1). rewrite V in V1. split; assumption.
Qed.
Lemma sum_up : forall a b, B22 a -> B22 b -> 1 <= IZR a * IZR a + IZR b * IZR b ->
  R2 (sumsq a b 0) <= 101 / 100 * (IZR a * IZR a + IZR b * IZR b).
Proof.
  intros a b A B H1. destruct (sq_int a A) as (Va & Fa). destruct (sq_int b B) as (Vb & Fb).
  pose proof (Rle_0_sqr (IZR a)) as Pa. pose proof (Rle_0_sqr (IZR b)) as Pb. unfold Rsqr in Pa, Pb.
  destruct (sq_pz a A) as (_ & Za & Ua). destruct (sq_pz b B) as (_ & Zb & Ub).
  assert (Ba : bk 44 (Float32.mul (si a) (si a))) by (split; [ exact Fa | apply Rabs_le; destruct Za; lra ]).
  assert (Bb : bk 44 (Float32.mul (si b) (si b))) by (split; [ exact Fb | apply Rabs_le; destruct Zb; lra ]).
  destruct (add_v 44 _ _ ltac:(unfold kr; lia) ltac:(unfold kr; lia) Ba Bb) as (B1 & V1).
  assert (Z0 : bk (44 + 1) (Float32.mul (si 0) (si 0))) by (split; [ vm_compute; reflexivity | replace (R2 (Float32.mul (si 0) (si 0))) with 0 by (vm_compute; reflexivity); rewrite Rabs_R0; apply bpow_ge_0 ]).
  destruct (add_v (44 + 1) _ _ ltac:(unfold kr; lia) ltac:(unfold kr; lia) B1 Z0) as (_ & V2).
  replace (R2 (Float32.mul (si 0) (si 0))) with 0 in V2 by (vm_compute; reflexivity). unfold sumsq. rewrite V2, V1, Va, Vb.
  set (p := IZR a * IZR a) in *. set (q := IZR b * IZR b) in *. clearbody p q. rewrite Rplus_0_r.
  pose proof (rel p) as E1. pose proof (rel q) as E2. rewrite (Rabs_pos_eq p) in E1 by lra. rewrite (Rabs_pos_eq q) in E2 by lra.
  assert (0 <= rnd p) by (rewrite <- rnd_0; apply rnd_mono; lra). assert (0 <= rnd q) by (rewrite <- rnd_0; apply rnd_mono; lra).
  apply Rabs_le_inv in E1, E2.
  pose proof (rel (rnd p + rnd q)) as E3. rewrite (Rabs_pos_eq (rnd p + rnd q)) in E3 by lra. apply Rabs_le_inv in E3.
  assert (0 <= rnd (rnd p + rnd q)) by (rewrite <- rnd_0; apply rnd_mono; lra).
  pose proof (rel (rnd (rnd p + rnd q))) as E4. rewrite (Rabs_pos_eq (rnd (rnd p + rnd q))) in E4 by lra. apply Rabs_le_inv in E4. lra.
Qed.
Lemma mul_lo : forall a g, B22 a -> F32 g = true -> 0 <= R2 g <= 1 -> F32 (Float32.mul (si a) g) = true /\
  999 / 1000 * Rabs (IZR a * R2 g) <= Rabs (R2 (Float32.mul (si a) g)) + / 1000000.
Proof.
  intros a g A Fg Hg. destruct (si_val a A) as (F & V).
  assert (B : bk 22 (si a)) by (split; [ exact F | rewrite V, <- abs_IZR; change (bpow radix2 22) with (IZR 4194304); apply IZR_le; exact A ]).
  assert (B0 : bk 0 g) by (split; [ exact Fg | cbn; apply Rabs_le; lra ]).
  destruct (mul_v 22 0 _ _ ltac:(unfold kr; lia) B B0) as ((F1 & _) & V1). split; [ exact F1 | ]. rewrite V1, V.
  pose proof (rel (IZR a * R2 g)) as E. set (x := IZR a * R2 g) in *. pose proof (Rabs_triang_inv x (rnd x)) as T.
  rewrite (Rabs_minus_sym x (rnd x)) in T. lra.
Qed.
Definition nrm (a b c n : Z) : float32 := Float32.mul (si n) (recip (Float32.sqrt (sumsq a b c))).
Theorem wall_proj : forall a b c, B22 a -> B22 b -> B22 c ->
  Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq a b c))) dtiny = false -> on_wall (nrm a b c b) ->
  if xflag (nrm a b c a) then a <> 0%Z else c <> 0%Z.
Proof.
  intros a b c A B C H (W1 & W2). destruct (sumsq_pz a b c A B C) as (F & [Z | G] & U).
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
  destruct (recip_v _ F1 (conj G1 U1)) as (Fg & Rg & Lg). unfold nrm in *. set (g := recip (Float32.sqrt (sumsq a b c))) in *.
  destruct k01_v as (K1 & K1'). destruct k707_v as (K7 & K7').
  destruct (mul_lo a g A Fg Rg) as (Fa & La). destruct (mul_lo b g B Fg Rg) as (Fb & Lb). pose proof (dcmp _ _ Fb K1 W1 W2) as Nb.
  destruct (xflag (Float32.mul (si a) g)) eqn:X.
  - intros ->. pose proof (zero_mul g Fg) as Z0. unfold xflag in X.
    destruct (Float32.mul (si 0) g) as [s | s | s pl Hp | s m x Hb]; try discriminate Fa.
    + destruct s; vm_compute in X; discriminate X.
    + destruct s; vm_compute in Z0; discriminate Z0.
  - intros ->. unfold xflag in X. apply orb_false_iff in X as (X1 & X2). pose proof (dcmp _ _ Fa K7 X2 X1) as Na.
    set (r := R2 (Float32.sqrt (sumsq a b 0))) in *. set (S := R2 (sumsq a b 0)) in *. set (q := R2 g) in *.
    assert (T1 : 1 <= IZR a * IZR a + IZR b * IZR b).
    { rewrite <- !mult_IZR, <- plus_IZR. apply IZR_le. destruct (Z.eq_dec a 0) as [-> | Na0]; [ destruct (Z.eq_dec b 0) as [-> | Nb0]; [ | nia ] | nia ].
      exfalso. assert (S = 0) by (unfold S; vm_compute; reflexivity). lra. }
    pose proof (sum_up a b A B T1) as SU. fold S in SU.
    assert (Q1 : 1 <= sqrt S) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; exact G). assert (QQ : sqrt S * sqrt S = S) by (apply sqrt_sqrt; lra).
    pose proof (rel (sqrt S)) as E. rewrite <- Vs in E. rewrite (Rabs_pos_eq (sqrt S)) in E by lra. apply Rabs_le_inv in E.
    set (t := sqrt S) in *. clearbody t r S. clear Vs U1 S24 U H W1 W2 X1 X2 F F1 F1 Fa Fb Fg K1 K7. clearbody q.
    set (p1 := IZR a * q) in *. set (p2 := IZR b * q) in *.
    assert (P1 : Rabs p1 <= 72 / 100) by lra. assert (P2 : Rabs p2 <= 2 / 100) by lra.
    assert (Q2 : p1 * p1 <= 72 / 100 * (72 / 100)) by (replace (p1 * p1) with (Rabs p1 * Rabs p1) by (rewrite <- Rabs_mult; apply Rabs_pos_eq, Rle_0_sqr); apply Rmult_le_compat; try apply Rabs_pos; assumption).
    assert (Q3 : p2 * p2 <= 2 / 100 * (2 / 100)) by (replace (p2 * p2) with (Rabs p2 * Rabs p2) by (rewrite <- Rabs_mult; apply Rabs_pos_eq, Rle_0_sqr); apply Rmult_le_compat; try apply Rabs_pos; assumption).
    assert (Q4 : 98 / 100 <= q * t).
    { assert (q * r <= q * (1002 / 1000 * t)) by (apply Rmult_le_compat_l; lra). lra. }
    assert (Q5 : 98 / 100 * (98 / 100) <= (q * t) * (q * t)) by (apply Rmult_le_compat; lra).
    replace (q * t * (q * t)) with (q * q * S) in Q5 by (rewrite <- QQ; ring).
    assert (Q6 : q * q * S <= q * q * (101 / 100 * (IZR a * IZR a + IZR b * IZR b))) by (apply Rmult_le_compat_l; [ apply Rle_0_sqr | exact SU ]).
    replace (q * q * (101 / 100 * (IZR a * IZR a + IZR b * IZR b))) with (101 / 100 * (p1 * p1 + p2 * p2)) in Q6 by (unfold p1, p2; ring). lra.
Qed.

(* the integer normal of read_surface_data is the projected areas, so a wall
   whose vertices are at two heights has the areas out_rej asks for *)
Theorem wall_area : forall t h x1 y1 z1 x2 y2 z2 x3 y3 z3, (40 <= t - h)%Z -> two t h y1 -> two t h y2 -> two t h y3 ->
  let a := ((y2 - y1) * (z3 - z2) - (z2 - z1) * (y3 - y2))%Z in let b := ((z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2))%Z in
  let c := ((x2 - x1) * (y3 - y2) - (y2 - y1) * (x3 - x2))%Z in B22 a -> B22 b -> B22 c ->
  Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq a b c))) dtiny = false -> on_wall (nrm a b c b) ->
  (xflag (nrm a b c a) = false -> (40 <= Z.abs (area y1 x1 y2 x2 y3 x3))%Z) /\ (xflag (nrm a b c a) = true -> (40 <= Z.abs (area y1 z1 y2 z2 y3 z3))%Z).
Proof.
  intros t h x1 y1 z1 x2 y2 z2 x3 y3 z3 H Y1 Y2 Y3 a b c A B C M W. pose proof (wall_proj a b c A B C M W) as P.
  split; intro X; rewrite X in P; apply (area_two t h); try assumption; intro E; apply P; unfold a, c, area in *; lia.
Qed.
