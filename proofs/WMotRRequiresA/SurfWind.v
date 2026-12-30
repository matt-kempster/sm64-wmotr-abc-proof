(* SurfWind.v -- the vertices of an untilted load are one rounded turn of the mesh: equal mesh x, z give equal loaded x, z, *)
(* equal mesh y equal loaded y, and a triangle keeps its winding: a floor of the mesh loads as a floor.                      *)
From Coq Require Import ZArith Reals Lra Lia Bool Psatz.
From compcert Require Import Coqlib Floats Integers Values AST Memory Cop IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Round_NE Relative.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat SurfFloat SurfTurn.
From SM64.Proofs.WMotRRequiresA Require WpKit.
Local Open Scope R_scope.
Local Transparent Float32.add Float32.mul Float32.to_int.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).

(* the turn (C, -S; S, C), and the translation *)
Record trn : Type := Trn { t_c : R; t_s : R; t_x : R; t_y : R; t_z : R }.
Definition gok (s : Z) (c : Z -> Z) (g : trn) : Prop := (c 3 <= 1)%Z ->
  (big (t_c g) s \/ big (t_s g) s) /\ (Rabs (t_c g) <= IZR s /\ Rabs (t_s g) <= IZR s)
  /\ (IZR (c 0%Z) <= t_x g <= IZR (c 0%Z + 1) /\ IZR (c 4%Z) <= t_y g <= IZR (c 5%Z) /\ IZR (c 2%Z) <= t_z g <= IZR (c 2%Z + 1)).
Definition dt (A B T : R) (u w : Z) : R := rnd (rnd (rnd (IZR u * A) + rnd (IZR w * B)) + T).
Definition tv (A B T : R) (u w : Z) : Z := Ztrunc (dt A B T u w).
Definition vt (s : Z) (g : trn) (vx vy vz x y z : Z) : Prop :=
  x = tv (t_c g) (t_s g) (t_x g) vx vz /\ y = tv (IZR s) 0 (t_y g) vy 0 /\ z = tv (- t_s g) (t_c g) (t_z g) vx vz.

Lemma fin_ev : forall lo hi f, fin lo hi f -> ev (R2 f) f.
Proof. intros lo hi f (F & _). exact (conj F eq_refl). Qed.
Lemma ev_int : forall x, (-32768 <= x < 32768)%Z -> ev (IZR x) (Float32.of_int (Int.repr x)).
Proof. intros x H. exact (fin_v _ _ (int_fin x H)). Qed.
Lemma ev_mulr : forall r q f g K, (0 <= K <= 1000000)%Z -> ev r f -> ev q g -> Rabs (r * q) <= IZR K -> ev (rnd (r * q)) (Float32.mul f g) /\ Rabs (rnd (r * q)) <= IZR K.
Proof.
  intros r q f g K HK (Ff & <-) (Fg & <-) H. apply Rabs_le_inv in H. rewrite <- opp_IZR in H. pose proof (rnd_in _ (- K) K ltac:(lia) ltac:(lia) ltac:(lia) H) as H'.
  unfold Float32.mul. match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite (lt_128 _ (in_abs _ (- K) K ltac:(lia) ltac:(lia) H')) in HB. destruct HB as (V & Fm & _). rewrite Ff, Fg in Fm.
  split; [ exact (conj Fm V) | ]. rewrite opp_IZR in H'. apply Rabs_le. exact H'.
Qed.
Lemma ev_addr : forall r q f g K, (0 <= K <= 1000000)%Z -> ev r f -> ev q g -> Rabs (r + q) <= IZR K -> ev (rnd (r + q)) (Float32.add f g) /\ Rabs (rnd (r + q)) <= IZR K.
Proof.
  intros r q f g K HK (Ff & <-) (Fg & <-) H. apply Rabs_le_inv in H. rewrite <- opp_IZR in H. pose proof (rnd_in _ (- K) K ltac:(lia) ltac:(lia) ltac:(lia) H) as H'.
  unfold Float32.add. match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bplus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite (lt_128 _ (in_abs _ (- K) K ltac:(lia) ltac:(lia) H')) in HB. destruct HB as (V & Fm & _).
  split; [ exact (conj Fm V) | ]. rewrite opp_IZR in H'. apply Rabs_le. exact H'.
Qed.

(* x a + 0 + z c + t, and 0 + y b + 0 + t *)
Lemma prod_ab : forall x A s, (0 <= s <= 8)%Z -> (-32768 <= x < 32768)%Z -> Rabs A <= IZR s -> Rabs (IZR x * A) <= 262144.
Proof.
  intros x A s Hs Hx HA. rewrite Rabs_mult. assert (X : Rabs (IZR x) <= 32768) by (rewrite <- abs_IZR; apply IZR_le; lia).
  assert (S : IZR s <= 8) by (apply IZR_le; lia). pose proof (Rabs_pos (IZR x)). pose proof (Rabs_pos A). nra.
Qed.
Lemma evx : forall A C T x y z s a b c t, (0 <= s <= 8)%Z -> (-32768 <= x < 32768)%Z -> (-32768 <= y < 32768)%Z -> (-32768 <= z < 32768)%Z ->
  Rabs A <= IZR s -> Rabs C <= IZR s -> Rabs T <= 30000 -> ev A a -> fb 0 b -> ev C c -> ev T t ->
  ev (dt A C T x z) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr y)) b)) (Float32.mul (Float32.of_int (Int.repr z)) c)) t).
Proof.
  intros A C T x y z s a b c t Hs Hx Hy Hz HA HC HT Ea Eb Ec Et.
  destruct (ev_mulr _ _ _ _ 262144 ltac:(lia) (ev_int x Hx) Ea (prod_ab _ _ _ Hs Hx HA)) as (P1 & B1).
  destruct (ev_mulr _ _ _ _ 262144 ltac:(lia) (ev_int z Hz) Ec (prod_ab _ _ _ Hs Hz HC)) as (P3 & B3).
  pose proof (mul_fb (Z.abs y) 0 _ _ ltac:(lia) (int_fb y Hy) Eb) as P2. rewrite Z.mul_0_r in P2.
  pose proof (ev_a0r _ _ _ P1 P2) as Q1.
  destruct (ev_addr _ _ _ _ 524288 ltac:(lia) Q1 P3) as (Q2 & B4); [ eapply Rle_trans; [ apply Rabs_triang | lra ] | ].
  destruct (ev_addr _ _ _ _ 1000000 ltac:(lia) Q2 Et) as (Q3 & _); [ eapply Rle_trans; [ apply Rabs_triang | lra ] | ]. exact Q3.
Qed.
Lemma evy : forall T x y z s a b c t, (0 <= s <= 8)%Z -> (-32768 <= x < 32768)%Z -> (-32768 <= y < 32768)%Z -> (-32768 <= z < 32768)%Z ->
  Rabs T <= 30000 -> fb 0 a -> fin s s b -> fb 0 c -> ev T t ->
  ev (dt (IZR s) 0 T y 0) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr y)) b)) (Float32.mul (Float32.of_int (Int.repr z)) c)) t).
Proof.
  intros T x y z s a b c t Hs Hx Hy Hz HT Ea Eb Ec Et. unfold dt.
  assert (Ps : Rabs (IZR s) <= IZR s) by (rewrite Rabs_pos_eq; [ apply Rle_refl | apply IZR_le; lia ]).
  destruct (ev_mulr _ _ _ _ 262144 ltac:(lia) (ev_int y Hy) (fin_v _ _ Eb) (prod_ab _ _ _ Hs Hy Ps)) as (P2 & B2).
  pose proof (mul_fb (Z.abs x) 0 _ _ ltac:(lia) (int_fb x Hx) Ea) as P1. pose proof (mul_fb (Z.abs z) 0 _ _ ltac:(lia) (int_fb z Hz) Ec) as P3. rewrite Z.mul_0_r in P1, P3.
  pose proof (ev_a0r _ _ _ (ev_a0l _ _ _ P2 P1) P3) as Q2.
  assert (E : rnd (rnd (IZR y * IZR s) + rnd (IZR 0 * 0)) = rnd (IZR y * IZR s)).
  { rewrite Rmult_0_r. replace (rnd 0) with 0 by (symmetry; apply round_0; exact _). rewrite Rplus_0_r. destruct P2 as (_ & <-). apply rnd_B2R. }
  rewrite E. destruct (ev_addr _ _ _ _ 1000000 ltac:(lia) Q2 Et) as (Q3 & _); [ eapply Rle_trans; [ apply Rabs_triang | lra ] | ]. exact Q3.
Qed.

(* the cast to s16 cuts toward 0 *)
Local Open Scope Z_scope.
Lemma cast_ev : forall ge_m f r lo hi z, -32768 <= lo -> hi < 32768 -> lo <= z <= hi -> ev r f -> fin lo hi f ->
  sem_cast (Vsingle f) Ctypesdefs.tfloat Ctypesdefs.tshort ge_m = Some (Vint (Int.repr z)) -> z = Ztrunc r.
Proof.
  intros m f r lo hi z Hl Hh Hz (F & <-) B H.
  change (match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end = Some (Vint (Int.repr z))) in H.
  destruct (Float32.to_int f) as [i|] eqn:T; [ | discriminate H ].
  destruct (cast_fin m f lo hi (Vint (Int.sign_ext 16 i)) Hl Hh B) as (z' & E' & R').
  { change (match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end = Some (Vint (Int.sign_ext 16 i))). rewrite T. reflexivity. }
  unfold Float32.to_int in T. destruct (ZofB_range 24 128 f Int.min_signed Int.max_signed) as [n|] eqn:R; [ | discriminate T ]. injection T as <-.
  unfold ZofB_range in R. rewrite ZofB_correct, F in R. destruct ((Int.min_signed <=? Ztrunc (R2 f)) && (Ztrunc (R2 f) <=? Int.max_signed)) eqn:Q; [ | discriminate R ]. injection R as <-.
  assert (TB : lo <= Ztrunc (R2 f) <= hi).
  { destruct B as (_ & L & U). split; [ rewrite <- (Ztrunc_IZR lo) | rewrite <- (Ztrunc_IZR hi) ]; apply Ztrunc_le; assumption. }
  assert (H9 : Int.sign_ext 16 (Int.repr (Ztrunc (R2 f))) = Int.repr z) by congruence. clear H. rename H9 into H. rewrite WpKit.sext_small in H by lia. apply (f_equal Int.signed) in H. rewrite !Int.signed_repr in H by (cbn; lia). congruence.
Qed.
Lemma cast_ev2 : forall (Q : Prop) ge_m f r lo hi lo2 hi2 v, -32768 <= lo -> hi < 32768 -> fin lo hi f -> (Q -> fin lo2 hi2 f /\ ev r f) ->
  sem_cast (Vsingle f) Ctypesdefs.tfloat Ctypesdefs.tshort ge_m = Some v ->
  exists z, v = Vint (Int.repr z) /\ lo <= z <= hi /\ (Q -> lo2 <= z <= hi2 /\ z = Ztrunc r).
Proof.
  intros Q m f r lo hi lo2 hi2 v Hl Hh B B2 H. destruct (cast_fin2 Q m f lo hi lo2 hi2 v Hl Hh B (fun q => proj1 (B2 q)) H) as (z & -> & R & R2').
  exists z. split; [ reflexivity | split; [ exact R | ] ]. intros q. split; [ exact (R2' q) | ]. exact (cast_ev _ _ _ _ _ _ Hl Hh R (proj2 (B2 q)) B H).
Qed.
Local Open Scope R_scope.

(* how far a loaded vertex is from the exact turn *)
Lemma rnd_e : forall x M, Rabs x <= M -> Rabs (rnd x - x) <= M / 16777216 + / 1000000.
Proof.
  intros x M H. destruct (error_N_FLT radix2 (-149) 24 eq_refl (fun n => negb (Z.even n)) x) as (e & h & He & Hh & _ & E).
  change (round radix2 (FLT_exp (-149) 24) ZnearestE x) with (rnd x) in E. rewrite E. replace (x * (1 + e) + h - x) with (x * e + h) by ring.
  assert (E1 : /2 * bpow radix2 (- (24) + 1) = / 16777216) by (cbn; lra). rewrite E1 in He.
  assert (E2 : / 2 * bpow radix2 (-149) <= / 1000000).
  { apply Rle_trans with (bpow radix2 (-20)); [ pose proof (bpow_le radix2 (-149) (-20) ltac:(lia)); pose proof (bpow_gt_0 radix2 (-149)); lra | cbn; lra ]. }
  eapply Rle_trans; [ apply Rabs_triang | ]. rewrite Rabs_mult. pose proof (Rabs_pos x). pose proof (Rabs_pos e).
  assert (Rabs x * Rabs e <= M * / 16777216) by (apply Rmult_le_compat; assumption). lra.
Qed.
Lemma trunc_e : forall x, Rabs (IZR (Ztrunc x) - x) <= 1.
Proof.
  intros x. destruct (Rle_or_lt 0 x) as [P | P].
  - rewrite Ztrunc_floor by exact P. pose proof (Zfloor_lb x). pose proof (Zfloor_ub x). apply Rabs_le. lra.
  - rewrite Ztrunc_ceil by lra. pose proof (Zceil_ub x). pose proof (Zceil_lb x). apply Rabs_le. lra.
Qed.
Lemma tv_e : forall A B T u w, Rabs (IZR u * A) <= 1000 -> Rabs (IZR w * B) <= 1000 -> Rabs T <= 20001 -> Rabs (IZR (tv A B T u w) - (IZR u * A + IZR w * B + T)) <= 1 + / 500.
Proof.
  intros A B T u w HA HB HT. unfold tv, dt. set (p := IZR u * A) in *. set (q := IZR w * B) in *.
  pose proof (rnd_e _ _ HA) as E1. pose proof (rnd_e _ _ HB) as E2.
  assert (X : Rabs (rnd p + rnd q) <= 2001) by (apply Rabs_le_inv in E1, E2, HA, HB; apply Rabs_le; lra). pose proof (rnd_e _ _ X) as E3.
  assert (Y : Rabs (rnd (rnd p + rnd q) + T) <= 22003) by (apply Rabs_le_inv in X, E3, HT; apply Rabs_le; lra). pose proof (rnd_e _ _ Y) as E4.
  pose proof (trunc_e (rnd (rnd (rnd p + rnd q) + T))) as E5. apply Rabs_le_inv in E1, E2, E3, E4, E5. apply Rabs_le. lra.
Qed.

(* the winding: K the mesh triangle's own cross product, D a bound on its sides *)
Definition kz (x1 z1 x2 z2 x3 z3 : Z) : Z := ((z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2))%Z.
Lemma cross_e : forall a b c d a' b' c' d' M e, 0 <= e <= 3 -> Rabs a <= M -> Rabs b <= M -> Rabs c <= M -> Rabs d <= M ->
  Rabs (a' - a) <= e -> Rabs (b' - b) <= e -> Rabs (c' - c) <= e -> Rabs (d' - d) <= e -> Rabs ((a' * b' - c' * d') - (a * b - c * d)) <= 4 * M * e + 2 * e * e.
Proof.
  intros a b c d a' b' c' d' M e He A B C D A' B' C' D'.
  assert (G : forall p q p' q', Rabs p <= M -> Rabs q <= M -> Rabs (p' - p) <= e -> Rabs (q' - q) <= e -> Rabs (p' * q' - p * q) <= 2 * M * e + e * e).
  { intros p q p' q' P Q P' Q'. replace (p' * q' - p * q) with ((p' - p) * q + p * (q' - q) + (p' - p) * (q' - q)) by ring.
    eapply Rle_trans; [ apply Rabs_triang | ]. pose proof (Rabs_triang ((p' - p) * q) (p * (q' - q))) as Tr. rewrite !Rabs_mult in *.
    pose proof (Rmult_le_compat _ _ _ _ (Rabs_pos _) (Rabs_pos _) P' Q). pose proof (Rmult_le_compat _ _ _ _ (Rabs_pos _) (Rabs_pos _) P Q').
    pose proof (Rmult_le_compat _ _ _ _ (Rabs_pos _) (Rabs_pos _) P' Q'). lra. }
  pose proof (G _ _ _ _ A B A' B') as G1. pose proof (G _ _ _ _ C D C' D') as G2. apply Rabs_le_inv in G1, G2. apply Rabs_le. lra.
Qed.
Definition small (s L u w : Z) : Prop := (s * (Z.abs u + Z.abs w) <= 1000 /\ Z.abs u + Z.abs w <= L)%Z.
Theorem wind : forall s c g L u1 v1 w1 u2 v2 w2 u3 v3 w3 x1 y1 z1 x2 y2 z2 x3 y3 z3, (1 <= s <= 8)%Z -> (c 3 <= 1)%Z -> gok s c g ->
  (-20000 <= c 0 /\ c 0 + 1 <= 20001 /\ -20000 <= c 2 /\ c 2 + 1 <= 20001)%Z ->
  (Z.abs u1 + Z.abs w1 <= L /\ Z.abs u2 + Z.abs w2 <= L /\ Z.abs u3 + Z.abs w3 <= L /\ s * L <= 1000)%Z ->
  vt s g u1 v1 w1 x1 y1 z1 -> vt s g u2 v2 w2 x2 y2 z2 -> vt s g u3 v3 w3 x3 y3 z3 -> let K := kz u1 w1 u2 w2 u3 w3 in
  (242 * s * s * Z.abs K > 8400 * s * L + 5000 -> (0 < K -> 0 < kz x1 z1 x2 z2 x3 z3) /\ (K < 0 -> kz x1 z1 x2 z2 x3 z3 < 0))%Z.
Proof.
  intros s c g L u1 v1 w1 u2 v2 w2 u3 v3 w3 x1 y1 z1 x2 y2 z2 x3 y3 z3 Hs Hc G Hr (L1 & L2 & L3 & HL) (X1 & _ & Z1) (X2 & _ & Z2) (X3 & _ & Z3) K HK.
  destruct (G Hc) as (BG & (AC & AS) & (TX & _ & TZ)). clear G. destruct g as [C S T0 T1 T2]. cbn [t_c t_s t_x t_y t_z] in *. clear T1.
  assert (S1 : 1 <= IZR s) by (apply IZR_le; lia).
  assert (T0b : Rabs T0 <= 20001) by (destruct Hr as (R0 & R1 & _); apply IZR_le in R0, R1; apply Rabs_le; lra).
  assert (T2b : Rabs T2 <= 20001) by (destruct Hr as (_ & _ & R0 & R1); apply IZR_le in R0, R1; apply Rabs_le; lra). clear Hr TX TZ Hc c.
  assert (Pr : forall u w A, (Z.abs u + Z.abs w <= L)%Z -> Rabs A <= IZR s -> Rabs (IZR u * A) <= 1000 /\ Rabs (IZR w * A) <= 1000).
  { intros u w A H HA. assert (J : (s * Z.abs u <= 1000 /\ s * Z.abs w <= 1000)%Z)
      by (clear - H HL Hs; split; (apply Z.le_trans with (s * L)%Z; [ apply Z.mul_le_mono_nonneg_l; lia | exact HL ])). destruct J as (J1 & J2). apply IZR_le in J1, J2. rewrite mult_IZR, abs_IZR in J1, J2.
    pose proof (Rabs_pos (IZR u)). pose proof (Rabs_pos (IZR w)). rewrite !Rabs_mult.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR u)) HA). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR w)) HA). split; lra. }
  assert (AS' : Rabs (- S) <= IZR s) by (rewrite Rabs_Ropp; exact AS).
  assert (EX : forall u w, (Z.abs u + Z.abs w <= L)%Z -> Rabs (IZR (tv C S T0 u w) - (IZR u * C + IZR w * S + T0)) <= 1 + / 500 /\ Rabs (IZR (tv (- S) C T2 u w) - (IZR u * (- S) + IZR w * C + T2)) <= 1 + / 500).
  { intros u w H. split; apply tv_e; first [ assumption | exact (proj1 (Pr u w _ H AC)) | exact (proj2 (Pr u w _ H AC)) | exact (proj1 (Pr u w _ H AS')) | exact (proj2 (Pr u w _ H AS)) ]. }
  pose proof (EX _ _ L1) as (E1 & F1). pose proof (EX _ _ L2) as (E2 & F2). pose proof (EX _ _ L3) as (E3 & F3). rewrite <- X1 in E1. rewrite <- X2 in E2. rewrite <- X3 in E3. rewrite <- Z1 in F1. rewrite <- Z2 in F2. rewrite <- Z3 in F3.
  clear EX Pr X1 X2 X3 Z1 Z2 Z3 T0b T2b HL.
  set (M := 2 * (IZR s * IZR L)).
  assert (SD : forall u w u' w' A B, (Z.abs u + Z.abs w <= L)%Z -> (Z.abs u' + Z.abs w' <= L)%Z -> Rabs A <= IZR s -> Rabs B <= IZR s -> Rabs ((IZR u' - IZR u) * A + (IZR w' - IZR w) * B) <= M).
  { intros u w u' w' A B H H' HA HB. eapply Rle_trans; [ apply Rabs_triang | ]. rewrite !Rabs_mult, <- !minus_IZR, <- !abs_IZR.
    assert (J : (Z.abs (u' - u) + Z.abs (w' - w) <= 2 * L)%Z) by (clear - H H'; lia). apply IZR_le in J. rewrite plus_IZR, mult_IZR in J.
    pose proof (IZR_le _ _ (Z.abs_nonneg (u' - u))). pose proof (IZR_le _ _ (Z.abs_nonneg (w' - w))). unfold M.
    pose proof (Rmult_le_compat_l (IZR (Z.abs (u' - u))) _ _ ltac:(assumption) HA). pose proof (Rmult_le_compat_l (IZR (Z.abs (w' - w))) _ _ ltac:(assumption) HB). pose proof (Rmult_le_compat_r (IZR s) _ _ ltac:(lra) J). lra. }
  pose proof (SD _ _ _ _ _ _ L1 L2 AS' AC) as Ma. pose proof (SD _ _ _ _ _ _ L2 L3 AC AS) as Mb. pose proof (SD _ _ _ _ _ _ L1 L2 AC AS) as Mc. pose proof (SD _ _ _ _ _ _ L2 L3 AS' AC) as Md. clear SD.
  apply Rabs_le_inv in E1, E2, E3, F1, F2, F3.
  pose proof (cross_e _ _ _ _ (IZR z2 - IZR z1) (IZR x3 - IZR x2) (IZR x2 - IZR x1) (IZR z3 - IZR z2) M (2 + / 250) ltac:(lra) Ma Mb Mc Md
    ltac:(apply Rabs_le; lra) ltac:(apply Rabs_le; lra) ltac:(apply Rabs_le; lra) ltac:(apply Rabs_le; lra)) as CE. clear E1 E2 E3 F1 F2 F3 Ma Mb Mc Md.
  assert (Q : ((IZR u2 - IZR u1) * - S + (IZR w2 - IZR w1) * C) * ((IZR u3 - IZR u2) * C + (IZR w3 - IZR w2) * S) - ((IZR u2 - IZR u1) * C + (IZR w2 - IZR w1) * S) * ((IZR u3 - IZR u2) * - S + (IZR w3 - IZR w2) * C)
    = (C * C + S * S) * IZR K) by (unfold K, kz; rewrite !minus_IZR, !mult_IZR, !minus_IZR; ring).
  rewrite Q in CE. clear Q.
  assert (Q : (IZR z2 - IZR z1) * (IZR x3 - IZR x2) - (IZR x2 - IZR x1) * (IZR z3 - IZR z2) = IZR (kz x1 z1 x2 z2 x3 z3)) by (unfold kz; rewrite !minus_IZR, !mult_IZR, !minus_IZR; ring).
  rewrite Q in CE. clear Q. generalize dependent (kz x1 z1 x2 z2 x3 z3). intros K' CE. clearbody K.
  assert (SQ : 121 / 256 * (IZR s * IZR s) <= C * C + S * S).
  { assert (J : forall r, big r s -> 121 / 256 * (IZR s * IZR s) <= r * r).
    { intros r H. unfold big in H. assert (E : r * r = Rabs r * Rabs r) by (rewrite <- Rabs_mult; symmetry; apply Rabs_pos_eq, Rle_0_sqr). rewrite E.
      assert (P0 : 0 <= 11 / 16 * IZR s) by lra. pose proof (Rmult_le_compat _ _ _ _ P0 P0 H H). lra. }
    pose proof (Rle_0_sqr C) as PC. pose proof (Rle_0_sqr S) as PS. unfold Rsqr in PC, PS. destruct BG as [H | H]; apply J in H; lra. }
  assert (HK' : IZR (8400 * s * L + 5000) < IZR (242 * s * s * Z.abs K)) by (apply IZR_lt; clear - HK; lia). rewrite plus_IZR, !mult_IZR in HK'. apply Rabs_le_inv in CE. unfold M in CE.
  assert (PL : 0 <= IZR s * IZR L) by (rewrite <- mult_IZR; apply IZR_le, Z.mul_nonneg_nonneg; [ lia | clear - L1; lia ]).
  split; intros P; apply lt_IZR.
  - rewrite Z.abs_eq in HK' by lia. apply IZR_lt in P. pose proof (Rmult_le_compat_r (IZR K) _ _ (Rlt_le _ _ P) SQ). lra.
  - rewrite Z.abs_neq, opp_IZR in HK' by lia. apply IZR_lt in P. pose proof (Rmult_le_compat_r (- IZR K) _ _ ltac:(lra) SQ). lra.
Qed.
(* a wall: two of its vertices share x and z *)
Lemma wall0 : forall s g u v w v' x y z x' y' z', vt s g u v w x y z -> vt s g u v' w x' y' z' -> x = x' /\ z = z'.
Proof. intros s g u v w v' x y z x' y' z' (-> & _ & ->) (-> & _ & ->). split; reflexivity. Qed.
Lemma level : forall s g u v w u' w' x y z x' y' z', vt s g u v w x y z -> vt s g u' v w' x' y' z' -> y = y'.
Proof. intros s g u v w u' w' x y z x' y' z' (_ & -> & _) (_ & -> & _). reflexivity. Qed.
