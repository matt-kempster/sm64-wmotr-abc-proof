(* ======================================================================= *)
(* WallOut.v -- the edge tests drop a point that is outside a wall's extent *)
(* in the coordinate they use, whatever the wall's normal.                  *)
(*   drop      three projected vertices (y_i, w_i), all w_i on one side of   *)
(*             the point p, whose doubled area is at least 40: some          *)
(*             edge test is > 0 and some is < 0                              *)
(*   out_rej   so WallOff.rej holds, given the two projected areas are not   *)
(*             0 for the projection the flag picks                           *)
(* Why: E12 u3 + E23 u1 + E31 u2 = 0 and E12 + E23 + E31 = the area, with    *)
(* u_i = w_i - p.  The float tests are within 1 of the exact E.              *)
(* Used by the box's update (HoldTerX.Hbox_x).                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Psatz Bool.
From compcert Require Import Coqlib Floats Integers Values AST Memory IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WallOff.
Local Open Scope R_scope.

(* ---- 1. the reals ---- *)
Definition ee (v1 u1 v2 u2 : R) : R := v1 * u2 - u1 * v2.
Lemma bary : forall v1 u1 v2 u2 v3 u3, ee v1 u1 v2 u2 * u3 + ee v2 u2 v3 u3 * u1 + ee v3 u3 v1 u1 * u2 = 0.
Proof. intros. unfold ee. ring. Qed.
Lemma core : forall E1 E2 E3 u1 u2 u3 L, 0 < L -> L <= u1 <= 10 * L -> L <= u2 <= 10 * L -> L <= u3 <= 10 * L ->
  E1 * u3 + E2 * u1 + E3 * u2 = 0 -> 40 <= E1 + E2 + E3 -> -1 <= E1 -> -1 <= E2 -> -1 <= E3 -> False.
Proof.
  intros E1 E2 E3 u1 u2 u3 L HL U1 U2 U3 B S A1 A2 A3.
  assert (T : forall E u, L <= u <= 10 * L -> -1 <= E -> E * L - 9 * L <= E * u).
  { intros E u U A. assert (0 <= (E + 1) * (u - L)) by (apply Rmult_le_pos; lra). lra. }
  pose proof (T E1 u3 U3 A1). pose proof (T E2 u1 U1 A2). pose proof (T E3 u2 U2 A3).
  assert (40 * L <= (E1 + E2 + E3) * L) by (apply Rmult_le_compat_r; lra). lra.
Qed.
Lemma drop_r : forall v1 u1 v2 u2 v3 u3 L, 0 < L ->
  (L <= u1 <= 10 * L /\ L <= u2 <= 10 * L /\ L <= u3 <= 10 * L) \/ (L <= - u1 <= 10 * L /\ L <= - u2 <= 10 * L /\ L <= - u3 <= 10 * L) ->
  let D := ee v1 u1 v2 u2 + ee v2 u2 v3 u3 + ee v3 u3 v1 u1 in 40 <= Rabs D ->
  (1 < ee v1 u1 v2 u2 \/ 1 < ee v2 u2 v3 u3 \/ 1 < ee v3 u3 v1 u1) /\ (ee v1 u1 v2 u2 < -1 \/ ee v2 u2 v3 u3 < -1 \/ ee v3 u3 v1 u1 < -1).
Proof.
  intros v1 u1 v2 u2 v3 u3 L HL HU D HD. subst D. pose proof (bary v1 u1 v2 u2 v3 u3) as B.
  set (E1 := ee v1 u1 v2 u2) in *. set (E2 := ee v2 u2 v3 u3) in *. set (E3 := ee v3 u3 v1 u1) in *. clearbody E1 E2 E3.
  assert (X : forall s : R, s = 1 \/ s = -1 -> 40 <= s * (E1 + E2 + E3) -> -1 <= s * E1 -> -1 <= s * E2 -> -1 <= s * E3 -> False).
  { intros s Hs S A1 A2 A3. destruct HU as [(U1 & U2 & U3) | (U1 & U2 & U3)].
    - apply (core (s * E1) (s * E2) (s * E3) u1 u2 u3 L); destruct Hs as [-> | ->]; lra.
    - apply (core (s * E1) (s * E2) (s * E3) (- u1) (- u2) (- u3) L); destruct Hs as [-> | ->]; lra. }
  pose proof (X 1 (or_introl eq_refl)) as Xp. pose proof (X (-1) (or_intror eq_refl)) as Xn. clear X HU B.
  destruct (Rcase_abs (E1 + E2 + E3)) as [N | N]; [ rewrite Rabs_left in HD by exact N | rewrite Rabs_right in HD by exact N ]; split;
    destruct (Rlt_dec 1 E1), (Rlt_dec 1 E2), (Rlt_dec 1 E3), (Rlt_dec E1 (-1)), (Rlt_dec E2 (-1)), (Rlt_dec E3 (-1));
    first [ left; assumption | right; left; assumption | right; right; assumption | exfalso; first [ lra | apply Xp; lra | apply Xn; lra ] ].
Qed.

(* ---- 2. the float test is within 1 of the exact one ---- *)
Lemma rnd_e : forall k x, (0 <= k <= 100)%Z -> Rabs x <= bpow radix2 k -> Rabs (rnd x - x) <= bpow radix2 (k - 24).
Proof. intros k x K H. apply rnd_err; [ lia | exact H ]. Qed.
Lemma abs_mul : forall a b A B, Rabs a <= A -> Rabs b <= B -> Rabs (a * b) <= A * B.
Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption. Qed.
Ltac pw := change (bpow radix2 9) with 512 in *; change (bpow radix2 13) with 8192 in *; change (bpow radix2 15) with 32768 in *.
Lemma bk_of : forall f k r, F32 f = true -> R2 f = r -> Rabs r <= bpow radix2 k -> bk k f.
Proof. intros f k r F <- A. split; assumption. Qed.
Lemma xedge_val : forall y p yi wi yj wj, bk 15 y -> bk 15 p -> bk 15 yi -> bk 15 wi -> bk 15 yj -> bk 15 wj ->
  Rabs (R2 yi - R2 y) <= 512 -> Rabs (R2 wj - R2 wi) <= 512 -> Rabs (R2 wi - R2 p) <= 8192 -> Rabs (R2 yj - R2 yi) <= 512 ->
  let E := ee (R2 yi - R2 y) (R2 wi - R2 p) (R2 yj - R2 y) (R2 wj - R2 p) in
  (1 < E -> Float32.cmp Cgt (xedge y p yi wi yj wj) f0 = true) /\ (E < -1 -> Float32.cmp Clt (xedge y p yi wi yj wj) f0 = true).
Proof.
  intros y p yi wi yj wj By Bp Byi Bwi Byj Bwj H1 H2 H3 H4 E.
  assert (K : kr 15 /\ kr 16 /\ kr 18 /\ kr 22 /\ kr 23) by (unfold kr; lia). destruct K as (K15 & K16 & K18 & K22 & K23).
  destruct (sub_v 15 _ _ K15 K16 Byi By) as ((F1 & _) & V1). destruct (sub_v 15 _ _ K15 K16 Bwj Bwi) as ((F2 & _) & V2).
  destruct (sub_v 15 _ _ K15 K16 Bwi Bp) as ((F3 & _) & V3). destruct (sub_v 15 _ _ K15 K16 Byj Byi) as ((F4 & _) & V4).
  assert (P9 : bpow radix2 9 = 512) by (cbn; lra). assert (P13 : bpow radix2 13 = 8192) by (cbn; lra).
  assert (P18 : bpow radix2 18 = 262144) by (cbn; lra). assert (P22 : bpow radix2 22 = 4194304) by (cbn; lra).
  assert (Q9 : bpow radix2 (9 - 24) = / 32768) by (cbn; lra). assert (Q13 : bpow radix2 (13 - 24) = / 2048) by (cbn; lra).
  assert (Q18 : bpow radix2 (18 - 24) = / 64) by (cbn; lra). assert (Q22 : bpow radix2 (22 - 24) = / 4) by (cbn; lra).
  set (a := R2 yi - R2 y) in *. set (b := R2 wj - R2 wi) in *. set (c := R2 wi - R2 p) in *. set (d := R2 yj - R2 yi) in *.
  assert (EE : E = a * b - c * d) by (unfold E, ee, a, b, c, d; ring). clearbody E.
  assert (BB : forall x, Rabs x <= 512 -> Rabs (rnd x) <= 512 /\ Rabs (rnd x - x) <= / 32768).
  { intros x Hx. rewrite <- P9, <- Q9 in *. split; [ apply rnd_bk; [ unfold kr; lia | exact Hx ] | apply rnd_e; [ lia | exact Hx ] ]. }
  destruct (BB a H1) as (A1 & A2). destruct (BB b H2) as (B1 & B2). destruct (BB d H4) as (D1 & D2).
  assert (C1 : Rabs (rnd c) <= 8192 /\ Rabs (rnd c - c) <= / 2048).
  { rewrite <- P13, <- Q13 in *. split; [ apply rnd_bk; [ unfold kr; lia | exact H3 ] | apply rnd_e; [ lia | exact H3 ] ]. }
  destruct C1 as (C1 & C2). clear BB.
  destruct (mul_v 9 9 _ _ K18 (bk_of _ 9 _ F1 V1 ltac:(rewrite P9; exact A1)) (bk_of _ 9 _ F2 V2 ltac:(rewrite P9; exact B1))) as (M1 & W1).
  destruct (mul_v 13 9 _ _ K22 (bk_of _ 13 _ F3 V3 ltac:(rewrite P13; exact C1)) (bk_of _ 9 _ F4 V4 ltac:(rewrite P9; exact D1))) as (M2 & W2).
  rewrite V1, V2 in W1. rewrite V3, V4 in W2. fold a b c d in W1, W2.
  destruct (sub_v 22 _ _ K22 K23 (bk_le (9 + 9) 22 _ ltac:(lia) M1) M2) as ((FS & _) & VS). fold (xedge y p yi wi yj wj) in FS, VS.
  rewrite W1, W2 in VS.
  pose proof (abs_mul _ _ _ _ A1 B1) as Pab. pose proof (abs_mul _ _ _ _ C1 D1) as Pcd.
  assert (E1 : Rabs (rnd (rnd a * rnd b) - rnd a * rnd b) <= / 64) by (rewrite <- Q18; apply rnd_e; [ lia | rewrite P18; lra ]).
  assert (E2 : Rabs (rnd (rnd c * rnd d) - rnd c * rnd d) <= / 4) by (rewrite <- Q22; apply rnd_e; [ lia | rewrite P22; lra ]).
  assert (E3 : Rabs (rnd a * rnd b - a * b) <= / 16).
  { replace (rnd a * rnd b - a * b) with (rnd a * (rnd b - b) + (rnd a - a) * b) by ring. eapply Rle_trans; [ apply Rabs_triang | ].
    pose proof (abs_mul _ _ _ _ A1 B2). pose proof (abs_mul _ _ _ _ A2 H2). lra. }
  assert (E4 : Rabs (rnd c * rnd d - c * d) <= / 2 + / 32).
  { replace (rnd c * rnd d - c * d) with (rnd c * (rnd d - d) + (rnd c - c) * d) by ring. eapply Rle_trans; [ apply Rabs_triang | ].
    pose proof (abs_mul _ _ _ _ C1 D2). pose proof (abs_mul _ _ _ _ C2 H4). lra. }
  apply Rabs_le_inv in E1, E2, E3, E4. clear - EE E1 E2 E3 E4 FS VS.
  assert (R1 : bpow radix2 (-10) = / 1024) by (cbn; lra).
  assert (G : rnd (bpow radix2 (-10)) = bpow radix2 (-10)) by (apply round_generic; [ apply valid_rnd_N | apply generic_format_bpow; unfold SpecFloat.fexp, SpecFloat.emin; lia ]).
  assert (Gn : rnd (- bpow radix2 (-10)) = - bpow radix2 (-10)) by (apply round_generic; [ apply valid_rnd_N | apply generic_format_opp, generic_format_bpow; unfold SpecFloat.fexp, SpecFloat.emin; lia ]).
  split; intro L; apply cmp_R; [ exact FS | exact (proj1 f0_v) | | exact FS | exact (proj1 f0_v) | ]; rewrite (proj2 f0_v), VS.
  - assert (bpow radix2 (-10) <= rnd (rnd (rnd a * rnd b) - rnd (rnd c * rnd d))) by (rewrite <- G at 1; apply rnd_mono; lra). lra.
  - assert (rnd (rnd (rnd a * rnd b) - rnd (rnd c * rnd d)) <= - bpow radix2 (-10)) by (rewrite <- Gn; apply rnd_mono; lra). lra.
Qed.

(* ---- 3. three edges, one projection ---- *)
Definition area (y1 w1 y2 w2 y3 w3 : Z) : Z := y1 * w2 - w1 * y2 + (y2 * w3 - w2 * y3) + (y3 * w1 - w3 * y1).
Definition side (L : R) (p w1 w2 w3 : R) : Prop := 0 < L /\ 10 * L <= 8192 /\
  ((L <= w1 - p <= 10 * L /\ L <= w2 - p <= 10 * L /\ L <= w3 - p <= 10 * L) \/ (L <= p - w1 <= 10 * L /\ L <= p - w2 <= 10 * L /\ L <= p - w3 <= 10 * L)).
Definition isi (f : float32) (z : Z) : Prop := bk 15 f /\ R2 f = IZR z.
Definition c512 (a b : R) : Prop := Rabs (a - b) <= 512.
Lemma drop : forall y p f1 g1 f2 g2 f3 g3 y1 w1 y2 w2 y3 w3 L, bk 15 y -> bk 15 p ->
  isi f1 y1 -> isi g1 w1 -> isi f2 y2 -> isi g2 w2 -> isi f3 y3 -> isi g3 w3 ->
  c512 (IZR y1) (R2 y) -> c512 (IZR y2) (R2 y) -> c512 (IZR y3) (R2 y) ->
  c512 (IZR y2) (IZR y1) -> c512 (IZR y3) (IZR y2) -> c512 (IZR y1) (IZR y3) ->
  c512 (IZR w2) (IZR w1) -> c512 (IZR w3) (IZR w2) -> c512 (IZR w1) (IZR w3) ->
  side L (R2 p) (IZR w1) (IZR w2) (IZR w3) -> (40 <= Z.abs (area y1 w1 y2 w2 y3 w3))%Z ->
  (Float32.cmp Cgt (xedge y p f1 g1 f2 g2) f0 || Float32.cmp Cgt (xedge y p f2 g2 f3 g3) f0 || Float32.cmp Cgt (xedge y p f3 g3 f1 g1) f0 = true)%bool
  /\ (Float32.cmp Clt (xedge y p f1 g1 f2 g2) f0 || Float32.cmp Clt (xedge y p f2 g2 f3 g3) f0 || Float32.cmp Clt (xedge y p f3 g3 f1 g1) f0 = true)%bool.
Proof.
  intros y p f1 g1 f2 g2 f3 g3 y1 w1 y2 w2 y3 w3 L By Bp (F1 & VF1) (G1 & VG1) (F2 & VF2) (G2 & VG2) (F3 & VF3) (G3 & VG3) Y1 Y2 Y3 D1 D2 D3 W1 W2 W3 (HL & HU & S) HA.
  unfold c512 in *.
  assert (N : forall w, L <= w - R2 p <= 10 * L \/ L <= R2 p - w <= 10 * L -> Rabs (w - R2 p) <= 8192) by (intros w [N | N]; apply Rabs_le; lra).
  pose proof (xedge_val y p f1 g1 f2 g2 By Bp F1 G1 F2 G2) as X1. pose proof (xedge_val y p f2 g2 f3 g3 By Bp F2 G2 F3 G3) as X2.
  pose proof (xedge_val y p f3 g3 f1 g1 By Bp F3 G3 F1 G1) as X3. rewrite VF1, VG1, VF2, VG2 in X1. rewrite VF2, VG2, VF3, VG3 in X2. rewrite VF3, VG3, VF1, VG1 in X3.
  destruct (X1 Y1 W1 ltac:(apply N; clear - S; tauto) D1) as (P1 & M1). destruct (X2 Y2 W2 ltac:(apply N; clear - S; tauto) D2) as (P2 & M2).
  destruct (X3 Y3 W3 ltac:(apply N; clear - S; tauto) D3) as (P3 & M3). clear X1 X2 X3.
  destruct (drop_r (IZR y1 - R2 y) (IZR w1 - R2 p) (IZR y2 - R2 y) (IZR w2 - R2 p) (IZR y3 - R2 y) (IZR w3 - R2 p) L HL) as (Pp & Mm).
  - destruct S as [S | S]; [ left; exact S | right; clear - S; lra ].
  - unfold ee. match goal with |- 40 <= Rabs ?e => replace e with (IZR (area y1 w1 y2 w2 y3 w3)) end.
    + rewrite <- abs_IZR. apply IZR_le. exact HA.
    + unfold area. rewrite !plus_IZR, !minus_IZR, !mult_IZR. ring.
  - rewrite !orb_true_iff. split.
    + destruct Pp as [K | [K | K]]; [ left; left; exact (P1 K) | left; right; exact (P2 K) | right; exact (P3 K) ].
    + destruct Mm as [K | [K | K]]; [ left; left; exact (M1 K) | left; right; exact (M2 K) | right; exact (M3 K) ].
Qed.

(* ---- 4. rej ---- *)
Definition sgi (i : int) (z : Z) : Prop := i = Int.repr z /\ (Z.abs z <= 20000)%Z.
Lemma sgi_f : forall i z, sgi i z -> isi (f32i i) z.
Proof.
  intros i z (-> & H). assert (S : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; change Int.min_signed with (-2147483648)%Z; change Int.max_signed with 2147483647%Z; lia).
  destruct (sm_bk (Int.repr z)) as (B & V); [ unfold sm; rewrite S; apply Z.leb_le; exact H | ]. rewrite S in V. split; assumption.
Qed.
Lemma sgi_n : forall i z, sgi i z -> isi (nw i) (- z).
Proof. intros i z (-> & H). apply sgi_f. split; [ apply Int.neg_repr | lia ]. Qed.
Record wall3 (w : wf) (x1 y1 z1 x2 y2 z2 x3 y3 z3 : Z) : Prop := {
  v_x1 : sgi (w_x1 w) x1; v_y1 : sgi (w_y1 w) y1; v_z1 : sgi (w_z1 w) z1; v_x2 : sgi (w_x2 w) x2; v_y2 : sgi (w_y2 w) y2; v_z2 : sgi (w_z2 w) z2;
  v_x3 : sgi (w_x3 w) x3; v_y3 : sgi (w_y3 w) y3; v_z3 : sgi (w_z3 w) z3;
  v_lh : exists lo hi, sgi (w_lo w) lo /\ sgi (w_hi w) hi /\ (hi - 500 <= y1 <= lo + 500 /\ hi - 500 <= y2 <= lo + 500 /\ hi - 500 <= y3 <= lo + 500)%Z
      /\ (lo <= y1 <= hi /\ lo <= y2 <= hi /\ lo <= y3 <= hi)%Z;
  v_dx : (Z.abs (x2 - x1) <= 500 /\ Z.abs (x3 - x2) <= 500 /\ Z.abs (x1 - x3) <= 500)%Z;
  v_dz : (Z.abs (z2 - z1) <= 500 /\ Z.abs (z3 - z2) <= 500 /\ Z.abs (z1 - z3) <= 500)%Z;
  v_ax : xproj w = false -> (40 <= Z.abs (area y1 x1 y2 x2 y3 x3))%Z;
  v_az : xproj w = true -> (40 <= Z.abs (area y1 z1 y2 z2 y3 z3))%Z }.
Lemma c5 : forall a b, (Z.abs (a - b) <= 512)%Z -> c512 (IZR a) (IZR b).
Proof. intros a b H. unfold c512. rewrite <- minus_IZR, <- abs_IZR. apply IZR_le. exact H. Qed.
Theorem out_rej : forall w x y z r x1 y1 z1 x2 y2 z2 x3 y3 z3 Lx Lz, wall3 w x1 y1 z1 x2 y2 z2 x3 y3 z3 -> F32 y = true -> bk 15 x -> bk 15 z ->
  side Lx (R2 x) (IZR x1) (IZR x2) (IZR x3) -> side Lz (R2 z) (IZR z1) (IZR z2) (IZR z3) -> rej w x y z r = true.
Proof.
  intros w x y z r x1 y1 z1 x2 y2 z2 x3 y3 z3 Lx Lz W Fy Bx Bz Sx Sz. destruct W as [X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 LH DX DZ AX AZ].
  destruct LH as (lo & hi & Hlo & Hhi & R1 & R2'). apply sgi_f in X1, Y1, X2, Y2, X3, Y3, Hlo, Hhi. apply sgi_n in Z1, Z2, Z3.
  unfold rej. destruct (Float32.cmp Clt y (f32i (w_lo w))) eqn:C1; [ reflexivity | ]. destruct (Float32.cmp Cgt y (f32i (w_hi w))) eqn:C2; [ reflexivity | ].
  destruct Hlo as (Bl & Vl), Hhi as (Bh & Vh).
  assert (Iy : IZR lo <= HeightInvariant.R2 y <= IZR hi).
  { rewrite <- Vl, <- Vh. split; apply Rnot_gt_le; intro K.
    - rewrite (proj2 (cmp_R Clt _ _ Fy (proj1 Bl)) K) in C1. discriminate C1.
    - rewrite (proj2 (cmp_R Cgt _ _ Fy (proj1 Bh)) K) in C2. discriminate C2. }
  assert (By : bk 15 y).
  { split; [ exact Fy | ]. destruct Bl as (_ & Bl), Bh as (_ & Bh). rewrite Vl in Bl. rewrite Vh in Bh. apply Rabs_le_inv in Bl, Bh. apply Rabs_le. lra. }
  assert (CY : forall a, (hi - 500 <= a <= lo + 500)%Z -> c512 (IZR a) (HeightInvariant.R2 y)).
  { intros a (A1 & A2). apply IZR_le in A1, A2. rewrite minus_IZR in A1. rewrite plus_IZR in A2. unfold c512. apply Rabs_le. lra. }
  destruct R1 as (Q1 & Q2 & Q3), DX as (E1 & E2 & E3), DZ as (G1 & G2 & G3).
  pose proof (CY _ Q1) as U1. pose proof (CY _ Q2) as U2. pose proof (CY _ Q3) as U3.
  assert (T1 : c512 (IZR y2) (IZR y1)) by (apply c5; lia). assert (T2 : c512 (IZR y3) (IZR y2)) by (apply c5; lia). assert (T3 : c512 (IZR y1) (IZR y3)) by (apply c5; lia).
  cbn [orb]. destruct (xproj w) eqn:XP; cbn [negb andb].
  - destruct (neg_v _ _ Bz) as (Bn & Vn).
    destruct (drop y (Float32.neg z) _ _ _ _ _ _ _ _ _ _ _ _ Lz By Bn Y1 Z1 Y2 Z2 Y3 Z3 U1 U2 U3 T1 T2 T3) as (P & M).
    + apply c5; lia.
    + apply c5; lia.
    + apply c5; lia.
    + rewrite Vn, !opp_IZR. destruct Sz as (S1 & S2 & S3). split; [ exact S1 | split; [ exact S2 | ] ]. clear - S3. destruct S3 as [S3 | S3]; [ right | left ]; lra.
    + specialize (AZ eq_refl). unfold area in *. clear - AZ. lia.
    + unfold some_edge. change (edge y z) with (xedge y (Float32.neg z)). cbv beta. rewrite P, M. destruct (Float32.cmp Cgt (w_nx w) f0); cbn [negb andb]; rewrite ?orb_true_r; reflexivity.
  - destruct (drop y x _ _ _ _ _ _ _ _ _ _ _ _ Lx By Bx Y1 X1 Y2 X2 Y3 X3 U1 U2 U3 T1 T2 T3) as (P & M);
      [ apply c5; lia | apply c5; lia | apply c5; lia | exact Sx | exact (AX eq_refl) | ].
    unfold some_xedge. cbv beta. rewrite P, M. destruct (Float32.cmp Cgt (w_nz w) f0); cbn [negb andb]; rewrite ?orb_true_r; reflexivity.
Qed.

(* ---- 5. vertices at two heights at least 40 apart ---- *)
Definition two (t b y : Z) : Prop := y = t \/ y = b.
Lemma area_two : forall t b y1 w1 y2 w2 y3 w3, (40 <= t - b)%Z -> two t b y1 -> two t b y2 -> two t b y3 ->
  area y1 w1 y2 w2 y3 w3 <> 0%Z -> (40 <= Z.abs (area y1 w1 y2 w2 y3 w3))%Z.
Proof.
  intros t b y1 w1 y2 w2 y3 w3 H Y1 Y2 Y3 N.
  assert (E : exists k, area y1 w1 y2 w2 y3 w3 = ((t - b) * k)%Z).
  { unfold area. destruct Y1 as [-> | ->], Y2 as [-> | ->], Y3 as [-> | ->];
      [ exists (0)%Z | exists (w2 - w1)%Z | exists (w1 - w3)%Z | exists (w2 - w3)%Z | exists (w3 - w2)%Z | exists (w3 - w1)%Z | exists (w1 - w2)%Z | exists (0)%Z ]; ring. }
  destruct E as (k & E). rewrite E in *. rewrite Z.abs_mul, (Z.abs_eq (t - b)) by lia. assert (1 <= Z.abs k)%Z by (destruct (Z.eq_dec k 0) as [-> | K]; [ exfalso; apply N; ring | lia ]). nia.
Qed.
