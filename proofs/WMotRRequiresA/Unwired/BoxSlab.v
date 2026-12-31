(* BoxSlab.v -- a loaded box's top is in a floor slab and its underside in a ceiling slab.  flat_abs, cmet_box are            *)
(* FlatHit.flat_plane and LoadFloor.met_box for a normal that points down.                                                    *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Relative.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps PoleFloat FloorList FloorBound TerrainBound CeilPair WMotRLevel SquishGap SquishData SquishStart.
From SM64.Proofs.WMotRRequiresA Require Import SurfVerts SurfWind SurfTov SurfObj SurfFloat SurfNy WallProj SurfRead SurfWhich SurfFull SurfPut SurfAdds LoadAdds.
From SM64.Proofs.WMotRRequiresA Require ObjWorld LidPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadFloor LoadData.
From SM64.Proofs.WMotRRequiresA.Unwired Require FlatHit LoadWind.
Import ListNotations.
Local Open Scope R_scope.
Set Default Timeout 60.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
#[local] Transparent Float.cmp Float.compare Float.neg Float.of_single.
Import FlatHit.
Notation BOX := (shf (shorts box_init)).

Theorem flat_abs : forall X Z x y z nx ny nz, (Z.abs (Int.signed X) <= 32768)%Z -> (Z.abs (Int.signed Z) <= 32768)%Z ->
  (Z.abs x <= 32768)%Z -> (Z.abs y <= 20000)%Z -> (Z.abs z <= 32768)%Z -> fb 0 nx -> fb 0 nz -> F32 ny = true -> / 200 <= Rabs (R2 ny) <= 4194304 ->
  let h := FloorList.plane_h X Z nx ny nz (orig x y z nx ny nz) in F32 h = true /\ IZR y - 1 <= R2 h <= IZR y + 1.
Proof.
  intros X Z x y z nx ny nz HX HZ Hx Hy Hz Nx Nz Fn Bn. cbv zeta.
  pose proof (Int.repr_signed X) as EX. pose proof (Int.repr_signed Z) as EZ.
  assert (V : forall k, (Z.abs k <= 32768)%Z -> F32 (si k) = true /\ R2 (si k) = IZR k) by (intros k Hk; apply si_val; lia).
  destruct (zero_v _ Nx) as (Fx & Zx). destruct (zero_v _ Nz) as (Fz & Zz). destruct (V y ltac:(lia)) as (Fy & Vy).
  assert (HY : Rabs (IZR y) <= 20000) by (rewrite <- abs_IZR; apply IZR_le; exact Hy).
  assert (N0 : R2 ny <> 0) by (intros E; rewrite E, Rabs_R0 in Bn; lra).
  set (A := Rabs (R2 ny)) in *. set (p := R2 ny * IZR y). set (q := rnd p).
  assert (U : TB.uR <= / 1000000) by (unfold TB.uR; change (bpow radix2 (-24)) with (/ IZR 16777216); lra).
  assert (U0 : 0 <= TB.uR) by (unfold TB.uR; apply bpow_ge_0). pose proof eR_s as (E0 & E1).
  assert (Py : Rabs p <= A * 20000) by (unfold p; rewrite Rabs_mult; fold A; apply Rmult_le_compat_l; lra).
  assert (Q : Rabs (q - p) <= A * (/ 50) + / 1000000).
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
    destruct (neg_v (Float32.add (Float32.add (Float32.mul nx (si x)) (Float32.mul ny (si y))) (Float32.mul nz (si z)))) as (A' & B). rewrite A', B, W5. auto. }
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
  { replace (q / R2 ny - IZR y) with ((q - p) * / R2 ny) by (unfold p; field; exact N0). rewrite Rabs_mult, Rabs_inv. fold A.
    assert (I2 : 0 < / A <= 200) by (split; [ apply Rinv_0_lt_compat; lra | rewrite <- (Rinv_inv 200); apply Rinv_le_contravar; lra ]).
    eapply Rle_trans; [ apply Rmult_le_compat_r; [ lra | exact Q ] | ]. replace ((A * / 50 + / 1000000) * / A) with (/ 50 + / 1000000 * / A) by (field; lra). lra. }
  assert (R : Rabs (rnd (q / R2 ny) - q / R2 ny) <= / 10).
  { eapply Rle_trans; [ exact (TB.rnd_rel _) | ]. assert (B : Rabs (q / R2 ny) <= 20001) by (apply Rabs_le; apply Rabs_le_inv in Dq, HY; lra).
    pose proof (Rmult_le_compat _ _ _ _ U0 (Rabs_pos _) U B). lra. }
  apply Rabs_le_inv in Dq, R, HY.
  destruct (div_v _ ny G6 N0) as (G7 & W7); [ rewrite W6; apply Rabs_le; lra | ]. rewrite W6 in W7. rewrite W7. split; [ exact G7 | lra ].
Qed.

Local Open Scope Z_scope.
Lemma cmet_box : forall X Z t M, Z.abs (Int.signed X) <= 32768 -> Z.abs (Int.signed Z) <= 32768 -> 0 <= M <= 1000 ->
  (forall a, a = tx1 t \/ a = tx2 t \/ a = tx3 t -> Z.abs a <= 15000) -> (forall a, a = tz1 t \/ a = tz2 t \/ a = tz3 t -> Z.abs a <= 15000) ->
  (Z.abs (tx2 t - tx1 t) <= M /\ Z.abs (tz2 t - tz1 t) <= M) -> (Z.abs (tx3 t - tx2 t) <= M /\ Z.abs (tz3 t - tz2 t) <= M) -> (Z.abs (tx1 t - tx3 t) <= M /\ Z.abs (tz1 t - tz3 t) <= M) ->
  cmet X Z t -> kb t <> 0 ->
  min3 (tx1 t) (tx2 t) (tx3 t) <= Int.signed X <= max3 (tx1 t) (tx2 t) (tx3 t) /\ min3 (tz1 t) (tz2 t) (tz3 t) <= Int.signed Z <= max3 (tz1 t) (tz2 t) (tz3 t).
Proof.
  intros X Z t M HX HZ HM Bx Bz D1 D2 D3 (E1 & E2 & E3) K.
  assert (Sg : forall a, Z.abs a <= 15000 -> Int.signed (Int.repr a) = a) by (intros a H; apply Int.signed_repr; unfold Int.min_signed, Int.max_signed; cbn; lia).
  pose proof (Bx _ (or_introl eq_refl)) as X1. pose proof (Bx _ (or_intror (or_introl eq_refl))) as X2. pose proof (Bx _ (or_intror (or_intror eq_refl))) as X3.
  pose proof (Bz _ (or_introl eq_refl)) as Z1. pose proof (Bz _ (or_intror (or_introl eq_refl))) as Z2. pose proof (Bz _ (or_intror (or_intror eq_refl))) as Z3. clear Bx Bz.
  assert (G : forall a b c d, Z.abs a <= 15000 -> Z.abs b <= 15000 -> Z.abs c <= 15000 -> Z.abs d <= 15000 -> Z.abs (c - a) <= M -> Z.abs (d - b) <= M ->
    cedge_ok X Z (Int.repr a) (Int.repr b) (Int.repr c) (Int.repr d) = true -> 0 <= edge_z (Int.signed X) (Int.signed Z) c d a b).
  { intros a b c d Ha Hb Hc Hd Hx Hz E. pose proof (cedge_ok_z X Z (Int.repr a) (Int.repr b) (Int.repr c) (Int.repr d) 15000 1000) as L.
    rewrite (Sg a Ha), (Sg b Hb), (Sg c Hc), (Sg d Hd) in L.
    apply L; [ exact HX | exact HZ | split; discriminate | discriminate | exact Ha | exact Hb | clear - Hx HM; lia | clear - Hz HM; lia | reflexivity | exact E ]. }
  assert (G1 := G _ _ _ _ X1 Z1 X2 Z2 (proj1 D1) (proj2 D1) E1). assert (G2 := G _ _ _ _ X2 Z2 X3 Z3 (proj1 D2) (proj2 D2) E2). assert (G3 := G _ _ _ _ X3 Z3 X1 Z1 (proj1 D3) (proj2 D3) E3).
  clear G Sg E1 E2 E3.
  assert (C : cross_z (tx1 t) (tz1 t) (tx3 t) (tz3 t) (tx2 t) (tz2 t) = - kb t) by (unfold cross_z, kb; ring).
  pose proof (edge_sum (Int.signed X) (Int.signed Z) (tx1 t) (tz1 t) (tx3 t) (tz3 t) (tx2 t) (tz2 t)) as S.
  assert (P : 0 < cross_z (tx1 t) (tz1 t) (tx3 t) (tz3 t) (tx2 t) (tz2 t)) by (clear - S G1 G2 G3 K C; lia).
  pose proof (tri_box _ _ _ _ _ _ _ _ G3 G2 G1 P) as B. clear - B. unfold min3, max3 in *. lia.
Qed.

(* the sign of the stored normal's y *)
Lemma nrm_y : forall a b c, B22 a -> B22 b -> B22 c -> Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq a b c))) dtiny = false ->
  F32 (nrm a b c b) = true /\ (Rabs (R2 (nrm a b c b)) <= 4194304)%R /\ (0 <= b -> (0 <= R2 (nrm a b c b))%R) /\ (b <= 0 -> (R2 (nrm a b c b) <= 0)%R).
Proof.
  intros a b c A B C H. destruct (recip_ok a b c A B C H) as (Fg & Rg). unfold nrm. set (g := recip _) in *. clearbody g. destruct (si_val b B) as (Fb & Vb).
  assert (HB : (- 4194304 <= IZR b <= 4194304)%R) by (unfold B22 in B; split; apply IZR_le; lia).
  assert (HP : (- 4194304 <= IZR b * R2 g <= 4194304)%R) by nra.
  pose proof (rnd_ge_int (IZR b * R2 g) (-4194304) ltac:(lia) (proj1 HP)) as L1. pose proof (rnd_le_int (IZR b * R2 g) 4194304 ltac:(lia) (proj2 HP)) as L2.
  destruct (mul_v (si b) g Fb Fg) as (Fm & E); [ rewrite Vb; apply Rabs_le; lra | ]. rewrite E, Vb.
  split; [ exact Fm | split; [ apply Rabs_le; lra | split; intros S; apply IZR_le in S ] ].
  - apply (rnd_ge_int _ 0); [ lia | nra ].
  - apply (rnd_le_int _ 0); [ lia | nra ].
Qed.
Lemma cls0_r : forall f, F32 f = true -> cls f = 0 -> (0 < R2 f)%R.
Proof.
  intros f F C. apply cls0 in C. destruct k01_v as (Fk & K1 & _). destruct (sgl _ F) as (V & G). unfold Float.cmp, Float.compare in C. rewrite Binary.Bcompare_correct in C by assumption. rewrite V in C.
  destruct (Rcompare_spec (R2 f) (D2 k01)); try discriminate C. lra.
Qed.
Lemma cls1_r : forall f, F32 f = true -> cls f = 1 -> (R2 f <= - / 200)%R.
Proof.
  intros f F C. apply cls1 in C. pose proof k01_lo as K1. destruct k01_v as (Fk & _). destruct (sgl _ F) as (V & G). unfold Float.cmp, Float.compare in C.
  rewrite Binary.Bcompare_correct in C; [ | exact G | unfold Float.neg; rewrite Binary.is_finite_Bopp; exact Fk ]. rewrite V in C. unfold Float.neg in C. rewrite Binary.B2R_Bopp in C. fold (D2 k01) in C.
  destruct (Rcompare_spec (R2 f) (- D2 k01)); try discriminate C. lra.
Qed.

Lemma bcov : forall x y z, In (x, y, z) ObjWorld.box_xyz -> (exists S, In S dyn_floors /\ LoadWind.cov S x (y + 104) z 104 = true) /\ (exists S, In S dyn_ceils /\ LoadWind.cov S x (y + 60) z 104 = true).
Proof.
  intros x y z I. pose proof (proj1 (forallb_forall _ _) LoadWind.box_cov _ I) as Q. cbv beta iota in Q. apply andb_prop in Q as (A & B). apply existsb_exists in A, B. exact (conj A B).
Qed.
Lemma brng : forallb (fun p => let '(x, y, z) := p in (Z.abs x <=? 14000) && (Z.abs y <=? 14000) && (Z.abs z <=? 14000) && ex_ok (y + 104)
  && existsb (fun q => (fst q <=? y + 104) && (y + 104 <=? snd q)) object_floor_ranges) ObjWorld.box_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bidx : forallb (fun n => let i := BOX (2 + 3 * 8 + Z.of_nat (n + 2)) in (0 <=? i) && (i <? 8)) (seq 0 36) = true /\
  forallb (fun n => Z.abs (BOX (2 + 3 * Z.of_nat n)) + Z.abs (BOX (4 + 3 * Z.of_nat n)) <=? 52) (seq 0 8) = true
  /\ forallb (fun n => (0 <=? BOX (3 + 3 * Z.of_nat n)) && (BOX (3 + 3 * Z.of_nat n) <=? 52)) (seq 0 8) = true.
Proof. vm_compute. auto. Qed.

Lemma tv_int : forall y v, Z.abs y <= 14000 -> Z.abs v <= 100 -> tv (IZR 2) 0 (IZR y) v 0 = y + 2 * v.
Proof.
  intros y v Hy Hv. unfold tv, dt. rewrite Rmult_0_r, rnd_0, Rplus_0_r, <- mult_IZR, !rnd_IZR, <- plus_IZR, rnd_IZR by lia. rewrite Ztrunc_IZR. lia.
Qed.
Section BOXS.
Variables (x y z : Z) (c : Z -> Z) (Y : Z * trn).
Hypothesis I : In (x, y, z) ObjWorld.box_xyz.
Hypothesis W : LidPlace.boxT x y z c.
Notation Tb := (TU c (YU BOX 8 2 c Y) 12 (fun i => BOX (2 + 3 * 8 + i))).
Lemma box_rng : (Z.abs x <= 14000 /\ Z.abs y <= 14000 /\ Z.abs z <= 14000) /\ ex_ok (y + 104) = true /\ exists lo hi, In (lo, hi) object_floor_ranges /\ lo <= y + 104 <= hi.
Proof using I.
  pose proof (proj1 (forallb_forall _ _) brng _ I) as Q. cbv beta iota in Q. apply andb_prop in Q as (Q & R). apply andb_prop in Q as (Q & E). rewrite !andb_true_iff, !Z.leb_le in Q.
  apply existsb_exists in R as ((lo & hi) & J & R). cbn [fst snd] in R. rewrite andb_true_iff, !Z.leb_le in R. split; [ lia | split; [ exact E | exists lo, hi; exact (conj J R) ] ].
Qed.
Lemma bix : forall k d, 0 <= k < 12 -> 0 <= d < 3 -> 0 <= BOX (2 + 3 * 8 + (2 + (3 * k + d))) < 8.
Proof.
  intros k d Hk Hd. pose proof (proj1 (forallb_forall _ _) (proj1 bidx) (Z.to_nat (3 * k + d)) ltac:(apply in_seq; lia)) as Q. cbv beta zeta in Q.
  rewrite Nat2Z.inj_add, Z2Nat.id in Q by lia. change (Z.of_nat 2) with 2 in Q. replace (3 * k + d + 2) with (2 + (3 * k + d)) in Q by lia. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Q. exact Q.
Qed.
Lemma bvx : forall i, 0 <= i < 8 -> Z.abs (BOX (2 + 3 * i)) + Z.abs (BOX (4 + 3 * i)) <= 52 /\ 0 <= BOX (3 + 3 * i) <= 52.
Proof.
  intros i Hi. destruct bidx as (_ & A & B). pose proof (proj1 (forallb_forall _ _) A (Z.to_nat i) ltac:(apply in_seq; lia)) as P. pose proof (proj1 (forallb_forall _ _) B (Z.to_nat i) ltac:(apply in_seq; lia)) as Q.
  cbv beta in P, Q. rewrite Z2Nat.id in P, Q by lia. rewrite andb_true_iff, !Z.leb_le in Q. apply Z.leb_le in P. exact (conj P Q).
Qed.
Definition inb (a b d : Z) : Prop := x - 104 <= a <= x + 105 /\ y <= b <= y + 104 /\ z - 104 <= d <= z + 105.
Lemma box_tri : forall t, Tb t -> inb (tx1 t) (ty1 t) (tz1 t) /\ inb (tx2 t) (ty2 t) (tz2 t) /\ inb (tx3 t) (ty3 t) (tz3 t)
  /\ (kb t = 0 \/ (ka t = 0 /\ kc t = 0 /\ ty1 t = y + (if 0 <? kb t then 104 else 60))).
Proof using I W.
  intros t (_ & k & Hk & U1 & U2 & U3). destruct box_rng as ((Bx & By & Bz) & _). destruct W as (C0 & C1 & C2 & C3 & C4 & C5).
  assert (V : forall i a b d, 0 <= i < 8 -> YU BOX 8 2 c Y i a b d -> inb a b d /\ gok 2 c (snd Y) /\ LoadWind.loaded BOX 2 (snd Y) i a b d).
  { intros i a b d Hi (_ & Q). specialize (Q ltac:(lia)). destruct Q as (Q & Gk & Vt). pose proof (bvx i Hi) as R. split; [ unfold inb; lia | split; [ exact Gk | ] ].
    unfold LoadWind.loaded, LoadWind.vtx. replace (2 + 0 + 3 * i) with (2 + 3 * i) by lia. replace (2 + 1 + 3 * i) with (3 + 3 * i) by lia. replace (2 + 2 + 3 * i) with (4 + 3 * i) by lia. exact Vt. }
  replace (2 + 3 * k) with (2 + (3 * k + 0)) in U1 by lia.
  destruct (V _ _ _ _ (bix k 0 Hk ltac:(lia)) U1) as (A1 & Gk & V1). destruct (V _ _ _ _ (bix k 1 Hk ltac:(lia)) U2) as (A2 & _ & V2). destruct (V _ _ _ _ (bix k 2 Hk ltac:(lia)) U3) as (A3 & _ & V3). clear V U1 U2 U3.
  split; [ exact A1 | split; [ exact A2 | split; [ exact A3 | ] ] ].
  pose proof (proj1 (forallb_forall _ _) LoadWind.box_ok (Z.to_nat k) ltac:(apply in_seq; lia)) as Q. cbv beta in Q. rewrite Z2Nat.id in Q by lia.
  destruct (LoadWind.tri_wind BOX 8 2 c (snd Y) 52 52 30 k _ _ _ _ _ _ _ _ _ Q ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Gk ltac:(lia) V1 V2 V3) as [K | (E1 & E2 & E)]; [ left; exact K | right ].
  clear V1 V2 V3 Q. change (kz _ _ _ _ _ _) with (kb t) in E. destruct (Gk ltac:(lia)) as (_ & _ & _ & Ty & _). rewrite C4, C5 in Ty. assert (Et : t_y (snd Y) = IZR y) by lra. rewrite Et in E.
  split; [ unfold ka; rewrite E1, E2; ring | split; [ unfold kc; rewrite E1, E2; ring | ] ].
  rewrite E. destruct (0 <? kb t); rewrite tv_int by lia; lia.
Qed.
Lemma box_b22 : forall t, Tb t -> B22 (ka t) /\ B22 (kb t) /\ B22 (kc t).
Proof using I W. intros t T. destruct (box_tri t T) as (A1 & A2 & A3 & _). unfold inb in *. unfold ka, kb, kc. repeat split; apply (cross_22 897); lia. Qed.
Lemma ins : forall X Z t S h v, LoadWind.cov S x v z 104 = true -> inb (tx1 t) (ty1 t) (tz1 t) -> inb (tx2 t) (ty2 t) (tz2 t) -> inb (tx3 t) (ty3 t) (tz3 t) ->
  min3 (tx1 t) (tx2 t) (tx3 t) <= Int.signed X <= max3 (tx1 t) (tx2 t) (tx3 t) /\ min3 (tz1 t) (tz2 t) (tz3 t) <= Int.signed Z <= max3 (tz1 t) (tz2 t) (tz3 t) ->
  (IZR v - 1 <= h <= IZR v + 1)%R -> in_slab S (Int.signed X) (Int.signed Z) h.
Proof using.
  intros X Z t S h v C A1 A2 A3 M H. unfold LoadWind.cov in C. rewrite !andb_true_iff, !Z.leb_le in C. unfold inb, min3, max3 in *.
  split; [ lia | split; [ lia | ] ].
  assert (T1 : (IZR (s_y0 S) <= IZR v - 1)%R) by (rewrite <- minus_IZR; apply IZR_le; lia). assert (T2 : (IZR v + 1 <= IZR (s_y1 S))%R) by (rewrite <- plus_IZR; apply IZR_le; lia). lra.
Qed.
Theorem box_floor : floor_in_slab Tb.
Proof using I W.
  intros t X Z T B C HX HZ M. destruct (box_tri t T) as (A1 & A2 & A3 & D). destruct (box_b22 t T) as (Ba & Bb & Bc). destruct box_rng as ((Rx & Ry & Rz) & Ex & lo & hi & J & Hj).
  destruct (nrm_y _ _ _ Ba Bb Bc B) as (Fn & _ & _ & Neg). pose proof (cls0_r _ Fn C) as Pos. apply cls0 in C.
  assert (P : 0 < kb t) by (destruct (Z_lt_le_dec 0 (kb t)) as [P | P]; [ exact P | specialize (Neg P); lra ]).
  destruct D as [D | (Ka & Kc & E)]; [ lia | ]. rewrite (proj2 (Z.ltb_lt _ _) P) in E.
  assert (Bx : min3 (tx1 t) (tx2 t) (tx3 t) <= Int.signed X <= max3 (tx1 t) (tx2 t) (tx3 t) /\ min3 (tz1 t) (tz2 t) (tz3 t) <= Int.signed Z <= max3 (tz1 t) (tz2 t) (tz3 t)).
  { unfold inb in *. apply (met_box X Z t 500 HX HZ); try lia; try exact M; intros a [-> | [-> | ->]]; lia. }
  clear Neg Pos Fn. unfold big in B. unfold hgt, nmx, nmy, nmz in *. rewrite Ka, Kc, E in *.
  destruct (flat_exact X Z (tx1 t) (y + 104) (tz1 t) (kb t) HX HZ ltac:(unfold inb in *; lia) ltac:(lia) ltac:(unfold inb in *; lia) Bb Ex B C) as (Fh & Eh).
  split.
  - split; [ exact Fh | ]. destruct (proj1 (bcov _ _ _ I)) as (S & IS & CS). exists S. split; [ exact IS | ]. rewrite Eh. apply (ins X Z t S _ (y + 104) CS); [ rewrite E; exact A1 | exact A2 | exact A3 | exact Bx | lra ].
  - right. exists lo, hi. split; [ exact J | ]. rewrite Eh. split; apply IZR_le; lia.
Qed.
Theorem box_ceil : ceil_in_slab Tb.
Proof using I W.
  intros t X Z T B C HX HZ M. destruct (box_tri t T) as (A1 & A2 & A3 & D). destruct (box_b22 t T) as (Ba & Bb & Bc). destruct box_rng as ((Rx & Ry & Rz) & _).
  destruct (nrm_y _ _ _ Ba Bb Bc B) as (Fn & Un & Pos & _). pose proof (cls1_r _ Fn C) as Neg.
  assert (P : kb t < 0) by (destruct (Z_lt_le_dec (kb t) 0) as [P | P]; [ exact P | specialize (Pos P); lra ]).
  destruct D as [D | (Ka & Kc & E)]; [ lia | ]. rewrite (proj2 (Z.ltb_ge _ _) (Z.lt_le_incl _ _ P)) in E.
  assert (Bx : min3 (tx1 t) (tx2 t) (tx3 t) <= Int.signed X <= max3 (tx1 t) (tx2 t) (tx3 t) /\ min3 (tz1 t) (tz2 t) (tz3 t) <= Int.signed Z <= max3 (tz1 t) (tz2 t) (tz3 t)).
  { unfold inb in *. apply (cmet_box X Z t 500 HX HZ); try lia; try exact M; intros a [-> | [-> | ->]]; lia. }
  clear Pos C. unfold big in B. unfold hgt, nmx, nmy, nmz in *. rewrite Ka, Kc, E in *.
  destruct (flat_nrm (kb t) Bb B) as (N0 & _).
  destruct (flat_abs X Z (tx1 t) (y + 60) (tz1 t) _ _ _ HX HZ ltac:(unfold inb in *; lia) ltac:(lia) ltac:(unfold inb in *; lia) N0 N0 Fn ltac:(rewrite Rabs_left1 in * by lra; lra)) as (Fh & Eh).
  split; [ exact Fh | ]. destruct (proj2 (bcov _ _ _ I)) as (S & IS & CS). exists S. split; [ exact IS | ]. apply (ins X Z t S _ (y + 60) CS); [ rewrite E; exact A1 | exact A2 | exact A3 | exact Bx | exact Eh ].
Qed.
End BOXS.
