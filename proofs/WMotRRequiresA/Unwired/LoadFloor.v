(* LoadFloor.v -- the floors a lid's load builds are WMotR's: a triangle of the lid's mesh under the matrix that  *)
(* LidPlace.lidW allows (LoadAdds.load_adds names it), met by find_floor, gives a height in a slab of its own.    *)
(* FfWorld.world_data wants this of each new surface (SquishData.sq_data; AirMatch.floor_data).                   *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorBound TerrainBound WMotRLevel SquishGap SquishData SquishStart.
From SM64.Proofs.WMotRRequiresA Require Import SurfVerts SurfTov SurfObj SurfNy WallProj SurfRead SurfFull SurfAdds LoadAdds.
From SM64.Proofs.WMotRRequiresA Require ObjWorld LidPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require FlatHit.
Import ListNotations.
Local Open Scope Z_scope.
Notation LID := (shf (shorts lid_init)).
Definition rch (i : Z) : Z := Z.abs (LID (2 + 3 * i)) + Z.abs (LID (4 + 3 * i)).
Definition RCH : Z := Z.max (Z.max (rch 0) (rch 1)) (Z.max (rch 2) (rch 3)).

(* a triangle's nine coordinates, met at X, Z *)
Definition met (X Z : int) (t : vx) : Prop :=
  let r := Int.repr in edge_ok X Z (r (tx1 t)) (r (tz1 t)) (r (tx2 t)) (r (tz2 t)) = true
  /\ edge_ok X Z (r (tx2 t)) (r (tz2 t)) (r (tx3 t)) (r (tz3 t)) = true /\ edge_ok X Z (r (tx3 t)) (r (tz3 t)) (r (tx1 t)) (r (tz1 t)) = true.
Definition hgt (X Z : int) (t : vx) : float32 := plane_h X Z (nmx t) (nmy t) (nmz t) (orig (tx1 t) (ty1 t) (tz1 t) (nmx t) (nmy t) (nmz t)).

Lemma met_box : forall X Z t M, Z.abs (Int.signed X) <= 32768 -> Z.abs (Int.signed Z) <= 32768 -> 0 <= M <= 1000 ->
  (forall a, a = tx1 t \/ a = tx2 t \/ a = tx3 t -> Z.abs a <= 15000) -> (forall a, a = tz1 t \/ a = tz2 t \/ a = tz3 t -> Z.abs a <= 15000) ->
  (Z.abs (tx2 t - tx1 t) <= M /\ Z.abs (tz2 t - tz1 t) <= M) -> (Z.abs (tx3 t - tx2 t) <= M /\ Z.abs (tz3 t - tz2 t) <= M) -> (Z.abs (tx1 t - tx3 t) <= M /\ Z.abs (tz1 t - tz3 t) <= M) ->
  met X Z t -> kb t <> 0 ->
  min3 (tx1 t) (tx2 t) (tx3 t) <= Int.signed X <= max3 (tx1 t) (tx2 t) (tx3 t) /\ min3 (tz1 t) (tz2 t) (tz3 t) <= Int.signed Z <= max3 (tz1 t) (tz2 t) (tz3 t).
Proof.
  intros X Z t M HX HZ HM Bx Bz D1 D2 D3 (E1 & E2 & E3) K.
  assert (Sg : forall a, Z.abs a <= 15000 -> Int.signed (Int.repr a) = a) by (intros a H; apply Int.signed_repr; unfold Int.min_signed, Int.max_signed; cbn; lia).
  pose proof (Bx _ (or_introl eq_refl)) as X1. pose proof (Bx _ (or_intror (or_introl eq_refl))) as X2. pose proof (Bx _ (or_intror (or_intror eq_refl))) as X3.
  pose proof (Bz _ (or_introl eq_refl)) as Z1. pose proof (Bz _ (or_intror (or_introl eq_refl))) as Z2. pose proof (Bz _ (or_intror (or_intror eq_refl))) as Z3. clear Bx Bz.
  assert (G : forall a b c d, Z.abs a <= 15000 -> Z.abs b <= 15000 -> Z.abs c <= 15000 -> Z.abs d <= 15000 -> Z.abs (c - a) <= M -> Z.abs (d - b) <= M ->
    edge_ok X Z (Int.repr a) (Int.repr b) (Int.repr c) (Int.repr d) = true -> 0 <= edge_z (Int.signed X) (Int.signed Z) a b c d).
  { intros a b c d Ha Hb Hc Hd Hx Hz E. pose proof (edge_ok_z X Z (Int.repr a) (Int.repr b) (Int.repr c) (Int.repr d) 15000 1000) as L.
    rewrite (Sg a Ha), (Sg b Hb), (Sg c Hc), (Sg d Hd) in L.
    apply L; [ exact HX | exact HZ | split; discriminate | discriminate | exact Ha | exact Hb | clear - Hx HM; lia | clear - Hz HM; lia | reflexivity | exact E ]. }
  assert (G1 := G _ _ _ _ X1 Z1 X2 Z2 (proj1 D1) (proj2 D1) E1). assert (G2 := G _ _ _ _ X2 Z2 X3 Z3 (proj1 D2) (proj2 D2) E2). assert (G3 := G _ _ _ _ X3 Z3 X1 Z1 (proj1 D3) (proj2 D3) E3).
  clear G Sg E1 E2 E3.
  apply (tri_box _ _ _ _ _ _ _ _ G1 G2 G3). pose proof (edge_sum (Int.signed X) (Int.signed Z) (tx1 t) (tz1 t) (tx2 t) (tz2 t) (tx3 t) (tz3 t)) as S.
  change (kb t) with (cross_z (tx1 t) (tz1 t) (tx2 t) (tz2 t) (tx3 t) (tz3 t)) in K. clear - S G1 G2 G3 K. lia.
Qed.

Definition cov (p : Z * Z * Z) (S : slab) : bool := let '(x, y, z) := p in
  (s_x0 S <=? x - RCH) && (x + 201 + RCH <=? s_x1 S) && (s_z0 S <=? z - RCH) && (z + 1 + RCH <=? s_z1 S) && (s_y0 S <=? y - 16) && (y + 1 <=? s_y1 S)
  && (Z.abs x <=? 14000) && (Z.abs y <=? 14000) && (Z.abs z <=? 14000).
Lemma cov_vm : forallb (fun p => existsb (cov p) dyn_floors) ObjWorld.cannon_lid_xyz = true /\ RCH <= 224.
Proof. split; [ vm_compute; reflexivity | vm_compute; discriminate ]. Qed.
Lemma lid_idx : forall k, 0 <= k < 2 -> forall d, 0 <= d < 3 -> 0 <= LID (2 + 3 * 4 + (2 + (3 * k + d))) < 4.
Proof.
  intros k Hk d Hd. assert (E : k = 0 \/ k = 1) by lia. assert (F : d = 0 \/ d = 1 \/ d = 2) by lia.
  destruct E as [-> | ->]; destruct F as [-> | [-> | ->]]; vm_compute; split; congruence.
Qed.
Lemma lid_flat : flat LID 4.
Proof. intros i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia. destruct E as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity. Qed.
Lemma rch_le : forall i, 0 <= i < 4 -> 0 <= Z.abs (LID (2 + 3 * i)) + Z.abs (LID (4 + 3 * i)) <= RCH.
Proof. intros i Hi. split; [ lia | ]. fold (rch i). unfold RCH. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia. destruct E as [-> | [-> | [-> | ->]]]; lia. Qed.

Theorem lid_slab : forall x y z c Y t X Z, In (x, y, z) ObjWorld.cannon_lid_xyz -> LidPlace.lidW x y z c -> TU c (YU LID 4 1 c Y) 2 (fun i => LID (2 + 3 * 4 + i)) t -> big t ->
  Float.cmp Cgt (Float.of_single (nmy t)) k01 = true -> Z.abs (Int.signed X) <= 32768 -> Z.abs (Int.signed Z) <= 32768 -> met X Z t -> hit_in dyn_floors X Z (hgt X Z t).
Proof.
  intros x y z c Y t X Z I (C0 & C1 & C2 & C3 & C4 & C5) (_ & k & Hk & U1 & U2 & U3) B Cg HX HZ M.
  destruct cov_vm as (CV & Rm). pose proof (proj1 (forallb_forall _ _) CV _ I) as Q. cbv beta in Q. apply existsb_exists in Q as (S & IS & Q).
  unfold cov in Q. repeat (apply andb_prop in Q as (Q & ?)). repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  pose proof (lid_idx k Hk 0 ltac:(lia)) as J1. pose proof (lid_idx k Hk 1 ltac:(lia)) as J2. pose proof (lid_idx k Hk 2 ltac:(lia)) as J3. rewrite Z.add_0_r in J1.
  set (i1 := LID (2 + 3 * 4 + (2 + 3 * k))) in *. set (i2 := LID (2 + 3 * 4 + (2 + (3 * k + 1)))) in *. set (i3 := LID (2 + 3 * 4 + (2 + (3 * k + 2)))) in *. clearbody i1 i2 i3.
  assert (V : forall i a b d, 0 <= i < 4 -> YU LID 4 1 c Y i a b d -> x - RCH <= a <= x + 201 + RCH /\ z - RCH <= d <= z + 1 + RCH /\ b = fst Y /\ y - 15 <= b <= y
    /\ c 0 - RCH <= a <= c 0 + 1 + RCH).
  { intros i a b d Hi (F & G). specialize (F ltac:(lia) lid_flat). destruct (G ltac:(lia)) as ((Ga & Gb & Gd) & _). pose proof (rch_le i Hi) as R. pose proof (lid_flat i Hi) as Fl. rewrite Fl in Gb. lia. }
  destruct (V _ _ _ _ J1 U1) as (A1 & D1 & E1 & F1 & P1). destruct (V _ _ _ _ J2 U2) as (A2 & D2 & E2 & F2 & P2). destruct (V _ _ _ _ J3 U3) as (A3 & D3 & E3 & F3 & P3). clear V U1 U2 U3.
  assert (Ka : ka t = 0) by (unfold ka; rewrite E1, E2, E3; ring). assert (Kc : kc t = 0) by (unfold kc; rewrite E1, E2, E3; ring).
  assert (Kb : B22 (kb t)) by (unfold kb; apply (cross_22 897); lia).
  unfold big in B. rewrite Ka, Kc in B. unfold hgt. unfold nmx, nmy, nmz in *. rewrite Ka, Kc in *.
  assert (K0 : kb t <> 0) by (intros K; rewrite K in B; vm_compute in B; discriminate B).
  destruct (FlatHit.flat_hit X Z (tx1 t) (ty1 t) (tz1 t) (kb t) HX HZ ltac:(lia) ltac:(lia) ltac:(lia) Kb B Cg) as (Fh & Lo & Hi).
  destruct (met_box X Z t 500 HX HZ ltac:(lia) ltac:(intros a [-> | [-> | ->]]; lia) ltac:(intros a [-> | [-> | ->]]; lia) ltac:(lia) ltac:(lia) ltac:(lia) M K0) as (Bx & Bz).
  split; [ exact Fh | ]. exists S. split; [ exact IS | ].
  assert (MM : forall lo hi a b d v, min3 a b d <= v <= max3 a b d -> lo <= a <= hi -> lo <= b <= hi -> lo <= d <= hi -> lo <= v <= hi) by (clear; unfold min3, max3; intros; lia).
  pose proof (MM _ _ _ _ _ _ Bx A1 A2 A3) as RX. pose proof (MM _ _ _ _ _ _ Bz D1 D2 D3) as RZ. clear MM Bx Bz M.
  split; [ lia | split; [ lia | ] ].
  assert (T1 : (IZR (s_y0 S) <= IZR (ty1 t) - 1)%R) by (rewrite <- minus_IZR; apply IZR_le; lia). assert (T2 : (IZR (ty1 t) + 1 <= IZR (s_y1 S))%R) by (rewrite <- plus_IZR; apply IZR_le; lia).
  split; lra.
Qed.
