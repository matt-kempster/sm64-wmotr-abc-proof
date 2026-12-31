(* LoadData.v -- FfWorld.world_data's floor_data and sq_data across a load (LoadAdds.load_adds), for any mesh.                       *)
(*   data_load   Tv is what the load says of a new triangle; HF, HC put its floor and its ceiling hits in the dynamic slabs        *)
(*   lid_data    HF, HC for a live lid: LoadFloor.lid_slab, and its triangles are never ceilings (SurfWind.wind)                   *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From Flocq Require Import Raux.
From SM64.Generated Require surface_load surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps PoleFloat FloorList FloorBound FloorHeight TerrainBound CeilPair AirMatch WMotRLevel SquishGap SquishData.
From SM64.Proofs.WMotRRequiresA Require ObjWorld LidPlace PoolData.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfVerts SurfWind SurfTov SurfRead SurfFloat SurfObj SurfNy WallProj SurfWhich SurfFull SurfPut SurfAdds LoadAdds LidSurf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LoadWff LoadFloor.
From SM64.Proofs.WMotRRequiresA.Unwired Require FlatHit LoadWind.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
#[local] Transparent Float.cmp Float.compare Float.neg Float.of_single.
Module OW := ObjWorld.
Module SL := surface_load.

Definition cmet (X Z : int) (t : vx) : Prop :=
  let r := Int.repr in cedge_ok X Z (r (tx1 t)) (r (tz1 t)) (r (tx2 t)) (r (tz2 t)) = true
  /\ cedge_ok X Z (r (tx2 t)) (r (tz2 t)) (r (tx3 t)) (r (tz3 t)) = true /\ cedge_ok X Z (r (tx3 t)) (r (tz3 t)) (r (tx1 t)) (r (tz1 t)) = true.
Definition floor_in_slab (Tv : vx -> Prop) : Prop := forall t X Z, Tv t -> big t -> tcls t = 0 -> Z.abs (Int.signed X) <= 32768 -> Z.abs (Int.signed Z) <= 32768 ->
  met X Z t -> hit_in dyn_floors X Z (hgt X Z t) /\ wmotr_floor (R2 (hgt X Z t)).
Definition ceil_in_slab (Tv : vx -> Prop) : Prop := forall t X Z, Tv t -> big t -> tcls t = 1 -> Z.abs (Int.signed X) <= 32768 -> Z.abs (Int.signed Z) <= 32768 ->
  cmet X Z t -> hit_in dyn_ceils X Z (hgt X Z t).

Lemma slab_vm : forallb (fun S => (-16384 <=? s_y0 S) && (s_y1 S <=? 16384)) dyn_floors = true.
Proof. vm_compute. reflexivity. Qed.
Lemma slab_floor : forall X Z h, hit_in dyn_floors X Z h -> F32 h = true /\ (Rabs (R2 h) <= 16384)%R.
Proof.
  intros X Z h (F & S & IS & _ & _ & A & B). split; [ exact F | ].
  pose proof (proj1 (forallb_forall _ _) slab_vm S IS) as Q. cbv beta in Q. rewrite andb_true_iff, !Z.leb_le in Q. destruct Q as (Q1 & Q2).
  apply IZR_le in Q1, Q2. apply Rabs_le. lra.
Qed.
Lemma s16_abs : forall i, s16v (Vint i) -> Z.abs (Int.signed i) <= 32768.
Proof.
  intros i (j & E & S). injection E as <-. rewrite <- S. pose proof (Int.sign_ext_range 16 i ltac:(cbn; lia)) as R. change (two_p (16 - 1)) with 32768 in R. lia.
Qed.

Section S.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Notation sf i := (Vptr P (Ptrofs.repr (S0 + 48 * i))).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Variables (X : reg) (m m1 : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z) (Tv : vx -> Prop).
Hypothesis NX : forall z, ~ X P z.
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' obj c.
Hypothesis Ad : adds ge P no so bdp Tv m m1 a a'.

Lemma cell : forall id bp q z x hd' s, In id part_ids -> Genv.find_symbol ge id = Some bp -> 0 <= z < 16 -> 0 <= x < 16 -> 0 <= q < 3 ->
  Mem.loadv Mint32 m1 (Vptr bp (Ptrofs.repr (384 * z + 24 * x + 8 * q))) = Some hd' -> on_list m1 hd' s ->
  (exists hd i, Mem.loadv Mint32 m (Vptr bp (Ptrofs.repr (384 * z + 24 * x + 8 * q))) = Some hd /\ on_list m hd s /\ 0 <= i < a /\ s = sf i)
  \/ exists i t, 0 <= i < 2300 /\ s = sf i /\ tri P so m1 i t (fl8 (twfl t)) /\ tcls t = q /\ Tv t.
Proof using LY Hn Ha L Gr Ad.
  intros id bp q z x hd' s Hi Hs Hz Hx Hq Lh O. cbn [Mem.loadv] in *.
  assert (E : Ptrofs.unsigned (Ptrofs.repr (384 * z + 24 * x + 8 * q)) = 384 * z + 24 * x + 8 * q) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite E in *. pose proof Gr as [_ _ _ _ St _ _].
  destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ St id bp _ hd' (conj Hi Hs) Lh) as (ns & ss & K & _ & J).
  destruct (ad_on _ _ _ _ _ _ _ _ _ _ Ad id bp _ s (conj Hi Hs) (ex_intro _ hd' (ex_intro _ ns (ex_intro _ ss (conj Lh (conj K (on_nl _ _ (lay0 no so LY) _ _ _ _ K s O)))))))
    as [(hd & ns0 & ss0 & L0 & K0 & I0) | (_ & i & t & cx & cz & Hia & Es & T & (Cx & Cz & _) & Ez & HT)].
  - left. destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L id bp _ hd (conj Hi Hs) L0) as (ns1 & ss1 & K1 & _ & J1). destruct (nl_det _ _ _ _ _ _ K0 _ _ K1) as (-> & ->).
    destruct (J1 s I0) as (i & Hia & Es). exists hd, i. exact (conj L0 (conj (nl_on _ _ (lay0 no so LY) _ _ _ _ K0 _ I0) (conj Hia Es))).
  - right. exists i, t. pose proof (cls_rng (nmy t)) as R. fold (tcls t) in R. split; [ lia | split; [ exact Es | split; [ exact T | split; [ lia | exact HT ] ] ] ].
Qed.
Lemma sf_d : forall i d, 0 <= i < 2300 -> 0 <= d <= 44 -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)) = S0 + 48 * i + d.
Proof using LY.
  intros i d Hi Hd. pose proof (lay no so LY) as Hl.
  rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia.
Qed.
Lemma new_hit : forall i t f xv zv h, 0 <= i < 2300 -> tri P so m1 i t f -> ffl_hit16 m1 (sf i) xv zv h ->
  exists X0 Z0, xv = Vint X0 /\ zv = Vint Z0 /\ Z.abs (Int.signed X0) <= 32768 /\ Z.abs (Int.signed Z0) <= 32768 /\ met X0 Z0 t /\ h = hgt X0 Z0 t.
Proof using LY.
  intros i t f xv zv h Hi T ((bs & os & X0 & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & E & -> & -> & H) & Sx & Sz).
  assert (Eb : bs = P /\ os = Ptrofs.repr (S0 + 48 * i)) by (split; congruence). destruct Eb as (-> & ->). cbn [Mem.loadv] in H. rewrite !(sf_d i _ Hi) in H by lia.
  destruct T as [T1 _ T3 T4 _ T6 T7 _ T9 Nx Ny Nz _ _ _ Oo]. unfold wd in *.
  rewrite T1, T3, T4, T6, T7, T9, Nx, Ny, Nz, Oo in H. destruct H as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & G1 & G2 & G3 & _ & Eh).
  injection E1 as <-. injection E2 as <-. injection E3 as <-. injection E4 as <-. injection E5 as <-. injection E6 as <-. injection E7 as <-. injection E8 as <-. injection E9 as <-. injection E10 as <-.
  exists X0, Z0. split; [ reflexivity | split; [ reflexivity | split; [ exact (s16_abs _ Sx) | split; [ exact (s16_abs _ Sz) | split; [ exact (conj G1 (conj G2 G3)) | exact Eh ] ] ] ] ].
Qed.
Lemma new_chit : forall i t f X0 Z0 h, 0 <= i < 2300 -> tri P so m1 i t f -> fcl_hit16 m1 (sf i) (Vint X0) (Vint Z0) h ->
  Z.abs (Int.signed X0) <= 32768 /\ Z.abs (Int.signed Z0) <= 32768 /\ cmet X0 Z0 t /\ h = hgt X0 Z0 t.
Proof using LY.
  intros i t f X1 Z1 h Hi T ((bs & os & X0 & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & E & Ex & Ez & H) & Sx & Sz). injection Ex as <-. injection Ez as <-.
  assert (Eb : bs = P /\ os = Ptrofs.repr (S0 + 48 * i)) by (split; congruence). destruct Eb as (-> & ->). cbn [Mem.loadv] in H. rewrite !(sf_d i _ Hi) in H by lia.
  destruct T as [T1 _ T3 T4 _ T6 T7 _ T9 Nx Ny Nz _ _ _ Oo]. unfold wd in *.
  rewrite T1, T3, T4, T6, T7, T9, Nx, Ny, Nz, Oo in H. destruct H as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & G1 & G2 & G3 & _ & Eh).
  injection E1 as <-. injection E2 as <-. injection E3 as <-. injection E4 as <-. injection E5 as <-. injection E6 as <-. injection E7 as <-. injection E8 as <-. injection E9 as <-. injection E10 as <-.
  split; [ exact (s16_abs _ Sx) | split; [ exact (s16_abs _ Sz) | split; [ exact (conj G1 (conj G2 G3)) | exact Eh ] ] ].
Qed.
Notation old := (old_ld ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo X m m1 n n' a a' obj c NX Hn Ha L Gr).
Lemma old_hit : forall i xv zv h, 0 <= i < a -> ffl_hit16 m1 (sf i) xv zv h -> ffl_hit16 m (sf i) xv zv h.
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr.
  intros i xv zv h Hi ((bs & os & X0 & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & E & R) & S). split; [ | exact S ].
  assert (Eb : bs = P /\ os = Ptrofs.repr (S0 + 48 * i)) by (split; congruence). destruct Eb as (-> & ->).
  exists P, (Ptrofs.repr (S0 + 48 * i)), X0, Z0, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. rewrite !(old i _ _ Hi) in R by (cbn [size_chunk]; lia). exact (conj eq_refl R).
Qed.
Lemma old_chit : forall i xv zv h, 0 <= i < a -> fcl_hit16 m1 (sf i) xv zv h -> fcl_hit16 m (sf i) xv zv h.
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr.
  intros i xv zv h Hi ((bs & os & X0 & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & E & R) & S). split; [ | exact S ].
  assert (Eb : bs = P /\ os = Ptrofs.repr (S0 + 48 * i)) by (split; congruence). destruct Eb as (-> & ->).
  exists P, (Ptrofs.repr (S0 + 48 * i)), X0, Z0, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. rewrite !(old i _ _ Hi) in R by (cbn [size_chunk]; lia). exact (conj eq_refl R).
Qed.
Lemma old_flag : forall i, 0 <= i < a -> stat_flag m (sf i) -> stat_flag m1 (sf i).
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr.
  intros i Hi S f (bs & os & E & Q). apply S. exists P, (Ptrofs.repr (S0 + 48 * i)). split; [ reflexivity | ].
  assert (Eb : bs = P /\ os = Ptrofs.repr (S0 + 48 * i)) by (split; congruence). destruct Eb as (-> & ->).
  rewrite <- (old i Mint8signed SF_FLAGS Hi ltac:(unfold SF_FLAGS; lia) ltac:(unfold SF_FLAGS; cbn [size_chunk]; lia)). exact Q.
Qed.

Theorem data_load : floor_in_slab Tv -> ceil_in_slab Tv -> floor_data ge m -> sq_data ge m -> floor_data ge m1 /\ sq_data ge m1.
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr Ad.
  intros HF HC FD (SF & SC).
  assert (FC : forall hd s, floor_head ge m1 hd -> on_list m1 hd s -> (exists hd0 i, floor_head ge m hd0 /\ on_list m hd0 s /\ 0 <= i < a /\ s = sf i)
    \/ exists i t, 0 <= i < 2300 /\ s = sf i /\ tri P so m1 i t (fl8 (twfl t)) /\ tcls t = 0 /\ Tv t).
  { intros hd s (id & bp & z & x & Hi & Hs & Hz & Hx & Lh) O. replace (384 * z + 24 * x) with (384 * z + 24 * x + 8 * 0) in Lh by lia.
    destruct (cell id bp 0 z x hd s Hi Hs Hz Hx ltac:(lia) Lh O) as [(hd0 & i & L0 & O0 & R) | R]; [ left | right; exact R ].
    replace (384 * z + 24 * x + 8 * 0) with (384 * z + 24 * x) in L0 by lia. exists hd0, i. split; [ exists id, bp, z, x; auto 8 | exact (conj O0 R) ]. }
  assert (CC : forall hd s, ceil_head ge m1 hd -> on_list m1 hd s -> (exists hd0 i, ceil_head ge m hd0 /\ on_list m hd0 s /\ 0 <= i < a /\ s = sf i)
    \/ exists i t, 0 <= i < 2300 /\ s = sf i /\ tri P so m1 i t (fl8 (twfl t)) /\ tcls t = 1 /\ Tv t).
  { intros hd s (id & bp & z & x & Hi & Hs & Hz & Hx & Lh) O. replace (384 * z + 24 * x + 8) with (384 * z + 24 * x + 8 * 1) in Lh by lia.
    destruct (cell id bp 1 z x hd s Hi Hs Hz Hx ltac:(lia) Lh O) as [(hd0 & i & L0 & O0 & R) | R]; [ left | right; exact R ].
    replace (384 * z + 24 * x + 8 * 1) with (384 * z + 24 * x + 8) in L0 by lia. exists hd0, i. split; [ exists id, bp, z, x; auto 8 | exact (conj O0 R) ]. }
  split; [ | split ].
  - intros h (hd & s & xv & zv & H & O & Hh). destruct (FC hd s H O) as [(hd0 & i & H0 & O0 & Hi & ->) | (i & t & Hi & -> & T & Cl & HT)].
    + apply FD. exists hd0, (sf i), xv, zv. exact (conj H0 (conj O0 (old_hit i xv zv h Hi Hh))).
    + destruct (new_hit i t _ xv zv h Hi T Hh) as (X0 & Z0 & _ & _ & Bx & Bz & M & ->). destruct (HF t X0 Z0 HT (t_big _ _ _ _ _ _ T) Cl Bx Bz M) as (HI & WF). destruct (slab_floor X0 Z0 _ HI) as (F & A). exact (conj F (conj A WF)).
  - intros hd s X0 Z0 h H O Hh. destruct (FC hd s H O) as [(hd0 & i & H0 & O0 & Hi & ->) | (i & t & Hi & -> & T & Cl & HT)].
    + destruct (SF hd0 (sf i) X0 Z0 h H0 O0 (old_hit i _ _ h Hi Hh)) as [(A & B) | B]; [ left; exact (conj (old_flag i Hi A) B) | right; exact B ].
    + right. destruct (new_hit i t _ _ _ h Hi T Hh) as (X1 & Z1 & Ex & Ez & Bx & Bz & M & ->). injection Ex as <-. injection Ez as <-.
      exact (proj1 (HF t X0 Z0 HT (t_big _ _ _ _ _ _ T) Cl Bx Bz M)).
  - intros hd s X0 Z0 h H O Hh. destruct (CC hd s H O) as [(hd0 & i & H0 & O0 & Hi & ->) | (i & t & Hi & -> & T & Cl & HT)].
    + destruct (SC hd0 (sf i) X0 Z0 h H0 O0 (old_chit i _ _ h Hi Hh)) as [(A & B) | B]; [ left; exact (conj (old_flag i Hi A) B) | right; exact B ].
    + right. destruct (new_chit i t _ _ _ h Hi T Hh) as (Bx & Bz & M & ->). exact (HC t X0 Z0 HT (t_big _ _ _ _ _ _ T) Cl Bx Bz M).
Qed.
End S.

Lemma cls0 : forall ny, cls ny = 0 -> Float.cmp Cgt (Float.of_single ny) k01 = true.
Proof. intros ny H. unfold cls in H. destruct (Float.cmp Cgt _ _); [ reflexivity | ]. destruct (Float.cmp Clt _ _); discriminate H. Qed.
Lemma cls1 : forall ny, cls ny = 1 -> Float.cmp Clt (Float.of_single ny) (Float.neg k01) = true.
Proof. intros ny H. unfold cls in H. destruct (Float.cmp Cgt _ _); [ discriminate H | ]. destruct (Float.cmp Clt _ _); [ reflexivity | discriminate H ]. Qed.
(* a flat triangle whose z-x determinant is positive faces up *)
Lemma up_b : forall b, B22 b -> 1 <= b -> Float.cmp Clt (Float.of_single (Float32.sqrt (sumsq 0 b 0))) dtiny = false -> Float.cmp Clt (Float.of_single (nrm 0 b 0 b)) (Float.neg k01) = false.
Proof.
  intros b B H1 H. assert (B0 : B22 0) by (unfold B22; lia).
  destruct (FlatHit.recip_ok 0 b 0 B0 B B0 H) as (Fg & Rg). destruct (FlatHit.flat_nrm b B H) as (_ & Fn & _). destruct (sgl _ Fn) as (V & G). destruct k01_v as (Fk & K1 & _).
  unfold Float.cmp, Float.compare. rewrite Binary.Bcompare_correct; [ | exact G | unfold Float.neg; rewrite Binary.is_finite_Bopp; exact Fk ]. rewrite V.
  unfold Float.neg. rewrite Binary.B2R_Bopp. fold (D2 k01).
  assert (Q : (0 <= R2 (nrm 0 b 0 b))%R).
  { destruct (si_val b B) as (Fb & Vb). apply IZR_le in H1. assert (HB : (IZR b <= 4194304)%R) by (unfold B22 in B; apply IZR_le; lia).
    assert (P : (0 <= IZR b * R2 (recip (Float32.sqrt (sumsq 0 b 0))) <= 4194304)%R) by nra.
    unfold nrm. destruct (FlatHit.mul_v (si b) _ Fb Fg) as (_ & E).
    { rewrite Vb. pose proof (rnd_ge_int _ 0 ltac:(lia) (proj1 P)) as R0.
      pose proof (rnd_le_int _ 4194304 ltac:(lia) (proj2 P)) as R1.
      apply Rabs_le.
      lra. }
    rewrite E, Vb. exact (rnd_ge_int _ 0 ltac:(lia) (proj1 P)). }
  destruct (Rcompare_spec (R2 (nrm 0 b 0 b)) (- D2 k01)) as [M | M | M]; [ exfalso; lra | reflexivity | reflexivity ].
Qed.

Lemma ylid_vm : forallb (fun p => let '(_, y, _) := p in existsb (fun q => (fst q =? y - 15) && (y <=? snd q)) object_floor_ranges && (Z.abs y <=? 14000)
  && forallb (fun j => FlatHit.ex_ok (y - Z.of_nat j)) (seq 0 16)) OW.cannon_lid_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Section LID.
Variables (x y z : Z) (c : Z -> Z) (Y : Z * trn).
Hypothesis I : In (x, y, z) OW.cannon_lid_xyz.
Hypothesis W : LidPlace.lidW x y z c.
Notation Tl := (TU c (YU LID 4 1 c Y) 2 (fun i => LID (2 + 3 * 4 + i))).
Lemma lid_rng : -14000 <= x <= 14000 /\ -14000 <= z <= 14000.
Proof using I. pose proof (proj1 (forallb_forall _ _) (proj1 cov_vm) _ I) as Q. cbv beta in Q. apply existsb_exists in Q as (S & _ & Q). unfold cov in Q. rewrite !andb_true_iff, !Z.leb_le in Q. lia. Qed.
Lemma lid_flat3 : forall t, Tl t -> ka t = 0 /\ kc t = 0 /\ B22 (kb t) /\ Z.abs (tx1 t) <= 20000 /\ Z.abs (tz1 t) <= 20000 /\ y - 15 <= ty1 t <= y.
Proof using I W.
  intros t (_ & k & Hk & U1 & U2 & U3). pose proof lid_rng as Rg. destruct W as (C0 & C1 & C2 & C3 & C4 & C5).
  pose proof (lid_idx k Hk 0 ltac:(lia)) as J1. pose proof (lid_idx k Hk 1 ltac:(lia)) as J2. pose proof (lid_idx k Hk 2 ltac:(lia)) as J3. replace (2 + (3 * k + 0)) with (2 + 3 * k) in J1 by lia.
  set (i1 := LID (2 + 3 * 4 + (2 + 3 * k))) in *. set (i2 := LID (2 + 3 * 4 + (2 + (3 * k + 1)))) in *. set (i3 := LID (2 + 3 * 4 + (2 + (3 * k + 2)))) in *. clearbody i1 i2 i3.
  destruct U1 as (F1 & G1), U2 as (F2 & G2), U3 as (F3 & G3). specialize (F1 ltac:(lia) lid_flat). specialize (F2 ltac:(lia) lid_flat). specialize (F3 ltac:(lia) lid_flat).
  destruct (G1 ltac:(lia)) as ((A1 & B1 & D1) & _). destruct (G2 ltac:(lia)) as ((A2 & _ & D2) & _). destruct (G3 ltac:(lia)) as ((A3 & _ & D3) & _). clear G1 G2 G3.
  pose proof (rch_le i1 J1) as R1. pose proof (rch_le i2 J2) as R2. pose proof (rch_le i3 J3) as R3. pose proof (proj2 cov_vm) as Rm. rewrite (lid_flat i1 J1) in B1.
  split; [ unfold ka; rewrite F1, F2, F3; ring | split; [ unfold kc; rewrite F1, F2, F3; ring | split; [ unfold kb; apply (cross_22 897); lia | lia ] ] ].
Qed.
Lemma lid_y : exists u, In (y - 15, u) object_floor_ranges /\ y <= u /\ Z.abs y <= 14000 /\ forall v, y - 15 <= v <= y -> FlatHit.ex_ok v = true.
Proof using I.
  pose proof (proj1 (forallb_forall _ _) ylid_vm _ I) as Q. cbv beta in Q. apply andb_prop in Q as (Q & Ex). apply andb_prop in Q as (Q & B). apply Z.leb_le in B. apply existsb_exists in Q as ((l & u) & J & Q). cbn [fst snd] in Q.
  rewrite andb_true_iff, Z.eqb_eq, Z.leb_le in Q. destruct Q as (-> & Q). exists u. split; [ exact J | split; [ exact Q | split; [ exact B | ] ] ].
  intros v Hv.
  assert (Iv : In (Z.to_nat (y - v)) (seq 0 16)).
  { apply in_seq. lia. }
  pose proof (proj1 (forallb_forall _ _) Ex _ Iv) as K. cbv beta in K. rewrite Z2Nat.id in K by lia. replace (y - (y - v)) with v in K by lia. exact K.
Qed.
Theorem lid_floor : floor_in_slab Tl.
Proof using I W.
  intros t X Z T B C HX HZ M. split; [ exact (lid_slab x y z c Y t X Z I W T B (cls0 _ C) HX HZ M) | ].
  destruct (lid_flat3 t T) as (Ka & Kc & Kb & Bx & Bz & By). destruct lid_y as (u & J & Yu & Ya & Ex). apply cls0 in C. unfold big in B. unfold hgt, nmx, nmy, nmz in *. rewrite Ka, Kc in *.
  pose proof (FlatHit.flat_exact X Z (tx1 t) (ty1 t) (tz1 t) (kb t) HX HZ ltac:(lia) ltac:(lia) ltac:(lia) Kb (Ex _ By) B C) as (_ & E).
  right. exists (y - 15), u. split; [ exact J | ]. rewrite E. split; apply IZR_le; lia.
Qed.
Theorem lid_ceil : ceil_in_slab Tl.
Proof using I W.
  intros t X Z T B C _ _ _. exfalso. destruct (lid_flat3 t T) as (Ka & Kc & Kb & _). destruct T as (_ & k & Hk & U1 & U2 & U3). pose proof lid_rng as Rg. destruct W as (C0 & C1 & C2 & C3 & C4 & C5).
  pose proof (proj1 (forallb_forall _ _) LoadWind.lid_ok (Z.to_nat k) ltac:(apply in_seq; lia)) as Q. cbv beta in Q. rewrite Z2Nat.id in Q by lia. apply andb_prop in Q as (Q & Mk). apply Z.ltb_lt in Mk.
  pose proof (lid_idx k Hk 0 ltac:(lia)) as J1. pose proof (lid_idx k Hk 1 ltac:(lia)) as J2. pose proof (lid_idx k Hk 2 ltac:(lia)) as J3.
  unfold LoadWind.tri_ok, LoadWind.reach, LoadWind.same, LoadWind.mk in Q, Mk.
  replace (2 + 3 * k) with (2 + (3 * k + 0)) in U1 by lia. unfold LoadWind.ix in Q, Mk.
  set (i1 := LID (2 + 3 * 4 + (2 + (3 * k + 0)))) in *. set (i2 := LID (2 + 3 * 4 + (2 + (3 * k + 1)))) in *. set (i3 := LID (2 + 3 * 4 + (2 + (3 * k + 2)))) in *. clearbody i1 i2 i3.
  destruct U1 as (F1 & G1), U2 as (F2 & G2), U3 as (F3 & G3). specialize (F1 ltac:(lia) lid_flat). specialize (F2 ltac:(lia) lid_flat). specialize (F3 ltac:(lia) lid_flat).
  destruct (G1 ltac:(lia)) as ((A1 & _ & D1) & Gk & V1). destruct (G2 ltac:(lia)) as ((A2 & _ & D2) & _ & V2). destruct (G3 ltac:(lia)) as ((A3 & _ & D3) & _ & V3). clear G1 G2 G3.
  pose proof (rch_le i1 J1) as R1. pose proof (rch_le i2 J2) as R2. pose proof (rch_le i3 J3) as R3. pose proof (proj2 cov_vm) as Rm.
  assert (KB : 242 * 1 * 1 * Z.abs (kz (LID (2 + 3 * i1)) (LID (4 + 3 * i1)) (LID (2 + 3 * i2)) (LID (4 + 3 * i2)) (LID (2 + 3 * i3)) (LID (4 + 3 * i3))) > 8400 * 1 * 224 + 5000
    /\ 0 < kz (LID (2 + 3 * i1)) (LID (4 + 3 * i1)) (LID (2 + 3 * i2)) (LID (4 + 3 * i2)) (LID (2 + 3 * i3)) (LID (4 + 3 * i3))).
  { clear - J1 J2 J3 Q Mk. unfold LoadWind.vtx in *. replace (2 + 2 + 3 * i1) with (4 + 3 * i1) in * by lia. replace (2 + 2 + 3 * i2) with (4 + 3 * i2) in * by lia. replace (2 + 2 + 3 * i3) with (4 + 3 * i3) in * by lia.
    rewrite ?Z.add_0_r in *. split; [ | exact Mk ]. rewrite !orb_true_iff, !andb_true_iff, !Z.eqb_eq, !Z.ltb_lt in Q.
    destruct Q as [[[(E1 & E2) | (E1 & E2)] | (E1 & E2)] | ((_ & Q) & _)]; [ rewrite E1, E2 in Mk | rewrite E1, E2 in Mk | rewrite E1, E2 in Mk | lia ]; exfalso; unfold kz in Mk; lia. }
  destruct KB as (KB & KP). clear Q Mk J1 J2 J3.
  assert (HL : Z.abs (LID (2 + 3 * i1)) + Z.abs (LID (4 + 3 * i1)) <= 224 /\ Z.abs (LID (2 + 3 * i2)) + Z.abs (LID (4 + 3 * i2)) <= 224 /\ Z.abs (LID (2 + 3 * i3)) + Z.abs (LID (4 + 3 * i3)) <= 224 /\ 1 * 224 <= 1000) by lia.
  assert (HR : -20000 <= c 0 /\ c 0 + 1 <= 20001 /\ -20000 <= c 2 /\ c 2 + 1 <= 20001) by lia.
  assert (H3 : c 3 <= 1) by lia.
  revert Gk V1 V2 V3 KB KP HL. set (sh := LID). clearbody sh. intros Gk V1 V2 V3 KB KP HL.
  destruct (wind 1 c (snd Y) 224 (sh (2 + 3 * i1)) (sh (3 + 3 * i1)) (sh (4 + 3 * i1)) (sh (2 + 3 * i2)) (sh (3 + 3 * i2)) (sh (4 + 3 * i2)) (sh (2 + 3 * i3)) (sh (3 + 3 * i3)) (sh (4 + 3 * i3))
    (tx1 t) (ty1 t) (tz1 t) (tx2 t) (ty2 t) (tz2 t) (tx3 t) (ty3 t) (tz3 t) ltac:(lia) H3 Gk HR HL V1 V2 V3 KB) as (Up & _). specialize (Up KP). clear V1 V2 V3 Gk KB KP.
  change (kz _ _ _ _ _ _) with (kb t) in Up. unfold big in B. apply cls1 in C. unfold nmy in C. rewrite Ka, Kc in *. rewrite (up_b (kb t) Kb ltac:(lia) B) in C. discriminate C.
Qed.
End LID.

Lemma lst_pool : forall (ge : genv) P no so bnp bsp bna bsa bdp lo m n a, OW.pool_lay no so -> Ple (Genv.genv_next ge) P -> a <= 2300 ->
  Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp -> Genv.find_symbol ge SL._sSurfacePool = Some bsp ->
  lst ge P no so bnp bsp bna bsa bdp lo m n a -> PoolData.pool_data ge m.
Proof.
  intros ge P no so bnp bsp bna bsa bdp lo m n a LY PG Ha Snp Ssp L. pose proof (lay no so LY) as Hl. exists P, no, so.
  split; [ exact PG | split; [ exists bsp; exact (conj Ssp (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L)) | split; [ exists bnp; exact (conj Snp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L)) | ] ] ].
  unfold PoolData.NODES, PoolData.SURFS. split; [ lia | split; [ change Ptrofs.max_unsigned with 4294967295; lia | ] ].
  intros hd (id & bp & o & Hi & Hs & Lh). destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L id bp _ hd (conj Hi Hs) Lh) as (ns & ss & K & _ & J). clear Lh.
  induction K as [| o1 ns s ss nx N A B C IH]; [ constructor | ].
  destruct (J s (or_introl eq_refl)) as (i & Hia & ->). destruct (uadd no (lay0 no so LY) o1 N) as (U1 & U2). destruct (proj1 (in_np_iff no (lay0 no so LY) _) N) as (k & Hk & Ek).
  apply PoolData.sl_cons with (os := Ptrofs.repr (Ptrofs.unsigned so + 48 * i)) (nx := nx).
  - exists k. exact (conj Hk Ek).
  - exists i. split; [ unfold PoolData.SURFS; lia | apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia ].
  - cbn [Mem.loadv]. rewrite U1. exact A.
  - cbn [Mem.loadv]. rewrite U2. exact B.
  - apply IH. intros s' I. exact (J s' (or_intror I)).
Qed.
