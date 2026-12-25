(* ======================================================================= *)
(* SquishStart (GOAL 2, 2026-12-24): SquishData.sq_data CHECKED on a       *)
(* memory.                                                                  *)
(*                                                                          *)
(* sq_data asks, of every surface on a floor list and on a ceiling list of *)
(* either partition: a hit at an s16 (x, z) lies in a slab of WMotR's own  *)
(* level data, and a static slab's surface has flag bit 0 clear.  At the   *)
(* boot state every listed surface is one the generated terrain loader     *)
(* built, so the static disjunct holds of all of them:                     *)
(*   - floors: TerrainRun.parts_ok already matches each with a decoder     *)
(*     floor triangle and bounds its plane height (TerrainBound.tri_chk);  *)
(*     new here: the x/z box (a point inside the three edges is inside the *)
(*     vertices' box) and the flag byte;                                    *)
(*   - ceilings: the mirrored statement.  find_ceil_from_list keeps the    *)
(*     points whose edge values are <= 0 and the normal points down, so    *)
(*     the floor check is run on the triangle with two vertices swapped    *)
(*     and the plane negated (csurf_ok), and tri_chk_sound_c carries it to *)
(*     the plane height the code computes with the plane as stored.         *)
(* The check runs on StartTerrain's witness memory (wchk), and StartSat    *)
(* states sq_data of goal 2's start state.                                  *)
(* ======================================================================= *)

From Coq Require Import List ZArith Reals Lia Lra QArith Qreals.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorList FloorHeight FloorBound
  TerrainBound WMotRLevel TerrainRun SquishGap CeilPair SquishData.
Import ListNotations.
Module CM := SM64.Proofs.Interp.CMem.

(* ---------------------------------------------------------------------- *)
(* 1. The ceiling's edge tests, over Z (TerrainBound.edge_ok_z mirrored).  *)
(* ---------------------------------------------------------------------- *)
Lemma cedge_ok_z : forall (X Z xi zi xj zj : int) V dm,
  (Z.abs (Int.signed X) <= 32768)%Z -> (Z.abs (Int.signed Z) <= 32768)%Z ->
  (0 <= V <= 32768)%Z -> (0 <= dm)%Z ->
  (Z.abs (Int.signed xi) <= V)%Z -> (Z.abs (Int.signed zi) <= V)%Z ->
  (Z.abs (Int.signed xj - Int.signed xi) <= dm)%Z -> (Z.abs (Int.signed zj - Int.signed zi) <= dm)%Z ->
  (2 * ((V + 32768) * dm) < 2147483648)%Z ->
  cedge_ok X Z xi zi xj zj = true ->
  (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed xj) (Int.signed zj)
               (Int.signed xi) (Int.signed zi))%Z.
Proof.
  intros X Z xi zi xj zj V dm HX HZ HV Hdm Hxi Hzi Hdx Hdz Hb E.
  unfold cedge_ok in E.
  change Int.zero with (Int.repr 0) in E.
  assert (Hmin : Int.min_signed = (-2147483648)%Z) by reflexivity.
  assert (Hmax : Int.max_signed = 2147483647%Z) by reflexivity.
  assert (S1 : Int.signed (Int.sub zi Z) = (Int.signed zi - Int.signed Z)%Z)
    by (apply signed_sub; lia).
  assert (S2 : Int.signed (Int.sub xj xi) = (Int.signed xj - Int.signed xi)%Z)
    by (apply signed_sub; lia).
  assert (S3 : Int.signed (Int.sub xi X) = (Int.signed xi - Int.signed X)%Z)
    by (apply signed_sub; lia).
  assert (S4 : Int.signed (Int.sub zj zi) = (Int.signed zj - Int.signed zi)%Z)
    by (apply signed_sub; lia).
  assert (B1 : (Z.abs ((Int.signed zi - Int.signed Z) * (Int.signed xj - Int.signed xi))
                <= (V + 32768) * dm)%Z) by (apply abs_mul_le; lia).
  assert (B2 : (Z.abs ((Int.signed xi - Int.signed X) * (Int.signed zj - Int.signed zi))
                <= (V + 32768) * dm)%Z) by (apply abs_mul_le; lia).
  assert (M1 : Int.signed (Int.mul (Int.sub zi Z) (Int.sub xj xi))
               = ((Int.signed zi - Int.signed Z) * (Int.signed xj - Int.signed xi))%Z)
    by (rewrite signed_mul; rewrite ?S1, ?S2; [ reflexivity | lia ]).
  assert (M2 : Int.signed (Int.mul (Int.sub xi X) (Int.sub zj zi))
               = ((Int.signed xi - Int.signed X) * (Int.signed zj - Int.signed zi))%Z)
    by (rewrite signed_mul; rewrite ?S3, ?S4; [ reflexivity | lia ]).
  assert (M3 : Int.signed (Int.sub (Int.mul (Int.sub zi Z) (Int.sub xj xi))
                                   (Int.mul (Int.sub xi X) (Int.sub zj zi)))
               = edge_z (Int.signed X) (Int.signed Z) (Int.signed xi) (Int.signed zi)
                        (Int.signed xj) (Int.signed zj)).
  { rewrite signed_sub; rewrite M1, M2; [ reflexivity | lia ]. }
  assert (Sw : edge_z (Int.signed X) (Int.signed Z) (Int.signed xj) (Int.signed zj)
                      (Int.signed xi) (Int.signed zi)
               = (- edge_z (Int.signed X) (Int.signed Z) (Int.signed xi) (Int.signed zi)
                        (Int.signed xj) (Int.signed zj))%Z) by (unfold edge_z; ring).
  unfold Int.lt in E. rewrite M3, Int.signed_repr in E by (rewrite Hmin, Hmax; lia).
  destruct (zlt 0 _); [ discriminate | lia ].
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. What tri_chk says about the vertices alone.                          *)
(* ---------------------------------------------------------------------- *)
Lemma tri_chk_geo : forall x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi,
  tri_chk x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi = true ->
  (0 <= Z.max (XMf x1 x2 x3) (XMf z1 z2 z3) <= 32768)%Z
  /\ (2 * ((Z.max (XMf x1 x2 x3) (XMf z1 z2 z3) + 32768) * dmf x1 z1 x2 z2 x3 z3) < 2147483648)%Z
  /\ (0 < cross_z (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2)
                  (Int.signed x3) (Int.signed z3))%Z.
Proof.
  intros x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi C. unfold tri_chk in C.
  do 3 apply andb_prop in C as [C _]. do 2 apply andb_prop in C as [C _].
  apply andb_prop in C as [C _]. apply andb_prop in C as [C HD].
  apply andb_prop in C as [C Hwrap]. apply andb_prop in C as [_ HV].
  apply Z.leb_le in HV. apply Z.ltb_lt in Hwrap. apply Z.ltb_lt in HD.
  pose proof (XMf_ge x1 x2 x3) as (_ & _ & _ & A).
  split; [ lia | split; assumption ].
Qed.

(* a point inside the three edges is inside the vertices' x/z box *)
Lemma tri_box : forall X Z x1 z1 x2 z2 x3 z3,
  (0 <= edge_z X Z x1 z1 x2 z2)%Z -> (0 <= edge_z X Z x2 z2 x3 z3)%Z ->
  (0 <= edge_z X Z x3 z3 x1 z1)%Z -> (0 < cross_z x1 z1 x2 z2 x3 z3)%Z ->
  (min3 x1 x2 x3 <= X <= max3 x1 x2 x3)%Z /\ (min3 z1 z2 z3 <= Z <= max3 z1 z2 z3)%Z.
Proof.
  intros X Z x1 z1 x2 z2 x3 z3 G1 G2 G3 GD.
  rewrite <- (edge_sum X Z) in GD.
  apply IZR_le in G1, G2, G3. apply IZR_lt in GD. rewrite !plus_IZR in GD.
  rewrite !edge_IZR in *.
  assert (B : forall a b c p1 p2 p3 pp : BinNums.Z,
     (IZR a * IZR x1 + IZR b * IZR z1 + IZR c = IZR p1)%R ->
     (IZR a * IZR x2 + IZR b * IZR z2 + IZR c = IZR p2)%R ->
     (IZR a * IZR x3 + IZR b * IZR z3 + IZR c = IZR p3)%R ->
     (IZR a * IZR X + IZR b * IZR Z + IZR c = IZR pp)%R ->
     (min3 p1 p2 p3 <= pp <= max3 p1 p2 p3)%Z).
  { intros a b c p1 p2 p3 pp E1 E2 E3 EP. split; apply le_IZR; rewrite <- EP.
    - apply (bary_ge (IZR a) (IZR b) (IZR c) _ _ _ _ _ _ _ _ _ G1 G2 G3 GD);
        rewrite ?E1, ?E2, ?E3; apply IZR_le; unfold min3; lia.
    - apply (bary_le (IZR a) (IZR b) (IZR c) _ _ _ _ _ _ _ _ _ G1 G2 G3 GD);
        rewrite ?E1, ?E2, ?E3; apply IZR_le; unfold max3; lia. }
  split.
  - apply (B 1%Z 0%Z 0%Z); auto; ring.
  - apply (B 0%Z 1%Z 0%Z); auto; ring.
Qed.

(* the three floor edge tests, over Z *)
Lemma tri_edges_f : forall (X Z x1 z1 x2 z2 x3 z3 : int) nx ny nz oo ylo yhi,
  tri_chk x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi = true ->
  Int.sign_ext 16 X = X -> Int.sign_ext 16 Z = Z ->
  edge_ok X Z x1 z1 x2 z2 = true -> edge_ok X Z x2 z2 x3 z3 = true ->
  edge_ok X Z x3 z3 x1 z1 = true ->
  (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2))%Z
  /\ (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x2) (Int.signed z2) (Int.signed x3) (Int.signed z3))%Z
  /\ (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x3) (Int.signed z3) (Int.signed x1) (Int.signed z1))%Z.
Proof.
  intros X Z x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi C SX SZ E1 E2 E3.
  destruct (tri_chk_geo _ _ _ _ _ _ _ _ _ _ _ _ C) as (HV & Hw & _).
  pose proof (s16_abs X SX) as AX. pose proof (s16_abs Z SZ) as AZ.
  pose proof (XMf_ge x1 x2 x3) as (Ax1 & Ax2 & Ax3 & _).
  pose proof (XMf_ge z1 z2 z3) as (Az1 & Az2 & Az3 & _).
  pose proof (dmf_ge x1 z1 x2 z2 x3 z3) as (D1 & D2 & D3 & D4 & D5 & D6 & D0).
  set (V := Z.max (XMf x1 x2 x3) (XMf z1 z2 z3)) in *.
  assert (Vx : (XMf x1 x2 x3 <= V)%Z) by (unfold V; lia).
  assert (Vz : (XMf z1 z2 z3 <= V)%Z) by (unfold V; lia). clearbody V.
  split; [ | split ].
  - apply (edge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
  - apply (edge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
  - apply (edge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
Qed.

(* the three ceiling edge tests, each run along the reversed edge *)
Lemma tri_edges_c : forall (X Z x1 z1 x2 z2 x3 z3 : int) nx ny nz oo ylo yhi,
  tri_chk x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi = true ->
  Int.sign_ext 16 X = X -> Int.sign_ext 16 Z = Z ->
  cedge_ok X Z x2 z2 x1 z1 = true -> cedge_ok X Z x3 z3 x2 z2 = true ->
  cedge_ok X Z x1 z1 x3 z3 = true ->
  (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2))%Z
  /\ (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x2) (Int.signed z2) (Int.signed x3) (Int.signed z3))%Z
  /\ (0 <= edge_z (Int.signed X) (Int.signed Z) (Int.signed x3) (Int.signed z3) (Int.signed x1) (Int.signed z1))%Z.
Proof.
  intros X Z x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi C SX SZ E1 E2 E3.
  destruct (tri_chk_geo _ _ _ _ _ _ _ _ _ _ _ _ C) as (HV & Hw & _).
  pose proof (s16_abs X SX) as AX. pose proof (s16_abs Z SZ) as AZ.
  pose proof (XMf_ge x1 x2 x3) as (Ax1 & Ax2 & Ax3 & _).
  pose proof (XMf_ge z1 z2 z3) as (Az1 & Az2 & Az3 & _).
  pose proof (dmf_ge x1 z1 x2 z2 x3 z3) as (D1 & D2 & D3 & D4 & D5 & D6 & D0).
  set (V := Z.max (XMf x1 x2 x3) (XMf z1 z2 z3)) in *.
  assert (Vx : (XMf x1 x2 x3 <= V)%Z) by (unfold V; lia).
  assert (Vz : (XMf z1 z2 z3 <= V)%Z) by (unfold V; lia). clearbody V.
  split; [ | split ].
  - apply (cedge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
  - apply (cedge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
  - apply (cedge_ok_z _ _ _ _ _ _ V _ AX AZ HV D0); try lia; assumption.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. TerrainBound.tri_chk_sound for a downward plane: the check on the    *)
(*    negated plane bounds the height computed with the plane as stored.   *)
(* ---------------------------------------------------------------------- *)
Local Open Scope R_scope.
Local Transparent Float32.mul Float32.add Float32.div Float32.neg.

Theorem tri_chk_sound_c : forall (X Z x1 z1 x2 z2 x3 z3 : int) nx ny nz oo ylo yhi,
  tri_chk x1 z1 x2 z2 x3 z3 (Float32.neg nx) (Float32.neg ny) (Float32.neg nz) (Float32.neg oo)
          ylo yhi = true ->
  Int.sign_ext 16 X = X -> Int.sign_ext 16 Z = Z ->
  cedge_ok X Z x2 z2 x1 z1 = true -> cedge_ok X Z x3 z3 x2 z2 = true ->
  cedge_ok X Z x1 z1 x3 z3 = true ->
  F32 (plane_h X Z nx ny nz oo) = true
  /\ IZR ylo - 1 <= R2 (plane_h X Z nx ny nz oo) <= IZR yhi + 1.
Proof.
  intros X Z x1 z1 x2 z2 x3 z3 nx ny nz oo ylo yhi C SX SZ E1 E2 E3.
  destruct (tri_edges_c _ _ _ _ _ _ _ _ _ _ _ _ _ _ C SX SZ E1 E2 E3) as (G1 & G2 & G3).
  destruct (neg_val nx) as (Nx & Fnx'). destruct (neg_val ny) as (Ny & Fny').
  destruct (neg_val nz) as (Nz & Fnz'). destruct (neg_val oo) as (No & Foo').
  unfold tri_chk in C.
  apply andb_prop in C as [C V3]. apply andb_prop in C as [C V2]. apply andb_prop in C as [C V1].
  apply andb_prop in C as [C Hedq]. apply andb_prop in C as [C HKq].
  apply andb_prop in C as [C HNYq]. apply andb_prop in C as [C HD].
  apply andb_prop in C as [C Hwrap]. apply andb_prop in C as [C HV].
  apply andb_prop in C as [C Foo]. apply andb_prop in C as [C Fnz]. apply andb_prop in C as [Fnx Fny].
  apply Z.leb_le in HV. apply Z.ltb_lt in HD.
  apply Qle_R in HKq, Hedq.
  set (XM := XMf x1 x2 x3) in *. set (ZM := XMf z1 z2 z3) in *.
  set (K := Kq XM ZM (Float32.neg nx) (Float32.neg nz) (Float32.neg oo)) in *.
  pose proof (XMf_ge x1 x2 x3) as (Ax1 & Ax2 & Ax3 & AX0). fold XM in Ax1, Ax2, Ax3, AX0.
  pose proof (XMf_ge z1 z2 z3) as (Az1 & Az2 & Az3 & AZ0). fold ZM in Az1, Az2, Az3, AZ0.
  assert (NYpos : (0 < f2q (Float32.neg ny))%Q).
  { apply Qnot_le_lt. intros Cn. apply Qle_bool_iff in Cn. rewrite Cn in HNYq. discriminate. }
  assert (NY0 : ~ (f2q (Float32.neg ny) == 0)%Q).
  { intros Ce. rewrite Ce in NYpos. discriminate. }
  apply Qlt_Rlt in NYpos. rewrite Q2R_0, (f2q_ok _ Fny) in NYpos.
  apply (vtx_ok_sound _ _ _ _ _ _ _ _ _ NY0) in V1, V2, V3.
  rewrite Q2R_div, Q2R_edQ in Hedq by exact NY0.
  assert (E1q : Q2R 1 = 1) by (unfold Q2R; simpl; lra).
  assert (E2q : Q2R 268435456 = 268435456) by (unfold Q2R; simpl; lra).
  rewrite E1q in Hedq. rewrite E2q in HKq.
  rewrite !(f2q_ok _ Fnx), !(f2q_ok _ Fny), !(f2q_ok _ Fnz), !(f2q_ok _ Foo) in V1, V2, V3.
  rewrite (f2q_ok _ Fny) in Hedq.
  pose proof (Q2R_Kq XM ZM _ _ _ Fnx Fnz Foo) as HK. fold K in HK.
  rewrite Fnx' in Fnx. rewrite Fny' in Fny. rewrite Fnz' in Fnz. rewrite Foo' in Foo.
  rewrite Nx, Ny, Nz, No in V1, V2, V3. rewrite Ny in Hedq, NYpos.
  rewrite Nx, Nz, No, !Rabs_Ropp in HK.
  pose proof (edge_sum (Int.signed X) (Int.signed Z) (Int.signed x1) (Int.signed z1)
                (Int.signed x2) (Int.signed z2) (Int.signed x3) (Int.signed z3)) as GS.
  apply IZR_le in G1, G2, G3. rewrite edge_IZR in G1, G2, G3.
  assert (GD : 0 < edge_r (IZR (Int.signed X)) (IZR (Int.signed Z)) (IZR (Int.signed x1))
                          (IZR (Int.signed z1)) (IZR (Int.signed x2)) (IZR (Int.signed z2))
               + edge_r (IZR (Int.signed X)) (IZR (Int.signed Z)) (IZR (Int.signed x2))
                          (IZR (Int.signed z2)) (IZR (Int.signed x3)) (IZR (Int.signed z3))
               + edge_r (IZR (Int.signed X)) (IZR (Int.signed Z)) (IZR (Int.signed x3))
                          (IZR (Int.signed z3)) (IZR (Int.signed x1)) (IZR (Int.signed z1))).
  { rewrite <- !edge_IZR, <- !plus_IZR, GS. apply IZR_lt. exact HD. }
  assert (BX : Rabs (IZR (Int.signed X)) <= IZR XM).
  { apply (in_tri_abs _ _ _ _ _ _ _ _ _ (fun x _ => x) (or_introl (fun _ _ => eq_refl))
             G1 G2 G3 GD); apply IZR_abs_le; assumption. }
  assert (BZ : Rabs (IZR (Int.signed Z)) <= IZR ZM).
  { apply (in_tri_abs _ _ _ _ _ _ _ _ _ (fun _ z => z) (or_intror (fun _ _ => eq_refl))
             G1 G2 G3 GD); apply IZR_abs_le; assumption. }
  assert (AA : Rabs (IZR (Int.signed X) * R2 nx) <= IZR XM * Rabs (R2 nx)).
  { rewrite Rabs_mult. apply Rmult_le_compat_r; [ apply Rabs_pos | exact BX ]. }
  assert (AB : Rabs (R2 nz * IZR (Int.signed Z)) <= IZR ZM * Rabs (R2 nz)).
  { rewrite Rabs_mult, Rmult_comm. apply Rmult_le_compat_r; [ apply Rabs_pos | exact BZ ]. }
  assert (HKs : Rabs (IZR (Int.signed X) * R2 nx) + Rabs (R2 nz * IZR (Int.signed Z)) + Rabs (R2 oo)
                <= Q2R K) by lra.
  pose proof (Rabs_pos (IZR (Int.signed X) * R2 nx)).
  pose proof (Rabs_pos (R2 nz * IZR (Int.signed Z))). pose proof (Rabs_pos (R2 oo)).
  assert (KR0 : 0 <= Q2R K) by lra.
  assert (XMb : IZR XM <= 32768) by (apply IZR_le; eapply Z.le_trans; [ apply Z.le_max_l | exact HV ]).
  assert (ZMb : IZR ZM <= 32768) by (apply IZR_le; eapply Z.le_trans; [ apply Z.le_max_r | exact HV ]).
  destruct (of_int_val X ltac:(lra)) as [RX FX].
  destruct (of_int_val Z ltac:(lra)) as [RZ FZ].
  destruct (chain_err (IZR (Int.signed X) * R2 nx) (R2 nz * IZR (Int.signed Z)) (R2 oo) (Q2R K) HKs)
    as (Hed & Hab & Hco).
  unfold plane_h.
  destruct (f32_mul_val (Float32.of_int X) nx FX Fnx) as [Ra Fa].
  { rewrite RX. apply b30_le_b100. lra. }
  destruct (f32_mul_val nz (Float32.of_int Z) Fnz FZ) as [Rb Fb].
  { rewrite RZ. apply b30_le_b100. lra. }
  rewrite RX in Ra. rewrite RZ in Rb.
  destruct (f32_add_val _ _ Fa Fb) as [Rc Fc].
  { rewrite Ra, Rb. apply b30_le_b100. lra. }
  rewrite Ra, Rb in Rc.
  destruct (f32_add_val _ oo Fc Foo) as [Rd Fd].
  { rewrite Rc. apply b30_le_b100. lra. }
  rewrite Rc in Rd.
  destruct (neg_val (Float32.add (Float32.add (Float32.mul (Float32.of_int X) nx)
                                              (Float32.mul nz (Float32.of_int Z))) oo)) as [Rn Fn].
  rewrite Fd in Fn. rewrite Rd in Rn.
  assert (Hv : forall x z,
      (x = IZR (Int.signed x1) /\ z = IZR (Int.signed z1))
      \/ (x = IZR (Int.signed x2) /\ z = IZR (Int.signed z2))
      \/ (x = IZR (Int.signed x3) /\ z = IZR (Int.signed z3)) ->
      IZR ylo - 1 + E_R (Q2R K) (- R2 ny) <= Pv (- R2 nx) (- R2 ny) (- R2 nz) (- R2 oo) x z
        <= IZR yhi + 1 - E_R (Q2R K) (- R2 ny)
      /\ - 16384 + E_R (Q2R K) (- R2 ny) <= Pv (- R2 nx) (- R2 ny) (- R2 nz) (- R2 oo) x z
        <= 16384 - E_R (Q2R K) (- R2 ny)).
  { intros x z [[-> ->]|[[-> ->]|[-> ->]]]; assumption. }
  set (D := rnd (rnd (rnd (IZR (Int.signed X) * R2 nx) + rnd (R2 nz * IZR (Int.signed Z))) + R2 oo)) in *.
  destruct (plane_real (- R2 nx) (- R2 ny) (- R2 nz) (- R2 oo) _ _ _ _ _ _ _ _ (Q2R K)
              (IZR ylo - 1) (IZR yhi + 1) NYpos KR0 G1 G2 G3 GD Hedq Hv (- D)) as (Hlh & Habs & Hq).
  { replace (- D - (IZR (Int.signed X) * - R2 nx + - R2 nz * IZR (Int.signed Z) + - R2 oo))
      with (- (D - (IZR (Int.signed X) * R2 nx + R2 nz * IZR (Int.signed Z) + R2 oo))) by ring.
    rewrite Rabs_Ropp. exact Hed. }
  assert (Eq : - - D / - R2 ny = - D / R2 ny) by (field; lra).
  rewrite Eq in Hlh, Hq.
  destruct (f32_div_val _ ny Fn ltac:(lra)) as [Rh Fh].
  { rewrite Rn. apply b30_le_b100. lra. }
  rewrite Rh, Rn.
  split; [ exact Fh | exact Hlh ].
Qed.

Local Close Scope R_scope.

(* ---------------------------------------------------------------------- *)
(* 4. The checker.                                                          *)
(* ---------------------------------------------------------------------- *)
Definition flag_ok (m : mem) (s : val) : bool :=
  match s with
  | Vptr bs os =>
      match CM.load Mint8signed m bs (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr SF_FLAGS))) with
      | Some (Vint i) => negb (dyn_bit i)
      | _ => true
      end
  | _ => true
  end.

Definition ctri_is (x1 y1 z1 x2 y2 z2 x3 y3 z3 : int) (t : WMotRLevel.tri) : bool :=
  vtx_is (t_v1 t) x1 y1 z1 && vtx_is (t_v2 t) x2 y2 z2 && vtx_is (t_v3 t) x3 y3 z3 && is_ceil t.

(* a ceiling-list surface: a decoder ceiling, vertices 2 and 3 swapped and
   the plane negated *)
Definition csurf_ok (m : mem) (s : val) : bool :=
  match s with
  | Vptr bs os =>
      match ldi m bs os 10, ldi m bs os 12, ldi m bs os 14,
            ldi m bs os 16, ldi m bs os 18, ldi m bs os 20,
            ldi m bs os 22, ldi m bs os 24, ldi m bs os 26 with
      | Some x1, Some y1, Some z1, Some x2, Some y2, Some z2, Some x3, Some y3, Some z3 =>
          match ldf m bs os 28, ldf m bs os 32, ldf m bs os 36, ldf m bs os 40 with
          | Some nx, Some ny, Some nz, Some oo =>
              match find (ctri_is x1 y1 z1 x2 y2 z2 x3 y3 z3) static_tris with
              | Some t => tri_chk x1 z1 x3 z3 x2 z2 (Float32.neg nx) (Float32.neg ny)
                                  (Float32.neg nz) (Float32.neg oo) (tri_ylo t) (tri_yhi t)
              | None => false
              end
          | _, _, _, _ => false
          end
      | _, _, _, _, _, _, _, _, _ => false
      end
  | _ => false
  end.

Fixpoint lwalk (P : val -> bool) (fuel : nat) (m : mem) (v : val) : bool :=
  match v with
  | Vptr bn on =>
      match fuel with
      | O => false
      | S f =>
          match CM.load Mint32 m bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_SURF))) with
          | Some s => P s
          | None => true
          end
          && match CM.load Mint32 m bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_NEXT))) with
             | Some nx => lwalk P f m nx
             | None => true
             end
      end
  | _ => true
  end.

Definition slot_ok (P : val -> bool) (fuel : nat) (m : mem) (bp : block) (k : Z) : bool :=
  forallb (fun z => forallb (fun x =>
      match CM.load Mint32 m bp (Ptrofs.unsigned (Ptrofs.repr (384 * z + 24 * x + k))) with
      | Some hd => lwalk P fuel m hd
      | None => true
      end) z16) z16.

(* floors: the flag (their planes are parts_ok's); ceilings: flag and plane *)
Definition sq_chk (fuel : nat) (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
                     | Some bp => slot_ok (flag_ok m) fuel m bp 0
                                  && slot_ok (fun s => flag_ok m s && csurf_ok m s) fuel m bp 8
                     | None => true
                     end) part_ids.

(* ---------------------------------------------------------------------- *)
(* 5. Soundness.                                                            *)
(* ---------------------------------------------------------------------- *)
Lemma lwalk_sound : forall P fuel m v s, lwalk P fuel m v = true -> on_list m v s -> P s = true.
Proof.
  induction fuel as [|f IH]; intros m v s W L; inversion L; subst; simpl in W;
    try discriminate.
  - apply andb_prop in W as [W _]. rewrite CM.load_eq in W. simpl in H. rewrite H in W. exact W.
  - apply andb_prop in W as [_ W]. rewrite CM.load_eq in W. simpl in H. rewrite H in W.
    exact (IH _ _ _ W H0).
Qed.

Lemma slot_ok_sound : forall P fuel m bp k z x hd s, slot_ok P fuel m bp k = true ->
  (0 <= z < 16)%Z -> (0 <= x < 16)%Z ->
  Mem.loadv Mint32 m (Vptr bp (Ptrofs.repr (384 * z + 24 * x + k))) = Some hd ->
  on_list m hd s -> P s = true.
Proof.
  intros P fuel m bp k z x hd s H Hz Hx Hl OL. unfold slot_ok in H.
  rewrite forallb_forall in H. specialize (H z (in_z16 z Hz)).
  rewrite forallb_forall in H. specialize (H x (in_z16 x Hx)).
  rewrite CM.load_eq in H. unfold Mem.loadv in Hl. rewrite Hl in H.
  exact (lwalk_sound _ _ _ _ _ H OL).
Qed.

Lemma flag_ok_sound : forall m s, flag_ok m s = true -> stat_flag m s.
Proof.
  intros m s H i (bs & os & -> & L). unfold flag_ok in H. rewrite CM.load_eq in H.
  unfold Mem.loadv in L. rewrite L in H. apply Bool.negb_true_iff in H. exact H.
Qed.

Lemma vtx_is_eq : forall v x y z, vtx_is v x y z = true -> vx v = Int.signed x /\ vz v = Int.signed z.
Proof.
  intros [[a b] c] x y z H. unfold vtx_is in H. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 _]. apply Z.eqb_eq in H1, H3. cbn [vx vz]. split; assumption.
Qed.

Lemma in_tslab : forall t X Z h x1 z1 x2 z2 x3 z3,
  vx (t_v1 t) = x1 -> vz (t_v1 t) = z1 -> vx (t_v2 t) = x2 -> vz (t_v2 t) = z2 ->
  vx (t_v3 t) = x3 -> vz (t_v3 t) = z3 ->
  (min3 x1 x2 x3 <= X <= max3 x1 x2 x3)%Z -> (min3 z1 z2 z3 <= Z <= max3 z1 z2 z3)%Z ->
  (IZR (tri_ylo t) - 1 <= h <= IZR (tri_yhi t) + 1)%R -> in_slab (tslab t) X Z h.
Proof.
  intros t X Z h x1 z1 x2 z2 x3 z3 <- <- <- <- <- <- Hx Hz Hh.
  unfold in_slab, tslab. cbn [s_x0 s_x1 s_z0 s_z1 s_y0 s_y1].
  rewrite minus_IZR, plus_IZR. split; [ exact Hx | split; [ exact Hz | exact Hh ] ].
Qed.

Lemma floor_hit_in : forall m s X Z h, surf_ok m s = true ->
  ffl_hit16 m s (Vint X) (Vint Z) h -> hit_in st_floors X Z h.
Proof.
  intros m s X0 Z0 h S ((bs & os & X & Z & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo &
                          -> & Ex & Ez & L1 & L2 & L3 & L4 & L5 & L6 & F1 & F2 & F3 & F4 &
                          E1 & E2 & E3 & _ & ->) & SX & SZ).
  injection Ex as ->. injection Ez as ->.
  unfold surf_ok in S.
  rewrite (ldi_ok _ _ _ _ _ L1), (ldi_ok _ _ _ _ _ L2), (ldi_ok _ _ _ _ _ L3),
          (ldi_ok _ _ _ _ _ L4), (ldi_ok _ _ _ _ _ L5), (ldi_ok _ _ _ _ _ L6) in S.
  rewrite (ldf_ok _ _ _ _ _ F1), (ldf_ok _ _ _ _ _ F2), (ldf_ok _ _ _ _ _ F3),
          (ldf_ok _ _ _ _ _ F4) in S.
  destruct (ldi m bs os 0) as [ty|]; [ | discriminate ].
  destruct (ldi m bs os 12) as [y1|]; [ | discriminate ].
  destruct (ldi m bs os 18) as [y2|]; [ | discriminate ].
  destruct (ldi m bs os 24) as [y3|]; [ | discriminate ].
  destruct (find _ static_tris) as [t|] eqn:Ef; [ | discriminate ].
  apply find_some in Ef as [Hin Ht].
  destruct SX as (X' & HX & SX). destruct SZ as (Z' & HZ & SZ).
  injection HX as <-. injection HZ as <-.
  destruct (tri_chk_sound X Z x1 z1 x2 z2 x3 z3 nx ny nz oo _ _ S SX SZ E1 E2 E3) as (Fh & _ & Rh).
  destruct (tri_edges_f _ _ _ _ _ _ _ _ _ _ _ _ _ _ S SX SZ E1 E2 E3) as (G1 & G2 & G3).
  destruct (tri_chk_geo _ _ _ _ _ _ _ _ _ _ _ _ S) as (_ & _ & GD).
  destruct (tri_box _ _ _ _ _ _ _ _ G1 G2 G3 GD) as (Bx & Bz).
  split; [ exact Fh | ].
  unfold tri_is in Ht. apply andb_prop in Ht as [Ht Hfl]. apply andb_prop in Ht as [Ht T3].
  apply andb_prop in Ht as [Ht T2]. apply andb_prop in Ht as [_ T1].
  apply vtx_is_eq in T1 as (T1x & T1z). apply vtx_is_eq in T2 as (T2x & T2z).
  apply vtx_is_eq in T3 as (T3x & T3z).
  exists (tslab t). split.
  - unfold st_floors. apply in_map. exact (proj2 (filter_In is_floor t static_tris) (conj Hin Hfl)).
  - exact (in_tslab t _ _ _ _ _ _ _ _ _ T1x T1z T2x T2z T3x T3z Bx Bz Rh).
Qed.

Lemma min3_sw : forall a b c, min3 a c b = min3 a b c.
Proof. intros. unfold min3. lia. Qed.
Lemma max3_sw : forall a b c, max3 a c b = max3 a b c.
Proof. intros. unfold max3. lia. Qed.

Lemma ceil_hit_in : forall m s X Z h, csurf_ok m s = true ->
  fcl_hit16 m s (Vint X) (Vint Z) h -> hit_in st_ceils X Z h.
Proof.
  intros m s X0 Z0 h S ((bs & os & X & Z & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo &
                          -> & Ex & Ez & L1 & L2 & L3 & L4 & L5 & L6 & F1 & F2 & F3 & F4 &
                          E1 & E2 & E3 & _ & ->) & SX & SZ).
  injection Ex as ->. injection Ez as ->.
  unfold csurf_ok in S.
  rewrite (ldi_ok _ _ _ _ _ L1), (ldi_ok _ _ _ _ _ L2), (ldi_ok _ _ _ _ _ L3),
          (ldi_ok _ _ _ _ _ L4), (ldi_ok _ _ _ _ _ L5), (ldi_ok _ _ _ _ _ L6) in S.
  rewrite (ldf_ok _ _ _ _ _ F1), (ldf_ok _ _ _ _ _ F2), (ldf_ok _ _ _ _ _ F3),
          (ldf_ok _ _ _ _ _ F4) in S.
  destruct (ldi m bs os 12) as [y1|]; [ | discriminate ].
  destruct (ldi m bs os 18) as [y2|]; [ | discriminate ].
  destruct (ldi m bs os 24) as [y3|]; [ | discriminate ].
  destruct (find _ static_tris) as [t|] eqn:Ef; [ | discriminate ].
  apply find_some in Ef as [Hin Ht].
  destruct SX as (X' & HX & SX). destruct SZ as (Z' & HZ & SZ).
  injection HX as <-. injection HZ as <-.
  destruct (tri_chk_sound_c X Z x1 z1 x3 z3 x2 z2 nx ny nz oo _ _ S SX SZ E3 E2 E1) as (Fh & Rh).
  destruct (tri_edges_c _ _ _ _ _ _ _ _ _ _ _ _ _ _ S SX SZ E3 E2 E1) as (G1 & G2 & G3).
  destruct (tri_chk_geo _ _ _ _ _ _ _ _ _ _ _ _ S) as (_ & _ & GD).
  destruct (tri_box _ _ _ _ _ _ _ _ G1 G2 G3 GD) as (Bx & Bz).
  rewrite min3_sw, max3_sw in Bx, Bz.
  split; [ exact Fh | ].
  unfold ctri_is in Ht. apply andb_prop in Ht as [Ht Hfl]. apply andb_prop in Ht as [Ht T3].
  apply andb_prop in Ht as [T1 T2].
  apply vtx_is_eq in T1 as (T1x & T1z). apply vtx_is_eq in T2 as (T2x & T2z).
  apply vtx_is_eq in T3 as (T3x & T3z).
  exists (tslab t). split.
  - unfold st_ceils. apply in_map. exact (proj2 (filter_In is_ceil t static_tris) (conj Hin Hfl)).
  - exact (in_tslab t _ _ _ _ _ _ _ _ _ T1x T1z T2x T2z T3x T3z Bx Bz Rh).
Qed.

Lemma floor_surf_ok : forall fuel ge m hd s, parts_ok fuel ge m = true ->
  floor_head ge m hd -> on_list m hd s -> surf_ok m s = true.
Proof.
  intros fuel ge m hd s P FH OL.
  destruct FH as (id & bp & z & x & Hin & Hs & Hz & Hx & Hl).
  unfold parts_ok in P. rewrite forallb_forall in P. specialize (P id Hin). rewrite Hs in P.
  unfold cells_ok in P. rewrite forallb_forall in P. specialize (P z (in_z16 z Hz)).
  rewrite forallb_forall in P. specialize (P x (in_z16 x Hx)).
  rewrite CM.load_eq in P. unfold Mem.loadv in Hl. rewrite Hl in P.
  exact (walk_sound _ _ _ _ P OL).
Qed.

(* THE CLAUSE AT A CHECKED MEMORY: every surface is static *)
Theorem sq_chk_sound : forall f1 f2 ge m, parts_ok f1 ge m = true -> sq_chk f2 ge m = true ->
  sq_data ge m.
Proof.
  intros f1 f2 ge m P Q. unfold sq_chk in Q. rewrite forallb_forall in Q. split.
  - intros hd s X Z h FH OL HH. left.
    split; [ | exact (floor_hit_in _ _ _ _ _ (floor_surf_ok _ _ _ _ _ P FH OL) HH) ].
    destruct FH as (id & bp & z & x & Hin & Hs & Hz & Hx & Hl).
    specialize (Q id Hin). rewrite Hs in Q. apply andb_prop in Q as [Q _].
    apply flag_ok_sound. replace (384 * z + 24 * x)%Z with (384 * z + 24 * x + 0)%Z in Hl by lia.
    exact (slot_ok_sound _ _ _ _ _ _ _ _ _ Q Hz Hx Hl OL).
  - intros hd s X Z h FH OL HH. left.
    destruct FH as (id & bp & z & x & Hin & Hs & Hz & Hx & Hl).
    specialize (Q id Hin). rewrite Hs in Q. apply andb_prop in Q as [_ Q].
    pose proof (slot_ok_sound _ _ _ _ _ _ _ _ _ Q Hz Hx Hl OL) as R.
    apply andb_prop in R as [R1 R2].
    split; [ exact (flag_ok_sound _ _ R1) | exact (ceil_hit_in _ _ _ _ _ R2 HH) ].
Qed.
