(* LoadWind.v -- the winding of a loaded lid or box, from SurfWind.vt: the lid's two triangles face up; a box triangle is *)
(* level, and faces up exactly when it is the mesh's top, or it is a wall (b = 0, so neither floor nor ceiling).           *)
From Coq Require Import Reals ZArith Lia List Bool.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel SquishGap SurfTurn SurfWind SurfVerts SurfObj.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Section M.
Variables (sh : Z -> Z) (nv : Z).
Definition ix (k d : Z) : Z := sh (2 + 3 * nv + (2 + (3 * k + d))).
Definition vtx (i j : Z) : Z := sh (2 + j + 3 * i).
Definition mk (k : Z) : Z := kz (vtx (ix k 0) 0) (vtx (ix k 0) 2) (vtx (ix k 1) 0) (vtx (ix k 1) 2) (vtx (ix k 2) 0) (vtx (ix k 2) 2).
Definition same (i j : Z) : bool := (vtx i 0 =? vtx j 0) && (vtx i 2 =? vtx j 2).
Definition reach (i L : Z) : bool := Z.abs (vtx i 0) + Z.abs (vtx i 2) <=? L.
(* L bounds |x| + |z| of the mesh; top is the y of the triangles that face up, bot of those that face down *)
Definition tri_ok (L top bot k : Z) : bool := let a := ix k 0 in let b := ix k 1 in let d := ix k 2 in
  same a b || same b d || same a d
  || (reach a L && reach b L && reach d L && (8400 * L + 5000 <? 242 * Z.abs (mk k))
      && (let y := if 0 <? mk k then top else bot in (vtx a 1 =? y) && (vtx b 1 =? y) && (vtx d 1 =? y))).
Definition loaded (s : Z) (g : trn) (i x y z : Z) : Prop := vt s g (vtx i 0) (vtx i 1) (vtx i 2) x y z.
Theorem tri_wind : forall s c g L top bot k x1 y1 z1 x2 y2 z2 x3 y3 z3, tri_ok L top bot k = true -> 1 <= s <= 8 -> 0 <= L -> s * L <= 1000 -> c 3 <= 1 -> gok s c g ->
  -20000 <= c 0 /\ c 0 + 1 <= 20001 /\ -20000 <= c 2 /\ c 2 + 1 <= 20001 ->
  loaded s g (ix k 0) x1 y1 z1 -> loaded s g (ix k 1) x2 y2 z2 -> loaded s g (ix k 2) x3 y3 z3 -> let K := kz x1 z1 x2 z2 x3 z3 in
  K = 0 \/ (y1 = y2 /\ y2 = y3 /\ y1 = tv (IZR s) 0 (t_y g) (if 0 <? K then top else bot) 0).
Proof.
  intros s c g L top bot k x1 y1 z1 x2 y2 z2 x3 y3 z3 T Hs HL SL Hc G Hr V1 V2 V3 K. unfold tri_ok in T.
  assert (W : forall i j x y z x' y' z', same i j = true -> loaded s g i x y z -> loaded s g j x' y' z' -> x = x' /\ z = z').
  { intros i j x y z x' y' z' E A B. unfold same in E. apply andb_prop in E as (E1 & E2). apply Z.eqb_eq in E1, E2. unfold loaded in *. rewrite <- E1, <- E2 in B. exact (wall0 _ _ _ _ _ _ _ _ _ _ _ _ A B). }
  apply orb_prop in T as [T | T].
  { left. unfold K, kz. apply orb_prop in T as [T | T]; [ apply orb_prop in T as [T | T] | ].
    - destruct (W _ _ _ _ _ _ _ _ T V1 V2) as (-> & ->). ring.
    - destruct (W _ _ _ _ _ _ _ _ T V2 V3) as (-> & ->). ring.
    - destruct (W _ _ _ _ _ _ _ _ T V1 V3) as (-> & ->). ring. }
  clear W. apply andb_prop in T as (T & Y). cbv zeta in Y. rewrite !andb_true_iff, !Z.eqb_eq in Y. destruct Y as ((Y1 & Y2) & Y3).
  unfold reach in T. rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in T. destruct T as (((R1 & R2) & R3) & Big).
  assert (B2 : 242 * s * s * Z.abs (mk k) > 8400 * s * L + 5000) by (clear - Big Hs HL; pose proof (Z.abs_nonneg (mk k)); nia).
  pose proof (wind s c g L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hc G Hr (conj R1 (conj R2 (conj R3 SL))) V1 V2 V3 B2) as (Up & Dn).
  fold (mk k) in Up, Dn. fold K in Up, Dn. right. destruct V1 as (_ & V1 & _), V2 as (_ & V2 & _), V3 as (_ & V3 & _). rewrite Y1 in V1. rewrite Y2 in V2. rewrite Y3 in V3.
  split; [ congruence | split; [ congruence | ] ]. rewrite V1.
  assert (E : (0 <? mk k) = (0 <? K)); [ | rewrite E; reflexivity ].
  assert (Nz : mk k <> 0) by (clear - Big HL; lia).
  destruct (Z.ltb_spec 0 (mk k)) as [P | P]; destruct (Z.ltb_spec 0 K) as [Q | Q]; try reflexivity; [ specialize (Up P) | specialize (Dn ltac:(lia)) ]; lia.
Qed.
End M.
Lemma lid_ok : forallb (fun k => tri_ok (shf (shorts lid_init)) 4 224 0 0 (Z.of_nat k) && (0 <? mk (shf (shorts lid_init)) 4 (Z.of_nat k))) (seq 0 2) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma box_ok : forallb (fun k => tri_ok (shf (shorts box_init)) 8 52 52 30 (Z.of_nat k)) (seq 0 12) = true.
Proof. vm_compute. reflexivity. Qed.
(* a box at home at scale 2, turned by any yaw: its top is in a floor slab and its underside in a ceiling slab, with a unit to spare *)
Definition cov (S : slab) (x y z R : Z) : bool :=
  (s_x0 S <=? x - 1 - R) && (x + 2 + R <=? s_x1 S) && (s_z0 S <=? z - 1 - R) && (z + 2 + R <=? s_z1 S) && (s_y0 S <=? y - 1) && (y + 1 <=? s_y1 S).
Lemma box_cov : forallb (fun p => let '(x, y, z) := p in existsb (fun S => cov S x (y + 104) z 104) dyn_floors && existsb (fun S => cov S x (y + 60) z 104) dyn_ceils) ObjWorld.box_xyz = true.
Proof. vm_compute. reflexivity. Qed.
