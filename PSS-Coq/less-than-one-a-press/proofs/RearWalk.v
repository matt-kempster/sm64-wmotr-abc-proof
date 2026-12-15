(** From the rear wall to the mouth. Integer angles are unwrapped yaw
    displacements from the initial facing, oriented so a 10 is nonnegative.
    The real projections include the ground scale but exclude extra pushes.
    The interval implications are premises, checked separately on the JP
    sine table by instrumentation/rear-walk/bounds.py. *)
From Coq Require Import Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import Mesh InsideRail Transport1042 Exit1186.
Import Transport1042.

Module RearWalk.
Local Open Scope Z_scope.

Definition room d :=
  match PSSMesh.face d 733, PSSMesh.face d 735, PSSMesh.face d 737, PSSMesh.face d 777 with
  | Some ((-5128,_,4118),(-5128,_,6525),(-5128,_,6525)),
    Some ((-7586,_,6525),(-5128,_,6525),(-7586,_,6525)),
    Some ((-7586,_,6525),(-7586,_,6525),(-7586,_,4118)),
    Some (_,(-5845,_,4067),(-6869,_,4067)) => true
  | _,_,_,_ => false
  end.

Definition steering (a : Z -> Z) k :=
  0 <= a 10 /\
  (forall i, 1 <= i <= 20 ->
    -2048*i <= a i <= 2048*i /\
    -2048*Z.abs(i-10) <= a i-a 10 <= 2048*Z.abs(i-10)) /\
  (k <= 12 -> forall i, 12 <= i <= 20 -> a i = a 12).

Local Open Scope R_scope.
Definition band (a lo hi : Z) := (2048*lo <= a <= 2048*hi)%Z.

(** Each bound applies to both mirrored turns. dz is toward the chute.
    dx is toward the chosen side. Bounds on positive dx need the lower
    speed and grade estimates only through movement 12. *)
Definition depth (h : Z) (dz : R) :=
  (band h (-8) 8 -> dz <= 0) /\ (band h (-9) 9 -> dz <= 76) /\
  (band h (-10) 10 -> dz <= 148) /\ (band h (-11) 11 -> dz <= 214) /\
  (band h (-12) 12 -> dz <= 273) /\ (band h (-13) 13 -> dz <= 321) /\
  (band h (-14) 14 -> dz <= 356) /\ (band h (-15) 15 -> dz <= 378) /\
  dz <= 385.

Definition lateral (h : Z) (dx : R) :=
  (band h 0 16 -> 0 <= dx) /\ (band h (-1) 17 -> -76 <= dx) /\
  (band h (-2) 18 -> -148 <= dx).
Definition strong (h : Z) (dx : R) :=
  (band h 1 15 -> 70 <= dx) /\ (band h 2 14 -> 138 <= dx) /\
  (band h 3 13 -> 201 <= dx) /\ (band h 4 12 -> 256 <= dx) /\
  (band h 5 11 -> 301 <= dx) /\ (band h 6 10 -> 334 <= dx) /\
  (band h 7 9 -> 355 <= dx).

(** Pad through movement 20 by zero motion and the final heading. z
    measures progress with extra travel removed. x bounds remaining
    distance from the chosen side with inward corrections removed.
    A radius of 50 leaves width 2358 and puts either side at least
    667 from the opening. Allow up to 100 extra toward the opening
    and 400 inward. The normalized x recurrence allows a side clamp. *)
Record path (n k : Z) (v : R) (a : Z -> Z) (z x dx : Z -> R) : Prop := {
  counts : (0 <= k <= n)%Z;
  loss : v <= 384971/1000 - IZR n - IZR k/10;
  angle : steering a k;
  reach : z 0%Z = 0 /\ 6475-4067-100 <= z 20%Z /\ x 2%Z <= 2358 /\ 667-400 <= x 20%Z;
  stop : forall i, (n <= i <= 20)%Z -> z i = z 20%Z /\ x i = x 20%Z;
  up : forall i, (1 <= i <= 20)%Z -> depth (a i) (z i - z (i-1)%Z);
  side : forall i, (3 <= i <= 20)%Z ->
    x i <= Rmax 0 (x (i-1)%Z - dx i) /\ lateral (a i) (dx i);
  flat : 364 <= v -> (12 <= n)%Z -> forall i, (3 <= i <= 12)%Z ->
    strong (a i) (dx i)
}.

Ltac components H :=
  repeat match type of H with
  | _ /\ _ => let J := fresh in destruct H as [J H]
  end.

Ltac toward_z a z A U O F L i b :=
  let D := fresh "D" in let j := eval compute in (i-1)%Z in
  assert (D : z i - z j <= b) by
    (clear - A U O F L;
     let B := fresh in let H := fresh in
     pose proof (A i ltac:(lia)) as B;
     pose proof (U i ltac:(lia)) as H; unfold depth in H; components H;
     first [assumption | match goal with
     | K : band _ _ _ -> _ <= b |- _ =>
         apply K; unfold band; first [lia | rewrite L by lia; specialize (A 12%Z ltac:(lia)); lia]
     end]).

Ltac toward_x a x dx A S P O F L i b limit :=
  let D := fresh "D" in let j := eval compute in (i-1)%Z in
  let H := fresh "side" in let J := fresh "lat" in let B := fresh "range" in
  destruct (S i ltac:(lia)) as [H J];
  assert (D : b <= dx i) by
    (clear - A O F L P J;
     pose proof (A i ltac:(lia)) as B;
     unfold lateral in J; components J;
     try (specialize (P i ltac:(lia)); unfold strong in P; components P);
     match goal with
     | K : band _ _ _ -> b <= _ |- _ =>
         apply K; unfold band; first [lia | rewrite L by lia; specialize (A 12%Z ltac:(lia)); lia]
     end);
  change (x i <= Rmax 0 (x j - dx i)) in H;
  let E := fresh "X" in
  assert (E : x i <= limit) by
    (eapply Rle_trans; [exact H|]; apply Rmax_lub; lra);
  clear H J D.

Lemma cap n k v a z x dx : path n k v a z x dx -> v <= 364671/1000.
Proof.
  intros [C V (O&A&L) (Z0&Ze&X2&Xe) T U S P].
  destruct (Rle_dec v (364671/1000)); [assumption|].
  assert (N : (n <= 20)%Z).
  { destruct (Z_le_gt_dec n 20); [assumption|].
    assert (21 <= IZR n) by (apply IZR_le; lia).
    assert (0 <= IZR k) by (apply IZR_le; lia). lra. }
  assert (K : (n <= 18 \/ k <= 12)%Z).
  { destruct (Z_le_gt_dec n 18); [tauto|].
    destruct (Z_le_gt_dec k 12); [tauto|].
    assert (19 <= IZR n) by (apply IZR_le; lia).
    assert (13 <= IZR k) by (apply IZR_le; lia). exfalso; lra. }
  (* First eight movements cannot advance toward the opening. *)
  assert (F : (a 10 <= 20480)%Z) by (specialize (A 10%Z ltac:(lia)); lia).
  assert (M : (12 <= n)%Z).
  { destruct (Z_le_gt_dec 12 n); [assumption|].
    pose proof (proj1 (T 11%Z ltac:(lia))) as E11.
    toward_z a z A U O F L 1%Z 0. toward_z a z A U O F L 2%Z 0.
    toward_z a z A U O F L 3%Z 0.
    toward_z a z A U O F L 4%Z 0. toward_z a z A U O F L 5%Z 0.
    toward_z a z A U O F L 6%Z 0.
    toward_z a z A U O F L 7%Z 0. toward_z a z A U O F L 8%Z 0.
    toward_z a z A U O F L 9%Z 385.
    toward_z a z A U O F L 10%Z 385. toward_z a z A U O F L 11%Z 385. exfalso; lra. }
  clear F.
  destruct (Z_le_gt_dec (a 10%Z) 16384) as [F|F].
  - (* Still facing within 90 degrees of the original heading. *)
    toward_z a z A U O F L 1%Z 0. toward_z a z A U O F L 2%Z 0.
    toward_z a z A U O F L 3%Z 0.
    toward_z a z A U O F L 4%Z 0. toward_z a z A U O F L 5%Z 0.
    toward_z a z A U O F L 6%Z 0.
    toward_z a z A U O F L 7%Z 0. toward_z a z A U O F L 8%Z 0.
    toward_z a z A U O F L 9%Z 76.
    toward_z a z A U O F L 10%Z 0. toward_z a z A U O F L 11%Z 76.
    toward_z a z A U O F L 12%Z 148.
    destruct K as [K|K].
    + pose proof (proj1 (T 18%Z ltac:(lia))).
    toward_z a z A U O F L 13%Z 214. toward_z a z A U O F L 14%Z 273.
    toward_z a z A U O F L 15%Z 321.
    toward_z a z A U O F L 16%Z 356. toward_z a z A U O F L 17%Z 378.
    toward_z a z A U O F L 18%Z 385. lra.
    + specialize (L K).
    toward_z a z A U O F L 13%Z 148. toward_z a z A U O F L 14%Z 148.
    toward_z a z A U O F L 15%Z 148.
    toward_z a z A U O F L 16%Z 148. toward_z a z A U O F L 17%Z 148.
    toward_z a z A U O F L 18%Z 148.
    toward_z a z A U O F L 19%Z 148. toward_z a z A U O F L 20%Z 148. lra.
  - (* A faster turn spends too much of the first twelve moves going sideways. *)
    specialize (P ltac:(lra) M).
    toward_x a x dx A S P O F L 3%Z 70 2288. toward_x a x dx A S P O F L 4%Z 138 2150.
    toward_x a x dx A S P O F L 5%Z 201 1949.
    toward_x a x dx A S P O F L 6%Z 256 1693. toward_x a x dx A S P O F L 7%Z 301 1392.
    toward_x a x dx A S P O F L 8%Z 334 1058.
    toward_x a x dx A S P O F L 9%Z 355 703. toward_x a x dx A S P O F L 10%Z 334 369.
    toward_x a x dx A S P O F L 11%Z 301 68.
    toward_x a x dx A S P O F L 12%Z 256 0. toward_x a x dx A S P O F L 13%Z 0 0.
    toward_x a x dx A S P O F L 14%Z 0 0.
    toward_x a x dx A S P O F L 15%Z 0 0. toward_x a x dx A S P O F L 16%Z 0 0.
    destruct K as [K|K].
    + pose proof (proj2 (T 18%Z ltac:(lia))).
    toward_x a x dx A S P O F L 17%Z (-76) 76. toward_x a x dx A S P O F L 18%Z (-148) 224. lra.
    + specialize (L K).
    toward_x a x dx A S P O F L 17%Z 0 0. toward_x a x dx A S P O F L 18%Z 0 0.
    toward_x a x dx A S P O F L 19%Z 0 0.
    toward_x a x dx A S P O F L 20%Z 0 0. lra.
Qed.

Definition transfer d :=
  forall n k v a z x dx mx tx tz s l e t,
    path n k v a z x dx ->
    on_road d mx tx tz l -> steps v s l e ->
    2200 <= tx -> -4813 <= tz ->
    Exit1186.slow <= t <= Exit1186.fast -> t <= s -> 157 < e.

Lemma road d : data d = true -> transfer d.
Proof.
  intros H n k v a z x dx mx tx tz s l e t P R S X Zs Q W.
  pose proof (cap _ _ _ _ _ _ _ P).
  pose proof (Exit1186.travel _ H _ _ _ _ _ _ _ R S) as [D _].
  apply (proj1 (D X Zs) t Q W). unfold Exit1186.slow in Q. lra.
Qed.

Definition boundary :=
  (room InsideRail.us && room InsideRail.jp) = true /\
  (forall n k v a z x dx, path n k v a z x dx -> v <= 364671/1000) /\
  transfer InsideRail.us /\ transfer InsideRail.jp.

Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|].
  pose proof maps_checked as M. unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj cap (conj (road _ U) (road _ J))).
Qed.
End RearWalk.
