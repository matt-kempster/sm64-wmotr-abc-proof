(** Last-support screen for a first ordinary airborne butt-slide bounce
    on 1585. The selected contact and local wall list are hypotheses.
    Use both generated meshes and direction tables. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh RailGate Source EarlyGround Brake868
 InsideRail Plane32 StaticGap Headroom SkipGround T11Facing Direct1597
 Spent1541 PinLastWall PinShift Landing1494 Oblique982 Departure1040
 FrontData GroundSpeed SlideSpeed ChargeLimit RoryApproach.
Import ListNotations PSSMesh.
Module AimLaunch.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module L := PinLastWall.
Module H := Headroom.
Module P := Plane32.
Module D := Direct1597.
Module A := PinShift.
Module O := Oblique982.
Module C := ChargeLimit.
Local Open Scope Z_scope.

Definition top d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | None => false
 | Some t => negb (StaticGap.upward t) || (B.high B.y t <=? 7035)
 end) (seq 0 1126).
Definition geometry d := top d=true /\ A.mesh d /\
 H.height RoryApproach.floor1585 (-6819) (-497)=word 3313621124 /\
 H.height RoryApproach.floor1585 (-6819) (-556)=word 3313609705.
(** An illustrative first quarter from the new strip on 1220. Assume
    the incoming velocity is aligned with facing. The turn is relative
    to stored slide yaw and the stick is full. As in PinShift.leave,
    test 894 and 1050 on both probes. No other contacts are supplied. *)
Definition start t :=
 let x:=single_int 1470 in let z:=word 3308140544 in
 let v:=word 1133617635 in let mag:=Departure1040.one in
 match A.dir t (-23215),A.dir t (-3376),L.ground false x z with
 | Some (Init_float32 a,Init_float32 c),Some (Init_float32 i,Init_float32 j),Some y =>
   let u:=Float32.mul v a in let w:=Float32.mul v c in
   let r:=O.rot u w mag i in
   let s:=Float32.sub w (Float32.mul (Float32.mul (Float32.mul r mag) i) O.turn) in
   let out:=fun t g=>Float32.mul (Float32.add
      (C.normed (speed32 u w) (speed32 r s) t) g) (O.factor mag j) in
   let '(_,_,nz):=normal L.start_floor in
   let gravity:=Float32.mul (single_int 10) (FrontData.mul_i (FrontData.fac L.start_floor) nz) in
   if L.clear x y z then A.leave (out r (word 0)) (out s gravity) (Some (x,y,z)) else None
 | _,_,_=>None end.
Definition release t := start t=Some (1152428455,3304248976,3308027904,1133627959).
Lemma example : release F.jp /\ release F.us.
Proof. split;vm_compute;reflexivity. Qed.

Definition contact n q := 4*(n-1)+q.
Lemma aged n : 1<=n ->
 Landing1494.rebound (D.dy (4*n))=word 1108738048 -> 19<=n.
Proof.
 intros N R. rewrite Spent1541.first in R by lia.
 destruct (Z_le_gt_dec 19 n);[assumption|].
 assert (T:forallb (fun i=>negb (Spent1541.same
   (Spent1541.half (Spent1541.lift (Z.of_nat i))) (word 1108738048))) (seq 1 18)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in T. specialize (T (Z.to_nat n) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,R in T by lia. vm_compute in T. discriminate.
Qed.
Lemma dist n q : 19<=n -> 1<=q<=4 ->
 (n=19 /\ D.dist (contact n q)=2448+72*q) \/
 (20<=n /\ D.dist (contact n q)=300*n-3264+75*q).
Proof.
 intros N Q. unfold D.dist,contact.
 destruct (Z.eq_dec n 19) as [G|G].
 - subst n. assert (q=1 \/ q=2 \/ q=3 \/ q=4) as J by lia.
   destruct J as [-> | [-> | [-> | ->]]];vm_compute;intuition congruence.
 - replace (4*(n-1)+q <? 76) with false by (symmetry;apply Z.ltb_ge;lia). right;lia.
Qed.
Local Open Scope R_scope.
Definition level d := forall i t x y z,
 StaticGap.is_face StaticGap.upward d i t ->
 (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) ->
 real32 (H.height t x z)<=7036 /\
 (t=L.start_floor \/ t=L.end_floor ->
   -1946<=real32 (H.height t x z)<= -1811).
Lemma level_ok d : top d=true -> P.all_faces d -> level d.
Proof.
 intros T F0 i t x y z [I [D0 W]] X Z0 Q.
 unfold top in T. rewrite forallb_forall in T.
 specialize (T (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,D0,W in T by lia. simpl in T. apply Z.leb_le in T.
 unfold StaticGap.upward in W. apply andb_true_iff in W as [_ W].
 apply negb_true_iff in W.
 destruct (proj2 (F0 i t I D0 W) _ _ _ X Z0 Q) as [_ R].
 destruct (SkipGround.project _ _ _ _ Q) as [_ [Y _]].
 unfold SkipGround.spans in Y. unfold H.height. split.
 - apply IZR_le in T;lra.
 - intros [V|V];subst t;change (-1945<=y<= -1812) in Y;lra.
Qed.
Definition times := forall n q s a,
 (1<=n /\ 1<=q<=4)%Z ->
 Landing1494.rebound (D.dy (4*n))=word 1108738048 ->
 D.ordinary s (contact n q) a -> real32 s<=7036 ->
 -416825/100<=real32 a<= -4155 ->
 (19<=n<=160)%Z /\
 (-1946<=real32 s<= -1811 ->
    (40<=n<=42 /\ (n=40 -> 2<=q) /\ (n=42 -> q=1))%Z).
Lemma times_ok : times.
Proof.
 intros n q s a [N Q] V D0 S A0.
 pose proof (aged n N V) as B0. pose proof (proj2 (D.height _ _ _ D0)) as H0.
 apply IZR_le in B0. destruct Q as [Q1 Q2].
 pose proof (IZR_le _ _ Q1) as K1. pose proof (IZR_le _ _ Q2) as K2.
 assert (B1:(19<=n)%Z) by (apply le_IZR;assumption).
 destruct (dist n q B1 (conj Q1 Q2)) as [[J L]|[J L]];rewrite L in H0; unfold contact in H0;
 repeat rewrite plus_IZR in H0; repeat rewrite minus_IZR in H0;
 repeat rewrite mult_IZR in H0; repeat rewrite minus_IZR in H0.
 - subst n. split;[lia|intro W;exfalso;lra].
 - assert (Cap:(n<=160)%Z).
   { destruct (Z_le_gt_dec n 160);[assumption|].
     assert (Too:(161<=n)%Z) by lia. apply IZR_le in Too. exfalso;lra. }
   split;[lia|].
   intro W.
   assert (U:(40<=n<=42)%Z).
   { destruct (Z_le_gt_dec 40 n);[|assert (Lo:(n<=39)%Z) by lia;apply IZR_le in Lo;exfalso;lra].
     destruct (Z_le_gt_dec n 42);[lia|assert (Hi:(43<=n)%Z) by lia;apply IZR_le in Hi;exfalso;lra]. }
   split;[exact U|]. split;intro R;subst n.
   + destruct (Z_le_gt_dec 2 q);[assumption|].
     assert (q=1)%Z by lia. subst q. exfalso;lra.
   + destruct (Z_le_gt_dec q 1);[lia|].
     assert (T:(2<=q)%Z) by lia. apply IZR_le in T. exfalso;lra.
Qed.
Lemma geoms : geometry E.jp /\ geometry E.us.
Proof.
 split;unfold geometry;split;[vm_compute;reflexivity| |vm_compute;reflexivity|].
 - split;[exact (proj1 A.jp)|split;apply D.bits;vm_compute;reflexivity].
 - split;[exact (proj1 A.us)|split;apply D.bits;vm_compute;reflexivity].
Qed.

Definition boundary := geometry E.jp /\ geometry E.us /\ level E.jp /\ level E.us /\
 times /\ release F.jp /\ release F.us.
Lemma checked : boundary.
Proof.
 destruct geoms as [J U].
 exact (conj J (conj U (conj (level_ok _ (proj1 J) (proj1 P.checked))
    (conj (level_ok _ (proj1 U) (proj2 P.checked)) (conj times_ok example))))).
Qed.
End AimLaunch.
Theorem aim_launch_checked : AimLaunch.boundary.
Proof. exact AimLaunch.checked. Qed.
