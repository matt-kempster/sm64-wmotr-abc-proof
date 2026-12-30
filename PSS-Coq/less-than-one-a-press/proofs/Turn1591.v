(** Cross the inner edge back onto 1597 in a spent or fresh air
    movement. At sufficiently high speed this constrains the facing at
    contact, even with integer floor queries. Account for the turns
    after that contact, and enlarge the ground step test on 1591/2.
    The bounds on the ensuing ground displacement, the floor priority
    and the local wall checks belong to the external calculator. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 StaticGap FloorWindow MeshCasts Headroom Plane32 Relaunch T11Floor T11Facing
 T11Ground Flight1191 Flight1591 Edge1591 SkipPinData RoryCosine
 RorySteering AirLip YawControl SecondTurn.
Import ListNotations PSSMesh.
Module Turn1591.
Module T := T11Facing.
Module S := RorySteering.
Module F := PSSWindow.
Module E := EarlyGround.
Module R0 := Relaunch.
Module H := Headroom.
Module G := Edge1591.
Local Open Scope Z_scope.

Definition lip : triangle := ((5736,-217,5427),(5191,-245,5215),(4860,-347,5748)).
Definition mesh d := StaticGap.is_face R0.live d 914 lip /\ G.mesh d.
Lemma meshes : mesh E.jp /\ mesh E.us.
Proof.
 destruct G.meshes as [J U]. split;split;try assumption;
 unfold StaticGap.is_face;repeat split;first [lia|vm_compute;reflexivity].
Qed.
Definition inner x z := 533*(x-4860)+331*(z-5748).
Lemma inside x z : F.passes x z lip -> 0<=inner x z.
Proof. cbv [F.passes F.det lip inner]. lia. Qed.

(** A one-sided bound on velocity normal to 1597, derived from the actual
    generated sine/cosine tables. Angles are unwrapped in the positive
    incoming sector. 1699 * 16 = 27184. *)
Definition coeff p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match SkipPinData.fixed a,SkipPinData.fixed c with
   | Some i,Some j => (10*(533*i+331*j) <=? -127*17179869184)
   | _,_=>false end
 | _=>false end.
Definition test t :=
 forallb (fun k=>match nth_error (T.dirs t) k with
  | Some p=>coeff p | _=>false end) (seq 1699 349)=true.
Lemma table : test T.jp /\ test T.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma projection t y a c : test t -> (27184<=y<=32767)%Z ->
 S.lookup t y a c -> 533*real32 a+331*real32 c<= -127/10.
Proof.
 intros D Y L. unfold test in D. rewrite forallb_forall in D.
 assert (I:In (RoryCosine.bin y) (seq 1699 349)).
 { unfold RoryCosine.bin. rewrite Z.mod_small by lia.
   pose proof (Z.div_mod y 16 ltac:(lia)). pose proof (Z.mod_pos_bound y 16 ltac:(lia)).
   apply in_seq. lia. }
 specialize (D _ I). unfold S.lookup in L. rewrite L in D. unfold coeff in D.
 destruct (SkipPinData.fixed a) as [i|] eqn:A;[|discriminate].
 destruct (SkipPinData.fixed c) as [j|] eqn:C;[|discriminate].
 apply Z.leb_le in D. apply IZR_le in D. rewrite !mult_IZR,!plus_IZR,!mult_IZR in D.
 rewrite (SkipPinData.exact_fixed _ _ A),(SkipPinData.exact_fixed _ _ C). lra.
Qed.
Definition axis x v a := Flight1191.air x (Float32.mul v a).
Lemma component x v a : finite32 x -> 0<=real32 x<=8192 ->
 finite32 v -> 285<=real32 v<=410 -> finite32 a -> -1<=real32 a<=1 ->
 real32 (axis x v a) <= real32 x+real32 v*real32 a/4+21/1000.
Proof.
 intros B X V Y A D. assert (P: -410<=real32 v*real32 a<=410) by nra.
 destruct (T11Ground.mul13 _ _ V A ltac:(lra)) as [M [_ L]].
 destruct (Flight1191.air_ok _ _ B ltac:(lra) M ltac:(lra)) as [_ K].
 unfold axis. lra.
Qed.
Definition d x z := 533*(real32 x-4860)+331*(real32 z-5748).
Lemma rounding x z : 0<=real32 x -> 0<=real32 z ->
 let w:=IZR (inner (T11Floor.index x) (T11Floor.index z)) in
 w<=d x z<=w+864.
Proof.
 intros X Z0. unfold inner,d,T11Floor.index.
 rewrite !plus_IZR,!mult_IZR,!minus_IZR.
 rewrite !Ztrunc_floor by assumption.
 pose proof (Zfloor_lb (real32 x)). pose proof (Zfloor_ub (real32 x)).
 pose proof (Zfloor_lb (real32 z)). pose proof (Zfloor_ub (real32 z)). lra.
Qed.

(** p,q are the actual coordinates after any wall corrections. Allow
    arbitrarily large outward corrections, or no correction at all. *)
Definition entry t y := exists x z p q v a c,
 (24000<=y<=32767)%Z /\ S.lookup t y a c /\
 finite32 v /\ 285<=real32 v<=410 /\
 finite32 x /\ 0<=real32 x<=8192 /\ finite32 z /\ 0<=real32 z<=8192 /\
 (inner (T11Floor.index x) (T11Floor.index z)<0)%Z /\
 0<=real32 p /\ 0<=real32 q /\
 d p q<=d (axis x v a) (axis z v c) /\
 F.passes (T11Floor.index p) (T11Floor.index q) lip.
Lemma entry_cap t : test t -> S.tables t -> forall y, entry t y -> (y<=27183)%Z.
Proof.
 intros D K y (x&z&p&q&v&a&c&Y&L&V&W&B&X&C&Z0&N&P&Q&U&F0).
 destruct (Z_le_gt_dec y 27183);[assumption|].
 pose proof (projection t y a c D ltac:(lia) L) as J.
 destruct (K _ _ _ L) as [A [A1 [C0 [C1 _]]]].
 pose proof (component _ _ _ B X V W A A1).
 pose proof (component _ _ _ C Z0 V W C0 C1).
 pose proof (rounding x z (proj1 X) (proj1 Z0)).
 pose proof (rounding p q P Q).
 pose proof (inside _ _ F0) as I. apply IZR_le in I. apply IZR_lt in N.
 assert (N0:0<=real32 v) by lra.
 pose proof (Rmult_le_compat_l _ _ _ N0 J).
 unfold d in *. nra.
Qed.

Local Open Scope Z_scope.
Definition fly t y b n r v := AirLip.flight (S.tick t) y b n r v.
Definition limit t :=
 (forall y, entry t y -> y<=27183) /\
 (forall y b n r u s a m w v, entry t y ->
    fly t y b n r u -> 0<=n<=1 ->
    fly t (YawControl.slide r s) a m w v ->
    0<=m<=2 -> w<=29234) /\
 (forall b n v k, fly t 27023 b n (29456+65536*k) v -> 5<=n).
Lemma budget t : test t -> S.tables t -> AirLip.result t -> limit t.
Proof.
 intros D T0 [_ [_ [F _]]]. pose proof (entry_cap _ D T0) as C.
 split;[exact C|]. split.
 - intros y b n r u s a m w v P L N A M.
   pose proof (C _ P). destruct P as (x&z&p&q&v0&i&j&Y&_).
   destruct (F _ _ _ _ _ L) as [J _]. destruct (F _ _ _ _ _ A) as [K _].
   destruct (YawControl.sliding_limit r s) as [e E0].
   assert (S0:-32768<=YawControl.slide r s<=32767).
   { unfold YawControl.slide. apply SecondTurn.short_spec. }
   lia.
 - intros b n v k P. destruct (F _ _ _ _ _ P) as [B _]. lia.
Qed.

(** Motion envelope for a wider range of incoming headings than Edge1591.
    The last inequality controls the sum of X and southward movement. *)
Definition band q x z :=
 0<=q<=4 /\ 5191+19*q<=x<=5317+60*q /\ 5025-77*q<=z<=5228-46*q /\
 120*q<=G.side x z.
Definition step x z u w :=
 19<=u-x<=60 /\ -77<=w-z<= -46 /\ 120<=690*(u-x)+189*(w-z) /\ u-x-(w-z)<=118.
Lemma start x z t : 5191<=x<=5317 -> 5025<=z<=5228 ->
 G.road t x z -> band 0 x z.
Proof.
 intros X Z0 A. pose proof (G.start x z t X Z0 A). unfold band,G.band in *. lia.
Qed.
Lemma next q x z u w : band q x z -> q<4 -> step x z u w ->
 band (q+1) u w /\ (F.passes u w G.a \/ F.passes u w G.b).
Proof.
 unfold band,G.side,step. intros B K S0. split;[lia|].
 cbv [F.passes F.det G.a G.b Flight1591.crest]. lia.
Qed.
Lemma site d q x z t : G.mesh d -> band q x z -> G.road t x z ->
 exists i, R0.site d i t x z.
Proof.
 intros [A B] V [[-> | ->] L]; [exists 908|exists 909];
 unfold R0.site; split;try assumption;
 unfold MeshCasts.here,band in *;intuition lia.
Qed.
Local Open Scope R_scope.
Lemma shift x z u w h k :
 G.planes (IZR x) h (IZR z) -> G.planes (IZR u) k (IZR w) ->
 step x z u w -> 6<=k-h<=27/2.
Proof.
 intros [A B] [C D] [[X Y] [[Z0 V] [_ Q]]].
 apply IZR_le in X,Y,Z0,V,Q. rewrite minus_IZR in X,Y,Z0,V. rewrite !minus_IZR in Q.
 destruct B,D;lra.
Qed.
Definition grounded d := G.mesh d /\ forall q x z t u w,
 band q x z -> (q<4)%Z -> G.road t x z -> step x z u w ->
 band (q+1) u w /\ (F.passes u w G.a \/ F.passes u w G.b) /\
 forall s, G.road s u w ->
 let v:=H.height t x z in let f:=H.height s u w in
 5<=real32 f-real32 v<=14 /\ H.accepts_floor v f /\
 Float32.cmp Cgt v (Float32.add f (single_int 100))=false.
Lemma ground d : G.mesh d -> Plane32.all_faces d -> grounded d.
Proof.
 intros D T0. split;[exact D|]. intros q x z t u w B0 L A S0.
 destruct (next _ _ _ _ _ B0 L S0) as [B1 W].
 split;[exact B1|]. split;[exact W|]. intros s R.
 destruct (site _ _ _ _ _ D B0 A) as [i I].
 destruct (site _ _ _ _ _ D B1 R) as [j J].
 destruct (R0.project _ _ _ _ _ T0 I) as (h&Q&H1&Y1&C1).
 destruct (R0.project _ _ _ _ _ T0 J) as (k&N&H2&Y2&C2).
 pose proof (shift _ _ _ _ _ _ (G.project _ _ _ _ (proj1 A) Q)
    (G.project _ _ _ _ (proj1 R) N) S0).
 cbv zeta. split;[lra|]. apply G.accepts;try assumption;lra.
Qed.
Definition boundary :=
 mesh E.jp /\ mesh E.us /\ limit T.jp /\ limit T.us /\
 (forall x z t, (5191<=x<=5317)%Z -> (5025<=z<=5228)%Z -> G.road t x z -> band 0 x z) /\
 grounded E.jp /\ grounded E.us.
Theorem checked : boundary.
Proof.
 destruct meshes as [J U]. destruct Plane32.checked as [P1 P2].
 destruct table as [D1 D2]. destruct S.checked as [[B1 _] [B2 _]].
 destruct AirLip.checked as [_ [_ [A1 A2]]].
 exact (conj J (conj U (conj (budget _ D1 B1 A1) (conj (budget _ D2 B2 A2)
    (conj start (conj (ground _ (proj2 J) P1) (ground _ (proj2 U) P2))))))).
Qed.
End Turn1591.
Theorem turn_1591_checked : Turn1591.boundary. Proof. exact Turn1591.checked. Qed.
