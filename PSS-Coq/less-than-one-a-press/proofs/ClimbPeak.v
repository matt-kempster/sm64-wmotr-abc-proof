(** The first east bend. A continuous bound on a specified family
    of slides, followed by a bound on the actual binary32 floor value.
    In particular the two stretches allow the push without reflection
    seen on sample 6700. Neither the reflection count nor the motion
    bounds are asserted for every possible approach. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 SkipGround Plane32 InsideRail Uphill ClimbRoad FloorWindow FrontData.
Import ListNotations PSSMesh.
Module ClimbPeak.
Module E := EarlyGround.
Module B := Brake868.
Module P := Plane32.
Local Open Scope Z_scope.
Definition bend := [1409;1412;1420].
Definition limit t k :=
 B.high (SkipGround.plane (-k) (4*k) 1000) t + k*4642 <=? -3939187.
Definition terrain d := forallb (fun id =>
 match B.decode d (id-683) with
 | Some t => negb (InsideRail.wall t) && (0 <? B.y (normal t)) &&
   (limit t 0 || limit t 37 || limit t 42)
 | None => false end) bend.
Lemma maps : terrain E.jp=true /\ terrain E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Height for a particular integer floor query, independent of whether
    the surrounding controller states are reached. *)
Definition peak d := match face d 1412 with
 | Some t => PSSWindow.passes (-5875) (-2620) t /\
   FrontData.same (P.at_height (P.make t) (-5875) (-2620)) (word 3312865263)=true
 | None => False end.
Lemma peaks : peak E.jp /\ peak E.us.
Proof. split;vm_compute;repeat split;congruence. Qed.

Local Open Scope R_scope.
(** Project on x - 4z. The 1067 normal pushes in the decreasing
    direction. t is lateral steering, r is speed renormalization,
    h is the projected slope addition. e covers aggregate error
    before friction. A separate allowance covers the observed net
    displacement, including the correction, in the same projection. *)
Definition poll u v d :=
 exists x z t r h e f,
   u=x-4*z /\ x*x+z*z<=1601/100 /\
   -5001/100000<=t<=5001/100000 /\ 998/1000<=r<=1002/1000 /\
   h<= -46/10 /\ e<=1/100 /\ 95/100<=f<=1001/1000 /\
   v=((x+z*t-4*(z-(x+z*t)*t))*r+h+e)*f /\
   0<=v /\ d<=v+1/100.
Lemma slow u v d : poll u v d ->
 u<=1651/100 /\ v<=u-357/100 /\ d<=v+1/100 /\ 0<=v.
Proof.
 intros (x&z&t&r&h&e&f&A&S&T&R&H&L&F&V&Q&D).
 assert (M:u<=1651/100 /\ -1651/100<=4*x+z<=1651/100 /\ -401/100<=z<=401/100).
 { subst u. clear - S. pose proof (Rle_0_sqr (4*x+z)).
   pose proof (Rle_0_sqr (x-4*z)). unfold Rsqr in *. repeat split;nra. }
 set (a:=x+z*t-4*(z-(x+z*t)*t)) in *.
 assert (G:a<=u+87/100).
 { assert (H0:z*t*t<=101/10000) by
     (assert (0<=t*t<=251/100000) by nra;nra).
   assert ((4*x+z)*t<=826/1000) by nra.
   unfold a. nra. }
 assert (J:a*r<=u+91/100) by nra.
 assert (K:a*r+h+e<=u-368/100) by lra.
 assert (K0:0<=a*r+h+e) by nra.
 repeat split;try lra. nra.
Qed.

(** A stretch ends on the update of the next reflection, or sooner.
    The measured pre-reflection velocity supplies that update's motion.
    The restored vector starts the following stretch. *)
Inductive stretch : R -> R -> Prop :=
 | done u : stretch u 0
 | more u v d a : poll u v d -> stretch v a -> stretch u (d+a).

Lemma budget u a : stretch u a -> a<=3038/100.
Proof.
 intros H. inversion H as [|u0 u1 d1 a1 P1 S1];subst;[lra|].
 pose proof (slow _ _ _ P1). clear P1 H.
 inversion S1 as [|v1 u2 d2 a2 P2 S2];subst;[lra|].
 pose proof (slow _ _ _ P2). clear P2 S1.
 inversion S2 as [|v2 u3 d3 a3 P3 S3];subst;[lra|].
 pose proof (slow _ _ _ P3). clear P3 S2.
 inversion S3 as [|v3 u4 d4 a4 P4 S4];subst;[lra|].
 pose proof (slow _ _ _ P4). clear P4 S3.
 inversion S4 as [|v4 u5 d5 a5 P5 S5];subst;[lra|].
 pose proof (slow _ _ _ P5). lra.
Qed.

Definition reach X Z0 :=
 exists x z u v a b,
 -5874<=x<= -5872 /\ -2612<=z<= -2610 /\
 stretch u a /\ stretch v b /\ X-4*Z0<=x-4*z+a+b+5.
Lemma range X Z0 : reach X Z0 -> X-4*Z0<=4642.
Proof.
 intros (x&z&u&v&a&b&A&C&D&F&G).
 pose proof (budget _ _ D). pose proof (budget _ _ F). lra.
Qed.

Lemma level k t x y z : (0<=k)%Z -> E.projected t x y z ->
 reach x z -> limit t k=true -> 1000*y<= -3939187.
Proof.
 intros A Q R L. apply IZR_le in A.
 pose proof (range _ _ R) as H.
 destruct (SkipGround.project _ _ _ _ Q) as [_ [_ [_ M]]].
 specialize (M (Z.opp k) (4*k)%Z 1000%Z).
 unfold SkipGround.spans in M. rewrite opp_IZR,mult_IZR in M.
 unfold limit in L. apply Z.leb_le,IZR_le in L. rewrite plus_IZR,mult_IZR in L.
 clear - M H A L. nra.
Qed.
Definition ceiling d := forall id t x y z, In id bend ->
 B.decode d (id-683)=Some t -> (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) -> reach (IZR x) (IZR z) ->
 real32 (P.at_height (P.make t) x z)<= -3939062/1000.
Lemma top d : terrain d=true -> P.all_faces d -> ceiling d.
Proof.
 intros H F id t x y z I D X Z0 Q R.
 unfold terrain in H. rewrite forallb_forall in H. specialize (H _ I).
 rewrite D,!andb_true_iff,negb_true_iff,!orb_true_iff in H.
 destruct H as [[W U] L].
 assert (J:(0<=id-683<1126)%Z).
 { unfold bend in I. cbn [In] in I. lia. }
 destruct (proj2 (F _ _ J D W) _ _ _ X Z0 Q) as [_ M].
 assert (K:1000*y<= -3939187).
 { destruct L as [[L|L]|L]; (eapply level;[|exact Q|exact R|exact L];lia). }
 lra.
Qed.
(** Separate contact test along the 1067 plane. U is the uphill
    component, W positive inward, g the excess over the 50 radius.
    For a first new contact the free motion is valid up to that
    query. Only the corresponding prefix of the stretch is needed.
    The component bounds come from the interval calculation. *)
Definition second u w :=
 (0<u<=2924/1000 /\ 571/1000<=w) \/
 (0<u<=1918/1000 /\ 450/1000<=w) \/
 (0<u<=922/1000 /\ 383/1000<=w).
Lemma bounced u w s v : second u w -> 0<s ->
 s*s=u*u+w*w -> v*s<= -4*w+3/100*s -> v<= -73/100.
Proof.
 intros A B C D.
 assert (K:194/1000*u<=w /\ 0<u) by (unfold second in A;destruct A as [A|[A|A]];split;lra).
 assert (0<=(w-194/1000*u)*(w+194/1000*u)) by (apply Rmult_le_pos;lra).
 assert (76/100*s<=4*w) by nra. nra.
Qed.
Definition flow u w U W :=
   0<U<=u-88/100 /\
   let k:=w+51/1000*u+1/10 in
   (W<=95/100*k \/ W<=1001/1000*k).
Definition shift w d :=
 d<=98/100*w+8/1000 \/ d<=w+8/1000.
Definition separated w g :=
 forall q d, 1/4<=q<=1 -> shift w d -> g-q*d>5/1000.
(** Recursive over the finite certificate, with an extra impossibility
    check on an uphill update beyond its end. *)
Fixpoint beyond (n:nat) (u w g:R) : Prop :=
 match n with
 | O => forall U W, ~ flow u w U W
 | S m => forall U W, flow u w U W ->
     separated W g /\ forall d, shift W d -> beyond m U W (g-d)
 end.
Lemma stage n u0 w0 g0 u1 w1 g1 :
 u0-88/100<=u1 ->
 95/100*(w0+51/1000*u0+1/10)<=w1 ->
 1001/1000*(w0+51/1000*u0+1/10)<=w1 ->
 (forall d, shift w1 d -> g1<=g0-d) ->
 5/1000<g1 -> (forall d, shift w1 d -> 5/1000<g0-d/4) ->
 (forall u w g, u<=u1 -> w<=w1 -> g1<=g -> beyond n u w g) ->
 forall u w g, u<=u0 -> w<=w0 -> g0<=g -> beyond (S n) u w g.
Proof.
 intros A B C D H F K u w g L P Q U W [I J].
 assert (R:W<=w1) by (cbv zeta in J;destruct J;lra).
 assert (M:forall d, shift W d -> shift w1 d)
   by (unfold shift;intros d [V|V];[left|right];lra).
 split.
 - intros q d T V. specialize (M _ V).
   specialize (D d M). specialize (F d M). destruct (Rle_dec d 0);nra.
 - intros d V. specialize (D _ (M _ V)). apply K;lra.
Qed.
Definition clear := forall u w s V U g, second u w -> 0<s ->
 s*s=u*u+w*w -> V*s<= -4*w+3/100*s ->
 U<=4001/1000 -> -2/100<=g -> beyond 4 U V g.
Lemma clearance : clear.
Proof.
 assert (C:forall u w g, u<=4001/1000 -> w<= -73/100 -> -2/100<=g -> beyond 4 u w g).
 { apply (stage _ _ _ _ (3121/1000) (-404/1000) (367/1000));
     try (unfold shift;intros;lra).
   apply (stage _ _ _ _ (2241/1000) (-137/1000) (493/1000));
     try (unfold shift;intros;lra).
   apply (stage _ _ _ _ (1361/1000) (78/1000) (407/1000));
     try (unfold shift;intros;lra).
   apply (stage _ _ _ _ (481/1000) (248/1000) (151/1000));
     try (unfold shift;intros;lra).
   intros u w g L _ _ v a [T _]. lra. }
 intros u w s V U g A B J D F G0.
 exact (C _ _ _ F (bounced u w s V A B J D) G0).
Qed.

Definition boundary := clear /\ Uphill.maps=true /\ peak E.jp /\ peak E.us /\
 ceiling E.jp /\ ceiling E.us.
Lemma checked : boundary.
Proof.
 split;[exact clearance|].
 destruct P.checked as [A C]. exact (conj Uphill.maps_ok (conj (proj1 peaks)
 (conj (proj2 peaks) (conj (top _ (proj1 maps) A) (top _ (proj2 maps) C))))).
Qed.
End ClimbPeak.
Theorem climb_peak_checked : ClimbPeak.boundary.
Proof. exact ClimbPeak.checked. Qed.
