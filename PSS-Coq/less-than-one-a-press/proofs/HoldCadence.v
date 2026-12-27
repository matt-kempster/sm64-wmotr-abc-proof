(** Two lower-wall pushes at one proposed point. Between two such
    contacts measure progress toward the bend with the sum of the
    two wall normals. This is a local inequality, not a model of
    entering braking, of upper-body bonks or of the full engine. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate GroundSource RorySteering
  SkipPinData Drift HoldPairs.
Import PSSMesh.
Module HoldCadence.
Import SkipPinData.
Module H := HoldPairs.
Local Open Scope R_scope.

(** q and r are signed plane distances from the corner in the local
    frame. Allow .05 on each offset for the acceptance test and .1
    in the total projected position after the pushes. *)
Definition double d p a b c e before after :=
 let x := real32 a+real32 c in let z := real32 b+real32 e in
 let u := H.dot x z (real32 a) (real32 b) in
 let v := H.dot x z (real32 c) (real32 e) in
 In p H.bends /\ H.coeffs d p a b c e /\
 exists i j q r,
    i<=0 /\ j<=0 /\
    q=IZR (H.sx p)*real32 a*i+IZR (H.sz p)*real32 b*j /\
    r=IZR (H.sx p)*real32 c*i+IZR (H.sz p)*real32 e*j /\
    -481/20<=q /\ -481/20<=r /\ before=q+r /\
    -1/10<=after-(before+u*(24-q)+v*(24-r))<=1/10.

Definition facts d := forall p a b c e s t, double d p a b c e s t ->
 let x:=real32 a+real32 c in let z:=real32 b+real32 e in
 -481/10<=s<=0 /\ 9018/100-88/100*s<=t<=140 /\
 3762/1000<=x*x+z*z<=39/10 /\ 24*(x*x+z*z)-1/10<=t.
Lemma facts_ok d : H.vectors d -> facts d.
Proof.
 intros D p a b c e s t [I [L (i&j&q&r&A&B0&P&Q&U&V&W&R)]].
 destruct (D _ _ _ _ _ I L) as [A1 [B1 [C1 [D1 [J [M S]]]]]].
 assert (T:q<=0 /\ r<=0).
 { rewrite P,Q. split; nra. }
 clear A1 B1 C1 D1 I L A B0 P Q i j D.
 cbn zeta in *. unfold H.between,H.dot in *.
 set (x:=real32 a+real32 c) in *;set (z:=real32 b+real32 e) in *.
 set (u:=x*real32 a+z*real32 b) in *;set (v:=x*real32 c+z*real32 e) in *.
 assert (N:x*x+z*z=u+v) by (unfold u,v,x,z;ring).
 rewrite N in S |- *. repeat split; nra.
Qed.

(** The projected speed multiplier, before normal.y / 4. *)
Definition heading a b c e si co :=
 -((real32 a+real32 c)*real32 si + (real32 b+real32 e)*real32 co).
Lemma perpendicular a b c e si co :
 real32 si*real32 si+real32 co*real32 co<=1000001/1000000 ->
 let x:=real32 a+real32 c in let z:=real32 b+real32 e in
 heading a b c e si co*heading a b c e si co <= (x*x+z*z)* (1000001/1000000).
Proof.
 intros D x z. unfold heading. fold x z.
 pose proof (Rle_0_sqr (x*real32 co-z*real32 si)) as T. unfold Rsqr in T.
 pose proof (Rmult_le_compat_l (x*x+z*z) _ _ ltac:(nra) D). nra.
Qed.

Definition speed_limit d table := forall p a b c e q r s t k tri w si co V,
 double d p a b c e q r -> double d p a b c e s t ->
 In k H.floors -> face d k=Some tri -> K.lookup table w si co ->
 0<=V -> r-s<=heading a b c e si co*V*real32 (normal_y (normal tri))/4+1/10 ->
 188<V /\ ((1400<=k)%Z -> 190<V).
Lemma wall_speed d table : facts d -> H.horizontal d -> Drift.almost table ->
 speed_limit d table.
Proof.
 intros D G T p a b c e q r s t k tri w si co V P Q I M L U R.
 destruct (D _ _ _ _ _ _ _ P) as [_ [_ [[A B0] C]]].
 destruct (D _ _ _ _ _ _ _ Q) as [[_ S] _].
 pose proof (G _ _ I M) as N.
 pose proof (perpendicular a b c e si co (T _ _ _ L)) as J.
 cbn zeta in A,B0,C,J.
 set (x:=real32 a+real32 c) in *;set (z:=real32 b+real32 e) in *.
 set (u:=heading a b c e si co) in *.
 set (b0:=real32 (normal_y (normal tri))) in *.
 assert (T0:0<u).
 { destruct (Rlt_le_dec 0 u); [assumption|].
   assert (u*V<=0) by nra. assert (u*V*b0<=0) by nra. lra. }
 assert (E:18565/100< V*b0).
 { destruct (Rlt_le_dec (18565/100) (V*b0)) as [r1|r0]; [assumption|].
   pose proof (Rle_0_sqr (u-194/100)) as Y. unfold Rsqr in Y.
   pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ T0) r0) as W. nra. }
 unfold H.high in N. destruct (Z.leb_spec 1400 k).
 - split; [nra|intro; nra].
 - split; [nra|lia].
Qed.

(** A,B,C are three paired contacts. There are at least two quarters
    from A to B and just one from B to C. The projected approach on the
    last quarter has to jump sharply compared with the previous two. *)
Definition gap d := forall p a b c e q r s t x z u v,
 double d p a b c e q r -> double d p a b c e s t -> double d p a b c e x z ->
 u+v<=r-s -> u+20<t-x \/ v+20<t-x.
Lemma abrupt d : facts d -> gap d.
Proof.
 intros D p a b c e q r s t x z u v P Q L R.
 destruct (D _ _ _ _ _ _ _ P) as [_ [[_ U] _]].
 destruct (D _ _ _ _ _ _ _ Q) as [[_ J] [[V _] _]].
 destruct (D _ _ _ _ _ _ _ L) as [[_ X] _]. lra.
Qed.

(** Plain fixed-facing motion cannot provide that jump. In units of
    projected progress grant a full unit of error on each quarter.
    The two earlier quarters may have different grades and be six speed
    units slower. A longer gap is covered if its rest makes net progress. *)
Definition plain h V D :=
 exists n W, 94/100<=n<=1 /\ V-6<=W<=V /\ 0<=W /\
 -1<=D-h*n*W/4<=1.
Lemma stable h V u w : 0<=h<=2 -> 0<=V<=450 ->
 plain h V u -> plain h V w -> u<=w+20.
Proof.
 intros C B (n&a&N&A&P&E) (m&b&M&F0&R&D).
 assert (Y:n*a<=m*b+33) by nra.
 pose proof (Rmult_le_compat_l _ _ _ (proj1 C) Y). nra.
Qed.

Definition missing d table := forall p a b c e q r s t x z u v w si co V,
 double d p a b c e q r -> double d p a b c e s t -> double d p a b c e x z ->
 u+v<=r-s -> K.lookup table w si co -> 0<=V<=450 ->
 let h:=heading a b c e si co in
 0<=h -> plain h V u -> plain h V v -> plain h V (t-x) -> False.
Lemma no_change d table : facts d -> Drift.almost table -> missing d table.
Proof.
 intros D T p a b c e q r s t x z u v w si co V P Q L R F0 A h H0 U W J.
 destruct (D _ _ _ _ _ _ _ P) as [_ [_ [[_ S] _]]].
 pose proof (perpendicular a b c e si co (T _ _ _ F0)) as G. cbn zeta in G. fold h in G.
 assert (Z0:0<=h<=2) by nra.
 pose proof (stable _ _ _ _ Z0 A J U). pose proof (stable _ _ _ _ Z0 A J W).
 destruct (abrupt _ D _ _ _ _ _ _ _ _ _ _ _ _ _ P Q L R);lra.
Qed.

Definition result d table := facts d /\ speed_limit d table /\ gap d /\ missing d table.
Lemma result_ok d table : H.vectors d -> H.horizontal d -> Drift.almost table ->
 result d table.
Proof.
 intros G V A. pose proof (facts_ok _ G) as D.
 exact (conj D (conj (wall_speed _ _ D V A) (conj (abrupt _ D) (no_change _ _ D A)))).
Qed.
Definition boundary := H.boundary /\ result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 split; [exact H.checked|]. destruct H.checked as [_ [_ [_ [G [T [J U]]]]]].
 destruct Drift.checked as [_ [A [B0 _]]].
 exact (conj (result_ok _ _ J G A) (result_ok _ _ U T B0)).
Qed.
End HoldCadence.
Theorem hold_cadence_checked : HoldCadence.boundary.
Proof. exact HoldCadence.checked. Qed.
