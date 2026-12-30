(** Four ordinary immediate relaunches from the arch into the widened
    1541 / 1220 approach.  The calculator supplies the geometric regions.
    This proof charges the turn *after* the last first rebound to the
    same air controls that must preserve the incoming horizontal speed. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source GroundSource RailGate T11Facing
  RorySteering Rebound14 Direct1597 Spent1541 ResetChain.
Module FourReturns.
Local Open Scope Z_scope.

(** Joint time and height. For a partial movement count the control
    once. After 64 quarters pay for the remaining quarters linearly. *)
Definition bill m :=
  if (64 <=? Z.of_nat m) then 45*(Z.of_nat m+3)
  else 180*((Z.of_nat m+3)/4).
Definition test j m :=
  Spent1541.sum j m-2*Direct1597.dist (4*j-3)+180*j+bill m <=? 2812.
Lemma table : ResetChain.gain_test test=true.
Proof. vm_compute. reflexivity. Qed.
Lemma first j m k : 1<=j -> 4*j-3<=k -> (m<=64)%nat ->
 Spent1541.sum j m-2*Direct1597.dist k+180*j+bill m<=2812.
Proof.
 intros J K T.
 pose proof (ResetChain.from_gain test (Z.min j 19) m table ltac:(lia) T) as F.
 unfold test in F. apply Z.leb_le in F.
 assert (U:forall r, Spent1541.sum j r=Spent1541.sum (Z.min j 19) r).
 { intro r. induction r as [|r H];[reflexivity|].
   cbn [Spent1541.sum]. rewrite H. unfold Spent1541.vel,Spent1541.lift.
   replace (Z.min 75 (4*j)) with (Z.min 75 (4*Z.min j 19)) by lia. reflexivity. }
 assert (D:Direct1597.dist (4*Z.min j 19-3)+90*(j-Z.min j 19)<=Direct1597.dist k).
 { destruct (Z_le_gt_dec j 19) as [A|A].
   - rewrite Z.min_l by lia. pose proof (Spent1541.mono (4*j-3) k ltac:(lia)). lia.
   - rewrite Z.min_r by lia.
     change (2520+90*(j-19)<=Direct1597.dist k).
     unfold Direct1597.dist. rewrite (proj2 (Z.ltb_ge k 76) ltac:(lia)). lia. }
 rewrite U. lia.
Qed.
Lemma price j m k : 1<=j -> 4*j-3<=k ->
 Spent1541.sum j m-2*Direct1597.dist k+180*j+bill m<=2812.
Proof.
 intros J K. induction m as [|m IH].
 - apply first;lia.
 - destruct (Nat.leb_spec0 64 m) as [L|L];[|apply first;lia].
   cbn [Spent1541.sum]. unfold bill in *.
   rewrite (proj2 (Z.leb_le 64 (Z.of_nat m)) ltac:(lia)) in IH.
   rewrite (proj2 (Z.leb_le 64 (Z.of_nat (S m))) ltac:(lia)).
   assert (P:16<=Z.of_nat m/4) by (apply Z.div_le_lower_bound;lia).
   unfold Spent1541.vel,Spent1541.lift. lia.
Qed.
Local Open Scope R_scope.
Lemma climb s u t : ResetChain.timed s u t ->
 real32 u+22.5*IZR t<=real32 s+752.5.
Proof.
 intros (j&k&m&h&b&w&[J [[K _] [Q T]]]&A&B&C&E).
 pose proof (price j m k J K) as F.
 assert (P:(Spent1541.sum j m-2*Direct1597.dist k+180*t<=2812)%Z).
 { rewrite T. unfold bill in F.
   pose proof (Z.div_mod (Z.of_nat m+3) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_nat m+3) 4 ltac:(lia)).
   destruct (64<=?Z.of_nat m)%Z;lia. }
 destruct (Direct1597.height _ _ _ A) as [_ V]. pose proof (Spent1541.height _ _ _ _ C).
 apply IZR_le in Q,P. rewrite plus_IZR in Q.
 rewrite plus_IZR,minus_IZR,!mult_IZR in P. lra.
Qed.

(** Same speed variable and same movement count as in the vertical
    budget. A bounce does not itself reset the air controls. *)
Lemma acceleration table y v n z u :
 RorySteering.tables table -> Rebound14.leg table y v n z u ->
 real32 u<=real32 v+0.153*IZR n.
Proof.
 intros T L. induction L as [|n z u w r L I E];[lra|].
 destruct E as (ang&a&c&m&D&V&X&M&N&W&->).
 destruct (T _ _ _ D) as [_ [_ [Fc [K _]]]].
 destruct (RorySteering.speed_estimate _ _ _ V X M N Fc K) as [_ [_ U]].
 rewrite plus_IZR. nra.
Qed.

(** A reset may change yaw arbitrarily. g records what the ground
    update actually gains or loses, without assuming an empirical cap. *)
Definition cycle table s v u w g :=
 exists t a b hit, ResetChain.timed s u t /\
 Rebound14.leg table a v t b hit /\ g=real32 w-real32 hit.
Definition score s v u w g :=
 exists t, real32 u+20*IZR t<=real32 s+689 /\
           real32 u+22.5*IZR t<=real32 s+752.5 /\
           real32 w<=real32 v+g+0.153*IZR t.
Lemma charge table s v u w g : RorySteering.tables table ->
 cycle table s v u w g -> score s v u w g.
Proof.
 intros T (t&a&b&hit&H&L&->).
 destruct (ResetChain.budget_ok _ _ _ H) as [_ [_ U]].
 pose proof (acceleration _ _ _ _ _ _ T L). exists t. split;[exact U|].
 split;[apply climb;assumption|lra].
Qed.
Definition four table s v u w g := exists s1 s2 s3 v1 v2 v3 g1 g2 g3 g4,
 cycle table s v s1 v1 g1 /\ cycle table s1 v1 s2 v2 g2 /\
 cycle table s2 v2 s3 v3 g3 /\ cycle table s3 v3 u w g4 /\ g=g1+g2+g3+g4.
Lemma total table s v u w g : RorySteering.tables table ->
 four table s v u w g -> exists t,
 real32 u+20*IZR t<=real32 s+2756 /\
 real32 u+22.5*IZR t<=real32 s+3010 /\
 real32 w<=real32 v+g+0.153*IZR t.
Proof.
 intros T (s1&s2&s3&v1&v2&v3&g1&g2&g3&g4&A&B&C&D&->).
 destruct (charge _ _ _ _ _ _ T A) as (t1&U1&V1&W1).
 destruct (charge _ _ _ _ _ _ T B) as (t2&U2&V2&W2).
 destruct (charge _ _ _ _ _ _ T C) as (t3&U3&V3&W3).
 destruct (charge _ _ _ _ _ _ T D) as (t4&U4&V4&W4).
 exists (t1+t2+t3+t4)%Z. rewrite !plus_IZR. repeat split;lra.
Qed.

(** j counts movements to the final first rebound, n includes the
    landing control. y is unwrapped facing at that rebound. All five
    boxes are supersets, including the gaps in the retained yaw bins. *)
Definition band h j n y (lo:R) (a b c:Z) :=
 lo<=real32 h /\ (j<=a /\ n<=b /\ -40000<=y<=c)%Z.
Definition target h j n y :=
 band h j n y (-1268.375) 4 22 (-31430) \/
 band h j n y (-1225.478) 6 24 (-30920) \/
 band h j n y (-1225.478) 8 25 (-30922) \/
 band h j n y (-931.843) 6 29 (-33998) \/
 band h j n y (-797.403) 4 30 (-30415).

Lemma count20 s h t lo r : real32 s<= -1828.66 -> lo<=real32 h ->
 real32 h+20*IZR t<=real32 s+2756 ->
 -1828.66+2756-lo<20*IZR (r+1) -> IZR t<=IZR r.
Proof.
 intros S H A U. assert (LT:IZR t<IZR (r+1)) by lra.
 apply lt_IZR in LT. apply IZR_le. lia.
Qed.
Lemma count22 s h t : real32 s<= -1828.66 -> -1225.478<=real32 h ->
 real32 h+22.5*IZR t<=real32 s+3010 -> IZR t<=106.
Proof.
 intros S H A. assert (LT:IZR t<IZR 107) by lra.
 apply lt_IZR in LT. change (IZR t<=IZR 106). apply IZR_le;lia.
Qed.
Lemma difference y z k hi d :
 (-40000<=y<=hi)%Z -> (-23728<=z-65536*k<= -22689)%Z ->
 (d<= -23728-hi /\ d<=16000)%Z -> IZR d<=IZR (Z.abs (z-y)).
Proof.
 intros A B C. apply IZR_le.
 destruct (Z_le_gt_dec 0 k);lia.
Qed.
Definition necessary table := forall s v h w g a j y b n z u k,
 real32 s<= -1828.66 -> real32 v<=273.630 ->
 four table s v h w g -> target h j n y ->
 Rebound14.leg table a w j y b -> Rebound14.leg table y b n z u ->
 (-23728<=z-65536*k<= -22689)%Z -> 290<=real32 u -> 1.422<g.
Lemma necessary_ok table : RorySteering.tables table -> Rebound14.fare table ->
 necessary table.
Proof.
 intros T F s v h w g a j y b n z u k S V C H L R Z0 U.
 destruct (total _ _ _ _ _ _ T C) as (t&A&B&W).
 pose proof (acceleration _ _ _ _ _ _ T L) as P.
 destruct (Rebound14.price _ _ _ _ _ _ F R) as [Q _].
 unfold target,band in H.
 destruct H as [[Y [J [N D]]]|[[Y [J [N D]]]|[[Y [J [N D]]]|[[Y [J [N D]]]|[Y [J [N D]]]]]]];
 apply IZR_le in J,N.
 - pose proof (count20 _ _ _ _ 109 S Y A ltac:(rewrite plus_IZR;lra)).
   pose proof (difference _ _ _ _ 7702 D Z0 ltac:(lia)). lra.
 - pose proof (count22 _ _ _ S Y B).
   pose proof (difference _ _ _ _ 7192 D Z0 ltac:(lia)). lra.
 - pose proof (count22 _ _ _ S Y B).
   pose proof (difference _ _ _ _ 7194 D Z0 ltac:(lia)). lra.
 - pose proof (count20 _ _ _ _ 92 S Y A ltac:(rewrite plus_IZR;lra)).
   pose proof (difference _ _ _ _ 10270 D Z0 ltac:(lia)). lra.
 - pose proof (count20 _ _ _ _ 86 S Y A ltac:(rewrite plus_IZR;lra)).
   pose proof (difference _ _ _ _ 6687 D Z0 ltac:(lia)). lra.
Qed.
Definition boundary := necessary T11Facing.jp /\ necessary T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct RorySteering.checked as [[J _] [U _]].
 destruct Rebound14.scans as [A B].
 split.
 - exact (necessary_ok _ J (Rebound14.fare_ok _ A J)).
 - exact (necessary_ok _ U (Rebound14.fare_ok _ B U)).
Qed.
End FourReturns.
Theorem four_returns_checked : FourReturns.boundary.
Proof. exact FourReturns.checked. Qed.
