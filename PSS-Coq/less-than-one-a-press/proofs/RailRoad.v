(** Pre-bounce floor queries in the ordinary 1033 flight. Tie the
    airborne timer to necessary intermediate road positions. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From PSS.Proofs Require Import Mesh Brake868 EarlyGround SkipGround
 Height1021 RoryApproach RailLip.
Import ListNotations PSSMesh.
Module RailRoad.
Module B := Brake868.
Module E := EarlyGround.
Module A := RoryApproach.
Local Open Scope Z_scope.
Definition check t :=
 (B.y (normal t) <=? 0) || (B.high B.y t <? -4566) ||
 ((-3893 <=? B.low B.y t) || (B.high B.px t <=? -5685)) &&
 ((-3968 <=? B.low B.y t) || (B.high B.px t <=? -5822)) &&
 ((-4043 <=? B.low B.y t) || (B.high B.px t <=? -5845)).
Definition rows d := forallb (fun j =>
 match B.decode d (Z.of_nat j) with Some t=>check t | None=>false end)
 (seq 0 1126).
Local Open Scope R_scope.

(** q counts completed movements. The next air movement still needs
    to steer without switching to freefall. Its floor is selected at
    the body-corrected position. Half a unit is allowed between the
    projected height and the single-precision support test. *)
Definition positions d := forall i t x y z h (q:Z),
 (0<=i<1126)%Z -> B.decode d i=Some t -> (0<B.y (normal t))%Z ->
 E.projected t x y z -> -2406<=h<= -2385 -> (30<=q<=32)%Z ->
 -1/2<=h+741-75*IZR q-y<=500+1/2 ->
 x<= -5685 /\ ((31<=q)%Z -> x<= -5822) /\ (q=32%Z -> x<= -5845) /\
 -2905<=4825*(h+741-75*IZR q+1/2+4034)+456*(z+1778).
Lemma positions_ok d : rows d=true -> A.roads d=true -> positions d.
Proof.
 intros C R i t x y z h q I F U P H Q G.
 unfold rows in C. apply forallb_forall with (x:=Z.to_nat i) in C.
 2: { apply in_seq. lia. }
 rewrite Z2Nat.id in C by lia. rewrite F in C.
 unfold A.roads in R. apply andb_true_iff in R as [_ R].
 apply forallb_forall with (x:=Z.to_nat i) in R.
 2: { apply in_seq. lia. }
 unfold A.road_row in R. rewrite Z2Nat.id in R by lia. rewrite F in R.
 destruct (SkipGround.project _ _ _ _ P) as [[_ L] [Y _]].
 unfold check in C.
 rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.ltb_lt in C.
 rewrite !orb_true_iff,!Z.leb_le in R.
 assert (K:(q=30 \/ q=31 \/ q=32)%Z) by lia.
 assert (Bound: -4566<=y< -3893).
 { destruct K as [-> | [-> | ->]];lra. }
 destruct Y as [YL YU].
 assert (T:(-4566<=B.high B.y t)%Z) by (apply le_IZR;lra).
 destruct C as [[N|N]|[[J M] D]];try lia.
 destruct R as [[N|N]|R];try lia.
 pose proof (proj1 (A.plane_span _ _ _ _ P)) as F0.
 apply IZR_le in R. unfold A.height_term in F0.
 split;[destruct J as [J|J];apply IZR_le in J;lra|].
 split.
 - intros W. destruct M as [M|M];apply IZR_le in M;
     destruct K as [-> | [-> | ->]];try lia;lra.
 - split;[intros E0;subst q;destruct D as [D|D];apply IZR_le in D;lra|lra].
Qed.

(** A high enough uphill floor cannot provide live clearance. Combine
    the road slope over the three rebound faces with the trigger test.
    z' is the live integer column at the first freefall check. *)
Definition clearance d := forall i t x y z j u X Y Z0 k g,
 In i [1410%Z;1417%Z;1585%Z] -> face d i=Some t -> E.projected t x y z ->
 (0<=j<1126)%Z -> B.decode d j=Some u -> (0<B.y (normal u))%Z ->
 E.projected u X Y Z0 -> -8191<Y ->
 500<g -> g<=A.rise k+y-Y+2 ->
 4825*(498-A.rise k)-2905 < 456*(Z0-z).
Lemma clearance_ok d : A.roads d=true -> clearance d.
Proof.
 intros H i t x y z j u X Y Z0 k g I T P J F N Q V G M.
 pose proof (A.road_drop_ok _ H i t x y z j u X Y Z0 I T P J F N Q V). lra.
Qed.
Definition boundary := Height1021.JP.timer=true /\ Height1021.US.timer=true /\
 positions E.jp /\ positions E.us /\ clearance E.jp /\ clearance E.us.
Theorem checked : boundary.
Proof.
 destruct Height1021.inputs as [J [U _]].
 split;[exact J|]. split;[exact U|].
 split;[apply positions_ok;[vm_compute;reflexivity|exact A.roads_jp]|].
 split;[apply positions_ok;[vm_compute;reflexivity|exact A.roads_us]|].
 exact (conj (clearance_ok _ A.roads_jp) (clearance_ok _ A.roads_us)).
Qed.
End RailRoad.
Theorem rail_road_checked : RailRoad.boundary.
Proof. exact RailRoad.checked. Qed.
