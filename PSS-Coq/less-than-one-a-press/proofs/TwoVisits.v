(** Two different collision polls with an intervening trip uphill.
    A geometric window does not imply that an action is available,
    that the star is tangible, or that the two states are connected. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh BoxStar NearFinish PickupWindows SkipPin
  RoryThird Brake868 SkipGround EarlyGround.
Import PSSMesh.
Module TwoVisits.
Local Open Scope Z_scope.

(** Stored vy after movement n matters to the hit from below. *)
Definition roll n :=
 114 <= NearFinish.rise 30 n < 284 /\ 0 <= 30-4*n.
Lemma timing n : 0<=n -> (roll n <-> n=6 \/ n=7).
Proof.
 intro H. unfold roll,NearFinish.rise. change ((30+78)/4) with 27.
 split.
 - intros [A V]. rewrite Z.min_l in A by lia. nia.
 - intros [E|E]; subst n; rewrite Z.min_l by lia; lia.
Qed.

(** A linear bound on each whole low triangle, including the narrow
    supports around 982. The data comes from the two generated maps. *)
Definition cut d n :=
 match Brake868.decode d (Z.of_nat n) with
 | Some t =>
 (Brake868.y (normal t)<=?0) || (Brake868.high Brake868.y t <? -3955) ||
 (-3500 <? Brake868.low Brake868.y t) ||
 (Brake868.high (SkipGround.plane 0 1 4) t <=? -17395)
 | None => false end.
Definition cuts d := forallb (cut d) (seq 0 1126).
Lemma maps : cuts EarlyGround.jp=true /\ cuts EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Definition late d n :=
 match Brake868.decode d (Z.of_nat n) with
 | Some t =>
 (Brake868.y (normal t)<=?0) || (Brake868.high Brake868.y t <? -4167) ||
 (-3410 <? Brake868.low Brake868.y t) || (Brake868.high Brake868.z t <? -68) ||
 (Brake868.high (SkipGround.plane 0 1 10) t <=? -41752)
 | None => false end.
Definition late_map d := forallb (late d) (seq 0 1126).
Lemma late_maps : late_map EarlyGround.jp=true /\ late_map EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition middle x z := -6467<=x<= -6303 /\ 5688<=z<=5852.
Definition first x y z v :=
 BoxStar.radius_test x z /\ BoxStar.box_y y /\ y< -4200 /\ 0<=v.
Definition lane x z := -6418<=x<= -6352 /\ 5658<=z<=5882.
Lemma along x y z v : lane x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v.
Proof.
 unfold lane,first,BoxStar.box_y. intros A B C. split;[|lra].
 apply BoxStar.inside.
 pose proof (BoxStar.square_max (x+6385) 33 ltac:(lia) ltac:(lra)).
 pose proof (BoxStar.square_max (z-5770) 112 ltac:(lia) ltac:(lra)). lra.
Qed.
Lemma hit x y z v : middle x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v.
Proof.
 unfold middle,first,BoxStar.box_y. intros A B C. split;[apply BoxStar.inner_ok;left|];lra.
Qed.
Definition second x y z := middle x z /\ -4325<=y<= -4115.
Lemma take x y z : second x y z -> PickupWindows.contact x y z.
Proof.
 unfold second,middle,PickupWindows.contact,BoxStar.star_y.
 intros [H Y]. split;[apply BoxStar.inner_ok;left|];lra.
Qed.

(** Aligned rebound on 1585, followed by fourteen full updates.
    Bounds on actual displacement are explicit premises. The nominal
    Z increment sums s + 0.15*k for k=1..14. *)
Definition return_leg := forall x y z s X Y Z0,
 -6425<=x<= -6345 -> -4484<=y<= -4477 -> 2920<=z<=2980 ->
 197<=s<=201 -> -42<=X-x<=42 -> 160<=Y-y<=162 ->
 -2<=Z0-z-(14*s+63/4)<=2 ->
 second X Y Z0 /\ PickupWindows.contact X Y Z0.
Lemma arrive : return_leg.
Proof.
 intros x y z s X Y Z0 A B C D E F G.
 assert (K:second X Y Z0) by (unfold second,middle;lra).
 exact (conj K (take _ _ _ K)).
Qed.

(** A fresh zero-lift flight, with the first bounce still unused.
    Allow the 78-unit floor query tolerance, truncation and arithmetic
    slack. We even ignore the final descending quarter before contact.
    The Z budget grants the entire last movement, up to 2.86 speed
    loss per update going forward, and 150 extra net units. *)
Definition approach d := forall x y z h w i,
 RoryThird.live d x y z ->
 -4486<=h<= -4477 -> 2920<=w<=3005 ->
 (1<=i /\ SkipPin.rate i=75)%Z ->
 IZR (SkipPin.drop (i-1))<=y-h+81 ->
 w<=z+201*IZR i+143/100*IZR i*(IZR i-1)+150 ->
 -3500<y.
Lemma exclude d : cuts d=true -> approach d.
Proof.
 intros C x y z h w i (a&t&I&T&U&P&L) B W [N V] Fall Travel.
 unfold SkipPin.rate in V. assert (K:(19<=i)%Z) by lia.
 assert (M:(612<=SkipPin.drop (i-1))%Z).
 { destruct (Z.eq_dec i 19) as [->|E];[change (612<=612)%Z;lia|].
   pose proof (SkipPin.gravity (i-1) ltac:(lia)). lia. }
 destruct (SkipPin.gravity (i-1) ltac:(lia)) as [_ [_ [_ [A _]]]].
 apply IZR_le in K,M,A. rewrite minus_IZR,mult_IZR,minus_IZR in A.
 destruct (SkipGround.project _ _ _ _ P) as [_ [D [_ F]]].
 specialize (F 0%Z 1%Z 4%Z). unfold SkipGround.spans in D,F.
 unfold cuts in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold cut in C. rewrite Z2Nat.id in C by lia. rewrite T in C.
 rewrite !orb_true_iff,!Z.leb_le,!Z.ltb_lt in C.
 destruct C as [[[C|C]|C]|C];[lia|apply IZR_lt in C;lra|apply IZR_lt in C;lra|].
 apply IZR_le in C.
 apply Rnot_le_lt. intro Low.
 assert (Short:IZR i<=26) by lra.
 assert (0<=(IZR i-19)*(26-IZR i)) by (apply Rmult_le_pos;lra).
 nra.
Qed.

(** With at least 43 successive air movements, the test thirteen
    movements before impact runs with age at least 30. Even twelve
    complete falls at terminal velocity require a nearby floor higher
    than the road there. Allow the floor query 80 units above Mario. *)
Definition clock d := forall i x y z f h w,
 (1<=i)%Z ->
 -4486<=h<= -4477 -> 2920<=w<=3005 ->
 ( (43<=i)%Z ->
   RoryThird.live d x f z /\ y-500<=f<=y+80 /\
   IZR (SkipPin.drop (i-1) - SkipPin.drop (i-13))<=y-h+81 /\
   y-h<=IZR (SkipPin.drop i - SkipPin.drop (i-13))+2 /\
   w<=z+201*13+143/100*13*12+150) ->
 (i<=42)%Z.
Lemma timeout d : late_map d=true -> clock d.
Proof.
 intros C i x y z f h w N B W F.
 destruct (Z_lt_ge_dec i 43) as [K|K];[lia|].
 destruct (F ltac:(lia)) as [(a&t&I&T&U&P&L) [[Lo Hi] [D1 [D2 Travel]]]].
 assert (D:(SkipPin.drop (i-1)-SkipPin.drop (i-13)=900 /\
            SkipPin.drop i-SkipPin.drop (i-13)=975)%Z).
 { unfold SkipPin.drop.
   destruct (Z.leb_spec (i-1) 19), (Z.leb_spec (i-13) 19), (Z.leb_spec i 19);split;lia. }
 rewrite (proj1 D) in D1. rewrite (proj2 D) in D2.
 destruct (SkipGround.project _ _ _ _ P) as [_ [H [G M]]].
 specialize (M 0%Z 1%Z 10%Z). unfold SkipGround.spans in H,G,M.
 unfold late_map in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold late in C. rewrite Z2Nat.id in C by lia. rewrite T in C.
 rewrite !orb_true_iff,!Z.leb_le,!Z.ltb_lt in C.
 destruct C as [[[[C|C]|C]|C]|C];[lia|apply IZR_lt in C;lra|
  apply IZR_lt in C;lra|apply IZR_lt in C;lra|apply IZR_le in C;lra].
Qed.
(** The new JP line is a different return, west of the straight
    target and faster. These boxes certify the vertical crossing
    and pickup tests, not the controls or the intervening collisions. *)
Definition west := forall x y z X Y Z0,
 -6820<=x<= -6815 -> -4453<=y<= -4445 -> 2610<=z<=2660 ->
 355<=X-x<=510 -> -1<=Y-y-(15*(75/2)-2*15*14)<=1 ->
 3080<=Z0-z<=3190 ->
 -3057-IZR (SkipPin.drop 28)-75/4>y /\
 -3057-IZR (SkipPin.drop 28)-2*(75/4)<=y /\
 second X Y Z0 /\ PickupWindows.contact X Y Z0.
Lemma western : west.
Proof.
 intros x y z X Y Z0 A B C D E F.
 change (SkipPin.drop 28) with 1359%Z.
 assert (G:second X Y Z0) by (unfold second,middle;lra).
 split; [lra|]. split; [lra|]. exact (conj G (take _ _ _ G)).
Qed.
Definition boundary :=
 west /\
 clock EarlyGround.jp /\ clock EarlyGround.us /\
 (forall x y z v, lane x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v) /\
 (forall n, (0<=n)%Z -> (roll n <-> n=6%Z \/ n=7%Z)) /\
 (forall x y z v, middle x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v) /\
 (forall x y z, second x y z -> PickupWindows.contact x y z) /\
 return_leg /\ approach EarlyGround.jp /\ approach EarlyGround.us.
Lemma checked : boundary.
Proof.
 split;[exact western|].
 split;[exact (timeout _ (proj1 late_maps))|].
 split;[exact (timeout _ (proj2 late_maps))|].
 split; [exact along|].
 exact (conj timing (conj hit (conj take (conj arrive
    (conj (exclude _ (proj1 maps)) (exclude _ (proj2 maps))))))).
Qed.
End TwoVisits.
Theorem two_visits_checked : TwoVisits.boundary.
Proof. exact TwoVisits.checked. Qed.
