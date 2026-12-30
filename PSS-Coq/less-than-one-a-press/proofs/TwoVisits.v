(** Two different collision polls with an intervening trip uphill.
    A geometric window does not imply that an action is available,
    that the star is tangible, or that the two states are connected. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh BoxStar NearFinish PickupWindows SkipPin
  RoryThird Brake868 SkipGround EarlyGround RoryArch.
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
(** Supported returns to the already exposed star. The slope test is
    independent of which action Mario can bring onto each triangle. *)
Local Open Scope Z_scope.
Definition returning d n :=
 match Brake868.decode d (Z.of_nat n) with
 | Some t =>
 (Brake868.y (normal t)<=?0) || (Brake868.high Brake868.y t<=? -4484) ||
 (-3057 <=? Brake868.low Brake868.y t) ||
 (RoryArch.slippery t &&
  ((-3938 <? Brake868.low Brake868.y t) ||
   (Brake868.high (SkipGround.plane 0 1 10) t <=? -41425)))
 | None => false end.
Definition terrain d := forallb (returning d) (seq 0 1126).
Lemma terrain_jp : terrain EarlyGround.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma terrain_us : terrain EarlyGround.us=true. Proof. vm_compute. reflexivity. Qed.

(** Ordinary +30 rollout, no additional impulse. *)
Lemma roll_budget n : 0<=n -> 10*NearFinish.rise 30 n+220*n<=3640.
Proof.
 intro N. unfold NearFinish.rise. change ((30+78)/4) with 27.
 assert (0<=(n-13)*(n-14)) by (destruct (Z_le_gt_dec n 13);nia).
 destruct (Z.min_spec n 27) as [[L E]|[L E]];rewrite E;nia.
Qed.
Definition flight a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=NearFinish.height i j in
 (h<=?166) && (5*h+149*(i+j)<=?2541).
Lemma flights : forallb (fun i=>forallb (flight i) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma flight_budget i j : 1<=i -> 0<=j ->
 NearFinish.height i j<=166 /\ 5*NearFinish.height i j +149*(i+j)<=2541.
Proof.
 intros I J. pose proof flights as G.
 assert (1<=NearFinish.clip i<=30 /\ 0<=NearFinish.clip j<=30) by (unfold NearFinish.clip;lia).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (NearFinish.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (NearFinish.clip j)) ltac:(apply in_seq;lia)).
 unfold flight in G. rewrite !Z2Nat.id in G by lia.
 rewrite andb_true_iff,!Z.leb_le in G.
 pose proof (NearFinish.clip_i i j I). pose proof (NearFinish.clip_j (NearFinish.clip i) j J).
 assert (NearFinish.clip i<=i /\ NearFinish.clip j<=j) by (unfold NearFinish.clip;lia).
 lia.
Qed.

Local Open Scope R_scope.
Definition slopes d := forall a t x y z, (0<=a<1126)%Z ->
 Brake868.decode d a=Some t -> (0<Brake868.y (normal t))%Z ->
 EarlyGround.projected t x y z -> -4484<y< -3057 ->
 RoryArch.slippery t=true /\ (y<= -3938 -> 10*y+z<= -41425).
Lemma slope_band d : terrain d=true -> slopes d.
Proof.
 intros C a t x y z I T U P H.
 destruct (SkipGround.project _ _ _ _ P) as [_ [HY [_ M]]].
 specialize (M 0%Z 1%Z 10%Z). unfold SkipGround.spans in HY,M.
 unfold terrain in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold returning in C. rewrite Z2Nat.id in C by lia. rewrite T in C.
 rewrite !orb_true_iff,andb_true_iff,orb_true_iff,!Z.leb_le,Z.ltb_lt in C.
 destruct C as [[[C|C]|C]|[R C]];[lia|apply IZR_le in C;lra|apply IZR_le in C;lra|].
 split;[exact R|]. intros. destruct C as [D|D];[apply IZR_lt in D|apply IZR_le in D];lra.
Qed.
Lemma road_or_deck d : slopes d -> forall x y z, RoryThird.live d x y z ->
 y<= -3938 -> y<= -4484 \/ 10*y+z<= -41425.
Proof.
 intros S x y z (a&t&I&T&U&P&L) D.
 destruct (Rle_dec y (-4484)); [left;assumption|right].
 exact (proj2 (S a t x y z I T U P ltac:(lra)) D).
Qed.

(** Answer for direct overlap, including the circular part outside
    the inscribed cuboid. Z is actual net travel including any pushes.
    The flight estimate allows one bounce. For the lower Z-press
    target on the deck we additionally restrict upward snap. *)
Definition descent d := forall x y z X Y Z0, RoryThird.live d x y z -> y<= -3938 ->
 BoxStar.radius_test X Z0 ->
 (forall n, (0<=n)%Z -> Y<=y+2+IZR (NearFinish.rise 30 n) ->
   Z0<=z+150+220*IZR n -> Y< -4325) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (NearFinish.height i j) ->
   (Z0<=z+150+190*IZR (i+j) -> Y< -4325) /\
   (Z0<=z+150+149*IZR (i+j) ->
    (y<= -4484 -> 2*(Y-y-2)<=IZR (NearFinish.height i j)-80) -> Y< -4435)).
Lemma no_descent d : slopes d -> descent d.
Proof.
 intros S x y z X Y Z0 L D R.
 pose proof (road_or_deck d S _ _ _ L D) as A.
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
 split.
 - intros n N H T. pose proof (proj1 (proj2 (NearFinish.arcs n N))) as V.
   pose proof (roll_budget n N) as K. apply IZR_le in K,V.
   rewrite plus_IZR,!mult_IZR in K. destruct A;lra.
 - intros i j I J H. destruct (flight_budget i j I J) as [M C].
   pose proof (proj1 (proj2 (PickupWindows.bound i j I J))) as B.
   apply IZR_le in M,C,B. rewrite plus_IZR,!mult_IZR in C,B.
   split; [destruct A;lra|]. intros T W. destruct A as [P|P];[specialize (W P)|];lra.
Qed.

Definition roll_star := forall x y z Y n, (0<=n)%Z ->
 Y<=y+IZR (NearFinish.rise 30 n) ->
 (y<= -4484 -> Y<= -4356) /\ (PickupWindows.contact x Y z -> -4453<=y).
Lemma roll_star_ok : roll_star.
Proof.
 intros x y z Y n N V. pose proof (proj1 (proj2 (NearFinish.arcs n N))) as U.
 apply IZR_le in U. unfold PickupWindows.contact,BoxStar.star_y. lra.
Qed.
Definition boundary :=
 roll_star /\ slopes EarlyGround.jp /\ slopes EarlyGround.us /\
 descent EarlyGround.jp /\ descent EarlyGround.us /\
 west /\
 clock EarlyGround.jp /\ clock EarlyGround.us /\
 (forall x y z v, lane x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v) /\
 (forall n, (0<=n)%Z -> (roll n <-> n=6%Z \/ n=7%Z)) /\
 (forall x y z v, middle x z -> -4364<=y<= -4358 -> 2<=v<=6 -> first x y z v) /\
 (forall x y z, second x y z -> PickupWindows.contact x y z) /\
 return_leg /\ approach EarlyGround.jp /\ approach EarlyGround.us.
Lemma checked : boundary.
Proof.
 pose proof (slope_band _ terrain_jp) as JP. pose proof (slope_band _ terrain_us) as US.
 split;[exact roll_star_ok|]. split;[exact JP|]. split;[exact US|].
 split;[exact (no_descent _ JP)|]. split;[exact (no_descent _ US)|].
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
