(** Backwards from the lower-radius pair. Every air quarter below
    uses the generated heading tables. Even grant a new direction
    anywhere in the allowed band and a fresh lateral input each quarter.
    A last correction or an earlier movement action is handled separately. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate T11Ground T11Facing
 SkipPinData AirSteering RorySteering RoryCosine RoryThird
 EarlyGround Brake868 Flight1191 WallOrders PinLastWall PinLate
 FreshSlide Departure1040 PinLanding PinShift LipOpt BounceClock.
Import ListNotations PSSMesh.
Module PinFeed.
Import PinLate.
Local Open Scope Z_scope.
Definition aim y := -23632<=y<= -23201.
Definition coeff p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match SkipPinData.fixed a,SkipPinData.fixed c with
   | Some i,Some j =>
    (-795*17179869184<=?1000*i) && (1000*i<=? -768*17179869184) &&
    (-641*17179869184<=?1000*j) && (1000*j<=? -609*17179869184)
   | _,_=>false end
 | _=>false end.
Definition bins t := forallb
 (fun k=>match nth_error (T11Facing.dirs t) (2619+k) with
         | Some p=>coeff p | _=>false end) (seq 0 27).
Lemma band : bins T11Facing.jp=true /\ bins T11Facing.us=true.
Proof. split;vm_compute;reflexivity. Qed.
Definition data t := bins t=true /\ RorySteering.tables t.

Local Open Scope R_scope.
Lemma angles t y a c : data t -> aim y -> RorySteering.lookup t y a c ->
 finite32 a /\ finite32 c /\
 -795/1000<=real32 a<= -768/1000 /\ -641/1000<=real32 c<= -609/1000.
Proof.
 intros [H D] U L. destruct (D _ _ _ L) as [A [_ [C _]]].
 assert (N:(2619<=RoryCosine.bin y<2646)%nat).
 { unfold RoryCosine.bin. unfold aim in U.
   assert (J:(y mod 65536=y+65536)%Z) by
    (symmetry;apply Z.mod_unique with (q:=(-1)%Z);lia).
   rewrite J. pose proof (Z.div_mod (y+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (y+65536) 16 ltac:(lia)).
   assert (W:(2619 <= (y+65536)/16 <2646)%Z) by lia.
   change (Z.to_nat 2619<=Z.to_nat ((y+65536)/16)<Z.to_nat 2646)%nat.
   split; [apply Z2Nat.inj_le|apply Z2Nat.inj_lt];lia. }
 unfold bins in H. rewrite forallb_forall in H.
 specialize (H (RoryCosine.bin y-2619)%nat ltac:(apply in_seq;lia)).
 replace (2619+(RoryCosine.bin y-2619))%nat with (RoryCosine.bin y) in H by lia.
 unfold RorySteering.lookup in L. rewrite L in H. unfold coeff in H.
 destruct (SkipPinData.fixed a) as [i|] eqn:I;[|discriminate].
 destruct (SkipPinData.fixed c) as [j|] eqn:J;[|discriminate].
 rewrite !andb_true_iff,!Z.leb_le in H.
 destruct H as [[[P Q] R] S]. apply IZR_le in P,Q,R,S.
 rewrite !mult_IZR in P,Q,R,S.
 rewrite (SkipPinData.exact_fixed _ _ I),(SkipPinData.exact_fixed _ _ J).
 split;[exact A|]. split;[exact C|lra].
Qed.

Definition speed t v dx dz :=
 exists y a c b e s, aim y /\ RorySteering.lookup t y a c /\
 RorySteering.lookup t (y+16384)%Z b e /\ finite32 v /\ 287<=real32 v<=410 /\
 finite32 s /\ -10<=real32 s<=10 /\
 dx=AirSteering.component a b v s /\ dz=AirSteering.component c e v s.
Lemma part v a s b l h :
 finite32 v -> 287<=real32 v<=410 -> finite32 a -> l<=real32 a<=h ->
 -1<=l<=h -> h<=0 ->
 finite32 s -> -10<=real32 s<=10 -> finite32 b -> -1<=real32 b<=1 ->
 let r:=AirSteering.component a b v s in
 finite32 r /\ l*real32 v-1001/100<=real32 r<=h*real32 v+1001/100.
Proof.
 intros V M A D G H S N B0 E r.
 assert (U:l*real32 v<=real32 v*real32 a<=h*real32 v) by nra.
 assert (W: -10<=real32 s*real32 b<=10) by nra.
 destruct (T11Ground.mul13 _ _ V A ltac:(nra)) as [J [_ P]].
 destruct (T11Ground.mul13 _ _ S B0 ltac:(lra)) as [K [_ Q]].
 destruct (T11Ground.plus13 _ _ J K ltac:(nra)) as [F0 [_ R]].
 unfold r,AirSteering.component. split;[exact F0|lra].
Qed.

Definition segment t x z p q :=
 exists v a b, speed t v a b /\ valid x /\ valid z /\
 p=Flight1191.air x a /\ q=Flight1191.air z b.
Lemma movement t x z p q : data t -> segment t x z p q ->
 real32 x-85<=real32 p<=real32 x-52 /\
 real32 z-69<=real32 q<=real32 z-4115/100 /\
 score (real32 p) (real32 q)+600<=score (real32 x) (real32 z).
Proof.
 intros D (v&dx&dz&(y&a&c&b&e&s&Y&A&B0&V&M&S&N&X&Z0)&[J P]&[K Q]&U&W).
 subst dx dz p q. destruct (angles _ _ _ _ D Y A) as (Fa&Fc&L&R).
 destruct ((proj2 D) _ _ _ B0) as (Fb&T&Fe&H&_).
 destruct (part _ _ _ _ _ _ V M Fa L ltac:(lra) ltac:(lra) S N Fb T) as [I E].
 destruct (part _ _ _ _ _ _ V M Fc R ltac:(lra) ltac:(lra) S N Fe H) as [G F].
 destruct (Flight1191.air_ok _ _ J P I ltac:(lra)) as [_ E0].
 destruct (Flight1191.air_ok _ _ K Q G ltac:(lra)) as [_ F0].
 unfold score. repeat split;lra.
Qed.
Inductive flight t : float32 -> float32 -> Z -> float32 -> float32 -> Prop :=
 | still x z : flight t x z 0%Z x z
 | more x z n a b p q : flight t x z n a b -> segment t a b p q ->
   flight t x z (n+1)%Z p q.
Lemma travel t x z n p q : data t -> flight t x z n p q ->
 0<=IZR n /\
 real32 x-85*IZR n<=real32 p<=real32 x-52*IZR n /\
 real32 z-69*IZR n<=real32 q<=real32 z-4115/100*IZR n /\
 score (real32 p) (real32 q)+600*IZR n<=score (real32 x) (real32 z).
Proof.
 intros D H. induction H as [x z|x z n a b p q L IH S].
 - change (IZR 0) with 0. repeat split;lra.
 - pose proof (movement _ _ _ _ _ D S). rewrite plus_IZR. repeat split;lra.
Qed.
Definition patch p q := 1489<=real32 p<=1512 /\ -2788<=real32 q<= -2765.
Lemma bias_bound p q : patch p q -> 431356<=score (real32 p) (real32 q).
Proof. unfold patch,score. intros; lra. Qed.

(** All heights. The slab test from PinLastWall needed an upper
    height assumption. The weighted coordinate removes it here. *)
Local Open Scope Z_scope.
Definition floor_test d j :=
 match Brake868.decode d (Z.of_nat j) with
 | None => false
 | Some t =>
  (Brake868.y (normal t)<=?0) || (Brake868.high Brake868.y t<=? -8191) ||
  (Brake868.high Brake868.px t<=?2275) || (Brake868.high Brake868.z t<=? -2810) ||
  (Brake868.high bias t<=?414000)
 end.
Definition terrain d := forallb (floor_test d) (seq 0 1126)=true.
Lemma terrain_ok : terrain EarlyGround.jp /\ terrain EarlyGround.us.
Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Lemma source d x y z : terrain d -> RoryThird.live d x y z ->
 x<=2275 \/ z<= -2810 \/ score x z<=414000.
Proof.
 intros F (i&t&I&H&U&(a&b&c&A&B0&C&S&X&Y&Z0)&L).
 unfold terrain in F. rewrite forallb_forall in F.
 specialize (F (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold floor_test in F. rewrite Z2Nat.id in F by lia. rewrite H in F.
 rewrite !orb_true_iff,!Z.leb_le in F.
 pose proof (Brake868.linear_bounds Brake868.px t _ _ _ A B0 C S) as HX.
 pose proof (Brake868.linear_bounds Brake868.y t _ _ _ A B0 C S) as HY.
 pose proof (Brake868.linear_bounds Brake868.z t _ _ _ A B0 C S) as HZ.
 pose proof (Brake868.linear_bounds bias t _ _ _ A B0 C S) as HT.
 change (Brake868.value Brake868.px t a b c = x) in X.
 change (Brake868.value Brake868.y t a b c = y) in Y.
 change (Brake868.value Brake868.z t a b c = z) in Z0.
 rewrite (proj1 (plane _ _ _ _ S)),X,Z0 in HT.
 rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 destruct F as [[[[F|F]|F]|F]|F];[lia|apply IZR_le in F|apply IZR_le in F|
   apply IZR_le in F|apply IZR_le in F];lra.
Qed.
Definition launch d x z := exists a b c, RoryThird.live d a b c /\
 real32 x<=a+131 /\ real32 z<=c+131 /\ c<=real32 z+131.
Definition horizon d t := forall x z n p q, launch d x z ->
 flight t x z n p q -> patch p q -> (n<=17)%Z.
Lemma horizon_ok d t : terrain d -> data t -> horizon d t.
Proof.
 intros F D x z n p q (a&b&c&L&X&Z0&E) H T.
 destruct (Z_le_gt_dec n 17);[assumption|].
 assert (N:18<=IZR n) by (apply IZR_le;lia).
 pose proof (travel _ _ _ _ _ _ D H).
 pose proof (source _ _ _ _ F L).
 pose proof (bias_bound _ _ T). unfold score,patch in *. lra.
Qed.

(** A road height query uses truncated Z. Allow 1/1333 vertically
    between the computed height and the plane through the vertices.
    The contact test below uses the pre-snap Y. *)
Definition grade_at y z := 1333*(y+1812)-133*(z+1477).
Definition road_query d z h :=
 exists t a b c, (t=PinLastWall.start_floor \/ t=PinLastWall.end_floor) /\
 (face d 1220=Some PinLastWall.start_floor /\ face d 1541=Some PinLastWall.end_floor) /\
 EarlyGround.projected t a b c /\ real32 z<=c<=real32 z+1 /\
 -1<=1333*(h-b)<=1.
Lemma level d z h : road_query d z h -> -1<=grade_at h (real32 z)<=134.
Proof.
 intros (t&a&b&c&T&_&(i&j&k&A&B0&C&S&X&Y&Z0)&E&R).
 destruct (plane t i j k S) as [_ L].
 change (Brake868.value Brake868.y t i j k=b) in Y.
 change (Brake868.value Brake868.z t i j k=c) in Z0.
 rewrite Y,Z0 in L.
 assert (M:Brake868.value grade t i j k=0).
 { destruct T as [-> | ->]; change (i*0+j*0+k*0=0);ring. }
 unfold grade_at. lra.
Qed.

Definition crossing d t x z p q w :=
 segment t x z p q /\
 exists a b y u, road_query d z a /\ road_query d q b /\ a<=y /\ u<=b /\
 y+w/4-1/1000<=u.
Lemma descent d t x z p q w : data t -> crossing d t x z p q w -> w< -16.
Proof.
 intros D (S&a&b&y&u&A&B0&Y&U&M).
 pose proof (level _ _ _ A). pose proof (level _ _ _ B0).
 pose proof (movement _ _ _ _ _ D S). unfold grade_at in *. lra.
Qed.

(** A vertical launch of zero, or a jump kick, can lose at most
    four units of vertical speed per completed ordinary update. *)
Definition from_support d t := forall x z p q j k a b w,
 launch d x z -> (1<=k<=4)%Z -> -4*IZR j<=w ->
 flight t x z (4*j+k)%Z p q -> patch p q ->
 ~crossing d t a b p q w.
Lemma ground_exclusion d t : terrain d -> data t -> from_support d t.
Proof.
 intros F D x z p q j k a b w L K W H T U.
 pose proof (horizon_ok _ _ F D _ _ _ _ _ L H T).
 pose proof (descent _ _ _ _ _ _ _ D U).
 assert (G:IZR j<=4) by (apply IZR_le;lia). lra.
Qed.

(** A correction before the final air quarter. No assumption that a
    single wall changes facing. Bounds on the total correction are
    relative to the projected contact. The eastern edge permits up to
    151 outward. Four ordinary quarters later Mario must clear the road
    if his floor is queried there. *)
Definition adjusted d t x z n p q :=
 exists i tri a b c, In (i,tri) (WallOrders.walls d) /\
 EarlyGround.projected tri a b c /\ b<= -1450 /\
 (c<= -2810 -> real32 z<=c+60) /\ (a<=1456 -> real32 x<=a+56) /\
 score (real32 x-a) (real32 z-c)<=16000 /\
 (edge i=true -> 2274<=real32 x<=2426 /\ c<=real32 z+1 /\
   ((4<=n)%Z -> exists u v h y y', flight t x z 4%Z u v /\ flight t u v (n-4)%Z p q /\
    b>=y+30 /\ y'<=y+1/10 /\ road_query d v h /\ h<=y')).
Definition walls d t := forall x z n p q, (1<=n)%Z ->
 flight t x z n p q -> patch p q -> ~adjusted d t x z n p q.
Lemma wall_exclusion d t : mesh d -> data t -> walls d t.
Proof.
 intros F D x z n p q N H T (i&tri&a&b&c&I&P&Y&Z0&X&G&E).
 pose proof (bias_bound _ _ T). pose proof (travel _ _ _ _ _ _ D H).
 assert (A:1<=IZR n) by (apply IZR_le;lia).
 destruct (wall _ _ _ _ _ _ F I P Y) as [J|[J|[J|[J [K R]]]]].
 - specialize (Z0 J). unfold patch in T. lra.
 - specialize (X J). unfold patch in T. lra.
 - unfold score in *. lra.
 - destruct (E J) as [S [B0 U]].
   assert (M:(4<=n)%Z).
   { destruct (Z_le_gt_dec 4 n);[assumption|].
     assert (IZR n<=3) by (apply IZR_le;lia). unfold patch in T. lra. }
   destruct (U M) as (u&v&h&y&y'&L&_&Y0&Y1&Q&W).
   pose proof (level _ _ _ Q).
   pose proof (travel _ _ _ _ _ _ D L). unfold grade_at in *. lra.
Qed.


(** A forward filter independent of how the charge was generated.
    Use the cosines of the actual heading and its quarter turn. *)
Inductive uphill t : float32 -> float32 -> Prop :=
 | launch_z z : uphill t z z
 | coast z p y a c b e v s :
   uphill t z p -> valid p ->
   RorySteering.lookup t y a c -> RorySteering.lookup t (y+16384)%Z b e ->
   72/100<=real32 c -> finite32 v -> 35<=real32 v<=480 ->
   finite32 s -> -10<=real32 s<=10 ->
   uphill t z (Flight1191.air p (AirSteering.component c e v s)).
Definition return_limit t := forall z q, -2748<=real32 z -> uphill t z q -> -2765<real32 q.
Lemma return_ok t : data t -> return_limit t.
Proof.
 intros [_ T] z q H L. induction L as [z|z p y a c b e v s L IH [P U] A B0 C V M S N].
 - lra.
 - destruct (T _ _ _ A) as [_ [_ [Fc [R _]]]].
   destruct (T _ _ _ B0) as [_ [_ [Fe E]]]. destruct E as [E _].
   assert (D0:25<=real32 v*real32 c<=480) by nra.
   assert (D1: -10<=real32 s*real32 e<=10) by nra.
   destruct (T11Ground.mul13 _ _ V Fc ltac:(lra)) as [F1 [_ E1]].
   destruct (T11Ground.mul13 _ _ S Fe ltac:(lra)) as [F2 [_ E2]].
   destruct (T11Ground.plus13 _ _ F1 F2 ltac:(lra)) as [F0 [_ Q]].
   unfold AirSteering.component.
   destruct (Flight1191.air_ok _ _ P U F0 ltac:(lra)) as [_ K].
   try specialize (IH H). lra.
Qed.
Local Open Scope Z_scope.
Definition aligned table :=
 PinShift.with_side table (single_int 1494) (single_int (-2786)) (word 1133617664)
   (word 0) (-23216) Departure1040.one (-3376) false =
 Some (1152509364,3304248159,3308027904,1133627989).
Lemma aligned_ok : aligned T11Facing.jp /\ aligned T11Facing.us.
Proof. split;vm_compute;reflexivity. Qed.

(** The calculator's 42-bin interval. A controller input can always
    reach its first 288 yaw values even with stale stored slide yaw. *)
Definition steering := forall a c, exists x y,
 LipOpt.legal x y /\ Departure1040.strength (LipOpt.dead x) (LipOpt.dead y)=Departure1040.one /\
 61568 <= (PinLanding.offset a c x y) mod 65536 <= 61855.
Lemma steering_ok : steering.
Proof.
 intros a c. set (t:=a-c+61568).
 pose proof (Z.mod_pos_bound t 65536 ltac:(lia)) as H.
 destruct (PinLanding.pick _ _ _ PinLanding.covered H) as (x&y&V&P0).
 destruct (PinLanding.relative x y a c V) as (L&S&R).
 exists x,y. split;[exact L|]. split;[exact S|].
 set (r:=PinLanding.lift (PinLanding.offset 0 0 x y)-t mod 65536+61568).
 assert (B0:61568<=r<=61855) by (unfold r;lia).
 assert (E:exists k, PinLanding.offset a c x y = r+k*65536).
 { pose proof (Z.div_mod t 65536 ltac:(lia)).
   unfold r,PinLanding.lift. destruct (PinLanding.offset 0 0 x y <=? 0).
   - exists (-(t/65536)-1). unfold t in *. lia.
   - exists (-(t/65536)). unfold t in *. lia. }
 destruct E as [k K]. rewrite K,Z.mod_add by lia. rewrite Z.mod_small by lia. exact B0.
Qed.

(** For the remaining upper-road timings, what launch speed must a
    grounded approach provide? Use the same positive high-speed branch
    for freefall and turning. Permit a low-speed restart up to 40. *)
Local Open Scope R_scope.
Inductive carry t (v:float32) : Z -> float32 -> Prop :=
 | start : carry t v 0%Z v
 | next n u w : carry t v n u ->
   ((exists y a c m, RorySteering.lookup t y a c /\
     finite32 u /\ 36<=real32 u<=512 /\ finite32 m /\ 0<=real32 m<=1 /\
     w=RorySteering.airspeed u c m) \/
    (real32 u<=36 /\ real32 w<=40)) ->
   carry t v (n+1)%Z w.
Lemma carries t v n w : data t -> carry t v n w ->
 0<=IZR n /\ real32 w<=Rmax (real32 v) 40+153/1000*IZR n.
Proof.
 intros [_ D] H. induction H as [|n u w L [N I] G].
 - change (IZR 0) with 0. pose proof (Rmax_l (real32 v) 40). lra.
 - rewrite plus_IZR.
   destruct G as [(y&a&c&m&A&V&S&M&B0&->)|G].
   + destruct (D _ _ _ A) as [_ [_ [Fc [C _]]]].
     destruct (RorySteering.speed_estimate _ _ _ V S M B0 Fc C) as [_ [_ H]].
     assert (real32 c*real32 m<=1) by nra. split; nra.
   + pose proof (Rmax_r (real32 v) 40). lra.
Qed.
Definition residual t := forall v n w,
 carry t v n w -> (n<=49)%Z -> 2905/10<=real32 w ->
 283<real32 v /\
 ((n<=39)%Z -> 291265625/1000000<=real32 w -> 28529/100<real32 v).
Lemma residual_ok t : data t -> residual t.
Proof.
 intros D v n w C N V. pose proof (carries _ _ _ _ D C) as [_ E].
 apply IZR_le in N. unfold Rmax in E. destruct Rle_dec;split;try lra.
 all: intros H U; apply IZR_le in H;lra.
Qed.
(** Conditional join of the interval timing screen with the forward
    scan. At most four ground snaps and one rebound of at most 79 each.
    No lower bounds on actual controller success are assumed. *)
Definition join t := forall v n w (y h:R),
 carry t v n w -> h<=y+5*79 ->
 ((-559<=h /\ (n<=46)%Z /\ 288390625/1000000<=real32 w) \/
  (-906<=h /\ (n<=34)%Z /\ 2905/10<=real32 w)) ->
 ((-954<=y /\ 28135/100<real32 v) \/
  (-1301<=y /\ 28529/100<real32 v)).
Lemma join_ok t : data t -> join t.
Proof.
 intros D v n w y h C Y [[H [N V]]|[H [N V]]];
   pose proof (carries _ _ _ _ D C) as [_ E]; apply IZR_le in N;
   unfold Rmax in E; destruct Rle_dec; lra.
Qed.
Definition study d t :=
 horizon d t /\ from_support d t /\ walls d t /\ return_limit t /\
 residual t /\ join t /\ aligned t.
Lemma study_ok d t : terrain d -> mesh d -> data t -> aligned t -> study d t.
Proof.
 intros F M D A.
 exact (conj (horizon_ok _ _ F D) (conj (ground_exclusion _ _ F D)
       (conj (wall_exclusion _ _ M D) (conj (return_ok _ D)
       (conj (residual_ok _ D) (conj (join_ok _ D) A)))))).
Qed.
Definition boundary :=
 AirSteering.air_code=true /\ WallOrders.both /\ BounceClock.source /\
 PinShift.boundary /\ PinLanding.roads /\ LipOpt.operations=true /\
 steering /\ study EarlyGround.jp T11Facing.jp /\ study EarlyGround.us T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct terrain_ok as [F G]. destruct PinLate.both as [M N].
 destruct band as [J U]. destruct RorySteering.checked as [[A _] [B0 _]].
 destruct aligned_ok as [E H].
 split;[exact AirSteering.air_code_ok|]. split;[exact WallOrders.both_checked|].
 split;[exact BounceClock.source_ok|]. split;[exact PinShift.checked|].
 split;[exact PinLanding.surface|]. split;[exact LipOpt.ops|].
 split;[exact steering_ok|]. split;[exact (study_ok _ _ F M (conj J A) E)|
 exact (study_ok _ _ G N (conj U B0) H)].
Qed.
End PinFeed.
Theorem pin_feed_checked : PinFeed.boundary.
Proof. exact PinFeed.checked. Qed.
