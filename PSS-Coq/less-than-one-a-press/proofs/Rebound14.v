(** Work backwards from the aligned Rory landing. The timer is not
    restarted by the first rebound. Bound the cost of a turn through
    the whole remaining flight, then test the ground departure required
    by the early 1601 candidate. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Floor T11Facing Rail1177 EarlyGround AirSteering Flight1191
 Brake868 Return1191 Outer975 RoryCosine RorySteering InsideRail
 SkipPinData Plane32 FloorWindow MeshCasts StaticGap Headroom
 Landing1494 BounceClock PinFeed Climb1244.
Import ListNotations PSSMesh.
Module Rebound14.
Module F := T11Facing.
Module S := RorySteering.
Module E := EarlyGround.
Module B := Brake868.
Module P := Plane32.
Module H := Headroom.
Module C := MeshCasts.
Local Open Scope Z_scope.

(** A tangent chosen for turns costing about 256 units per update.
    The earlier 2*sin tangent was loose for this part of the slide. *)
Definition check a c :=
 match Rail1177.scaled a, Rail1177.scaled c with
 | Some s,Some t => 1000*(7*Z.abs s+12*Z.abs t) <=? 13896*67108864
 | _,_ => S.small a || S.small c end.
Definition pair (p:init_data*init_data) :=
 match p with (Init_float32 a,Init_float32 c) => check a c | _=>false end.
Definition scan table := forallb pair (F.dirs table)=true.
Lemma scans : scan F.jp /\ scan F.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma trade table y a c : scan table -> S.tables table -> S.lookup table y a c ->
 3/2*real32 c+7/8*real32 a<=1737/1000 /\
 3/2*real32 c-7/8*real32 a<=1737/1000 /\
 -3/2*real32 c+7/8*real32 a<=1737/1000 /\
 -3/2*real32 c-7/8*real32 a<=1737/1000.
Proof.
 intros M T L. destruct (T _ _ _ L) as [A [X [D [Z0 _]]]].
 unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ (nth_error_In _ _ L)). change (check a c=true) in M.
 unfold check in M.
 destruct (Rail1177.scaled a) as [s|] eqn:U;
 destruct (Rail1177.scaled c) as [t|] eqn:V.
 { apply Z.leb_le in M.
   assert (J:(1000*(7*s+12*t)<=13896*67108864)%Z) by lia.
   assert (K:(1000*(-7*s+12*t)<=13896*67108864)%Z) by lia.
   assert (O:(1000*(7*s+ -12*t)<=13896*67108864)%Z) by lia.
   assert (Q:(1000*(-7*s+ -12*t)<=13896*67108864)%Z) by lia.
   apply IZR_le in J,K,O,Q. rewrite !mult_IZR,!plus_IZR,!mult_IZR in J,K,O,Q.
   rewrite (Rail1177.scaled_exact _ _ U),(Rail1177.scaled_exact _ _ V). lra. }
 all: apply orb_true_iff in M; destruct M as [M|M];
   [apply (S.tiny _ A) in M|apply (S.tiny _ D) in M];lra.
Qed.

Definition fare table := forall y v w u, S.tick table y v w u ->
 real32 u+7/4096*IZR (Z.abs (w-y))<=real32 v+392/1000.
Lemma fare_ok table : scan table -> S.tables table -> fare table.
Proof.
 intros C0 T y v w u (ang&a&c&m&L&V&X&M&N&W&->).
 destruct (trade _ _ _ _ C0 T L) as [J [K _]].
 destruct (T _ _ _ L) as [_ [_ [Fc [D _]]]].
 destruct (S.speed_estimate _ _ _ V X M N Fc D) as [_ [_ U]].
 assert (A: 3/2*real32 c*real32 m+7/8*real32 a*real32 m<=1737/1000) by nra.
 assert (G: 3/2*real32 c*real32 m-7/8*real32 a*real32 m<=1737/1000) by nra.
 destruct (Z_le_gt_dec 0 (w-y));[rewrite Z.abs_eq by lia|rewrite Z.abs_neq,opp_IZR by lia];lra.
Qed.
(** Angles are lifted across the signed-16 wrap. The theorem allows
    every residue representative for the arrival, including extra turns. *)
Inductive leg table (y:Z) (v:float32) : Z -> Z -> float32 -> Prop :=
 | base : leg table y v 0 y v
 | go n z u w r : leg table y v n z u -> S.tick table z u w r ->
   leg table y v (n+1) w r.
Lemma price t y v n z u : fare t -> leg t y v n z u ->
 real32 u+7/4096*IZR (Z.abs (z-y))<=real32 v+392/1000*IZR n /\
 PinFeed.carry t v n u.
Proof.
 intros F0 L. induction L as [|n z u w r L [A Q] T].
 - rewrite Z.sub_diag. change (IZR (Z.abs 0)) with 0. split;[lra|constructor].
 - split.
   + pose proof (F0 _ _ _ _ T).
     assert (K:(Z.abs(w-y)<=Z.abs(z-y)+Z.abs(w-z))%Z) by lia.
     apply IZR_le in K. rewrite plus_IZR in K |- *. lra.
   + econstructor;[exact Q|]. left.
     destruct T as (b&a&c&m&J&U&B0&M&N&_&R).
     exists b,a,c,m. tauto.
Qed.
Definition landing t := forall y v n z u k,
 leg t y v n z u -> (n<=33)%Z ->
 (-23248<=z-65536*k<= -23201)%Z -> 2905/10<=real32 u ->
 285451/1000<=real32 v /\
 ((n<=32)%Z -> (-31500<=y<= -31400)%Z -> 29188/100<real32 v) /\
 ((n<=32)%Z -> y=(-31453)%Z -> z=(-23216+65536*k)%Z ->
   291265625/1000000<=real32 u -> 29279/100<real32 v).
Lemma landing_ok t : PinFeed.data t -> fare t -> landing t.
Proof.
 intros D F0 y v n z u k L N Z0 U.
 destruct (price _ _ _ _ _ _ F0 L) as [A Q].
 destruct (PinFeed.carries _ _ _ _ D Q) as [_ B0].
 apply IZR_le in N. split.
 - unfold Rmax in B0. destruct Rle_dec in B0;lra.
 - split.
   + intros I G. assert (K:(8152<=Z.abs(z-y))%Z) by lia.
     apply IZR_le in K,I. lra.
   + intros I Y W V. assert (K:(8237<=Z.abs(z-y))%Z) by lia.
     apply IZR_le in K,I. lra.
Qed.
(** The first post-launch air update of the 1601 example. *)
Local Open Scope Z_scope.
Definition target : triangle :=
 ((5288,-318,6187),(4860,-347,5748),(4329,-450,6074)).
Definition mesh d := StaticGap.is_face StaticGap.upward d 918 target.
Lemma surfaces : mesh E.jp /\ mesh E.us.
Proof.
 split;unfold mesh,StaticGap.is_face;split;[lia|split;vm_compute;reflexivity|lia|split;vm_compute;reflexivity].
Qed.
Definition dir p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match SkipPinData.fixed a,SkipPinData.fixed c with
   | Some i,Some j =>
    (-133*17179869184<=?1000*i) && (1000*i<=? -118*17179869184) &&
    (1000*j<=? -989*17179869184)
   | _,_=>false end
 | _=>false end.
Definition window t := forallb (fun k=>match nth_error (F.dirs t) (2127+k) with
         | Some p=>dir p | _=>false end) (seq 0 7)=true.
Lemma windows : window F.jp /\ window F.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition bearing y := (-31500<=y<= -31400)%Z.
Lemma direction t y a c : window t -> S.tables t -> bearing y -> S.lookup t y a c ->
 finite32 a /\ finite32 c /\
 -133/1000<=real32 a<= -118/1000 /\ -1<=real32 c<= -989/1000.
Proof.
 intros W T Y L. destruct (T _ _ _ L) as [A [_ [D [C0 _]]]].
 assert (N:(2127<=RoryCosine.bin y<2134)%nat).
 { unfold RoryCosine.bin. unfold bearing in Y.
   assert (J:(y mod 65536=y+65536)%Z) by
    (symmetry;apply Z.mod_unique with (q:=(-1)%Z);lia).
   rewrite J. pose proof (Z.div_mod (y+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (y+65536) 16 ltac:(lia)).
   change (Z.to_nat 2127<=Z.to_nat ((y+65536)/16)<Z.to_nat 2134)%nat.
   split; [apply Z2Nat.inj_le|apply Z2Nat.inj_lt];lia. }
 unfold window in W. rewrite forallb_forall in W.
 specialize (W (RoryCosine.bin y-2127)%nat ltac:(apply in_seq;lia)).
 replace (2127+(RoryCosine.bin y-2127))%nat with (RoryCosine.bin y) in W by lia.
 unfold S.lookup in L. rewrite L in W. unfold dir in W.
 destruct (SkipPinData.fixed a) as [i|] eqn:I;[|discriminate].
 destruct (SkipPinData.fixed c) as [j|] eqn:J;[|discriminate].
 rewrite !andb_true_iff,!Z.leb_le in W. destruct W as [[U V] R].
 apply IZR_le in U,V,R. rewrite !mult_IZR in U,V,R.
 rewrite (SkipPinData.exact_fixed _ _ I),(SkipPinData.exact_fixed _ _ J).
 split;[exact A|]. split;[exact D|]. split;[lra|].
 rewrite (SkipPinData.exact_fixed _ _ J) in C0. lra.
Qed.
Definition here x := finite32 x /\ -8192<=real32 x<=8192.
Inductive planar dx dz : float32 -> float32 -> Z -> float32 -> float32 -> Prop :=
 | init x z : planar dx dz x z 0 x z
 | step x z k p q : planar dx dz x z k p q -> here p -> here q ->
   planar dx dz x z (k+1) (Flight1191.air p dx) (Flight1191.air q dz).
Lemma walk x z k p q v a c :
 finite32 v -> 298<=real32 v<=301 -> finite32 a -> finite32 c ->
 -133/1000<=real32 a<= -118/1000 -> -1<=real32 c<= -989/1000 ->
 planar (Float32.mul v a) (Float32.mul v c) x z k p q ->
 8*IZR k<=real32 x-real32 p<=11*IZR k /\
 73*IZR k<=real32 z-real32 q<=76*IZR k.
Proof.
 intros V G A D L N W.
 destruct (T11Ground.mul13 _ _ V A ltac:(nra)) as [X [_ U]].
 destruct (T11Ground.mul13 _ _ V D ltac:(nra)) as [Z0 [_ Y]].
 assert (I: -41<=real32 (Float32.mul v a)<= -35) by nra.
 assert (J: -302<=real32 (Float32.mul v c)<= -294) by nra.
 induction W as [x z|x z k p q B0 IH [Gp P0] [Gq Q]].
 - change (IZR 0) with 0. lra.
 - destruct (Flight1191.air_ok _ _ Gp P0 X ltac:(lra)) as [_ U0].
   destruct (Flight1191.air_ok _ _ Gq Q Z0 ltac:(lra)) as [_ W0].
   rewrite plus_IZR. lra.
Qed.

Definition cell x z := (4873<=x<=4925 /\ 5778<=z<=6090 /\ (x<=4881 \/ 5851<=z))%Z.
Lemma inside x z : cell x z -> PSSWindow.passes x z target.
Proof.
 unfold cell,PSSWindow.passes,target,PSSWindow.det. cbn zeta. intros. lia.
Qed.
Definition height := P.at_height (P.make target).
Lemma plane d x z : mesh d -> P.all_faces d -> cell x z ->
 exists y, E.projected target (IZR x) y (IZR z) /\
 finite32 (height x z) /\ -1/8<=real32 (height x z)-y<=1/8.
Proof.
 intros [I [D W]] G U. unfold StaticGap.upward in W.
 rewrite andb_true_iff,negb_true_iff in W.
 assert (A:C.accepts x z target) by (left;split;[vm_compute;reflexivity|exact (inside _ _ U)]).
 destruct (C.projected _ _ _ A) as [y M].
 exists y. split;[exact M|].
 destruct (G _ _ I D (proj2 W)) as [_ L]. unfold cell in U.
 exact (L x y z ltac:(lia) ltac:(lia) M).
Qed.
Definition level x z := height (T11Floor.index x) (T11Floor.index z).
Definition region p q := 4874<=real32 p<=4880 /\ 5779<=real32 q<=5785.
Lemma grade d x z p q k : mesh d -> P.all_faces d -> region p q ->
 1<=k<=4 -> 8*k<=real32 x-real32 p<=11*k ->
 73*k<=real32 z-real32 q<=76*k ->
 PSSWindow.passes (T11Floor.index x) (T11Floor.index z) target /\
 finite32 (level x z) /\ finite32 (level p q) /\
 -451<=real32 (level p q)<= -317 /\
 3<=real32 (level p q)-real32 (level x z)<=21.
Proof.
 intros D G [J K] N X Z0.
 pose proof (Outer975.trunc x) as Ax. pose proof (Outer975.trunc z) as Az.
 pose proof (Outer975.trunc p) as Ap. pose proof (Outer975.trunc q) as Aq.
 assert (L:cell (T11Floor.index x) (T11Floor.index z)).
 { unfold cell. split;[split;apply le_IZR;lra|]. split;[split;apply le_IZR;lra|right;apply le_IZR;lra]. }
 assert (M:cell (T11Floor.index p) (T11Floor.index q)).
 { unfold cell. split;[split;apply le_IZR;lra|]. split;[split;apply le_IZR;lra|left;apply le_IZR;lra]. }
 destruct (plane _ _ _ D G L) as [y [(a&b&c&A&B0&C0&U&XX&YY&ZZ) [F0 T]]].
 destruct (plane _ _ _ D G M) as [h [(r&s&v&R&S0&V&W&PP&HH&QQ) [F1 I]]].
 cbv beta iota zeta delta [target E.mix E.py E.pz fst snd] in XX,YY,ZZ,PP,HH,QQ.
 split;[exact (inside _ _ L)|]. split;[exact F0|]. split;[exact F1|].
 unfold level. split;split;lra.
Qed.

(** The prior support is close enough to pass the integer Y query and
    too close for the 100-unit departure. Both comparisons use binary32. *)
Local Transparent Float32.cmp Float32.compare.
Lemma guards y f :
 finite32 y -> -8192<=real32 y<=8192 -> finite32 f -> -500<=real32 f<= -300 ->
 -153/2<=real32 y-real32 f<=21 ->
 H.accepts_floor y f /\ Float32.cmp Cgt y (Float32.add f (single_int 100))=false.
Proof.
 intros Y M F0 U A. pose proof (Outer975.trunc y) as T.
 assert (L:(-16384<=T11Floor.index y<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (H.large_exact _ L) as [V O].
 destruct (exact_int 78 ltac:(lia)) as [B0 D].
 destruct (exact_int 0 ltac:(lia)) as [N F3].
 pose proof (neg_value (single_int 78)).
 destruct (P.plus15 _ _ F0 (neg_finite _ D) ltac:(lra)) as [G Q].
 destruct (Return1191.minus18 _ _ O G ltac:(lra)) as [K R].
 destruct (exact_int 100 ltac:(lia)) as [J J0].
 destruct (P.plus15 _ _ F0 J0 ltac:(lra)) as [J1 J2].
 split.
 - unfold H.accepts_floor,Float32.cmp,Float32.compare.
   rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra).
   reflexivity.
 - unfold Float32.cmp,Float32.compare.
   rewrite Bcompare_correct by assumption. rewrite Rcompare_Lt by (fold real32;lra).
   reflexivity.
Qed.
(** Given an ordinary zero-vy first movement without horizontal pushes,
    the floor is eligible already at the departure point. In particular,
    a ground query selecting this face cannot have sent Mario airborne. *)
Definition obstacle t := forall x z k p q y v a c yaw,
 bearing yaw -> S.lookup t yaw a c -> finite32 v -> 298<=real32 v<=301 ->
 planar (Float32.mul v a) (Float32.mul v c) x z k p q ->
 (1<=k<=4)%Z -> region p q -> here y ->
 H.accepts_floor y (level p q) -> real32 y<=real32 (level p q) ->
 PSSWindow.passes (T11Floor.index x) (T11Floor.index z) target /\
 H.accepts_floor y (level x z) /\ real32 y-real32 (level x z)<=21 /\
 Float32.cmp Cgt y (Float32.add (level x z) (single_int 100))=false.
Lemma obstacle_ok d t : mesh d -> P.all_faces d -> window t -> S.tables t ->
 obstacle t.
Proof.
 intros D M W T x z k p q y v a c yaw B0 L V G U [J K] R [F0 Y] A Q.
 destruct (direction _ _ _ _ W T B0 L) as (Fa&Fc&I&N).
 destruct (walk _ _ _ _ _ _ _ _ V G Fa Fc I N U) as [X Z0].
 apply IZR_le in J,K.
 destruct (grade _ _ _ _ _ _ D M R (conj J K) X Z0) as (E0&Fx&Fp&H0&H1).
 pose proof (H.rise_ok _ _ Y Fp ltac:(lra) A).
 destruct (guards y (level x z) F0 Y Fx ltac:(lra) ltac:(lra)) as [AA BB].
 split;[exact E0|]. split;[exact AA|]. split;[lra|exact BB].
Qed.

(** A high-speed arrival from the east has the opposite problem.
    Losing speed and changing direction compete for the same input. *)
Lemma lower v c m : finite32 v -> 36<=real32 v<=512 ->
 finite32 m -> 0<=real32 m<=1 -> finite32 c -> -1<=real32 c<=1 ->
 real32 v-1353/1000+3/2*real32 c*real32 m<=real32 (S.airspeed v c m).
Proof.
 intros V L M N D E.
 destruct S.constants as [G [Q [B0 T]]].
 destruct (exact_int 1 ltac:(lia)) as [O F0].
 pose proof (neg_value S.drag). pose proof (neg_value (single_int 1)).
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [V1 [_ U1]].
 destruct (T11Ground.mul13 _ _ B0 D ltac:(nra)) as [V2 [_ U2]].
 rewrite T in U2.
 assert (A:-2<=real32 (Float32.mul S.boost c)<=2) by lra.
 assert (A1:-2<=real32 (Float32.mul S.boost c)*real32 m<=2) by (split;nra).
 destruct (T11Ground.mul13 _ _ V2 M ltac:(lra)) as [V3 [_ U3]].
 destruct (T11Ground.plus13 _ _ V1 V3 ltac:(lra)) as [V4 [_ U4]].
 destruct (T11Ground.plus13 _ _ V4 (neg_finite _ F0) ltac:(lra)) as [_ [_ U5]].
 pose proof (Rmult_le_compat_r _ _ _ (proj1 N) (proj1 U2)).
 unfold S.airspeed. nra.
Qed.
Lemma loss table y v w u : scan table -> S.tables table -> S.tick table y v w u ->
 real32 v+7/4096*IZR (Z.abs(w-y))<=real32 u+3092/1000.
Proof.
 intros C0 T (ang&a&c&m&L&V&X&M&N&W&->).
 destruct (trade _ _ _ _ C0 T L) as [_ [_ [J K]]].
 destruct (T _ _ _ L) as [_ [_ [Fc [D _]]]].
 pose proof (lower _ _ _ V X M N Fc D).
 assert (A: -3/2*real32 c*real32 m+7/8*real32 a*real32 m<=1737/1000) by nra.
 assert (G: -3/2*real32 c*real32 m-7/8*real32 a*real32 m<=1737/1000) by nra.
 destruct (Z_le_gt_dec 0 (w-y));[rewrite Z.abs_eq by lia|rewrite Z.abs_neq,opp_IZR by lia];lra.
Qed.
Definition fast t := forall y v n z u, leg t y v n z u ->
 real32 v+7/4096*IZR (Z.abs (z-y))<=real32 u+3092/1000*IZR n.
Lemma fast_ok t : scan t -> S.tables t -> fast t.
Proof.
 intros W T y v n z u L. induction L as [|n z u w r L IH J].
 - rewrite Z.sub_diag. change (IZR (Z.abs 0)) with 0. lra.
 - pose proof (loss _ _ _ _ _ W T J).
   assert (K:(Z.abs(w-y)<=Z.abs(z-y)+Z.abs(w-z))%Z) by lia.
   apply IZR_le in K. rewrite plus_IZR in K |- *. lra.
Qed.
Definition east t := forall y v n z u k, leg t y v n z u -> (n<=33)%Z ->
 (26000<=y<=27000)%Z -> (-23248<=z-65536*k<= -23201)%Z ->
 real32 u<=292 -> real32 v<368.
Lemma east_ok t : fast t -> east t.
Proof.
 intros T y v n z u k L N Y Z0 V.
 assert (D:(15288<=Z.abs(z-y))%Z) by lia.
 pose proof (T _ _ _ _ _ L). apply IZR_le in D,N. lra.
Qed.

(** Bind the flatness comparison of the first contact to every
    triangle returned by the aligned inverse scan, on both meshes. *)
Definition eligible d i :=
 match PSSMesh.face d i with
 | Some t => Float32.cmp Cge (P.cy (P.make t)) (word 1065098332)
 | None => false end.
Definition fourteen d := forall i, In i Climb1244.targets -> eligible d i=true.
Lemma normals : fourteen E.jp /\ fourteen E.us.
Proof.
 unfold fourteen. split;rewrite <- forallb_forall;vm_compute;reflexivity.
Qed.
Definition early := forall i t,
 (1<=i<=6)%Z -> BounceClock.segment i t 1 -> t=i /\
 Landing1494.rebound (single_int (-4*i))=single_int (2*i).
Lemma early_ok : early.
Proof.
 intros i t A L. destruct (BounceClock.count _ _ _ L) as [_ [D _]].
 split;[rewrite D;apply Z.mod_small;lia|].
 assert (J:(i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6)%Z) by lia.
 assert (Q:forall a b, Float32.to_bits a=Float32.to_bits b -> a=b).
 { intros a b K. rewrite <- (Float32.of_to_bits a), <- (Float32.of_to_bits b),K. reflexivity. }
 apply Q. destruct J as [->|[->|[->|[->|[->| ->]]]]];vm_compute;reflexivity.
Qed.
Definition boundary :=
 BounceClock.boundary /\ fourteen E.jp /\ fourteen E.us /\ early /\
 H.code /\ E.drop_guards=true /\ C.boundary /\
 mesh E.jp /\ mesh E.us /\ landing F.jp /\ landing F.us /\
 obstacle F.jp /\ obstacle F.us /\ fast F.jp /\ fast F.us /\ east F.jp /\ east F.us.
Theorem checked : boundary.
Proof.
 destruct scans as [J U]. destruct windows as [K L]. destruct surfaces as [A B0].
 destruct S.checked as [[D _] [G _]]. destruct PinFeed.band as [I N].
 destruct P.checked as [X Y].
 destruct normals as [NJ NU]. split;[exact BounceClock.checked|].
 split;[exact NJ|]. split;[exact NU|]. split;[exact early_ok|]. split;[exact H.code_ok|].
 split;[exact E.drop_guards_ok|]. split;[exact C.checked|].
 split;[exact A|]. split;[exact B0|].
 split;[exact (landing_ok _ (conj I D) (fare_ok _ J D))|].
 split;[exact (landing_ok _ (conj N G) (fare_ok _ U G))|].
 split;[exact (obstacle_ok _ _ A X K D)|].
 split;[exact (obstacle_ok _ _ B0 Y L G)|].
 pose proof (fast_ok _ J D) as R. pose proof (fast_ok _ U G) as V.
 exact (conj R (conj V (conj (east_ok _ R) (east_ok _ V)))).
Qed.
End Rebound14.
Theorem rebound14_checked : Rebound14.boundary.
Proof. exact Rebound14.checked. Qed.
