(** Two ordinary high-speed airborne butt slides with one intervening
    ground movement. Keep the launch facing, the two ground turns and
    the total speed change together. The table entries and binary32 air
    update come from RorySteering.tick, as in RailTurn. *)
From Coq Require Import ZArith Lia Reals Lra.
From PSS.Proofs Require Import RailGate T11Facing RorySteering Drift RailTurn.

Module RailAll.
Module T := RailTurn.
Module K := RorySteering.
Module F := T11Facing.
Local Open Scope Z_scope.

(** The integer comparison in ground1033::boost. No correctness of
    the C++ binary search is needed if its answer satisfies this test. *)
Definition room n k :=
  1000001*n*n*51200*51200 - 1000000*T.lateral n k*T.lateral n k.
Definition enough n k h := 0<=h /\ 9*room n k<=4*h*h*51200*51200.
Definition need start center width := Z.max 0 (K.dist (start-center)-width-1024).

Local Open Scope R_scope.
(** x adds absolute lateral contributions, so turns in opposite
    directions in different flights cannot cancel the steering cost.
    g is a speed gain in thousandths and d a lower bound on the turn. *)
Definition budget n d g :=
 (0<=n /\ d<=513*n)%Z /\
 exists x z, x*x+z*z<=T.radius*IZR n*IZR n /\ 0<=x /\
 100*IZR d<=51200*x+101*IZR n /\ g<=1500*z-1347*IZR n.

Lemma empty : budget 0 0 0.
Proof. split;[lia|]. exists 0,0. repeat split; lra. Qed.

Lemma extra n d g k h p q :
 budget n d g ->
 (k<=d+513)%Z -> 100*IZR k<=100*IZR d+51200*p+101 ->
 0<=p -> p*p+q*q<=T.radius -> h<=g+1500*q-1347 ->
 budget (n+1) k h.
Proof.
 intros [[N D] (x&z&B&X&C&V)] K0 Y P U H.
 split;[lia|]. exists (x+p),(z+q). rewrite plus_IZR.
 assert (R:0<=IZR n) by (apply IZR_le;exact N).
 split;[exact (T.combine _ _ _ _ _ R B U)|]. repeat split; lra.
Qed.

Lemma charge table : K.tables table -> Drift.almost table ->
 forall a v m b w, T.leg table a v m b w ->
 forall n d g, budget n d g ->
 budget (n+m) (d+Z.abs (b-a)) (g+1000*(real32 w-real32 v)).
Proof.
 intros A B a v m b w L. induction L as [|m b u c w L IH H]; intros n d g D.
 - rewrite Z.add_0_r,Z.sub_diag,Z.abs_0,Z.add_0_r.
   replace (g+1000*(real32 v-real32 v)) with g by lra. exact D.
 - destruct (T.vector _ _ _ _ _ A B H) as (x&z&J&Y&S).
   destruct (K.costs_ok _ A _ _ _ _ H) as (_&_&K0&_).
   rewrite Z.add_assoc. eapply extra with (p:=Rabs x) (q:=z) (g:=g+1000*(real32 u-real32 v)).
   + exact (IH _ _ _ D).
   + lia.
   + assert (W:(d+Z.abs (c-a)<=d+Z.abs (b-a)+Z.abs (c-b))%Z) by lia.
     apply IZR_le in W. rewrite (plus_IZR (d+Z.abs (b-a)) (Z.abs (c-b))) in W.
     destruct (Z_le_gt_dec 0 (c-b)) as [R|R].
     * rewrite (Z.abs_eq (c-b)) in W by lia. pose proof (Rle_abs x). lra.
     * rewrite (Z.abs_neq (c-b)) in W by lia. rewrite opp_IZR in W.
       pose proof (Rle_abs (-x)) as R0. rewrite Rabs_Ropp in R0. lra.
   + exact (Rabs_pos x).
   + rewrite <- Rabs_mult, Rabs_right by nra. exact J.
   + lra.
Qed.

(** A shorter flight is allowed. A fictitious straight unit vector
    pays the 1347 cost without losing speed in the upper bound. *)
Lemma pad n d g N : budget n d g -> (n<=N)%Z -> budget N d g.
Proof.
 intros D H. replace N with (n+Z.of_nat (Z.to_nat (N-n)))%Z by lia.
 induction (Z.to_nat (N-n)) as [|k IH].
 - rewrite Z.add_0_r. exact D.
 - rewrite Nat2Z.inj_succ,Z.add_succ_r.
   eapply extra with (p:=0) (q:=1);[exact IH|lia|lra|lra|unfold T.radius;lra|lra].
Qed.
Lemma upper n d g k :
 budget n d g -> (k<=d)%Z ->
 (k<=513*n /\ 0<=room n k)%Z /\
 forall h, enough n k h -> g<=IZR h-1347*IZR n.
Proof.
 intros [[N D] (x&z&B&X&C&V)] K0.
 assert (L:0<=IZR (T.lateral n k)<=51200*x).
 { unfold T.lateral. split;[apply IZR_le;lia|].
   destruct (Z_le_gt_dec 0 (100*k-101*n)) as [P|P].
   - rewrite Z.max_r by lia. apply IZR_le in K0.
     rewrite minus_IZR,!mult_IZR. lra.
   - rewrite Z.max_l by lia. lra. }
 assert (W:1000000*51200*51200*z*z<=IZR (room n k)).
 { pose proof (T.sq_bound _ _ (proj1 L) (proj2 L)) as Q.
   unfold room,T.radius in *. rewrite minus_IZR,!mult_IZR. nra. }
 split.
 - split;[lia|]. apply le_IZR. nra.
 - intros h [A S]. apply IZR_le in A,S. rewrite !mult_IZR in S.
   assert (U:1500*z<=IZR h) by nra. lra.
Qed.

(** v is the speed after the initial slide. G bounds only the extra
    speed gained in the intermediate slide. U is the initial ceiling. *)
Definition two table := forall a v n b w c u m d t N k U G,
 T.leg table a v n b w -> T.leg table c u m d t ->
 (n+m<=N)%Z -> (k<=Z.abs (b-a)+Z.abs (d-c))%Z ->
 1000*real32 v<=IZR U -> 1000*(real32 u-real32 w)<=IZR G ->
 (k<=513*N /\ 0<=room N k)%Z /\
 forall h, enough N k h -> 1000*real32 t<=IZR (U+G-1347*N+h).

Lemma both table : K.tables table -> Drift.almost table -> two table.
Proof.
 intros A B a v n b w c u m d t N k U G H J L D X Y.
 pose proof (charge _ A B _ _ _ _ _ H _ _ _ empty) as P.
 rewrite !Z.add_0_l in P.
 pose proof (charge _ A B _ _ _ _ _ J _ _ _ P) as Q.
 destruct (upper _ _ _ _ (pad _ _ _ _ Q L) D) as [I E].
 split;[exact I|]. intros h W. specialize (E h W).
 rewrite plus_IZR,minus_IZR,plus_IZR,mult_IZR. lra.
Qed.

(** The ground turns are maximum absolute changes, not assumptions
    that either turn is achievable. The endpoint distance is circular. *)
Lemma turn start center width a b c d :
 (Z.abs (a-start)<=512 -> Z.abs (c-b)<=512 ->
 K.dist (d-center)<=width ->
 need start center width<=Z.abs (b-a)+Z.abs (d-c))%Z.
Proof.
 intros A B H. pose proof (K.lipschitz (start-center) (d-center)).
 unfold need. lia.
Qed.

Definition wide table := forall a v n b w c u m d t start U,
 T.leg table a v n b w -> T.leg table c u m d t ->
 (n<=30)%Z -> (m<=30)%Z -> (Z.abs (a-start)<=512)%Z -> (Z.abs (c-b)<=512)%Z ->
 (K.dist (d+13810)<=512)%Z -> 1000*real32 v<=IZR U ->
 1000*(real32 u-real32 w)<=10500 ->
 300500<=1000*real32 t ->
 let k:=need start (-13810) 512 in
 (k<=30780 /\ 0<=room 60 k /\ (forall h, enough 60 k h -> 300500<=U+10500-1347*60+h))%Z.

Lemma gate table : two table -> wide table.
Proof.
 intros H a v n b w c u m d t start U P Q N M A B Y V G L.
 pose proof (turn start (-13810) 512 a b c d A B Y) as K0.
 destruct (H _ _ _ _ _ _ _ _ _ _ 60%Z _ U 10500%Z P Q ltac:(lia) K0 V G)
   as [[J R] E].
 split; [exact J|]. split; [exact R|]. intros h I.
 apply le_IZR. exact (Rle_trans _ _ _ L (E h I)).
Qed.

Local Open Scope Z_scope.
Lemma larger n k r h : enough n k h -> k<=r -> enough n r h.
Proof.
 intros [A B] H. split;[exact A|]. unfold room in *.
 assert (P:0<=T.lateral n k<=T.lateral n r) by (unfold T.lateral;lia).
 assert (T.lateral n k*T.lateral n k<=T.lateral n r*T.lateral n r) by nia. lia.
Qed.

(** Bounds for the wide 1033 target. Radius 512 is applied to the
    target facing before the two 512-unit ground-turn allowances. *)
Definition floors delta U :=
 delta<=32316 /\ 280819<=U /\
 (5000<=delta -> 281373<=U) /\ (10000<=delta -> 284252<=U) /\
 (15000<=delta -> 289838<=U) /\ (20000<=delta -> 298757<=U) /\
 (25000<=delta -> 312519<=U) /\ (30000<=delta -> 336533<=U).
Lemma limits start U :
 let k:=need start (-13810) 512 in
 k<=30780 -> (forall h, enough 60 k h -> 300500<=U+10500-1347*60+h) ->
 floors (K.dist (start+13810)) U.
Proof.
 unfold need. change (start - -13810) with (start+13810).
 intros K0 H.
 assert (L:forall s h, enough 60 s h -> s<=Z.max 0 (K.dist (start+13810)-512-1024) ->
   370820-h<=U).
 { intros s h A B. specialize (H h (larger _ _ _ _ A B)). lia. }
 unfold floors. repeat split.
 - lia.
 - apply (L 0 90001);[vm_compute;split;discriminate|lia].
 - intros. apply (L 3464 89447);[vm_compute;split;discriminate|lia].
 - intros. apply (L 8464 86568);[vm_compute;split;discriminate|lia].
 - intros. apply (L 13464 80982);[vm_compute;split;discriminate|lia].
 - intros. apply (L 18464 72063);[vm_compute;split;discriminate|lia].
 - intros. apply (L 23464 58301);[vm_compute;split;discriminate|lia].
 - intros. apply (L 28464 34287);[vm_compute;split;discriminate|lia].
Qed.

Local Open Scope R_scope.
Definition screen table := forall a v n b w c u m d t start U,
 T.leg table a v n b w -> T.leg table c u m d t ->
 (n<=30)%Z -> (m<=30)%Z -> (Z.abs (a-start)<=512)%Z -> (Z.abs (c-b)<=512)%Z ->
 (K.dist (d+13810)<=512)%Z -> 1000*real32 v<=IZR U ->
 1000*(real32 u-real32 w)<=10500 ->
 300500<=1000*real32 t -> floors (K.dist (start+13810)) U.

(** Group 33, starting on 1509. The legs use unwrapped headings, so
    allow any representative of either final interval on 1033. *)
Definition final_band d lo hi := exists q:Z, (lo<=d+65536*q<=hi)%Z.
Lemma air_turn33 start a b c d lo hi :
 (-10415<=start<= -10269)%Z ->
 (Z.abs (a-start)<=512)%Z -> (Z.abs (c-b)<=512)%Z ->
 (-14322<=lo)%Z -> final_band d lo hi ->
 (-10415-hi-1024<=Z.abs (b-a)+Z.abs (d-c))%Z.
Proof.
 intros Y A B L [q Q]. destruct (Z_le_gt_dec q 0); lia.
Qed.

(** Gain and speed are in thousandths. The three gain caps come from
    the calculator's nearby, remote and flat intermediate supports.
    Selection of such a support and the gain cap are hypotheses. *)
Definition times33 (gain:R) (total near remote flat:Z) :=
 (gain<=3322 -> (near<=total)%Z) /\
 (gain<=3063 -> (remote<=total)%Z) /\
 (gain<=250 -> (flat<=total)%Z).
Definition group33 table := forall a v n b w c u m d t start,
 T.leg table a v n b w -> T.leg table c u m d t ->
 (-10415<=start<= -10269)%Z ->
 (Z.abs (a-start)<=512)%Z -> (Z.abs (c-b)<=512)%Z ->
 1000*real32 v<=292538 ->
 let gain:=1000*(real32 u-real32 w) in
 (final_band d (-14322) (-13298) -> 300500<=1000*real32 t ->
    times33 gain (n+m) 33 34 52) /\
 (final_band d (-13872) (-13857) -> 301079<=1000*real32 t ->
    times33 gain (n+m) 37 39 57).

Lemma timings33 table : two table -> group33 table.
Proof.
 intros H a v n b w c u m d t start P Q Y A B V.
 assert (cut:forall N k G h goal:Z,
   (k<=Z.abs (b-a)+Z.abs (d-c))%Z -> 1000*(real32 u-real32 w)<=IZR G ->
   enough N k h -> (292538+G-1347*N+h<goal)%Z ->
   IZR goal<=1000*real32 t -> (N+1<=n+m)%Z).
 { intros N k G h goal D S E I L.
   destruct (Z_le_gt_dec (n+m) N) as [T0|T0];[|lia].
   destruct (H _ _ _ _ _ _ _ _ _ _ N k 292538%Z G P Q T0 D V S) as [_ J].
   specialize (J h E). apply IZR_lt in I. lra. }
 split; intros C L.
 - pose proof (air_turn33 start a b c d (-14322) (-13298) Y A B ltac:(lia) C) as D.
   unfold times33. repeat split; intro G.
   + apply (cut 32 1859 3322 47701 300500)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
   + apply (cut 33 1859 3063 49211 300500)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
   + apply (cut 51 1859 250 76317 300500)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
 - pose proof (air_turn33 start a b c d (-13872) (-13857) Y A B ltac:(lia) C) as D.
   unfold times33. repeat split; intro G.
   + apply (cut 36 2418 3322 53548 301079)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
   + apply (cut 38 2418 3063 56573 301079)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
   + apply (cut 56 2418 250 83715 301079)%Z;[lia|exact G|vm_compute;split;discriminate|lia|exact L].
Qed.
(** Incoming speed at the cheaper final slide. The geometry calculator
    supplies the time limits, the launch ceilings and the position test.
    There is only ONE ground turn before this landing. *)
Definition feed table := forall a v n b w start,
 T.leg table a v n b w -> (Z.abs (a-start)<=512)%Z ->
 final_band b (-13863) (-13863) ->
 ((-10415<=start<= -10269)%Z -> (n<=16)%Z ->
    1000*real32 v<=292538 -> 1000*real32 w<=293410) /\
 ((-10201<=start<= -10108)%Z -> (n<=21)%Z ->
    1000*real32 v<=291603 -> 1000*real32 w<=293453).

Lemma feed_ok table : two table -> feed table.
Proof.
 intros H a v n b w start P A [q Q].
 assert (zero:T.leg table b w 0 b w) by constructor.
 assert (gain:1000*(real32 w-real32 w)<=IZR 0) by lra.
 split; intros Y N V.
 - assert (D:(2936<=Z.abs (b-a)+Z.abs (b-b))%Z).
   { destruct (Z_le_gt_dec q 0); lia. }
   destruct (H _ _ _ _ _ _ _ _ _ _ 16%Z 2936%Z 292538%Z 0%Z
       P zero ltac:(lia) D V gain) as [_ U].
   exact (U 22424%Z ltac:(vm_compute;split;discriminate)).
 - assert (D:(3150<=Z.abs (b-a)+Z.abs (b-b))%Z).
   { destruct (Z_le_gt_dec q 0); lia. }
   destruct (H _ _ _ _ _ _ _ _ _ _ 21%Z 3150%Z 291603%Z 0%Z
       P zero ltac:(lia) D V gain) as [_ U].
   exact (U 30137%Z ltac:(vm_compute;split;discriminate)).
Qed.
(** Repeat the departure census for a cheaper destination.  The speed
    being bounded is the actual scalar immediately AFTER the first
    grounded slide.  The target is measured BEFORE the slide on 1033.
    Keep the movement count and absolute air turns available so each
    cuboid can substitute its own shorter horizon and turn requirement.
    All speeds in these inequalities are in thousandths. *)
Definition price (launch:R) (goal n turn extra:Z) :=
 forall N k h, (n<=N)%Z -> (k<=turn)%Z -> enough N k h ->
 (k<=513*N /\ 0<=room N k)%Z /\
 IZR (goal+1347*N-h-extra)<=launch.

Definition thresholds (launch:R) (goal grant:Z) :=
 IZR (goal-grant)<=launch /\
 ((290000<=goal)%Z -> IZR (290000-grant)<=launch) /\
 ((280000<=goal)%Z -> IZR (280000-grant)<=launch) /\
 ((270000<=goal)%Z -> IZR (270000-grant)<=launch).

Lemma prices launch goal n turn extra g :
 budget n turn g -> IZR goal<=launch+g+IZR extra ->
 price launch goal n turn extra.
Proof.
 intros P V N k h L D E.
 destruct (upper _ _ _ _ (pad _ _ _ _ P L) D) as [A B].
 split; [exact A|]. specialize (B h E).
 rewrite !minus_IZR,plus_IZR,mult_IZR. lra.
Qed.

Lemma cheaper launch goal grant :
 IZR (goal-grant)<=launch -> thresholds launch goal grant.
Proof.
 intros B. split;[exact B|]. repeat split; intro.
 all: eapply Rle_trans;[|exact B]; apply IZR_le;lia.
Qed.

Definition direct table := forall a v n b w goal,
 T.leg table a v n b w -> IZR goal<=1000*real32 w ->
 price (1000*real32 v) goal n (Z.abs (b-a)) 0 /\
 ((n<=30)%Z -> thresholds (1000*real32 v) goal 4591).

Lemma direct_ok table : K.tables table -> Drift.almost table -> direct table.
Proof.
 intros A B a v n b w goal P V.
 pose proof (charge _ A B _ _ _ _ _ P _ _ _ empty) as L.
 rewrite !Z.add_0_l in L.
 pose proof (prices (1000*real32 v) goal _ _ 0%Z _ L ltac:(lra)) as H.
 split;[exact H|]. intros N. apply cheaper.
 replace (goal-4591)%Z with (goal+1347*30-45001-0)%Z by lia.
 exact (proj2 (H 30%Z 0%Z 45001%Z N ltac:(lia)
   ltac:(vm_compute;split;discriminate))).
Qed.

Definition relaunch table := forall a v n b w c u m d t goal,
 T.leg table a v n b w -> T.leg table c u m d t ->
 1000*(real32 u-real32 w)<=10500 -> IZR goal<=1000*real32 t ->
 price (1000*real32 v) goal (n+m) (Z.abs (b-a)+Z.abs (d-c)) 10500 /\
 ((n<=30)%Z -> (m<=30)%Z -> thresholds (1000*real32 v) goal 19681).

Lemma relaunch_ok table : K.tables table -> Drift.almost table -> relaunch table.
Proof.
 intros A B a v n b w c u m d t goal P Q G V.
 pose proof (charge _ A B _ _ _ _ _ P _ _ _ empty) as L.
 rewrite !Z.add_0_l in L.
 pose proof (charge _ A B _ _ _ _ _ Q _ _ _ L) as R0.
 pose proof (prices (1000*real32 v) goal _ _ 10500%Z _ R0 ltac:(lra)) as H.
 split;[exact H|]. intros N M. apply cheaper.
 replace (goal-19681)%Z with (goal+1347*60-90001-10500)%Z by lia.
 exact (proj2 (H 60%Z 0%Z 90001%Z ltac:(lia) ltac:(lia)
   ltac:(vm_compute;split;discriminate))).
Qed.

Definition result table := two table /\ wide table /\ screen table /\ group33 table /\
 feed table /\ direct table /\ relaunch table.
Lemma finish table : K.tables table -> Drift.almost table -> result table.
Proof.
 intros J D0. pose proof (both _ J D0) as T0.
 pose proof (gate _ T0) as W. split;[exact T0|]. split;[exact W|].
 split; [|exact (conj (timings33 _ T0)
   (conj (feed_ok _ T0) (conj (direct_ok _ J D0) (relaunch_ok _ J D0))))].
 intros a v n b w c u m d t start U P Q N M A B Y V G L.
 destruct (W _ _ _ _ _ _ _ _ _ _ _ _ P Q N M A B Y V G L) as [D [_ H]].
 exact (limits _ _ D H).
Qed.
Definition boundary := result F.jp /\ result F.us.
End RailAll.

Theorem rail_all_checked : RailAll.boundary.
Proof.
 destruct RorySteering.checked as [J U].
 split.
 - exact (RailAll.finish _ (proj1 J) (Drift.almost_ok _ Drift.jp_circle)).
 - exact (RailAll.finish _ (proj1 U) (Drift.almost_ok _ Drift.us_circle)).
Qed.
