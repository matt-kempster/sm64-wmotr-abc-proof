(** An ordinary last departure toward the already waiting box star.
    All 1,126 static faces, including rail tops. No prescribed approach
    to the launch. The rate limits below are on net travel in Z. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh Brake868 EarlyGround SkipGround RoryThird
 RoryArch BoxStar NearFinish TwoVisits ReturnFlight DeckPound ClimbRoute ClimbBarrier HillRoute.
Import PSSMesh.
Module ReturnHeight.
Module B := Brake868.
Module E := EarlyGround.
Module G := SkipGround.
Module N := NearFinish.
Local Open Scope Z_scope.

Definition row d n :=
 match B.decode d (Z.of_nat n) with
 | Some t =>
   (B.y (normal t)<=?0) || (B.high B.y t<=? -4484) ||
   (-2027<=?B.low B.y t) ||
   (B.high (G.plane 0 1 4) t<=? -14836) ||
   (B.high (G.plane 0 1 2) t<=? -6700)
 | None => false end.
Definition rows d := forallb (row d) (seq 0 1126).
Lemma maps : rows E.jp=true /\ rows E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Both inequalities allow the shorter target, a fresh pound. Even
    unrestricted time at terminal velocity is included. *)
Lemma ordinary w n : 0<=w<=30 -> 0<=n ->
 4*N.rise w n+150*n<=2591 /\ 2*N.rise w n+150*n<=3329.
Proof.
 intros W T. unfold N.rise. set (m:=Z.min n ((w+78)/4)).
 assert (M:0<=m<=n).
 { assert (L:0<=(w+78)/4) by (apply Z.div_pos;lia). unfold m;lia. }
 assert (0<=(30-w)*m) by (apply Z.mul_nonneg_nonneg;lia).
 split; [destruct (Z_le_gt_dec m 17)|destruct (Z_le_gt_dec m 26)];nia.
Qed.
Lemma slide n : 0<=n ->
 4*N.kick_rise n+135*n<=2591 /\ 2*N.kick_rise n+135*n<=3329.
Proof.
 intro T. unfold N.kick_rise. destruct (Z.leb_spec n 44);[|split;lia].
 split; [destruct (Z_le_gt_dec n 23)|destruct (Z_le_gt_dec n 40)];nia.
Qed.
Definition cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=N.height i j in
 (2*h+110*(i+j)<=?2591) && (h+110*(i+j)<=?3329).
Lemma grid : forallb (fun a=>forallb (cell a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bounce i j : 1<=i -> 0<=j ->
 2*N.height i j+110*(i+j)<=2591 /\ N.height i j+110*(i+j)<=3329.
Proof.
 intros I J. pose proof grid as H.
 assert (1<=N.clip i<=30 /\ 0<=N.clip j<=30 /\
         N.clip i<=i /\ N.clip j<=j) by (unfold N.clip;lia).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip j)) ltac:(apply in_seq;lia)).
 unfold cell in H. rewrite !Z2Nat.id in H by lia.
 rewrite andb_true_iff,!Z.leb_le in H.
 pose proof (N.clip_i i j I). pose proof (N.clip_j (N.clip i) j J). lia.
Qed.

Local Open Scope R_scope.
Definition low y z := 4*y+z<= -14836 \/ 2*y+z<= -6700.
Lemma map_cut d : rows d=true -> forall x y z, RoryThird.live d x y z ->
 y< -2027 -> y<= -4484 \/ low y z.
Proof.
 intros C x y z (a&t&I&T&U&P&L) A.
 destruct (G.project _ _ _ _ P) as [_ [HY [_ M]]].
 pose proof (M 0%Z 1%Z 4%Z) as F. specialize (M 0%Z 1%Z 2%Z).
 unfold G.spans in HY,M,F.
 unfold rows in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold row in C. rewrite Z2Nat.id,T in C by lia.
 rewrite !orb_true_iff,!Z.leb_le in C. unfold low.
 destruct C as [[[[C|C]|C]|C]|C];[lia|..];apply IZR_le in C;lra.
Qed.

(** Direct contact or +110 from the start of a ground pound. On the
    flat deck the launch still needs a Z-capable action. As in ReturnFlight
    we grant lift through +17 for that transition and require the ordinary
    timer for the one-bounce case. *)
Definition finish y z Y Z0 :=
 (forall w n, (0<=w<=30)%Z -> (0<=n)%Z -> Y<=y+2+IZR (N.rise w n) ->
   Z0<=z+150+150*IZR n ->
   Y< -4325 /\ ((y<= -4484 -> (w<=17)%Z) -> Y< -4435)) /\
 (forall n, (0<=n)%Z -> Y<=y+2+IZR (N.kick_rise n) ->
   Z0<=z+150+135*IZR n -> Y< -4435) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (N.height i j) ->
   Z0<=z+150+110*IZR (i+j) ->
   Y< -4325 /\ ((30<=i+j)%Z -> Y< -4435)).
Definition threshold d := forall x y z X Y Z0, RoryThird.live d x y z ->
 BoxStar.radius_test X Z0 -> y< -2027 -> finish y z Y Z0.
Lemma exclude d : rows d=true -> threshold d.
Proof.
 intros C x y z X Y Z0 L R A.
 destruct (map_cut d C _ _ _ L A) as [D|D].
 - destruct (ReturnFlight.by_position y z X Y Z0 (or_introl D) R) as [F [K B0]].
   split.
   + intros w n W T H V. destruct (F w n W T H) as [U M].
     split.
     * apply U. assert (150*n<=(521-10*w)*n)%Z by nia.
       apply IZR_le in H0. rewrite mult_IZR in H0. lra.
     * intro P. apply M; [|exact P].
       assert (w<=17)%Z as W0 by auto.
       assert (150*n<=(432-10*w)*n)%Z by nia.
       apply IZR_le in H0. rewrite mult_IZR in H0. lra.
   + split.
     * intros n T H V. apply (proj2 (K n T H)). apply IZR_le in T. lra.
     * intros i j I J H V. destruct (B0 i j I J H) as [U M].
       assert (0<=i+j)%Z by lia. apply IZR_le in H0.
       split; [apply U|intro P;apply (M P)];lra.
 - unfold low in D. pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
   split.
   + intros w n W T H V. destruct (ordinary w n W T) as [F K].
     apply IZR_le in F,K. rewrite plus_IZR,!mult_IZR in F,K.
     assert (Y< -4435) by (destruct D;lra). split;[lra|auto].
   + split.
     * intros n T H V. destruct (slide n T) as [F K].
       apply IZR_le in F,K. rewrite plus_IZR,!mult_IZR in F,K. destruct D;lra.
     * intros i j I J H V. destruct (bounce i j I J) as [F K].
       set (h:=N.height i j) in *. set (n:=(i+j)%Z) in *.
       clearbody h n. apply IZR_le in F,K.
       rewrite (plus_IZR _ _), (mult_IZR 2 h), (mult_IZR 110 n) in F.
       rewrite (plus_IZR _ _), (mult_IZR 110 n) in K.
       assert (Y< -4435) by (destruct D;lra).
       split;[lra|auto].
Qed.

(** A chain of jump kicks that must land on a new non-sliding support
    before the next kick. Grant two extra units in flight and a further
    78 at landing. No limit on the number of repetitions. *)
Definition flat d y := exists a t x z, (0<=a<1126)%Z /\
 B.decode d a=Some t /\ (0<B.y (normal t))%Z /\ E.projected t x y z /\
 RoryArch.slippery t=false.
Inductive chain d : R -> Prop :=
| begin_kicks y : y<= -4484 -> chain d y
| repeat_kick y h n : chain d y -> (0<=n)%Z ->
  h<=y+2+IZR (N.rise 20 n)+78 -> flat d h -> chain d h.

Lemma apex n : (0<=n)%Z -> (N.rise 20 n<=60)%Z.
Proof.
 intro T. unfold N.rise. set (m:=Z.min n ((20+78)/4)).
 assert (m<=n)%Z by (unfold m;lia).
 destruct (Z_le_gt_dec m 5);nia.
Qed.
Definition stops d := forall y, chain d y -> y<= -4484 /\
 forall n, (0<=n)%Z -> y+2+IZR (N.rise 20 n)<= -4422.
Lemma high d : TwoVisits.slopes d -> stops d.
Proof.
 intros S y C. induction C as [y A|y h n C IH T V (a&t&x&z&I&D&U&P&F)].
 - split;[exact A|]. intros n N0. pose proof (apex n N0) as G. apply IZR_le in G. lra.
 - assert (h<= -4484).
   { destruct (Rle_dec h (-4484));[assumption|].
     pose proof (proj2 IH n T).
     pose proof (proj1 (S a t x h z I D U P ltac:(lra))). congruence. }
   split;[assumption|]. intros k K. pose proof (apex k K) as G. apply IZR_le in G. lra.
Qed.

(** Faster returns for either wall. 8y+z is tight at the lower end of
    1585. Include all the static rail triangles in this second check. *)
Local Open Scope Z_scope.
Definition wallrow d n :=
 match B.decode d (Z.of_nat n) with
 | Some t =>
   (B.y (normal t)<=?0) || (B.high B.y t<=? -4484) ||
   (-3788<=?B.low B.y t) || (B.high (G.plane 0 1 8) t<=? -32873)
 | None => false end.
Definition wallrows d := forallb (wallrow d) (seq 0 1126).
Lemma walls : wallrows E.jp=true /\ wallrows E.us=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma fast w n : 0<=w<=30 -> 0<=n ->
 8*N.rise w n+234*n<=3760 /\ 8*N.rise w n+173*n<=2880.
Proof.
 intros W T. unfold N.rise. set (m:=Z.min n ((w+78)/4)).
 assert (M:0<=m<=n).
 { assert (L:0<=(w+78)/4) by (apply Z.div_pos;lia). unfold m;lia. }
 assert (0<=(30-w)*m) by (apply Z.mul_nonneg_nonneg;lia).
 split; [destruct (Z_le_gt_dec m 15)|destruct (Z_le_gt_dec m 13)];nia.
Qed.
Lemma fast_kick n : 0<=n ->
 8*N.kick_rise n+242*n<=3760 /\ 8*N.kick_rise n+199*n<=2880.
Proof.
 intro T. unfold N.kick_rise. destruct (Z.leb_spec n 44);[|split;lia].
 split; [destruct (Z_le_gt_dec n 21)|destruct (Z_le_gt_dec n 18)];nia.
Qed.
Definition fast_cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=N.height i j in
 (4*h+192*(i+j)<=?3760) && (4*h+158*(i+j)<=?2880).
Lemma fast_grid : forallb (fun a=>forallb (fast_cell a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma fast_bounce i j : 1<=i -> 0<=j ->
 4*N.height i j+192*(i+j)<=3760 /\ 4*N.height i j+158*(i+j)<=2880.
Proof.
 intros I J. pose proof fast_grid as H.
 assert (1<=N.clip i<=30 /\ 0<=N.clip j<=30 /\
         N.clip i<=i /\ N.clip j<=j) by (unfold N.clip;lia).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip j)) ltac:(apply in_seq;lia)).
 unfold fast_cell in H. rewrite !Z2Nat.id in H by lia.
 rewrite andb_true_iff,!Z.leb_le in H.
 pose proof (N.clip_i i j I). pose proof (N.clip_j (N.clip i) j J). lia.
Qed.
Local Open Scope R_scope.
Lemma wall_cut d : wallrows d=true -> forall x y z, RoryThird.live d x y z ->
 y< -3788 -> y<= -4484 \/ 8*y+z<= -32873.
Proof.
 intros C x y z (a&t&I&T&U&P&L) A.
 destruct (G.project _ _ _ _ P) as [_ [HY [_ M]]].
 specialize (M 0%Z 1%Z 8%Z). unfold G.spans in HY,M.
 unfold wallrows in C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat a) ltac:(apply in_seq;lia)).
 unfold wallrow in C. rewrite Z2Nat.id,T in C by lia.
 rewrite !orb_true_iff,!Z.leb_le in C.
 destruct C as [[[C|C]|C]|C];[lia|..];apply IZR_le in C;lra.
Qed.

Definition faster y z Y Z0 :=
 (forall w n, (0<=w<=30)%Z -> (0<=n)%Z -> Y<=y+2+IZR (N.rise w n) ->
   (Z0<=z+150+234*IZR n -> Y< -4325) /\
   (Z0<=z+150+173*IZR n -> (y<= -4484 -> (w<=17)%Z) -> Y< -4435)) /\
 (forall n, (0<=n)%Z -> Y<=y+2+IZR (N.kick_rise n) ->
   (Z0<=z+150+242*IZR n -> Y< -4325) /\
   (Z0<=z+150+199*IZR n -> Y< -4435)) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (N.height i j) ->
   (Z0<=z+150+192*IZR (i+j) -> Y< -4325) /\
   ((30<=i+j)%Z -> Z0<=z+150+158*IZR (i+j) -> Y< -4435)).
Definition lower_road d := forall x y z X Y Z0, RoryThird.live d x y z ->
 y< -3788 -> BoxStar.radius_test X Z0 -> faster y z Y Z0.
Lemma low_exclude d : wallrows d=true -> lower_road d.
Proof.
 intros C x y z X Y Z0 L A R.
 pose proof (wall_cut d C _ _ _ L A) as D.
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
 split.
 - intros w n W T H. destruct (fast w n W T) as [F K].
   destruct (ReturnFlight.clean_budget w n W T) as [P [U _]].
   apply IZR_le in P,F,K. rewrite plus_IZR,!mult_IZR in F,K.
   split.
   + intro G0. destruct D;lra.
   + intros G0 V. destruct D as [D|D];[specialize (U (V D));apply IZR_le in U|];lra.
 - split.
   + intros n T H. destruct (fast_kick n T) as [F K].
     pose proof (DeckPound.no_bounce n T) as P.
     apply IZR_le in P,F,K. rewrite plus_IZR,!mult_IZR in F,K.
     destruct D;split;intro G0;lra.
   + intros i j I J H. destruct (fast_bounce i j I J) as [F K].
     pose proof (proj1 (TwoVisits.flight_budget i j I J)) as P.
     pose proof (N.bounds i j I J) as U.
     set (h:=N.height i j) in *. set (n:=(i+j)%Z) in *. clearbody h n.
     apply IZR_le in P,F,K. rewrite plus_IZR,!mult_IZR in F,K.
     split.
     * intro G0. destruct D;lra.
     * intros T G0. specialize (U T). destruct U as [_ [V _]].
       apply IZR_le in V. destruct D;lra.
Qed.

(** Link the unbounded-length climb model to the launch test. The
    floor projection may be up to two units above the measured Y. *)
Definition back d arc dirs := forall a h x y z X Y Z0,
 HillRoute.path d arc dirs a h -> RoryThird.live d x y z ->
 y<=ClimbRoute.y a+2 -> BoxStar.radius_test X Z0 -> faster y z Y Z0.
Lemma connect d arc dirs : HillRoute.bound d arc dirs -> lower_road d -> back d arc dirs.
Proof.
 intros H L a h x y z X Y Z0 P T D R.
 specialize (H _ _ P). exact (L _ _ _ _ _ _ T ltac:(lra) R).
Qed.

(** A speed-independent clock for a single immediate one-bounce
    flight, with the same two units of vertical slack. The stated
    time limits are necessary even with unrestricted lateral travel. *)
Local Open Scope Z_scope.
Definition clock_cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in
 N.height i j+72*(i+j)<=?1734.
Lemma clock_grid : forallb (fun a=>forallb (clock_cell a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma clock i j : 1<=i -> 0<=j -> N.height i j+72*(i+j)<=1734.
Proof.
 intros I J. pose proof clock_grid as H.
 assert (1<=N.clip i<=30 /\ 0<=N.clip j<=30 /\
         N.clip i<=i /\ N.clip j<=j) by (unfold N.clip;lia).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H.
 specialize (H (Z.to_nat (N.clip j)) ltac:(apply in_seq;lia)).
 unfold clock_cell in H. rewrite !Z2Nat.id in H by lia. apply Z.leb_le in H.
 pose proof (N.clip_i i j I). pose proof (N.clip_j (N.clip i) j J). lia.
Qed.
Local Open Scope R_scope.
Definition from_crest := forall y z X Y Z0 i j,
 (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (N.height i j) ->
 BoxStar.radius_test X Z0 ->
 (y<= -3940 -> z<= -2620 ->
   (-4325<=Y -> (i+j<=34)%Z /\ 243*IZR (i+j)<Z0-z) /\
   (-4435<=Y -> (i+j<=37)%Z /\ 223*IZR (i+j)<Z0-z)) /\
 (y<= -3906 -> z<= -2678 ->
   (-4325<=Y -> (i+j<=35)%Z /\ 238*IZR (i+j)<Z0-z) /\
   (-4435<=Y -> (i+j<=38)%Z /\ 219*IZR (i+j)<Z0-z)).
Lemma distance : from_crest.
Proof.
 intros y z X Y Z0 i j I J H R.
 pose proof (clock i j I J) as T.
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as A.
 set (h:=N.height i j) in *. set (n:=(i+j)%Z) in *. clearbody h n.
 apply IZR_le in T. rewrite plus_IZR,mult_IZR in T.
 split;intros B C;split;intro D.
 - assert (K:(n<=34)%Z) by (destruct (Z_le_dec n 34);[assumption|];
     assert (L:(35<=n)%Z) by lia; apply IZR_le in L;lra).
   split;[assumption|apply IZR_le in K;lra].
 - assert (K:(n<=37)%Z) by (destruct (Z_le_dec n 37);[assumption|];
     assert (L:(38<=n)%Z) by lia; apply IZR_le in L;lra).
   split;[assumption|apply IZR_le in K;lra].
 - assert (K:(n<=35)%Z) by (destruct (Z_le_dec n 35);[assumption|];
     assert (L:(36<=n)%Z) by lia; apply IZR_le in L;lra).
   split;[assumption|apply IZR_le in K;lra].
 - assert (K:(n<=38)%Z) by (destruct (Z_le_dec n 38);[assumption|];
     assert (L:(39<=n)%Z) by lia; apply IZR_le in L;lra).
   split;[assumption|apply IZR_le in K;lra].
Qed.

Definition boundary := from_crest /\ threshold E.jp /\ threshold E.us /\ stops E.jp /\ stops E.us /\
 lower_road E.jp /\ lower_road E.us /\
 back E.jp ClimbBarrier.aj ClimbBarrier.dj /\ back E.us ClimbBarrier.au ClimbBarrier.du.
Theorem checked : boundary.
Proof.
 split;[exact distance|].
 destruct HillRoute.checked as [_ [_ [J U]]].
 pose proof (low_exclude _ (proj1 walls)) as P.
 pose proof (low_exclude _ (proj2 walls)) as Q.
 exact (conj (exclude _ (proj1 maps)) (conj (exclude _ (proj2 maps))
  (conj (high _ (TwoVisits.slope_band _ TwoVisits.terrain_jp))
   (conj (high _ (TwoVisits.slope_band _ TwoVisits.terrain_us))
    (conj P (conj Q (conj (connect _ _ _ J P) (connect _ _ _ U Q)))))))).
Qed.
End ReturnHeight.
Theorem return_height_checked : ReturnHeight.boundary.
Proof. exact ReturnHeight.checked. Qed.
