(** Returning from the 1412 climb to an already tangible star.
    At each potential last launch, use the JP/US static-support
    alternative proved in TwoVisits. Travel means actual net Z,
    including collisions. The arc and travel bounds are hypotheses,
    not assertions about every reachable controller history. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import EarlyGround RoryThird BoxStar NearFinish
  DeckPound PickupWindows BounceClock TwoVisits.

Module ReturnFlight.
Module N := NearFinish.
Local Open Scope Z_scope.

(** The road invariant is 10*y + z <= -41425. After granting +2
    in height and +150 in Z, a direct contact costs strictly more
    than 3658 in the same units. Starting a pound costs over 2558.
    For a clean flight each unit of initial lift substitutes for
    ten units per movement of net downhill travel, up to the cap. *)
Lemma clean_budget w n : 0<=w<=30 -> 0<=n ->
 N.rise w n<=128 /\ (w<=17 -> N.rise w n<=45) /\
 10*N.rise w n+(521-10*w)*n<=3654 /\
 10*N.rise w n+(432-10*w)*n<=2552.
Proof.
 intros W T. unfold N.rise. set (m:=Z.min n ((w+78)/4)).
 assert (M:0<=m<=n).
 { assert (L:0<=(w+78)/4) by (apply Z.div_pos;lia). unfold m;lia. }
 split.
 - assert (0<=(30-w)*m) by (apply Z.mul_nonneg_nonneg;lia).
   assert (0<=(m-8)*(m-8)) by (destruct (Z_le_gt_dec m 8);nia).
   nia.
 - split.
   + intro H. assert (0<=(17-w)*m) by (apply Z.mul_nonneg_nonneg;lia).
     destruct (Z_le_gt_dec m 4);nia.
   + assert (0<=w*(n-m)) by (apply Z.mul_nonneg_nonneg;lia).
     split.
     * assert (0<=(m-13)*(m-14)) by (destruct (Z_le_gt_dec m 13);nia).
       destruct (Z_le_gt_dec m 13);nia.
     * assert (0<=(m-11)*(m-12)) by (destruct (Z_le_gt_dec m 11);nia).
       destruct (Z_le_gt_dec m 11);nia.
Qed.
Lemma kick_budget n : 0<=n ->
 10*N.kick_rise n+252*n<=3648 /\ 10*N.kick_rise n+189*n<=2544.
Proof.
 intro T. unfold N.kick_rise. destruct (Z.leb_spec n 44);[|split;lia].
 split.
 - assert (0<=(n-19)*(n-20)) by (destruct (Z_le_gt_dec n 19);nia).
   destruct (Z_le_gt_dec n 19);nia.
 - assert (0<=(n-15)*(n-16)) by (destruct (Z_le_gt_dec n 15);nia).
   destruct (Z_le_gt_dec n 15);nia.
Qed.

(** Half-unit vertical envelope, granting one rebound. The second
    inequality is needed only for a timer exit after 30 movements.
    No limit on the number of movements is assumed in bounce_budget. *)
Definition cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=N.height i j in
 (5*h+201*(i+j)<=?3655) &&
 ((i+j<?30) || (5*h+170*(i+j)<=?2550)).
Lemma grid : forallb (fun a=>forallb (cell a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bounce_budget i j : 1<=i -> 0<=j ->
 5*N.height i j+201*(i+j)<=3655 /\
 (30<=i+j -> 5*N.height i j+170*(i+j)<=2550).
Proof.
 intros I J. pose proof grid as G.
 assert (1<=N.clip i<=30 /\ 0<=N.clip j<=30 /\
         (30<=i+j -> 30<=N.clip i+N.clip j) /\
         N.clip i<=i /\ N.clip j<=j) by (unfold N.clip;lia).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (N.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (N.clip j)) ltac:(apply in_seq;lia)).
 unfold cell in G. rewrite !Z2Nat.id in G by lia.
 rewrite andb_true_iff,orb_true_iff,!Z.leb_le,Z.ltb_lt in G.
 pose proof (N.clip_i i j I). pose proof (N.clip_j (N.clip i) j J).
 lia.
Qed.

Local Open Scope R_scope.
(** Test the whole rounded horizontal disk. Both tests only need
    a lower bound on Y, so arrivals above the old low box window
    and the outer parts of the disk are included. *)
Definition finish y z Y Z0 :=
 (forall w n, (0<=w<=30)%Z -> (0<=n)%Z -> Y<=y+2+IZR (N.rise w n) ->
   (Z0<=z+150+IZR ((521-10*w)*n) -> Y< -4325) /\
   (Z0<=z+150+IZR ((432-10*w)*n) -> (y<= -4484 -> (w<=17)%Z) -> Y< -4435)) /\
 (forall n, (0<=n)%Z -> Y<=y+2+IZR (N.kick_rise n) ->
   (Z0<=z+150+252*IZR n -> Y< -4325) /\
   (Z0<=z+150+189*IZR n -> Y< -4435)) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (N.height i j) ->
   (Z0<=z+150+201*IZR (i+j) -> Y< -4325) /\
   ((30<=i+j)%Z -> Z0<=z+150+170*IZR (i+j) -> Y< -4435)).
Definition descent d := forall x y z X Y Z0, RoryThird.live d x y z ->
 y<= -3938 -> BoxStar.radius_test X Z0 -> finish y z Y Z0.
Lemma by_position y z X Y Z0 :
 (y<= -4484 \/ 10*y+z<= -41425) -> BoxStar.radius_test X Z0 -> finish y z Y Z0.
Proof.
 intros A R.
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
 split.
 - intros w n W T H. destruct (clean_budget w n W T) as [P [U [B C]]].
   apply IZR_le in P,B,C. rewrite plus_IZR,mult_IZR in B,C.
   split.
   + intro G. destruct A;lra.
   + intros G K. destruct A as [E|E];[specialize (U (K E));apply IZR_le in U|];lra.
 - split.
   + intros n T H. destruct (kick_budget n T) as [B C].
     pose proof (DeckPound.no_bounce n T) as P.
     apply IZR_le in P,B,C. rewrite plus_IZR,!mult_IZR in B,C.
     destruct A;split;intro G;lra.
   + intros i j I J H. destruct (bounce_budget i j I J) as [B C].
     pose proof (proj1 (TwoVisits.flight_budget i j I J)) as P.
     apply IZR_le in P,B. rewrite plus_IZR,!mult_IZR in B.
     split.
     * intro G. destruct A;lra.
     * intros T G. specialize (C T).
       pose proof (proj1 (proj2 (N.bounds i j I J T))) as U.
       apply IZR_le in C,U. rewrite plus_IZR,!mult_IZR in C.
       destruct A;lra.
Qed.

Lemma exclude d : TwoVisits.slopes d -> descent d.
Proof.
 intros S x y z X Y Z0 L D R.
 pose proof (TwoVisits.road_or_deck d S _ _ _ L D) as A.
 exact (by_position y z X Y Z0 A R).
Qed.

(** A normal live floor prevents the timer exit before any horizontal
    test. The timed inequality above also covers a selected death plane,
    provided the subsequent trajectory still obeys the same envelope. *)
Definition timer d := forall x f z y Y i j t b,
 RoryThird.live d x f z -> y<= -3938 ->
 (1<=i)%Z -> (0<=j)%Z -> BounceClock.segment (i+j) t b ->
 (30<(t+1) mod 65536)%Z -> 2*(Y-y-2)<=IZR (N.height i j) -> Y-f<=500.
Lemma no_timer d : N.room d=true -> timer d.
Proof.
 intros R x f z y Y i j t b L A I J S T H.
 pose proof (N.release_block d R x f z y Y i j t b L I J S T H) as G.
 apply Rnot_lt_le. intro K. specialize (G K). lra.
Qed.

Definition boundary :=
 descent EarlyGround.jp /\ descent EarlyGround.us /\
 timer EarlyGround.jp /\ timer EarlyGround.us.
Lemma checked : boundary.
Proof.
 destruct N.terrain as [_ [_ [P Q]]].
 exact (conj (exclude _ (TwoVisits.slope_band _ TwoVisits.terrain_jp))
        (conj (exclude _ (TwoVisits.slope_band _ TwoVisits.terrain_us))
        (conj (no_timer _ P) (no_timer _ Q)))).
Qed.
End ReturnFlight.

Theorem return_flight_checked : ReturnFlight.boundary.
Proof. exact ReturnFlight.checked. Qed.
