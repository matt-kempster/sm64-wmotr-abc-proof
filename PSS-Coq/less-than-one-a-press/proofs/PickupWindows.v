(** Backward pickup windows.  All heights refer to feet before a new
    action or at the collision poll, not the star-grab animation.
    Reuse BoxStar's horizontal test, clock and hitboxes. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_interaction us_interaction
  jp_behavior_actions us_behavior_actions jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source BoxStar EarlyGround NearFinish DeckPound RoryThird Brake868 SkipGround RoryApproach.
Import ListNotations.
Module PickupWindows.
Local Open Scope Z_scope.

(** Check the actual branch, attack mask, and the velocity write in
    the from-below handler. No evaluation of an entire program. *)
Fixpoint bits (e:expr) : option Z :=
 match e with
 | Ebinop Oshl (Econst_int one _) (Econst_int i _) _ =>
    if Int.eq one Int.one && (Int.unsigned i <? 31)
    then Some (2 ^ Int.unsigned i) else None
 | Ebinop Oor x y _ => match bits x,bits y with
    | Some a,Some b => Some (Z.lor a b) | _,_ => None end
 | _ => None end.
Definition attack_mask interaction attack s :=
 match s with
 | Sifthenelse (Ebinop Oand (Etempvar i _) e _)
    (Ssequence (Scall None (Evar f _) [_; Etempvar j _]) _) _ =>
    Pos.eqb i interaction && Pos.eqb j i && Pos.eqb f attack &&
    match bits e with Some m => m =? 143 | _ => false end
 | _ => false end.
Definition calls f s :=
 match s with Scall None (Evar g _) _ => Pos.eqb f g | _ => false end.
Definition from_below i f s :=
 match s with
 | Sswitch (Etempvar j _) (LScons _ _ (LScons (Some 128) (Ssequence c _) _)) =>
     Pos.eqb i j && calls f c
 | _ => false end.
Definition zero_speed setter s :=
 match s with Scall None (Evar g _) [_; Econst_single x _] =>
  Pos.eqb setter g && Int.eq (Float32.to_bits x) Int.zero | _ => false end.
Definition code interaction attack below vel setter enable handler reset pound star :=
 occurs (attack_mask interaction attack) (fn_body handler) &&
 occurs (from_below interaction below) (fn_body handler) &&
 match fn_body reset with
 | Ssequence write _ =>
   match NearFinish.vertical vel write with [v] => v =? 0 | _ => false end
 | _ => false end &&
 occurs (zero_speed setter) (fn_body pound) &&
 occurs (calls enable) (fn_body star).
Module JP.
Import jp_interaction.
Definition ok := code _interaction _attack_object _hit_object_from_below _vel
 jp_mario_actions_airborne._mario_set_forward_vel
 jp_behavior_actions._set_sparkle_spawn_star_hitbox f_interact_breakable
 f_hit_object_from_below jp_mario_actions_airborne.f_act_ground_pound
 jp_behavior_actions.f_bhv_spawned_star_loop.
End JP.
Module US.
Import us_interaction.
Definition ok := code _interaction _attack_object _hit_object_from_below _vel
 us_mario_actions_airborne._mario_set_forward_vel
 us_behavior_actions._set_sparkle_spawn_star_hitbox f_interact_breakable
 f_hit_object_from_below us_mario_actions_airborne.f_act_ground_pound
 us_behavior_actions.f_bhv_spawned_star_loop.
End US.
Lemma source_ok : JP.ok=true /\ US.ok=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition contact x y z := BoxStar.radius_test x z /\ BoxStar.star_y y.
(** Four specific polls with the star enabled by the end of startup.
    15 holds the peak. Then -50,-54,-58. May stop at first contact. *)
Definition checks x y z :=
 contact x (y+BoxStar.rise 10) z \/ contact x (y+BoxStar.rise 10-50) z \/
 contact x (y+BoxStar.rise 10-50-54) z \/ contact x (y+BoxStar.rise 10-50-54-58) z.
Definition later x y z := BoxStar.radius_test x z /\ -4435<=y<= -4096.
Lemma windows x y z : y<= -4096 -> (checks x y z <-> later x y z).
Proof.
 intro L. unfold checks,contact,later,BoxStar.star_y. change (BoxStar.rise 10) with 110.
 split.
 - intros [[H V]|[[H V]|[[H V]|[H V]]]];split;[exact H|lra|exact H|lra|exact H|lra|exact H|lra].
 - intros [H V]. destruct (Rle_dec y (-4225)).
   + left. split;[exact H|lra].
   + right. destruct (Rle_dec y (-4175)).
     * left. split;[exact H|lra].
     * right. destruct (Rle_dec y (-4121)).
       -- left. split;[exact H|lra].
       -- right. split;[exact H|lra].
Qed.
(** Necessary even if the check is arbitrarily late, XZ changes, or
    some startup rises are lost, provided nothing adds height. *)
Lemma lower x y z h : h<=y+BoxStar.rise 10 -> contact x h z -> -4435<=y.
Proof. change (BoxStar.rise 10) with 110. unfold contact,BoxStar.star_y. intros L [_ H]. lra. Qed.
Lemma no_late_save y k h x Y z :
 BoxStar.first y k -> (4<=k)%Z -> BoxStar.seen y k h -> Y<=h -> ~contact x Y z.
Proof.
 intros F K S L [_ A]. destruct (BoxStar.late _ _ _ F K S) as [_ [H _]].
 unfold BoxStar.star_y in A. lra.
Qed.
Lemma sharp : checks DeckPound.near_x (-4435) DeckPound.near_z /\
 ~BoxStar.ready DeckPound.near_x (-4435) DeckPound.near_z.
Proof.
 split.
 - apply (proj2 (windows DeckPound.near_x (-4435) DeckPound.near_z ltac:(lra))). split;[|lra].
   apply BoxStar.inner_ok. left. unfold BoxStar.inner,DeckPound.near_x,DeckPound.near_z. lra.
 - intro H. apply BoxStar.exact_target in H. destruct H as [_ [L _]]. lra.
Qed.

(** No extra movement for a stored +26 release. Even 12 is one unit
    too low for the waiting star. Reuse the terrain and steering proof
    by projecting JUST the tested XZ onto a member of the old disk. *)
Lemma punch_time n : (0<=n)%Z -> (49<=NearFinish.rise 26 n)%Z -> (n<=11)%Z.
Proof.
 unfold NearFinish.rise. change ((26+78)/4)%Z with 26%Z.
 intros H T. destruct (Z.min_spec n 26) as [[L E]|[L E]]; rewrite E in T;nia.
Qed.
Definition punch d := forall x y z a b X Y Z0 n,
 RoryThird.live d x y z -> y< -4584 -> -1<=x-a<=1 -> -1<=z-b<=1 ->
 (0<=n)%Z -> Y<= -4484+IZR (NearFinish.rise 26 n) ->
 (forall r, r=X-a \/ r=a-X \/ r=Z0-b \/ r=b-Z0 -> NearFinish.possible n r) ->
 ~later X Y Z0.
Lemma edge d : NearFinish.room d=true -> punch d.
Proof.
 intros R0 x y z a b X Y Z0 n H A B0 D T V P [Rad [L _]].
 assert (O:BoxStar.ready X (-4424) Z0).
 { apply BoxStar.exact_target. split;[exact Rad|unfold BoxStar.low;lra]. }
 pose proof (proj2 (proj2 (NearFinish.room_geometry d R0 _ _ _ H)) A _ _ _ _ _ B0 D O) as G.
 assert (U:(49<=NearFinish.rise 26 n)%Z) by (apply le_IZR;lra).
 pose proof (punch_time _ T U) as W.
 assert (Q:forall r, NearFinish.possible n r -> r<201).
 { intros r (u&v&m&E&F&J). exact (NearFinish.distance _ _ _ _ _ E F J W). }
 unfold NearFinish.gap in G. destruct G as [G|[G|[G|G]]];
   apply (Rlt_asym _ _ G);apply Q;apply P;auto.
Qed.

(** The actual post-hit arc can be shorter, e.g. after hitting the
    ground. No extra impulse, upward snap or new action is granted. *)
Lemma from_below_miss y x h z n :
 y< -4200 -> (12<=n)%Z -> h<=y+IZR (NearFinish.rise 0 n) -> ~contact x h z.
Proof.
 intros L T V [_ H]. unfold BoxStar.star_y in H.
 assert (Q:(NearFinish.rise 0 n<= -264)%Z).
 { unfold NearFinish.rise. change ((0+78)/4)%Z with 19%Z.
   destruct (Z.min_spec n 19) as [[A E]|[A E]];rewrite E;nia. }
 apply IZR_le in Q. lra.
Qed.
Lemma kick_cost y x h z n :
 (12<=n)%Z -> h<=y+IZR (NearFinish.rise 16 n) -> contact x h z -> -4253<=y.
Proof.
 intros T V [_ H]. unfold BoxStar.star_y in H.
 assert (Q:(NearFinish.rise 16 n<= -72)%Z).
 { unfold NearFinish.rise. change ((16+78)/4)%Z with 23%Z.
   destruct (Z.min_spec n 23) as [[A E]|[A E]];rewrite E;nia. }
 apply IZR_le in Q. lra.
Qed.

(** Uninterrupted deck rebound, before terminal descent. At n=9
    the 159-unit threshold needs 101/3 initial vertical speed.
    After reaching terminal speed an unassisted descent cannot
    improve the already achieved maximum. *)
Definition arc v n := -4484+v*IZR n-2*IZR n*(IZR n-1).
Lemma minimum v n : (0<=n)%Z -> -4325<=arc v n -> 101/3<=v.
Proof.
 unfold arc. intros T H.
 assert (P:(0<=(n-9)*(6*n-53))%Z) by (destruct (Z_le_gt_dec n 8);nia).
 apply IZR_le in P. rewrite mult_IZR,!minus_IZR,mult_IZR in P.
 apply IZR_le in T. destruct (Req_dec (IZR n) 0) as [E|E];[rewrite E in H;lra|].
 apply Rnot_lt_le. intro V. nra.
Qed.
Lemma timings n : (0<=n)%Z ->
 (BoxStar.star_y (arc 34 n) <-> (8<=n<=10)%Z).
Proof.
 intros T. unfold arc,BoxStar.star_y.
 replace (-4484 + 34*IZR n - 2*IZR n*(IZR n-1)) with
   (IZR (-4484 + 34*n - 2*n*(n-1))) by (rewrite !minus_IZR,plus_IZR,!mult_IZR,minus_IZR;ring).
 change (IZR (-4484+34*n-2*n*(n-1))+IZR 160 >= IZR (-4165) /\
        IZR (-4484+34*n-2*n*(n-1))<=IZR (-4165)+IZR 50 <-> (8<=n<=10)%Z).
 rewrite <- !plus_IZR. split.
 - intros [A B0]. apply Rge_le in A. apply le_IZR in A. nia.
 - intro H. split; [apply Rle_ge|];apply IZR_le;nia.
Qed.
Lemma slow_slide i j x y z :
 (1<=i)%Z -> (0<=j)%Z -> 4*(y+4484)<=IZR (NearFinish.local_gain i j) -> ~later x y z.
Proof.
 intros I J V [_ [L _]]. pose proof (NearFinish.local_limit _ _ I J) as G.
 apply IZR_le in G. lra.
Qed.

(** Apply the two different terminal tests to an entire supported
    launch triangle. The progress premise bounds net travel including
    any corrections. No timer requirement for direct star overlap. *)
Local Open Scope Z_scope.
Definition cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=NearFinish.height i j in
 (h+150*(i+j)<=?5067) && (5*h+190*(i+j)<=?3400) &&
 (h+80*(i+j)<=?2034).
Lemma grid : forallb (fun i=>forallb (cell i) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bound i j : 1<=i -> 0<=j ->
 NearFinish.height i j + 150*(i+j)<=5067 /\ 5*NearFinish.height i j+190*(i+j)<=3400 /\
 (33<=i+j -> NearFinish.height i j<= -606) /\ (39<=i+j -> NearFinish.height i j<= -1086).
Proof.
 intros I J. pose proof grid as G.
 assert (1<=NearFinish.clip i<=30 /\ 0<=NearFinish.clip j<=30) by (unfold NearFinish.clip;lia).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (NearFinish.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (NearFinish.clip j)) ltac:(apply in_seq;lia)).
 unfold cell in G. rewrite !Z2Nat.id in G by lia.
 rewrite !andb_true_iff,!Z.leb_le in G.
 pose proof (NearFinish.clip_i i j I). pose proof (NearFinish.clip_j (NearFinish.clip i) j J).
 assert (NearFinish.clip i<=i /\ NearFinish.clip j<=j) by (unfold NearFinish.clip;lia).
 lia.
Qed.
Definition early d (r:Z*Z) :=
 let '(id,p):=r in match Brake868.decode d (NearFinish.index id) with
 | Some t => (0<?p) && (Brake868.high Brake868.z t<=? -1300) &&
   ((2*Brake868.high Brake868.y t+13941)/150 * p <=? 6219)
 | _ => false end.
Definition last d id :=
 match Brake868.decode d (NearFinish.index id) with
 | Some t => (Brake868.high (SkipGround.plane 0 1 10) t<=? -41752) &&
             (Brake868.high Brake868.y t<=? -4034)
 | _ => false end.
Definition surfaces d := forallb (early d) NearFinish.early=true /\ forallb (last d) NearFinish.final=true.
Lemma faces : surfaces EarlyGround.jp /\ surfaces EarlyGround.us.
Proof. unfold surfaces. repeat split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition roads d := forall id t x y z i j X Y Z0,
 Brake868.decode d (NearFinish.index id)=Some t -> EarlyGround.projected t x y z ->
 (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (NearFinish.height i j) ->
 BoxStar.radius_test X Z0 ->
 ((forall p, In (id,p) NearFinish.early ->
     NearFinish.progress Z0<=NearFinish.progress z+34+IZR p*IZR (i+j) -> Y< -4435) /\
  (In id NearFinish.final ->
     (NearFinish.progress Z0<=NearFinish.progress z+34+190*IZR (i+j) -> Y< -4325) /\
     ((30<=i+j)%Z -> NearFinish.progress Z0<=NearFinish.progress z+34+160*IZR (i+j) -> Y< -4435))).
Lemma reject d : surfaces d -> roads d.
Proof.
 intros [A L] id t x y z i j X Y Z0 D P I J V R.
 pose proof (NearFinish.needed _ (proj1 (proj2 (BoxStar.outer_ok _ _ R)))) as Need.
 pose proof (NearFinish.progress_bound z) as Z1.
 destruct (bound i j I J) as [H [F [G U]]].
 destruct (SkipGround.project _ _ _ _ P) as [_ [HY [HZ M]]].
 specialize (M 0%Z 1%Z 10%Z). unfold SkipGround.spans in HY,HZ,M.
 split.
 - intros p Ip Travel. rewrite forallb_forall in A. specialize (A _ Ip).
   unfold early in A. rewrite D in A. rewrite !andb_true_iff,Z.ltb_lt,!Z.leb_le in A.
   destruct A as [[Pos ZB] Budget]. apply IZR_le in ZB.
   rewrite Rmax_left in Z1 by lra.
   apply Rnot_le_lt. intro Height.
   assert (Len:(150*(i+j)<=2*Brake868.high Brake868.y t+13941)%Z).
   { apply IZR_le in H. rewrite plus_IZR,mult_IZR in H.
     apply le_IZR. rewrite plus_IZR,!mult_IZR. lra. }
   assert (Short:(i+j<=(2*Brake868.high Brake868.y t+13941)/150)%Z).
   { apply Z.div_le_lower_bound;lia. }
   assert (Cost:(p*(i+j)<=6219)%Z) by nia.
   apply IZR_le in Cost. rewrite mult_IZR in Cost. lra.
 - intro Last. rewrite forallb_forall in L. specialize (L _ Last).
   unfold last in L. rewrite D in L. rewrite andb_true_iff,!Z.leb_le in L.
   destruct L as [Slope Top]. apply IZR_le in Slope,Top.
   apply IZR_le in F. rewrite plus_IZR,!mult_IZR in F.
   split.
   + intro Trip. unfold Rmax in Z1. destruct Rle_dec;[lra|].
     assert (W:(33<=i+j)%Z).
     { assert (Step:32<IZR (i+j)) by lra. apply lt_IZR in Step. lia. }
     apply G in W. apply IZR_le in W. lra.
   + intros Age Trip.
     pose proof (proj2 (proj2 (NearFinish.bounds i j I J Age))) as K.
     apply IZR_le in K. rewrite plus_IZR,!mult_IZR in K.
     unfold Rmax in Z1. destruct Rle_dec;[lra|].
     assert (W:(39<=i+j)%Z).
     { assert (Step:38<IZR (i+j)) by lra. apply lt_IZR in Step. lia. }
     apply U in W. apply IZR_le in W. lra.
Qed.

(** A waiting star needs no Z press, but its own overlap still
    consumes height. Give away all 356 units of the door, two units
    of horizontal error and half a unit of height. No yaw condition.
    The travel hypothesis includes any actual wall displacement. *)
Definition through1585 :=
 forall x y z X Y Z0 v (n:Z),
 EarlyGround.projected RoryApproach.floor1585 x y z ->
 (0<=n<=29)%Z ->
 Y <= y + RoryApproach.rise (IZR n) + 1/2 ->
 Z0 <= z + 358 + RoryApproach.travel_at v (IZR n) ->
 contact X Y Z0 ->
 (z<= -833 -> 254131/1000<v) /\
 (v<=251 -> -523<z) /\
 (v<=191 -> (n<=18)%Z /\ 1829<z).
Lemma through : through1585.
Proof.
 intros x y z X Y Z0 v n P K H D [R [V _]].
 destruct (RoryApproach.plane1585 _ _ _ P) as [Bounds Plane].
 pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ R))) as Zmin.
 destruct K as [N U]. apply IZR_le in N,U.
 unfold RoryApproach.rise in H. unfold RoryApproach.travel_at in D.
 assert (L:IZR n<=23 \/ 24<=IZR n)
   by (destruct (Z_le_gt_dec n 23);[left|right];apply IZR_le;lia).
 split.
 - intro B. apply Rnot_le_lt. intro S. destruct L; nra.
 - split.
   + intro S. destruct L; nra.
   + intro S. assert (T:(n<=18)%Z).
     { destruct (Z_le_gt_dec n 18);[assumption|].
       assert (A:(19<=n)%Z) by lia. apply IZR_le in A. nra. }
     split;[exact T|apply IZR_le in T;nra].
Qed.

Definition boundary :=
 through1585 /\
 roads EarlyGround.jp /\ roads EarlyGround.us /\
 JP.ok=true /\ US.ok=true /\
 (forall x y z, y<= -4096 -> (checks x y z <-> later x y z)) /\
 (forall x y z h, h<=y+BoxStar.rise 10 -> contact x h z -> -4435<=y) /\
 (forall y k h x Y z, BoxStar.first y k -> (4<=k)%Z -> BoxStar.seen y k h -> Y<=h -> ~contact x Y z) /\
 (checks DeckPound.near_x (-4435) DeckPound.near_z /\
  ~BoxStar.ready DeckPound.near_x (-4435) DeckPound.near_z) /\
 punch EarlyGround.jp /\ punch EarlyGround.us /\
 (forall y x h z n, y< -4200 -> (12<=n)%Z -> h<=y+IZR (NearFinish.rise 0 n) -> ~contact x h z) /\
 (forall y x h z n, (12<=n)%Z -> h<=y+IZR (NearFinish.rise 16 n) -> contact x h z -> -4253<=y) /\
 (forall v n, (0<=n)%Z -> -4325<=arc v n -> 101/3<=v) /\
 BoxStar.star_y (arc (101/3) 9) /\
 (forall n, (0<=n)%Z -> (BoxStar.star_y (arc 34 n) <-> (8<=n<=10)%Z)) /\
 (forall i j x y z, (1<=i)%Z -> (0<=j)%Z -> 4*(y+4484)<=IZR (NearFinish.local_gain i j) ->
   ~later x y z).
Theorem checked : boundary.
Proof.
 destruct source_ok as [A D]. destruct NearFinish.terrain as [_ [_ [P Q]]].
 split;[exact through|].
 destruct faces as [J U]. split;[exact (reject _ J)|]. split;[exact (reject _ U)|].
 split;[exact A|]. split;[exact D|]. split;[exact windows|].
 split;[exact lower|]. split;[exact no_late_save|]. split;[exact sharp|].
 split;[exact (edge _ P)|]. split;[exact (edge _ Q)|].
 split;[exact from_below_miss|]. split;[exact kick_cost|]. split;[exact minimum|].
 split;[unfold BoxStar.star_y,arc;lra|]. exact (conj timings slow_slide).
Qed.
End PickupWindows.
Theorem pickup_windows_checked : PickupWindows.boundary.
Proof. exact PickupWindows.checked. Qed.
