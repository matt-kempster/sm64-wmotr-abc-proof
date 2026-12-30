(** Last ordinary reset before a box-star approach through 1541/1220.
    The inverse calculator supplies the poll enclosure and excludes n=0.
    Allow ANY input prefix before the reset and all four landing quarters.
    Heights h and w are BEFORE the collision snap, b is AFTER the bounce. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source Mesh RailGate EarlyGround SkipGround
 FloorWindow Plane32 MeshCasts Headroom Relaunch BounceClock Direct1597
 Spent1541 Late1541 AimBoxes AirLead Flight1591 Edge1591.
Import ListNotations.
Module ResetChain.
Local Open Scope Z_scope.

(** j is the first bounce update. n complete movements follow before
    the landing movement. A short arc crosses the gap BEFORE the bounce.
    Grant a separate (looser) timer budget in those cases. *)
Definition depth n := if (4<=?n) then 4 else 5.
Definition clock d j n :=
 let t:=j+n in t<65536 /\
 (t<depth n \/ exists c a x y z h,
   BounceClock.segment (t-depth n) c a /\
   Late1541.patch x y z /\ finite32 y /\ Late1541.surface d x z h /\
   Headroom.accepts_floor y h /\
   ((c+1) mod 65536<=30 \/ Float32.cmp Cgt (Float32.sub y h) (single_int 500)=false)).
Lemma age d j n : Late1541.far d -> clock d j n -> j+n<=29+depth n.
Proof.
 intros G [T [A|(c&a&x&y&z&h&C&U&V&W&X&Y)]];[lia|].
 destruct (BounceClock.count _ _ _ C) as [L [K _]].
 assert (R:4<=depth n<=5) by (unfold depth;destruct (4<=?n);lia).
 rewrite Z.mod_small in K by lia.
 destruct Y as [Y|Y].
 - rewrite Z.mod_small in Y by lia. lia.
 - rewrite (proj2 (G _ _ _ _ U V W X)) in Y. discriminate.
Qed.

(** Drop in eighths of a unit. Include the descent before the first
    contact, with that contact on any quarter. The ground can only
    lift the feet at the snap. *)
Definition drop j n q := 2*Direct1597.dist (4*j) - Spent1541.sum j (Z.to_nat (4*n+q)).
Definition valid j n q := 1<=j /\ 1<=n /\ j+n<=29+depth n /\ 1<=q<=4.
Definition maximum j n q :=
 drop j n q<=13560 /\
 (4<=n -> drop j n q<=12960+150*q) /\
 (4<=n -> (j<>1 \/ n<>32) -> drop j n q<=12960).
Definition test j n q :=
 (drop j n q<=?13560) &&
 ((n<?4) || ((drop j n q<=?12960+150*q) &&
   (((j=?1)&&(n=?32)) || (drop j n q<=?12960)))).
Definition samples := seq 1 33.
Definition check (f:Z->Z->Z->bool) := forallb (fun i=>forallb (fun k=>
 let j:=Z.of_nat i in let n:=Z.of_nat k in
 (29+depth n <? j+n) || forallb (fun r=>f j n (Z.of_nat r)) (seq 1 4))
 samples) samples.
Lemma table : check test=true.
Proof. vm_compute. reflexivity. Qed.
Lemma get f j n q : valid j n q -> check f=true -> f j n q=true.
Proof.
 intros [J [N [K Q]]].
 assert (R:4<=depth n<=5) by (unfold depth;destruct (4<=?n);lia).
 intro F. unfold check in F.
 rewrite forallb_forall in F. specialize (F (Z.to_nat j) ltac:(unfold samples;apply in_seq;lia)).
 rewrite forallb_forall in F. specialize (F (Z.to_nat n) ltac:(unfold samples;apply in_seq;lia)).
 rewrite !Z2Nat.id in F by lia. rewrite orb_true_iff,Z.ltb_lt in F.
 destruct F as [U|F];[lia|]. rewrite forallb_forall in F.
 specialize (F (Z.to_nat q) ltac:(apply in_seq;lia)). rewrite Z2Nat.id in F by lia.
 exact F.
Qed.
Lemma bound j n q : valid j n q -> maximum j n q.
Proof.
 intro P. pose proof (get test _ _ _ P table) as F.
 unfold test in F. repeat rewrite andb_true_iff in F.
 repeat rewrite orb_true_iff in F. repeat rewrite andb_true_iff in F.
 repeat rewrite orb_true_iff in F. repeat rewrite andb_true_iff in F.
 rewrite !Z.leb_le,!Z.ltb_lt,!Z.eqb_eq in F.
 unfold maximum. lia.
Qed.

Local Open Scope R_scope.
Definition path d j n q s b h w :=
 clock d j n /\ (1<=j /\ 1<=n /\ 1<=q<=4)%Z /\
 (exists k, Direct1597.ordinary s k h /\ (k<=4*j)%Z) /\ real32 h<=real32 b /\
 Spent1541.arc j b (Z.to_nat (4*n+q)) w.
Definition ceiling d := forall j n q s b h w i l x y z,
 path d j n q s b h w -> AimBoxes.cuboid i l x y z ->
 real32 w<=y ->
 real32 s< -246.75 /\
 ((4<=n)%Z -> real32 s< -321.75 + IZR q * (75/4)) /\
 ((4<=n)%Z -> real32 s>= -321.75 -> (j=1 /\ n=32)%Z).
Lemma upper d : Late1541.far d -> ceiling d.
Proof.
 intros G j n q s b h w i l x y z [C [A [[k [D0 K]] [U V]]]] [_ [_ [Y _]]] W.
 pose proof (age _ _ _ G C) as Age.
 assert (R:(4<=depth n<=5)%Z) by (unfold depth;destruct (4<=?n)%Z;lia).
 destruct (bound j n q ltac:(unfold valid;lia)) as [B [B1 B2]].
 destruct (Direct1597.height _ _ _ D0) as [L H].
 pose proof (Spent1541.height _ _ _ _ V) as P. rewrite Z2Nat.id in P by lia.
 pose proof (Spent1541.mono _ _ (conj L K)) as M. apply IZR_le in M.
 assert (K1:IZR k<=132) by (apply IZR_le;lia).
 assert (K2:IZR (4*n+q)<=136) by (apply IZR_le;lia).
 assert (K3:IZR k+IZR (4*n+q)<=140) by (rewrite <- plus_IZR;apply IZR_le;lia).
 unfold drop in B,B1,B2. apply IZR_le in B. rewrite minus_IZR,mult_IZR in B.
 split;[lra|]. split.
 - intro N. specialize (B1 N). apply IZR_le in B1.
   rewrite minus_IZR,plus_IZR,!mult_IZR in B1. lra.
 - intros N J. destruct (Z.eq_dec j 1), (Z.eq_dec n 32);try tauto;
   specialize (B2 N ltac:(lia));apply IZR_le in B2;
   rewrite minus_IZR,mult_IZR in B2;lra.
Qed.

(** Actual lower bound on both triangles, including their seam. *)
Definition road d := forall t u v, Edge1591.road t u v ->
 -245.125<=real32 (Headroom.height t u v) /\
 (exists i,Relaunch.site d i t u v).
Lemma road_ok d : Edge1591.mesh d -> Plane32.all_faces d -> road d.
Proof.
 intros [A B] P t u v [Q F].
 assert (L:exists i,Relaunch.site d i t u v).
 { assert (UV:MeshCasts.here u /\ MeshCasts.here v).
   { destruct Q as [-> | ->];
     cbv [PSSWindow.passes PSSWindow.det Edge1591.a Edge1591.b Flight1591.crest] in F;
     unfold MeshCasts.here;lia. }
   destruct UV as [U V]. destruct Q as [-> | ->].
   - exists 908%Z. exact (conj A (conj U (conj V F))).
   - exists 909%Z. exact (conj B (conj U (conj V F))). }
 split;[|exact L]. destruct L as [i I].
 destruct (Relaunch.project _ _ _ _ _ P I) as [r [H [_ [_ E]]]].
 destruct (SkipGround.project _ _ _ _ H) as [_ [T _]].
 unfold SkipGround.spans in T. destruct Q as [-> | ->];
   change (-245<=r<= -112) in T;lra.
Qed.
Definition excluded d := forall j n q s b h w i l x y z t u v,
 Edge1591.road t u v -> real32 (Headroom.height t u v)-1<=real32 s ->
 path d j n q s b h w -> AimBoxes.cuboid i l x y z -> real32 w<=y -> False.
Lemma no_return d : ceiling d -> road d -> excluded d.
Proof.
 intros C R j n q s b h w i l x y z t u v T U V W X.
 pose proof (proj1 (R _ _ _ T)). pose proof (proj1 (C _ _ _ _ _ _ _ _ _ _ _ _ V W X)). lra.
Qed.
(** Earlier immediate resets. Bound the total altitude gain without
    requiring the pre-landing heading to survive a reset. *)
Local Open Scope Z_scope.
Definition gain_test (f:Z->nat->bool) :=
 forallb (fun a=>let j:=Z.of_nat a in
    forallb (f j)
      (seq 0 65)) (seq 1 19).
(** Use m+3 rather than rounding up the final partial update. This
    relaxation lets each subsequent quarter pay for its own duration. *)
Definition small j m :=
 let v:=Spent1541.sum j m-2*Direct1597.dist (4*j-3) in
 let t:=4*j+Z.of_nat m+3 in
 (v<=?24) && (v+32*t<=?1592) && (v+40*t<=?2304).
Lemma from_gain f j m : gain_test f=true -> 1<=j<=19 -> (m<=64)%nat -> f j m=true.
Proof.
 intros F J T. unfold gain_test in F. rewrite forallb_forall in F.
 specialize (F (Z.to_nat j) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in F by lia. rewrite forallb_forall in F.
 apply F; apply in_seq;lia.
Qed.
Lemma rise_table : gain_test small=true.
Proof. vm_compute. reflexivity. Qed.
Definition price j m k :=
 let v:=Spent1541.sum j m-2*Direct1597.dist k in
 let t:=4*j+Z.of_nat m+3 in
 v<=24 /\ v+32*t<=1592 /\ v+40*t<=2304.
Lemma short_rise j m k : 1<=j -> 4*j-3<=k -> (m<=64)%nat -> price j m k.
Proof.
 intros J K T. pose proof (from_gain small (Z.min j 19) m rise_table ltac:(lia) T) as F.
 unfold small in F. repeat rewrite andb_true_iff in F. rewrite !Z.leb_le in F.
 assert (U:forall r, Spent1541.sum j r=Spent1541.sum (Z.min j 19) r).
 { intro r. induction r as [|r H];[reflexivity|].
   cbn [Spent1541.sum]. rewrite H. unfold Spent1541.vel,Spent1541.lift.
   replace (Z.min 75 (4*j)) with (Z.min 75 (4*Z.min j 19)) by lia. reflexivity. }
 assert (D:Direct1597.dist (4*Z.min j 19-3)+80*(j-Z.min j 19)<=Direct1597.dist k).
 { destruct (Z_le_gt_dec j 19) as [A|A].
   - rewrite Z.min_l by lia. pose proof (Spent1541.mono (4*j-3) k ltac:(lia)). lia.
   - rewrite Z.min_r by lia.
     change (2520+80*(j-19)<=Direct1597.dist k).
     unfold Direct1597.dist. rewrite (proj2 (Z.ltb_ge k 76) ltac:(lia)). lia. }
 unfold price. rewrite U. lia.
Qed.
Lemma rise j m k : 1<=j -> 4*j-3<=k -> price j m k.
Proof.
 intros J K. induction m as [|m IH].
 - apply short_rise;lia.
 - destruct (Nat.leb_spec0 64 m) as [L|L];[|apply short_rise;lia].
   unfold price in *. cbn [Spent1541.sum].
   assert (P:16<=Z.of_nat m/4) by (apply Z.div_le_lower_bound;lia).
   unfold Spent1541.vel,Spent1541.lift. lia.
Qed.

Local Open Scope R_scope.
(** There can be two air snaps and at most three more supported ground
    quarters before the next departure. Each can add at most 80. *)
Definition timed s u t := exists j k m h b w,
 (1<=j /\ 4*j-3<=k<=4*j /\ k+Z.of_nat m<=2048 /\
   t=j+(Z.of_nat m+3)/4)%Z /\
 Direct1597.ordinary s k h /\ real32 b<=real32 h+80 /\ Spent1541.arc j b m w /\
 real32 u<=real32 w+4*80.
Definition budget := forall s u t, timed s u t ->
 real32 u<=real32 s+404 /\
 real32 u+16*IZR t<=real32 s+600 /\
 real32 u+20*IZR t<=real32 s+689.
Lemma budget_ok : budget.
Proof.
 intros s u t (j&k&m&h&b&w&[J [[K _] [Q T]]]&A&B&C&E).
 destruct (rise j m k J K) as [R [R1 R2]].
 assert (P:(4*t<=4*j+Z.of_nat m+3)%Z).
 { rewrite T. pose proof (Z.div_mod (Z.of_nat m+3) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_nat m+3) 4 ltac:(lia)). lia. }
 destruct (Direct1597.height _ _ _ A) as [_ V]. pose proof (Spent1541.height _ _ _ _ C).
 apply IZR_le in Q,R,R1,R2,P.
 rewrite plus_IZR in Q. rewrite minus_IZR,mult_IZR in R.
 repeat first [rewrite plus_IZR in R1 | rewrite minus_IZR in R1 | rewrite mult_IZR in R1].
 repeat first [rewrite plus_IZR in R2 | rewrite minus_IZR in R2 | rewrite mult_IZR in R2].
 rewrite !plus_IZR,!mult_IZR in P. split;[lra|]. split;lra.
Qed.
Definition cycle s u := exists t, timed s u t.
Lemma climb s u : cycle s u -> real32 u<=real32 s+404.
Proof. intros [t H]. exact (proj1 (budget_ok s u t H)). Qed.
Definition two_limit := forall s t u a b, timed s t a -> timed t u b ->
 real32 s+560 < real32 u -> (a+b<=39)%Z.
Lemma two_ok : two_limit.
Proof.
 intros s t u a b A B H. pose proof (budget_ok _ _ _ A) as [_ [L _]].
 pose proof (budget_ok _ _ _ B) as [_ [R _]].
 assert (U:IZR (a+b)<IZR 40) by (rewrite plus_IZR;lra).
 apply lt_IZR in U. lia.
Qed.
Definition three_limit := forall s t u v a b c, timed s t a -> timed t u b -> timed u v c ->
 real32 s+560 < real32 v -> (a+b+c<=75)%Z.
Lemma three_ok : three_limit.
Proof.
 intros s t u v a b c A B C H. pose proof (budget_ok _ _ _ A) as [_ [_ L]].
 pose proof (budget_ok _ _ _ B) as [_ [_ R]]. pose proof (budget_ok _ _ _ C) as [_ [_ M]].
 assert (U:IZR (a+b+c)<IZR 76) by (rewrite !plus_IZR;lra).
 apply lt_IZR in U. lia.
Qed.
Inductive chain (s:float32) : nat -> float32 -> Prop :=
| begin : chain s O s
| extend : forall n t u, chain s n t -> cycle t u -> chain s (S n) u.
Definition climb_limit := forall s n u,
 chain s n u -> real32 u<=real32 s+404*IZR (Z.of_nat n).
Lemma climb_ok : climb_limit.
Proof.
 intros s n u C. induction C as [|n t u P Q H].
 - change (IZR (Z.of_nat O)) with 0;lra.
 - assert (V:real32 u<=real32 t+404) by (apply climb;assumption).
   rewrite Nat2Z.inj_succ,succ_IZR. lra.
Qed.
Definition checked_for d := ceiling d /\ road d /\ excluded d.
Definition boundary := climb_limit /\ budget /\ two_limit /\ three_limit /\
 checked_for EarlyGround.jp /\ checked_for EarlyGround.us.
Theorem checked : boundary.
Proof.
 split;[exact climb_ok|].
 split;[exact budget_ok|]. split;[exact two_ok|]. split;[exact three_ok|].
 destruct Late1541.checked as [_ [_ [_ [_ [J [U _]]]]]].
 destruct Edge1591.meshes as [A B]. destruct Plane32.checked as [P Q].
 pose proof (upper _ J) as C. pose proof (upper _ U) as D0.
 pose proof (road_ok _ A P) as H. pose proof (road_ok _ B Q) as K.
 exact (conj (conj C (conj H (no_return _ C H)))
             (conj D0 (conj K (no_return _ D0 K)))).
Qed.
End ResetChain.
Theorem reset_chain_checked : ResetChain.boundary.
Proof. exact ResetChain.checked. Qed.
