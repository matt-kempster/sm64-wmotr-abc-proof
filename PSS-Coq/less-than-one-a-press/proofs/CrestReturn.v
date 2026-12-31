(** Two observed peak states, any normalized steering for ten ordinary
    slide updates. Conditional on no intervening impulse or transition.
    The calculation checks the predicted integer floor cells and the
    separation from the two relevant railing planes. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround FrontData ChargeLimit
 Plane32 RoadPoll SkipGround FloorWindow Headroom RailApproach BendWest ClimbBarrier ClimbRoute CrestMotion.
Import PSSMesh CrestMotion ClimbRoute.
Module CrestReturn.
Local Open Scope Z_scope.

Definition floor (first:bool) := if first then BendWest.t1412 else RailApproach.c.
Definition values (first:bool) :=
 if first then (word 3196942491,word 1069205018)
 else (word 3193320837,word 1066231540).
Definition data d arc dirs :=
 (forall k:bool, face d (if k then 1412 else 1409)=Some (floor k) /\
  ClimbBarrier.push arc dirs (floor k)=Some (values k)) /\
 Headroom.height BendWest.t1412 (-5875) (-2620)=crest.
Definition same (s:option (float32*float32)) (v:float32*float32) :=
 match s with Some (a,b) =>
 FrontData.same a (fst v) && FrontData.same b (snd v) | None => false end.
Lemma same_ok s v : same s v=true -> s=Some v.
Proof.
 destruct s as [[a b]|];[|discriminate]. destruct v as [p q].
 unfold same. rewrite andb_true_iff. cbn [fst snd]. intros [A B].
 rewrite (ChargeLimit.bits_eq _ _ A),(ChargeLimit.bits_eq _ _ B). reflexivity.
Qed.
Lemma maps : data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 data EarlyGround.us ClimbBarrier.au ClimbBarrier.du.
Proof.
 split;unfold data;split.
 - intros [];split;[vm_compute;reflexivity|apply same_ok;vm_compute;reflexivity
                    |vm_compute;reflexivity|apply same_ok;vm_compute;reflexivity].
 - apply ChargeLimit.bits_eq. vm_compute. reflexivity.
 - intros [];split;[vm_compute;reflexivity|apply same_ok;vm_compute;reflexivity
                    |vm_compute;reflexivity|apply same_ok;vm_compute;reflexivity].
 - apply ChargeLimit.bits_eq. vm_compute. reflexivity.
Qed.
Local Transparent Float32.of_bits.
Local Open Scope R_scope.
Lemma forces k : slopes k (real32 (fst (values k))) (real32 (snd (values k))).
Proof.
 destruct k.
 - change (slopes true (-9271451/33554432) (12240410/8388608)).
   unfold slopes,has. cbn [fst snd]. repeat split;lra.
 - change (slopes false (-14038405/67108864) (9266932/8388608)).
   unfold slopes,has. cbn [fst snd]. repeat split;lra.
Qed.
Definition begin (belly:bool) := at_road
 (real32 (word 3317145315)) (real32 crest)
 (real32 (if belly then word 3307455114 else word 3307455112))
 (real32 (word 3215569661)) (real32 (word 3206219801)).
Lemma starts b : inside initial (x (begin b)) (z (begin b)) (vx (begin b)) (vz (begin b)).
Proof.
 destruct b.
 - change (inside initial (-12033763/2048) (-10732170/4096)
          (-11121405/8388608) (-10160153/16777216)).
   unfold initial,inside,has;cbn [fst snd]. repeat split;lra.
 - change (inside initial (-12033763/2048) (-10732168/4096)
          (-11121405/8388608) (-10160153/16777216)).
   unfold initial,inside,has;cbn [fst snd]. repeat split;lra.
Qed.
Definition poll k a b :=
 let '(gx,gz):=values k in
 slide a (real32 gx) (real32 gz) (vx b) (vz b) /\
 moved (x a) (vx b) (x b) /\ moved (z a) (vz b) (z b).
Inductive run : nat -> sample -> Prop :=
 | ready b : run O (begin b)
 | more n a b : run n a -> poll (Nat.eqb n 0) a b -> run (S n) b.
Lemma enclose n a : run n a -> inside (boxes n) (x a) (z a) (vx a) (vz a).
Proof.
 intro H0. induction H0 as [b|n a b H0 IH P].
 - exact (starts b).
 - pose proof (forces (Nat.eqb n 0)) as L0.
   change (inside (CrestMotion.next (Nat.eqb n 0) (boxes n)) (x b) (z b) (vx b) (vz b)).
   destruct (Nat.eqb n 0); unfold poll in P;
   destruct P as [V [X Z0]]; destruct (controls _ _ _ _ _ V) as (t&r&f&Q);
   exact (bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IH L0 Q X Z0).
Qed.

(** The height field of the auxiliary proposals is intentionally ignored.
    Compute the output height from the real triangle at the truncated cell. *)
Definition cell a i j :=
 IZR i-1<x a<=IZR i /\ IZR j-1<z a<=IZR j.
Definition check n a i j :=
 let Y:=real32 (Headroom.height RailApproach.c i j) in
 PSSWindow.passes i j RailApproach.c /\
 -3950<Y<real32 crest /\ 731/1000<=vz a /\
 ((n=10)%nat -> Y<= -394577/100 /\ 675/100<=vz a /\
                      z a-(-10732168/4096)>40).
(** Include the nine rows just north of the earlier approach rectangle. *)
Lemma plane i j : (-5912<=i<= -5877 /\ -2619<=j<= -2553)%Z ->
 PSSWindow.passes i j RailApproach.c ->
 exists q, -1767*IZR i+9393*IZR j+84469*q= -347120585 /\
 -1/125<=real32 (Headroom.height RailApproach.c i j)-q<=1/125.
Proof.
 intros C P.
 destruct (RoadPoll.heights _ _ _ _ _ (proj1 Plane32.checked)
    (proj2 (proj2 (proj1 RailApproach.maps))) P ltac:(lia) ltac:(lia)) as (q&Q&_).
 exists q. split.
 - destruct (SkipGround.project _ _ _ _ Q) as [_ [_ [_ F]]].
   specialize (F (-1767)%Z 9393%Z 84469%Z).
   change (-347120585<= -1767*IZR i+9393*IZR j+84469*q<= -347120585) in F. lra.
 - apply RailApproach.fine;try exact RailApproach.large_y;try exact Q;try lia.
   apply Plane32.sound. vm_compute. reflexivity.
Qed.
Lemma drop n a i j : run n a -> (1<=n<=10)%nat -> cell a i j -> check n a i j.
Proof.
 intros R K [X Z0]. pose proof (enclose _ _ R) as A.
 destruct (positions _ _ _ _ _ K A) as [U [V [W H]]].
 assert (C:(-5912<=i<= -5877 /\ -2619<=j<= -2553)%Z).
 { assert (D:forall l r:Z, IZR l-1<IZR r -> (l<=r)%Z).
   { intros l r B. destruct (Z_le_dec l r);[assumption|].
     assert (F:(r+1<=l)%Z) by lia. apply IZR_le in F. rewrite plus_IZR in F. lra. }
   split;split;apply D;lra. }
 assert (P:PSSWindow.passes i j RailApproach.c)
   by (unfold PSSWindow.passes,PSSWindow.det,RailApproach.c;lia).
 destruct (plane i j C P)
   as [q [B Q]].
 destruct C as [[C1 C2] [C3 C4]]. apply IZR_le in C1,C2,C3,C4.
 assert (E0:real32 crest= -16142319/4096) by reflexivity.
 unfold check. split;[exact P|]. split;[lra|]. split;[lra|].
 intro N. subst n.
 destruct (ten _ _ _ _ A) as [L1 [L2 L3]].
 assert (J:(i<= -5886 /\ -2579<=j)%Z).
 { split;destruct (Z_le_dec i (-5886));destruct (Z_le_dec (-2579) j);try lia.
   all:try (assert (F:(-5885<=i)%Z) by lia;apply IZR_le in F;lra).
   all:assert (F:(j<= -2580)%Z) by lia;apply IZR_le in F;lra. }
 destruct J as [J1 J2]. apply IZR_le in J1,J2. repeat split;lra.
Qed.

(** Plane clearance in the full rectangle, including quarter positions
    between the endpoints. 1066/67 project along -Z only to Z=-2610.
    The divisors 833 and 580 are upper bounds on the edge lengths. *)
Definition clear X Z0 :=
 52*833<= -832*X-23*Z0-4903934 /\
 (Z0<= -2610 -> 52*580<= -563*X-137*Z0-3635356).
Lemma room n a : run n a -> (n<=10)%nat ->
 x a<= -587586/100 /\ z a<= -2553.
Proof.
 intros H K. destruct n.
 - pose proof (enclose _ _ H) as P0. change (inside initial (x a) (z a) (vx a) (vz a)) in P0.
   unfold initial,inside,has in P0. cbn [fst snd] in P0. split;lra.
 - pose proof (positions (S n) _ _ _ _ ltac:(lia) (enclose _ _ H)). split;lra.
Qed.
Definition space := forall i j a b X Z0, run i a -> run j b ->
 (i<=10)%nat -> (j<=10)%nat ->
 (X<=x a \/ X<=x b) -> (Z0<=z a \/ Z0<=z b) -> clear X Z0.
Lemma clearance : space.
Proof.
 intros i j a b X Z0 I J K L U V.
 pose proof (room _ _ I K). pose proof (room _ _ J L).
 unfold clear. split;intros;lra.
Qed.
Definition boundary :=
 data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 data EarlyGround.us ClimbBarrier.au ClimbBarrier.du /\
 space /\ (forall n a i j, run n a -> (1<=n<=10)%nat ->
 cell a i j -> check n a i j).
Theorem checked : boundary.
Proof. exact (conj (proj1 maps) (conj (proj2 maps) (conj clearance drop))). Qed.
End CrestReturn.
Theorem crest_return_checked : CrestReturn.boundary.
Proof. exact CrestReturn.checked. Qed.
