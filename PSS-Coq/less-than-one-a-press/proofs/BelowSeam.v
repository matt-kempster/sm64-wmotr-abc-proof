(** The pre-turn road face cannot improve the controller-recorded peak.
    Bound every integer floor cell on the triangle, and check only the
    remaining five nearest the level edge with the binary32 comparison. *)
From Coq Require Import ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow SkipGround StaticGap Plane32 Headroom RoadPoll RailApproach ClimbRoute.
Import PSSMesh.
Module BelowSeam.
Local Open Scope Z_scope.

Definition edge x z := 101*(z+2610)-19*(x+5822).
Lemma extent x z : PSSWindow.passes x z RailApproach.c ->
 -5923<=x<= -5822 /\ -2629<=z<= -1778 /\ 0<=edge x z.
Proof. unfold PSSWindow.passes,PSSWindow.det,RailApproach.c,edge. lia. Qed.

Lemma last_cells x z : PSSWindow.passes x z RailApproach.c -> edge x z<=3 ->
 (x= -5923 /\ z= -2629) \/ (x= -5822 /\ z= -2610) \/
 (x= -5838 /\ z= -2613) \/ (x= -5854 /\ z= -2616) \/
 (x= -5870 /\ z= -2619).
Proof.
 intros T K. destruct (extent _ _ T) as [X [_ L]].
 set (u:=16*(z+2610)-3*(x+5822)).
 assert (J:101*u=x+5822+16*edge x z) by (unfold u,edge;ring).
 assert (U:u= -1 \/ u=0) by lia.
 assert (B:edge x z=0 \/ edge x z=1 \/ edge x z=2 \/ edge x z=3) by lia.
 clear T. destruct U;destruct B as [B|[B|[B|B]]];unfold edge in *;lia.
Qed.
Lemma compare_cells x z : PSSWindow.passes x z RailApproach.c -> edge x z<=3 ->
 Float32.cmp Cgt (Headroom.height RailApproach.c x z) ClimbRoute.crest=false.
Proof.
 intros T K. destruct (last_cells _ _ T K) as
 [[A B]|[[A B]|[[A B]|[[A B]|[A B]]]]];subst x z;vm_compute;reflexivity.
Qed.

Local Open Scope R_scope.
Local Transparent Float32.of_bits.
Lemma height x z : PSSWindow.passes x z RailApproach.c ->
 real32 (Headroom.height RailApproach.c x z)<=real32 ClimbRoute.crest.
Proof.
 intro T. destruct (extent _ _ T) as [X [Z0 _]].
 destruct (RoadPoll.heights _ _ _ _ _ (proj1 Plane32.checked)
    (proj2 (proj2 (proj1 RailApproach.maps))) T ltac:(lia) ltac:(lia))
   as (q&Q&_&F&_).
 destruct (Z_le_dec (edge x z) 3) as [K|K].
 - pose proof (compare_cells _ _ T K) as C.
   assert (V:finite32 ClimbRoute.crest) by (vm_compute;reflexivity).
   destruct (Rle_dec (real32 (Headroom.height RailApproach.c x z))
     (real32 ClimbRoute.crest)) as [R|R];[exact R|].
   pose proof (Headroom.gt _ _ F V ltac:(lra)) as G. congruence.
 - assert (Err: -1/125<=real32 (Headroom.height RailApproach.c x z)-q<=1/125).
   { apply RailApproach.fine;try exact RailApproach.large_y;try exact Q;try lia.
     apply Plane32.sound. vm_compute;reflexivity. }
   destruct (SkipGround.project _ _ _ _ Q) as [_ [_ [_ L]]].
   specialize (L (-1767)%Z 9393%Z 84469%Z).
   change (-347120585<= -1767*IZR x+9393*IZR z+84469*q<= -347120585) in L.
   assert (P:(4<=edge x z)%Z) by lia.
   apply IZR_le in P. unfold edge in P. rewrite minus_IZR,!mult_IZR,!plus_IZR in P.
   assert (R:real32 ClimbRoute.crest= -16142319/4096) by reflexivity.
   lra.
Qed.
Definition bound d := forall i t x z,
 StaticGap.is_face StaticGap.upward d i t -> (683+i=1409)%Z ->
 PSSWindow.passes x z t -> real32 (Headroom.height t x z)<=real32 ClimbRoute.crest.
Lemma prove d : RailApproach.faces d -> bound d.
Proof.
 intros [_ [_ [_ [C _]]]] i t x z [_ [A _]] E T.
 assert (i=726)%Z by lia. subst i.
 rewrite C in A. inversion A;subst t. exact (height _ _ T).
Qed.
Definition boundary := bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof. exact (conj (prove _ (proj1 RailApproach.maps)) (prove _ (proj2 RailApproach.maps))). Qed.
End BelowSeam.
Theorem below_seam_checked : BelowSeam.boundary.
Proof. exact BelowSeam.checked. Qed.
