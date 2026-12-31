(** Returning to the exposed star by way of the lower rail and T11.
    Conditional statements about floor queries, flight and overlap.
    The recorded state at 6569 and the charged departure are inputs.
    These lemmas do not supply a change of action or execute the movie. *)
From Coq Require Import Bool ZArith Reals Lia Lra.
From Flocq Require Import Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate T11Floor EarlyGround
  Headroom RoadPoll RoryArch RailApproach NearFinish BoxStar PickupWindows.
Import PSSMesh.
Module ReturnT11.
Module A := RailApproach.
Module H := Headroom.
Module P := RoadPoll.
Local Open Scope Z_scope.
Definition px := word 3317158827.
Definition py := word 3313042592.
Definition pz := word 3305866689.
Definition rail_y := word 3312800740.
Definition recorded :=
 T11Floor.index px= -5882 /\ T11Floor.index pz= -2232 /\
 finite32 py /\ A.band (real32 py) (-2232) /\
 finite32 rail_y /\ (real32 rail_y <= -3925)%R.
Local Transparent Float32.of_bits.
Lemma sample : recorded.
Proof.
 split;[apply T11Floor.index_check;vm_compute;reflexivity|].
 split;[apply T11Floor.index_check;vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split.
 - assert (Y:real32 py=(-16319648/4096)%R) by reflexivity.
   unfold A.band. rewrite Y. lra.
 - split;[vm_compute;reflexivity|].
   assert (Y:real32 rail_y=(-16077796/4096)%R) by reflexivity.
   rewrite Y. lra.
Qed.

(** Bounds apply to the integer queries AFTER all wall corrections.
    Any tie for first place in the admitted static list is allowed. *)
Definition step x z u v := -9<=u-x<=9 /\ -94<=v-z<=94.
Definition top d x y z t := exists i, P.available d x y z i t /\
 forall j b, P.available d x y z j b -> P.priority b <= P.priority t.
Inductive path d : nat -> Z -> Z -> float32 -> Prop :=
| begin : path d O (T11Floor.index px) (T11Floor.index pz) py
| extend n x z y u v t : path d n x z y -> step x z u v ->
     top d u y v t -> path d (S n) u v (H.height t u v).

Definition bounds n x z y :=
 let k:=Z.of_nat n in
 -9*k<=x+5882<=9*k /\ -94*k<=z+2232<=94*k /\
 finite32 y /\ A.band (real32 y) z.
Definition grounded y t u v :=
 let h:=H.height t u v in
 finite32 h /\ A.band (real32 h) v /\ RoryArch.slippery t=true /\
 Float32.cmp Cgt y (Float32.add h (single_int 100))=false.
Lemma supported d (C:A.corridor d) n x z y u v :
 (n<4)%nat -> bounds n x z y -> step x z u v ->
 (exists i b, P.available d u y v i b) /\
 forall t, top d u y v t -> grounded y t u v.
Proof.
 intros K [X [Z0 [F Y]]] [L R].
 destruct (C u v z y ltac:(unfold A.region; lia) ltac:(lia)
   F ltac:(unfold A.band in Y; lra)) as (i&b&Q&B).
 split;[now exists i,b|].
 intros t [j [J U]]. exact (B j t J (U i b Q)).
Qed.
Lemma enclosure d (C:A.corridor d) n x z y : path d n x z y ->
 (n<=4)%nat -> bounds n x z y.
Proof.
 intro T. induction T as [|n x z y u v t T IH D W]; intro K.
 - destruct sample as [X [Z0 [F [Y _]]]]. rewrite X,Z0.
   split;[lia|]. split;[lia|]. now split.
 - specialize (IH ltac:(lia)).
   destruct (proj2 (supported d C n x z y u v ltac:(lia) IH D) t W)
     as [F [Y _]].
   destruct IH as [X [Z0 _]]. destruct D.
   split;[lia|]. split;[lia|]. now split.
Qed.
Definition no_drop d := forall n x z y u v, path d n x z y ->
 (n<4)%nat -> step x z u v ->
 (exists i b, P.available d u y v i b) /\
 forall t, top d u y v t -> grounded y t u v.
Lemma road d : A.corridor d -> no_drop d.
Proof.
 intros C n x z y u v T K D.
 exact (supported d C n x z y u v K (enclosure d C n x z y T ltac:(lia)) D).
Qed.

(** Drop the old road inequality once we reach the elevated rail.
    A level release gets at most fourteen full moves for a direct pickup,
    sixteen for an ordinary fresh pound. Positions are post-movement.
    The height slack covers two units of error, with no new lift. *)
Lemma fell n : 15<=n -> NearFinish.rise 0 n<= -420 /\
 (17<=n -> NearFinish.rise 0 n<= -544).
Proof.
 intro K. unfold NearFinish.rise. change ((0+78)/4) with 19.
 destruct (Z_le_dec n 19).
 - rewrite Z.min_l by lia.
   assert (0<=(n-15)*(n+14)) by nia.
   split;[nia|]. intro J. assert (0<=(n-17)*(n+16)) by nia. nia.
 - rewrite Z.min_r by lia. lia.
Qed.
Local Open Scope R_scope.
Definition shortfall := forall (n:Z) x y z, (0<=n)%Z ->
 y<=real32 rail_y+2+IZR (NearFinish.rise 0 n) ->
 BoxStar.radius_test x z ->
 (-4325<=y -> (n<=14)%Z /\ 1713<z-(-1828)-412*IZR n) /\
 (-4435<=y -> (n<=16)%Z /\ 889<z-(-1828)-412*IZR n).
Lemma direct : shortfall.
Proof.
 intros n x y z N Y T.
 destruct sample as (_&_&_&_&_&K).
 destruct (BoxStar.outer_ok _ _ T) as [_ [D _]].
 split;intro B.
 - assert (P:(n<=14)%Z).
   { destruct (Z_le_dec n 14);[assumption|].
     pose proof (IZR_le _ _ (proj1 (fell n ltac:(lia)))). lra. }
   split;[assumption|]. apply IZR_le in P. lra.
 - assert (P:(n<=16)%Z).
   { destruct (Z_le_dec n 16);[assumption|].
     pose proof (IZR_le _ _ (proj2 (fell n ltac:(lia)) ltac:(lia))). lra. }
   split;[assumption|]. apply IZR_le in P. lra.
Qed.

(** The waiting-star rectangle covers the near edge of the intact-box
    T11 trace as well as the six new approaches after the rollout. *)
Definition window x y z :=
 -6487<=x<= -6283 /\ -4325<=y<= -4115 /\ 5713<=z<=5827.
Lemma touch x y z : window x y z -> PickupWindows.contact x y z.
Proof.
 intros [X [Y Z0]]. split;[|unfold BoxStar.star_y;lra].
 unfold BoxStar.radius_test. apply BoxStar.inside.
 pose proof (BoxStar.square_max (x+6385) 102 ltac:(lia) ltac:(lra)).
 pose proof (BoxStar.square_max (z-5770) 57 ltac:(lia) ltac:(lra)). lra.
Qed.
Definition boundary := recorded /\ A.handlers=true /\
 no_drop EarlyGround.jp /\ no_drop EarlyGround.us /\
 shortfall /\ (forall x y z, window x y z -> PickupWindows.contact x y z).
Lemma checked : boundary.
Proof.
 destruct A.checked as (_&_&_&G&_&_&J&U&_).
 exact (conj sample (conj G (conj (road _ J) (conj (road _ U) (conj direct touch))))).
Qed.
End ReturnT11.
Theorem return_t11_checked : ReturnT11.boundary.
Proof. exact ReturnT11.checked. Qed.
