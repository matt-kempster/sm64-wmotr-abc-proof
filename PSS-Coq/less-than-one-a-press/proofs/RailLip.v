(** Necessary tests for the ordinary one-bounce approach from 1033.
    Separate the generated floor geometry and game acceleration from
    the external calculation of the minimum penalty across heading paths. *)
From Coq Require Import List Reals ZArith Lia Lra.
From PSS.Proofs Require Import Mesh RailGate EarlyGround RoryApproach
 BoxStar RailAll RailTurn T11Facing RorySteering Drift.
Import ListNotations PSSMesh.
Module RailLip.
Module A := RoryApproach.
Module E := EarlyGround.
Module K := RorySteering.
Local Open Scope R_scope.

Definition f1410 : triangle :=
 ((-5845,-4034,-1778),(-6460,-4034,-1778),(-5845,-4490,3047))%Z.
Definition f1417 : triangle :=
 ((-6460,-4034,-1778),(-6869,-4034,-1778),(-5845,-4490,3047))%Z.
Definition faces d := face d 1410=Some f1410 /\ face d 1417=Some f1417 /\
 face d 1585=Some A.floor1585.

Definition plane d := forall i t x y z, In i [1410%Z;1417%Z;1585%Z] ->
 face d i = Some t -> E.projected t x y z ->
 -6869<=x<= -5845 /\ -4490<=y<= -4034 /\
 4825*(y+4490)=456*(3047-z).
Lemma plane_ok d : faces d -> plane d.
Proof.
 intros (L&M&N) i t x y z I F (a&b&c&P&Q&R0&S&X&Y&Z0).
 destruct I as [<-|[<-|[<-|[]]]].
 - rewrite L in F. inversion F;subst t.
   change (a*(-5845)+b*(-6460)+c*(-5845)=x) in X.
   change (a*(-4034)+b*(-4034)+c*(-4490)=y) in Y.
   change (a*(-1778)+b*(-1778)+c*3047=z) in Z0. repeat split;lra.
 - rewrite M in F. inversion F;subst t.
   change (a*(-6460)+b*(-6869)+c*(-5845)=x) in X.
   change (a*(-4034)+b*(-4034)+c*(-4490)=y) in Y.
   change (a*(-1778)+b*(-1778)+c*3047=z) in Z0. repeat split;lra.
 - rewrite N in F. inversion F;subst t.
   change (a*(-6869)+b*(-6869)+c*(-5845)=x) in X.
   change (a*(-4034)+b*(-4490)+c*(-4490)=y) in Y.
   change (a*(-1778)+b*3047+c*3047=z) in Z0. repeat split;lra.
Qed.

(** p counts airborne quarters up to and including the bounce. Once
    vertical speed reaches -75 the drop is 75*p/4-741. e is the allowed
    snap above the downward step, including floor calculation errors.
    n counts updates from the bounce to the Z input. *)
Definition windows d := forall i t x y z X Y Z0 h e (p n:Z),
 In i [1410%Z;1417%Z;1585%Z] -> face d i=Some t -> E.projected t x y z ->
 -2406<=h<= -2385 -> 0<=e<=80 ->
 -1/2<=y-(h+741-75*IZR p/4)<=e ->
 (0<=n<=29)%Z -> -1/2<=Y-(y+A.rise (IZR n))<=1/2 ->
 BoxStar.ready X Y Z0 ->
 (127<=p<=156)%Z /\ (0<=n<=26)%Z /\
 -6869<=x<= -5845 /\ -4490<=y<= -4034 /\
 4825*(y+4490)=456*(3047-z) /\
 -4424-1/2-A.rise (IZR n)<=y< -4370+1/2-A.rise (IZR n) /\
 -6502<X< -6268 /\ 5653<Z0<5887.
Lemma windows_ok d : plane d -> windows d.
Proof.
 intros H i t x y z X Y Z0 h e p n I F P G D B N V R.
 destruct (H _ _ _ _ _ I F P) as (A0&A1&A2).
 apply BoxStar.exact_target in R. destruct R as [M U].
 apply BoxStar.outer_ok in M. unfold BoxStar.low in U.
 split.
 - destruct (Z_lt_ge_dec p 127) as [J|J].
   + assert (C:(p<=126)%Z) by lia. apply IZR_le in C. exfalso. lra.
   + destruct (Z_le_gt_dec p 156) as [J0|J0];[lia|].
     assert (C:(157<=p)%Z) by lia. apply IZR_le in C. exfalso. lra.
 - split.
   + destruct (Z_le_gt_dec n 26) as [J|J];[lia|].
     assert (C:(27<=n)%Z) by lia. apply IZR_le in C.
     unfold A.rise in V. exfalso. nra.
   + split; [exact A0|]. split; [exact A1|]. split; [exact A2|].
     split; [lra|exact M].
Qed.

(** A necessary cost for each turn between two heading bins. The
    calculator can round k down and the integer allowance h up. *)
Definition tick table := forall a v b w k h,
 K.tick table a v b w -> (k<=Z.abs (b-a))%Z ->
 RailAll.enough 1 k h ->
 real32 w<=real32 v+4/25-(1507-IZR h)/1000.
Lemma tick_ok table : K.tables table -> Drift.almost table -> tick table.
Proof.
 intros T C a v b w k h P D H.
 assert (L:RailTurn.leg table a v 1 b w)
   by (exact (RailTurn.air table a v 0 a v b w (RailTurn.initial table a v) P)).
 pose proof (RailAll.charge table T C _ _ _ _ _ L _ _ _ RailAll.empty) as Q.
 rewrite !Z.add_0_l in Q.
 pose proof (proj2 (RailAll.upper _ _ _ _ Q D) h H). lra.
Qed.

(** Each step moves along the selected projection with coefficient c.
    r bounds c and is nonnegative. q is any lower speed on this step,
    g is the minimum lost acceleration, and side allows freefall drift.
    Partial quarters are included in the projection coefficients.
    Position corrections are accounted for separately at the endpoint. *)
Record step := mk {r:R; c:R; q:R; g:R; side:R}.
Fixpoint weight (l:list step) : R :=
 match l with []=>0 | a::t=>r a+weight t end.
Fixpoint allowance (l:list step) (v:R) : R :=
 match l with []=>0 | a::t=>r a*(v+4/25)+allowance t (v+4/25) end.
Fixpoint penalty (l:list step) : R :=
 match l with []=>0
 | a::t=>g a*weight l+q a*(r a-c a)-side a+penalty t end.
Inductive flight : list step -> R -> R -> Prop :=
| nil_flight : forall v, flight [] v 0
| move : forall a t v w d u, 0<=r a -> c a<=r a ->
    q a<=w -> w<=v+4/25-g a -> d<=w*c a+side a ->
    flight t w u -> flight (a::t) v (d+u).

Lemma shift l x y : allowance l x-allowance l y=weight l*(x-y).
Proof.
 revert x y. induction l as [|a t IH];intros x y;simpl;[lra|].
 specialize (IH (x+4/25) (y+4/25)). nra.
Qed.
Lemma travel l v d : flight l v d ->
 0<=weight l /\ d<=allowance l v-penalty l.
Proof.
 intro H. induction H as [v|a t v w d u R0 C Q V U F [I J]];simpl;[lra|].
 pose proof (shift t (v+4/25) w).
 assert (H1:0<=(w-q a)*(r a-c a)) by nra.
 assert (H2:0<=(v+4/25-g a-w)*(r a+weight t))
   by (apply Rmult_le_pos;lra). split;[lra|nra].
Qed.
(** cap is a proposed ceiling on arrival speed. The computed lower
    bound on penalties must beat the slack including any corrections. *)
Definition exclusion := forall l s v cap gain measured walls need,
 flight l v measured -> v<=s+gain ->
 need<=measured+walls -> allowance l (cap+gain)-penalty l+walls<need -> cap<s.
Lemma exclude : exclusion.
Proof.
 intros l s v cap gain measured walls need F V B0 H.
 destruct (travel _ _ _ F) as [W B]. pose proof (shift l v (cap+gain)).
 apply Rnot_le_lt. intro L.
 assert (A:weight l*(v-(cap+gain))<=0) by nra. lra.
Qed.
Definition boundary := windows E.jp /\ windows E.us /\
 tick T11Facing.jp /\ tick T11Facing.us /\ exclusion.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U].
 split;[apply windows_ok,plane_ok;unfold faces;repeat split;vm_compute;reflexivity|].
 split;[apply windows_ok,plane_ok;unfold faces;repeat split;vm_compute;reflexivity|].
 split;[exact (tick_ok _ (proj1 J) (Drift.almost_ok _ Drift.jp_circle))|].
 split;[exact (tick_ok _ (proj1 U) (Drift.almost_ok _ Drift.us_circle))|].
 exact exclude.
Qed.
End RailLip.
Theorem rail_lip_checked : RailLip.boundary.
Proof. exact RailLip.checked. Qed.
