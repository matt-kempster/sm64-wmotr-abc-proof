(** The sample 3614 merge at the mouth. Isolate an upper query from
    the lower query and from other simultaneous wall pushes. The X
    below is the input to the upper query, after any lower correction. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh FloorWindow Source RailGate GroundSource
 GroundSpeed FrontData T11Ground T11Pair T11Post T11Facing T11Floor
 Return1191 EarlyGround.
Import ListNotations.
Module Wall758.
Module G := T11Ground.
Module P := T11Pair.
Module F := T11Floor.
Local Open Scope Z_scope.

Definition wall : PSSMesh.triangle :=
 ((-5845,-4587,4067),(-5845,-3563,4067),(-5845,-3010,-1778)).
Definition low : PSSMesh.triangle :=
 ((-5845,-4587,4067),(-6869,-4509,3251),(-6869,-4587,4067)).
Definition high : PSSMesh.triangle :=
 ((-5845,-4587,4067),(-5845,-4509,3251),(-6869,-4509,3251)).
Definition grade := word 1065277090.
Definition slope := word 1036181597.
Definition oo := word 1166186892.
Definition road t :=
 let '(x,y,z) := PSSMesh.normal t in
 let f := FrontData.fac t in
 let a := FrontData.mul_i f x in let b := FrontData.mul_i f y in
 let c := FrontData.mul_i f z in
 FrontData.same a (single_int 0) && FrontData.same b grade &&
 FrontData.same c slope &&
 FrontData.same (Float32.neg (Float32.add
  (Float32.add (FrontData.mul_i a (-5845)) (FrontData.mul_i b (-4587)))
  (FrontData.mul_i c 4067))) oo.
Definition data d :=
 PSSMesh.face d 758 = Some wall /\ PSSMesh.face d 778 = Some low /\
 PSSMesh.face d 782 = Some high /\
 FrontData.coefficients d 758 (single_int (-1)) (single_int 0) (single_int (-5845)) = true.
Definition geometry := data EarlyGround.jp /\ data EarlyGround.us /\
 road low = true /\ road high = true /\
 G.US.code = true /\ G.JP.code = true /\
 P.USC.checked_code = true /\ P.JPC.checked_code = true.
Lemma geometry_ok : geometry. Proof. vm_compute; repeat split; reflexivity. Qed.

(** For a finite point the zero Y and Z terms contribute zero to
    the real value. The distance on this axis is -x - 5845. *)
Definition distance x := Float32.add (Float32.neg x) (single_int (-5845)).
Definition after x := Return1191.corrected x (single_int (-1)) (distance x).
Definition afterZ x z := Return1191.corrected z (single_int 0) (distance x).
Local Open Scope R_scope.
Definition room x := finite32 x /\ -6000 <= real32 x <= -5700.
Definition band x := -5895 <= real32 x <= -5795.

Lemma plane x : room x -> finite32 (distance x) /\
 real32 (distance x) = rn (-real32 x - 5845) /\
 -real32 x - 5845 - /65536 <= real32 (distance x) <= -real32 x - 5845 + /65536.
Proof.
 intros [A B]. destruct (exact_int (-5845) ltac:(lia)) as [E F0].
 destruct (G.plus13 _ _ (neg_finite _ A) F0 ltac:(rewrite neg_value,E; lra)) as [J [K _]].
 rewrite neg_value,E in K. unfold distance. split; [exact J|].
 split; [exact K|]. rewrite K. apply G.round8; lra.
Qed.

Lemma radius x : room x -> (F.in_radius (distance x) = true <-> band x).
Proof.
 intro M. destruct (plane x M) as [D [Q B]].
 destruct M as [A C].
 destruct (exact_int (-50) ltac:(lia)) as [L FL].
 destruct (exact_int 50 ltac:(lia)) as [H FH].
 unfold band. split.
 - unfold F.in_radius. rewrite negb_true_iff, orb_false_iff.
   intros [J K]. apply (T11Facing.no_lt _ _ D FL) in J.
   apply (T11Facing.no_lt _ _ FH D) in K.
   destruct (exact_int (-5895) ltac:(lia)) as [R S].
   destruct (exact_int (-5795) ltac:(lia)) as [T U].
   split; apply Rnot_lt_le; intro V.
   + assert (V1 : real32 (single_int 5895) < real32 (Float32.neg x)).
     { rewrite neg_value,(proj1 (exact_int 5895 ltac:(lia))). lra. }
     pose proof (PSSGround.successor _ _ (proj2 (exact_int 5895 ltac:(lia)))
       ltac:(vm_compute;reflexivity) V1) as W.
     change (12072961 / 2048 <= real32 (Float32.neg x)) in W.
     rewrite neg_value in W. lra.
   + assert (V1 : real32 (single_int (-5795)) < real32 x) by lra.
     pose proof (PSSGround.successor _ _ U ltac:(vm_compute;reflexivity) V1) as W.
     change (-11868159 / 2048 <= real32 x) in W. lra.
 - intro X. apply F.band50; [exact D|]. rewrite Q.
   split.
   + rewrite <- L, <- (rn_repr (single_int (-50))). apply rn_le. lra.
   + rewrite <- H, <- (rn_repr (single_int 50)). apply rn_le. lra.
Qed.

(** A final addition within 1/32768 of -5895 rounds to -5895.
    Use binary32 endpoints directly so the center is bit-exact. *)
Lemma centered r : -5895 - /32768 <= r <= -5895 + /32768 -> rn r = -5895.
Proof.
 intros B. destruct (exact_int (-5895) ltac:(lia)) as [C D].
 assert (E: real32 (word 939524096) = /32768) by (vm_compute; lra).
 assert (F0: real32 (word 3087007744) = - /32768) by (vm_compute; lra).
 destruct (G.plus13 _ (word 939524096) D ltac:(vm_compute;reflexivity)
   ltac:(rewrite E; lra)) as [_ [H _]].
 destruct (G.plus13 _ (word 3087007744) D ltac:(vm_compute;reflexivity)
   ltac:(rewrite F0; lra)) as [_ [L _]].
 change (real32 (single_int (-5895)) = rn (real32 (single_int (-5895)) + real32 (word 939524096))) in H.
 change (real32 (single_int (-5895)) = rn (real32 (single_int (-5895)) + real32 (word 3087007744))) in L.
 rewrite C,E in H. rewrite C,F0 in L.
 apply Rle_antisym.
 - rewrite H. apply rn_le. lra.
 - rewrite L. apply rn_le. lra.
Qed.
Lemma collapse x z : room x -> band x -> finite32 z -> 3000 <= real32 z <= 5000 ->
 after x = single_int (-5895) /\ afterZ x z = z.
Proof.
 intros M B Z0 Y. destruct (plane x M) as [D [_ V]].
 destruct (T11Post.radius_value _ D ltac:(unfold band in B; lra)) as [R [K L]].
 pose proof (G.round8 (50-real32 (distance x)) ltac:(unfold band in B; lra)) as J.
 rewrite <- K in J.
 destruct (exact_int (-1) ltac:(lia)) as [A F1].
 destruct (exact_int 0 ltac:(lia)) as [C F2].
 destruct (exact_int (-5895) ltac:(lia)) as [E F3].
 destruct (G.mul13 _ _ F1 R ltac:(rewrite A; unfold band in B; lra)) as [F4 [U _]].
 rewrite A in U.
 replace (-1 * real32 (Float32.sub (single_int 50) (distance x))) with
   (real32 (Float32.neg (Float32.sub (single_int 50) (distance x)))) in U
    by (rewrite neg_value; lra).
 rewrite rn_repr,neg_value in U.
 destruct (G.mul13 _ _ F2 R ltac:(rewrite C; lra)) as [F5 [W _]].
 rewrite C,Rmult_0_l in W. replace (rn 0) with 0 in W by
   (rewrite <- C; symmetry; apply rn_repr).
 destruct M as [X _]. unfold band in B.
 destruct (G.plus13 _ _ X F4 ltac:(lra)) as [F6 [P0 _]].
 destruct (G.plus13 _ _ Z0 F5 ltac:(lra)) as [F7 [P1 _]].
 rewrite centered in P0 by lra. rewrite W,Rplus_0_r,rn_repr in P1.
 unfold after, afterZ, Return1191.corrected.
 split.
 - apply F.same_real; [exact F6|exact F3|lra|lra].
 - apply F.same_real; [exact F7|exact Z0|lra|exact P1].
Qed.

Local Open Scope Z_scope.
Definition projection z h :=
 let u := Float32.neg z in let y := Float32.add h (single_int 60) in
 P.band y (-4587) (-3010) &&
 P.edge false u y (-4067) (-4587) (-4067) (-3563) &&
 P.edge false u y (-4067) (-3563) 1778 (-3010) &&
 P.edge false u y 1778 (-3010) (-4067) (-4587).
Definition upper x z h := F.in_radius (distance x) && projection z h.
Definition out x z h := if upper x z h then (after x,afterZ x z) else (x,z).
Definition flat := single_int (-4587).
Definition z0 := word 1166296544.
Definition v := word 3283688204.
Definition advance g z :=
 Float32.add z (Float32.mul g (Float32.div v (single_int 4))).
Definition z1 := advance (single_int 1) z0.
Definition z2 := advance (single_int 1) z1.
Definition z3 := advance grade z2.
Definition z4 := advance grade z3.
Definition height z := Float32.div (Float32.neg (Float32.add
 (Float32.add (Float32.mul (single_int (-5895)) (single_int 0))
              (FrontData.mul_i slope z)) oo)) grade.
Definition h2 := height 4047.
Definition h3 := height 3955.
Definition h4 := height 3863.
Definition center := single_int (-5895).
Definition lower24 x := if P.band (distance x) (-24) 24
 then Float32.add x (Float32.mul (single_int (-1)) (Float32.sub (single_int 24) (distance x)))
 else x.

(** Compare the two actual input X values in the calculator, conditional
    on the lower triangle being in the collision list. Z on its own is
    enough to carry a different approach through an isolated push. *)
Definition first := word 3317089587.
Definition second := word 3316983242.
Definition merged x z h :=
 let '(p,q) := out x z h in FrontData.same p center && FrontData.same q z.
Definition sample :=
 (FrontData.same z1 (word 1166106996) && FrontData.same z2 (word 1165818384) &&
  FrontData.same z3 (word 1165441008) && FrontData.same z4 (word 1165063632) &&
  FrontData.same h2 (word 3314501813) && FrontData.same h3 (word 3314483802) &&
  FrontData.same h4 (word 3314465793) &&
  negb (projection z1 flat) && projection z2 flat &&
  projection z3 h2 && projection z4 h3 &&
  FrontData.same (lower24 first) (single_int (-5869)) && FrontData.same (lower24 second) second &&
  merged (lower24 first) z2 flat && merged (lower24 second) z2 flat &&
  merged center z3 h2 && merged center z4 h3) = true /\
 PSSWindow.passes (-5895) 4047 low /\ PSSWindow.passes (-5895) 3955 high /\
 PSSWindow.passes (-5895) 3863 high.
Lemma sample_ok : sample.
Proof.
 split; [vm_compute; reflexivity|].
 vm_compute; repeat split; discriminate.
Qed.

Local Open Scope R_scope.
Definition reset := forall x z h, room x -> finite32 z -> 3000 <= real32 z <= 5000 ->
 projection z h = true ->
 (upper x z h = true <-> band x) /\
 (out x z h = (center,z) <-> band x) /\
 (~band x -> out x z h = (x,z)).
Lemma reset_ok : reset.
Proof.
 intros x z h X Z0 Y Q.
 assert (K:upper x z h = true <-> band x).
 { unfold upper. rewrite Q,andb_true_r. exact (radius _ X). }
 split; [exact K|]. unfold out.
 destruct (upper x z h) eqn:S.
 - assert (B:band x) by (apply K; reflexivity).
   destruct (collapse _ _ X B Z0 Y) as [H I].
   rewrite H,I. unfold center. intuition reflexivity.
 - assert (N:~band x) by (intro B; apply K in B; discriminate).
   split; [|intro;reflexivity]. split; [|contradiction].
   intro E. inversion E; subst x.
   unfold band,center. rewrite (proj1 (exact_int (-5895) ltac:(lia))). lra.
Qed.

Definition boundary := geometry /\ sample /\ reset.
Theorem checked : boundary.
Proof. exact (conj geometry_ok (conj sample_ok reset_ok)). Qed.
End Wall758.
Theorem wall758_checked : Wall758.boundary.
Proof. exact Wall758.checked. Qed.
