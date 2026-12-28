(** Maximum speed for the repeated radius-24 diagonal charge at the
    upper arch. Test the two plane distances at the *same* proposed
    quarter-step. We assume the ordinary lower reset at the beginning
    of the quarter. This does not assert the height, projected edges,
    controller approach, or preservation of the reset on a later step. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData T11Ground T11Facing EarlyGround RoryCosine RorySteering HoldPairs.
Import ListNotations.
Module PillarSpeed.
Module G := PSSGround.
Module K := RorySteering.
Module F := T11Facing.
Module E := EarlyGround.
Module D := FrontData.

Local Open Scope Z_scope.
Inductive post := Left | Right.
Definition grade := word 1065270326.
Definition data d :=
 let front i := D.coefficients d i (single_int 0) (single_int 1) (single_int 1668) in
 let side i := D.coefficients d i (single_int (-1)) (single_int 0) (single_int 2275) in
 let support i := match PSSMesh.face d i with
 | Some t => D.same (normal_y (PSSMesh.normal t)) grade
 | None => false end in
 support 1220 && support 1541 && front 1687 && front 1688 && front 1667 &&
 D.coefficients d 1689 (single_int 1) (single_int 0) (single_int (-1456)) &&
 side 1661 && side 1662.

Definition last := word 1133015123.
Definition next := G.following last.
Definition diagonal := word 1060439283.
(** The first bin off diagonal with a smaller absolute cosine has
    absolute sine greater than 0.7075. Thus the few extra ulps in the
    larger right-post X coordinates cannot buy a faster heading. *)
Definition lateral := word 1060445880.
Definition large t a :=
 negb (Float32.cmp Clt (Float32.neg t) a) ||
 negb (Float32.cmp Clt a t).
Definition sector (p : init_data * init_data) :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
    F.bounded a && F.bounded c && (large lateral a || large diagonal c)
 | _ => false end.
Definition table_ok d := forallb sector (F.dirs d).
Lemma jp_table : table_ok F.jp = true.
Proof. vm_compute. reflexivity. Qed.
Lemma us_table : table_ok F.us = true.
Proof. vm_compute. reflexivity. Qed.

(** Axis intervals centered on the checked walls. The right X probe
    starts at the low endpoint. The other axes start at the high one. *)
Record span := Span { start: Z; lo: Z; hi: Z }.
Definition horizontal p := match p with
 | Left => Span 1480 1432 1480
 | Right => Span 2251 2251 2299 end.
Definition depth := Span (-1644) (-1692) (-1644).
Definition section h := G.Cut true (single_int (start h)) (hi h) last.
Definition at_axis h a v := G.probe (section h) grade (Float32.mul a v).
Definition inside h a v :=
 let q := at_axis h a v in
 negb (Float32.cmp Clt q (single_int (lo h)) ||
       Float32.cmp Clt (single_int (hi h)) q).
Definition pair p a c v := inside (horizontal p) a v && inside depth c v.
Definition rejects h t :=
 Float32.cmp Clt (at_axis h (Float32.neg t) next) (single_int (lo h)) &&
 Float32.cmp Clt (single_int (hi h)) (at_axis h t next).
Definition dx p := match p with Left => word 3207922931 | Right => diagonal end.
Definition dz := word 3207922931.
Definition yaw p := match p with Left => -24568 | Right => 24578 end.

Lemma physical : data E.jp=true /\ data E.us=true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma witness p : pair p (dx p) dz last=true.
Proof. destruct p; vm_compute; reflexivity. Qed.
Lemma exact_heading p :
 K.lookup F.jp (yaw p) (dx p) dz /\ K.lookup F.us (yaw p) (dx p) dz.
Proof. destruct p; split; vm_compute; reflexivity. Qed.
Lemma endpoints p : rejects (horizontal p) lateral=true /\ rejects depth diagonal=true.
Proof. destruct p; split; vm_compute; reflexivity. Qed.

Local Open Scope R_scope.
Lemma endpoint : finite32 last /\ real32 last=8941651/32768 /\
 finite32 next /\ 0 <= real32 next.
Proof.
 split; [vm_compute;reflexivity|].
 split; [change (8941651 * /32768 = 8941651/32768); lra|].
 split; [vm_compute;reflexivity|].
 change (0<=8941652 * /32768). lra.
Qed.

(** No a priori speed cutoff. Multiplication by a table value in the
    unit interval cannot overflow on any finite nonnegative speed. *)
Lemma bounded_product a v :
 F.bounded a=true -> finite32 v -> 0 <= real32 v ->
 finite32 (Float32.mul a v) /\
 real32 (Float32.mul a v)=rn (real32 a*real32 v).
Proof.
 intros B V N. destruct (F.unit _ B) as [A S].
 assert (H:real32 (Float32.neg v)<=real32 a*real32 v<=real32 v)
   by (rewrite neg_value; nra).
 destruct H as [L R]. apply rn_le in L,R.
 rewrite rn_repr,neg_value in L. rewrite (rn_repr v) in R.
 pose proof (abs_B2R_lt_emax 24 128 v) as T. fold real32 huge in T.
 apply Rabs_lt_inv in T.
 assert (U:Rabs (rn (real32 a*real32 v))<huge) by (apply Rabs_lt;lra).
 pose proof (Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE a v) as M.
 fold rn in M. rewrite Rlt_bool_true in M by exact U.
 destruct M as [J [Q _]]. unfold finite32 in A,V. rewrite A,V in Q.
 split; [exact Q|exact J].
Qed.

Definition valid h :=
 G.admissible (section h) grade /\
 finite32 (single_int (lo h)) /\ finite32 (single_int (hi h)).
Lemma span_ok h : (-4096 < start h < 4096)%Z ->
 (-4096 <= lo h <= 4096)%Z -> (-4096 <= hi h <= 4096)%Z -> valid h.
Proof.
 intros X Y Z0.
 destruct (exact_int (start h) ltac:(lia)) as [A B].
 unfold valid,G.admissible. cbn [section G.initial].
 split.
 - split; [vm_compute;reflexivity|].
   split; [change (0<16694326 * /16777216<1);lra|].
   split; [exact B|]. rewrite A. split; apply IZR_lt;lia.
 - split; apply exact_int; lia.
Qed.

Lemma ok_axes p : valid (horizontal p) /\ valid depth.
Proof.
 destruct p; split; apply span_ok; cbn [horizontal depth start lo hi]; lia.
Qed.

Lemma coord_ok h a v :
 valid h -> F.bounded a=true -> finite32 v -> 0<=real32 v ->
 finite32 (at_axis h a v).
Proof.
 intros [Q _] A V N.
 exact (proj1 (G.probe_value _ _ _ Q (proj1 (bounded_product _ _ A V N)))).
Qed.
Lemma ordered h a b v u :
 valid h -> F.bounded a=true -> F.bounded b=true ->
 finite32 v -> 0<=real32 v -> finite32 u -> 0<=real32 u ->
 real32 a*real32 v <= real32 b*real32 u ->
 real32 (at_axis h a v) <= real32 (at_axis h b u).
Proof.
 intros [Q _] A B V N U P H.
 destruct (bounded_product _ _ A V N) as [L X].
 destruct (bounded_product _ _ B U P) as [R Y].
 apply G.monotone; auto. rewrite X,Y. apply rn_le;exact H.
Qed.

Definition positive t :=
 F.bounded t=true /\ F.bounded (Float32.neg t)=true /\
 Float32.cmp Clt (single_int 0) t=true.
Lemma thresholds : positive lateral /\ positive diagonal.
Proof. unfold positive. repeat split; vm_compute;reflexivity. Qed.

Lemma force h t a v :
 valid h -> positive t -> rejects h t=true ->
 F.bounded a=true -> large t a=true ->
 finite32 v -> real32 last<real32 v -> inside h a v=true -> False.
Proof.
 intros H [T [M L]] R A U V S I.
 destruct endpoint as [F0 [_ [N Y]]].
 assert (W:real32 next<=real32 v) by (exact (G.successor _ _ F0 N S)).
 assert (P:0<=real32 v) by lra.
 destruct (F.unit _ T) as [T1 _]. destruct (F.unit _ M) as [M1 _].
 destruct (F.unit _ A) as [A1 _].
 destruct (exact_int 0 ltac:(lia)) as [E0 Z0].
 apply (proj1 (lt_float _ _ Z0 T1)) in L. rewrite E0 in L.
 pose proof (coord_ok _ _ _ H A V P) as D0.
 destruct H as [G [X Z1]].
 unfold inside in I. rewrite negb_true_iff,orb_false_iff in I.
 destruct I as [I J].
 apply (F.no_lt _ _ D0 X) in I. apply (F.no_lt _ _ Z1 D0) in J.
 unfold rejects in R. rewrite andb_true_iff in R. destruct R as [R Q].
 unfold large in U. rewrite orb_true_iff,!negb_true_iff in U.
 assert (Ok:valid h) by (exact (conj G (conj X Z1))).
 destruct U as [U|U].
 - apply (F.no_lt _ _ M1 A1) in U. rewrite neg_value in U.
   apply (proj1 (lt_float _ _ (coord_ok _ _ _ Ok M N Y) X)) in R.
   pose proof (ordered _ _ _ _ _ Ok A M V P N Y ltac:(rewrite neg_value;nra)).
   lra.
 - apply (F.no_lt _ _ A1 T1) in U.
   apply (proj1 (lt_float _ _ Z1 (coord_ok _ _ _ Ok T N Y))) in Q.
   pose proof (ordered _ _ _ _ _ Ok T A N Y V P ltac:(nra)).
   lra.
Qed.

Definition best table p :=
 K.lookup table (yaw p) (dx p) dz /\ pair p (dx p) dz last=true /\
 forall y a c v, K.lookup table y a c -> finite32 v ->
   pair p a c v=true -> real32 v<=real32 last.
Lemma best_ok table p :
 table_ok table=true -> K.lookup table (yaw p) (dx p) dz -> best table p.
Proof.
 intros T W. split; [exact W|]. split; [apply witness|].
 intros y a c v U V P. apply Rnot_lt_le;intro S.
 apply nth_error_In in U. unfold table_ok in T. rewrite forallb_forall in T.
 specialize (T _ U). cbn [sector] in T.
 rewrite !andb_true_iff,orb_true_iff in T.
 destruct T as [[A C] B].
 unfold pair in P. rewrite andb_true_iff in P. destruct P as [H D0].
 destruct (endpoints p) as [R Q]. destruct thresholds as [L Z0].
 destruct (ok_axes p) as [X Z1].
 destruct B as [B|B].
 - exact (force _ _ _ _ X L R A B V S H).
 - exact (force _ _ _ _ Z1 Z0 Q C B V S D0).
Qed.

Definition boundary :=
 ground_source=true /\ T11Ground.source=true /\ F.code=true /\
 HoldPairs.source=true /\ data E.jp=true /\ data E.us=true /\
 finite32 last /\ real32 last=8941651/32768 /\
 forall p, best F.jp p /\ best F.us p.
Theorem checked : boundary.
Proof.
 destruct physical as [J U]. destruct endpoint as [L [V _]].
 refine (conj ground_source_checked (conj T11Ground.source_checked
    (conj F.code_ok (conj HoldPairs.source_ok (conj J (conj U
    (conj L (conj V _)))))))).
 intro p. destruct (exact_heading p) as [A B].
 exact (conj (best_ok _ _ jp_table A) (best_ok _ _ us_table B)).
Qed.
End PillarSpeed.
Theorem pillar_speed_checked : PillarSpeed.boundary.
Proof. exact PillarSpeed.checked. Qed.
