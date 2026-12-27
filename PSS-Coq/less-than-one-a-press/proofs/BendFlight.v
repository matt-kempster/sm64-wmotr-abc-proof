(** Direct-flight necessary conditions from the 1155/1195 bend
    or the charging arch. Count all changes to actual position beyond
    full velocity updates, including contacts and rounding. *)
From Coq Require Import List ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate ChargeLimit RorySteering
 SkipPinData SkipDistance Lift1021 Drift SkipFlight ArchExit
 TurnEnvelope TurnBudget TurnSites.
Import PSSMesh.
Module BendFlight.
Import SkipPinData TurnEnvelope TurnBudget TurnSites.
Local Open Scope R_scope.

(** A path of n moves permits a claim of up to n turns without an
    additional assumption. *)
Lemma retime table p v q n j s x z limit :
 path table p v q n j s x z -> (n<=limit)%Z -> path table p v limit n j s x z.
Proof.
 intro P. induction P as [j Y|n j s x z w u r a c P IH R G K0].
 - intros. constructor. exact Y.
 - intro N. eapply move; [apply IH;lia|exact R|lia|exact K0].
Qed.

Definition room x z dx dz X Z0 := -6800<=X /\ 5400<=Z0 /\
 X<=x+dx+500 /\ Z0<=z+dz+500.
Definition need table p k H :=
 forall v q n j s dx dz x y z X Y Z0,
 36<=real32 v<=512 -> path table p v q n j s dx dz -> x+z<= -5750 ->
 room x z dx dz X Z0 -> SkipDistance.heights y Y n -> -4587<=Y ->
 (k<n)%Z /\ H<=y.
Lemma longer table p k H top :
 ax p=1%Z -> az p=1%Z -> (top<335000000)%Z ->
 H<=75*(IZR k+1)-7314 -> bounded table p k 36 512 0 k top -> need table p k H.
Proof.
 intros A C B L S v q n j s dx dz x y z X Y Z0 V P D [U [W [E G]]] F0 T.
 pose proof (Lift1021.time_bound _ _ _ F0 T) as Y0.
 assert (N:(0<=n)%Z) by (destruct F0 as (a&b&d&K0&_);lia).
 destruct (Z_le_gt_dec n k) as [Q|Q].
 - pose proof (S _ _ _ _ _ _ V (conj N Q) (retime _ _ _ _ _ _ _ _ _ _ P Q)) as R.
   unfold dot in R. rewrite A,C in R. apply IZR_lt in B. lra.
 - assert (K0:(k+1<=n)%Z) by lia. apply IZR_le in K0. rewrite plus_IZR in K0. split;[lia|lra].
Qed.

Definition short table p top :=
 forall v q n j s dx dz x y z X Y Z0,
 36<=real32 v<=512 -> path table p v q n j s dx dz ->
 x+z<= -5750 -> y<= -3090 -> SkipDistance.heights y Y n -> -4587<=Y ->
 -6800<=X -> 5400<=Z0 -> (n<=56)%Z /\ 4350-IZR top/100000<=X+Z0-(x+z+dx+dz).
Lemma deficit table p top :
 ax p=1%Z -> az p=1%Z -> bounded table p 56 36 512 0 56 top -> short table p top.
Proof.
 intros A C S v q n j s dx dz x y z X Y Z0 V P D H F0 T U W.
 pose proof (Lift1021.time_bound _ _ _ F0 T) as Y0.
 assert (N:(0<=n<=56)%Z).
 { assert (L:IZR n<57) by lra. apply lt_IZR in L. destruct F0 as (a&b&d&K0&_);lia. }
 pose proof (S _ _ _ _ _ _ V N (retime _ _ _ _ _ _ _ _ _ _ P (proj2 N))) as R.
 unfold dot in R. rewrite A,C in R. split;[lia|lra].
Qed.

Lemma mixed table p v q n j s x z :
 path table p v q n j s x z -> SkipFlight.mixed table v n s x z.
Proof.
 intro P. induction P as [j Y|n j s dx dz w u r a c P IH C Q L].
 - constructor.
 - assert (R:SkipFlight.leg table s u r).
   { destruct C as [[S E]|(side&S&_&E)].
     - left. exists j,w. tauto.
     - right;left. exists side. tauto. }
   pose proof (SkipFlight.advance _ _ _ _ _ _ _ _ _ _ _ 1 IH R L ltac:(lra)) as X.
   rewrite !Rmult_1_l in X. exact X.
Qed.
Definition cutoff table p speed q start_sum top :=
 forall v n j s dx dz x y z X Y Z0,
 IZR speed<=real32 v<=274 -> path table p v q n j s dx dz ->
 x+z<=start_sum -> z<= -1200 -> y<= -1820 ->
 SkipDistance.heights y Y n -> -4587<=Y -> -6800<=X -> 5400<=Z0 ->
 Z0<=z+dz+500 ->
 (20<=n<=73)%Z /\ -1400-start_sum-IZR top/100000<=X+Z0-(x+z+dx+dz).
Lemma locked table p speed q start_sum top :
 K.result table -> Drift.high table -> Drift.almost table ->
 ax p=1%Z -> az p=1%Z ->
 bounded table p q speed 274 20 73 top -> cutoff table p speed q start_sum top.
Proof.
 intros T H G A C B v n j s dx dz x y z X Y Z0 V R D J L F0 P U W E.
 pose proof (Lift1021.time_bound _ _ _ F0 P) as Y0.
 assert (M:(n<=73)%Z).
 { assert (H0:IZR n<74) by lra. apply lt_IZR in H0. lia. }
 assert (K0:(20<=n)%Z).
 { destruct (Z_le_gt_dec 20 n); [assumption|].
   destruct (SkipFlight.motion _ _ _ _ _ _ 274 (proj1 (proj2 T)) H G
      ltac:(lra) (proj2 V) (mixed _ _ _ _ _ _ _ _ _ R)) as [A0 [_ J0]].
   specialize (J0 0 1 ltac:(unfold ChargeLimit.squares;lra)).
   assert (A1:(n<=19)%Z) by lia. apply IZR_le in A1. unfold SkipFlight.radius in J0. nra. }
 pose proof (B _ _ _ _ _ _ V (conj K0 M) R) as Q.
 unfold dot in Q. rewrite A,C in Q. split;[lia|lra].
Qed.

Definition results table :=
 need table bend 58 (-2889) /\
 need table paired 61 (-2664) /\
 short table bend 141038000 /\
 short table paired 83421842 /\
 cutoff table arch 200 32 0 (-300012696) /\
 cutoff table arch 230 34 0 (-267227052) /\
 cutoff table arch 260 35 0 (-259567182) /\
 cutoff table post 270 37 (-265) (-247734006).
Definition boundary := results F.jp /\ results F.us.

Ltac certify T H G side :=
 unfold results;
 split; [exact (longer _ bend 58 (-2889) 290064672 eq_refl eq_refl ltac:(lia) ltac:(lra) (side _ _ bend58))|];
 split; [exact (longer _ paired 61 (-2664) 333660840 eq_refl eq_refl ltac:(lia) ltac:(lra) (side _ _ paired61))|];
 split; [exact (deficit _ bend _ eq_refl eq_refl (side _ _ bend56))|];
 split; [exact (deficit _ paired _ eq_refl eq_refl (side _ _ paired56))|];
 split; [exact (locked _ arch _ _ 0 _ T H G eq_refl eq_refl (side _ _ arch32))|];
 split; [exact (locked _ arch _ _ 0 _ T H G eq_refl eq_refl (side _ _ arch34))|];
 split; [exact (locked _ arch _ _ 0 _ T H G eq_refl eq_refl (side _ _ arch35))|];
 exact (locked _ post _ _ (-265) _ T H G eq_refl eq_refl (side _ _ post37)).
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. destruct Drift.checked as [_ [G1 [G2 [H1 [H2 _]]]]].
 split; [certify J H1 G1 (@proj1)|certify U H2 G2 (@proj2)].
Qed.
End BendFlight.
Theorem bend_flight_checked : BendFlight.boundary.
Proof. exact BendFlight.checked. Qed.
