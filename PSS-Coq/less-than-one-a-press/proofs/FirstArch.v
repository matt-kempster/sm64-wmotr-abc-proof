(** The arch needs a rebound or some other extension of airtime.
    This test combines two projections of the same flight. No cap on
    the number of turns is needed beyond the available moves. *)
From Coq Require Import List ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate ChargeLimit RorySteering
 SkipPinData SkipDistance Lift1021 Drift SkipFlight ArchExit
 TurnEnvelope TurnBudget TurnSites BendFlight.
Import PSSMesh.
Module FirstArch.
Import SkipPinData TurnEnvelope TurnBudget TurnSites.
Local Open Scope R_scope.

Lemma project table p v q n j s x z t :
 lo p=lo t -> hi p=hi t ->
 path table p v q n j s x z -> path table t v q n j s x z.
Proof.
 intros L H P. induction P as [j C|n j s x z w u r a c P IH R D K0].
 - constructor. unfold cone in *. rewrite <- L,<-H. exact C.
 - exact (move _ _ _ _ _ _ _ _ _ _ _ _ _ _ IH R D K0).
Qed.
Lemma loss table p v q n j s x z :
 ArchExit.ranges table -> path table p v q n j s x z ->
 (0<=n)%Z /\ real32 v-286/100*IZR n<=real32 s.
Proof.
 intros T P. induction P as [j C|n j s x z w u r a c P IH R D K0].
 - split;[lia|lra].
 - destruct (T _ _ _ _ _ R) as [_ [_ [V _]]]. rewrite plus_IZR. split;[lia|lra].
Qed.

(** Permit a final slow part as soon as speed falls to 40. It even
    receives an arbitrary new facing and fractional travel on every step. *)
Definition tail table s m x z :=
 (m=0%Z /\ x=0 /\ z=0) \/
 (real32 s<=40 /\ exists u, SkipFlight.mixed table s m u x z).
Lemma tail_limit table s m x z :
 K.result table -> Drift.high table -> Drift.almost table ->
 tail table s m x z -> (m<=54)%Z -> (0<=m)%Z /\ z<=47*IZR m.
Proof.
 intros T H G [[-> [-> ->]]|[V [u P]]] L;[split;[lia|lra]|].
 destruct (SkipFlight.motion _ _ _ _ _ _ 40 (proj1 (proj2 T)) H G
   ltac:(lra) V P) as [B [_ R]].
 specialize (R 0 1 ltac:(unfold ChargeLimit.squares;lra)).
 apply IZR_le in L. split; [apply le_IZR;exact B|].
 unfold SkipFlight.radius in R. nra.
Qed.
Definition gate table p k sum north :=
 forall v q n j s dx dz m u w x z X Z0,
 0<=real32 v<=512 -> path table p v q n j s dx dz ->
 tail table s m u w -> x+z<=sum -> z<=north ->
 BendFlight.room x z (dx+u) (dz+w) X Z0 -> (k<n+m)%Z.

Lemma exclude table p t k sum north a b c d :
 K.result table -> Drift.high table -> Drift.almost table ->
 ax p=1%Z -> az p=1%Z -> ax t=0%Z -> az t=1%Z -> lo p=lo t -> hi p=hi t ->
 (35<=k<=54)%Z -> IZR a/100000+47*54<4900-north ->
 IZR b/100000+47*19<4900-north -> IZR c/100000<4900-north ->
 IZR d/100000< -2400-sum ->
 bounded table t 34 0 512 0 34 a ->
 bounded table t k 0 195 0 k b ->
 bounded table t k 0 270 0 k c ->
 bounded table p k 270 512 35 k d -> gate table p k sum north.
Proof.
 intros T H G I J A C L M K0 A0 B0 C0 D0 A1 B1 C1 D1
   v q n j s dx dz m u w x z X Z0 V P F0 Y N [U [W [E R]]].
 destruct (Z_le_gt_dec (n+m) k) as [Q|Q];[|lia].
 destruct (loss _ _ _ _ _ _ _ _ _ (ArchExit.ranges_ok _ T H) P) as [O S].
 destruct (tail_limit _ _ _ _ _ T H G F0 ltac:(lia)) as [M0 D].
 pose proof (project _ _ _ _ _ _ _ _ _ _ L M P) as P0.
 destruct (Z_le_gt_dec n 34) as [B|B].
 - pose proof (A1 _ _ _ _ _ _ V (conj O B) (BendFlight.retime _ _ _ _ _ _ _ _ _ _ P0 B)) as X0.
   unfold dot in X0. rewrite A,C in X0. assert (D2:(m<=54)%Z) by lia.
   apply IZR_le in D2. lra.
 - assert (B2:(35<=n<=k)%Z) by lia.
   pose proof (BendFlight.retime _ _ _ _ _ _ _ _ _ _ P0 (proj2 B2)) as P1.
   destruct F0 as [[-> [-> ->]]|[Y0 _]].
   + destruct (Rle_dec (real32 v) 270) as [F1|F1].
     * pose proof (C1 _ _ _ _ _ _ (conj (proj1 V) F1) (conj O (proj2 B2)) P1) as X0.
       unfold dot in X0. rewrite A,C in X0. lra.
     * assert (S0:270<=real32 v<=512) by lra.
       pose proof (D1 _ _ _ _ _ _ S0 B2
          (BendFlight.retime _ _ _ _ _ _ _ _ _ _ P (proj2 B2))) as X0.
       unfold dot in X0. rewrite I,J in X0. lra.
   + assert (N0:(n<=54)%Z) by lia. assert (D2:(m<=19)%Z) by lia.
     apply IZR_le in N0,D2. assert (S0:0<=real32 v<=195) by lra.
     pose proof (B1 _ _ _ _ _ _ S0 (conj O (proj2 B2)) P1) as X0.
     unfold dot in X0. rewrite A,C in X0. lra.
Qed.

Definition necessary table p k sum north :=
 forall v q n j s dx dz m u w x y z X Y Z0,
 0<=real32 v<=512 -> path table p v q n j s dx dz ->
 tail table s m u w -> x+z<=sum -> z<=north ->
 BendFlight.room x z (dx+u) (dz+w) X Z0 ->
 SkipFlight.allowed false y Y (n+m)%Z -> -4587<=Y ->
 (k<n+m)%Z /\ 75*(IZR k+1)-5483<=y.
Lemma launch table p k sum north :
 gate table p k sum north -> necessary table p k sum north.
Proof.
 intros H v q n j s dx dz m u w x y z X Y Z0 V P T U W R F0 L.
 pose proof (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ V P T U W R) as Q.
 split;[exact Q|]. pose proof (SkipFlight.time _ _ _ _ F0 L) as A.
 cbn [SkipFlight.ceiling] in A.
 assert (D:(k+1<=n+m)%Z) by lia. apply IZR_le in D. rewrite plus_IZR in D. lra.
Qed.
Definition result table :=
 (gate table arch 51 0 (-1200) /\ necessary table arch 51 0 (-1200)) /\
 (gate table post 54 (-265) (-1694) /\ necessary table post 54 (-265) (-1694)).
Definition boundary := result F.jp /\ result F.us.

Ltac certify tab T H G side :=
 assert (E1:gate tab arch 51 0 (-1200)) by
  (exact (exclude _ arch archZ 51 0 (-1200) 228126768 455152172 604934672 (-256470214)
    T H G eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    ltac:(lia) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)
    (side _ _ archZ34) (side _ _ archZslow) (side _ _ archZmid) (side _ _ archfast)));
 assert (E2:gate tab post 54 (-265) (-1694)) by
  (exact (exclude _ post postZ 54 (-265) (-1694) 149272480 484784408 644039408 (-220643810)
    T H G eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    ltac:(lia) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)
    (side _ _ postZ34) (side _ _ postZslow) (side _ _ postZmid) (side _ _ postfast)));
 exact (conj (conj E1 (launch _ _ _ _ _ E1)) (conj E2 (launch _ _ _ _ _ E2))).
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. destruct Drift.checked as [_ [G1 [G2 [H1 [H2 _]]]]].
 split; [certify F.jp J H1 G1 (@proj1)|certify F.us U H2 G2 (@proj2)].
Qed.
End FirstArch.
Theorem first_arch_checked : FirstArch.boundary.
Proof. exact FirstArch.checked. Qed.
