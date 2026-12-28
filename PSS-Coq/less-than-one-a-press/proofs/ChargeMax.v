(** Combine the discontinuous contact tests with the exact positive
    braking recurrence. No requirement that every preceding movement hit
    these walls. The endpoint is optimal for this necessary local test,
    even granting a freely chosen heading on the final movement. *)
From Coq Require Import List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra.
From PSS.Proofs Require Import Source RailGate AxisSpeed T11Ground T11Facing
 RorySteering BrakePeaks PillarSpeed PinSpeed.
Module ChargeMax.
Module F := T11Facing.
Module B := BrakePeaks.
Module P := PillarSpeed.
Module R0 := PinSpeed.
Local Open Scope R_scope.
Local Transparent Float32.sub.

Lemma increasing v : finite32 v -> real32 B.drag<real32 v<=512 ->
 real32 v < real32 (B.tick B.post v).
Proof.
 intros V S.
 assert (D: 0<real32 B.drag<41/100).
 { change (0<13421773 * /33554432<41/100). lra. }
 assert (A: 52/100<real32 B.post<1).
 { change (52/100<8828080 * /16777216<1). lra. }
 pose proof (T11Ground.round13 (real32 v-real32 B.drag) ltac:(lra)) as E.
 assert (T:Rabs (rn (real32 v-real32 B.drag))<huge)
  by (apply Rabs_lt; pose proof huge_size; lra).
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE v B.drag V B.drag_ok) as H.
 fold rn in H. rewrite Rlt_bool_true in H by exact T.
 destruct H as [L [Q _]].
 change (real32 (Float32.sub v B.drag)=rn (real32 v-real32 B.drag)) in L.
 destruct (T11Ground.plus13 (Float32.sub v B.drag) B.post Q
    ltac:(vm_compute;reflexivity) ltac:(lra)) as [_ [_ S0]].
 unfold B.tick. lra.
Qed.

Definition at_speed r := B.speed (B.gain r) (B.entry r).
Definition ordinary r n := forall j,(j<=n)%nat ->
 finite32 (at_speed r j) /\ real32 B.drag<real32 (at_speed r j)<=512.
Definition maximum r (gate:float32->Prop) :=
 ordinary r (B.steps r) /\ at_speed r (B.steps r)=B.last r /\ gate (B.last r) /\
 forall n, ordinary r n -> gate (at_speed r n) ->
   (n<=B.steps r)%nat /\ real32 (at_speed r n)<=real32 (B.last r).

Lemma combine r (gate:float32->Prop) :
 In r B.rows -> B.gain r=B.post -> real32 (B.last r)<=512 ->
 gate (B.last r) ->
 (forall v, finite32 v -> gate v -> real32 v<real32 (B.next r)) ->
 maximum r gate.
Proof.
 intros I G L W U.
 pose proof B.all as C. rewrite Forall_forall in C.
 destruct (C r I) as [[A [T S0]] [N _]].
 fold (at_speed r) in A,S0,N.
 assert (small:forall j,(j<=B.steps r)%nat ->
    real32 (at_speed r j)<=real32 (B.last r)).
 { intros j J. destruct (Nat.eq_dec j (B.steps r)) as [->|K].
   - rewrite A; lra.
   - apply Rlt_le. apply (proj2 (proj2 (S0 j J))). lia. }
 split.
 - intros j J. destruct (S0 j J) as [X [Y _]].
   split;[exact X|]. split;[exact Y|]. exact (Rle_trans _ _ _ (small j J) L).
 - split;[exact A|]. split;[exact W|]. intros n O0 H.
   destruct (le_dec n (B.steps r)) as [K|K];[exact (conj K (small n K))|].
   specialize (U _ (proj1 (O0 n ltac:(lia))) H).
   assert (M:forall k, (S (B.steps r)<=k)%nat -> (k<=n)%nat ->
       real32 (B.next r)<=real32 (at_speed r k)).
   { intros k J. induction J as [|j J IH];intro D.
     - rewrite N. lra.
     - specialize (IH ltac:(lia)).
       destruct (O0 j ltac:(lia)) as [X Y]. pose proof (increasing _ X Y).
       replace (at_speed r (S j)) with (B.tick B.post (at_speed r j))
         by (unfold at_speed;rewrite B.after; now rewrite G).
       lra. }
   specialize (M n ltac:(lia) ltac:(lia)). lra.
Qed.

Definition dual table p v := exists y a c,
 RorySteering.lookup table y a c /\ P.pair p a c v=true.
Definition arch table :=
 maximum B.left (dual table P.Left) /\ maximum B.right (dual table P.Right).
Ltac in_rows := unfold B.rows; simpl; tauto.
Ltac small_top :=
 match goal with |- real32 ?x <= _ => exact (proj2 (F.finite_between x 0%Z 512%Z ltac:(lia) ltac:(lia)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity))) end.
Lemma pillar table p r : P.best table p ->
 In r B.rows -> B.gain r=B.post -> real32 (B.last r)<=512 ->
 P.pair p (P.dx p) P.dz (B.last r)=true ->
 real32 P.last<real32 (B.next r) -> maximum r (dual table p).
Proof.
 intros [A [_ D]] I G L W N. apply combine;[exact I|exact G|exact L| |].
 - exists (P.yaw p),(P.dx p),P.dz. auto.
 - intros v V (y&a&c&T&K).
   exact (Rle_lt_trans _ _ _ (D y a c v T V K) N).
Qed.
Lemma pillars table : (forall p,P.best table p) -> arch table.
Proof.
 intro H. split.
 - apply pillar; [apply H|in_rows|reflexivity|small_top|vm_compute;reflexivity|].
   apply lt_float; vm_compute; reflexivity.
 - apply pillar; [apply H|in_rows|reflexivity|small_top|vm_compute;reflexivity|].
   apply lt_float; vm_compute; reflexivity.
Qed.

Definition pin table :=
 maximum B.rory (R0.direct table (-24075)%Z) /\
 maximum B.angle (R0.direct table (-24128)%Z) /\
 maximum B.corner (fun v => exists y,R0.direct table y v).
Lemma pins table : R0.limit table -> R0.witness table -> pin table.
Proof.
 intros H [W [U T]]. split.
 - apply combine;[in_rows|reflexivity|small_top|exact W|].
   intros v _ D. specialize (H _ _ D).
   change (real32 v<40125/100) in H.
   change (real32 v<13149634 * /32768). lra.
 - split.
   + apply combine;[in_rows|reflexivity|small_top|exact U|].
     intros v _ D. specialize (H _ _ D).
     change (real32 v<402934/1000) in H.
     change (real32 v<13203389 * /32768). lra.
   + apply combine;[in_rows|reflexivity|small_top|exists (-24544)%Z;exact T|].
     intros v _ [y D]. specialize (H _ _ D).
     change (real32 v<13716129 * /32768).
     unfold R0.cap in H. destruct (Z.eqb y (-24075)),(Z.eqb y (-24128)); lra.
Qed.
Definition boundary := arch F.jp /\ arch F.us /\ pin F.jp /\ pin F.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [_ [_ [_ [_ [_ [_ [_ [_ A]]]]]]]].
 exact (conj (pillars _ (fun p=>proj1 (A p)))
       (conj (pillars _ (fun p=>proj2 (A p)))
       (conj (pins _ R0.jp R0.jp_witness) (pins _ R0.us R0.us_witness)))).
Qed.
End ChargeMax.
Theorem charge_max_checked : ChargeMax.boundary.
Proof. exact ChargeMax.checked. Qed.
