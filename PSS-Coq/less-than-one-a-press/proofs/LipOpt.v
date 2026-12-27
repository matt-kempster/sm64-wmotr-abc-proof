(** Exact maximizers for three local landings. No premise here asserts
    that the fixed snapshots exhaust, or follow from, normal entry. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_mario_actions_moving.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing YawDynamics AirLip
 YawControl RoryCosine RorySteering Departure1040 AirMaximum LipBound.
Import ListNotations.
Module LipOpt.
Import Departure1040.
Module J := jp_mario_actions_moving.
Local Open Scope Z_scope.

(** In the second assignment the game reads back the already updated
    slideVelX. Check the two assignments in sequence, not just in isolation. *)
Definition ordered s :=
 match s with
 | Ssequence sx (Ssequence sz _) =>
   O.rotation J._slideVelX J._slideVelZ J._intendedMag J._sideward sx &&
   match sz with
   | Ssequence (Sset a (Efield _ z _))
     (Ssequence (Sset b (Efield _ x _))
     (Ssequence (Sset c (Efield _ m _))
     (Sassign (Efield _ dst _)
       (Ebinop Osub (Etempvar d _)
         (Ebinop Omul (Ebinop Omul (Ebinop Omul (Etempvar e _)
           (Ebinop Odiv (Etempvar f _) (Econst_single k _) _) _)
           (Etempvar h _) _) (Econst_single l _) _) _)))) =>
     Pos.eqb z J._slideVelZ && Pos.eqb dst z && Pos.eqb x J._slideVelX &&
     Pos.eqb m J._intendedMag && Pos.eqb a d && Pos.eqb b e && Pos.eqb c f &&
     Pos.eqb h J._sideward && FrontData.same k (single_int 32) && FrontData.same l O.turn
   | _ => false end
 | _ => false end.
Definition operations :=
 occurs ordered (fn_body J.f_update_sliding) && O.JPCode.ok && ChargeLimit.JP.code &&
 speed_source && YawDynamics.code && AirLip.source.
Lemma ops : operations=true. Proof. vm_compute. reflexivity. Qed.

Definition dead u := if u <=? -8 then u+6 else if 8 <=? u then u-6 else 0.
Definition speed p x y := run p (dead x) (dead y).
Definition legal x y := -128<=x<=127 /\ -128<=y<=127.
Lemma small i : -63<=i<=63 -> In i offsets.
Proof.
 intros H. unfold offsets. apply in_map_iff. exists (Z.to_nat (i+63)).
 split; [lia|apply in_seq;lia].
Qed.
Lemma size : length jp=4096%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma all_inputs p cap : checked p cap = true -> forall x y, band cap (run p x y)=true.
Proof.
 unfold checked, partial. rewrite andb_true_iff.
 intros [H G] x y. destruct (Z_le_gt_dec 4096 (radius x y)) as [S|S].
 - assert (U:strength x y=one).
   { unfold strength. rewrite (proj2 (Z.leb_le _ _) S). reflexivity. }
   assert (N:(RoryCosine.bin (direction p x y)<length jp)%nat).
   { rewrite size. unfold RoryCosine.bin.
     pose proof (Z.mod_pos_bound (direction p x y) 65536 ltac:(lia)) as B.
     apply Nat2Z.inj_lt. change (Z.of_nat 4096) with 4096%Z.
     rewrite Z2Nat.id by (apply Z.div_pos;lia). apply Z.div_lt_upper_bound;lia. }
   apply nth_error_Some in N. unfold run.
   destruct (nth_error jp (RoryCosine.bin (direction p x y))) as [[a c]|] eqn:E;
     [|contradiction].
   rewrite forallb_forall in H. specialize (H (a,c) (nth_error_In _ _ E)).
   rewrite U. clear E G U S. unfold full in H.
   destruct a,c; try discriminate H; exact H.
 - assert (X: -63<=x<=63 /\ -63<=y<=63) by (unfold radius in S; split;split;nia).
   rewrite forallb_forall in G. specialize (G x (small _ (proj1 X))).
   rewrite forallb_forall in G. specialize (G y (small _ (proj2 X))).
   assert (B:(4096 <=? radius x y)=false) by (apply Z.leb_gt; lia).
   rewrite B in G. exact G.
Qed.

Local Open Scope R_scope.
Definition within v t := finite32 v /\ 36<=real32 v<=real32 t.
Lemma band_ok v t : finite32 t -> band t v=true -> within v t.
Proof.
 intros T B. unfold band in B. rewrite !andb_true_iff,!negb_true_iff in B.
 destruct B as [[V A] D].
 destruct (exact_int 36 ltac:(lia)) as [Z W]. split; [exact V|].
 pose proof (F.no_lt _ _ V W A).
 pose proof (F.no_lt _ _ T V D). change (real32 (single_int 36)=36) in Z. lra.
Qed.

Definition optimal p cap i j :=
  legal i j /\ speed p i j=cap /\
  forall x y, legal x y -> within (speed p x y) cap.
Lemma optimal_ok p t i j : checked p t=true -> finite32 t -> legal i j ->
 FrontData.same (speed p i j) t=true -> optimal p t i j.
Proof.
 intros C T L E. split; [exact L|]. split; [exact (ChargeLimit.bits_eq _ _ E)|].
 intros x y _. apply band_ok; [exact T|apply all_inputs;exact C].
Qed.

Module M := AirMaximum.
Definition opt3 p t i j last :=
 optimal p t i j /\ M.path (speed p i j) 3 last /\
 forall x y u, legal x y -> M.path (speed p x y) 3 u -> real32 u<=real32 last.
Lemma optimum p t i j r : optimal p t i j -> finite32 t ->
 36<=real32 t<=128 -> FrontData.same (M.advance 3 t) r=true -> opt3 p t i j r.
Proof.
 intros A T B E. apply ChargeLimit.bits_eq in E. subst r.
 destruct (M.envelope t 3 T B ltac:(lia)) as [_ [_ [P U]]].
 split; [exact A|]. destruct A as [_ [S Z]]. split.
 - rewrite S. exact P.
 - intros x y u L C. exact (U _ _ (proj2 (proj2 (Z x y L))) C).
Qed.

(** The ordinary slide-facing extrema at the faster landing.
    The cap is independent of speed. The replay also realizes both ends. *)
Local Open Scope Z_scope.
Definition headings :=
 (forall s, YawControl.budget (-31135) (YawControl.slide (-31135) s) 512) /\
 YawControl.slide (-31135) (-30623) = -30623 /\
 YawControl.slide (-31135) (-31647) = -31647.
Lemma headings_ok : headings.
Proof. split; [apply YawControl.sliding_limit|vm_compute;auto]. Qed.

Local Open Scope R_scope.
(** This also covers changing any of the 21 airborne controls before
    touching 1040, subject to ordinary transfer to the stored slide vector.
    State the side conditions on the intermediate operands of launch. *)
Definition normal_release p m a c :=
 let forward := if Float32.cmp Clt c (single_int 0)
          then Float32.mul c (Float32.add half
              (Float32.div (Float32.mul half (v p)) (single_int 100))) else c in
 let x := O.rot (sx p) (sz p) m a in
 let z := Float32.sub (sz p) (Float32.mul (Float32.mul (Float32.mul x m) a) O.turn) in
 LipBound.ordinary (speed32 (sx p) (sz p)) x z (O.factor m forward) (v p).
Definition wide := forall p m a c,
 M.path M.crossing 21 (v p) -> normal_release p m a c ->
 real32 (launch p m a c)<12319/100.
Lemma wide_ok : wide.
Proof.
 intros p m a c P D. unfold normal_release in D. cbv zeta in D.
 exact (LipBound.all_landings _ _ _ _ _ P D).
Qed.
Definition boundary :=
 operations=true /\ slope=true /\ wide /\ M.boundary /\ headings /\
 opt3 original first 18 121 (word 1123211441) /\
 optimal close aim 13 70 /\
 opt3 quick fastest 15 80 (word 1123363895).
Theorem result : boundary.
Proof.
 split; [exact ops|]. split; [exact floor_checked|].
 split; [exact wide_ok|].
 split; [exact M.checked|]. split; [exact headings_ok|].
 split.
 - apply optimum.
   + apply optimal_ok; [exact original_ok|vm_compute;reflexivity|unfold legal; lia|vm_compute;reflexivity].
   + vm_compute. reflexivity.
   + change (36<=15856202 * /131072<=128). lra.
   + vm_compute. reflexivity.
 - split.
   + apply optimal_ok; [exact close_ok|vm_compute;reflexivity|unfold legal;lia|vm_compute;reflexivity].
   + apply optimum.
     * apply optimal_ok; [exact quick_ok|vm_compute;reflexivity|unfold legal;lia|vm_compute;reflexivity].
     * vm_compute. reflexivity.
     * change (36<=16008656 * /131072<=128). lra.
     * vm_compute. reflexivity.
Qed.
End LipOpt.
Theorem departure_1040_checked : LipOpt.boundary.
Proof. exact LipOpt.result. Qed.
