(** Route families, not a controller reachability theorem. Inspect the
    generated writers individually. Keep the table and action hypotheses
    explicit at the boundary of each calculation. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving
  jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source RailGate GroundSpeed T11Ground T11Facing
  EastTurn SecondTurn WallOrders Aim1001 YawControl Yaw1201 Shortcut1194.
Import ListNotations SecondTurn WallOrders YawControl Yaw1201.
Module YawCosts.
Local Open Scope Z_scope.

Definition slide_angle m sx sz angle atan s :=
  match s with
  | Ssequence
      (Ssequence (Sset a z) (Ssequence (Sset b x)
        (Scall (Some c) (Evar f _) [Etempvar u _; Etempvar v _])))
      (Sassign dest (Etempvar w _)) =>
      Aim1001.member m sz z && Aim1001.member m sx x &&
      Aim1001.member m angle dest && Pos.eqb f atan &&
      Pos.eqb a u && Pos.eqb b v && Pos.eqb c w
  | _ => false end.

Module GJ := jp_mario_actions_moving.
Module GU := us_mario_actions_moving.
Module AJ := jp_mario_actions_airborne.
Module AU := us_mario_actions_airborne.
Definition slide_calls :=
  occurs (slide_angle GJ._m GJ._slideVelX GJ._slideVelZ GJ._slideYaw GJ._atan2s)
    (fn_body GJ.f_update_sliding_angle) &&
  occurs (slide_angle GU._m GU._slideVelX GU._slideVelZ GU._slideYaw GU._atan2s)
    (fn_body GU.f_update_sliding_angle).

(** A table output in any octant: +/- entry plus a multiple of 0x4000.
    This overapproximates all legal input vectors, including zero. *)
Definition octant table r :=
  existsb (fun d => match d with
    | Init_int16 i => (r mod 16384 =? Int.unsigned i) || ((-r) mod 16384 =? Int.unsigned i)
    | _ => false end) table.
Lemma octant_period table r j :
  octant table (r+j*16384) = octant table r.
Proof.
  unfold octant. replace (-(r+j*16384)) with (-r+(-j)*16384) by lia.
  now rewrite !Z.mod_add by lia.
Qed.

(** The ordinary angular adjustment either consumes a full 512, stays
    fixed or lands exactly parallel / antiparallel to the slide vector. *)
Lemma endpoints d :
  adjusted d = d \/ adjusted d = d-512 \/ adjusted d = d+512 \/
  adjusted d = 0 \/ adjusted d = 32768 \/ adjusted d = -32768.
Proof.
  unfold adjusted.
  repeat match goal with
  | |- context[if ?b then _ else _] => destruct b
  end; lia.
Qed.
Lemma discrete table h s : octant table s = true ->
  (slide h s - h) mod 512 = 0 \/ octant table (slide h s) = true.
Proof.
  intro S. unfold slide.
  destruct (short_spec (h-s)) as [_ [i I]].
  destruct (short_spec (s+adjusted (short (h-s)))) as [_ [j J]].
  assert (A : (exists k, short (s+adjusted (short (h-s))) - h = k*512) \/
              (exists k, short (s+adjusted (short (h-s))) = s+k*16384)).
  { destruct (endpoints (short (h-s))) as [H|[H|[H|[H|[H|H]]]]].
    - left. exists (128*(i+j)). lia.
    - left. exists (128*(i+j)-1). lia.
    - left. exists (128*(i+j)+1). lia.
    - right. exists (4*j). lia.
    - right. exists (4*j+2). lia.
    - right. exists (4*j-2). lia. }
  destruct A as [[k K]|[k K]].
  - left. rewrite K. apply Z.mod_mul. lia.
  - right. now rewrite K, octant_period.
Qed.

(** A slot is a split into two lists of ordinary turns. Check both
    endpoints of the list too. No bound on intervening glances. *)
Definition blocked table h ns r :=
  match query ns r with
  | Some y => negb (((y-h) mod 512 =? 0) || octant table y)
  | None => true end.
Fixpoint every_slot table h ns r :=
  blocked table h ns r &&
  match ns with
  | [] => true
  | n::tail => every_slot table (bounce n h) tail r
  end.
Lemma block_slot table h ns r : every_slot table h ns r = true ->
  signed_yaw r -> forall pre post x s, ns = pre++post ->
    sequence pre h x -> octant table s = true ->
    ~ sequence post (slide x s) r.
Proof.
  intros A R pre post x s L P S Q. subst ns. revert A.
  induction P as [|n tail a b c [G E] T IH].
  - intro C. change (every_slot table h post r = true) in C.
    assert (D : blocked table h post r = true).
    { destruct post; cbn [every_slot] in C; now apply andb_true_iff in C as [C _]. }
    apply (any_target _ _ _ (proj1 (short_spec _)) R) in Q.
    change (query post r = Some (slide h s)) in Q. unfold blocked in D. rewrite Q in D.
    apply negb_true_iff in D. apply orb_false_iff in D as [U V].
    apply Z.eqb_neq in U. destruct (discrete _ h _ S) as [K|K].
    + exact (U K).
    + rewrite K in V. discriminate.
  - intro C. cbn [app every_slot] in C. apply andb_true_iff in C as [_ C].
    rewrite E in C. now apply IH.
Qed.
Definition excluded table := forall r, In r [20560;20566;20571;20575] ->
  forall pre post x s, positive_line = pre++post ->
    sequence pre (-7498) x -> octant table s = true ->
    ~ sequence post (slide x s) r.
Definition slots table :=
  forallb (every_slot table (-7498) positive_line) [20560;20566;20571;20575] = true.
Lemma checked_slots t : slots t -> excluded t.
Proof.
  unfold slots,excluded. rewrite forallb_forall. intros F r H.
  apply block_slot. exact (F r H).
  cbn in H. unfold signed_yaw. lia.
Qed.

Definition discrete_boundary :=
  slide_calls = true /\
  (forall table h s, octant table s = true ->
    (slide h s - h) mod 512 = 0 \/ octant table (slide h s) = true) /\
  excluded jp_atan /\ excluded us_atan /\
  octant jp_atan 24864 = true /\ slide (-7498) 24864 = -7904 /\
  forward positive_line (-7904) = Some 20562.
Lemma discrete_checked : discrete_boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [exact discrete|].
  destruct both_checked as [_ [_ [_ T]]]. rewrite <- T.
  assert (B : excluded jp_atan) by (apply checked_slots; vm_compute; reflexivity).
  split; [exact B|]. split; [exact B|]. vm_compute. repeat split; reflexivity.
Qed.

Definition boundary := discrete_boundary.
Theorem checked : boundary.
Proof. exact discrete_checked. Qed.
End YawCosts.
Theorem yaw_costs_checked : YawCosts.boundary.
Proof. exact YawCosts.checked. Qed.
