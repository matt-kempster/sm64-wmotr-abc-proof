(** The west end of wall 1136. The two signed line tests below use
    actual mesh edge vectors in XZ, not unit normals. The conclusion
    concerns the intended ground probe BEFORE either wall push. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed EarlyGround.
Import PSSMesh ListNotations.
Module SlideCorner.

Local Open Scope Z_scope.
Definition x0 (i:int) := Int.eq i Int.zero.
Definition upper (resolve next:ident) (height:Z) (r:float32) (s:statement) :=
  match s with
  | Scall _ (Evar id _) [Etempvar buf _; Econst_single h _; Econst_single radius _] =>
      Pos.eqb id resolve && Pos.eqb buf next &&
      Int.eq (Float32.to_bits h) (Int.repr height) &&
      Int.eq (Float32.to_bits radius) (Float32.to_bits r)
  | _ => false
  end.
Definition jp_calls :=
  let s := fn_body jp_mario_step.f_perform_ground_step in
  occurs (ground_store_at x0 jp_mario_step._pos jp_mario_step._vel
     jp_mario_step._intendedPos jp_mario_step._floor jp_mario_step._normal jp_mario_step._y) s &&
  occurs (upper jp_mario_step._resolve_and_return_wall_collisions jp_mario_step._nextPos
          1114636288 (single_int 50)) (fn_body jp_mario_step.f_perform_ground_quarter_step).
Definition us_calls :=
  let s := fn_body us_mario_step.f_perform_ground_step in
  occurs (ground_store_at x0 us_mario_step._pos us_mario_step._vel
     us_mario_step._intendedPos us_mario_step._floor us_mario_step._normal us_mario_step._y) s &&
  occurs (upper us_mario_step._resolve_and_return_wall_collisions us_mario_step._nextPos
          1114636288 (single_int 50)) (fn_body us_mario_step.f_perform_ground_quarter_step).
Definition source := ground_source && jp_calls && us_calls.
Lemma syntax : source = true.
Proof. unfold source. rewrite ground_source_checked. vm_compute. reflexivity. Qed.

Definition c : point := (-6564,-3740,-3761).
Definition top : point := (-6564,-3638,-3761).
Definition west : point := (-6841,-3788,-2797).
Definition east : point := (-5790,-3590,-4473).
Definition joined d p q r :=
  face d 1128 = Some (p,q,(-6841,-3890,-2797)) /\
  face d 1129 = Some (p,top,q) /\
  face d 1136 = Some (r,top,p) /\
  face d 1135 = Some (r,(-5790,-3487,-4473),top).
Lemma jp : joined EarlyGround.jp c west east.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma us : joined EarlyGround.us c west east.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Open Scope R_scope.
Definition probe p n v :=
  Float32.add p (Float32.mul n (Float32.div v (single_int 4))).
Lemma round_lower y k :
  (-8192 <= k <= 8192)%Z -> IZR k <= y -> IZR k <= rn y.
Proof.
  intros K L. destruct (exact_int k K) as [E _].
  rewrite <- E in *. rewrite <- rn_repr at 1. apply rn_le. assumption.
Qed.

(** Budget one unit of rounding slack per coordinate by rounding down
    to an exactly representable integer below the binary32 sum. *)
Lemma component p n v k :
  finite32 p -> finite32 n -> finite32 v ->
  -7500 <= real32 p <= -3000 -> 0 < real32 n < 1 ->
  (0 <= k <= 100)%Z -> -(4 * IZR k) <= real32 v ->
  finite32 (probe p n v) /\ real32 p - IZR k - 1 < real32 (probe p n v).
Proof.
  intros P N V X H K D. pose proof huge_size.
  destruct (quarter _ V) as [Fq [Q Bq]].
  destruct (PSSGround.product _ _ N H Fq Bq) as [Fm [M Bm]].
  destruct (add_small p _ 2 P Fm ltac:(lia) ltac:(lra)) as [Fa [A _]].
  unfold probe. split; [exact Fa|]. rewrite A,M,Q.
  assert (R : - IZR k <= rn (real32 v / 4)).
  { rewrite <- opp_IZR. apply round_lower; [lia|rewrite opp_IZR; lra]. }
  assert (B : - IZR k <= rn (real32 n * rn (real32 v / 4))).
  { assert (0 <= IZR k) by (apply IZR_le;lia).
    rewrite <- opp_IZR. apply round_lower; [lia|rewrite opp_IZR; nra]. }
  destruct (archimed (real32 p)) as [U T].
  assert (I : (-7500 <= up (real32 p) <= -2999)%Z).
  { split; apply le_IZR; simpl; lra. }
  apply Rlt_le_trans with (r2:=IZR (up (real32 p) - 1 - k)).
  - rewrite !minus_IZR. simpl. lra.
  - apply round_lower; [lia|rewrite !minus_IZR; simpl; lra].
Qed.

Definition ax (p:point) := fst (fst p).
Definition az (p:point) := snd p.
Definition line (p q:point) x z :=
  IZR (az q - az p) * (x - IZR (ax p)) - IZR (ax q - ax p) * (z - IZR (az p)).
(** The wall log also gives the actual ground probe before its first
    push. At most 80 units toward decreasing Z requires more than
    27.75 toward the west to go past the end of the western wall. *)
Definition crossing p q :=
  forall x z X Zp,
    49000 <= line p q x z -> z - Zp <= 80 -> Zp <= IZR (az p) ->
    (X <= IZR (ax p) -> 111 < 4*(x-X)) /\
    (x - X <= 16 -> IZR (ax p) + 11 < X) /\
    (50150 <= line p q x z -> z - Zp <= 78 ->
       (X <= IZR (ax p) -> 59 < 2*(x-X)) /\
       (x - X <= 22 -> 15 < 2*(X - IZR (ax p)))).
Lemma corner : crossing c west.
Proof.
  intros x z X Zp H D R.
  change (49000 <= 964 * (x - -6564) - -277 * (z - -3761)) in H.
  change (Zp <= -3761) in R.
  change ((X <= -6564 -> 111 < 4*(x-X)) /\
          (x-X <= 16 -> -6564 + 11 < X) /\
          (50150 <= 964 * (x - -6564) - -277 * (z - -3761) -> z - Zp <= 78 ->
             (X <= -6564 -> 59 < 2*(x-X)) /\
             (x-X <= 22 -> 15 < 2*(X - -6564)))).
  split; [intros; lra|]. split; [intros; lra|].
  intros. split; intros; lra.
Qed.

Definition bound d :=
  exists p q r, joined d p q r /\ crossing p q /\
  forall x z n vx vz,
    finite32 x -> finite32 z -> finite32 n -> finite32 vx -> finite32 vz ->
    -7500 <= real32 x <= -3000 -> -7500 <= real32 z <= -3000 ->
    0 < real32 n < 1 ->
    IZR (az p) <= real32 z -> 49000 <= line p q (real32 x) (real32 z) ->
    -96 <= real32 vx -> -336 <= real32 vz ->
    let X := probe x n vx in let Zp := probe z n vz in
    finite32 X /\ finite32 Zp /\
    (real32 Zp <= IZR (az p) ->
      IZR (ax p) + 1 < real32 X /\ -48000 < - line p r (real32 X) (real32 Zp)).
Lemma safe d : joined d c west east -> bound d.
Proof.
  intro H. exists c,west,east. split; [exact H|]. split; [exact corner|].
  intros x z n vx vz X Zp N V W L R T Start Wall A B.
  destruct (component x n vx 24 X N V L T ltac:(lia) ltac:(lra)) as [Fx Dx].
  destruct (component z n vz 84 Zp N W R T ltac:(lia) ltac:(lra)) as [Fz Dz].
  split; [exact Fx|]. split; [exact Fz|].
  change (-3761 <= real32 z) in Start.
  change (49000 <= 964 * (real32 x - -6564) - -277 * (real32 z - -3761)) in Wall.
  change (real32 (probe z n vz) <= -3761 ->
    -6564 + 1 < real32 (probe x n vx) /\
    -48000 < - (-712 * (real32 (probe x n vx) - -6564) - 774 * (real32 (probe z n vz) - -3761))).
  intros. split; lra.
Qed.

Definition boundary := source = true /\ bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof. exact (conj syntax (conj (safe _ jp) (safe _ us))). Qed.
End SlideCorner.
