(* ======================================================================= *)
(* BoxCells.v -- which of the two wall cells of HoldMore a box's triangles   *)
(* reach (SurfRead.near's 224, add_surface's margin 50): the strip's (12, 11) *)
(* only from the box at (3600, -2480, 5440), the entry's (7, 7) only from    *)
(* the wing cap box at (-400, 1960, -120).  The first is not real: the mesh  *)
(* reaches 208, and then z >= 5232 keeps to cell 13; near says less.         *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfAdd SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SurfFull SurfPut.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Lemma cpos_in : forall v, -24000 <= v <= 24000 -> cpos v = Z.max 0 (v + 8192).
Proof. intros v H. unfold cpos. f_equal. apply w16_id. unfold s16. lia. Qed.
Lemma lci_ge : forall a v, -24000 <= v <= 24000 -> a <= v -> (a + 8142) / 1024 <= lci v.
Proof. intros a v R H. unfold lci. rewrite (cpos_in v R). destruct (Z.ltb_spec (Z.max 0 (v + 8192) mod 1024) 50); Z.to_euclidean_division_equations; lia. Qed.
Lemma uci_le : forall b v, -24000 <= v <= 24000 -> -8000 <= b -> v <= b -> uci v <= (b + 8242) / 1024.
Proof. intros b v R B H. unfold uci. rewrite (cpos_in v R). destruct (Z.ltb_spec 974 (Z.max 0 (v + 8192) mod 1024)); Z.to_euclidean_division_equations; lia. Qed.
Lemma box_in : forall x y z, In (x, y, z) ObjWorld.box_xyz -> -8192 <= x <= 8192 /\ -8192 <= z <= 8192.
Proof. intros x y z I. vm_compute in I. repeat (destruct I as [E | I]; [ injection E as <- <- <-; lia | ]). destruct I. Qed.
Theorem box_cells : forall x y z c t cx cz, In (x, y, z) ObjWorld.box_xyz -> c 0 = x -> c 2 = z -> c 3 = 1 -> nears c t -> spans t cx cz ->
  (cx = 11 /\ cz = 12 -> (x, y, z) = (3600, -2480, 5440)) /\ (cx = 7 /\ cz = 7 -> (x, y, z) = (-400, 1960, -120)).
Proof.
  intros x y z c t cx cz I E0 E2 E3 ((X1 & _ & Z1) & (X2 & _ & Z2) & (X3 & _ & Z3)) (_ & _ & (Sx1 & Sx2) & (Sz1 & Sz2)).
  unfold near in *. rewrite E3 in *. rewrite E0 in X1, X2, X3. rewrite E2 in Z1, Z2, Z3. clear E0 E2 E3.
  destruct (box_in x y z I) as (Bx & Bz).
  pose proof (lci_ge (x - 224) (min3 (tx1 t) (tx2 t) (tx3 t)) ltac:(unfold min3; lia) ltac:(unfold min3; lia) : _ <= lci (min3 (tx1 t) (tx2 t) (tx3 t))) as A1.
  pose proof (uci_le (x + 225) (max3 (tx1 t) (tx2 t) (tx3 t)) ltac:(unfold max3; lia) ltac:(lia) ltac:(unfold max3; lia) : uci (max3 (tx1 t) (tx2 t) (tx3 t)) <= _) as A2.
  pose proof (lci_ge (z - 224) (min3 (tz1 t) (tz2 t) (tz3 t)) ltac:(unfold min3; lia) ltac:(unfold min3; lia) : _ <= lci (min3 (tz1 t) (tz2 t) (tz3 t))) as A3.
  pose proof (uci_le (z + 225) (max3 (tz1 t) (tz2 t) (tz3 t)) ltac:(unfold max3; lia) ltac:(lia) ltac:(unfold max3; lia) : uci (max3 (tz1 t) (tz2 t) (tz3 t)) <= _) as A4.
  assert (B : (x - 224 + 8142) / 1024 <= cx <= (x + 225 + 8242) / 1024 /\ (z - 224 + 8142) / 1024 <= cz <= (z + 225 + 8242) / 1024) by lia.
  clear - I B. vm_compute in I.
  repeat (destruct I as [E | I]; [ injection E as <- <- <-; cbn [Z.add Z.sub] in B; vm_compute Z.div in B; split; first [ intros _; reflexivity | intros; exfalso; lia ] | ]).
  destruct I.
Qed.
