(* LoadLow.v -- a load at a place LidPlace.places allows and the game never reaches breaks FfWorld.world_data, *)
(* so TurnRow.turn_ter is false there: *)
(*   lid_low    LidPlace.prog lets a live lid at clock 30 stand 30 under its home (the code goes down half a unit an update, so 15) *)
(*   box_high   LidPlace.boxW lets the transform a box's load reuses (throwMatrix not NULL) be built up to 240 over its home *)
(*              (the only builder is that load, in action 2, where the box is at home) *)
(*   lid_fine   down to 15 under home the lid's floor is in a slab of its own *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values Memory.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel SquishGap.
From SM64.Proofs.WMotRRequiresA Require Import SurfFloat.
From SM64.Proofs.WMotRRequiresA Require ObjWorld LidPlace.
Import ListNotations.
Local Open Scope Z_scope.

Definition in_z (S : slab) (x z h : Z) : bool := (s_x0 S <=? x) && (x <=? s_x1 S) && (s_z0 S <=? z) && (z <=? s_z1 S) && (s_y0 S <=? h) && (h <=? s_y1 S).
Lemma in_z_iff : forall S x z h, in_slab S x z (IZR h) <-> in_z S x z h = true.
Proof.
  intros S x z h. unfold in_slab, in_z. rewrite !andb_true_iff, !Z.leb_le. split.
  - intros ((A & B) & (C & D) & (E & F)). apply le_IZR in E, F. tauto.
  - intros (((((A & B) & C) & D) & E) & F). split; [ lia | split; [ lia | split; apply IZR_le; assumption ] ].
Qed.
Definition none (x z h : Z) : bool := forallb (fun S => negb (in_z S x z h)) dyn_floors.
Lemma none_ok : forall x z h, none x z h = true -> forall S, In S dyn_floors -> ~ in_slab S x z (IZR h).
Proof. intros x z h N S I Q. apply in_z_iff in Q. pose proof (proj1 (forallb_forall _ _) N S I) as K. cbv beta in K. rewrite Q in K. discriminate K. Qed.

Lemma low_vm : forallb (fun p => let '(x, y, z) := p in none x z (y - 30)) ObjWorld.cannon_lid_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Theorem lid_low : forall x y z, In (x, y, z) ObjWorld.cannon_lid_xyz ->
  (forall m Ob oo, LidPlace.posf m Ob oo 0 x x -> LidPlace.posf m Ob oo 1 (y - 30) (y - 30) -> LidPlace.prog m Ob oo x y 30)
  /\ forall S, In S dyn_floors -> ~ in_slab S x z (IZR (y - 30)).
Proof.
  intros x y z I. split; [ | exact (none_ok _ _ _ (proj1 (forallb_forall _ _) low_vm _ I)) ].
  intros m Ob oo (f & Lf & F1 & F2) (g & Lg & G1 & G2). split.
  - exists f. replace (x + 4 * Z.max 0 (30 - 30)) with x by lia. exact (conj Lf (conj F1 F2)).
  - exists g. split; [ exact Lg | split; [ exact G1 | ] ]. split; [ exact (proj1 G2) | ].
    eapply Rle_trans; [ exact (proj2 G2) | apply IZR_le; lia ].
Qed.

Definition box_tops : list Z := map (fun t => 2 * tri_ylo t) (filter is_floor (parse (shorts box_init))).
Lemma high_vm : forallb (fun p => let '(x, y, z) := p in forallb (fun d => none x z (y + 240 + d)) box_tops) ObjWorld.box_xyz = true /\ box_tops <> [].
Proof. split; [ vm_compute; reflexivity | vm_compute; discriminate ]. Qed.
Theorem box_high : forall x y z, In (x, y, z) ObjWorld.box_xyz ->
  (forall c, c 0 = x -> c 1 = y + 240 -> c 2 = z -> c 3 = 1 -> LidPlace.boxW x y z c)
  /\ forall d S, In d box_tops -> In S dyn_floors -> ~ in_slab S x z (IZR (y + 240 + d)).
Proof.
  intros x y z I. split; [ intros c A B C D; unfold LidPlace.boxW; lia | ].
  intros d S Id. exact (none_ok _ _ _ (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 high_vm) _ I) d Id) S).
Qed.

Lemma fine_vm : forallb (fun p => let '(x, y, z) := p in existsb (fun S => in_z S x z y && in_z S x z (y - 15)) dyn_floors) ObjWorld.cannon_lid_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Theorem lid_fine : forall x y z h, In (x, y, z) ObjWorld.cannon_lid_xyz -> y - 15 <= h <= y -> exists S, In S dyn_floors /\ in_slab S x z (IZR h).
Proof.
  intros x y z h I H. pose proof (proj1 (forallb_forall _ _) fine_vm _ I) as Q. cbv beta iota in Q.
  apply existsb_exists in Q as (S & IS & Q). apply andb_prop in Q as (A & B). exists S. split; [ exact IS | ].
  apply in_z_iff in A, B. destruct A as (A1 & A2 & A3 & A4), B as (_ & _ & B3 & B4). split; [ exact A1 | split; [ exact A2 | ] ].
  split; [ eapply Rle_trans; [ exact B3 | apply IZR_le; lia ] | eapply Rle_trans; [ apply IZR_le | exact A4 ]; lia ].
Qed.
