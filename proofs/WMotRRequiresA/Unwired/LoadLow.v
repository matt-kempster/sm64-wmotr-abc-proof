(* LoadLow.v -- the two places where a load would break FfWorld.world_data (so TurnRow.turn_ter would be false) are outside LidPlace.places: *)
(*   lid_low, lid_not_low     a live lid 30 under its home at clock 30: no slab holds that floor; LidPlace.prog says 15   *)
(*   box_high, box_not_high   a box's reused transform built 240 over its home: no slab; LidPlace.boxT says at home      *)
(*   lid_fine, box_fine       the places allowed: every floor is in a slab of its own                                   *)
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
Theorem lid_low : forall x y z, In (x, y, z) ObjWorld.cannon_lid_xyz -> forall S, In S dyn_floors -> ~ in_slab S x z (IZR (y - 30)).
Proof. intros x y z I. exact (none_ok _ _ _ (proj1 (forallb_forall _ _) low_vm _ I)). Qed.
Theorem lid_not_low : forall m Ob oo x y, LidPlace.posf m Ob oo 1 (y - 30) (y - 30) -> ~ LidPlace.prog m Ob oo x y 30.
Proof.
  intros m Ob oo x y (g & Lg & G1 & G2) (_ & (f & Lf & F1 & F2)). rewrite Lg in Lf. injection Lf as ->.
  rewrite minus_IZR in G2. change (Z.min 30 30) with 30 in F2. rewrite F2 in G2. lra.
Qed.

Definition box_tops : list Z := map (fun t => 2 * tri_ylo t) (filter is_floor (parse (shorts box_init))).
Lemma high_vm : forallb (fun p => let '(x, y, z) := p in forallb (fun d => none x z (y + 240 + d)) box_tops) ObjWorld.box_xyz = true /\ box_tops <> [].
Proof. split; [ vm_compute; reflexivity | vm_compute; discriminate ]. Qed.
Theorem box_high : forall x y z, In (x, y, z) ObjWorld.box_xyz -> forall d S, In d box_tops -> In S dyn_floors -> ~ in_slab S x z (IZR (y + 240 + d)).
Proof.
  intros x y z I d S Id. exact (none_ok _ _ _ (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) (proj1 high_vm) _ I) d Id) S).
Qed.
Theorem box_not_high : forall x y z c, c 1 = y + 240 -> ~ LidPlace.boxT x y z c.
Proof. intros x y z c E H. unfold LidPlace.boxT in H. lia. Qed.
Lemma bfine_vm : forallb (fun p => let '(x, y, z) := p in forallb (fun d => existsb (fun S => in_z S x z (y + d)) dyn_floors) box_tops) ObjWorld.box_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Theorem box_fine : forall x y z d, In (x, y, z) ObjWorld.box_xyz -> In d box_tops -> exists S, In S dyn_floors /\ in_slab S x z (IZR (y + d)).
Proof.
  intros x y z d I Id. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) bfine_vm _ I) d Id) as Q. cbv beta in Q.
  apply existsb_exists in Q as (S & IS & Q). exists S. split; [ exact IS | apply in_z_iff; exact Q ].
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
