(* LoadFlip.v -- TurnRow.turn_ter is false at a lid whose `transform` is a mirror image: LidPlace.p_thr takes any matrix with SurfXf.mat, *)
(* mat at c 3 = 1 only bounds the entries and rules out tilt (upright), and diag(1, 1, -1) passes.  A frame that did not draw the lid     *)
(* loads with it, both triangles face down, and the lid becomes a ceiling where WMotR has none (SquishData.sq_data).                    *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Integers Floats.
From SM64.Generated Require math_util.
From compcert Require Import AST.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel SquishGap SurfFloat.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Definition in_z (S : slab) (x z h : Z) : bool := (s_x0 S <=? x) && (x <=? s_x1 S) && (s_z0 S <=? z) && (z <=? s_z1 S) && (s_y0 S <=? h) && (h <=? s_y1 S).
Lemma flip_vm : forallb (fun p => let '(x, y, z) := p in forallb (fun S => negb (in_z S x z y)) dyn_ceils) ObjWorld.cannon_lid_xyz = true.
Proof. vm_compute. reflexivity. Qed.
Theorem lid_no_ceil : forall x y z S, In (x, y, z) ObjWorld.cannon_lid_xyz -> In S dyn_ceils -> ~ in_slab S x z (IZR y).
Proof.
  intros x y z S I J ((A & B) & (C & D) & (E & F)). apply le_IZR in E, F.
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) flip_vm _ I) S J) as Q. cbv beta in Q. apply negb_true_iff in Q.
  assert (T : in_z S x z y = true) by (unfold in_z; rewrite !andb_true_iff, !Z.leb_le; tauto). rewrite T in Q. discriminate Q.
Qed.
(* what repairs it: every matrix the code builds at pitch and roll 0 is a turn by a table angle, whose sine or cosine is at least 11/16 *)
Definition far (f : float32) : bool := Float32.cmp Cge f (Float32.of_bits (Int.repr 1060110336)) || Float32.cmp Cle f (Float32.neg (Float32.of_bits (Int.repr 1060110336))).
Definition fl (d : init_data) : float32 := match d with Init_float32 f => f | _ => Float32.zero end.
Definition sin_t : list init_data := gvar_init math_util.v_gSineTable.
Lemma turn_vm : length sin_t = 5120%nat /\ forallb (fun p => far (fl (fst p)) || far (fl (snd p))) (combine (firstn 4096 sin_t) (skipn 1024 sin_t)) = true.
Proof. vm_compute. split; reflexivity. Qed.
