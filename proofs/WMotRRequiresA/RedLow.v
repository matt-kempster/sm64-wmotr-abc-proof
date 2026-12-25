(* ======================================================================= *)
(* RedLow.v -- an object based at y >= 2957 with down offset 0 is not in    *)
(* vertical contact with Mario (GOAL 2, TRUST 0.3; 2026-12-24).             *)
(*   Mario's object has y <= 2796 and hitbox height <= 160 (mario_hb, a     *)
(*   clause of obj_w), so his top is at most rnd(2956); red coin #2 stands  *)
(*   at 3140.  CollWalk.partner_nc2 uses it to prove ObjWorld.mc2_ok's new  *)
(*   list entries: the collision pass never puts coin #2 on Mario's list.   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Memory.
From Flocq Require Import Binary Raux Zaux Defs Generic_fmt.
From SM64.Proofs Require Import HeightInvariant HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
Import WMotRWorld.PoleContact.
Local Open Scope R_scope.

(* 2026-12-24: the same bound at red coin #2's base 3140 (down offset 0) *)
Lemma high_apart2 : forall y h b, F32 y = true -> F32 h = true -> -11000 <= R2 y <= 2796 -> 0 <= R2 h <= 160 ->
  (2957 <= b <= 16777216)%Z ->
  Float32.cmp Cgt (Float32.sub (Float32.of_int (Int.repr b)) Float32.zero)
    (Float32.add h (Float32.sub y Float32.zero)) = true.
Proof.
  intros y h b Fy Fh Hy Hh Hb.
  destruct (f32_ofint b ltac:(lia)) as (Vb & Fb).
  rewrite (sub_zero_r _ Fb), (sub_zero_r _ Fy).
  destruct (mario_top y h Fy Fh Hy Hh) as (V & F & _).
  apply cmp_gt_true; [ exact Fb | exact F | ].
  destruct (f32_ofint 2956 ltac:(lia)) as (V2 & _).
  assert (R : rnd (R2 h + R2 y) <= 2956).
  { rewrite <- V2, <- (rnd_B2R (Float32.of_int (Int.repr 2956))). apply rnd_mono. rewrite V2. lra. }
  rewrite V, Vb.
  assert (B : 2957 <= IZR b) by (apply IZR_le; lia). lra.
Qed.

(* an object at y = b >= 2957 with down offset 0 is not in contact with Mario *)
Lemma contact_not_high : forall m mb mo cb co b, (2957 <= b <= 16777216)%Z ->
  obj_contact m mb mo cb co -> mario_hb m mb mo ->
  Mem.load Mfloat32 m cb (co + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero) ->
  Mem.load Mfloat32 m cb (co + O_POSY) <> Some (f32z b).
Proof.
  intros m mb mo cb co b Hb (y1 & d1 & h1 & y2 & d2 & h2 & (A1 & A2 & A3) & (B1 & B2 & B3) & C1 & C2)
    (y & h & Ly & Fy & Hy & Ld & Lh & Fh & Hh) D Py.
  rewrite A1 in Ly. injection Ly as <-. rewrite A2 in Ld. injection Ld as ->.
  rewrite A3 in Lh. injection Lh as <-.
  rewrite B1 in Py. injection Py as ->. rewrite B2 in D. injection D as ->.
  rewrite (high_apart2 y1 h1 b Fy Fh Hy Hh Hb) in C2. discriminate C2.
Qed.
