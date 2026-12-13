(** Recover the front coefficients from the generated vertices. An
    integer axis-aligned triangle does not always normalize to exactly 1.
    In particular lines 893 and 894 produce different binary32 values. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import AST Floats Integers.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource.
Import PSSMesh ListNotations.
Local Open Scope Z_scope.

Module FrontData.

Definition same x y := Int.eq (Float32.to_bits x) (Float32.to_bits y).
Definition mul_i x i := Float32.mul x (single_int i).
Definition fac (t : triangle) :=
  let '(x,y,z) := normal t in
  let square := fun a => mul_i (single_int a) a in
  let length := Float32.sqrt
    (Float32.add (Float32.add (square x) (square y)) (square z)) in
  Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single length)).

Definition coefficients (d : list init_data) (line : Z) (u w k : float32) :=
  match face d line with
  | Some t =>
    let '(a,b,c) := fst (fst t) in
    let '(x,y,z) := normal t in
    let scale := fac t in
    let i := mul_i scale x in let j := mul_i scale y in let l := mul_i scale z in
    let origin := Float32.neg
      (Float32.add (Float32.add (mul_i i a) (mul_i j b)) (mul_i l c)) in
    same i u && same j (single_int 0) && same l w && same origin k
  | None => false
  end.

(** Check a side triangle with two vertices at the leading Z and
    the third behind them. There is no implication that it pushes
    every Mario crossing that Z. *)
Definition side d line x z (increasing : bool) :=
  match face d line with
  | Some ((a,_,p),(b,_,q),(c,_,r)) =>
    let beyond := fun n => if increasing then z <? n else n <? z in
    let edge := fun s t u => (s =? z) && (t =? z) && beyond u in
    (a =? x) && (b =? x) && (c =? x) &&
      (edge p q r || edge q r p || edge r p q)
  | None => false
  end.

Definition fronts d :=
  forallb (fun i => coefficients d i (single_int 0) (single_int (-1)) (single_int (-1778)))
    [766;767;768;769] &&
  forallb (fun i => coefficients d i (single_int 0) (single_int 1) (single_int 1668))
    [1667;1671;1687;1688] &&
  coefficients d 893 (single_int 0) (single_int 1) (single_int 2810) &&
  coefficients d 894 (single_int 0) (word 1065353215) (word 1160749055) &&
  forallb (fun i => coefficients d i (word 1008668539) (word 1065352426) (word 1160658048))
    [881;882] &&
  side d 770 (-5845) (-1778) true &&
  side d 890 2275 (-2810) false &&
  side d 1661 2275 (-1668) false && side d 1689 1456 (-1668) false &&
  match face d 1050 with
  | Some ((1449,_, -4029),(1456,_, -2810),(1456,_, -2810)) => true
  | _ => false
  end.

(** Adjacent test values only for the two non-unit Z coefficients.
    The oblique query fixes X at the supplied first landing. *)
Definition rejected (right : bool) v :=
  let '(a,z,b,k) := if right then
    (Float32.mul (word 1008668539) (word 1158561791),
      word 3308027932, word 1065352426, word 1160658048)
    else (single_int 0, single_int (-2760), word 1065353215, word 1160749055) in
  let z' := Float32.add z (Float32.div (Float32.neg v) (single_int 4)) in
  let d := Float32.add (Float32.add a (Float32.mul b z')) k in
  Float32.cmp Clt d (single_int (-50)) || Float32.cmp Cgt d (single_int 50).

Definition boundary_checks :=
  fronts (gvar_init us_pss_collision.v_pss_seg7_collision) = true /\
  fronts (gvar_init jp_pss_collision.v_pss_seg7_collision) = true /\
  rejected false (AxisSpeed.last WestEntrance) = false /\
  rejected false (beyond WestEntrance) = true /\
  rejected true (word 1137181359) = false /\ rejected true (word 1137181360) = true.

Theorem checked : boundary_checks.
Proof. unfold boundary_checks. repeat split; vm_compute; reflexivity. Qed.
End FrontData.
