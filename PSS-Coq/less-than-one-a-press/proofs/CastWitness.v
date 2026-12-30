(** An early coordinate for a Wii VC comparison. The base calculation
    comes from the PSS mesh and loader checks. The alternate conversion
    is a test hypothesis only. No Wii execution is assumed. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import Floats Integers AST.
From PSS.Proofs Require Import Mesh Source GroundSource RailGate GroundSpeed
 FloorWindow Brake868 EarlyGround Height868 StaticGap Plane32 Headroom
 PinLastWall RemoteSlide.
Import PSSMesh.
Module CastWitness.
Module E:=EarlyGround.
Module B:=Brake868.
Module D:=StaticGap.
Module P:=Plane32.
Local Open Scope Z_scope.
Definition slope : triangle := ((2872,6098,-5119),(3072,6144,-5119),(3072,6144,-6143)).
Definition road := PinLastWall.end_floor.
Definition faces d := D.is_face D.upward d 105 slope /\ D.is_face D.upward d 858 road.
Lemma loaded : faces E.jp /\ faces E.us.
Proof.
 unfold faces,D.is_face.
 split; split; (split;[lia|split;vm_compute;reflexivity]).
Qed.
Definition cells :=
 PSSWindow.passes 3033 (-5631) slope /\ PSSWindow.passes 3067 (-5631) slope /\
 PSSWindow.passes 2000 (-2778) road /\ PSSWindow.passes 1494 (-2785) road.
Lemma inside : cells.
Proof. unfold cells,PSSWindow.passes,slope,road,PinLastWall.end_floor,PSSWindow.det.
 cbn beta iota zeta. lia. Qed.

Definition quotient (t:triangle) :=
 let '(a,b,c):=normal t in
 let sq := fun i => Float32.mul (single_int i) (single_int i) in
 let len:= Float32.sqrt (Float32.add (Float32.add (sq a) (sq b)) (sq c)) in
 Float.div (Float.of_single (single_int 1)) (Float.of_single len).
Definition bits f w := Int.eq (Float32.to_bits f) (Int.repr w).
(** At these positive finite quotients the strict bracketing and successor
    check identify the adjacent lower float, with no rounding-mode change
    to the subsequent operations. *)
Definition bracket t w :=
 let d:=quotient t in let a:=word w in let b:=word (w+1) in
 Float.cmp Clt (Float.of_single a) d && Float.cmp Clt d (Float.of_single b) &&
 bits (PSSGround.following a) (w+1) && bits (Float.to_single d) (w+1).
Definition with_scale (t:triangle) w :=
 let '(p,_,_):=t in let '(a,b,c):=normal t in
 let unit:=fun n=>Float32.mul (single_int n) (word w) in
 let dot:=fun i j=>Float32.mul (unit i) (single_int j) in
 P.plane (unit a) (unit b) (unit c)
  (Float32.neg (Float32.add (Float32.add (dot a (B.px p)) (dot b (B.y p))) (dot c (B.z p)))).
Definition h t := P.at_height (P.make t).
Definition other t w := P.at_height (with_scale t w).
Definition heights :=
 bits (h slope 3033 (-5631)) 1170192444 &&
 bits (other slope 916433870 3033 (-5631)) 1170192446 &&
 bits (h slope 3067 (-5631)) 1170208460 &&
 bits (other slope 916433870 3067 (-5631)) 1170208462.
Definition flips :=
 let leaves:=RemoteSlide.high in
 negb (leaves (word 3303422420) (h road 2000 (-2778))) &&
 leaves (word 3303422420) (other road 896838314 2000 (-2778)) &&
 leaves (word 3303428141) (h road 1494 (-2785)) &&
 negb (leaves (word 3303428141) (other road 896838314 1494 (-2785))).
Definition check := bracket slope 916433870=true /\ bracket road 896838314=true /\
 heights=true /\ flips=true.
Lemma measured : check.
Proof. unfold check. repeat match goal with |- _ /\ _ => split end. all: vm_compute;reflexivity. Qed.
Definition boundary := ground_source=true /\ Height868.wiring=true /\ Headroom.code /\
 E.drop_guards=true /\ faces E.jp /\ faces E.us /\ cells /\ check.
Theorem checked : boundary.
Proof.
 exact (conj ground_source_checked (conj Height868.wiring_ok (conj Headroom.code_ok
 (conj E.drop_guards_ok (conj (proj1 loaded) (conj (proj2 loaded) (conj inside measured))))))).
Qed.
End CastWitness.
Theorem cast_witness_checked : CastWitness.boundary.
Proof. exact CastWitness.checked. Qed.
