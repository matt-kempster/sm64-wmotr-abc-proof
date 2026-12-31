(** A barrier across both sides of the lower road, after the box break.
    The map calculations use the full JP and US collision lists. The
    dynamics theorem below is conditional on ordinary ground motion. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary.
From compcert Require Import AST Floats Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FrontData SlideSpeed T11Facing EastTurn RoryCosine SkipGround Plane32
 InsideRail StaticGap ClimbRoad ClimbPeak Uphill Oblique982 RoryArch.
Import PSSMesh ListNotations.
Module ClimbBarrier.
Module E := EarlyGround.
Module B := Brake868.
Module G := SkipGround.
Module P := Plane32.
Module D := StaticGap.
Module F := T11Facing.
Local Open Scope Z_scope.

(** The wall equations use exact integer edges. Divisors are rounded
    lengths, not the game's normalization. All clearance allowances
    in the movement theorem refer to these explicit coordinates. *)
Definition walls d :=
 forallb (fun id => match B.decode d (id-683) with
 | Some t =>
   let f := if id <? 1100 then G.plane 563 137 0 else G.plane 964 277 0 in
   let c := if id <? 1100 then -3635356 else -7369493 in
   InsideRail.wall t && (B.low f t =? c) && (B.high f t =? c)
 | None => false end) [1066;1067;1128;1129].
Definition push arc dirs t :=
 let '(x,_,z):=normal t in
 let unit:=FrontData.mul_i (FrontData.fac t) in
 let gain:=Float32.mul (single_int 10) (speed32 (unit x) (unit z)) in
 match EastTurn.surface_yaw arc t with
 | Some a => match nth_error dirs (RoryCosine.bin a) with
   | Some (Init_float32 sx,Init_float32 cz) =>
     Some (Float32.mul gain sx,Float32.mul gain cz)
   | _ => None end
 | None => None end.
Definition east_far t :=
 (89*580+3635356-164*2925 <=? B.low (G.plane (-563) 27 0) t).
Definition west_far t :=
 (89*1003-7369493+170*2960 <=? B.low (G.plane 964 107 0) t).
Definition finite := is_finite 24 128.
Definition slope arc dirs t :=
 match push arc dirs t with
 | Some (a,b) =>
   finite a && finite b && negb (Float32.cmp Clt b (word 1069023232)) &&
   (east_far t || (negb (Float32.cmp Clt (word 3212640256) a) &&
                   negb (Float32.cmp Clt (word 1069547520) b))) &&
   (west_far t || negb (Float32.cmp Clt a (word 1048576000)))
 | None => false end.
Definition high_ok t k :=
 B.high (G.plane 0 k 1000) t + 2960*k <=? -3864500.
Definition row d arc dirs n :=
 let i:=Z.of_nat n in
 match B.decode d i with
 | Some t =>
   negb (D.upward t) || ClimbRoad.on_lip i ||
   (B.high B.y t <=? -8191) || (-3100 <? B.low B.y t) ||
   (B.high B.z t <? -2960) ||
   (existsb (high_ok t) [0;153;167;168;146;156;176] &&
    ((-2925 <? B.low B.z t) || (RoryArch.slippery t && slope arc dirs t)))
 | None => false end.
Definition survey d arc dirs :=
 walls d && forallb (row d arc dirs) (seq 0 1126).
Definition aj := gvar_init jp_math_util.v_gArctanTable.
Definition au := gvar_init us_math_util.v_gArctanTable.
Definition dj := F.dirs F.jp.
Definition du := F.dirs F.us.
Lemma jp : survey E.jp aj dj=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : survey E.us au du=true. Proof. vm_compute. reflexivity. Qed.
End ClimbBarrier.
