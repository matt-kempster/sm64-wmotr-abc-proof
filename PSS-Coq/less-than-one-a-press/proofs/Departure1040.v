(** Optimizing the signed positive speed read by airborne butt slide.
    The pre-slide snapshots are local JP replay conditions. This calculation
    uses the JP mesh and trig tables, with single precision at each operation. *)
From Coq Require Import List ZArith Bool Lia Lra Reals.
From Flocq Require Import Binary.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_math_util jp_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing EarlyGround EastTurn
 RoryCosine RorySteering.
Import ListNotations.
Module Departure1040.
Module O := Oblique982.
Module K := RorySteering.
Module F := T11Facing.
Local Open Scope Z_scope.

Definition jp := F.dirs F.jp.
Definition arc := gvar_init jp_math_util.v_gArctanTable.
Definition fx := word 3191411681.
Definition fz := word 3217224611.
Definition slope :=
 match PSSMesh.face EarlyGround.jp 1040 with
 | Some tri =>
    let '(x,_,z) := PSSMesh.normal tri in
    let k := FrontData.fac tri in
    let gain := Float32.mul (single_int 10)
      (speed32 (FrontData.mul_i k x) (FrontData.mul_i k z)) in
    match EastTurn.surface_yaw arc tri with
    | Some y =>
       match nth_error jp (RoryCosine.bin y) with
       | Some (Init_float32 a,Init_float32 c) =>
         FrontData.same (Float32.mul gain a) fx && FrontData.same (Float32.mul gain c) fz
       | _ => false end
    | _ => false end
 | _ => false end.
Lemma floor_checked : slope=true. Proof. vm_compute. reflexivity. Qed.

Record landing := atLip { sx:float32; sz:float32; v:float32; sy:Z; cam:Z }.
Definition original := atLip (word 3246715713) (word 3270282838) (word 1122951471) (-32391) 1457.
Definition one := single_int 1.
Definition half := word 1056964608.
Definition launch p m a c :=
 let f := if Float32.cmp Clt c (single_int 0)
          then Float32.mul c (Float32.add half
              (Float32.div (Float32.mul half (v p)) (single_int 100))) else c in
 let loss := O.factor m f in
 let x := O.rot (sx p) (sz p) m a in
 let z := Float32.sub (sz p) (Float32.mul (Float32.mul (Float32.mul x m) a) O.turn) in
 let old := speed32 (sx p) (sz p) in
 let new := speed32 x z in
 let out := fun t g => Float32.mul
   (Float32.add (Float32.div (Float32.mul t old) new) g) loss in
 speed32 (out x fx) (out z fz).
Definition quick := atLip (word 3247855885) (word 3270394568) (word 1123104025) (-32391) 1637.
Definition close := atLip (word 3247035461) (word 3270331993) (word 1123011437) (-32391) 1507.

(** x,y below are already past the dead zone. Account for the
    controller's rescaling before atan2s, including Float32 rounding. *)
Definition radius x y := x*x + y*y.
Definition stick x y := Float32.sqrt (single_int (radius x y)).
Definition scaled mag w :=
 if Float32.cmp Clt (single_int 64) mag
 then Float32.mul (single_int w) (Float32.div (single_int 64) mag)
 else single_int w.
Definition strength x y :=
 if 4096 <=? radius x y then one else
 let t := Float32.div (stick x y) (single_int 64) in
 Float32.div (Float32.div (Float32.mul (Float32.mul t t) (single_int 64))
              (single_int 2)) (single_int 32).
Definition index x y :=
 let u := Z.abs x in let w := Z.abs y in
 let m := stick x y in
 let ratio := Float32.div (scaled m (Z.min u w)) (scaled m (Z.max u w)) in
 let ix := Float32.add (Float32.mul ratio (single_int 1024)) half in
 match Float32.to_int ix with
 | Some k => Z.to_nat (Int.signed k)
 | None => 1025%nat
 end.
Definition direction p x y :=
 if radius x y =? 0 then 0 else
 match nth_error arc (index x y) with
 | Some (Init_int16 t) =>
   let a := if Z.abs x <=? Z.abs y then Int.signed t else 16384-Int.signed t in
   let b := if 0 <? y then 32768-a else a in
   cam p + (if x <? 0 then -b else b) - sy p
 | _ => 0
 end.
Definition run p x y :=
 match nth_error jp (RoryCosine.bin (direction p x y)) with
 | Some (Init_float32 a,Init_float32 c) => launch p (strength x y) a c
 | _ => single_int 0
 end.

(** Full deflection can have any of the 4096 bins for the upper bound.
    For partial deflection test only inside the disc. The centered
    stick has zero magnitude, so its direction is immaterial. *)
Definition band target s :=
 is_finite 24 128 s && negb (Float32.cmp Clt s (single_int 36)) &&
 negb (Float32.cmp Clt target s).
Definition full p target t :=
 match t with
 | (Init_float32 a, Init_float32 c) => band target (launch p one a c)
 | _ => false end.
Definition offsets := map (fun n => Z.of_nat n - 63) (seq 0 127).
Definition partial p target := forallb (fun x => forallb (fun y =>
 (4096 <=? radius x y) || band target (run p x y)) offsets) offsets.
Definition checked p target := forallb (full p target) jp && partial p target.
Definition first := word 1123152458.
Definition fastest := word 1123304912.
Definition aim := word 1123212401.

Lemma quick_ok : checked quick fastest = true.
Proof. vm_compute. reflexivity. Qed.
Lemma original_ok : checked original first = true.
Proof. vm_compute. reflexivity. Qed.
Lemma close_ok : checked close aim = true.
Proof. vm_compute. reflexivity. Qed.
End Departure1040.
