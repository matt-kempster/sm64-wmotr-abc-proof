(** Sample 3711 on the 1244 climb. Exact local speed optimization with
    the observed JP vector, slide yaw and camera. Grant execution of
    update_sliding, even though automatic begin-slide chooses stomach. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import Binary.
From compcert Require Import AST Clight Cop Integers Floats.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing
 EarlyGround EastTurn RoryCosine RorySteering Departure1040 LipBound LipOpt
 FreshSlide SlideCarry.
Import ListNotations.
Module Slide1244.
Module D := Departure1040.
Module O := Oblique982.
Module F := T11Facing.
Local Open Scope Z_scope.
Definition gx := word 0.
Definition gz := word 3229963354.
Definition surface data table arc :=
 match PSSMesh.face data 1244 with
 | Some tri =>
    let '(x,y,z) := PSSMesh.normal tri in
    let k:=FrontData.fac tri in
    let a:=FrontData.mul_i k x in let c:=FrontData.mul_i k z in
    let gain := Float32.mul (single_int 10) (speed32 a c) in
    match EastTurn.surface_yaw arc tri with
    | Some angle =>
       match nth_error (F.dirs table) (RoryCosine.bin angle) with
       | Some (Init_float32 s,Init_float32 t) =>
         (angle=?32768) && FrontData.same a gx &&
         FrontData.same (FrontData.mul_i k y) (word 1063827577) &&
         FrontData.same c (word 3201651652) &&
         FrontData.same (Float32.mul gain s) gx &&
         FrontData.same (Float32.mul gain t) gz
       | _ => false end
    | _ => false end
 | _ => false end.
Definition floor := surface EarlyGround.jp F.jp D.arc.
Definition snap := D.atLip (word 1107932369) (word 1133105719)
 (word 1133175893) (-4492) (-31471).
Definition top := word 1133040435.
Definition adjusted v c :=
 if Float32.cmp Clt c (single_int 0)
 then Float32.mul c (Float32.add D.half
           (Float32.div (Float32.mul D.half v) (single_int 100))) else c.
Definition launch x z v m a c :=
 let u:=O.rot x z m a in
 let w:=SlideCarry.rotz x z m a in
 let old:=speed32 x z in let new:=speed32 u w in
 let f:=O.factor m (adjusted v c) in
 speed32 (LipBound.apply_loss (ChargeLimit.normed old new u) gx f)
         (LipBound.apply_loss (ChargeLimit.normed old new w) gz f).
Definition test m a c := launch (D.sx snap) (D.sz snap) (D.v snap) m a c.
Definition run x y :=
 match nth_error D.jp (RoryCosine.bin (D.direction snap x y)) with
 | Some (Init_float32 a,Init_float32 c) => test (D.strength x y) a c
 | _ => single_int 0 end.
Definition raw x y := run (LipOpt.dead x) (LipOpt.dead y).
Definition full p :=
 match p with
 | (Init_float32 a,Init_float32 c) => D.band top (test D.one a c)
 | _ => false end.
Definition partial := forallb (fun x => forallb (fun y =>
 (4096 <=? D.radius x y) || D.band top (run x y)) D.offsets) D.offsets.
Lemma floor_checked : floor=true. Proof. vm_compute. reflexivity. Qed.
Lemma hit : FrontData.same (raw 46 71) top=true.
Proof. vm_compute. reflexivity. Qed.
Lemma check_full : forallb full D.jp=true.
Proof. vm_compute. reflexivity. Qed.
Lemma check_partial : partial=true.
Proof. vm_compute. reflexivity. Qed.
End Slide1244.
