(** Conditional checks for the controller climb. We check the wall speed
    floor at its Clight site and the arithmetic for a repeated contact.
    We do not infer the contact, floor selection, or control path. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_math_util us_math_util
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing
 EarlyGround EastTurn RoryCosine LipBound.
Import ListNotations PSSMesh.
Module Uphill.
Local Open Scope Z_scope.

Definition four := single_int 4.
Definition damp := Float.of_bits (Int64.repr 4606281698874543309).
Definition restore speed s :=
 match s with
 | Ssequence
     (Ssequence (Sset temp (Ecast (Ebinop Omul (Etempvar v _) (Econst_float a _) _) _))
                (Sset dst (Etempvar t _)))
     (Sifthenelse (Ebinop Olt (Etempvar u _) (Econst_single b _) _)
                  (Sset name (Econst_single c _)) Sskip) =>
   Pos.eqb speed v && Pos.eqb speed dst && Pos.eqb speed name &&
   Pos.eqb temp t && Pos.eqb temp u && Int64.eq (Float.to_bits a) (Float.to_bits damp) &&
   FrontData.same b four && FrontData.same c four
 | _ => false end.
Definition wall_case speed s :=
 match s with
 | Sswitch _ (LScons (Some 0) _ (LScons (Some 1) _ (LScons (Some 2) body _))) =>
   occurs (restore speed) body
 | _ => false end.
Definition source :=
 occurs (wall_case jp_mario_actions_moving._slideSpeed)
        (fn_body jp_mario_actions_moving.f_common_slide_action) &&
 occurs (wall_case us_mario_actions_moving._slideSpeed)
        (fn_body us_mario_actions_moving.f_common_slide_action).
Lemma source_ok : source=true. Proof. vm_compute; reflexivity. Qed.

Definition floors := [778;782;1658;1659;1585;1417;1410].
Definition check d arc dirs id :=
 match EarlyGround.lookup d id with
 | Some tri =>
    let '(x,y,z):=normal tri in
    let unit:=FrontData.mul_i (FrontData.fac tri) in
    let gain:=Float32.mul (single_int 10) (speed32 (unit x) (unit z)) in
    match EastTurn.surface_yaw arc tri with
    | Some a =>
      match nth_error dirs (RoryCosine.bin a) with
      | Some (Init_float32 sx,Init_float32 cz) =>
        let gx:=Float32.mul gain sx in let gz:=Float32.mul gain cz in
        if id=?1409 then Float32.cmp Clt gx (Float32.div (single_int (-1)) (single_int 5))
        else
          let v:=LipBound.apply_loss (single_int (-4)) gz Oblique982.base in
          let slowed:=Float.to_single (Float.mul (Float.of_single (speed32 (word 0) v)) damp) in
          (a=?0) && FrontData.same gx (word 0) &&
          Float32.cmp Clt (single_int (-4)) v && Float32.cmp Clt v (single_int (-2)) &&
          Float32.cmp Clt slowed four &&
          Float32.cmp Clt (Float32.mul (unit y) v) (single_int (-2))
      | _ => false end
    | _ => false end
 | _ => false end.
Definition geometry d arc table :=
 let dirs:=T11Facing.dirs table in
 forallb (check d arc dirs) (1409::floors) &&
 match EastTurn.yaw d arc 758, EastTurn.yaw d arc 770,
       nth_error dirs (RoryCosine.bin 32768) with
 | Some a, Some b, Some (Init_float32 sx,Init_float32 cz) =>
    (a=? -16384) && (b=? -16384) && FrontData.same sx (word 0) &&
    FrontData.same (Float32.mul four cz) (single_int (-4))
 | _,_,_ => false end.
Definition maps :=
 geometry EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) T11Facing.jp &&
 geometry EarlyGround.us (gvar_init us_math_util.v_gArctanTable) T11Facing.us.
Lemma maps_ok : maps=true. Proof. vm_compute; reflexivity. Qed.

(** First X steering operation after sample 6569. The remaining speed
    normalization preserves sign and the slope pushes still farther west.
    No claim that this vector is the only way into 1409. *)
Definition vx:=word 3192865199.
Definition vz:=word 3229592589.
Local Open Scope R_scope.
Definition steering := forall m t, finite32 m -> finite32 t ->
 0<=real32 m<=1 -> -1<=real32 t<=1 ->
 real32 (Oblique982.rot vx vz m t)<0.
Lemma away : steering.
Proof.
 intros m t M T A B.
 assert (X:real32 vx= -13582767/67108864) by reflexivity.
 assert (Z0:real32 vz= -16755725/4194304) by reflexivity.
 assert (K:real32 Oblique982.turn=13421773/268435456) by reflexivity.
 destruct (T11Ground.mul13 vz m ltac:(vm_compute;reflexivity) M ltac:(nra)) as [G [_ C]].
 assert (N:-4<=real32 (Float32.mul vz m)<=4) by nra.
 destruct (T11Ground.mul13 _ t G T ltac:(nra)) as [H [_ D]].
 assert (P:-4001/1000<=real32 (Float32.mul (Float32.mul vz m) t)<=4001/1000) by nra.
 destruct (T11Ground.mul13 _ Oblique982.turn H ltac:(vm_compute;reflexivity)
           ltac:(rewrite K;lra)) as [J [_ E]].
 rewrite K in E.
 destruct (T11Ground.plus13 vx _ ltac:(vm_compute;reflexivity) J ltac:(lra)) as [_ [_ L]].
 unfold Oblique982.rot. lra.
Qed.
Definition boundary := source=true /\ maps=true /\ Oblique982.code=true /\ steering.
Lemma checked : boundary.
Proof. exact (conj source_ok (conj maps_ok (conj Oblique982.code_checked away))). Qed.
End Uphill.
Theorem uphill_checked : Uphill.boundary.
Proof. exact Uphill.checked. Qed.
