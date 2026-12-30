(** Conditional local entry. The initial grounded vector, facing, speed
    and absence of horizontal wall corrections come from the calculator.
    Check the intervening hole in the static floor mesh, the binary32
    departure and first air quarter, and the separate free-space endpoint.
    No claim about a route from level entry or about the intervening X/Z. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh RailGate Source EarlyGround Brake868
  Plane32 StaticGap Headroom PinLastWall PinShift AimBoxes AirLead T11Facing
  InsideRail EastTurn SecondTurn WallOrders AirLip RorySteering.
Import ListNotations PSSMesh.
Module Supported1597.
Local Open Scope Z_scope.

Definition under (x z:Z) (d:list (option triangle)) :=
 filter (fun u => match u with
 | Some t => EarlyGround.inside x z t
 | None => false end) d.
(** All upward triangles, before Y filtering. Check uniqueness above
    the death plane at the start and end. The order is immaterial. *)
Definition mesh d :=
 let floors:=StaticGap.group StaticGap.upward (StaticGap.whole d) in
 let road:=Brake868.decode d (1597-683) in
 (* First of the two death-plane faces in the static data. *)
 let death:=Brake868.decode d 968 in
 (under 4948 5608 floors=[road;death] /\ under 4988 5540 floors=[death] /\
  under 5031 5474 floors=[road;death]).
Lemma meshes : mesh EarlyGround.jp /\ mesh EarlyGround.us.
Proof. split;unfold mesh;vm_compute;repeat split;reflexivity. Qed.

Definition bits := PinLastWall.bits.
Definition idx (x:float32) :=
 match Float32.to_int x with Some i=>Int.signed i | _ => 100000 end.
Definition accepted y f :=
 Float32.cmp Cge (single_int (idx y)) (Float32.sub f (single_int 78)).
Definition advance x dx ny :=
 Float32.add x (Float32.mul ny (Float32.div dx (single_int 4))).
Definition entry d dirs :=
 match Brake868.decode d (1597-683),Brake868.decode d 968 with
 | Some t,Some bottom =>
   let ny:=Plane32.cy (Plane32.make t) in
   let x:=word 1167762182 in let z:=word 1169113388 in
   let y:=Headroom.height t (idx x) (idx z) in
   let a:=advance x (word 1126293866) ny in
   let b:=advance z (word 3280545562) ny in
   let low:=Headroom.height bottom (idx a) (idx b) in
   let '(r,v):=AimBoxes.turn dirs 27209 (word 1134510417) (-16384) (single_int 1) in
   match PinShift.dir dirs r with
   | Some (Init_float32 s,Init_float32 c) =>
     let u:=advance a (Float32.mul v s) (single_int 1) in
     let w:=advance b (Float32.mul v c) (single_int 1) in
     let h:=Headroom.height t (idx u) (idx w) in
     (idx x=?4948) && (idx z=?5608) && (bits y=?3282046188) &&
     (idx a=?4988) && (idx b=?5540) &&
     (bits a=?1167843977) && (bits b=?1168974786) &&
     accepted y low && Float32.cmp Cgt y (Float32.add low (single_int 100)) &&
     (r=?26697) && (bits v=?1134466180) &&
     (idx u=?5031) && (idx w=?5474) &&
     (bits u=?1167933364) && (bits w=?1168839216) &&
     (bits h=?3281206618) && accepted y h && Float32.cmp Cle y h &&
     Float32.cmp Cge ny (word 1065098332) &&
     (bits (AirLead.replay 1 128 h)=?3304017750)
   | _ => false end
 | _,_ => false end.

(** These are relative stick directions, not a sequence of raw pads.
    At the signed wrap the next turn must use the wrapped input. *)
Definition turns dirs :=
 let tick:=fun p d =>
    let '(a,s):=p in let '(b,v):=AimBoxes.turn dirs a s d (single_int 1) in
    ((b+32768) mod 65536-32768,v) in
 let '(r,v):=fold_left tick (repeat 12032 3 ++ repeat 12240 29)
      (26697,word 1134466180) in
 (r=? -23728) && (bits v=?1133661872).
(** The next bend. A push on a triangle does not necessarily mean the
    game selects it for the angle test. If it selects 1348 or 1349,
    no ordinary steering schedule in this sector passes that test in
    the first eight updates. The recorded entry also fails on nine. *)
Definition bend d atan :=
 EastTurn.yaw d atan 1348=Some (-9410) /\
 EastTurn.yaw d atan 1349=Some (-9410).
Lemma bends : bend InsideRail.jp WallOrders.jp_atan /\
              bend InsideRail.us WallOrders.us_atan.
Proof. split;split;vm_compute;reflexivity. Qed.
Definition turn_budget dirs := forall a s n b v,
 AirLip.flight (RorySteering.tick dirs) a s n b v ->
 26224<=a<=27167 ->
 (n<=8 \/ (a=26697 /\ n<=9)) ->
 b<=31314 /\ 24576<Z.abs (SecondTurn.short (-9410-b)).
Lemma budget dirs : AirLip.result dirs -> turn_budget dirs.
Proof.
 intros [_ [_ [F _]]] a s n b v H P Q.
 destruct (F _ _ _ _ _ H) as [L _].
 unfold SecondTurn.short.
 pose proof (Z.mod_pos_bound (-9410-b+32768) 65536 ltac:(lia)).
 pose proof (Z.div_mod (-9410-b+32768) 65536 ltac:(lia)).
 split;lia.
Qed.
Definition boundary :=
 bend InsideRail.jp WallOrders.jp_atan /\ bend InsideRail.us WallOrders.us_atan /\
 turn_budget T11Facing.jp /\ turn_budget T11Facing.us /\
 mesh EarlyGround.jp /\ mesh EarlyGround.us /\
 entry EarlyGround.jp T11Facing.jp=true /\ entry EarlyGround.us T11Facing.us=true /\
 turns T11Facing.jp=true /\ turns T11Facing.us=true.
Theorem checked : boundary.
Proof.
 destruct AirLip.checked as [_ [_ [J U]]].
 split;[exact (proj1 bends)|]. split;[exact (proj2 bends)|].
 split;[exact (budget _ J)|]. split;[exact (budget _ U)|].
 split;[exact (proj1 meshes)|]. split;[exact (proj2 meshes)|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;vm_compute;reflexivity.
Qed.
End Supported1597.
Theorem supported_1597_checked : Supported1597.boundary.
Proof. exact Supported1597.checked. Qed.
