(** JP sample 3584 of the continuous floor-982 pass.  The final input and
    observed landing fields are parameters of a local calculation.  This
    does not establish the input history, surface-list traversal or a
    whole-frame Clight execution. *)
From Coq Require Import Bool List ZArith.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
 Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario jp_mario_step jp_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate AxisSpeed
 GroundSource GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground
 T11Pair T11Facing EarlyGround EastTurn SecondTurn FreshSlide SlideCarry
 SlideOffset YawControl RailEdge Plane32 Height868 Brake868 LipOpt
 Departure1040 RoryCosine Turn1187 SlideCorner ClimbLedge LipBound.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module WallTakeoff.
Module D := Departure1040.
Module Q := jp_mario_step.
Module M := jp_mario_actions_moving.
Module J := jp_mario.
Module E := RailEdge.

Definition data := EarlyGround.jp.
Definition bits v := Int.unsigned (Float32.to_bits v).
Definition x0 := word 3316871255.
Definition y := word 3312800740.
Definition z0 := single_int (-1828).
Definition vx := word 1038264693.
Definition vz := word 1137217395.
Definition speed := Float32.neg (speed32 vx vz).
Definition prev := D.atLip (word 3191634980) (word 1137180679)
                         (word 3284664327) 10 0.
Definition dx := LipOpt.dead 8.
Definition dy := LipOpt.dead (-128).
Definition dir := D.direction prev dx dy.
Definition mag := D.strength dx dy.

(** Use the two actual angle tables, not a best-case stick or slope.
    A negative forwardVel and positive cos select the normal loss formula. *)
Definition gain t :=
 let p:=Plane32.make t in
 Float32.mul (single_int 10) (speed32 (Plane32.cx p) (Plane32.cz p)).
Definition moved x z m side f g s c :=
 let a:=Oblique982.rot x z m side in let b:=SlideCarry.rotz x z m side in
 let run w j:=LipBound.apply_loss
    (ChargeLimit.normed (speed32 x z) (speed32 a b) w)
    (Float32.mul g j) (Oblique982.factor m f) in
 (run a s,run b c).
Definition slide :=
 match PSSMesh.face data 982, Turn1187.floor_yaw data D.arc 982,
       nth_error D.jp (RoryCosine.bin dir) with
 | Some t,Some slope,Some (Init_float32 a,Init_float32 b) =>
    match nth_error D.jp (RoryCosine.bin slope) with
    | Some (Init_float32 s,Init_float32 c) =>
       let '(u,w) := moved (D.sx prev) (D.sz prev) mag a b
                                      (gain t) s c in
       Some (slope, Height868.slippery t, Float32.cmp Cgt b (single_int 0),
             bits u,bits w)
    | _ => None end
 | _,_,_ => None end.
Definition pad :=
 (dx,dy,dir,bits mag)=(2,-122,163,1065353216) /\
 Int.and (Int.repr 137) (Int.repr 8)=Int.repr 8 /\
 FreshSlide.choice (FreshSlide.good (Int.repr (-102)) (Int.repr (-32758))) =
    Int.repr 9176147 /\
 slide=Some (-102,true,true,bits vx,bits vz).
Lemma input : pad.
Proof. unfold pad. split;[vm_compute;reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. vm_compute. reflexivity. Qed.

(** Both components are positive with X smaller, so the lookup is in the
    first octant. Compute the facing change before applying the sign. *)
Definition heading :=
 let ratio:=Float32.div vx vz in
 match Float32.to_int (Float32.add (Float32.mul ratio (single_int 1024)) D.half) with
 | Some i=>match nth_error D.arc (Z.to_nat (Int.signed i)) with
   | Some (Init_int16 v)=>Some (Int.signed v)
   | _=>None end
 | None=>None end.
Definition retained :=
 (Float32.cmp Cgt vx (single_int 0), Float32.cmp Clt vx vz, heading,
  YawControl.adjusted (SecondTurn.short (-32758)),YawControl.slide (-32758) 0)
       =(true,true,Some 0,-32768,-32768) /\
 (bits speed, Float32.cmp Clt speed (single_int (-100)),
  bits (SlideCarry.cap vx vz),
  bits (ChargeLimit.normed (single_int 100) (speed32 vx vz) vz))
       =(3284701044,true,1021445973,1120403455) /\
 (* The following air sample has its own velocity. It misses the slab. *)
 passes Lower (word 1137189387)=false.
Lemma velocity : retained.
Proof. unfold retained. split;[vm_compute;reflexivity|]. split;vm_compute;reflexivity. Qed.

(** A real positional push.  Both probes start from the same Z and
    floor normal. The 24-radius query misses and the 50-radius query hits.
    The signed edges are the negative-Z XY projection on wall 768. *)
Definition grade := normal_y (-92,83152,9384).
Definition x1 := SlideCorner.probe x0 grade vx.
Definition x2 := SlideCorner.probe x1 grade vx.
Definition target := SlideCorner.probe z0 grade vz.
Definition dist := Float32.add (Float32.neg target) (single_int (-1778)).
Definition pushed := Float32.add target
  (Float32.mul (single_int (-1)) (Float32.sub (single_int 50) dist)).
Definition inside x :=
 let h:=Float32.add y (single_int 60) in
 T11Pair.band h (-5058) (-3010) &&
 T11Pair.edge false x h (-5845) (-3010) (-5026) (-5058) &&
 T11Pair.edge false x h (-5026) (-5058) (-5845) (-5058) &&
 T11Pair.edge false x h (-5845) (-5058) (-5845) (-3010).
Definition contact :=
 PSSMesh.face data 768=Some ((-5845,-3010,-1778),(-5026,-5058,-1778),(-5845,-5058,-1778)) /\
 FrontData.coefficients data 768 (single_int 0) (single_int (-1)) (single_int (-1778))=true /\
 (bits grade,bits x1,bits x2,bits target,bits dist,bits pushed)=
   (1065247380,3316871199,3316871143,3302492999,3259406112,bits z0) /\
 (T11Pair.band dist (-24) 24,T11Pair.band dist (-50) 50,
  inside x1,inside x2,Float32.cmp Clt pushed target)=(false,true,true,true,true) /\
 Turn1187.floor_yaw data D.arc 768=Some (-32768).
Lemma touches : contact.
Proof. unfold contact. do 4 (split;[vm_compute;reflexivity|]). vm_compute. reflexivity. Qed.

(** Check both footprints and selected plane heights. The second query
    loses 982 by truncating X toward zero. Its selected floor is the
    second death-plane triangle, collision line 1653. *)
Definition cells :=
 match PSSMesh.face data 982,Brake868.decode data 969,PSSMesh.face data 717 with
 | Some t,Some low,Some roof =>
   let h1:=Plane32.at_height (Plane32.make t) (-5742) (-1828) in
   let h2:=Plane32.at_height (Plane32.make low) (-5741) (-1828) in
   let c1:=Plane32.at_height (Plane32.make roof) (-5742) (-1828) in
   let c2:=Plane32.at_height (Plane32.make roof) (-5741) (-1828) in
   Some (PSSMesh.normal t, ClimbLedge.surface t x1 pushed (-5742) (-1828) (bits y),
         EarlyGround.inside (-5741) (-1828) t,
         ClimbLedge.surface low x2 pushed (-5741) (-1828) 3321886720,
         E.drop y h1,E.hit y c1,E.drop y h2,E.hit y c2)
 | _,_,_=>None end.
Lemma leaves : cells=Some ((-92,83152,9384),true,false,true,false,false,true,false).
Proof. vm_compute;reflexivity. Qed.

(** Check the generated quarter loop and its post-call control flow.
    Setting _stepResult always overwrites the previous quarter's code.
    Code 3 permits another attempt. Codes 0 and 2 both stop the loop. *)
Definition result := Etempvar Q._stepResult tuint.
Definition remember := Sset Q._stepResult (Etempvar Q._t'1 tint).
Definition flags := Sifthenelse (Ebinop Oeq result (E.lit 0) tint)
  (Sset Q._t'2 (E.lit 1))
  (Sset Q._t'2 (Ecast (Ebinop Oeq result (E.lit 2) tint) tbool)).
Definition stop := Sifthenelse (Etempvar Q._t'2 tint) Sbreak Sskip.
Definition finish := Ssequence
 (Sifthenelse (Ebinop Oeq result (E.lit 3) tint)
    (Sset Q._stepResult (E.lit 2)) Sskip)
 (Sreturn (Some result)).
Definition quarter_call := Scall (Some Q._t'1)
 (Evar Q._perform_ground_quarter_step (Tfunction
   [tptr (Tstruct Q._MarioState noattr); tptr tfloat] tint cc_default))
 [Etempvar Q._m (tptr (Tstruct Q._MarioState noattr)); Evar Q._intendedPos (tarray tfloat 3)].
Definition loop_shape := exists guard x z h inc sound pos angle,
 fn_body Q.f_perform_ground_step =
 Ssequence (Ssequence (Sset Q._i (E.lit 0))
   (Sloop (Ssequence guard (Ssequence x (Ssequence z (Ssequence h
      (Ssequence (Ssequence quarter_call remember) (Ssequence flags stop)))))) inc))
   (Ssequence sound (Ssequence pos (Ssequence angle finish))).
Lemma loop_found : loop_shape.
Proof. do 8 eexists. reflexivity. Qed.


Definition sources :=
  match fn_body Q.f_perform_ground_quarter_step with
  | Ssequence (Ssequence lo _) (Ssequence (Ssequence hi _) _) =>
    SlideCorner.upper Q._resolve_and_return_wall_collisions Q._nextPos 1106247680 (single_int 24) lo &&
    SlideCorner.upper Q._resolve_and_return_wall_collisions Q._nextPos 1114636288 (single_int 50) hi
  | _=>false end.
Definition transfer :=
 match fn_body J.f_set_mario_action_airborne with
 | Ssequence _ (Ssequence (Sswitch (Etempvar id _) cases) _) =>
   Pos.eqb id J._action &&
   match select_switch 16779404 cases with LSnil=>true | _=>false end
 | _=>false end &&
 match E.skip 3 (fn_body M.f_common_slide_action) with
 | Ssequence (Scall (Some i) (Evar t _) _)
    (Sswitch (Etempvar j _)
      (LScons (Some 0) (Ssequence (Scall None (Evar f _) [_;Etempvar a _;_]) _)
         (LScons (Some 1) _ (LScons (Some 2) _ LSnil)))) =>
   Pos.eqb t M._perform_ground_step && Pos.eqb i j &&
   Pos.eqb f M._set_mario_action && Pos.eqb a M._airAction
 | _=>false end.
Definition boundary :=
 pad /\ retained /\ contact /\
 cells=Some ((-92,83152,9384),true,false,true,false,false,true,false) /\
 sources=true /\ T11Pair.JPC.checked_code=true /\ SlideCorner.source=true /\
 PSSWindow.JP.ok=true /\ loop_shape /\
 transfer=true /\ SlideOffset.executes M.f_update_sliding_angle.
Theorem checked : boundary.
Proof.
 unfold boundary. split;[exact input|]. split;[exact velocity|].
 split;[exact touches|]. split;[exact leaves|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[exact SlideCorner.syntax|]. split;[vm_compute;reflexivity|].
 split;[exact loop_found|]. split;[vm_compute; reflexivity|].
 exact (proj1 SlideOffset.checked).
Qed.
End WallTakeoff.

Theorem wall_takeoff_checked : WallTakeoff.boundary.
Proof. exact WallTakeoff.checked. Qed.
