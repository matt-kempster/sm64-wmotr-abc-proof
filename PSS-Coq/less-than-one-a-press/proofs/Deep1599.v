(** Two supplied entries below the road and their common 1599 bounce.
    Local checks only. Neither the incoming velocity nor an action at
    that depth is claimed reachable. Later steering is a separate JP test. *)
From Coq Require Import List Bool ZArith.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed SlideSpeed
  Plane32 StaticGap Brake868 EarlyGround Headroom FreshSlide T11Facing
  PinLastWall PinShift Oblique982 AimBoxes Turn1187 WallOrders RemoteSlide
  Supported1597.
Import ListNotations PSSMesh.
Module Deep1599.
Local Open Scope Z_scope.
Module M := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Module P := Plane32.
Module H := Supported1597.

(** The very first branch of crouch slide requests butt slide directly.
    There is no BEGIN_SLIDING facing test in this branch. *)
Definition direct mario input setAction f :=
 match fn_body f with
 | Ssequence (Ssequence
    (Sset a (Efield (Ederef (Etempvar pm _) _) fl _))
    (Sifthenelse (Ebinop Oand (Etempvar b _) (Econst_int mask _) _)
       (Ssequence (Scall (Some c) (Evar fn _)
         [Etempvar p _;Econst_int act _;Econst_int arg _])
         (Sreturn (Some (Etempvar e _)))) Sskip)) _ =>
    Pos.eqb a b && Pos.eqb pm mario && Pos.eqb fl input &&
    Int.eq mask (Int.repr 8) && Pos.eqb fn setAction && Pos.eqb p mario &&
    Int.eq act (Int.repr 8651858) && Int.eq arg Int.zero && Pos.eqb c e
 | _ => false end.
Definition actions :=
 direct M._m M._input M._set_mario_action M.f_act_crouch_slide &&
 direct U._m U._input U._set_mario_action U.f_act_crouch_slide &&
 RemoteSlide.entry.
Lemma action_ok : actions=true. Proof. vm_compute;reflexivity. Qed.

(** Check the entire static upward mesh at the five integer queries.
    1652 is the flat bottom under the road. *)
Definition mesh d :=
 let fs:=StaticGap.group StaticGap.upward (StaticGap.whole d) in
 let pair:=fun i=>[Brake868.decode d (i-683);Brake868.decode d 968] in
 H.under 5472 6158 fs=pair 1600 /\
 H.under 5366 6143 fs=pair 1600 /\
 H.under 5399 6165 fs=pair 1600 /\
 H.under 5422 6095 fs=pair 1600 /\
 H.under 5372 6031 fs=pair 1599.
Lemma meshes : mesh EarlyGround.jp /\ mesh EarlyGround.us.
Proof. split;unfold mesh;vm_compute;repeat split;reflexivity. Qed.

Definition bits := PinLastWall.bits.
Definition below t x z b :=
 let h:=Headroom.height t x z in let y:=single_int (-352) in
 (bits h=?b) && H.accepted y h && Float32.cmp Clt y h &&
 negb (RemoteSlide.high y h).
Definition entry d atan :=
 match face d 1600, Brake868.decode d 968,Turn1187.floor_yaw d atan 1600 with
 | Some t,Some low,Some yaw =>
    let y:=single_int (-376) in
    let h:=Headroom.height t 5472 6158 in
    (bits h=?3279174431) && negb (H.accepted y h) &&
    H.accepted y (Headroom.height low 5472 6158) &&
    negb (RemoteSlide.eligible low) && RemoteSlide.eligible t &&
    (yaw=? -19506) && FreshSlide.good (Int.repr yaw) (Int.repr (-25301)) &&
    below t 5366 6143 3281087540 && below t 5399 6165 3280538275
 | _,_,_=>false end.

(** First ground quarter with neutral input for the shallower entry.
    Supply the separated velocity yaw and facing. Check the horizontal
    arithmetic with no wall corrections, independently of dispatch. *)
Definition quarter d dirs :=
 match face d 1600,PinShift.dir dirs 23744,PinShift.dir dirs (-19506) with
 | Some t,Some (Init_float32 a,Init_float32 c),Some (Init_float32 b,Init_float32 e) =>
    let n:=P.make t in let v:=word 1135002629 in
    let gain:=Float32.mul (single_int 10) (speed32 (P.cx n) (P.cz n)) in
    let dx:=Float32.mul v a in let dz:=Float32.mul v c in
    let old:=speed32 dx dz in
    let out:=fun u f=>Float32.mul
      (Float32.add (Float32.div (Float32.mul u old) old) (Float32.mul gain f))
      (Oblique982.factor (single_int 0) (single_int 1)) in
    let vx:=out dx b in let vz:=out dz e in
    let x:=word 1168618510 in let z:=word 1170210722 in
    (H.idx x=?5366) && (H.idx z=?6143) &&
    (bits (H.advance x vx (P.cy n))=?1168733302) &&
    (bits (H.advance z vz (P.cy n))=?1170110868) &&
    (bits (speed32 vx vz)=?1134715294)
 | _,_,_=>false end.

(** The floor test truncates Y toward zero. Check the 25 consecutive
    integer results and the two adjacent failures. The incoming facing
    for this air step is supplied by the JP trace. *)
Definition window d dirs :=
 match face d 1600,Brake868.decode d 968,face d 1599 with
 | Some t,Some low,Some u =>
   let x:=word 1168733302 in let z:=word 1170110868 in
   let h:=Headroom.height t 5422 6095 in let l:=Headroom.height low 5422 6095 in
   let '(r,v):=AimBoxes.turn dirs (-25813) (word 1134715294) 0 (single_int 1) in
   match PinShift.dir dirs r with
   | Some (Init_float32 a,Init_float32 c) =>
     let f:=H.advance x (Float32.mul v a) (single_int 1) in
     let g:=H.advance z (Float32.mul v c) (single_int 1) in
     let k:=Headroom.height u 5372 6031 in
     let ok:=fun y=>negb (H.accepted y h) && H.accepted y l &&
         RemoteSlide.high y l && H.accepted y k && Float32.cmp Cle y k in
     (H.idx x=?5422) && (H.idx z=?6095) && (bits h=?3280518551) &&
     (r=? -25813) && (bits v=?1134720209) &&
     (H.idx f=?5372) && (H.idx g=?6031) &&
     (bits f=?1168630553) && (bits g=?1169980037) && (bits k=?3281331174) &&
     forallb (fun i=>ok (single_int (Z.of_nat i-376))) (seq 0 25) &&
     negb (H.accepted (single_int (-377)) k) && H.accepted (single_int (-351)) h &&
     Float32.cmp Cge (P.cy (P.make u)) (word 1065098332)
   | _=>false end
 | _,_,_=>false end.
Definition boundary :=
 actions=true /\ mesh EarlyGround.jp /\ mesh EarlyGround.us /\
 entry EarlyGround.jp WallOrders.jp_atan=true /\ entry EarlyGround.us WallOrders.us_atan=true /\
 quarter EarlyGround.jp T11Facing.jp=true /\ quarter EarlyGround.us T11Facing.us=true /\
 window EarlyGround.jp T11Facing.jp=true /\ window EarlyGround.us T11Facing.us=true.
Theorem checked : boundary.
Proof.
 split;[exact action_ok|].
 split;[exact (proj1 meshes)|]. split;[exact (proj2 meshes)|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;vm_compute;reflexivity.
Qed.
End Deep1599.
Theorem deep_1599_checked : Deep1599.boundary.
Proof. exact Deep1599.checked. Qed.
