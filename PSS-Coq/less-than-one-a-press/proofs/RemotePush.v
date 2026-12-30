(** A supported input point that becomes remote during the same poll.
    Geometry, input guards and one neutral ground quarter, conditional on
    the incoming landing action, horizontal velocity and ordinary dispatch. *)
From Coq Require Import List Bool ZArith.
From compcert Require Import AST Integers Floats.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed SlideSpeed
 Brake868 Height868 EarlyGround Plane32 InsideRail StaticGap FreshSlide
 PinLastWall Rebound19 RemoteSlide Turn1187 WallOrders T11Facing
 Oblique982 RoryCosine.
Import ListNotations PSSMesh.
Module RemotePush.
Module B := Brake868.
Module P := Plane32.
Module E := EarlyGround.
Module S := StaticGap.
Module T := T11Facing.
Module L := PinLastWall.
Local Open Scope Z_scope.

(** Both wall offsets in the radius-50 pass are measured at the
    original query, even though the position updates accumulate. *)
Definition x0:=single_int (-3930).
Definition y0:=single_int 3113.
Definition z0:=single_int 1672.
Definition offset n x y z :=
 Float32.add (Float32.add (Float32.add (Float32.mul (P.cx n) x)
    (Float32.mul (P.cy n) y)) (Float32.mul (P.cz n) z)) (P.origin n).
Definition projected (side positive:bool) t x y z :=
 let u:=fun v=>if side then -B.z v else B.px v in
 let k:=if side then Float32.neg z else x in
 let edge:=fun a b=>Float32.cmp (if positive then Cle else Cge)
    (Float32.mul (Float32.sub (single_int (B.y a)) y) (single_int (u b-u a)))
    (Float32.mul (Float32.sub (single_int (u a)) k) (single_int (B.y b-B.y a))) in
 let '(a,b,c):=t in edge a b && edge b c && edge c a.
Definition hit x z h r t :=
 if (h <? B.low B.y t-5) || (B.high B.y t+5 <? h) then false else
 let n:=P.make t in let y:=single_int h in
 if Float32.cmp Cle (Float32.abs (offset n x y z)) (single_int r)
 then let side:=Float32.cmp Cgt (Float32.abs (P.cx n)) (word 1060437492) in
      projected side (Float32.cmp Cgt (if side then P.cx n else P.cz n) (single_int 0)) t x y z
 else false.
Definition walls all x z h r :=
 filter (fun e=>match e with Some t=>hit x z h r t | _=>false end) all.
Definition slide50 t q :=
 let n:=P.make t in
 let k:=Float32.sub (single_int 50) (offset n x0 (single_int 3173) z0) in
 (Float32.add (fst q) (Float32.mul (P.cx n) k),
  Float32.add (snd q) (Float32.mul (P.cz n) k)).

(** At the three queries the target floor must beat every other
    height-eligible floor on first vertex height. No ceiling covers it. *)
Definition height t x z := P.at_height (P.make t) x z.
Definition allowed t x z :=
 if E.inside x z t then Float32.cmp Cge y0
    (Float32.sub (height t x z) (single_int 78)) else false.
Definition surface floors roofs t x z :=
 allowed t x z &&
 Nat.eqb (length (filter (fun e=>match e with Some u=>
    (B.y (fst (fst t)) <=? B.y (fst (fst u))) && allowed u x z
    | _=>false end) floors)) 1 &&
 forallb (fun e=>match e with Some (a,b,c)=>negb (E.inside x z (a,c,b))
              | _=>false end) roofs.
Definition test d table arc :=
 let all:=S.whole d in let ws:=S.group InsideRail.wall all in
 let floors:=S.group S.upward all in let roofs:=S.group S.downward all in
 match face d 1088,face d 1571,Turn1187.floor_yaw d arc 1571,
       nth_error (T.dirs table) (RoryCosine.bin 16384),
       nth_error (T.dirs table) (RoryCosine.bin 15097),
       walls ws x0 z0 3173 50 with
 | Some t, Some u, Some yaw,Some (Init_float32 a,Init_float32 c),
   Some (Init_float32 b,Init_float32 e),[Some first;Some second] =>
   let '(x,z):=slide50 second (slide50 first (x0,z0)) in
   let h:=height u (-3892) 1722 in let n:=P.make u in
   let gain:=Float32.mul (single_int 10) (speed32 (P.cx n) (P.cz n)) in
   let dx:=Float32.mul (single_int 356) a in let dz:=Float32.mul (single_int 356) c in
   let old:=speed32 dx dz in
   let out:=fun v f=>Float32.mul
    (Float32.add (Float32.div (Float32.mul v old) old) (Float32.mul gain f))
    (Oblique982.factor (single_int 0) (single_int 1)) in
   let vx:=out dx b in let vz:=out dz e in
   let x1:=Rebound19.aim x (P.cy n) vx in let z1:=Rebound19.aim z (P.cy n) vz in
   let h1:=height u (-3806) 1722 in
   Some (first,second,
     (L.bits x,L.bits z,L.bits h,L.bits (speed32 vx vz),L.bits x1,L.bits z1,L.bits h1),
     (Float32.to_int x,Float32.to_int z,Float32.to_int x1,Float32.to_int z1),
     (surface floors roofs t (-3930) 1672,Float32.cmp Ceq (height t (-3930) 1672) y0,
      surface floors roofs u (-3892) 1722,surface floors roofs u (-3806) 1722,
      RemoteSlide.high y0 h,RemoteSlide.high y0 h1,Height868.slippery u,
      negb (Float32.cmp Clt (P.cy n) (word 1049997758)),yaw,
      FreshSlide.good (Int.repr yaw) (Int.repr 16384),
      Float32.cmp Cgt (speed32 vx vz) (single_int 350)),
     (walls ws x z 3143 24,walls ws x1 z1 3143 24,walls ws x1 z1 3173 50))
 | _,_,_,_,_,_=>None end.
Definition result d table arc :=
 exists a b, face d 822=Some a /\ face d 866=Some b /\
 test d table arc=Some (a,b,
    (3312667086,1154960470,1161543526,1135556330,3312312828,1154960861,1161487124),
    (Some (Int.repr (-3892)),Some (Int.repr 1722),Some (Int.repr (-3806)),Some (Int.repr 1722)),
    (true,true,true,true,true,true,true,true,15097,true,true),
    ([],[],[])).
Definition boundary := RemoteSlide.boundary /\
 result E.jp T.jp WallOrders.jp_atan /\ result E.us T.us WallOrders.us_atan.
Theorem checked : boundary.
Proof.
 split;[exact RemoteSlide.checked|].
 split;unfold result;
 exists ((-3930,3011,1674),(-3930,3523,1674),(-4701,3666,1481)),
        ((-3930,2601,1059),(-3930,3523,1674),(-3930,2601,1674));
 repeat apply conj;vm_compute;reflexivity.
Qed.
End RemotePush.
Theorem remote_push_checked : RemotePush.boundary.
Proof. exact RemotePush.checked. Qed.
