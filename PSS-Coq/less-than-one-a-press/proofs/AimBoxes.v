(** Earlier steering into Rory's corner, with the first rebound spent.
    The three incoming states and camera angles are observations, not
    derived from level entry. Use the local wall list and ordinary
    no-hit air quarters. Separate direction/velocity from spatial checks. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh RailGate Source EarlyGround PinLanding
 PinLastWall PinShift AimLaunch T11Facing GroundSpeed SlideSpeed AirLip
 PinSpeed RorySteering RoryCosine LipOpt Departure1040 Oblique982
 ChargeLimit FrontData FreshSlide WallOrders AimWalls Before1190 Direct1597
 AimVisitData.
Import ListNotations PSSMesh.
Module AimBoxes.
Module F := T11Facing.
Module L := PinLastWall.
Module A := PinShift.
Module D := Departure1040.
Module S := RorySteering.
Module O := Oblique982.
Local Open Scope Z_scope.

(** Travel on one side of the table only. The falling update is full
    stick sideways. In all three traces vertical velocity is already -75. *)
Definition pad base camera x y :=
 let a:=LipOpt.dead x in let b:=LipOpt.dead y in
 (D.direction (D.atLip (word 0) (word 0) (word 0) base camera) a b,D.strength a b).
Definition change y lateral m :=
 match Float32.to_int (Float32.add (single_int y)
   (Float32.mul (Float32.mul (single_int 512) lateral) m)) with
 | Some w=>Int.signed w | _=>65536 end.
Definition turn dirs y v d m :=
 match A.dir dirs d with
 | Some (Init_float32 a,Init_float32 c) =>
    (change y a m, S.airspeed v c m)
 | _=>(65536,word 0) end.
Definition arrive dirs yaw :=
 let '(d,m):=pad yaw 8512 (-123) (-12) in
 turn dirs yaw (word 1133661872) d m.
Definition airq a c v (p:float32*float32*float32) :=
 let '(x,y,z):=p in let q:=fun t=>Float32.div (Float32.mul v t) (single_int 4) in
 (Float32.add x (q a),Float32.sub y (word 1100349440),Float32.add z (q c)).

(** Both horizontal components are negative and abs(dx)>abs(dz).
    Read the angle for this octant from the generated table. *)
Definition west atan x z :=
 let r:=Float32.div z x in
 let ix:=Float32.add (Float32.mul r (single_int 1024)) D.half in
 if Float32.cmp Clt x z && Float32.cmp Clt z (single_int 0) then
 match Float32.to_int ix with
 | Some k=>match nth_error atan (Z.to_nat (Int.signed k)) with
   | Some (Init_int16 t)=> -16384-Int.signed t
   | _=>65536 end
 | _=>65536 end else 65536.
Definition relaunch dirs atan tri yaw v x h z :=
 let '(d,m):=pad 32573 8800 70 32 in
 match A.dir dirs yaw,A.dir dirs d with
 | Some (Init_float32 a,Init_float32 c),Some (Init_float32 i,Init_float32 j) =>
   let u:=Float32.mul v a in let w:=Float32.mul v c in
   let r:=O.rot u w m i in
   let s:=Float32.sub w (Float32.mul (Float32.mul (Float32.mul r m) i) O.turn) in
   let out:=fun t g=>Float32.mul (Float32.add
      (ChargeLimit.normed (speed32 u w) (speed32 r s) t) g) (O.factor m j) in
   let '(_,_,nz):=normal tri in
   let gravity:=Float32.mul (single_int 10) (FrontData.mul_i (FrontData.fac tri) nz) in
   let vx:=out r (word 0) in let vz:=out s gravity in
   let face:=yaw+Z.max (-512) (Z.min 512 (west atan vx vz-yaw)) in
   if L.clear x h z && Float32.cmp Cle (single_int 0) j then
    match A.leave vx vz (Some (x,h,z)) with
    | Some (b,e,f,g) =>Some (b,e,f,g,face)
    | _=>None end
   else None
 | _,_=>None end.

Definition land dirs atan second yaw x z :=
 let '(y,v):=arrive dirs yaw in
 match A.dir dirs y with
 | Some (Init_float32 a,Init_float32 c) =>
   let step:=airq a c v in
   let p:=step (word x,word 3303968783,word z) in
   let '(u,b,w):=p in
   let '(X,Y,W):=step p in
   match L.ground true u w,L.ground second X W with
   | Some j,Some h =>
     if Float32.cmp Clt j b && Float32.cmp Cle Y h &&
        Float32.cmp Cle h (Float32.add Y (single_int 78)) &&
        FreshSlide.good (Int.repr (-32768)) (Int.repr y)
     then Some (L.bits X,L.bits h,L.bits W,L.bits v,y,
       relaunch dirs atan (if second then L.end_floor else L.start_floor) y v X h W)
     else None
   | _,_=>None end
 | _=>None end.

Definition routes dirs atan :=
 land dirs atan true (-23728) 1153895687 3307760058 =
  Some (1152949571,3304245707,3308123432,1133617635,-23216,
        Some (1152485098,3304245707,3308027904,1133627959,-23408)) /\
 land dirs atan false (-23727) 1153861183 3307758910 =
  Some (1152915067,3304245707,3308122284,1133617635,-23215,
        Some (1152450594,3304245707,3308027904,1133627959,-23408)) /\
 land dirs atan true (-23721) 1153894999 3307762425 =
  Some (1152948883,3304245707,3308125799,1133617635,-23209,
        Some (1152484410,3304245707,3308027904,1133627959,-23408)).
Lemma jp : routes F.jp WallOrders.jp_atan.
Proof. split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
Lemma us : routes F.us WallOrders.us_atan.
Proof. split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.

(** Fifteen floor-query cuboids. A legal grounded position in each box
    must use the indicated surface height, rather than an arbitrary Y.
    The last 979 negative-Z lattice rows of (1476,-2788) are omitted. *)
Definition cells : list (Z*Z) :=
 [(1476,-2788);(1476,-2787);(1476,-2786);(1476,-2785);(1476,-2784);(1476,-2783);
  (1470,-2787);(1470,-2786);(1470,-2785);(1470,-2784);(1470,-2783);
  (1471,-2785);(1471,-2784);(1471,-2783);(1472,-2783)].
Definition maxrow j := if j=? -2788 then 3116 else 4095.
Definition sample dirs atan (ij:Z*Z) :=
 let '(i,j):=ij in let last:=i=?1476 in
 let x:=Float32.add (single_int i) D.half in
 let z:=Float32.sub (single_int j) D.half in
 match L.ground last x z with
 | None=>false
 | Some h=>
 let t:=if last then L.end_floor else L.start_floor in
 match relaunch dirs atan t (-23215) (word 1133617635) x h z with
 | Some (_,b,c,v,y) =>
   (b=?L.bits h) && (c=?3308027904) && (v=?1133627959) && (y=? -23408)
 | _=>false end end.
Lemma midpoints :
 forallb (sample F.jp WallOrders.jp_atan) cells=true /\
 forallb (sample F.us WallOrders.us_atan) cells=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Keep the observed XYZ words from the 982 return. Replace the action,
    velocity and camera by the fresh even-yaw landing on 1541. This
    conditional check does not turn the observations into executions. *)
Definition visit (p:Z*Z*Z*Z) :=
 let '(a,b,c,n):=p in let x:=word a in let z:=word c in
 match L.ground true x z with
 | None=>false
 | Some h=>
   (0<?n) && (b=?L.bits h) &&
   Float32.cmp Cle (single_int 1476) x && Float32.cmp Clt x (single_int 1477) &&
   Float32.cmp Cle (Float32.sub (single_int (-2788))
     (Float32.div (single_int 3116) (single_int 4096))) z &&
   Float32.cmp Cle z (single_int (-2783)) &&
   match relaunch F.jp WallOrders.jp_atan L.end_floor (-23216)
                     (word 1133617635) x h z with
   | Some (_,u,w,v,y) =>
     (u=?b) && (w=?3308027904) && (v=?1133627959) && (y=? -23408)
   | _=>false end
 end.
Fixpoint sorted (prev:Z*Z*Z) (rows:list (Z*Z*Z*Z)) :=
 let '(a,b,c):=prev in
 match rows with
 | [] => true
 | (x,y,z,_)::r =>
   ((a<?x) || ((a=?x) && ((b<?y) || ((b=?y) && (c<?z))))) && sorted (x,y,z) r
 end.
Definition archive :=
 length aim_visits=316%nat /\
 fold_right (fun p n=>snd p + n) 0 aim_visits=855 /\
 sorted (0,0,0) aim_visits=true /\
 forall p, In p aim_visits -> visit p=true.
Lemma archived : archive.
Proof.
 unfold archive. split;[reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. apply forallb_forall. vm_compute. reflexivity.
Qed.

(** Use the observed two Z-changing contacts. The radius-50 push by
    893 occurs on movement 1 quarter 1, and 767 on 34 quarter 2.
    The other contacted walls are axial in X. The contact list and
    uninterrupted action are premises, not consequences of this check. *)
Definition walls d :=
 FrontData.coefficients d 893 (single_int 0) D.one (single_int 2810) &&
 FrontData.coefficients d 767 (single_int 0) (single_int (-1)) (single_int (-1778)) &&
 FrontData.coefficients d 772 D.one (single_int 0) (single_int 6869) &&
 FrontData.coefficients d 779 D.one (single_int 0) (single_int 6869).
Definition push normal offset z :=
 let d:=Float32.add (Float32.mul (single_int normal) z) (single_int offset) in
 if Float32.cmp Cle (Float32.abs d) (single_int 50) then
  Float32.add z (Float32.mul (single_int normal) (Float32.sub (single_int 50) d))
 else z.
Definition zq c v z :=
 Float32.add z (Float32.div (Float32.mul v c) (single_int 4)).
Fixpoint coast dirs (n:nat) yaw v z :=
 match n with
 | O => (yaw,L.bits v,L.bits z,L.bits z)
 | S r =>
   let '(y,w):=turn dirs yaw v (if (r<?22)%nat then 11760 else 13344) D.one in
   match A.dir dirs y with
   | Some (_,Init_float32 c) =>
     let q:=zq c w in
     match r with
     | O=>(y,L.bits w,L.bits (q z),L.bits (q (q z)))
     | S _=>
       let p:=if Nat.eqb r 39 then push 1 2810 (q z) else q z in
       let u:=if Nat.eqb r 6 then push (-1) (-1778) (q p) else q p in
       coast dirs r y w (q (q u)) end
   | _=>(0,0,0,0) end end.
Definition endpoint dirs :=
 coast dirs 40%nat (-23408) (word 1133627959) (word 3308027904)=
 (-4384,1132576537,3289065580,3287856080).
Lemma finals : endpoint F.jp /\ endpoint F.us /\
 walls EarlyGround.jp=true /\ walls EarlyGround.us=true.
Proof.
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;vm_compute;reflexivity.
Qed.

Local Open Scope R_scope.
Definition cuboid i j x y z :=
 In (i,j) cells /\
 IZR i<=x<=IZR i+8191/8192 /\ -1943<=y<= -1942 /\
 IZR j-IZR (maxrow j)/4096<=z<=IZR j.
Definition placed i j x y z :=
 cuboid i j x y z /\ y=real32 (Before1190.height_at
  (if (i=?1476)%Z then L.end_floor else L.start_floor) i j).
Lemma cover i j x y z : cuboid i j x y z -> AimWalls.rectangle x z.
Proof.
 intros [I [X [Y Zp]]].
 assert (B:forallb (fun p =>
  ((1470<=?fst p) && (fst p<=?1476) && (-2788<=?snd p) && (snd p<=? -2783))%Z)
  cells=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in B. specialize (B _ I). cbn [fst snd] in B.
 rewrite !andb_true_iff,!Z.leb_le in B.
 destruct B as [[[A1 A2] A3] A4]. apply IZR_le in A1,A2,A3,A4.
 unfold maxrow in Zp. unfold AimWalls.rectangle. destruct (j=? -2788)%Z;lra.
Qed.

Definition witnesses :=
  placed 1476 (-2783) (12098883/8192) (-15911371/8192) (-22800976/8192) /\
  placed 1472 (-2783) (12064379/8192) (-15911371/8192) (-22798680/8192).
Lemma located : witnesses.
Proof.
 assert (J: Before1190.height_at L.end_floor 1476 (-2783)=word 3304245707)
   by (apply Direct1597.bits;vm_compute;reflexivity).
 assert (U: Before1190.height_at L.start_floor 1472 (-2783)=word 3304245707)
   by (apply Direct1597.bits;vm_compute;reflexivity).
 assert (H:real32 (word 3304245707)= -15911371/8192).
 { change (-15911371 * /8192= -15911371/8192). lra. }
 split;unfold placed; split.
 - unfold cuboid. split; [cbn [cells In];intuition reflexivity|]. change (IZR (maxrow (-2783))) with 4095. lra.
 - change ((-15911371/8192)=real32 (Before1190.height_at L.end_floor 1476 (-2783))).
   now rewrite J,H.
 - unfold cuboid. split; [cbn [cells In];intuition reflexivity|]. change (IZR (maxrow (-2783))) with 4095. lra.
 - change ((-15911371/8192)=real32 (Before1190.height_at L.start_floor 1472 (-2783))).
   now rewrite U,H.
Qed.

(** At contact on 1585, assume the observed support selection, the
    X correction to -6819, and uninterrupted ordinary descent. *)
Definition landing := forall i j x s z a b,
 cuboid i j x (real32 s) z ->
 Direct1597.ordinary s 157 a -> Direct1597.ordinary s 158 b ->
 real32 (word 3313609705)<real32 a /\
 real32 (word 3313621124)-10<=real32 b<=real32 (word 3313621124).
Lemma impact : landing.
Proof.
 intros i j x s z a b [_ [_ [Y _]]] P Q.
 pose proof (proj2 (Direct1597.height _ _ _ P)) as U.
 pose proof (proj2 (Direct1597.height _ _ _ Q)) as V.
 change (Direct1597.dist 157) with 8811%Z in U.
 change (Direct1597.dist 158) with 8886%Z in V.
 change (real32 (word 3313609705)) with (-8498153 * /2048).
 change (real32 (word 3313621124)) with (-8509572 * /2048).
 lra.
Qed.

Definition boundary :=
 PinSpeed.source=true /\ PinLanding.roads /\
 A.mesh EarlyGround.jp /\ A.mesh EarlyGround.us /\
 routes F.jp WallOrders.jp_atan /\ routes F.us WallOrders.us_atan /\
 forallb (sample F.jp WallOrders.jp_atan) cells=true /\
 forallb (sample F.us WallOrders.us_atan) cells=true /\
 (forall i j x y z, cuboid i j x y z -> AimWalls.rectangle x z) /\
 archive /\ witnesses /\ landing /\ endpoint F.jp /\ endpoint F.us /\
 walls EarlyGround.jp=true /\ walls EarlyGround.us=true.
Theorem checked : boundary.
Proof.
 destruct midpoints as [J U].
 split;[exact PinSpeed.source_ok|]. split;[exact PinLanding.surface|].
 split;[exact (proj1 A.jp)|]. split;[exact (proj1 A.us)|].
 split;[exact jp|]. split;[exact us|]. split;[exact J|]. split;[exact U|].
 split;[exact cover|]. split;[exact archived|]. split;[exact located|]. exact (conj impact finals).
Qed.
End AimBoxes.
Theorem aim_boxes_checked : AimBoxes.boundary.
Proof. exact AimBoxes.checked. Qed.
