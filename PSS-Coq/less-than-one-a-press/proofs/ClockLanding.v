(** Invert the final ordinary airborne butt-slide update into the smaller
    1033 patch. Wall preimages and the long approach are separate checks.
    This is local flight arithmetic, not a controller reachability claim. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Ctypes Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
 jp_mario_step us_mario_step jp_mario us_mario.
From PSS.Proofs Require Import Source RailGate Mesh GroundSource GroundSpeed FrontData
 T11Ground T11Facing T11Floor EarlyGround Brake868 Flight1191 StaticGap Headroom
 Supported1597 Landing1494 BounceClock YawDynamics TwinLanding TwinCuboids
 PinShift RorySteering Aim1001.
Import ListNotations.
Module ClockLanding.
Local Open Scope Z_scope.
Module F:=T11Facing.
Module G:=T11Ground.
Module E:=EarlyGround.
Module A:=Flight1191.
Module H:=Headroom.
Module C:=BounceClock.

(** Match the shared product stored into slideVel and the movement vector. *)
Definition axis m f v tab dst vel (cosine:bool) (s:statement) :=
 match s with
 | Ssequence
    (Ssequence
      (Ssequence (Sset x a)
       (Ssequence (Sset y b)
        (Ssequence (Sset k (Ederef (Ebinop Oadd base
          (Ebinop Oshr (Ecast (Etempvar y' _) (Tint I16 Unsigned _)) (Econst_int r _) _) _) _))
         (Sset p (Ecast (Ebinop Omul (Etempvar x' _) (Etempvar k' _) _) _)))))
      (Sassign d (Etempvar p' _)))
    (Sassign w (Etempvar p'' _)) =>
   Aim1001.member m v a && reads_axis (fun i=>Int.eq i Int.one) f b &&
   F.table_base tab cosine base && Int.eq r (Int.repr 4) &&
   Pos.eqb x x' && Pos.eqb y y' && Pos.eqb k k' && Pos.eqb p p' && Pos.eqb p p'' &&
   Aim1001.member m dst d &&
   reads_axis (fun i=>Int.eq i (Int.repr (if cosine then 2 else 0))) vel w
 | _=>false end.
Definition air m f v tab sx sz vel stored turn act :=
 let body:=fn_body turn in
 occurs (axis m f v tab sx vel false) body &&
 occurs (axis m f v tab sz vel true) body &&
 C.matches (C.events (C.writes stored) body) [] &&
 C.matches (C.events (C.writes stored) (fn_body act)) [].
Definition unchanged field (a b:function) :=
 C.matches (C.events (C.writes field) (fn_body a)) [] &&
 C.matches (C.events (C.writes field) (fn_body b)) [].
Module JP.
Import jp_mario_actions_airborne.
Definition check :=
 air _m _faceAngle _forwardVel _gSineTable _slideVelX _slideVelZ _vel _slideYaw
    f_update_air_with_turn f_act_butt_slide_air &&
 unchanged jp_mario_step._slideYaw jp_mario_step.f_perform_air_step
   jp_mario_step.f_perform_air_quarter_step &&
 unchanged jp_mario._slideYaw jp_mario.f_set_mario_action jp_mario.f_set_mario_action_moving.
End JP.
Module US.
Import us_mario_actions_airborne.
Definition check :=
 air _m _faceAngle _forwardVel _gSineTable _slideVelX _slideVelZ _vel _slideYaw
    f_update_air_with_turn f_act_butt_slide_air &&
 unchanged us_mario_step._slideYaw us_mario_step.f_perform_air_step
   us_mario_step.f_perform_air_quarter_step &&
 unchanged us_mario._slideYaw us_mario.f_set_mario_action us_mario.f_set_mario_action_moving.
End US.
Lemma stores : JP.check=true /\ US.check=true.
Proof. split; vm_compute; reflexivity. Qed.

Definition sx := word 3212352659.
Definition sz := word 1047805160.
Definition trig table := RorySteering.lookup table (-13863) sx sz.
Lemma trig_ok : trig F.jp /\ trig F.us.
Proof. split;vm_compute;reflexivity. Qed.

Definition cells := [(745,-5791);(810,-5807);(875,-5823);(940,-5839)].
Definition rail:=word 3306343707.
Definition floor d i := Brake868.decode d (i-683).
Definition stack d x z :=
 Supported1597.under x z (StaticGap.group StaticGap.upward (StaticGap.whole d)).
Definition mesh d :=
 stack d 680 (-5775)=[floor d 853;floor d 1033;floor d 1652] /\
 (exists t, floor d 1033=Some t /\ FrontData.same (H.height t 680 (-5775)) rail=true /\
    Float32.cmp Cge (normal_y (PSSMesh.normal t)) (word 1065098332)=false) /\
 (exists u, floor d 1504=Some u /\
  forall p, In p cells ->
   let '(x,z):=p in
   stack d x z=[floor d 853;Some u;floor d 1652] /\
   TwinCuboids.le (word 3306727738) (H.height u x z)=true /\
   Float32.cmp Cgt rail (Float32.add (H.height u x z) (single_int 100))=false).
Lemma meshes : mesh E.jp /\ mesh E.us.
Proof.
 split;unfold mesh;split;[vm_compute;reflexivity| |vm_compute;reflexivity|].
 all: split; [eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]|].
 all: eexists;split;[vm_compute;reflexivity|].
 all: intros p [<-|[<-|[<-|[<-|[]]]]].
 all: split; [vm_compute;reflexivity | split; vm_compute; reflexivity].
Qed.

Local Open Scope R_scope.
(** Each constructor uses the same binary32 component, since the analog
    update occurs once before this entire movement. *)
Inductive leg (v:float32) : nat -> float32 -> float32 -> Prop :=
| done : forall x, leg v 0 x x
| more : forall i x y, G.finite_position x -> leg v i (A.air x v) y -> leg v (S i) x y.
Lemma summed v n x y :
 finite32 v -> -512<=real32 v<=512 -> leg v n x y ->
 -IZR (Z.of_nat n)/50<=real32 y-(real32 x+IZR (Z.of_nat n)*real32 v/4)<=IZR (Z.of_nat n)/50.
Proof.
 intros V L T. induction T as [x|i x y [X B] _ I].
 - change (IZR (Z.of_nat 0)) with 0. lra.
 - destruct (A.air_ok _ _ X ltac:(lra) V L) as [_ D].
   rewrite Nat2Z.inj_succ, succ_IZR. lra.
Qed.

Definition patch x z :=
 680325/1000<=real32 x<=680357/1000 /\
 -5775458/1000<=real32 z<= -5775394/1000.
Definition speeds v := finite32 v /\ 268195/1000<=real32 v<=268250/1000.
Lemma components v : speeds v ->
 finite32 (Float32.mul v sx) /\ -26051/100<=real32 (Float32.mul v sx)<= -26045/100 /\
 finite32 (Float32.mul v sz) /\ 63967/1000<=real32 (Float32.mul v sz)<=63982/1000.
Proof.
 intros [V L]. assert (X:finite32 sx) by (vm_compute;reflexivity).
 assert (Z0:finite32 sz) by (vm_compute;reflexivity).
 assert (R:real32 sx= -16293011/16777216) by reflexivity.
 assert (S0:real32 sz=16006376/67108864) by reflexivity.
 destruct (G.mul13 _ _ V X ltac:(rewrite R;lra)) as [U [_ D]].
 destruct (G.mul13 _ _ V Z0 ltac:(rewrite S0;lra)) as [W [_ K]].
 rewrite R in D. rewrite S0 in K. split; [exact U|]. split; [lra|]. split; [exact W|lra].
Qed.

Lemma enclose (n k:Z): IZR n-1<IZR k<IZR n+1 -> n=k.
Proof.
 intros [L U]. assert (H: (n-1<k<n+1)%Z) by (split;apply lt_IZR;[rewrite minus_IZR|rewrite plus_IZR];lra). lia.
Qed.
Lemma previous i x z a b v :
 (1<=i<=4)%nat -> speeds v -> patch a b ->
 leg (Float32.mul v sx) i x a -> leg (Float32.mul v sz) i z b ->
 In (T11Floor.index x,T11Floor.index z) cells.
Proof.
 intros N V [P Q] T U.
 destruct (components _ V) as [X [L [Z0 K]]].
 pose proof (summed _ _ _ _ X ltac:(lra) T) as R.
 pose proof (summed _ _ _ _ Z0 ltac:(lra) U) as S0.
 assert (B:1<=IZR (Z.of_nat i)<=4) by (split;apply IZR_le;lia).
 assert (D: 0<real32 x /\ real32 z<0).
 { assert (-26051/100*4<=IZR (Z.of_nat i)*real32 (Float32.mul v sx)<=0) by nra.
   assert (0<=IZR (Z.of_nat i)*real32 (Float32.mul v sz)<=64*4) by nra. lra. }
 unfold T11Floor.index. rewrite Ztrunc_floor,Ztrunc_ceil by lra.
 pose proof (Zfloor_ub (real32 x)). pose proof (Zfloor_lb (real32 x)).
 pose proof (Zceil_ub (real32 z)). pose proof (Zceil_lb (real32 z)).
 assert (F0: (i=1 \/ i=2 \/ i=3 \/ i=4)%nat) by lia.
 unfold cells. destruct F0 as [-> | [-> | [-> | ->]]]; cbn [In].
 1: change (IZR (Z.of_nat 1)) with 1 in *.
 2: change (IZR (Z.of_nat 2)) with 2 in *.
 3: change (IZR (Z.of_nat 3)) with 3 in *.
 4: change (IZR (Z.of_nat 4)) with 4 in *.
 1: left; f_equal; apply enclose; lra.
 1: right; left; f_equal; apply enclose; lra.
 1: right; right; left; f_equal; apply enclose; lra.
 1: right; right; right; left; f_equal; apply enclose; lra.
Qed.

Definition excluded d table :=
 forall i x z a b v sn cs, (1<=i<=4)%nat -> speeds v -> patch a b ->
 RorySteering.lookup table (-13863) sn cs ->
 leg (Float32.mul v sn) i x a -> leg (Float32.mul v cs) i z b ->
 exists u, floor d 1504=Some u /\
   stack d (T11Floor.index x) (T11Floor.index z)=[floor d 853;Some u;floor d 1652] /\
   let h:=H.height u (T11Floor.index x) (T11Floor.index z) in
   real32 rail-real32 h < 9376/100 /\
   Float32.cmp Cgt rail (Float32.add h (single_int 100))=false.
Lemma exclude d table : mesh d -> trig table -> excluded d table.
Proof.
 intros [_ [_ [u [I M]]]] T i x z a b v s c N V P X Z0 Q.
 unfold trig,RorySteering.lookup in T. unfold RorySteering.lookup in X.
 rewrite T in X. inversion X;subst s c.
 specialize (M _ (previous _ _ _ _ _ _ N V P Z0 Q)).
 destruct M as [L [Y R]]. exists u. split;[exact I|]. split;[exact L|].
 split;[|exact R]. pose proof (TwinCuboids.le_ok _ _ Y).
 assert (D:real32 rail= -9620763/4096) by reflexivity.
 assert (F0:real32 (word 3306727738)= -10004794/4096) by reflexivity. lra.
Qed.

Definition boundary :=
 JP.check=true /\ US.check=true /\ Landing1494.JP.source=true /\ Landing1494.US.source=true /\
 E.drop_guards=true /\ TwinLanding.code=true /\ YawDynamics.code=true /\
 mesh E.jp /\ mesh E.us /\ excluded E.jp F.jp /\ excluded E.us F.us.
Theorem checked : boundary.
Proof.
 destruct stores as [J U]. destruct meshes as [A0 B0]. destruct trig_ok as [T W].
 destruct Landing1494.checked as [_ [P [Q _]]].
 exact (conj J (conj U (conj P (conj Q (conj E.drop_guards_ok
   (conj TwinLanding.code_ok (conj YawDynamics.source_checked (conj A0
   (conj B0 (conj (exclude _ _ A0 T) (exclude _ _ B0 W))))))))))).
Qed.
End ClockLanding.
Theorem clock_landing_checked : ClockLanding.boundary.
Proof. exact ClockLanding.checked. Qed.
