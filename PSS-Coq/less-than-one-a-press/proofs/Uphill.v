(** Conditional checks for the controller climb. We check the wall speed
    floor at its Clight site and the arithmetic for a repeated contact.
    We do not infer the contact, floor selection, or control path. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Integers Floats IEEE754_extra.
From LessThanOneAPress.Generated Require jp_math_util us_math_util
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing
 EarlyGround EastTurn RoryCosine LipBound PinShift.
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
        if id=?1412 then FrontData.same gz (word 1069205018)
        else if id=?1409 then FrontData.same gx (word 3193320837) &&
            Float32.cmp Clt gx (Float32.div (single_int (-1)) (single_int 5))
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
 forallb (check d arc dirs) (1412::1409::floors) &&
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
(** Following the second 1067 hit on sample 6700 the stored vector is
    (0,-4). Bound both steering operations, including use of the updated
    X for the Z operation, then normalize and apply 1409's actual slope.
    This is a velocity result before any new wall resolution. *)
Module C := ChargeLimit.
Module O := Oblique982.
Module T := T11Ground.
Local Transparent Float32.sub Float32.div.
Definition zero := word 0.
Definition up := single_int (-4).
Definition slopeX := word 3193320837.

Lemma turned m t f : O.stick m t f ->
 let a:=O.rot zero up m t in let b:=PinShift.second zero up m t in
 finite32 a /\ -202/1000<=real32 a<=202/1000 /\
 393/100<=real32 (speed32 a b).
Proof.
 intros S a b.
 pose proof S as [M [H [F [G Q]]]]. unfold C.squares in Q.
 assert (L: -1001/1000<=real32 t<=1001/1000) by nra.
 destruct (exact_int (-4) ltac:(lia)) as [U J].
 change (real32 up= -4) in U. change (finite32 up) in J.
 assert (Z:real32 zero=0) by reflexivity.
 assert (R:real32 O.turn=13421773/268435456) by reflexivity.
 destruct (T.mul13 up m J M ltac:(rewrite U;lra)) as [P [_ D]].
 rewrite U in D.
 assert (B: -4005/1000<=real32 (Float32.mul up m)*real32 t<=4005/1000) by nra.
 destruct (T.mul13 _ _ P F ltac:(lra)) as [P1 [_ D1]].
 destruct (T.mul13 _ O.turn P1 ltac:(vm_compute;reflexivity)
           ltac:(rewrite R;lra)) as [P2 [_ D2]]. rewrite R in D2.
 destruct (T.plus13 zero _ ltac:(vm_compute;reflexivity) P2
           ltac:(lra)) as [P3 [_ D3]].
 change (finite32 a) in P3.
 assert (A: -202/1000<=real32 a<=202/1000) by (unfold a,O.rot; lra).
 split;[exact P3|]. split;[exact A|].
 clear - S A P3 U J.
 destruct (PinShift.term a m t f (202/1000) S P3 ltac:(lra) ltac:(lra)) as [K V].
 set (d:=PinShift.turn_term a m t) in *.
 pose proof (T.round13 (real32 up-real32 d) ltac:(lra)) as E.
 assert (W:Rabs (rn (real32 up-real32 d))<huge)
   by (apply Rabs_lt;pose proof huge_size;lra).
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE
   up d J K) as Y. fold rn in Y. rewrite Rlt_bool_true in Y by exact W.
 destruct Y as [Y [Fb _]]. change (real32 b=rn (real32 up-real32 d)) in Y.
 assert (Ba:small_speed a) by (split;[exact P3|lra]).
 assert (Bb:small_speed b) by (split;[exact Fb|lra]).
 pose proof (PinShift.positive _ _ Ba Bb) as Pos.
 destruct (C.speed_err _ _ Ba Bb) as [_ E0]. unfold C.squares in E0.
 assert (Zb:real32 b<= -397/100) by lra.
 clear - Zb E0 Pos. nra.
Qed.

Lemma scaled a n : finite32 a -> -202/1000<=real32 a<=202/1000 ->
 393/100<=real32 n -> finite32 (C.normed four n a) /\
 -206/1000<=real32 (C.normed four n a)<=206/1000.
Proof.
 intros F A N. destruct (exact_int 4 ltac:(lia)) as [V F4].
 change (real32 four=4) in V.
 destruct (T.mul13 a four F ltac:(vm_compute;reflexivity) ltac:(rewrite V;lra))
     as [P [_ B]]. rewrite V in B.
 set (p:=Float32.mul a four) in *.
 assert (L:real32 n<>0) by lra.
 set (q:=real32 p/real32 n).
 assert (E:q*real32 n=real32 p) by (unfold q;field;assumption).
 assert (D: -2058/10000<=q<=2058/10000) by nra.
 pose proof (C.r10 q ltac:(lra)) as W.
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p n L) as J.
 fold rn in J. fold real32 in J. fold q in J.
 assert (R:Rabs (rn q)<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in J by exact R. destruct J as [I [G _]].
 change (real32 (C.normed four n a)=rn q) in I.
 split;[exact (eq_trans G P)|lra].
Qed.

Definition after1067 m t f :=
 let a:=O.rot zero up m t in let b:=PinShift.second zero up m t in
 LipBound.apply_loss (C.normed (speed32 zero up) (speed32 a b) a) slopeX (O.factor m f).
Definition bend := forall m t f, O.stick m t f -> real32 (after1067 m t f)<0.
Lemma bend_ok : bend.
Proof.
 intros m t f S. destruct (turned m t f S) as [P [A N]].
 destruct (scaled _ _ P A N) as [Q B].
 pose proof (O.friction _ _ _ S) as H.
 assert (F:95/100<=real32 (O.factor m f)<=1000002/1000000) by nra.
 assert (D:real32 slopeX= -14038405/67108864) by reflexivity.
 destruct (LipBound.after_loss _ slopeX (O.factor m f) Q ltac:(lra)
    ltac:(vm_compute;reflexivity) ltac:(lra) (C.notzero (O.factor m f) ltac:(lra)) ltac:(lra))
    as [_ E].
 assert (R:speed32 zero up=four) by (apply C.bits_eq;vm_compute;reflexivity).
 unfold after1067. rewrite R.
 clear - B F D E. nra.
Qed.

(** The positive signed glancing test, conditional on the last upper
    quarter-step contact. Its return constant and both inclusive bounds
    are checked in the generated ground-step functions by EastTurn. *)
Local Open Scope Z_scope.
Definition gap (a : Z) := Int.signed (Int.sign_ext 16 (Int.repr (-18872-a))).
Definition glances a := 10922 <= gap a <= 21845.
Definition angles :=
 EastTurn.JP.code=true /\ EastTurn.US.code=true /\
 EastTurn.yaw EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) 1067=Some (-18872) /\
 EastTurn.yaw EarlyGround.us (gvar_init us_math_util.v_gArctanTable) 1067=Some (-18872) /\
 gap 24803=21861 /\ gap 25315=21349 /\ ~ glances 24803 /\ glances 25315.
Lemma angles_ok : angles.
Proof.
 assert (A:gap 24803=21861) by (vm_compute;reflexivity).
 assert (B:gap 25315=21349) by (vm_compute;reflexivity).
 unfold angles. do 4 (split;[vm_compute;reflexivity|]).
 unfold glances. rewrite A,B. lia.
Qed.

(** The third hit reaches floor 1412 briefly. Enclose the next post-slope
    Z component in a whole rectangle of incoming vectors. Positions, floor
    admission and any later wall corrections are separate questions. *)
Local Open Scope R_scope.
Definition lipZ := word 1069205018.
Definition lip_box x z := finite32 x /\ finite32 z /\
 -15/10<=real32 x<= -12/10 /\ -7/10<=real32 z<=0.

Lemma turn_lip x z m t f : lip_box x z -> O.stick m t f ->
 let a:=O.rot x z m t in let b:=PinShift.second x z m t in
 finite32 b /\ -8/10<=real32 b<=1/10 /\
 0<real32 (speed32 x z)<=174/100 /\ 103/100<=real32 (speed32 a b).
Proof.
 intros [X [Z0 [U V]]] H a b.
 destruct (PinShift.term z m t f (7/10) H Z0 ltac:(lra) ltac:(lra)) as [I Q].
 destruct (T.plus13 _ _ X I ltac:(lra)) as [A [_ W]].
 change (finite32 a) in A.
 assert (M: -155/100<=real32 a<= -115/100) by
   (unfold a,O.rot;unfold PinShift.turn_term in *;lra).
 destruct (PinShift.term a m t f (155/100) H A ltac:(lra) ltac:(lra)) as [J R].
 set (d:=PinShift.turn_term a m t) in *.
 pose proof (T.round13 (real32 z-real32 d) ltac:(lra)) as B0.
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE z d Z0 J) as E.
 assert (Bound:Rabs (rn (real32 z-real32 d))<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 fold rn in E. rewrite Rlt_bool_true in E by exact Bound.
 destruct E as [G0 [F0 _]]. change (real32 b=rn (real32 z-real32 d)) in G0.
 change (finite32 b) in F0.
 assert (N: -8/10<=real32 b<=1/10) by lra.
 split;[exact F0|]. split;[exact N|]. split.
 - assert (Sx:small_speed x) by (split;[exact X|lra]).
   assert (Sz:small_speed z) by (split;[exact Z0|lra]).
   pose proof (PinShift.positive _ _ Sx Sz) as P.
   destruct (C.speed_err _ _ Sx Sz) as [_ D]. unfold C.squares in D.
   clear - P D U V. nra.
 - assert (Sa:small_speed a) by (split;[exact A|lra]).
   assert (Sb:small_speed b) by (split;[exact F0|lra]).
   pose proof (PinShift.positive _ _ Sa Sb) as P.
   destruct (C.speed_err _ _ Sa Sb) as [_ D]. unfold C.squares in D.
   clear - P D M N. nra.
Qed.

Lemma norm_lip b old new : finite32 b -> -8/10<=real32 b<=1/10 ->
 0<real32 old<=174/100 -> 103/100<=real32 new ->
 finite32 (C.normed old new b) /\ -136/100<=real32 (C.normed old new b)<=1.
Proof.
 intros F B H N.
 destruct (T.mul13 b old F (C.notzero old ltac:(lra)) ltac:(nra)) as [P [_ D]].
 set (p:=Float32.mul b old) in *.
 assert (L:real32 new<>0) by lra.
 set (q:=real32 p/real32 new).
 assert (E:q*real32 new=real32 p) by (unfold q;field;assumption).
 assert (U: -1393/1000<=real32 p<=18/100) by nra.
 assert (K: -1359/1000<=q<=1/2) by nra.
 pose proof (C.r10 q ltac:(lra)) as W.
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new L) as J.
 fold rn in J. fold real32 in J. fold q in J.
 assert (R:Rabs (rn q)<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in J by exact R. destruct J as [I [G _]].
 change (real32 (C.normed old new b)=rn q) in I.
 split;[exact (eq_trans G P)|lra].
Qed.

Definition nextZ x z m t f :=
 let a:=O.rot x z m t in let b:=PinShift.second x z m t in
 LipBound.apply_loss (C.normed (speed32 x z) (speed32 a b) b) lipZ (O.factor m f).
Definition reversal := lip_box (word 3215569661) (word 3206219801) /\
 forall x z m t f, lip_box x z -> O.stick m t f -> 9/100<real32 (nextZ x z m t f).
Lemma reversal_ok : reversal.
Proof.
 split.
 - unfold lip_box. split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
   assert (X:real32 (word 3215569661)= -11121405/8388608) by reflexivity.
   assert (Z:real32 (word 3206219801)= -10160153/16777216) by reflexivity.
   rewrite X,Z. lra.
 - intros x z m t f L H.
   destruct (turn_lip x z m t f L H) as [F [B [P N]]].
   destruct (norm_lip _ _ _ F B P N) as [J K].
   pose proof (O.friction _ _ _ H) as E.
   assert (M:95/100<=real32 (O.factor m f)<=1000002/1000000) by nra.
   assert (D:real32 lipZ=12240410/8388608) by reflexivity.
   destruct (LipBound.after_loss _ lipZ (O.factor m f) J ltac:(lra)
     ltac:(vm_compute;reflexivity) ltac:(lra) (C.notzero (O.factor m f) ltac:(lra)) ltac:(lra))
     as [_ W].
   unfold nextZ. clear - K D M W. nra.
Qed.
Definition boundary := source=true /\ maps=true /\ Oblique982.code=true /\ steering /\
 C.source=true /\ bend /\ angles /\ reversal.
Lemma checked : boundary.
Proof. exact (conj source_ok (conj maps_ok (conj Oblique982.code_checked
 (conj away (conj C.source_checked (conj bend_ok (conj angles_ok reversal_ok))))))). Qed.
End Uphill.
Theorem uphill_checked : Uphill.boundary.
Proof. exact Uphill.checked. Qed.
