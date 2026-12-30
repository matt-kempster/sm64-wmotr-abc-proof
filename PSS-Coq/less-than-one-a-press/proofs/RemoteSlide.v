(** A dry PSS landing can request a slide even with INPUT_OFF_FLOOR.
    Separate local action and arithmetic facts from entry reachability. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Ctypes Floats Integers.
From LessThanOneAPress.Generated Require jp_mario us_mario jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 SlideSpeed ChargeLimit T11Ground T11Facing EarlyGround Brake868 Height868
 MeshCasts SkipGround StaticGap Plane32 Rebound14 Rebound19Cells Rebound19
 GroundChoice FreshSlide PinLanding PinLastWall LipOpt Oblique982 RoryCosine BounceClock.
Import ListNotations PSSMesh.
Module RemoteSlide.
Module G := SkipGround.
Module E := EarlyGround.
Module B := Brake868.
Module P := Plane32.
Module S := StaticGap.
Module R0 := Rebound19.
Module T := T11Facing.
Module L := PinLastWall.
Local Open Scope Z_scope.

(** Two different bits. Check the Y test separately from PinLanding.polls. *)
Definition off pos height input st :=
 match st with
 | Ssequence (Sset a p) (Ssequence (Sset b (Efield _ f _))
    (Sifthenelse (Ebinop Ogt (Etempvar c _) (Ebinop Oadd (Etempvar d _)
       (Econst_single k _) _) _)
     (Ssequence (Sset e (Efield _ u _)) (Sassign (Efield _ v _)
       (Ebinop Oor (Etempvar g _) (Econst_int flag _) _))) Sskip)) =>
   reads_axis (fun i=>Int.eq i Int.one) pos p && Pos.eqb f height &&
   Pos.eqb a c && Pos.eqb b d && Int.eq (Float32.to_bits k) (Int.repr 1120403456) &&
   Pos.eqb u input && Pos.eqb v input && Pos.eqb e g && Int.eq flag (Int.repr 4)
 | _=>false end.
(** Include the floor-class fallbacks, so the exclusion also covers a
    flat lower plane when the special terrain test returns false. *)
Definition thresholds := [1065098332;1064341426;1061796627;0].
Definition fallback fl norm axis f :=
 match fn_body f with
 | Ssequence _ (Ssequence (Ssequence (Scall (Some tmp) _ _)
   (Sswitch (Etempvar ti _)
    (LScons (Some 19) (Ssequence (Sset a (Econst_single k _)) Sbreak)
    (LScons (Some 20) (Ssequence (Sset b (Econst_single l _)) Sbreak)
    (LScons None (Ssequence (Sset c (Econst_single m _)) Sbreak)
    (LScons (Some 21) (Ssequence (Sset d (Econst_single n _)) Sbreak) LSnil))))))
   (Ssequence (Sset h (Efield _ i _)) (Ssequence
     (Sset j (Efield (Efield (Ederef (Etempvar o _) _) r _) s _))
     (Sreturn (Some (Ebinop Ole (Etempvar u _) (Etempvar w _) _)))))) =>
    Pos.eqb tmp ti && Pos.eqb a w && Pos.eqb b w && Pos.eqb c w && Pos.eqb d w &&
    Pos.eqb h o && Pos.eqb i fl && Pos.eqb r norm && Pos.eqb s axis && Pos.eqb j u &&
    forallb (fun p=> Int.eq (Float32.to_bits (fst p)) (Int.repr (snd p)))
       (combine [k;l;m;n] thresholds)
 | _=>false end.
Definition source :=
 occurs (off jp_mario._pos jp_mario._floorHeight jp_mario._input)
   (fn_body jp_mario.f_update_mario_geometry_inputs) &&
 occurs (off us_mario._pos us_mario._floorHeight us_mario._input)
   (fn_body us_mario.f_update_mario_geometry_inputs) &&
 fallback jp_mario._floor jp_mario._normal jp_mario._y jp_mario.f_mario_floor_is_slippery &&
 fallback us_mario._floor us_mario._normal us_mario._y us_mario.f_mario_floor_is_slippery.
Lemma source_ok : source=true. Proof. vm_compute;reflexivity. Qed.
Definition eligible t := Height868.slippery t ||
 existsb (fun k=>Float32.cmp Cle (normal_y (normal t)) (word k)) thresholds.

Definition fence (t:triangle) :=
 if (B.high B.px t <? 3280) || (4650 <? B.low B.px t) ||
    (B.high B.z t <? 6000) || (7330 <? B.low B.z t) then true else
 if B.high B.y t <? -1000 then negb (eligible t) else
 ((B.high B.px t <? 3770) || (4232 <? B.low B.px t) ||
  (B.high B.z t <? 6668) || (6990 <? B.low B.z t) ||
  (B.high (G.plane 15 36 (-100)) t <=? 350255)) &&
 ((B.high B.px t <? 3280) || (3800 <? B.low B.px t) ||
  (B.high B.z t <? 6775) || (7330 <? B.low B.z t) ||
  (B.high (G.plane 7 39 (-100)) t <=? 341078)).
Definition survey d :=
 forallb (fun u=>match u with Some t=>fence t | _=>false end)
   (S.group S.upward (S.whole d))=true.
Lemma meshes : survey E.jp /\ survey E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition below d := forall i t x z y,
 R0.query d i t x z -> R0.site (IZR x) y (IZR z) -> eligible t=true ->
 y+15/8<=real32 (R0.at_cell t x z).
Lemma below_ok d : P.all_faces d -> R0.data d -> survey d -> below d.
Proof.
 intros A D V i t x z y Q W K.
 destruct (R0.located _ _ _ _ _ A Q) as [h [M [_ H]]].
 destruct (G.project _ _ _ _ M) as [X [_ [Z0 R]]]. unfold G.spans in X,Z0.
 unfold survey in V. rewrite forallb_forall in V.
 specialize (V _ (S.member _ _ _ _ (proj1 Q))).
 change (fence t=true) in V. unfold fence in V.
 assert (U:3280<=IZR x<=4650 /\ 6000<=IZR z<=7330).
 { destruct W as [[L0 [M0 _]]|[[L0 [M0 _]]|[L0 [M0 _]]]];split;lra. }
 match type of V with context [if ?b then true else _] => destruct b eqn:F end.
 - rewrite !orb_true_iff,!Z.ltb_lt in F.
   repeat destruct F as [F|F];apply IZR_lt in F;lra.
 - destruct (B.high B.y t <? -1000)%Z eqn:J.
   + rewrite K in V;discriminate.
   + apply Z.ltb_ge in J. apply andb_true_iff in V as [V1 V2].
     destruct W as [[L0 [M0 [_ U0]]]|[[L0 [M0 [_ U0]]]|[L0 [M0 [_ U0]]]]].
     * specialize (R 15%Z 36%Z (-100)%Z).
       change (IZR (B.low (G.plane 15 36 (-100)) t)<=15*IZR x+36*IZR z+ -100*h<=
               IZR (B.high (G.plane 15 36 (-100)) t)) in R.
       rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in V1.
       destruct V1 as [[[[V1|V1]|V1]|V1]|V1];first [apply IZR_lt in V1|apply IZR_le in V1];lra.
     * specialize (R 7%Z 39%Z (-100)%Z).
       change (IZR (B.low (G.plane 7 39 (-100)) t)<=7*IZR x+39*IZR z+ -100*h<=
               IZR (B.high (G.plane 7 39 (-100)) t)) in R.
       rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in V2.
       destruct V2 as [[[[V2|V2]|V2]|V2]|V2];first [apply IZR_lt in V2|apply IZR_le in V2];lra.
     * pose proof (R0.terrain _ _ _ _ _ _ D (proj1 Q) M (conj L0 M0) J). lra.
Qed.

(** An immediate first quarter polls at the original feet height. The
    launch box is the selected floor query after the ground wall passes.
    For low targets the old inverse also encloses the pre-attempt point,
    since reversing a poll includes the no-displacement choice. Only this
    enclosure is assumed here. No prior floor near the feet is required. *)
Import Rebound19Cells.
Definition enclosure r t x y z px pz n vx vz u w :=
 R0.inside (launch r) x (real32 y) z /\
 ((B.high B.y t< -1000)%Z ->
   -94<=real32 (R0.aim px n vx)-real32 px<=94 ->
   -94<=real32 (R0.aim pz n vz)-real32 pz<=94 ->
   exists p, prior r=Some p /\ R0.inside p u (real32 y) w).
Definition barred d table := forall r i t x y z px pz n vx vz v k s u w,
 In r rows -> Rebound14.here y -> R0.query d i t x z -> R0.query d k s u w ->
 R0.run table px pz n vx vz (age r) v ->
 enclosure r t x y z px pz n vx vz u w ->
 real32 (R0.at_cell s u w)<=real32 y -> eligible s=true ->
 Float32.cmp Cgt y (Float32.add (R0.at_cell t x z) (single_int 100))=false.
Lemma barred_ok d table : R0.dry d -> R0.budget table -> below d -> barred d table.
Proof.
 intros D B0 C0 r i t x y z px pz n vx vz v k s u w I Y Q M R [A B1] H K.
 destruct R0.checked_rows as [_ W]. rewrite forallb_forall in W.
 specialize (W _ I). unfold R0.check in W. apply andb_true_iff in W as [W _].
 apply andb_true_iff in W as [G0 V].
 destruct (Z_le_gt_dec (-1000) (B.high B.y t)) as [N|N].
 - destruct (R0.in_gate _ _ _ _ G0 A) as [J U]. exact (proj2 (D _ _ _ _ _ Q N J Y U)).
 - destruct (B0 _ _ _ _ _ _ _ R) as [_ [DX DZ]].
   destruct (B1 ltac:(lia) DX DZ) as [p [J U]]. rewrite J in V.
   apply andb_true_iff in V as [V _].
   pose proof (C0 _ _ _ _ _ M (R0.in_prior p u _ w V U) K). lra.
Qed.

(** Positive local calculation. Incoming freefall landing, dry PSS,
    inherited A, neutral stick and no competing cancel. In particular
    the stored slide vector, not just forward speed, is supplied. *)
Local Open Scope Z_scope.
Definition descriptor handler desc f (v:globvar Ctypes.type) :=
 match fn_body f,gvar_init v with
 | Ssequence (Ssequence (Scall (Some a) (Evar h _)
      [_;Eaddrof (Evar b _) _;_])
      (Sifthenelse (Etempvar c _) (Sreturn (Some (Econst_int n _))) Sskip)) _,
   [_;_;_;_;_;_;Init_int32 code] =>
   Pos.eqb handler h && Pos.eqb b desc && Pos.eqb a c &&
   Int.eq n Int.one && Int.eq code (Int.repr 80)
 | _,_=>false end.
Module M := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Definition entry :=
 descriptor M._common_landing_cancels M._sFreefallLandAction M.f_act_freefall_land
    M.v_sFreefallLandAction &&
 descriptor U._common_landing_cancels U._sFreefallLandAction U.f_act_freefall_land
    U.v_sFreefallLandAction.
Lemma entry_ok : entry=true. Proof. vm_compute;reflexivity. Qed.
Definition remote_bits raw := Int.or (Int.or raw (Int.repr 8)) (Int.repr 4).
Lemma both raw :
 Int.and (remote_bits raw) (Int.repr 8)=Int.repr 8 /\
 Int.and (remote_bits raw) (Int.repr 4)=Int.repr 4.
Proof.
 unfold remote_bits. split;apply Int.same_bits_eq;
 intros i Hi;rewrite !Int.bits_and,!Int.bits_or by assumption.
 - destruct (Int.testbit (Int.repr 8) i),(Int.testbit raw i),
     (Int.testbit (Int.repr 4) i);reflexivity.
 - destruct (Int.testbit (Int.repr 8) i),(Int.testbit raw i),
     (Int.testbit (Int.repr 4) i);reflexivity.
Qed.
Definition pad :=
 remote_bits (Int.repr 160)=Int.repr 172 /\
 Int.and (Int.repr 172) (Int.repr 2)=Int.zero /\
 FreshSlide.good (Int.repr (-32768)) (Int.repr (-32768))=true /\
 FreshSlide.choice true=Int.repr 8651858.
Lemma pad_ok : pad. Proof. unfold pad;repeat split;reflexivity. Qed.

Definition high y h := Float32.cmp Cgt y (Float32.add h (single_int 100)).
Definition neutral table :=
 match nth_error (T.dirs table) (RoryCosine.bin (-32768)) with
 | Some (Init_float32 a,Init_float32 c) =>
   let x:=single_int 2000 in let z:=single_int (-2400) in let y:=single_int (-1740) in
   let n:=P.make L.end_floor in
   let accel:=Float32.mul (single_int 10) (speed32 (P.cx n) (P.cz n)) in
   let dx:=Float32.mul (single_int 365) a in let dz:=Float32.mul (single_int 365) c in
   let speed:=speed32 dx dz in
   let out:=fun v t=>Float32.mul
    (Float32.add (Float32.div (Float32.mul v speed) speed) (Float32.mul accel t))
    (Oblique982.factor (single_int 0) (single_int 1)) in
   let vx:=out dx a in let vz:=out dz c in
   let newx:=R0.aim x (P.cy n) vx in let newz:=R0.aim z (P.cy n) vz in
   match L.ground true x z,L.ground true newx newz with
   | Some h,Some h1 =>
     if eligible L.end_floor && negb (Float32.cmp Clt (P.cy n) (word 1049997758)) &&
        high y h && high y h1 && L.clear x y z && L.clear newx y newz &&
        Float32.cmp Ceq newx x && Float32.cmp Cgt (speed32 vx vz) (single_int 350)
     then Some (L.bits h,L.bits vz,L.bits (speed32 vx vz),L.bits newz,L.bits h1)
     else None
   | _,_=>None end
 | _=>None end.
Definition launched table := neutral table=Some (3303932660,3283310116,1135826468,3306918811,3304005405).
Lemma local_launch : launched T.jp /\ launched T.us.
Proof. split;vm_compute;reflexivity. Qed.

Definition boundary :=
 source=true /\ entry=true /\ PinLanding.boundary /\ BounceClock.source /\
 (forall raw, Int.and (remote_bits raw) (Int.repr 8)=Int.repr 8 /\
              Int.and (remote_bits raw) (Int.repr 4)=Int.repr 4) /\
 pad /\ launched T.jp /\ launched T.us /\
 R0.all_rows /\ below E.jp /\ below E.us /\ barred E.jp T.jp /\ barred E.us T.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [A B0]. destruct R0.meshes as [J U0]. destruct meshes as [V W].
 pose proof (below_ok _ A J V) as X. pose proof (below_ok _ B0 U0 W) as Y.
 destruct R0.checked as (_&_&_&_&_&D&E0&F&G0&_).
 split;[exact source_ok|]. split;[exact entry_ok|]. split;[exact PinLanding.checked|].
 split;[exact BounceClock.source_ok|]. split;[exact both|]. split;[exact pad_ok|].
 split;[exact (proj1 local_launch)|]. split;[exact (proj2 local_launch)|].
 split;[exact R0.checked_rows|]. split;[exact X|]. split;[exact Y|].
 exact (conj (barred_ok _ _ D F X) (barred_ok _ _ E0 G0 Y)).
Qed.
End RemoteSlide.
Theorem remote_slide_checked : RemoteSlide.boundary.
Proof. exact RemoteSlide.checked. Qed.
