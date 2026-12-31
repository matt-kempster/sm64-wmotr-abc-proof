(** The full road width on the first uphill bend, including both rail
    boundaries and the western 785/1130 joint. Only a static floor query
    with the indicated input band and list priority is certified. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate GroundSource
 EarlyGround Brake868 SkipGround StaticGap Plane32 T11Ground T11Floor
 Headroom RoadPoll RoryArch RailApproach Seam770.
Import PSSMesh ListNotations.
Module BendWest.
Module S := Seam770.
Module A := RailApproach.
Module E := EarlyGround.
Module B := Brake868.
Module R0 := RoadPoll.
Module D := StaticGap.
Module W := PSSWindow.
Module G := SkipGround.
Module H := Headroom.
Module P := Plane32.
Local Open Scope Z_scope.

(** Check a direct store to m->vel[1] in the sequential body.
    Do not accept a store inside a branch or loop. *)
Fixpoint vertical_zero m vel s :=
 match s with
 | Ssequence a b => vertical_zero m vel a || vertical_zero m vel b
 | Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) f _)
                    (Econst_int i _) _) _) (Econst_single v _) =>
   Pos.eqb m p && Pos.eqb f vel && Int.eq i Int.one &&
   Int.eq (Float32.to_bits v) Int.zero
 | _ => false
 end.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Definition source :=
 vertical_zero J._m J._vel (fn_body J.f_update_sliding_angle) &&
 vertical_zero U._m U._vel (fn_body U.f_update_sliding_angle).
Lemma resets : source=true. Proof. vm_compute;reflexivity. Qed.

Definition bend x z := -2797<=z<= -1778 /\ x<= -5822 /\
 28*(-1778-z)<=1019*(x+6869) /\ 832*(x+5845)<=23*(-1778-z).
Definition t1389 : triangle :=
 ((-6439,-3913,-2723),(-6460,-4034,-1778),(-5845,-4034,-1778)).
Definition t1404 : triangle :=
 ((-5923,-3941,-2629),(-6439,-3913,-2723),(-5845,-4034,-1778)).
Definition t1405 : triangle :=
 ((-6226,-3789,-3535),(-6439,-3913,-2723),(-5923,-3941,-2629)).
Definition t1406 : triangle :=
 ((-6439,-3913,-2723),(-6841,-3890,-2797),(-6460,-4034,-1778)).
Definition t1407 : triangle :=
 ((-6226,-3789,-3535),(-6564,-3740,-3761),(-6439,-3913,-2723)).
Definition t1408 : triangle :=
 ((-6841,-3890,-2797),(-6869,-4034,-1778),(-6460,-4034,-1778)).
Definition t1409 : triangle :=
 ((-5822,-3941,-2610),(-5923,-3941,-2629),(-5845,-4034,-1778)).
Definition t1411 : triangle :=
 ((-5923,-3941,-2629),(-5855,-3842,-3287),(-6226,-3789,-3535)).
Definition t1412 : triangle :=
 ((-5855,-3842,-3287),(-5923,-3941,-2629),(-5822,-3941,-2610)).
Definition t1416 : triangle :=
 ((-6564,-3740,-3761),(-6841,-3890,-2797),(-6439,-3913,-2723)).
Definition t1420 : triangle :=
 ((-5685,-3842,-3173),(-5855,-3842,-3287),(-5822,-3941,-2610)).
Definition faces d :=
 D.is_face D.upward d 706 t1389 /\
 D.is_face D.upward d 721 t1404 /\
 D.is_face D.upward d 722 t1405 /\
 D.is_face D.upward d 723 t1406 /\
 D.is_face D.upward d 724 t1407 /\
 D.is_face D.upward d 725 t1408 /\
 D.is_face D.upward d 726 t1409 /\
 D.is_face D.upward d 728 t1411 /\
 D.is_face D.upward d 729 t1412 /\
 D.is_face D.upward d 733 t1416 /\
 D.is_face D.upward d 737 t1420.
Lemma maps : faces E.jp /\ faces E.us.
Proof. unfold faces,D.is_face. repeat split;try lia;vm_compute;reflexivity. Qed.

(** Split along projected triangle edges. Check each leaf on its
    entire part of the polygon, with inclusive seams. *)
Lemma cover d x z : faces d -> bend x z ->
 exists i t, D.is_face D.upward d i t /\ W.passes x z t /\
 -4034<=R0.priority t /\ B.high (G.plane 12 130 1000) t<= -4300000.
Proof.
 intros [F1389 [F1404 [F1405 [F1406 [F1407 [F1408 [F1409 [F1411 [F1412 [F1416 F1420]]]]]]]]]] V. unfold bend in V.
 destruct (Z_le_dec (-5905322) (1019*x - 381*z)).
 {
  destruct (Z_le_dec 3855364 (-677*x + 33*z)).
  {
   destruct (Z_le_dec (-6142038) (945*x + 21*z)).
   {
    destruct (Z_le_dec 4467393 (-945*x + 594*z)).
    {
     exists 706,t1389. split;[exact F1389|].
     split;[unfold t1389,W.passes,W.det;lia|split;vm_compute;easy].
    }
    destruct (Z_le_dec (-5808467) (812*x + 213*z)).
    {
     destruct (Z_le_dec (-799802) (-94*x + 516*z)).
     {
      destruct (Z_le_dec 4835411 (-851*x + 78*z)).
      {
       exists 721,t1404. split;[exact F1404|].
       split;[unfold t1404,W.passes,W.det;lia|split;vm_compute;easy].
      }
      destruct (Z_le_dec (-152992) (-19*x + 101*z)).
      {
       exists 726,t1409. split;[exact F1409|].
       split;[unfold t1409,W.passes,W.det;lia|split;vm_compute;easy].
      }
      exists 729,t1412. split;[exact F1412|].
      split;[unfold t1412,W.passes,W.det;lia|split;vm_compute;easy].
     }
     destruct (Z_le_dec 4569651 (-906*x + 303*z)).
     {
      exists 722,t1405. split;[exact F1405|].
      split;[unfold t1405,W.passes,W.det;lia|split;vm_compute;easy].
     }
     destruct (Z_le_dec 4076106 (-658*x - 68*z)).
     {
      exists 728,t1411. split;[exact F1411|].
      split;[unfold t1411,W.passes,W.det;lia|split;vm_compute;easy].
     }
     exists 729,t1412. split;[exact F1412|].
     split;[unfold t1412,W.passes,W.det;lia|split;vm_compute;easy].
    }
    exists 724,t1407. split;[exact F1407|].
    split;[unfold t1407,W.passes,W.det;lia|split;vm_compute;easy].
   }
   destruct (Z_le_dec (-618160) (-74*x + 402*z)).
   {
    exists 723,t1406. split;[exact F1406|].
    split;[unfold t1406,W.passes,W.det;lia|split;vm_compute;easy].
   }
   destruct (Z_le_dec (-6343307) (1038*x - 125*z)).
   {
    exists 724,t1407. split;[exact F1407|].
    split;[unfold t1407,W.passes,W.det;lia|split;vm_compute;easy].
   }
   exists 733,t1416. split;[exact F1416|].
   split;[unfold t1416,W.passes,W.det;lia|split;vm_compute;easy].
  }
  exists 737,t1420. split;[exact F1420|].
  split;[unfold t1420,W.passes,W.det;lia|split;vm_compute;easy].
 }
 exists 725,t1408. split;[exact F1408|].
 split;[unfold t1408,W.passes,W.det;lia|split;vm_compute;easy].
Qed.

(** Bound the height after subtracting the road slope. The second
    and third upper tests clip triangles at the two end planes. *)
Definition tight t :=
 (-4353846 <=? B.low (G.plane 12 130 1000) t) &&
 (-4227802 <=? B.low (G.plane 0 109 1000) t) &&
 ((B.high (G.plane 12 130 1000) t <=? -4332905) ||
  (B.high (G.plane 12 95 1000) t - 62230 <=? -4332905) ||
  (B.high (G.plane 12 160 1000) t + 83910 <=? -4332905)).
Definition safe t :=
 (R0.priority t <? -4034) ||
 (B.high B.px t <? -6869) || (-5822 <? B.low B.px t) ||
 (B.high B.z t <? -2797) || (-1778 <? B.low B.z t) ||
 (-4248164 <=? B.low (G.plane 12 130 1000) t) ||
 (tight t && RoryArch.slippery t).
Definition scan d := forallb (fun o=>match o with Some t=>safe t | _=>false end)
 (D.group D.upward (D.whole d))=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.


Definition area x z := S.region x z \/ bend x z.
Definition grade x z := 12*x+95*z+35*Z.min 0 (z+1778).
Local Open Scope R_scope.
Definition band x y z :=
 -4291800<=1000*y+IZR (grade x z)<= -4270100 /\
 ((z<= -1778)%Z -> -4227927<=1000*y+109*IZR z).
Definition high x y z := -4186060<=1000*y+IZR (grade x z).
Lemma at_bend x z : bend x z ->
 IZR (grade x z)=12*IZR x+130*IZR z+62230.
Proof.
 intros V. unfold bend in V. unfold grade. rewrite Z.min_r by lia.
 rewrite !plus_IZR,!mult_IZR,plus_IZR. lra.
Qed.
Lemma classify d i t x z : scan d -> P.all_faces d -> bend x z ->
 D.is_face D.upward d i t -> W.passes x z t -> (-4034<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ -8193<=real32 (H.height t x z)<=8193 /\
 (high x (real32 (H.height t x z)) z \/
  (band x (real32 (H.height t x z)) z /\ RoryArch.slippery t=true)).
Proof.
 intros M F V T Pass J0. unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ (D.member _ _ _ _ T)). change (safe t=true) in M.
 unfold safe in M. rewrite !orb_true_iff,andb_true_iff,!Z.ltb_lt,Z.leb_le in M.
 pose proof V as V0. unfold bend in V0.
 destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&R1&Fin&U0).
 destruct (G.project _ _ _ _ Q) as [X [_ [Z0 K0]]]. unfold G.spans in X,Z0,K0.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 split;[exact Fin|]. split;[lra|].
 pose proof (at_bend _ _ V).
 pose proof (K0 12%Z 130%Z 1000%Z) as R.
 destruct M as [[L|L]|[L K]].
 - lia.
 - left. apply IZR_le in L. unfold high. lra.
 - right. split;[|exact K]. unfold tight in L.
   rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le in L.
   destruct L as [[P1 P2] L]. apply IZR_le in P1,P2.
   pose proof (K0 0%Z 109%Z 1000%Z).
   unfold band. split;[|intros;lra].
   destruct V0 as [[I O] _]. apply IZR_le in I,O.
   destruct L as [[L|L]|L];apply IZR_le in L.
   + lra.
   + specialize (K0 12%Z 95%Z 1000%Z). rewrite minus_IZR in L. lra.
   + specialize (K0 12%Z 160%Z 1000%Z). rewrite plus_IZR in L. lra.
Qed.

Definition limits d x z :=
 exists i t, D.is_face D.upward d i t /\ W.passes x z t /\ (~high x (real32 (H.height t x z)) z) /\
 forall j u, D.is_face D.upward d j u -> W.passes x z u ->
 (R0.priority t<=R0.priority u)%Z ->
 finite32 (H.height u x z) /\ -8193<=real32 (H.height u x z)<=8193 /\
 (high x (real32 (H.height u x z)) z \/
 (band x (real32 (H.height u x z)) z /\ RoryArch.slippery u=true)).
Lemma together d x z : S.faces d -> S.scan d -> faces d -> scan d ->
 P.all_faces d -> area x z -> limits d x z.
Proof.
 intros C M C0 M0 F [V|V].
 - destruct (S.cover _ _ _ C V) as (i&t&T&Pass&J0&Low).
   exists i,t. split;[exact T|]. split;[exact Pass|]. split.
   { intros HH. destruct (R0.heights _ _ _ _ _ F T Pass ltac:(unfold S.region in V;lia) ltac:(unfold S.region in V;lia)) as (m&Q&_&_&U0).
     destruct (G.project _ _ _ _ Q) as [_ [N _]]. unfold G.spans in N.
     destruct (S.classify _ _ _ _ _ M F V T Pass J0) as [_ [_ R]].
     apply IZR_le in Low. destruct R as [R|[R D1]];[lra|].
     destruct V as [[I O] [A0 A1]]. unfold high,grade in HH. rewrite Z.min_l in HH by lia.
     rewrite !plus_IZR,!mult_IZR in HH. apply IZR_le in I,O. unfold S.band in R. lra. }
   intros j u Q U0 K. destruct (S.classify _ _ _ _ _ M F V Q U0 ltac:(lia)) as [L [N R]].
   split;[exact L|]. split;[exact N|].
   destruct V as [[I O] [A0 A1]]. unfold high,band,grade. rewrite Z.min_l by lia.
   rewrite !plus_IZR,!mult_IZR. assert (B0: (z<= -1778)%Z -> False) by lia.
   apply IZR_le in I,O,A0,A1.
   destruct R as [R|[R D1]];[left;lra|right]. unfold S.band in R.
   split;[split;[lra|intros Z0;contradiction]|exact D1].
 - destruct (cover _ _ _ C0 V) as (i&t&T&Pass&J0&Low).
   exists i,t. split;[exact T|]. split;[exact Pass|]. split.
   { intros HH. pose proof (at_bend _ _ V). unfold bend in V.
     destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&_&_&U0).
     destruct (G.project _ _ _ _ Q) as [_ [_ [_ N]]]. unfold G.spans in N.
     specialize (N 12%Z 130%Z 1000%Z). apply IZR_le in Low. unfold high in HH. lra. }
   intros j u Q U0 K. apply (classify _ _ _ _ _ M0 F V Q U0). lia.
Qed.
(** The change in grade includes X and Z after both body corrections.
    No limitation on the path between queries is needed. *)
Definition corridor d := forall x z a b y, area a b -> area x z ->
 (-4800<=grade a b-grade x z<=52000)%Z -> finite32 y -> band a (real32 y) b ->
 exists i base, R0.available d x y z i base /\
 forall j t, R0.available d x y z j t -> (R0.priority base<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ band x (real32 (H.height t x z)) z /\
 RoryArch.slippery t=true /\
 Float32.cmp Cgt y (Float32.add (H.height t x z) (single_int 100))=false.
Lemma supported d : S.faces d -> S.scan d -> faces d -> scan d ->
 P.all_faces d -> corridor d.
Proof.
 intros C M C0 M0 F x z a b y Old V [I O] Y [K _].
 destruct (together _ _ _ C M C0 M0 F V) as (i&t&T&Pass&Low&J0).
 destruct (J0 _ _ T Pass ltac:(lia)) as (F1&R&L).
 assert (Z0:(-6869<=x<= -5822 /\ -2797<=z<=4066)%Z)
   by (unfold area,S.region,bend in V;lia).
 assert (N:(-450000<=grade x z<=400000)%Z) by (unfold grade;lia).
 destruct N as [N1 N2]. apply IZR_le in N1,N2,I,O. rewrite minus_IZR in I,O.
 assert (B0:-8192<=real32 y<=8192) by lra.
 destruct L as [L|[[L _] _]];[contradiction|].
 exists i,t. split.
 - split;[exact T|]. split;[exact Pass|]. apply A.accepts;try assumption;lra.
 - intros j u [T2 [Pass2 Acc]] P0.
   destruct (J0 _ _ T2 Pass2 P0) as (F2&R2&L2).
   pose proof (H.rise_ok y _ B0 F2 R2 Acc).
   destruct L2 as [L2|[L2 Q]];[unfold high in L2;lra|].
   split;[exact F2|]. split;[exact L2|]. split;[exact Q|].
   apply A.stays;try assumption. unfold band in L2. lra.
Qed.

(** Bounds on corrected coordinates sufficient for the grade check. *)
Definition short := forall a b x z,
 (-48<=a-x<=48 /\ -32<=b-z<=390 ->
 -4800<=grade a b-grade x z<=52000)%Z.
Lemma short_ok : short.
Proof. unfold short,grade. intros. lia. Qed.

Definition no_lift := forall a b y x z h feet,
 S.region a b -> S.band y b -> bend x z -> band x h z ->
 (z<= -1779)%Z -> feet<=y -> feet+7/100<=h.
Lemma blocked : no_lift.
Proof.
 intros a b y x z h feet [_ [L _]] J0 _ [_ R] I K.
 specialize (R ltac:(lia)). apply IZR_le in L,I. unfold S.band in J0. lra.
Qed.
Definition boundary := source=true /\ faces E.jp /\ faces E.us /\
 corridor E.jp /\ corridor E.us /\ short /\ no_lift.
Lemma checked : boundary.
Proof.
 destruct maps as [C M]. destruct scans as [I O].
 destruct S.maps as [C0 [M0 _]]. destruct S.scans as [I0 O0].
 destruct P.checked as [F Q].
 exact (conj resets (conj C (conj M
   (conj (supported _ C0 I0 C I F) (conj (supported _ M0 O0 M O Q)
      (conj short_ok blocked)))))).
Qed.
End BendWest.
Theorem bend_west_checked : BendWest.boundary.
Proof. exact BendWest.checked. Qed.
