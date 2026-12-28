(** One quarter between paired contacts on 894 and 1050.
    The point before the first wall test is free. These are projected
    wall and offset constraints, not a claim about reaching the corner.
    A gap or an extra push between queries need not obey the bound. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed FrontData
 T11Ground T11Pair T11Post T11Facing EarlyGround RoryCosine RorySteering
 SkipPinData ChargeLimit PinSpeed PinEntry RoryThird.
Module PinGap.
Module P := PinSpeed.
Module E := PinEntry.
Module F := T11Facing.
Module G := T11Ground.
Module K := RorySteering.
Local Open Scope Z_scope.
Definition radius (h:bool) := if h then 50 else 24.
Definition minimum (h:bool) := if h then word 1133309068 else word 1124551008.
Definition priorZ (h:bool) := if h then word 3308027905 else word 3308134401.
Definition lowZ h := Float32.add (single_int (radius h - 2810))
 (Float32.mul P.t (single_int (2 * radius h))).
Definition d h t := Float32.sub (single_int (radius h)) t.
Definition X h x z := Float32.add x (Float32.mul P.n (d h (P.side x z))).
Definition front h z := Float32.add z (Float32.mul P.b (d h (P.head z))).
Definition Zout h x z := Float32.add (front h z) (Float32.mul P.t (d h (P.side x z))).
Definition other_grade data :=
 match PSSMesh.face data 1220 with
 | Some t => FrontData.same (normal_y (PSSMesh.normal t)) P.floor
 | _ => false end.

Local Open Scope R_scope.
Definition r h := IZR (radius h).
Definition test h x z :=
 finite32 x /\ finite32 z /\
 1350<=real32 x<=1456 /\ -2950<=real32 z<= -2810 /\
 -r h<=real32 (P.head z)<=r h /\ -r h<=real32 (P.side x z)<=r h.
Definition repeat_at h x z v a c :=
 test h x z /\ test false (P.move (X h x z) v a) (P.move (Zout h x z) v c).
Lemma size h : 24<=r h<=50.
Proof. destruct h; unfold r,radius; lra. Qed.
Lemma tight u : -3200<=u<=3200 -> u-/8192<=rn u<=u+/8192.
Proof.
 intro H. assert (M:(mag radix2 3200:Z)=12%Z).
 { apply mag_unique_pos. change (2048<=3200<4096). lra. }
 assert (Q:Rabs (rn u-u)<= /2*ulp radix2 (FLT_exp (3-128-24) 24) 3200).
 { unfold rn. eapply Rle_trans.
   - apply error_le_half_ulp. apply FLT_exp_valid. reflexivity.
   - apply Rmult_le_compat_l;[lra|]. apply ulp_le.
     + apply FLT_exp_valid. reflexivity.
     + apply FLT_exp_monotone.
     + rewrite (Rabs_right 3200) by lra. apply Rabs_le. exact H. }
 rewrite ulp_neq_0 in Q by lra. unfold cexp in Q. rewrite M in Q.
 change (Rabs (rn u-u)<= /2 * /4096) in Q. apply Rabs_le_inv in Q. lra.
Qed.
Local Transparent Float32.sub.
Lemma delta h t : finite32 t -> -r h<=real32 t<=r h ->
 finite32 (d h t) /\ -/65536<=real32 (d h t)-(r h-real32 t)<=/65536 /\
 real32 (d h t)<=2*r h.
Proof.
 intros J T. pose proof (size h) as R.
 destruct (exact_int (radius h) ltac:(destruct h;unfold radius;lia)) as [V F0].
 fold (r h) in V.
 pose proof (G.round8 (real32 (single_int (radius h))-real32 t) ltac:(lra)) as A.
 assert (Q:Rabs (rn (real32 (single_int (radius h))-real32 t))<huge)
 by (apply Rabs_lt;pose proof huge_size;lra).
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
   mode_NE (single_int (radius h)) t F0 J) as H.
 fold rn in H. rewrite Rlt_bool_true in H by exact Q.
 destruct H as [W [B _]].
 change (real32 (d h t)=rn (real32 (single_int (radius h))-real32 t)) in W.
 split;[exact B|]. rewrite W. split;[lra|].
 destruct (exact_int (2*radius h) ltac:(destruct h;unfold radius;lia)) as [U _].
 rewrite mult_IZR in U. fold (r h) in U.
 rewrite <- U,<- (rn_repr (single_int (2*radius h))). apply rn_le. lra.
Qed.

Lemma front_bound h z : finite32 z -> -2950<=real32 z<= -2810 ->
 finite32 (P.head z) -> -r h<=real32 (P.head z)<=r h ->
 finite32 (front h z) /\ r h-2810<=real32 (front h z)<= -2700.
Proof.
 intros Z0 Z1 I J. pose proof (size h) as R.
 assert (B:real32 P.b=16777215/16777216) by reflexivity.
 assert (C:real32 P.k=11509759/4096) by reflexivity.
 destruct (G.mul13 P.b z ltac:(vm_compute;reflexivity) Z0 ltac:(rewrite B;lra)) as [M [L _]].
 rewrite B in L. pose proof (tight (16777215/16777216*real32 z) ltac:(lra)).
 destruct (G.plus13 _ P.k M ltac:(vm_compute;reflexivity) ltac:(lra)) as [_ [D _]].
 change (real32 (P.head z)=rn (real32 (Float32.mul P.b z)+real32 P.k)) in D.
 pose proof (G.round8 (real32 (Float32.mul P.b z)+real32 P.k) ltac:(lra)).
 destruct (delta _ _ I J) as [U [V _]].
 destruct (G.mul13 P.b _ ltac:(vm_compute;reflexivity) U ltac:(rewrite B;lra)) as [A [Y _]].
 rewrite B in Y. pose proof (G.round8 (16777215/16777216*real32 (d h (P.head z))) ltac:(lra)).
 destruct (G.plus13 _ _ Z0 A ltac:(lra)) as [T [W _]].
 pose proof (tight (real32 z+real32 (Float32.mul P.b (d h (P.head z)))) ltac:(lra)).
 assert (N:r h-2810-/4096<real32 (front h z)<= -2700) by (unfold front;lra).
 split;[exact T|]. split;[|exact (proj2 N)].
 assert (U0:real32 (priorZ h)=r h-2810-/4096).
 { destruct h;[change (-11304961 * /4096=50-2810-/4096)|
               change (-11411457 * /4096=24-2810-/4096)];lra. }
 assert (U1:real32 (PSSGround.following (priorZ h))=r h-2810).
 { destruct h;[change (-11304960 * /4096=50-2810)|
               change (-11411456 * /4096=24-2810)];lra. }
 rewrite <- U1. apply PSSGround.successor;[destruct h;vm_compute;reflexivity|
 destruct h;vm_compute;reflexivity|lra].
Qed.

Lemma pushes h x z : test h x z ->
 finite32 (X h x z) /\ finite32 (Zout h x z) /\
 1456+994/1000*r h<=real32 (X h x z)<=1600 /\
 real32 (lowZ h)<=real32 (Zout h x z)<= -2600.
Proof.
 intros (A&B&C&D&J&L). pose proof (size h) as R.
 destruct (P.offsets _ _ A B (P.box_ok _ _ C D)) as [M [N [O Q]]].
 destruct (delta _ _ M L) as [U [V W]].
 assert (H:real32 P.n=16776939/16777216) by reflexivity.
 assert (T:real32 P.t= -3082883/536870912) by
   (change (-12331532 * /2147483648= -3082883/536870912);lra).
 destruct (G.mul13 P.n _ ltac:(vm_compute;reflexivity) U ltac:(rewrite H;lra)) as [I [_ Y]].
 rewrite H in Y. destruct (G.plus13 _ _ A I ltac:(lra)) as [B0 [_ B1]].
 split;[exact B0|].
 destruct (front_bound _ _ B D N J) as [F0 F1].
 destruct (G.mul13 P.t _ ltac:(vm_compute;reflexivity) U ltac:(rewrite T;lra)) as [S [S0 S1]].
 rewrite T in S1. destruct (G.plus13 _ _ F0 S ltac:(lra)) as [Z0 [Z1 Z2]].
 split;[exact Z0|]. split;[unfold X;unfold P.ax,P.az in O;lra|].
 split;[|unfold Zout;lra].
 destruct (exact_int (radius h-2810) ltac:(destruct h;unfold radius;lia)) as [D0 D1].
 destruct (exact_int (2*radius h) ltac:(destruct h;unfold radius;lia)) as [D2 D3].
 rewrite minus_IZR in D0. rewrite mult_IZR in D2. fold (r h) in D0,D2.
 destruct (G.mul13 P.t _ ltac:(vm_compute;reflexivity) D3 ltac:(rewrite T;lra)) as [Q0 [Q1 Q2]].
 rewrite T in Q2. destruct (G.plus13 _ _ D1 Q0 ltac:(lra)) as [_ [Q3 _]].
 unfold lowZ,Zout. rewrite Q3,Z1. apply rn_le. apply Rplus_le_compat;[lra|].
 rewrite Q1,S0. apply rn_le. rewrite T. lra.
Qed.

Lemma move_value z v c : finite32 z -> -4000<=real32 z<=4000 ->
 finite32 v -> 0<=real32 v<=512 -> finite32 c -> -1<=real32 c<=1 ->
 real32 (P.move z v c)=rn (real32 z+rn (P.grade*rn (rn (real32 c*real32 v)/4))).
Proof.
 intros P0 W V S A Y.
 assert (H:real32 P.floor=P.grade) by (change (16694326 * /16777216=8347163/8388608);lra).
 destruct (G.mul13 _ _ A V ltac:(nra)) as [I [I0 T]].
 destruct (quarter _ I) as [Q [B E0]].
 assert (J:finite32 P.floor) by (vm_compute;reflexivity).
 destruct (PSSGround.product _ _ J ltac:(unfold P.grade in H;lra) Q E0) as [L [M _]].
 rewrite H,B in M. unfold P.grade in M.
 assert (U:-512<=real32 c*real32 v<=512) by nra.
 pose proof (G.round8 (real32 (Float32.mul c v)/4) ltac:(lra)).
 pose proof (G.round8 (8347163/8388608*rn (real32 (Float32.mul c v)/4)) ltac:(lra)).
 destruct (G.plus13 _ _ P0 L ltac:(lra)) as [_ [R _]].
 unfold P.move,P.velocity,P.grade. rewrite R,M,I0. reflexivity.
Qed.

Definition ceiling (h:bool) := if h then 281884/1000 else 13532/100.
Lemma constants h :
 -2800<=real32 (lowZ h)<= -2700 /\
 real32 (minimum h)<=ceiling h<=512 /\
 0<=real32 (E.prior (minimum h))<=512 /\
 -2810<real32 (P.move (lowZ h) (E.prior (minimum h)) E.c0) /\
 1456+994/1000*r h - P.grade * ceiling h * (7082/10000)/4 - 7/10000>1456 /\
 real32 (lowZ h)-P.grade * ceiling h * (70388/100000)/4 - 7/10000> -2810.
Proof.
 assert (B:real32 (P.move (lowZ h) (E.prior (minimum h)) E.c0)= -11509759/4096)
 by (destruct h; reflexivity).
 rewrite B.
 destruct h.
 - assert (Z0:real32 (lowZ true)= -11307312/4096) by reflexivity.
   assert (M:real32 (minimum true)=9235596/32768) by reflexivity.
   assert (U:real32 (E.prior (minimum true))=9235595/32768) by reflexivity.
   rewrite Z0,M,U. unfold ceiling,P.grade,r,radius. repeat split;lra.
 - assert (Z0:real32 (lowZ false)= -11412585/4096) by reflexivity.
   assert (M:real32 (minimum false)=8866144/65536) by reflexivity.
   assert (U:real32 (E.prior (minimum false))=8866143/65536) by reflexivity.
   rewrite Z0,M,U. unfold ceiling,P.grade,r,radius. repeat split;lra.
Qed.

Definition edges h x z v a c :=
 real32 (P.move (X h x z) v a)<=1456 /\
 real32 (P.move (Zout h x z) v c)<= -2810.

Lemma restrict table h x z y v a c : K.tables table -> E.survey table ->
 test h x z -> K.lookup table y a c -> finite32 v -> 0<=real32 v<=ceiling h ->
 edges h x z v a c -> a=E.a0 /\ c=E.c0.
Proof.
 intros T S Q L V W [U B].
 destruct (T _ _ _ L) as (A&RA&C&RC&_).
 destruct (constants h) as (Z0&M&_&_&H1&H2).
 destruct (pushes _ _ _ Q) as (P0&Q0&I&J). pose proof (size h).
 destruct (P.step _ _ _ P0 ltac:(lra) V ltac:(lra) A RA) as [_ R1].
 destruct (P.step _ _ _ Q0 ltac:(lra) V ltac:(lra) C RC) as [_ R2].
 destruct (E.classify _ _ _ _ S L) as [O|O];[|exact O].
 assert (AX:real32 a< -7082/10000).
 { unfold P.grade in R1,H1. destruct (Rlt_dec (real32 a) (-7082/10000));[assumption|].
   assert (real32 v * real32 a>=ceiling h * (-7082/10000)) by nra. lra. }
 assert (CZ:real32 c< -70388/100000).
 { unfold P.grade in R2,H2. destruct (Rlt_dec (real32 c) (-70388/100000));[assumption|].
   assert (real32 v * real32 c>=ceiling h * (-70388/100000)) by nra. lra. }
 unfold E.other in O. exfalso. lra.
Qed.

Lemma lower h x z v : test h x z -> finite32 v -> 0<=real32 v ->
 real32 (P.move (Zout h x z) v E.c0)<= -2810 ->
 real32 (minimum h)<=real32 v.
Proof.
 intros Q V W H. destruct (Rle_lt_dec (real32 (minimum h)) (real32 v)) as [Y|Y];[exact Y|].
 destruct (constants h) as (B&M&U&G0&_).
 destruct (pushes _ _ _ Q) as (_&Z0&_&Z1).
 assert (A:finite32 (Float32.neg (minimum h))) by (destruct h;vm_compute;reflexivity).
 assert (J:finite32 (PSSGround.following (Float32.neg (minimum h))))
   by (destruct h;vm_compute;reflexivity).
 pose proof (PSSGround.successor _ (Float32.neg v) A J ltac:(rewrite !neg_value;lra)) as D.
 assert (Y0:real32 v<=real32 (E.prior (minimum h))) by
   (unfold E.prior;rewrite neg_value;rewrite neg_value in D;lra).
 assert (C:finite32 E.c0) by (vm_compute;reflexivity).
 assert (C0:real32 E.c0= -11826831/16777216) by reflexivity.
 assert (F0:finite32 (lowZ h)) by (destruct h;vm_compute;reflexivity).
 assert (F1:finite32 (E.prior (minimum h))) by (destruct h;vm_compute;reflexivity).
 exfalso. apply (Rlt_irrefl (-2810)). eapply Rlt_le_trans;[exact G0|].
 eapply Rle_trans;[|exact H].
 rewrite (move_value _ _ _ F0 ltac:(lra) F1 U C ltac:(lra)).
 rewrite (move_value _ _ _ Z0 ltac:(lra) V ltac:(lra) C ltac:(lra)).
 apply rn_le. apply Rplus_le_compat;[lra|].
 apply rn_le. apply Rmult_le_compat_l;[unfold P.grade;lra|].
 apply rn_le. unfold Rdiv. apply Rmult_le_compat_r;[lra|].
 apply rn_le. rewrite C0. lra.
Qed.

Definition ex (h:bool) := if h then word 1152366428 else word 1152580567.
Definition ez (h:bool) := if h then word 3308437422 else word 3308330598.
Ltac point_test lo hi :=
 unfold test;split;[vm_compute;reflexivity|];
 split;[vm_compute;reflexivity|];
 split;[P.test_range 1350%Z 1456%Z|];split;[P.test_range (-2950)%Z (-2810)%Z|];
 split;P.test_range lo hi.
Lemma witness h : repeat_at h (ex h) (ez h) (minimum h) E.a0 E.c0.
Proof.
 destruct h;unfold repeat_at;split.
 - point_test (-50)%Z 50%Z.
 - point_test (-24)%Z 24%Z.
 - point_test (-24)%Z 24%Z.
 - point_test (-24)%Z 24%Z.
Qed.

Definition uphill table :=
 match nth_error (F.dirs table) (RoryCosine.bin (-8901)) with
 | Some (_,Init_float32 c) => Float32.cmp Clt (single_int 0) c
 | _ => false end.
Definition result table :=
 K.lookup table (-24544) E.a0 E.c0 /\
 (forall h, finite32 (minimum h) /\ 0<=real32 (minimum h) /\
    repeat_at h (ex h) (ez h) (minimum h) E.a0 E.c0) /\
 (forall h x z y v a c, test h x z -> K.lookup table y a c ->
    finite32 v -> 0<=real32 v -> edges h x z v a c ->
    real32 (minimum h)<=real32 v /\
    (real32 v<=ceiling h -> a=E.a0 /\ c=E.c0)) /\
 (forall h x z v a c, test h x z -> K.lookup table (-8901) a c ->
    finite32 v -> 0<=real32 v<=512 -> ~ edges h x z v a c).
Lemma prove table : K.tables table -> E.survey table ->
 K.lookup table (-24544) E.a0 E.c0 -> uphill table=true -> result table.
Proof.
 intros T S L U. split;[exact L|].
 split.
 - intro h. split;[destruct h;vm_compute;reflexivity|]. split;[|apply witness].
   destruct h;[change (0<=9235596/32768)|change (0<=8866144/65536)];lra.
 - split.
   + intros h x z y v a c Q I V W H.
     assert (D:real32 v<=ceiling h -> a=E.a0 /\ c=E.c0).
     { intro F0. exact (restrict _ _ _ _ _ _ _ _ T S Q I V (conj W F0) H). }
     split;[|exact D]. destruct (Rle_dec (real32 v) (ceiling h)) as [A|A].
     * destruct (D A) as [_ C]. subst c. exact (lower _ _ _ _ Q V W (proj2 H)).
     * destruct (constants h) as (_&B&_). lra.
   + intros h x z v a c Q I V W [_ B].
     destruct (T _ _ _ I) as (_&_&C&D&_).
     unfold uphill in U. unfold K.lookup in I. rewrite I in U.
     destruct (exact_int 0 ltac:(lia)) as [J M]. apply (lt_float _ _ M C) in U.
     destruct (pushes _ _ _ Q) as (_&F0&_&H).
     destruct (constants h) as (Z0&_).
     destruct (P.step _ _ _ F0 ltac:(lra) V W C D) as [_ R0].
     assert (0<=real32 v*real32 c) by (apply Rmult_le_pos;lra).
     unfold P.grade in R0. lra.
Qed.

Definition boundary :=
 P.source=true /\ other_grade EarlyGround.jp=true /\ other_grade EarlyGround.us=true /\
 RoryThird.faces EarlyGround.jp /\ RoryThird.faces EarlyGround.us /\
 real32 (minimum false)=8866144/65536 /\ real32 (minimum true)=9235596/32768 /\
 result F.jp /\ result F.us.
Theorem checked : boundary.
Proof.
 split;[exact P.source_ok|]. split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[exact RoryThird.jp_faces|]. split;[exact RoryThird.us_faces|].
 split;[reflexivity|]. split;[reflexivity|]. split.
 - apply (prove _ (proj1 (proj1 K.checked)) E.scan_jp);vm_compute;reflexivity.
 - apply (prove _ (proj1 (proj2 K.checked)) E.scan_us);vm_compute;reflexivity.
Qed.
End PinGap.
Theorem pin_gap_checked : PinGap.boundary.
Proof. exact PinGap.checked. Qed.
