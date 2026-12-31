(** Incoming cuboids for the T11 two-reset calculator. The local
    implication uses uncorrected air additions and the stated floor IDs.
    It does not posit an input path that gets Mario to the first box. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate FrontData GroundSpeed
 ChargeLimit T11Ground T11Facing T11Floor Flight1191 Plane32
 Headroom EarlyGround Brake868 PinShift RorySteering RoryCosine
 Outer975 TwinLanding BounceLift.
Import PSSMesh ListNotations.
Module TwinCuboids.
Module P := Plane32.
Module A := Flight1191.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Floor.
Module G := PSSGround.
Module K := RorySteering.
Local Open Scope Z_scope.

Record span := S' { low:float32; high:float32 }.
Record cell := C' { xs:span; ys:span; zs:span; face:Z; ix:Z; iz0:Z; iz1:Z }.
Definition box a b c d e f := C' (S' (word a) (word b)) (S' (word c) (word d))
                                  (S' (word e) (word f)).
(** Lower and upper binary32 words in coordinate order. Negative
    coordinates have their *larger* bit pattern on the left. *)
Definition atq q := match q with
 |   0%nat => box 1153928857 1153929054 3306039400 3306016769 3316868882 3316868681
              1508 1596 (-5740) (-5740)
 |   1%nat => box 1153309565 1153309762 3306088552 3306065921 3316836354 3316836153
              1506 1520 (-5725) (-5724)
 |   2%nat => box 1152690273 1152690470 3306137704 3306115073 3316803826 3316803625
              1506 1445 (-5709) (-5709)
 |   3%nat => box 1152070981 1152071178 3306186856 3306164225 3316771298 3316771097
              1506 1369 (-5693) (-5693)
 |   4%nat => box 1151451689 1151451886 3306236008 3306213377 3316738770 3316738569
              1506 1294 (-5677) (-5677)
 |   5%nat => box 1150835103 1150835300 3306289256 3306266625 3316706384 3316706183
              1509 1218 (-5661) (-5661)
 |   6%nat => box 1150218517 1150218714 3306342504 3306319873 3316673998 3316673797
              1510 1143 (-5645) (-5645)
 |   7%nat => box 1149601931 1149602128 3306395752 3306373121 3316641612 3316641411
              1510 1068 (-5629) (-5629)
 |   _ => box 1148731394 1148731788 3306449000 3306426369 3316609226 3316609025
              1510 993 (-5614) (-5614)
 end.

Definition small n b := match P.fixed35 b with
 | Some i => Z.abs i <=? n*P.scale
 | _=>false end.
Definition le a b :=
 match P.fixed35 a,P.fixed35 b with
 | Some i,Some j=>i<=?j | _,_=>false end.
Definition lt a b :=
 match P.fixed35 a,P.fixed35 b with
 | Some i,Some j=>i<?j | _,_=>false end.
Definition sends s u t :=
 small 7000 (low s) && small 7000 (high s) &&
 small 512 u &&
 FrontData.same (A.air (low s) u) (low t) &&
 FrontData.same (A.air (high s) u) (high t).

Definition fit span i j :=
 match P.fixed35 (low span),P.fixed35 (high span) with
 | Some l,Some h =>
    if 0<?i then (i*P.scale <=? l)&&(h <? (j+1)*P.scale)
    else ((i-1)*P.scale <? l)&&(h <=? j*P.scale)&&(j<?0)
 | _,_=>false end.
Definition surface d c := B.decode d (face c-683).
Definition lookup d c z (last:bool) :=
 match surface d c with
 | Some t =>
   let h:=Headroom.height t (ix c) z in
   E.inside (ix c) z t && (if last then FrontData.same h TwinLanding.h0 && le (high (ys c)) h
   else lt h (low (ys c)))
 | _ => false end.
Definition query d q :=
 let c:=atq q in let last:=Nat.eqb q 8 in
 fit (xs c) (ix c) (ix c) && fit (zs c) (iz0 c) (iz1 c) &&
 ((iz1 c - iz0 c)<=?1) &&
 lookup d c (iz0 c) last && lookup d c (iz1 c) last.

Definition start (u:bool) := word (if u then 1134242709 else 1134242708).
Definition coast v := K.airspeed v (single_int 0) (single_int 0).
Definition speed q u := if Nat.ltb q 4 then coast (start u) else coast (coast (start u)).
Definition down q := if Nat.ltb q 4 then single_int (-48)
                     else BounceLift.tick (single_int (-48)).
Definition link table q u :=
 let c:=atq q in let n:=atq (S q) in
 match PinShift.dir table (-14216) with
 |Some (Init_float32 a,Init_float32 b) =>
    sends (xs c) (Float32.mul (speed q u) a) (xs n) &&
    sends (ys c) (down q) (ys n) &&
    sends (zs c) (Float32.mul (speed q u) b) (zs n)
 | _=>false end.
Definition survey d table :=
 forallb (query d) (seq 0 9) &&
 forallb (fun q=>link table q false&&link table q true) (seq 0 8).
Lemma jp : survey E.jp T11Facing.jp=true. Proof. vm_compute;reflexivity. Qed.
Lemma us : survey E.us T11Facing.us=true. Proof. vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition within s x := finite32 x /\ real32 (low s)<=real32 x<=real32 (high s).
Definition inside c x y z := within (xs c) x /\ within (ys c) y /\ within (zs c) z.

Lemma small_ok n b : small n b=true -> finite32 b /\ -IZR n<=real32 b<=IZR n.
Proof.
 unfold small. destruct (P.fixed35 b) as [i|] eqn:I;try discriminate.
 intro V. destruct (P.fixed_value _ _ I) as [F0 E0]. split;[exact F0|].
 rewrite E0. unfold P.den. apply Z.leb_le in V. apply Z.abs_le in V.
 destruct V as [L H]. apply IZR_le in L,H. unfold P.scale in L,H.
 rewrite opp_IZR,mult_IZR in L. rewrite mult_IZR in H. lra.
Qed.
Lemma le_ok a b : le a b=true -> real32 a<=real32 b.
Proof.
 unfold le. destruct (P.fixed35 a) as [i|] eqn:I;try discriminate.
 destruct (P.fixed35 b) as [j|] eqn:J;try discriminate. intro L.
 apply Z.leb_le in L. apply IZR_le in L.
 rewrite (proj2 (P.fixed_value _ _ I)),(proj2 (P.fixed_value _ _ J)).
 unfold P.den. lra.
Qed.
Lemma lt_ok a b : lt a b=true -> real32 a<real32 b.
Proof.
 unfold lt. destruct (P.fixed35 a) as [i|] eqn:I;try discriminate.
 destruct (P.fixed35 b) as [j|] eqn:J;try discriminate. intro L.
 apply Z.ltb_lt in L. apply IZR_lt in L.
 rewrite (proj2 (P.fixed_value _ _ I)),(proj2 (P.fixed_value _ _ J)).
 unfold P.den. lra.
Qed.

Lemma advance s u t x : sends s u t=true -> within s x -> within t (A.air x u).
Proof.
 unfold sends. rewrite !andb_true_iff. intros [[[[L H] V] X] Y] [I W].
 apply small_ok in L as [L P0]. apply small_ok in H as [H Q].
 apply small_ok in V as [V S0].
 apply ChargeLimit.bits_eq in X,Y.
 destruct (quarter _ V) as [U [D _]].
 pose proof (T11Ground.round8 (real32 u/4) ltac:(lra)).
 destruct (T11Ground.plus13 _ _ L U ltac:(lra)) as [_ [A0 _]].
 destruct (T11Ground.plus13 _ _ H U ltac:(lra)) as [_ [A1 _]].
 destruct (T11Ground.plus13 _ _ I U ltac:(lra)) as [F0 [A2 _]].
 unfold within. rewrite <- X, <- Y. unfold A.air.
 split;[exact F0|]. rewrite A0,A1,A2. split;apply rn_le;lra.
Qed.

Lemma indexed s i j x : fit s i j=true -> within s x -> (i<=F.index x<=j)%Z.
Proof.
 unfold fit. destruct (P.fixed35 (low s)) as [l|] eqn:L;try discriminate.
 destruct (P.fixed35 (high s)) as [h|] eqn:H;try discriminate.
 intros D [_ X]. rewrite (proj2 (P.fixed_value _ _ L)),(proj2 (P.fixed_value _ _ H)) in X.
 unfold P.den in X. unfold P.scale in D. unfold F.index.
 destruct (0<?i)%Z eqn:I.
 - apply Z.ltb_lt in I. apply IZR_lt in I.
   apply andb_true_iff in D as [P0 Q]. apply Z.leb_le in P0. apply Z.ltb_lt in Q.
   apply IZR_le in P0. apply IZR_lt in Q. rewrite mult_IZR in P0.
   rewrite mult_IZR,plus_IZR in Q. rewrite Ztrunc_floor by lra.
   pose proof (Zfloor_ub (real32 x)). pose proof (Zfloor_lb (real32 x)).
   assert (i-1<Zfloor (real32 x)<j+1)%Z by (split;apply lt_IZR;rewrite ?plus_IZR,?minus_IZR;lra).
   lia.
 - rewrite !andb_true_iff in D. destruct D as [[P0 Q] J].
   apply Z.ltb_lt in P0,J. apply Z.leb_le in Q.
   apply IZR_lt in P0,J. apply IZR_le in Q. rewrite mult_IZR,minus_IZR in P0.
   rewrite mult_IZR in Q. rewrite Ztrunc_ceil by lra.
   pose proof (Zceil_ub (real32 x)). pose proof (Zceil_lb (real32 x)).
   assert (i-1<Zceil (real32 x)<j+1)%Z by (split;apply lt_IZR;rewrite ?plus_IZR,?minus_IZR;lra).
   lia.
Qed.

Definition air_move table q u a x y z X Y Z0 :=
 exists s c, K.lookup table a s c /\
 X=A.air x (Float32.mul (speed q u) s) /\
 Y=A.air y (down q) /\ Z0=A.air z (Float32.mul (speed q u) c).
Definition chain table := forall q u a x y z X Y Z0, (q<8)%nat ->
 (-14224<=a<= -14209)%Z -> inside (atq q) x y z ->
 air_move table q u a x y z X Y Z0 -> inside (atq (S q)) X Y Z0.
Lemma yaw a : (-14224<=a<= -14209)%Z -> RoryCosine.bin a=RoryCosine.bin (-14216).
Proof.
 intros H. unfold RoryCosine.bin. f_equal.
 assert (M: (a mod 65536=65536+a)%Z) by (symmetry;apply Z.mod_unique with (-1)%Z;lia).
 rewrite M. change ((65536+a)/16=3207)%Z.
 pose proof (Z.div_mod (65536+a) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (65536+a) 16 ltac:(lia)). lia.
Qed.
Lemma transfers d table : survey d table=true -> chain table.
Proof.
 unfold survey. rewrite andb_true_iff. intros [_ T] q u a x y z X Y Z0 Q D [L [H M]]
   (s&c&A0&->&->&->).
 rewrite forallb_forall in T. specialize (T q ltac:(apply in_seq;lia)).
 assert (V:link table q u=true) by (apply andb_true_iff in T;destruct u;tauto).
 unfold K.lookup in A0. rewrite (yaw _ D) in A0. unfold link,PinShift.dir in V. rewrite A0 in V.
 rewrite !andb_true_iff in V. destruct V as [[B0 B1] B2].
 exact (conj (advance _ _ _ _ B0 L) (conj (advance _ _ _ _ B1 H) (advance _ _ _ _ B2 M))).
Qed.

Definition contact d := forall q x y z, (q<=8)%nat -> inside (atq q) x y z ->
 exists t, surface d (atq q)=Some t /\
 E.inside (F.index x) (F.index z) t=true /\
 let h:=Headroom.height t (F.index x) (F.index z) in
 if Nat.eqb q 8 then h=TwinLanding.h0 /\ real32 y<=real32 h
 else real32 h<real32 y.
Lemma height_tests d table : survey d table=true -> contact d.
Proof.
 unfold survey. rewrite andb_true_iff. intros [T _] q x y z Q [X [Y Z0]].
 rewrite forallb_forall in T. specialize (T q ltac:(apply in_seq;lia)).
 unfold query in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[[H I] J] L] M].
 destruct (indexed _ _ _ _ H X) as [G1 G2]. destruct (indexed _ _ _ _ I Z0) as [U V].
 apply Z.leb_le in J.
 assert (W:F.index x=ix (atq q)) by lia.
 assert (D:lookup d (atq q) (F.index z) (Nat.eqb q 8)=true).
 { assert (H0:F.index z=iz0 (atq q) \/ F.index z=iz1 (atq q)) by lia.
   destruct H0 as [Hx|Hx];rewrite Hx;assumption. }
 unfold lookup in D. destruct (surface d (atq q)) as [t|] eqn:R;try discriminate.
 exists t. split;[reflexivity|]. rewrite W. apply andb_true_iff in D as [C0 D]. split;[exact C0|]. cbv zeta. destruct Y as [_ [LB UB]].
 destruct (Nat.eqb q 8).
 - apply andb_true_iff in D as [P0 B0]. split;[apply ChargeLimit.bits_eq;exact P0|].
   apply le_ok in B0. lra.
 - apply lt_ok in D. lra.
Qed.
(** One representable height outside either side of the incoming
    band fails the vertical comparison on this unchanged floor list. *)
Definition four h v := A.air (A.air (A.air (A.air h v) v) v) v.
Definition seventh h :=
 let s:=four h (down 0) in let v:=down 4 in A.air (A.air (A.air s v) v) v.
Definition nearby :=
 let above:=G.following (high (ys (atq 0))) in
 let below:=word 3306039401 in
 G.following below=low (ys (atq 0)) /\
 seventh below=TwinLanding.h1 /\
 A.air (seventh above) (down 4)=single_int (-2369).
Lemma nearby_ok : nearby.
Proof. unfold nearby;cbv zeta;repeat split;apply ChargeLimit.bits_eq;vm_compute;reflexivity. Qed.

Definition boundary := nearby /\ chain T11Facing.jp /\ chain T11Facing.us /\ contact E.jp /\ contact E.us.
Theorem checked : boundary.
Proof.
 split;[exact nearby_ok|].
 exact (conj (transfers _ _ jp) (conj (transfers _ _ us)
      (conj (height_tests _ _ jp) (height_tests _ _ us)))).
Qed.
End TwinCuboids.
Theorem twin_cuboids_checked : TwinCuboids.boundary.
Proof. exact TwinCuboids.checked. Qed.
