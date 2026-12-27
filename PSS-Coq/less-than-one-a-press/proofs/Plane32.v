(** Relate the returned plane height at a shared integer (x,z) to
    the real triangle. The finite checks certify the rounding of each
    normal and origin once per face. They do not enumerate positions. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source GroundSource RailGate
 EarlyGround Brake868 Height868 T11Ground SkipPinData SkipGround InsideRail.
Import PSSMesh ListNotations.
Module Plane32.
Import SkipPinData.
Local Open Scope Z_scope.
Definition scale := 34359738368.
Definition fixed35 (f:float32) : option Z :=
 match f with
 | B754_zero _ _ _ => Some 0
 | B754_finite _ _ sign m e _ =>
   if -35 <=? e then Some ((if sign then Z.neg m else Z.pos m)*2^(e+35)) else None
 | _ => None end.

Definition den := 34359738368%R.
Lemma nonneg_pow k : 0<=k -> IZR (2^k) = bpow radix2 k.
Proof. destruct k;try lia;reflexivity. Qed.
Lemma fixed_value f a : fixed35 f=Some a ->
 finite32 f /\ real32 f=(IZR a/den)%R.
Proof.
 destruct f as [s| | |s m e H]; try discriminate.
 - intros P. inversion P. split;[reflexivity|]. cbn [real32 B2R]. unfold den. lra.
 - cbn [fixed35]. destruct (-35<=?e) eqn:E0; try discriminate. apply Z.leb_le in E0.
   intro C. inversion C. split;[reflexivity|].
   rewrite mult_IZR, nonneg_pow by lia. rewrite bpow_plus.
   change (bpow radix2 35) with den.
   change (real32 (B754_finite 24 128 s m e H)) with (IZR (if s then Z.neg m else Z.pos m)*bpow radix2 e)%R.
   unfold den. field.
Qed.

Record coeffs := plane { cx:float32; cy:float32; cz:float32; origin:float32 }.
Definition make (t:triangle) :=
 let '(p,_,_) := t in
 let '(a,b,c) := normal t in
 let sq := fun i => Float32.mul (single_int i) (single_int i) in
 let len := Float32.sqrt (Float32.add (Float32.add (sq a) (sq b)) (sq c)) in
 let inv := Float.to_single (Float.div (Float.of_single (single_int 1)) (Float.of_single len)) in
 let x := Float32.mul (single_int a) inv in
 let y := Float32.mul (single_int b) inv in
 let z := Float32.mul (single_int c) inv in
 let mul := fun n k => Float32.mul n (single_int k) in
 plane x y z (Float32.neg (Float32.add (Float32.add (mul x (B.px p)) (mul y (B.y p))) (mul z (B.z p)))).
Definition at_height p x z := Height868.height x z (cx p) (cy p) (cz p) (origin p).
Definition mag n := Z.abs n <=? scale.
Definition small a b c e t :=
 let h:=SkipGround.plane a c b in
 (1000*Z.abs (B.low h t+e) <=? scale) && (1000*Z.abs (B.high h t+e) <=? scale).
Definition fits p t :=
 match fixed35 (cx p),fixed35 (cy p),fixed35 (cz p),fixed35 (origin p) with
 | Some a,Some b,Some c,Some e =>
   mag a && mag b && mag c && (scale <=? 20*Z.abs b) &&
   Bool.eqb (0 <? B.y (normal t)) (0 <? b) &&
   (Z.abs e <=? 8192*scale) && small a b c e t &&
   (-8192 <=? B.low B.y t) && (B.high B.y t <=? 8192)
 | _,_,_,_=>false end.
Definition survey d := forallb (fun n => match B.decode d (Z.of_nat n) with
 | Some t => InsideRail.wall t || fits (make t) t
 | None => false end) (seq 0 1126).
Lemma jp : survey E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : survey E.us=true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Record good (p:coeffs) (t:triangle) : Prop := {
 fx:finite32 (cx p); fy:finite32 (cy p); fz:finite32 (cz p); fo:finite32 (origin p);
 bx:-1<=real32 (cx p)<=1; byv:-1<=real32 (cy p)<=1; bz:-1<=real32 (cz p)<=1;
 bo:-8192<=real32 (origin p)<=8192;
 apart:real32 (cy p)<= -1/20 \/ 1/20<=real32 (cy p);
 sign:((0<B.y (normal t))%Z <-> 0<real32 (cy p));
 fit: forall x y z, E.projected t x y z ->
 -8192<=y<=8192 /\
 -1/1000<=real32 (cx p)*x+real32 (cy p)*y+real32 (cz p)*z+real32 (origin p)<=1/1000
}.
Lemma units j : (Z.abs j<=scale)%Z -> -1<=IZR j/den<=1.
Proof.
 intro H. assert (V:(-34359738368<=j<=34359738368)%Z) by (unfold scale in *;lia).
 destruct V as [P Q]. apply IZR_le in P,Q. unfold den;lra.
Qed.
Lemma sound p t : fits p t=true -> good p t.
Proof.
 unfold fits,mag,small.
 destruct (fixed35 (cx p)) as [a|] eqn:A;try discriminate.
 destruct (fixed35 (cy p)) as [b|] eqn:B0;try discriminate.
 destruct (fixed35 (cz p)) as [c|] eqn:C;try discriminate.
 destruct (fixed35 (origin p)) as [d|] eqn:D;try discriminate.
 rewrite !andb_true_iff,!Z.leb_le. intros [[[[[[[[U V] W] I] J] K0] [H L]] M] N].
 destruct (fixed_value _ _ A) as [F1 E1]. destruct (fixed_value _ _ B0) as [F2 E2].
 destruct (fixed_value _ _ C) as [F3 E3]. destruct (fixed_value _ _ D) as [F4 E4].
 constructor;try assumption.
 - rewrite E1. exact (units _ U).
 - rewrite E2. exact (units _ V).
 - rewrite E3. exact (units _ W).
 - rewrite E4. unfold scale in K0. unfold den.
   assert (T:(-281474976710656<=d<=281474976710656)%Z) by lia.
   destruct T as [R S]. apply IZR_le in R,S. lra.
 - rewrite E2. unfold scale in I. unfold den.
   destruct (Z.abs_spec b) as [[T Q]|[T Q]]; rewrite Q in I; apply IZR_le in I;
    rewrite mult_IZR in I; try rewrite opp_IZR in I; lra.
 - rewrite E2. unfold den. rewrite Bool.eqb_true_iff in J.
   rewrite <- Z.ltb_lt,J,Z.ltb_lt. split.
   + intro P. apply IZR_lt in P. lra.
   + intro P. apply lt_IZR. lra.
 - intros x y z P. rewrite E1,E2,E3,E4.
   destruct (SkipGround.project _ _ _ _ P) as [_ [Y [_ S]]].
   specialize (S a c b). unfold SkipGround.spans in Y,S.
   apply IZR_le in M,N. split; [lra|].
   unfold scale in H,L. unfold den.
   assert (G:(-34359738368<=1000*(B.low (SkipGround.plane a c b) t+d))%Z) by lia.
   assert (F0:(1000*(B.high (SkipGround.plane a c b) t+d)<=34359738368)%Z) by lia.
   apply IZR_le in G,F0. rewrite mult_IZR,plus_IZR in G,F0. lra.
Qed.

Lemma plus15 a b : finite32 a -> finite32 b ->
 -32768<=real32 a+real32 b<=32768 ->
 finite32 (Float32.add a b) /\
 -1/512<=real32 (Float32.add a b)-(real32 a+real32 b)<=1/512.
Proof.
 intros P Q H. pose proof (T11Ground.round_bound _ 15 H) as J.
 change (Rabs (rn (real32 a+real32 b)-(real32 a+real32 b))<=/2 * /256) in J.
 apply Rabs_le_inv in J.
 assert (S:65536*4<huge) by (change (65536*4<340282366920938463463374607431768211456);lra).
 destruct (add_small _ _ 1 P Q ltac:(lia) ltac:(lra)) as [F1 [E _]].
 split;[exact F1|]. rewrite E. lra.
Qed.
Lemma quotient a b : finite32 a -> real32 b<>0 ->
 -16384<=real32 a/real32 b<=16384 ->
 finite32 (Float32.div a b) /\
 -1/1024<=real32 (Float32.div a b)-real32 a/real32 b<=1/1024.
Proof.
 intros A B0 D. pose proof (T11Ground.round_bound _ 14 D) as H.
 change (Rabs (rn (real32 a/real32 b)-(real32 a/real32 b))<=/2 * /512) in H.
 apply Rabs_le_inv in H.
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE a b B0) as R.
 fold rn in R. fold real32 in R.
 assert (G:Rabs (rn (real32 a/real32 b))<huge)
   by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in R by exact G.
 destruct R as [E [F0 _]]. change (real32 (Float32.div a b)=rn (real32 a/real32 b)) in E.
 split; [exact (eq_trans F0 A)|]. rewrite E. lra.
Qed.

Lemma ratio u b y :
 (b<= -1/20 \/ 1/20<=b) -> -3/500<=u-b*y<=3/500 ->
 -3/25<=u/b-y<=3/25.
Proof.
 intros T D. assert (E:u/b*b=u) by (field;lra). destruct T; nra.
Qed.

Definition accurate t x y z :=
 let h:=at_height (make t) x z in finite32 h /\ -1/8<=real32 h-y<=1/8.
Lemma estimate t x y z :
 good (make t) t -> (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) -> accurate t x y z.
Proof.
 intros H L N P. unfold accurate,at_height,Height868.height.
 set (p:=make t) in *. destruct H as [A B0 C D U V W K0 G J S].
 destruct (S _ _ _ P) as [Y M].
 destruct (exact_int x L) as [X X0]. destruct (exact_int z N) as [Z0 Z1].
 assert (X1:-8192<=IZR x<=8192) by (destruct L as [L1 L2];apply IZR_le in L1,L2;lra).
 assert (Z2:-8192<=IZR z<=8192) by (destruct N as [L1 L2];apply IZR_le in L1,L2;lra).
 assert (BX:-8192<=real32 (single_int x)*real32 (cx p)<=8192) by (rewrite X;nra).
 assert (BZ:-8192<=real32 (cz p)*real32 (single_int z)<=8192) by (rewrite Z0;nra).
 destruct (T11Ground.mul13 _ _ X0 A BX) as [P1 [_ D1]].
 destruct (T11Ground.mul13 _ _ C Z1 BZ) as [P2 [_ D2]].
 destruct (plus15 _ _ P1 P2 ltac:(lra)) as [P3 D3].
 destruct (plus15 _ _ P3 D ltac:(lra)) as [P4 D4].
 set (sum:=Float32.add _ (origin p)) in *.
 assert (R:-3/500<=real32 (Float32.neg sum)-real32 (cy p)*y<=3/500).
 { rewrite neg_value. rewrite X in D1. rewrite Z0 in D2. lra. }
 pose proof (ratio _ _ _ G R) as R0.
 destruct (quotient (Float32.neg sum) (cy p) (neg_finite _ P4) ltac:(lra) ltac:(lra))
  as [T H]. split; [exact T|lra].
Qed.
Definition all_faces d := forall i t,
 (0<=i<1126)%Z -> B.decode d i=Some t -> InsideRail.wall t=false ->
 good (make t) t /\ forall x y z, (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) -> accurate t x y z.
Lemma covers d : survey d=true -> all_faces d.
Proof.
 intros H i t I D W. unfold survey in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,D,W in H by lia. apply sound in H. split;[exact H|].
 intros. now apply estimate.
Qed.
Definition boundary := all_faces E.jp /\ all_faces E.us.
Theorem checked : boundary. Proof. exact (conj (covers _ jp) (covers _ us)). Qed.
End Plane32.
Theorem plane32_checked : Plane32.boundary. Proof. exact Plane32.checked. Qed.
