(** Slower departures from the east post.  Each checked direction is
    bounded by a floor plus a credit for unused turn. Both come from
    the actual JP and US single precision tables. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Facing EarlyGround Rail1177 Brake868 RoryCosine RorySteering RightArch.
Import ListNotations PSSMesh.
Module RightWindow.
Module K := RorySteering.
Module W := RightArch.
Module E := EarlyGround.
Module B := Brake868.
Module F := T11Facing.
Local Open Scope Z_scope.

Definition unit := 8589934592.
Definition read_sin (v:float32) : option Z :=
 match v with
 | B754_zero _ _ _ => Some 0
 | B754_finite _ _ s m e _ =>
   let i := if s then Z.neg m else Z.pos m in
   if e =? -23 then Some (i*1024) else
   if e =? -24 then Some (i*512) else
   if e =? -25 then Some (i*256) else
   if e =? -26 then Some (i*128) else
   if e =? -27 then Some (i*64) else
   if e =? -28 then Some (i*32) else
   if e =? -29 then Some (i*16) else
   if e =? -30 then Some (i*8) else
   if e =? -31 then Some (i*4) else
   if e =? -32 then Some (i*2) else
   if e =? -33 then Some (i*1) else None
 | _ => None end.

Lemma read_ok f n : read_sin f = Some n -> real32 f = (IZR n / 8589934592)%R.
Proof.
  destruct f as [s| | |s m e H]; try discriminate.
  - cbn [read_sin]. intro T. inversion T. subst n. destruct s;cbn [real32 B2R];lra.
  - unfold read_sin.
    repeat match goal with
    | |- context [if ?e =? ?k then _ else _] =>
      destruct (e =? k) eqn:J; [apply Z.eqb_eq in J; subst e | clear J]
    end; try discriminate; intro J; inversion J; subst n;
    destruct s; rewrite mult_IZR; try rewrite neg_IZR;
    cbn [real32 B2R]; unfold F2R; cbn [Fnum Fexp];
    unfold SpecFloat.cond_Zopp; cbn [Z.opp];
    repeat match goal with
    | |- context [bpow radix2 (-23)] => change (bpow radix2 (-23)) with (/8388608)%R
    | |- context [bpow radix2 (-24)] => change (bpow radix2 (-24)) with (/16777216)%R
    | |- context [bpow radix2 (-25)] => change (bpow radix2 (-25)) with (/33554432)%R
    | |- context [bpow radix2 (-26)] => change (bpow radix2 (-26)) with (/67108864)%R
    | |- context [bpow radix2 (-27)] => change (bpow radix2 (-27)) with (/134217728)%R
    | |- context [bpow radix2 (-28)] => change (bpow radix2 (-28)) with (/268435456)%R
    | |- context [bpow radix2 (-29)] => change (bpow radix2 (-29)) with (/536870912)%R
    | |- context [bpow radix2 (-30)] => change (bpow radix2 (-30)) with (/1073741824)%R
    | |- context [bpow radix2 (-31)] => change (bpow radix2 (-31)) with (/2147483648)%R
    | |- context [bpow radix2 (-32)] => change (bpow radix2 (-32)) with (/4294967296)%R
    | |- context [bpow radix2 (-33)] => change (bpow radix2 (-33)) with (/8589934592)%R
    end;field.
Qed.

(** Lower bounds in millionths, one per update. These are merely
    candidates until checked against every reachable bin below. *)
Definition floor_s (n:nat) : Z := nth n
 [0;672693;635577;596929;556844;514101;471395;427554;382682;336888;290283;242979;195089;146729;98016;49066;-419;-49525;-98513;-147264;-195662;-244469;-291792;-338411;-384216;-429095;-472941;-515647;-557113;-597236;-635922] 0.
Definition slope (n:nat) := if Nat.leb 16 n then 38 else 0.
Definition top n := 24571+513*Z.of_nat n.
Definition band k n := (24000-513*Z.of_nat n <=? 16*k+15) && (16*k <=? top n).
Definition test k a n :=
 negb (band k n) ||
 match read_sin a with
 | Some j => (floor_s n + slope n*(top n-16*k))*unit <=? j*1000000
 | None => false end.
Definition row k (p:init_data*init_data) :=
 match fst p with
 | Init_float32 a => forallb (test k a) (seq 1 30)
 | _ => false end.
Fixpoint scan k (tab:list (init_data*init_data)) :=
 match tab with
 | [] => true
 | p::r => row k p && scan (k+1) r end.
Lemma jp : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick tab i k p : scan k tab = true -> nth_error tab i = Some p ->
 row (k + Z.of_nat i) p = true.
Proof.
 revert i k. induction tab as [|q r IH]; intros [|i] k T H; try discriminate.
 - inversion H; subst q. rewrite Z.add_0_r. apply andb_true_iff in T. tauto.
 - apply andb_true_iff in T as [_ T].
   replace (k + Z.of_nat (S i)) with (k+1 + Z.of_nat i) by lia. exact (IH _ _ T H).
Qed.

Lemma sine table n y a c : scan 0 (F.dirs table) = true ->
 (1<=n<=30)%nat -> 24000-513*Z.of_nat n <= y <= top n ->
 K.lookup table y a c ->
 (IZR (floor_s n) + IZR (slope n) * IZR (top n-y) <= 1000000*real32 a)%R.
Proof.
 intros H N Y L. pose proof (pick _ _ _ _ H L) as T.
 cbn [row fst] in T. rewrite forallb_forall in T.
 specialize (T n ltac:(apply in_seq;lia)).
 set (k:=0+Z.of_nat (RoryCosine.bin y)) in *.
 assert (U:16*k<=y<=16*k+15).
 { unfold k,RoryCosine.bin. unfold top in Y.
   rewrite (Z.mod_small y 65536) by lia. rewrite Z2Nat.id by (apply Z.div_pos;lia).
   pose proof (Z.div_mod y 16 ltac:(lia)). pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia. }
 assert (V:band k n=true) by (unfold band;rewrite andb_true_iff,!Z.leb_le;lia).
 unfold test in T. rewrite V in T. cbn [negb orb] in T.
 destruct (read_sin a) as [i|] eqn:R; [apply Z.leb_le in T|discriminate].
 assert (A:0<=slope n) by (unfold slope;destruct (Nat.leb 16 n);lia).
 assert (D:(floor_s n+slope n*(top n-y))*unit <= i*1000000) by (unfold unit in *;nia).
 apply IZR_le in D. unfold unit in D. rewrite !mult_IZR, plus_IZR, !mult_IZR in D.
 rewrite (read_ok _ _ R). lra.
Qed.
(** Each shortfall d from the greatest permitted turn has two effects.
    It changes the current speed cap, and every later heading is short
    by at least d. For a chosen final step t, price both effects. *)
Fixpoint total (f:nat -> Z) (n:nat) : Z :=
 match n with O => 0 | S k => total f k + f (S k) end.
Definition coeff n := slope n * (261-6*Z.of_nat n).
Definition weight t i := total floor_s i - total floor_s t.
Definition remaining t i := total coeff t - total coeff i.
Definition charge a p :=
 if a <=? 0 then 600*a else Z.min (168*a) (-32*a+25600*p).
Fixpoint bound t i : Z :=
 match i with
 | O => 26100 * total floor_s t
 | S j => bound t j + charge (weight t j) (remaining t j)
 end.
Definition check t := (0 <=? total floor_s t) &&
 (32000000000 <=? bound t t) &&
 forallb (fun j => 0 <=? remaining t j) (seq 0 t).
Lemma endpoints : forallb check (seq 2 29) = true.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Lemma price a p d dv :
 (0<=p)%Z -> 0<=d -> -3<=dv<=4/25 -> dv<= -84/100+d/256 ->
 IZR (charge a p) <= -200*IZR a*dv + 100*IZR p*d.
Proof.
 intros P D V U. apply IZR_le in P.
 assert (N:0<=IZR p*d) by nra.
 unfold charge. destruct (a <=? 0)%Z eqn:A.
 - apply Z.leb_le in A. apply IZR_le in A. rewrite mult_IZR. nra.
 - apply Z.leb_gt in A. apply IZR_lt in A.
   pose proof (IZR_le _ _ (Z.le_min_l (168*a) (-32*a+25600*p))) as X.
   pose proof (IZR_le _ _ (Z.le_min_r (168*a) (-32*a+25600*p))) as Y.
   rewrite mult_IZR in X. rewrite plus_IZR,!mult_IZR in Y.
   destruct (Rle_dec d 256) as [L|L].
   + pose proof (Rmult_le_compat_l _ _ _ D Y).
     assert (M:0<=256-d) by lra. pose proof (Rmult_le_compat_l _ _ _ M X).
     assert (T:IZR a*dv <= IZR a*(-84/100+d/256)) by nra. lra.
   + nra.
Qed.
Definition delta n y := IZR (top n-y).
Inductive slide table : nat -> Z -> float32 -> R -> Prop :=
| start : forall y v x, (24000<=y<=24571)%Z ->
  261/2<=real32 v<=144 -> 2275<=x -> slide table 0 y v x
| steer : forall n y v x w u a c, slide table n y v x ->
  K.tick table y v w u -> K.lookup table w a c ->
  slide table (S n) w u (x+real32 u*real32 a).

Definition score t n y v x :=
 IZR (bound t n) + 200*IZR (weight t n)*real32 v -
 100*IZR (remaining t n)*delta n y <= 200000000*(x-2275).
Lemma credit table n y a c v :
 scan 0 (F.dirs table) = true -> (1<=n<=30)%nat ->
 (24000-513*Z.of_nat n<=y<=top n)%Z -> K.lookup table y a c ->
 261/2-3*IZR (Z.of_nat n) <= v ->
 200*IZR (floor_s n)*v + 100*IZR (coeff n)*delta n y <= 200000000*(v*real32 a).
Proof.
 intros H N Y T V. pose proof (sine _ _ _ _ _ H N Y T) as R.
 assert (L:0<=v).
 { assert (Z.of_nat n<=30)%Z by lia. apply IZR_le in H0. lra. }
 assert (M:0<=IZR (slope n)) by (unfold slope;destruct (Nat.leb 16 n);lra).
 assert (K0:0<=IZR (top n-y)) by (apply IZR_le;lia).
 pose proof (Rmult_le_compat_l _ _ _ L R).
 pose proof (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ M K0) V).
 unfold coeff,delta. rewrite mult_IZR,minus_IZR,mult_IZR. lra.
Qed.
Lemma cost_ok table t n y v x :
 K.tables table -> K.costs table -> scan 0 (F.dirs table)=true ->
 check t=true -> slide table n y v x -> (n<=t<=30)%nat ->
 (24000-513*Z.of_nat n<=y<=top n)%Z /\
 261/2-3*IZR (Z.of_nat n) <= real32 v /\ score t n y v x.
Proof.
 intros T C S0 A P. unfold check in A.
 rewrite !andb_true_iff,!Z.leb_le,forallb_forall in A.
 destruct A as [[D Last] M].
 assert (P0:forall i, (i<t)%nat -> (0<=remaining t i)%Z).
 { intros i I. apply Z.leb_le. apply M. apply in_seq. lia. }
 induction P as [y v x Y V X|n y v x w u a c P IH J U];intro N.
 - split;[unfold top;lia|]. split;[change (Z.of_nat 0) with 0%Z;lra|].
   unfold score. change (bound t 0) with (26100*total floor_s t)%Z.
   change (weight t 0) with (0-total floor_s t)%Z.
   rewrite mult_IZR,minus_IZR. apply IZR_le in D.
   assert (T0:(0<t)%nat).
   { destruct t; [vm_compute in Last;congruence|lia]. }
   pose proof (IZR_le _ _ (P0 O T0)).
   assert (0<=delta 0 y) by (unfold delta,top;apply IZR_le;lia).
   nra.
 - destruct (IH ltac:(lia)) as [G [V L]].
   destruct (C _ _ _ _ J) as [_ [_ [H [Up Buy]]]].
   pose proof (W.drag _ _ _ _ _ T J).
   assert (Z0:(24000-513*Z.of_nat (S n)<=w<=top (S n))%Z)
     by (unfold top in *;lia).
   assert (V1:261/2-3*IZR (Z.of_nat (S n)) <= real32 u)
     by (rewrite Nat2Z.inj_succ,succ_IZR;lra).
   split; [exact Z0|]. split; [exact V1|].
   pose proof (credit table (S n) w a c _ S0 ltac:(lia) Z0 U V1) as R.
   assert (Q : delta (S n) w - delta n y = 513 - IZR (w-y)).
   { unfold delta,top. rewrite !minus_IZR,!plus_IZR,!mult_IZR,Nat2Z.inj_succ,succ_IZR. ring. }
   pose proof (IZR_le _ _ H).
   assert (AbsCost: IZR (w-y)<=IZR (Z.abs (w-y))) by (apply IZR_le;lia).
   pose proof (price (weight t n) (remaining t n) (delta (S n) w - delta n y)
      (real32 u-real32 v) (P0 n ltac:(lia)) ltac:(lra) ltac:(lra) ltac:(lra)) as F0.
   assert (U0:weight t (S n)=(weight t n + floor_s (S n))%Z)
     by (unfold weight;cbn [total];lia).
   assert (U1:remaining t (S n)=(remaining t n - coeff (S n))%Z)
     by (unfold remaining;cbn [total];lia).
   unfold score in *. rewrite U0,U1. cbn [bound]. rewrite !plus_IZR,minus_IZR. lra.
Qed.

Lemma slow_x table n y v x : K.result table -> scan 0 (F.dirs table)=true ->
 slide table n y v x -> (2<=n<=30)%nat -> 2435<=x.
Proof.
 intros [T [C _]] H L N.
 pose proof endpoints as J. rewrite forallb_forall in J.
 specialize (J n ltac:(apply in_seq;lia)).
 destruct (cost_ok table n n y v x T C H J L ltac:(lia)) as [_ [_ D]].
 unfold score,weight,remaining in D. rewrite !Z.sub_diag in D.
 unfold check in J. rewrite !andb_true_iff,!Z.leb_le in J.
 destruct J as [[_ X] _]. apply IZR_le in X. lra.
Qed.
(** At the fast launch, bound the very first movement probes *after*
    pre-movement geometry has been resolved. For an X-normal wall
    allow a 50-unit offset; for a Z-normal wall allow one unit of
    error in the projected X containment test. *)
Local Open Scope Z_scope.
Definition outer t :=
 (B.high B.px t <? 2286) || (B.high B.y t <? -1860) ||
 (-1600 <? B.low B.y t) || (B.high B.z t <? -2300) ||
 (-1540 <? B.low B.z t) ||
 ((B.high B.px t <=? 2327) &&
   ((B.px (normal t) =? 0) ||
    ((0 <? B.px (normal t)) && (B.y (normal t) =? 0) && (B.z (normal t) =? 0) &&
     (2327 <=? B.low B.px t)))).
Definition east_mesh d := forallb (fun n => match B.decode d (Z.of_nat n) with
 | Some t => outer t | None => false end) (seq 0 1126).
Lemma east_jp : east_mesh E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma east_us : east_mesh E.us = true. Proof. vm_compute. reflexivity. Qed.
Local Open Scope R_scope.

Definition first_probe d table := forall b v w u a c q x i t X Y Z0 p,
 (24000<=b<=25100)%Z -> 259<=real32 v ->
 K.tick table b v w u -> K.lookup table w a c ->
 (1<=q<=4)%Z -> 2298<=x ->
 x+IZR q*(real32 u*real32 a)/4-1/4<=p ->
 (0<=i<1126)%Z -> B.decode d i=Some t ->
 E.projected t X Y Z0 -> -1860<=Y<= -1600 -> -2300<=Z0<= -1540 ->
 p-50<=X -> ((B.px (normal t)=0)%Z -> p-1<=X) ->
 (q=1)%Z /\ X=2327 /\ (0<B.px (normal t) /\ B.y (normal t)=0 /\ B.z (normal t)=0)%Z.

Lemma first_ok d table :
 east_mesh d=true -> K.result table -> W.survey 0 (F.dirs table)=true -> first_probe d table.
Proof.
 intros H [T [C _]] G b v w u a c q x i t X Y Z0 p D V J L N A P I M
    (r&s&l&R&S&K0&Sum&U&H0&Z1) Y0 Z2 B0 J0.
 pose proof (W.drag _ _ _ _ _ T J) as V0.
 destruct (C _ _ _ _ J) as [_ [_ [F0 _]]].
 destruct (T _ _ _ L) as [A0 [A1 _]].
 pose proof (W.accuracy _ A0 A1) as L0.
 pose proof (W.pick _ _ _ _ G L) as Q. unfold W.angle in Q.
 rewrite !andb_true_iff in Q. destruct Q as [[[[Q _] _] _] _].
 pose proof (W.angles 1 w ltac:(lia) ltac:(lia) 1 ltac:(lia)) as QQ.
 rewrite QQ in Q. cbn [negb orb] in Q. apply Z.leb_le in Q.
 apply IZR_le in Q. unfold W.size in Q. rewrite !mult_IZR in Q.
 assert (AA : 62/100 <= real32 a) by lra.
 assert (VV : 3968/25 <= real32 u * real32 a) by nra.
 pose proof (IZR_le _ _ (proj1 N)) as Q1.
 assert (X0:2337<=p) by nra.
 unfold east_mesh in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,M in H by lia. unfold outer in H.
 rewrite !orb_true_iff,!andb_true_iff,?orb_true_iff,?andb_true_iff,
   !Z.leb_le,!Z.ltb_lt,!Z.eqb_eq in H.
 pose proof (B.linear_bounds B.px t _ _ _ R S K0 Sum) as BX.
 pose proof (B.linear_bounds B.y t _ _ _ R S K0 Sum) as BY.
 pose proof (B.linear_bounds B.z t _ _ _ R S K0 Sum) as BZ.
 change (B.value B.px t r s l = X) in U.
 change (B.value B.y t r s l = Y) in H0.
 change (B.value B.z t r s l = Z0) in Z1.
 rewrite U in BX. rewrite H0 in BY. rewrite Z1 in BZ.
 destruct H as [[[[[H|H]|H]|H]|H]|[W0 F1]];try (apply IZR_lt in H;lra).
 apply IZR_le in W0. destruct F1 as [H|[[[F1 F2] F3] F4]].
 - specialize (J0 H). lra.
 - apply IZR_le in F4. split; [|split;[lra|tauto]].
   destruct (Z_le_gt_dec 2 q);[|lia].
   assert (2<=IZR q) by (apply IZR_le;lia). nra.
Qed.
(** Both endpoints, hence any fraction between them, are east of the
    static road. This only describes uninterrupted projected motion. *)
Definition apart d table := forall n y v x m y' v' x' u h w r,
 slide table n y v x -> slide table m y' v' x' ->
 (2<=n<=30)%nat -> (2<=m<=30)%nat -> W.surface d u h w -> 0<=r<=1 ->
 57 <= (1-r)*x+r*x'-u.
Definition result d table := first_probe d table /\ apart d table.
Lemma result_ok d table : east_mesh d=true -> W.result d table -> K.result table ->
 W.survey 0 (F.dirs table)=true -> scan 0 (F.dirs table)=true -> result d table.
Proof.
 intros H [M _] T S G. split; [exact (first_ok _ _ H T S)|].
 intros n y v x m y' v' x' u h w r P Q N N' D R.
 pose proof (slow_x _ _ _ _ _ T G P N).
 pose proof (slow_x _ _ _ _ _ T G Q N').
 destruct (M _ _ _ D) as [L _].
 assert (0<=(1-r)*(x-2435)) by nra.
 assert (0<=r*(x'-2435)) by nra. nra.
Qed.
Definition boundary := result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. destruct W.checked as [A B0]. split.
 - exact (result_ok _ _ east_jp A J W.jp_tab jp).
 - exact (result_ok _ _ east_us B0 U W.us_tab us).
Qed.
End RightWindow.
Theorem right_window_checked : RightWindow.boundary.
Proof. exact RightWindow.checked. Qed.
