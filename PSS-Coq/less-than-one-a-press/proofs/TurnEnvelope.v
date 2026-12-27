(** A bound on the projection of every attainable heading. An axis is
    a pair of integer weights for X and Z. The profile lists an upper
    bound in thousandths for each number of turns. Check only the
    earliest turn at which each of the 4096 bins can be used. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate RoryCosine RorySteering
  SkipPinData Drift.
Import PSSMesh ListNotations.
Module TurnEnvelope.
Import SkipPinData.
Local Open Scope Z_scope.

Record profile := make {
 lo:Z; hi:Z; cap:Z; ax:Z; az:Z; size:Z; values:list Z }.
Definition curve p i := nth (Z.to_nat i) (values p) 0.
Definition cone p i w := lo p-513*i<=w<=hi p+513*i.
Definition order p := forallb (fun k => curve p (Z.of_nat k) <=?
 curve p (Z.of_nat k+1)) (seq 0 (Z.to_nat (cap p))).
Lemma monotone p i j : order p=true -> 0<=i<=j -> j<=cap p -> curve p i<=curve p j.
Proof.
 intros G [P L] Q. unfold order in G. rewrite forallb_forall in G.
 remember (Z.to_nat (j-i)) as n eqn:R. revert j L Q R.
 induction n as [|n IH]; intros j L Q R; [replace j with i by lia;lia|].
 specialize (IH (j-1) ltac:(lia) ltac:(lia) ltac:(lia)).
 specialize (G (Z.to_nat (j-1)) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in G by lia. apply Z.leb_le in G.
 replace (j-1+1) with j in G by lia. lia.
Qed.

Definition first_at p w :=
 Z.max 0 ((Z.max (lo p-(w+15)) (w-hi p) + 512) / 513).
Definition first p k := Z.min (first_at p (angle k)) (first_at p (16*k)).
Definition row p k (pair:init_data*init_data) :=
 (cap p <? first p k) ||
 match pair with
 | (Init_float32 a,Init_float32 c) =>
   match fixed a,fixed c with
   | Some i,Some j => 1000*(ax p*i+az p*j) <=? curve p (first p k)*17179869184
   | _,_ => false end
 | _ => false end.
Fixpoint check p k l :=
 match l with [] => true | entry::rest => row p k entry && check p (k+1) rest end.
Lemma select p k l j pair : check p k l=true -> nth_error l j=Some pair ->
 row p (k+Z.of_nat j) pair=true.
Proof.
 revert k j. induction l as [|t r IH]; intros k [|j] H T; try discriminate.
 - inversion T; subst t. rewrite Z.add_0_r. cbn [check] in H. apply andb_true_iff in H. tauto.
 - cbn [check] in H. apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S j)) with (k+1+Z.of_nat j) by lia.
   exact (IH _ _ H T).
Qed.
Definition limits p := (-65536 <=? lo p-513*cap p) &&
 (hi p+513*cap p <? 65536) && (0 <=? size p) &&
 (1000001*(ax p*ax p+az p*az p) <=? size p*size p).
Lemma first_at_ok p i w b : 0<=i -> cone p i w -> b<=w<=b+15 ->
 first_at p b<=i.
Proof.
 intros I W H. unfold cone in W. unfold first_at.
 apply Z.max_lub; [lia|]. apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
Qed.
Lemma arrived p i w : limits p=true -> 0<=i<=cap p -> cone p i w ->
 0<=first p (0+Z.of_nat (RoryCosine.bin w))<=i.
Proof.
 intros T I W. unfold limits in T. rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt in T.
 unfold cone in W. unfold first,angle,RoryCosine.bin.
 pose proof (Z.mod_pos_bound w 65536 ltac:(lia)) as R.
 rewrite Z2Nat.id by (apply Z.div_pos;lia).
 pose proof (Z.div_mod (w mod 65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (w mod 65536) 16 ltac:(lia)).
 split; [unfold first_at;lia|].
 destruct (Z_lt_ge_dec w 0).
 - assert (E:w mod 65536=w+65536) by (pose proof (Z.div_mod w 65536 ltac:(lia));lia).
   apply Z.le_trans with (m:=first_at p (16*(0+w mod 65536/16)-65536)).
   + apply Z.le_min_l.
   + apply first_at_ok with w; [lia|exact W|lia].
 - apply Z.le_trans with (m:=first_at p (16*(0+w mod 65536/16))).
   + apply Z.le_min_r.
   + apply first_at_ok with w; [lia|exact W|assert (E:w mod 65536=w) by (apply Z.mod_small;lia);lia].
Qed.

Local Open Scope R_scope.
Definition dot p x z := IZR (ax p)*x+IZR (az p)*z.
Definition bounds table p := forall i w a c,
 (0<=i<=cap p)%Z -> cone p i w -> K.lookup table w a c ->
 1000*dot p (real32 a) (real32 c)<=IZR (curve p i).
Lemma bounds_ok table p :
 limits p=true -> order p=true -> check p 0 (F.dirs table)=true -> bounds table p.
Proof.
 intros H O T i w a c I W L.
 pose proof (arrived _ _ _ H I W) as A.
 pose proof (monotone _ _ _ O A (proj2 I)) as D.
 pose proof (select _ _ _ _ _ T L) as B0. unfold row in B0.
 apply orb_true_iff in B0 as [B0|B0]; [apply Z.ltb_lt in B0;lia|].
 destruct (fixed a) as [j|] eqn:J; try discriminate.
 destruct (fixed c) as [l|] eqn:G; try discriminate.
 apply Z.leb_le in B0. apply IZR_le in B0,D.
 rewrite !mult_IZR,plus_IZR,!mult_IZR in B0. unfold dot.
 rewrite (exact_fixed _ _ J),(exact_fixed _ _ G). lra.
Qed.

Lemma across p a c r :
 limits p=true -> a*a+c*c<=1000001/1000000 -> -10<=r<=10 ->
 100*r*dot p c (-a)<=IZR (size p).
Proof.
 intros H B R. unfold limits in H. rewrite !andb_true_iff,!Z.leb_le in H.
 destruct H as [[_ P] Q]. apply IZR_le in P,Q.
 rewrite !mult_IZR,plus_IZR,!mult_IZR in Q.
 set (u:=IZR (ax p)) in *. set (v:=IZR (az p)) in *. set (s:=IZR (size p)) in *.
 assert (Y:0<=u*u+v*v) by nra.
 pose proof (Rmult_le_compat_l _ _ _ Y B) as D.
 assert (A:-s<=1000*(u*c+v*(-a))<=s).
 { pose proof (Rle_0_sqr (u*a+v*c)). unfold Rsqr in *.
   assert (G:1000*(u*c+v*(-a))*(1000*(u*c+v*(-a)))<=s*s) by nra.
   nra. }
 unfold dot. fold u v. nra.
Qed.

Definition survey p := limits p && order p && check p 0 (F.dirs F.jp) && check p 0 (F.dirs F.us).
Definition valid p := limits p=true /\ bounds F.jp p /\ bounds F.us p.
Theorem ready p : survey p=true -> valid p.
Proof.
 unfold survey. rewrite !andb_true_iff. intros [[[H O] J] U].
 exact (conj H (conj (bounds_ok _ _ H O J) (bounds_ok _ _ H O U))).
Qed.
End TurnEnvelope.
