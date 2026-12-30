(** Exact incoming binary32 velocities for the first rebound. Uses
    ordinary gravity after each movement, including the landing.
    No assumption about preceding ground support or horizontal steering. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra Clight Cop.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSpeed T11Ground
 Landing1494.
Import ListNotations.
Module BounceLift.
Module D := Landing1494.
Module G := PSSGround.
Local Open Scope Z_scope.

(** Check the sequence of subtraction and terminal-velocity comparison
    in the ordinary branch, in addition to the generated landing test. *)
Definition branch m vel s :=
 match s with
 | Ssequence sub (Ssequence (Sset i a)
   (Sifthenelse (Ebinop Olt (Etempvar j _) (Eunop Oneg (Econst_single k _) _) _)
      (Sassign b (Eunop Oneg (Econst_single k' _) _)) Sskip)) =>
   D.ordinary m vel sub && D.yslot m vel a && D.yslot m vel b && Pos.eqb i j &&
   Int.eq (Float32.to_bits k) (Int.repr 1117126656) &&
   Int.eq (Float32.to_bits k') (Int.repr 1117126656)
 | _=>false end.
Definition source :=
 occurs (branch jp_mario_step._m jp_mario_step._vel) (fn_body jp_mario_step.f_apply_gravity) &&
 occurs (branch us_mario_step._m us_mario_step._vel) (fn_body us_mario_step.f_apply_gravity).
Lemma source_ok : source=true. Proof. vm_compute;reflexivity. Qed.

Definition terminal := Float32.neg (single_int 75).
Definition tick v :=
 let w:=Float32.sub v (single_int 4) in
 if Float32.cmp Clt w terminal then terminal else w.
Fixpoint drop (n:nat) v :=
 match n with O=>v | S i=>tick (drop i v) end.
Definition rebound n v := Float32.div (Float32.neg (drop n v)) (single_int 2).
Definition target n := single_int (2*Z.of_nat n).

Local Open Scope R_scope.
Local Transparent Float32.sub Float32.div.
Definition range v := finite32 v /\ -75<=real32 v<=128.
Lemma room x : -256<=x<=256 -> Rabs (rn x)<huge.
Proof.
 intro H. pose proof (T11Ground.round8 _ H).
 assert (L:1000<huge) by (change (1000<340282366920938463463374607431768211456);lra).
 apply Rabs_lt;lra.
Qed.
Lemma tick_real v : range v ->
 range (tick v) /\ real32 (tick v)=Rmax (-75) (rn (real32 v-4)).
Proof.
 intros [F B]. destruct (exact_int 4 ltac:(lia)) as [C K].
 destruct (exact_int 75 ltac:(lia)) as [U V].
 assert (W:finite32 terminal) by (apply neg_finite;exact V).
 assert (L:real32 terminal= -75) by (unfold terminal;rewrite neg_value,U;reflexivity).
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE
   v (single_int 4) F K) as M.
 fold rn in M. fold real32 in M.
 rewrite Rlt_bool_true in M by (apply room;rewrite C;lra).
 destruct M as [Q [P _]].
 change (real32 (Float32.sub v (single_int 4))=rn (real32 v-real32 (single_int 4))) in Q.
 rewrite C in Q. change (finite32 (Float32.sub v (single_int 4))) in P.
 pose proof (T11Ground.round8 (real32 v-4) ltac:(lra)) as R.
 unfold tick. destruct (Float32.cmp Clt _ _) eqn:H.
 - apply (proj1 (lt_float _ _ P W)) in H.
   split;[split;[exact W|lra]|rewrite Rmax_left by lra;exact L].
 - assert (N:real32 terminal<=real32 (Float32.sub v (single_int 4))).
   { apply Rnot_lt_le. intro I. apply (proj2 (lt_float _ _ P W)) in I. congruence. }
   split;[split;[exact P|lra]|rewrite Rmax_right by lra;exact Q].
Qed.
Lemma order n v w : range v -> range w -> real32 v<=real32 w ->
 range (drop n v) /\ range (drop n w) /\ real32 (drop n v)<=real32 (drop n w).
Proof.
 intros A B C. induction n as [|n [X [Y Z0]]].
 - exact (conj A (conj B C)).
 - destruct (tick_real _ X) as [I P]. destruct (tick_real _ Y) as [J Q].
   split;[exact I|]. split;[exact J|]. cbn [drop]. rewrite P,Q.
   apply Rmax_lub;[apply Rmax_l|]. eapply Rle_trans;[|apply Rmax_r]. apply rn_le;lra.
Qed.
Lemma half v : range v -> finite32 (Float32.div (Float32.neg v) (single_int 2)) /\
 real32 (Float32.div (Float32.neg v) (single_int 2))=rn (-real32 v/2).
Proof.
 intros [F B]. destruct (exact_int 2 ltac:(lia)) as [E K].
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE
   (Float32.neg v) (single_int 2) ltac:(fold real32;rewrite E;lra)) as M.
 fold rn in M. fold real32 in M.
 rewrite Rlt_bool_true in M by (apply room;rewrite neg_value,E;lra).
 destruct M as [Q [P _]]. split;[exact (eq_trans P (neg_finite _ F))|].
 change (real32 (Float32.div (Float32.neg v) (single_int 2))=
   rn (real32 (Float32.neg v)/real32 (single_int 2))) in Q.
 rewrite neg_value,E in Q. exact Q.
Qed.
Lemma antitone n v w : range v -> range w -> real32 v<=real32 w ->
 real32 (rebound n w)<=real32 (rebound n v).
Proof.
 intros A B C. destruct (order n v w A B C) as [I [J K]].
 unfold rebound. rewrite (proj2 (half _ I)),(proj2 (half _ J)). apply rn_le;lra.
Qed.

(** Inclusive limits. Test both endpoints and their immediately
    adjacent outside floats, then apply monotonicity to all interiors. *)
Definition low n := word (if Nat.eqb n 1 then 3028287488 else 3040870399).
Definition high (n:nat) :=
 word (match n with O=>0 | S O=>872415232 | S (S O)=>884998143 | _=>891289600 end).
Definition predv v := Float32.neg (G.following (Float32.neg v)).
Definition succv := G.following.
Definition near v :=
 finite32 v /\ Float32.cmp Clt (single_int (-1)) v=true /\
 Float32.cmp Clt v (single_int 1)=true.
Lemma near_ok v : near v -> range v.
Proof.
 intros [F [A B]]. destruct (exact_int (-1) ltac:(lia)) as [X U].
 destruct (exact_int 1 ltac:(lia)) as [Y V].
 apply (proj1 (lt_float _ _ U F)) in A. apply (proj1 (lt_float _ _ F V)) in B.
 split;[exact F|lra].
Qed.
Definition edges n :=
 near (low n) /\ near (high n) /\ near (predv (low n)) /\ near (succv (high n)) /\
 finite32 (G.following (Float32.neg (low n))) /\ finite32 (target n) /\
 rebound n (low n)=target n /\ rebound n (high n)=target n /\
 Float32.cmp Clt (target n) (rebound n (predv (low n)))=true /\
 Float32.cmp Clt (rebound n (succv (high n))) (target n)=true /\
 rebound n (single_int 0)=target n /\ Float32.cmp Clt (drop n (single_int 0)) (single_int 0)=true.
Lemma same (x y:float32) : Int.eq (Float32.to_bits x) (Float32.to_bits y)=true -> x=y.
Proof.
 intro E. apply Int.same_if_eq in E.
 rewrite <- (Float32.of_to_bits x), <- (Float32.of_to_bits y), E. reflexivity.
Qed.
Lemma cells n : (1<=n<=3)%nat -> edges n.
Proof.
 intros H. assert (n=1%nat \/ n=2%nat \/ n=3%nat) by lia.
 destruct H0 as [->|[->| ->]].
 all: clear H; unfold edges,near.
 all: repeat match goal with |- _ /\ _ => split end.
 all: match goal with |- @eq float32 _ _ => apply same | _ => idtac end.
 all: vm_compute;reflexivity.
Qed.
Definition exact_band n := forall v, range v ->
 (real32 (rebound n v)=real32 (target n) <->
  real32 (low n)<=real32 v<=real32 (high n)).
Lemma band n : edges n -> exact_band n.
Proof.
 intros [L [U [A [B [N [F [P [Q [C [D _]]]]]]]]]] v V.
 apply near_ok in L,U,A,B.
 apply (proj1 (lt_float _ _ F (proj1 (half _ (proj1 (order n _ _ A A (Rle_refl _))))))) in C.
 apply (proj1 (lt_float _ _ (proj1 (half _ (proj1 (order n _ _ B B (Rle_refl _))))) F)) in D.
 change (real32 (target n)<real32 (rebound n (predv (low n)))) in C.
 change (real32 (rebound n (succv (high n)))<real32 (target n)) in D.
 split.
 - intro E. split;apply Rnot_lt_le;intro K.
   + assert (J:real32 v<=real32 (predv (low n))).
     { pose proof (G.successor _ (Float32.neg v) (neg_finite _ (proj1 L)) N
        ltac:(rewrite !neg_value;lra)) as W.
       unfold predv. rewrite neg_value. rewrite neg_value in W. lra. }
     pose proof (antitone n _ _ V A J). lra.
   + pose proof (G.successor _ _ (proj1 U) (proj1 B) K) as J.
     pose proof (antitone n _ _ B V J). unfold succv in *. lra.
 - intros [I J]. pose proof (antitone n _ _ L V I) as X.
   pose proof (antitone n _ _ V U J) as Y. rewrite P in X. rewrite Q in Y. lra.
Qed.
Definition boundary := source=true /\ Landing1494.boundary /\
 forall n, (1<=n<=3)%nat -> exact_band n /\ edges n.
Theorem checked : boundary.
Proof.
 split;[exact source_ok|]. split;[exact Landing1494.checked|].
 intros n H. exact (conj (band n (cells n H)) (cells n H)).
Qed.
End BounceLift.
Theorem bounce_lift_checked : BounceLift.boundary.
Proof. exact BounceLift.checked. Qed.
