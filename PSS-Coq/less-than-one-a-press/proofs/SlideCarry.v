(** A second ordinary ground slide cannot use the first slide's large
    forward speed. Check the JP and US cap in update_sliding_angle, then
    bound the very next application of the rounded movement equations.
    Braking, a new launch and intervening vector writes are separate cases. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit Oblique982 T11Ground Drop1191 LipBound LipOpt.
Import ListNotations.
Module SlideCarry.
Import ChargeLimit.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Local Open Scope R_scope.

Definition hundred := single_int 100.
Definition read_m m k e :=
 match e with
 | Efield (Ederef (Etempvar p _) _) f _ => Pos.eqb p m && Pos.eqb f k
 | _ => false end.
Definition store m k v s :=
 match s with
 | Ssequence (Sset a input) (Ssequence (Sset b divisor)
     (Sassign dst (Ebinop Odiv (Ebinop Omul (Etempvar c _) (Econst_single n _) _)
       (Etempvar d _) _))) =>
     read_m m k input && read_m m v divisor && read_m m k dst &&
     Pos.eqb a c && Pos.eqb b d && FrontData.same n hundred
 | _ => false end.
Definition clip m x z v s :=
 match s with
 | Ssequence (Sset a e)
     (Sifthenelse (Ebinop Ogt (Etempvar b _) (Econst_single n _) _)
       (Ssequence sx sz) Sskip) =>
     read_m m v e && Pos.eqb a b && FrontData.same n hundred &&
     store m x v sx && store m z v sz
 | _ => false end.
Definition code :=
 occurs (clip J._m J._slideVelX J._slideVelZ J._forwardVel)
   (fn_body J.f_update_sliding_angle) &&
 occurs (clip U._m U._slideVelX U._slideVelZ U._forwardVel)
   (fn_body U.f_update_sliding_angle) &&
 ChargeLimit.US.code && LipOpt.operations.
Lemma syntax : code=true. Proof. vm_compute. reflexivity. Qed.

Lemma positive x z : small_speed x -> small_speed z ->
  0<=real32 (speed32 x z).
Proof.
 intros X Zs. rewrite (speed_formula _ _ X Zs).
 destruct (exact_int 0 ltac:(lia)) as [E _].
 rewrite <- E at 1. rewrite <- rn_repr. apply rn_le.
 rewrite E. apply sqrt_pos.
Qed.

Definition cap x z := normed hundred (speed32 x z) x.
Lemma lower (x z a b t:R) :
 -512<=x<=512 -> -512<=z<=512 ->
 100<t -> -/4<= t*t-squares x z <= /4 ->
 -1/10<= a*t-x*100 <=1/10 -> -1/10<=b*t-z*100<=1/10 ->
 9990<=squares a b.
Proof.
 unfold squares. intros X Z T H A B.
 assert (C:10000*(x*x+z*z)-22000<=(a*a+b*b)*(t*t)).
 { assert (L:-512/10<=x*(a*t-x*100)<=512/10) by nra.
   assert (M:-512/10<=z*(b*t-z*100)<=512/10) by nra.
   pose proof (Rle_0_sqr (a*t-x*100)).
   pose proof (Rle_0_sqr (b*t-z*100)). unfold Rsqr in *. lra. }
 apply Rmult_le_reg_r with (t*t); nra.
Qed.

Definition small c bound := finite32 c /\ -bound<=real32 c<=bound.
Lemma capped x z :
 small_speed x -> small_speed z -> 100<real32 (speed32 x z) ->
 let a := cap x z in let b := normed hundred (speed32 x z) z in
 small a 101 /\ small b 101 /\ 9990<=squares (real32 a) (real32 b) /\
 99<=real32 (speed32 a b)<=101.
Proof.
 intros X Z T a b.
 pose proof (exact_int 100 ltac:(lia)) as [V _].
 change (real32 hundred=100) in V.
 assert (O : 0<real32 hundred<=122) by lra.
 destruct (LipBound.renorm hundred x z O X Z ltac:(lra)) as [Fa [Fb E]].
 fold b in E,Fb. change (finite32 a) in Fa.
 change (disc (real32 a) (real32 b) (real32 hundred+6/1000)) in E.
 pose proof (disc_inv _ _ _ E) as D. rewrite V in D.
 assert (A:small a 101 /\ small b 101) by (unfold small,squares in *; intuition nra).
 destruct (speed_err _ _ X Z) as [U B].
 assert (N:80<=real32 (speed32 x z)<=730) by lra.
 destruct (LipBound.divide_err _ _ _ O N X) as [_ Jx].
 destruct (LipBound.divide_err _ _ _ O N Z) as [_ Jz].
 rewrite V in Jx,Jz.
 assert (L:9990<=squares (real32 a) (real32 b)) by
   (exact (lower _ _ _ _ _ (proj2 X) (proj2 Z) T B Jx Jz)).
 destruct A as [A C]. split; [exact A|]. split; [exact C|]. split; [exact L|].
 assert (P:small_speed a) by (unfold small_speed,small in *;split;[exact Fa|lra]).
 assert (Q:small_speed b) by (unfold small_speed,small in *;split;[exact Fb|lra]).
 pose proof (positive _ _ P Q).
 destruct (speed_err _ _ P Q) as [_ S]. nra.
Qed.
Definition delta z m t :=
 Float32.mul (Float32.mul (Float32.mul z m) t) Oblique982.turn.
Lemma delta_small z m t : small z 108 -> small m 1 -> small t 1 ->
 small (delta z m t) (59/10).
Proof.
 intros [Z X] [M Y] [T B].
 destruct (T11Ground.mul13 _ _ Z M ltac:(nra)) as [F [_ U]].
 assert (W: -109<=real32 (Float32.mul z m)<=109) by nra.
 destruct (T11Ground.mul13 _ _ F T ltac:(nra)) as [G [_ V]].
 assert (A:-110<=real32 (Float32.mul (Float32.mul z m) t)<=110) by nra.
 assert (D : finite32 Oblique982.turn) by (vm_compute; reflexivity).
 assert (E : real32 Oblique982.turn=13421773/268435456) by reflexivity.
 destruct (T11Ground.mul13 _ _ G D ltac:(rewrite E;lra)) as [K [_ R]].
 rewrite E in R. split; [exact K|unfold delta;lra].
Qed.

Definition rotz x z m t := Float32.sub z (delta (Oblique982.rot x z m t) m t).
Lemma rotated x z m t :
 small x 101 -> small z 101 -> 9990<=squares (real32 x) (real32 z) ->
 small m 1 -> small t 1 ->
 let a:=Oblique982.rot x z m t in let b:=rotz x z m t in
 small_speed a /\ small_speed b /\ 80<=real32 (speed32 a b).
Proof.
 intros [X U] [Z V] L M T a b.
 destruct (delta_small z m t ltac:(split; [exact Z|lra]) M T) as [D D'].
 destruct (T11Ground.plus13 _ _ X D ltac:(lra)) as [A [_ A']].
 change (finite32 a) in A.
 change (real32 x+real32 (delta z m t)-/2048<=real32 a<=
          real32 x+real32 (delta z m t)+/2048) in A'.
 assert (R:-6<=real32 a-real32 x<=6) by lra.
 destruct (delta_small a m t ltac:(split; [exact A|lra]) M T) as [E E'].
 destruct (Drop1191.subtracting z (delta a m t) ltac:(split; [exact Z|lra])
    ltac:(split;[exact E|lra])) as [B B'].
 change (finite32 b) in B.
 change (real32 b=rn (real32 z-real32 (delta a m t))) in B'.
 pose proof (r10 (real32 z-real32 (delta a m t)) ltac:(lra)) as H.
 assert (S:-6<=real32 b-real32 z<=6) by lra.
 assert (P:small_speed a) by (split;[exact A|lra]).
 assert (Q:small_speed b) by (split;[exact B|lra]).
 split;[exact P|]. split; [exact Q|].
 assert (G:7500<=squares (real32 a) (real32 b)).
 { assert (-606<=real32 x*(real32 a-real32 x)) by nra.
   assert (-606<=real32 z*(real32 b-real32 z)) by nra.
   pose proof (Rle_0_sqr (real32 a-real32 x)).
   pose proof (Rle_0_sqr (real32 b-real32 z)).
   unfold squares,Rsqr in *. nra. }
 destruct (speed_err _ _ P Q) as [_ W].
 pose proof (positive _ _ P Q). nra.
Qed.

(** These bounds deliberately allow independent slope components. The
    friction bound applies to ordinary ground loss, not a later speed
    assignment in another action or by a wall. *)
Definition dragOK f := finite32 f /\ 0<=real32 f<=1001/1000.
Lemma applied a g f :
 small a 102 -> small g 11 -> dragOK f ->
 let v:=LipBound.apply_loss a g f in
 small_speed v /\ -1/10<=real32 v-(real32 a+real32 g)*real32 f<=1/10.
Proof.
 intros [A X] [G Y] [F L] v.
 destruct (T11Ground.plus13 _ _ A G ltac:(lra)) as [P [_ B]].
 destruct (T11Ground.mul13 _ _ P F ltac:(nra)) as [Q [_ C]].
 unfold v,LipBound.apply_loss. split; [split;[exact Q|nra]|nra].
Qed.

Definition launch old x z gx gz f :=
 let n:= speed32 x z in
 speed32 (LipBound.apply_loss (normed old n x) gx f)
         (LipBound.apply_loss (normed old n z) gz f).
Lemma uncharged old x z gx gz f :
 99<=real32 old<=101 -> small_speed x -> small_speed z ->
 80<=real32 (speed32 x z) ->
 small gx 11 -> small gz 11 -> dragOK f ->
 real32 (launch old x z gx gz f)<118.
Proof.
 intros O X Z N G H F.
 assert (L:0<real32 old<=122) by lra.
 destruct (LipBound.renorm old x z L X Z N) as [A [B D]].
 set (a:=normed old (speed32 x z) x) in *.
 set (b:=normed old (speed32 x z) z) in *.
 pose proof (disc_inv _ _ _ D) as T.
 assert (R:small a 102 /\ small b 102).
 { unfold small,squares in *. split;split;[exact A|nra|exact B|nra]. }
 destruct (applied a gx f (proj1 R) G F) as [E P].
 destruct (applied b gz f (proj2 R) H F) as [I Q].
 assert (G0:disc (real32 gx) (real32 gz) 16).
 { apply disc_of;[lra|]. unfold squares,small in G,H|-*. nra. }
 assert (Z0:disc (real32 (LipBound.apply_loss a gx f))
                   (real32 (LipBound.apply_loss b gz f)) (1175/10)).
 { intros u v W. specialize (G0 u v W). specialize (D u v W).
   pose proof (perturbed _ _ _ _ W P Q) as J.
   assert (K:u*(real32 a+real32 gx)+v*(real32 b+real32 gz)<=11701/100) by lra.
   destruct F as [_ V].
   assert (Y:(u*(real32 a+real32 gx)+v*(real32 b+real32 gz))*real32 f<=1172/10)
     by nra. lra. }
 pose proof (disc_inv _ _ _ Z0) as M.
 destruct (speed_err _ _ E I) as [_ K].
 unfold launch. fold a b. nra.
Qed.

Definition second x z m t gx gz f :=
 let a:=cap x z in let b:=normed hundred (speed32 x z) z in
 launch (speed32 a b) (Oblique982.rot a b m t) (rotz a b m t) gx gz f.
Definition carry := forall x z m t gx gz f,
 small_speed x -> small_speed z -> 100<real32 (speed32 x z) ->
 small m 1 -> small t 1 -> small gx 11 -> small gz 11 -> dragOK f ->
 real32 (second x z m t gx gz f)<118.
Lemma carry_checked : carry.
Proof.
 intros x z m t gx gz f X Z C M T G H F.
 destruct (capped _ _ X Z C) as [A [B [D U]]].
 destruct (rotated _ _ _ _ A B D M T) as [P [Q L]].
 exact (uncharged _ _ _ _ _ _ U P Q L G H F).
Qed.

Definition boundary := code=true /\ carry.
Theorem checked : boundary.
Proof. exact (conj syntax carry_checked). Qed.
End SlideCarry.
Theorem slide_carry_checked : SlideCarry.boundary.
Proof. exact SlideCarry.checked. Qed.
