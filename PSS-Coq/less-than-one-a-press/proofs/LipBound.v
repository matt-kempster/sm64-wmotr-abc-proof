(** A wider exclusion. Let the air steering change the landing itself.
    Only the time to land, the speed transfer and the class of the
    release matter. No contact positions are assumed. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit T11Ground Departure1040 AirMaximum.
Module LipBound.
Module M := AirMaximum.
Module D := Departure1040.
Import ChargeLimit.
Local Open Scope R_scope.

(** The same multiplication and division as ChargeLimit.normed_err,
    at the lower speeds of the second lip. *)
Lemma divide_err old new v : 0 < real32 old <= 122 -> 80 <= real32 new <= 730 ->
  small_speed v ->
  let w := normed old new v in
  finite32 w /\ -1/10 <= real32 w * real32 new - real32 v * real32 old <= 1/10.
Proof.
  intros O N [Fv V] w.
  assert (B : -63000 <= real32 v * real32 old <= 63000) by nra.
  destruct (mult v old Fv (notzero old ltac:(lra)) ltac:(lra)) as [Fm M].
  pose proof (r18 (real32 v * real32 old) ltac:(lra)) as D. rewrite <- M in D.
  set (p := Float32.mul v old) in *.
  assert (Z : real32 new <> 0) by lra.
  set (q := real32 p / real32 new).
  assert (Q : q * real32 new = real32 p) by (unfold q; field; assumption).
  assert (L : -1024 <= q <= 1024) by nra.
  pose proof (r10 _ L) as E.
  pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new Z) as J.
  fold rn in J. fold real32 in J. fold q in J.
  assert (T : Rabs (rn q) < huge) by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in J by exact T.
  destruct J as [I [G _]].
  change (real32 w = rn q) in I.
  split; [exact (eq_trans G Fm)|]. rewrite I. nra.
Qed.

Lemma renorm old x z :
  0 < real32 old <= 122 -> small_speed x -> small_speed z ->
  80 <= real32 (speed32 x z) ->
  let a := normed old (speed32 x z) x in let b := normed old (speed32 x z) z in
  finite32 a /\ finite32 b /\ disc (real32 a) (real32 b) (real32 old + 6/1000).
Proof.
  intros O X Zs L a b.
  destruct (speed_err _ _ X Zs) as [U E].
  destruct (divide_err old (speed32 x z) x O (conj L U) X) as [Fa Ea].
  destruct (divide_err old (speed32 x z) z O (conj L U) Zs) as [Fb Eb].
  split; [exact Fa|]. split; [exact Fb|].
  fold a in Ea. fold b in Eb. set (n := real32 (speed32 x z)) in *.
  assert (D : disc (real32 x) (real32 z) (n+2/1000)).
  { apply disc_of; nra. }
  intros u v W. specialize (D u v W).
  pose proof (perturbed _ _ _ _ W Ea Eb) as K.
  pose proof (Rmult_le_compat_r (real32 old) _ _ (Rlt_le _ _ (proj1 O)) D) as R.
  apply Rmult_le_reg_r with n; [lra|]. lra.
Qed.

Definition apply_loss a g f := Float32.mul (Float32.add a g) f.
Lemma after_loss a g f : finite32 a -> -123<=real32 a<=123 ->
 finite32 g -> -2<=real32 g<=2 -> finite32 f -> 0<=real32 f<=1000002/1000000 ->
 let w := apply_loss a g f in small_speed w /\
 -2/1000 <= real32 w - (real32 a + real32 g)*real32 f <= 2/1000.
Proof.
 intros A B G C F L w.
 destruct (T11Ground.plus13 a g A G ltac:(lra)) as [V [_ D]].
 destruct (T11Ground.mul13 _ _ V F ltac:(nra)) as [W [_ E]].
 unfold w,apply_loss. split; [split; [exact W|nra]|nra].
Qed.

Definition takeoff old x z f :=
 let n := speed32 x z in
 speed32 (apply_loss (normed old n x) D.fx f)
         (apply_loss (normed old n z) D.fz f).

Definition ordinary old x z f v :=
 0<real32 old<=real32 v+1/100 /\ small_speed x /\ small_speed z /\
 80<=real32 (speed32 x z) /\ finite32 f /\ 0<=real32 f<=1000002/1000000.
Definition upper := forall v old x z f, M.path M.crossing 21 v ->
 ordinary old x z f v -> real32 (takeoff old x z f)<12319/100.
Lemma all_landings : upper.
Proof.
 intros v old x z f P [O [X [Zs [N [F L]]]]].
 destruct M.checked as [_ [_ [_ C]]]. pose proof (C _ P) as U.
 change (real32 v<=15942081 * /131072) in U.
 assert (R:0<real32 old<=122) by lra.
 destruct (renorm old x z R X Zs N) as [Fa [Fb E]].
 set (a:=normed old (speed32 x z) x) in *.
 set (b:=normed old (speed32 x z) z) in *.
 pose proof (disc_inv _ _ _ E) as Q.
 assert (S:-123<=real32 a<=123 /\ -123<=real32 b<=123) by
    (unfold squares in Q; nra).
 assert (G:finite32 D.fx /\ finite32 D.fz) by (split;vm_compute;reflexivity).
 assert (Gx:real32 D.fx = -12129249 / 67108864) by reflexivity.
 assert (Gz:real32 D.fz = -12776355 / 8388608) by reflexivity.
 assert (D0:disc (real32 D.fx) (real32 D.fz) (1534/1000)).
 { apply disc_of; [lra|]. unfold squares; rewrite Gx,Gz; lra. }
 destruct (after_loss a D.fx f Fa (proj1 S) (proj1 G) ltac:(lra) F L) as [A B].
 destruct (after_loss b D.fz f Fb (proj2 S) (proj2 G) ltac:(lra) F L) as [H J].
 assert (Y:disc (real32 (apply_loss a D.fx f)) (real32 (apply_loss b D.fz f))
                 (123184/1000)).
 { intros i j I. specialize (D0 i j I). specialize (E i j I).
   assert (IJ:-1<=i<=1 /\ -1<=j<=1) by (unfold squares in I;nra).
   assert (W:i*(real32 a+real32 D.fx)+j*(real32 b+real32 D.fz)<=123179/1000) by lra.
   assert (V0:(i*(real32 a+real32 D.fx)+j*(real32 b+real32 D.fz))*real32 f
             <=12318/100) by nra.
   nra. }
 pose proof (disc_inv _ _ _ Y) as T.
 destruct (speed_err _ _ A H) as [_ K].
 unfold takeoff. fold a b. nra.
Qed.
End LipBound.
