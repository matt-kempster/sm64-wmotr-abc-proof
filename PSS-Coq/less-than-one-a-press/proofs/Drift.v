(** JP/US local freefall update and the distance obtainable by side drift.
    We use the generated binary32 directions, including table quantisation.
    The eventual path argument permits any facing on any update. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  FrontData T11Ground T11Facing Delayed982 AirSteering RoryCosine RorySteering
  SkipPinData.
Import PSSMesh ListNotations.
Module Drift.
Import SkipPinData.

(** Join the already checked drag approach and stick arithmetic to the
    extra one-unit subtraction on the high positive branch. *)
Definition penalty fv threshold (body:statement) :=
 match body with
 | Ssequence (Sset a (Efield _ f _))
     (Sifthenelse (Ebinop Ogt (Etempvar b _) (Etempvar t _) _)
       (Ssequence (Sset c (Efield _ g _))
         (Sassign (Efield _ h _) (Ebinop Osub (Etempvar d _) (Econst_single k _) _))) Sskip) =>
    Pos.eqb f fv && Pos.eqb g fv && Pos.eqb h fv && Pos.eqb t threshold &&
    Pos.eqb a b && Pos.eqb c d && FrontData.same k (single_int 1)
 | _ => false end.
Module JP.
Import jp_mario_actions_airborne.
Definition extra := occurs (penalty _forwardVel _dragThreshold) (fn_body f_update_air_without_turn).
End JP.
Module US.
Import us_mario_actions_airborne.
Definition extra := occurs (penalty _forwardVel _dragThreshold) (fn_body f_update_air_without_turn).
End US.
Definition source := JP.extra=true /\ US.extra=true /\
  Delayed982.source=true /\ AirSteering.air_code=true.
Lemma source_ok : source.
Proof.
 split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
 exact (conj Delayed982.source_checked AirSteering.air_code_ok).
Qed.

Local Open Scope Z_scope.
Definition unit_row (p:init_data*init_data) :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match fixed a,fixed c with
   | Some i,Some j => 1000000*(i*i+j*j) <=? 1000001*17179869184*17179869184
   | _,_ => false end
 | _ => false end.
Definition circle table := forallb unit_row (F.dirs table).
Lemma jp_circle : circle F.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us_circle : circle F.us=true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition almost table := forall y a c, K.lookup table y a c ->
 real32 a*real32 a + real32 c*real32 c <= 1000001/1000000.
Lemma almost_ok table : circle table=true -> almost table.
Proof.
 intros H y a c L. unfold circle in H. rewrite forallb_forall in H.
 specialize (H _ (nth_error_In _ _ L)). cbn [unit_row] in H.
 destruct (fixed a) as [i|] eqn:A; try discriminate.
 destruct (fixed c) as [j|] eqn:C; try discriminate.
 apply Z.leb_le in H. apply IZR_le in H. rewrite !mult_IZR, plus_IZR, !mult_IZR in H.
 rewrite (exact_fixed _ _ A),(exact_fixed _ _ C). lra.
Qed.

(** Keep the multiplication order used in update_air_without_turn.
    m is the normalized magnitude, zero for a neutral stick. *)
Definition accelerate v m c :=
  Float32.add
   (Float32.add (Float32.add v (Float32.neg K.drag))
      (Float32.mul (Float32.mul m c) K.boost))
   (Float32.neg (single_int 1)).
Lemma increment v m c :
 finite32 v -> 36<=real32 v<=512 -> finite32 m -> 0<=real32 m<=1 ->
 finite32 c -> -1<=real32 c<=1 ->
 finite32 (accelerate v m c) /\
 -286/100<=real32 (accelerate v m c)-real32 v<=4/25.
Proof.
 intros V P M Q C H.
 destruct K.constants as [G [D [B J]]]. destruct (exact_int 1 ltac:(lia)) as [I F1].
 pose proof (neg_value K.drag) as N. pose proof (neg_value (single_int 1)) as O.
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [Fa [_ A]].
 destruct (T11Ground.mul13 _ _ M C ltac:(nra)) as [Fb [_ E]].
 assert (U:-1<=real32 m*real32 c<=1) by nra.
 destruct (T11Ground.mul13 _ _ Fb B ltac:(rewrite J;lra)) as [Fc [_ F2]].
 rewrite J in F2.
 destruct (T11Ground.plus13 _ _ Fa Fc ltac:(lra)) as [Fd [_ F3]].
 destruct (T11Ground.plus13 _ _ Fd (neg_finite _ F1) ltac:(lra)) as [Fe [_ F4]].
 split; [exact Fe|unfold accelerate;lra].
Qed.

Definition fast table v u r := exists ang a c m,
 K.lookup table ang a c /\ finite32 v /\ 36<=real32 v<=512 /\
 finite32 m /\ 0<=real32 m<=1 /\ u=accelerate v m c /\ r=AirSteering.side m a.
Definition high table := forall v u r, fast table v u r ->
 0<=real32 u<=real32 v+4/25 /\ -10<=real32 r<=10.
Lemma high_ok table : K.tables table -> AirSteering.lateral table -> high table.
Proof.
 intros T S v u r (ang&a&c&m&L&V&P&M&Q&->&->).
 destruct (T _ _ _ L) as [_ [_ [C [H _]]]].
 destruct (increment _ _ _ V P M Q C H) as [_ A].
 destruct (S _ _ _ M Q (nth_error_In _ _ L)) as [_ D]. split; lra.
Qed.

(** Project onto any unit direction, including the bearing to a target.
    Grant a full sideways term even at maximum acceleration. *)
Definition span W := (1000001/1000000)*(W+5/4).
Lemma projection W u r a c f h j :
 40<=W -> -W<=u<=W -> -10<=r<=10 -> 0<=f<=1 ->
 a*a+c*c<=1000001/1000000 -> h*h+j*j<=1 ->
 h*(f*(u*a+r*c))+j*(f*(u*c-r*a))<=span W.
Proof.
 intros B V R F0 N D.
 set (p:=h*a+j*c). set (q:=h*c-j*a).
 assert (T:p*p+q*q<=1000001/1000000).
 { replace (p*p+q*q) with ((h*h+j*j)*(a*a+c*c)) by (unfold p,q;ring).
   replace (1000001/1000000) with (1*(1000001/1000000)) by ring.
   apply Rmult_le_compat; nra. }
 assert (S:u*u+r*r<=W*W+100) by nra.
 assert (X:(u*u+r*r)*(p*p+q*q)<=(W*W+100)*(1000001/1000000)).
 { apply Rmult_le_compat; nra. }
 assert (Y:(u*p+r*q)*(u*p+r*q)<=span W*span W).
 { pose proof (Rle_0_sqr (u*q-r*p)). unfold Rsqr in *. unfold span. nra. }
 assert (Z0:0<=span W) by (unfold span;lra).
 assert (A:u*p+r*q<=span W) by nra.
 replace (h*(f*(u*a+r*c))+j*(f*(u*c-r*a))) with (f*(u*p+r*q)) by (unfold p,q;ring).
 nra.
Qed.

Definition boundary := source /\ almost F.jp /\ almost F.us /\ high F.jp /\ high F.us /\
 (forall W u r a c f h j, 40<=W -> -W<=u<=W -> -10<=r<=10 -> 0<=f<=1 ->
  a*a+c*c<=1000001/1000000 -> h*h+j*j<=1 -> h*(f*(u*a+r*c))+j*(f*(u*c-r*a))<=span W).
Theorem checked : boundary.
Proof.
 destruct K.checked as [[J _] [U _]].
 split; [exact source_ok|]. split; [exact (almost_ok _ jp_circle)|].
 split; [exact (almost_ok _ us_circle)|].
 split; [exact (high_ok _ J (AirSteering.lateral_checked _ F.jp_ok))|].
 split; [exact (high_ok _ U (AirSteering.lateral_checked _ F.us_ok))|].
 exact projection.
Qed.
End Drift.

Theorem drift_checked : Drift.boundary.
Proof. exact Drift.checked. Qed.
