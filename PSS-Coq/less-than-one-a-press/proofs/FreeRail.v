(** Ordinary freefall movements into the rail. The
    calculator consumes a rectangular enclosure of attempted quarter
    displacements.  It grants every failed ledge test, even at a blocking
    wall.  Check the lower-only branch in both generated versions. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Integers Floats.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step
  jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Source RailGate T11Ground T11Facing
  AirSteering Flight1191 RorySteering Drift ClimbLedge RailImpact.
Import ListNotations.
Module FreeRail.
Module F:=T11Facing.
Module G:=T11Ground.
Module A:=AirSteering.
Module D:=Flight1191.
Module K:=RorySteering.
Local Open Scope Z_scope.

Definition request f s :=
 match s with
 | Scall None (Evar g _) [_; Econst_int land _; _; Econst_int arg _] =>
   Pos.eqb f g && Int.eq land (Int.repr 67110001) && Int.eq arg Int.one
 | _=>false end.

(** The test and the two returns are on the same Clight branch.
    The result of an earlier nonzero quarter may still be remembered. *)
Definition gate arg upper lower test m intended next copy s :=
 match s with
 | Ssequence
   (Ssequence
    (Sifthenelse (Ebinop Oand (Etempvar a _) (Econst_int b _) _)
      (Sset i (Ecast (Ebinop Oeq (Etempvar u _) (Ecast (Econst_int c _) _) _) _))
      (Sset i' (Econst_int d _)))
    (Sifthenelse (Etempvar i'' _)
      (Sset j (Ecast (Ebinop One (Etempvar l _) (Ecast (Econst_int e _) _) _) _))
      (Sset j' (Econst_int f _))))
   (Sifthenelse (Etempvar j'' _)
     (Ssequence
       (Ssequence
         (Scall (Some k) (Evar g _)
           [Etempvar p _; Etempvar q _; Etempvar x _; Evar y _])
         (Sifthenelse (Etempvar k' _) (Sreturn (Some (Econst_int hit _))) Sskip))
       (Ssequence
         (Scall None (Evar h _) [_;Evar z _])
         (Ssequence _ (Ssequence _ (Sreturn (Some (Econst_int miss _))))))) Sskip) =>
    Pos.eqb a arg && Int.eq b Int.one &&
    Pos.eqb u upper && Pos.eqb l lower && Pos.eqb i i' && Pos.eqb i i'' &&
    Pos.eqb j j' && Pos.eqb j j'' && Pos.eqb k k' &&
    Int.eq c Int.zero && Int.eq d Int.zero && Int.eq e Int.zero && Int.eq f Int.zero &&
    Pos.eqb g test && Pos.eqb p m && Pos.eqb q lower &&
    Pos.eqb x intended && Pos.eqb y next && Pos.eqb h copy && Pos.eqb z next &&
    Int.eq hit (Int.repr 3) && Int.eq miss Int.zero
 | _=>false end.
Module JP.
Import jp_mario_step.
Definition source:=occurs (gate _stepArg _upperWall _lowerWall _check_ledge_grab
 _m _intendedPos _nextPos _vec3f_copy) (fn_body f_perform_air_quarter_step) &&
 occurs (request jp_mario_actions_airborne._common_air_action_step)
    (fn_body jp_mario_actions_airborne.f_act_freefall).
End JP.
Module US.
Import us_mario_step.
Definition source:=occurs (gate _stepArg _upperWall _lowerWall _check_ledge_grab
 _m _intendedPos _nextPos _vec3f_copy) (fn_body f_perform_air_quarter_step) &&
 occurs (request us_mario_actions_airborne._common_air_action_step)
    (fn_body us_mario_actions_airborne.f_act_freefall).
End US.
Lemma gates : JP.source=true /\ US.source=true.
Proof. split;vm_compute;reflexivity. Qed.

Definition coeff table :=
 D.read_coeff table (-13872) (-65172044) 16006376 &&
 D.read_coeff table 2512 16006376 65172044.
Lemma same a : -13872<=a<= -13857 ->
 (a mod 65536)/16=((-13872) mod 65536)/16 /\
 ((a+16384) mod 65536)/16=(2512 mod 65536)/16.
Proof.
 intros H.
 replace (a mod 65536) with (a+65536) by
    (apply Z.mod_unique with (-1);lia).
 rewrite (Z.mod_small (a+16384)) by lia.
 change ((a+65536)/16=3229 /\ (a+16384)/16=157).
 split; symmetry.
 - apply Z.div_unique with (a+13872); lia.
 - apply Z.div_unique with (a+13872); lia.
Qed.

Local Open Scope R_scope.
(** Count the later freefall updates back from touchdown. *)
Inductive tail (tab:list init_data) : Z -> float32 -> Prop :=
 | end_at : forall v, finite32 v -> 268<=real32 v<=269 -> tail tab 0 v
 | before : forall n u v r, tail tab n u -> Drift.fast tab v u r ->
      tail tab (n+1) v.

Lemma range tab n v : K.tables tab -> tail tab n v ->
 finite32 v /\ 268-4/25*IZR n<=real32 v<=269+286/100*IZR n.
Proof.
 intros T H. induction H as [v U B|n u v r H [U B] L].
 - split;[exact U|lra].
 - destruct L as (ang&a&c&m&D0&V&W&M&N&->&_).
   destruct (T _ _ _ D0) as [_ [_ [C [E _]]]].
   pose proof (proj2 (Drift.increment _ _ _ V W M N C E)).
   split;[exact V|rewrite plus_IZR;lra].
Qed.

Definition displacement tab := forall n prev v side a f g h i x z,
 (0<=n<=31)%Z -> tail tab n v -> Drift.fast tab prev v side ->
 (-13872<=a<= -13857)%Z ->
 D.lookup tab a=Some (Init_float32 f, Init_float32 g) ->
 D.lookup tab (a+16384)=Some (Init_float32 h, Init_float32 i) ->
 finite32 x -> -8192<=real32 x<=8192 ->
 finite32 z -> -8192<=real32 z<=8192 ->
 ((0<=n<=6)%Z ->
  -71<=real32 (D.air x (A.component f h v side))-real32 x<= -64 /\
  13<=real32 (D.air z (A.component g i v side))-real32 z<=20) /\
 139 < (real32 (D.air z (A.component g i v side))-real32 z) -
   2*(real32 (D.air x (A.component f h v side))-real32 x).

Lemma box tab : K.tables tab -> A.lateral tab -> coeff tab=true -> displacement tab.
Proof.
 intros T L P n prev v side a f g h i x z J H S B U W X XX Z0 ZZ.
 destruct (range _ _ _ T H) as [V VV].
 destruct J as [Jl Jh]. apply IZR_le in Jl,Jh.
 assert (R:263<=real32 v<=358) by lra.
 assert (Y:finite32 side /\ -10<=real32 side<=10).
 { destruct S as (ang&p&q&m&M&_&_&N&O&_&->). exact (L _ _ _ N O (nth_error_In _ _ M)). }
 destruct Y as [E EE].
 destruct (same _ B) as [B1 B2]. unfold D.lookup in U,W. rewrite B1 in U. rewrite B2 in W.
 unfold coeff in P. apply andb_true_iff in P as [P1 P2].
 destruct (D.values _ _ _ _ _ _ P1 U) as (Fa&Fb&Ra&Rb).
 destruct (D.values _ _ _ _ _ _ P2 W) as (Fc&Fd&Rc&Rd).
 change (real32 f= -65172044/67108864) in Ra.
 change (real32 g=16006376/67108864) in Rb.
 change (real32 h=16006376/67108864) in Rc.
 change (real32 i=65172044/67108864) in Rd.
 destruct (G.mul13 _ _ V Fa ltac:(rewrite Ra;lra)) as [A1 [_ Q1]].
 destruct (G.mul13 _ _ V Fb ltac:(rewrite Rb;lra)) as [A2 [_ Q2]].
 destruct (G.mul13 _ _ E Fc ltac:(rewrite Rc;lra)) as [A3 [_ Q3]].
 destruct (G.mul13 _ _ E Fd ltac:(rewrite Rd;lra)) as [A4 [_ Q4]].
 rewrite Ra in Q1. rewrite Rb in Q2. rewrite Rc in Q3. rewrite Rd in Q4.
 destruct (G.plus13 _ _ A1 A3 ltac:(lra)) as [Ax [_ Qx]].
 destruct (G.plus13 _ _ A2 A4 ltac:(lra)) as [Az [_ Qz]].
 pose proof (proj2 (D.air_ok _ _ X XX Ax ltac:(lra))) as Px.
 pose proof (proj2 (D.air_ok _ _ Z0 ZZ Az ltac:(lra))) as Pz.
 unfold A.component. split.
 - intros [_ Q]. apply IZR_le in Q. split;lra.
 - lra.
Qed.

(** At the start of the last six movements of a long fall, the
    measured landing patch gives P = 2X - Z above 10126. Trace the
    preceding uncorrected air quarters back to any last push. *)
Definition pos x z := 2*real32 x-real32 z.
Definition inside x := finite32 x /\ -8192<=real32 x<=8192.
Inductive prior (tab:list init_data) : Z -> float32 -> float32 -> Prop :=
 | at_six : forall x z, 10126 < pos x z -> prior tab 0 x z
 | previous : forall k x z v u side a f g h i,
     (0<=k<104)%Z ->
     tail tab (6+k/4)%Z v -> Drift.fast tab u v side ->
     (-13872<=a<= -13857)%Z ->
     D.lookup tab a=Some (Init_float32 f, Init_float32 g) ->
     D.lookup tab (a+16384)=Some (Init_float32 h, Init_float32 i) ->
     inside x -> inside z ->
     prior tab k (D.air x (A.component f h v side)) (D.air z (A.component g i v side)) ->
     prior tab (k+1) x z.

Lemma at_least tab k x z : displacement tab -> prior tab k x z ->
  (0<=k)%Z /\ 10126+139*IZR k < pos x z.
Proof.
 intros T U. induction U as [x z H|k x z v u s a f g h i J H S B X Z0 [A AA] [P PP] _ [_ R]].
 - split;[lia|lra].
 - pose proof (Z.div_mod k 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound k 4 ltac:(lia)).
   assert (Q:(0<=6+k/4<=31)%Z) by lia.
   pose proof (proj2 (T _ _ _ _ _ _ _ _ _ _ _ Q H S B X Z0 A AA P PP)).
   split;[lia|]. unfold pos in *. rewrite plus_IZR. lra.
Qed.

Definition barrier tab := forall k x z,
  prior tab k x z -> inside x -> inside z ->
  (k<104)%Z /\ 10126 < pos x z /\
  ((4<=k)%Z -> 10682 < pos x z) /\
  (forall X Z0, 2*X-Z0<=10126 -> (4<=k)%Z ->
      real32 x<=X+130 -> Z0-130<=real32 z -> False).
Lemma barrier_ok tab : displacement tab -> barrier tab.
Proof.
 intros T k x z W [_ A] [_ B].
 destruct (at_least _ _ _ _ T W) as [I R]. apply IZR_le in I.
 unfold pos in *. split.
 - apply Z.lt_nge. intro U. apply IZR_le in U. lra.
 - split;[lra|]. split.
   + intro C. apply IZR_le in C. lra.
   + intros X Z0 V C. apply IZR_le in C. lra.
Qed.

Definition boundary := JP.source=true /\ US.source=true /\ A.air_code=true /\
 ClimbLedge.source=true /\ RailImpact.JP.code=true /\ RailImpact.US.code=true /\
 displacement F.jp /\ displacement F.us /\ barrier F.jp /\ barrier F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [[J _] [U _]].
 destruct RailImpact.checked as [H [I _]].
 refine (conj (proj1 gates) (conj (proj2 gates) (conj A.air_code_ok
   (conj ClimbLedge.source_ok (conj H (conj I (conj _ _))))))).
 - apply box;[exact J|exact (A.lateral_checked _ F.jp_ok)|vm_compute;reflexivity].
 - split.
   + apply box;[exact U|exact (A.lateral_checked _ F.us_ok)|vm_compute;reflexivity].
   + split;apply barrier_ok.
     * apply box;[exact J|exact (A.lateral_checked _ F.jp_ok)|vm_compute;reflexivity].
     * apply box;[exact U|exact (A.lateral_checked _ F.us_ok)|vm_compute;reflexivity].
Qed.
End FreeRail.
Theorem free_rail_checked : FreeRail.boundary.
Proof. exact FreeRail.checked. Qed.
