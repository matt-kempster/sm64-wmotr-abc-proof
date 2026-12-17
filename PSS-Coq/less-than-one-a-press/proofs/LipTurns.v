(** The last five turns of the lip route and a possible later entry.
    The direction proof uses ordinary sign-changing reflections. The
    one-quarter result checks the actual rounded wall distances, without
    requiring an arrival at the recorded position. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  EarlyGround FrontData SlideSpeed T11Ground T11Pair T11Post T11Facing EastTurn
  SecondTurn Shortcut1194.
Import ListNotations PSSMesh T11Ground T11Pair EastTurn SecondTurn.
Module LipTurns.
Local Open Scope Z_scope.

Definition geometry data table :=
  map (yaw data table) [1055;1014;1200;1190;1037;1042;1189] =
    map (@Some Z) [27308;-20277;11548;-10825;23664;23664;-10825] /\
  face data 1037 = Some ((993,-2369,-5614),(993,-2267,-5614),(1280,-2177,-5272)) /\
  face data 1042 = Some ((993,-2369,-5614),(1280,-2177,-5272),(1280,-2280,-5272)) /\
  FrontData.coefficients data 1038 ix iz inner_origin = true /\
  face data 1510 = Some ((1375,-2280,-5309),(1142,-2369,-5755),(993,-2369,-5614)).

Definition suffix f g i j k h :=
  turns (-20277) f g /\ turns 11548 g i /\ turns (-10825) i j /\
  turns 23664 j k /\ turns (-10825) k h.
Definition angles :=
  suffix (-12703) (-27851) (-14589) (-7061) (-11147) (-10503) /\
  (forall f g i j k h, -32768 <= f <= 32767 -> suffix f g i j k h ->
    -16384 <= h < 0 -> -13850 <= h /\ f = -23206-h) /\
  ~ passes (-20277) (-9173) /\ passes (-20277) (-9356).

Lemma angles_checked : angles.
Proof.
  split; [unfold suffix, turns, passes, bounce, turn, short; vm_compute; intuition discriminate|].
  split; [|unfold passes, short; vm_compute; intuition discriminate].
  intros f g i j k h F [[G A] [[_ B] [[_ C] [[_ D] [_ E]]]]] H.
  unfold bounce, turn in A,B,C,D,E.
  destruct (short_spec (-20277-(f - -20277))) as [_ [a M]].
  destruct (short_spec (11548-(g-11548))) as [_ [b N]].
  destruct (short_spec (-10825-(i - -10825))) as [_ [c P]].
  destruct (short_spec (23664-(j-23664))) as [_ [d Q]].
  destruct (short_spec (-10825-(k - -10825))) as [_ [e Rr]].
  assert (L : f+h = -23206+65536*(a-b+c-d+e-2)) by lia.
  assert (J : f = -23206-h) by lia.
  split; [|exact J]. unfold passes in G.
  rewrite (SecondTurn.small (-20277-f)) in G by lia. lia.
Qed.

Definition sectors d :=
  Shortcut1194.sector d (lower (word 3210739712)) 3414 682 /\
  Shortcut1194.sector d (lower (word 1056964608)) 4438 682.

Local Open Scope R_scope.

(** A raw projected hit on the 1037/1042 plane is no farther than
    50*sqrt(342^2+287^2) in the unnormalized equation. Allow 51*447.
    Include all push and rounding terms, including the initial hit, in
    u and v. The travel scale t can be arbitrary and nonnegative. *)
Definition from_inner d := forall h a b,
  (-14592 <= h <= -13984)%Z ->
  Shortcut1194.lookup d (Shortcut1194.incoming h) a b ->
  forall x z X Zp t u v,
    z <= -5272 -> 342*(x-1280) - 287*(z+5272) <= 51*447 ->
    1888 <= X -> -5820 <= Zp -> 0 <= t ->
    X = x - t*real32 a + u -> Zp = z - t*real32 b + v ->
    41 < v + 109/100*u.

Lemma inner_checked d : Shortcut1194.tables d -> from_inner d.
Proof.
  intros [_ [_ [_ [_ [_ [A B]]]]]] h a b H [J K] x z X Zp t u v W O P Q T M N.
  assert (I : (3616 <= Shortcut1194.index (Shortcut1194.incoming h) <= 3654)%Z)
    by (unfold Shortcut1194.index, Shortcut1194.incoming; split;
        [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ A J ltac:(lia))
    ltac:(vm_compute; reflexivity)) as L.
  pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ B K ltac:(lia))
    ltac:(vm_compute; reflexivity)) as Rb.
  change (-11272192 * /16777216 <= real32 a) in L.
  change (12320768 * /16777216 <= real32 b) in Rb.
  pose proof (Rmult_le_compat_l t _ _ T L).
  pose proof (Rmult_le_compat_l t _ _ T Rb). lra.
Qed.

(** For floor 1510 the three vertex sums X+Z are -3934, -4613
    and -4621. Allow two further units below the lowest sum.
    The start bounds and the absence of an intervening push are
    hypotheses. No action or course-wide invariant is assumed. *)
Definition direct d := forall h a b s p q,
  (-10912 <= h < 0)%Z -> Shortcut1194.lookup d h a b ->
  small_speed s -> 0 <= real32 s -> finite_position p -> finite_position q ->
  993 <= real32 p -> -4623 <= real32 p + real32 q -> real32 q <= -5300 ->
  let x := coord p (Float32.mul a s) in let z := coord q (Float32.mul b s) in
  Float32.cmp Clt (single_int 919) x = false ->
  Float32.cmp Clt (inner_distance x z) (single_int (-50)) = true.

Lemma direct_checked d : sectors d -> direct d.
Proof.
  intros [A B] h a b s p q H [J K] S W P Q U V Zs.
  cbv zeta. intro G.
  assert (I : (3414 <= Shortcut1194.index h <= 4095)%Z)
    by (unfold Shortcut1194.index; split;
        [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (Shortcut1194.use_sector _ _ _ _ _ _ A J ltac:(lia)) as X.
  pose proof (Shortcut1194.use_sector _ _ _ _ _ _ B K ltac:(lia)) as Zb.
  pose proof (Shortcut1194.low _ _ X ltac:(vm_compute; reflexivity)) as L.
  pose proof (Shortcut1194.low _ _ Zb ltac:(vm_compute; reflexivity)) as Rb.
  change (-14680064 * /16777216 <= real32 a) in L.
  change (8388608 * /16777216 <= real32 b) in Rb.
  unfold lower in X,Zb. apply andb_true_iff in X as [X _].
  apply andb_true_iff in Zb as [Zb _].
  apply T11Facing.unit in X as [Fa La]. apply T11Facing.unit in Zb as [Fb Lb].
  destruct (T11Facing.product _ _ Fa La S) as [Va Ea].
  destruct (T11Facing.product _ _ Fb Lb S) as [Vb Eb].
  destruct (coordinate _ _ P Va) as [Fx M].
  destruct (coordinate _ _ Q Vb) as [Fz N].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  pose proof (T11Facing.no_lt _ _ F9 Fx G) as Edge.
  destruct S as [_ S]. destruct Va as [_ Va]. destruct Vb as [_ Vb].
  pose proof (round13 (real32 a * real32 s) ltac:(nra)) as Ra.
  pose proof (round13 (real32 b * real32 s) ltac:(nra)) as Rz.
  pose proof (Rmult_le_compat_r _ _ _ W L).
  pose proof (Rmult_le_compat_r _ _ _ W Rb).
  unfold expected, rate, err in M,N.
  set (x:=coord p (Float32.mul a s)) in *.
  set (z:=coord q (Float32.mul b s)) in *.
  assert (Tx : 800 <= real32 x <= 919) by lra.
  assert (Tz : -5590 <= real32 z <= -5000) by lra.
  assert (C1 : real32 ix = 16079855 / 33554432) by reflexivity.
  assert (C2 : real32 iz = -14725302 / 16777216) by reflexivity.
  assert (C3 : real32 inner_origin = -11065856 / 2048) by reflexivity.
  destruct (T11Post.offset13 ix iz inner_origin x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite C1; lra) ltac:(rewrite C2; lra)
    ltac:(rewrite C1,C2,C3; lra)) as [Fd E].
  fold (inner_distance x z) in Fd,E. rewrite C1,C2,C3 in E.
  destruct (exact_int (-50) ltac:(lia)) as [R5 F5].
  apply (proj2 (lt_float _ _ Fd F5)). lra.
Qed.

(** Any ordinary five-turn continuation in the westward quadrant
    needs more than 310 even on the final movement. The starting
    position at 1189 is unrestricted. *)
Definition shallow d := forall f g i j k h a b s p,
  (-32768 <= f <= 32767)%Z -> suffix f g i j k h -> (-16384 <= h < 0)%Z ->
  Shortcut1194.lookup d h a b -> small_speed s -> 0 <= real32 s ->
  finite_position p -> 993 <= real32 p ->
  Float32.cmp Clt (single_int 919) (coord p (Float32.mul a s)) = false ->
  310 < real32 s.

Lemma shallow_checked d :
  Shortcut1194.sector d (lower (word 3212346880)) 3230 866 -> shallow d.
Proof.
  intros A f g i j k h a b s p F B H [J K] S W P U G.
  pose proof (proj1 (proj1 (proj2 angles_checked) _ _ _ _ _ _ F B H)) as T.
  assert (I : (3230 <= Shortcut1194.index h <= 4095)%Z)
    by (unfold Shortcut1194.index; split;
        [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (Shortcut1194.use_sector _ _ _ _ _ _ A J ltac:(lia)) as X.
  pose proof (Shortcut1194.low _ _ X ltac:(vm_compute; reflexivity)) as L.
  change (-16287232 * /16777216 <= real32 a) in L.
  unfold lower in X. apply andb_true_iff in X as [X _].
  apply T11Facing.unit in X as [Fa La].
  destruct (T11Facing.product _ _ Fa La S) as [Va Ea].
  destruct (coordinate _ _ P Va) as [Fx [M _]].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  pose proof (T11Facing.no_lt _ _ F9 Fx G) as Edge.
  apply Rnot_le_lt. intro D.
  pose proof (round13 (real32 a * real32 s) ltac:(nra)).
  pose proof (Rmult_le_compat_r _ _ _ W L).
  unfold expected, rate, err in M. lra.
Qed.

Definition boundary :=
  geometry EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  geometry EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  angles /\ from_inner T11Facing.jp /\ from_inner T11Facing.us /\
  direct T11Facing.jp /\ direct T11Facing.us /\
  shallow T11Facing.jp /\ shallow T11Facing.us.

Theorem checked : boundary.
Proof.
  split; [unfold geometry; vm_compute; intuition reflexivity|].
  split; [unfold geometry; vm_compute; intuition reflexivity|].
  split; [exact angles_checked|].
  split; [exact (inner_checked _ Shortcut1194.jp_table)|].
  split; [exact (inner_checked _ Shortcut1194.us_table)|].
  split; [apply direct_checked; split; vm_compute; reflexivity|].
  split; [apply direct_checked; split; vm_compute; reflexivity|].
  split; apply shallow_checked; vm_compute; reflexivity.
Qed.
End LipTurns.

Theorem lip_turns_checked : LipTurns.boundary.
Proof. exact LipTurns.checked. Qed.
