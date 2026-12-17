(** The last five turns of the lip route and a possible later entry.
    The direction proof uses ordinary sign-changing reflections. The
    one-quarter result checks the actual rounded wall distances, without
    requiring an arrival at the recorded position. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  EarlyGround FrontData SlideSpeed T11Ground T11Pair T11Post T11Facing EastTurn
  SecondTurn Shortcut1194 InsideRail.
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

(** The bend before 1184. The normals and the table index operation
    belong to the same JP/US data as the preceding tests. *)
Definition bend_geometry data table :=
  map (yaw data table)
    [1201;1022;1026;1027;1031;1184;1196;1185;1186;1187;1188;1041;1045;1189;1190;1191;1192;
     1135;1007;1204;1015;1008;1205;1014;1009;1195;1202] =
  map (@Some Z)
    [13925;-24858;-24858;-30222;-30222;2963;2963;-16058;-16058;
     -14177;-14177;18756;18756;-10825;-10825;-6135;-6135;
     7757;-20277;14002;-18776;-24245;9784;-20277;-24245;9784;13925].

(** Any number of successful sign-changing turns from a reset.
    A different yaw assignment during this interval is outside the claim. *)
Inductive reset_turns : Z -> Prop :=
| zero : reset_turns 0
| reflect : forall n a b, reset_turns a -> turns n a b -> reset_turns b.

Lemma even_after f : reset_turns f -> exists j, f = 2*j.
Proof.
  intros H. induction H as [|n a b H [j J] [G B]].
  - exists 0. reflexivity.
  - unfold bounce, turn in B.
    destruct (short_spec (n-(a-n))) as [_ [q Q]].
    exists (n-j+32768*q). lia.
Qed.

Lemma same_bin a b :
  Shortcut1194.index a = Shortcut1194.index b ->
  16*Shortcut1194.index b-65536 <= a <= 16*Shortcut1194.index b-65521.
Proof.
  intro H. unfold Shortcut1194.index in *.
  pose proof (Z.div_mod (65536+a) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (65536+a) 16 ltac:(lia)). lia.
Qed.

Definition bend_bins :=
  (forall k h, turns (-10825) k h ->
    Shortcut1194.index k = Shortcut1194.index (-7617) ->
    Shortcut1194.index h = Shortcut1194.index (-14033) ->
    k = -7617 /\ h = -14033 /\ ~ reset_turns k) /\
  turns 13925 9448 18402 /\ turns (-24858) 18402 (-2582) /\
  turns 2963 (-2582) 8508 /\
  turns 18756 (-20422) (-7602) /\ turns (-10825) (-7602) (-14048).

Lemma bins_checked : bend_bins.
Proof.
  split; [|unfold turns, passes, bounce, turn, short; vm_compute; intuition discriminate].
  intros k h [_ B] A C.
  pose proof (same_bin _ _ A) as X. pose proof (same_bin _ _ C) as Y.
  change (-7632 <= k <= -7617) in X. change (-14048 <= h <= -14033) in Y.
  unfold bounce, turn in B. rewrite (SecondTurn.small _) in B by lia.
  repeat split; try lia. intros P. destruct (even_after _ P). lia.
Qed.

(** The guard checks the incoming difference. Reflection negates it
    modulo 65536, so an outgoing glancing direction is also excluded. *)
Lemma outgoing n a b : turns n a b ->
  ~ (10922 <= Z.abs (n-b) <= 21845).
Proof.
  intros [G B] A. unfold passes in G. apply G.
  unfold bounce, turn in B.
  destruct (short_spec (n-(a-n))) as [_ [i I]].
  destruct (short_spec (n-a)) as [D [j J]].
  assert (F : short (n-a) + (n-b) = 65536*(j-i)) by lia.
  lia.
Qed.

Definition bend_skip :=
  forall a c g k h n, (n = -16058 \/ n = -14177) ->
    turns (-24858) a c -> turns n c g -> turns 18756 g k ->
    turns (-10825) k h -> -18967 <= h <= -11806 -> False.

Lemma skip_checked : bend_skip.
Proof.
  intros a c g k h n N A [_ B] [_ C] [_ D] H.
  apply (outgoing _ _ _ A).
  unfold bounce, turn in B,C,D.
  destruct (short_spec (-10825-(k - -10825))) as [_ [i I]].
  destruct (short_spec (18756-(g-18756))) as [_ [j J]].
  destruct (short_spec (n-(c-n))) as [_ [l L]].
  destruct A as [_ E]. unfold bounce, turn in E.
  destruct (short_spec (-24858-(a - -24858))) as [W _].
  assert (F : c+h = 2*n-37512-21650+65536*(i-j+l)) by lia.
  destruct N; lia.
Qed.

Definition bend_shortcut :=
  forall a g k h, turns (-6135) a g -> turns 18756 g k ->
    turns (-10825) k h -> -18967 <= h <= -11806 -> False.

Lemma shortcut_checked : bend_shortcut.
Proof.
  intros a g k h A [_ B] [_ C] H.
  apply (outgoing _ _ _ A). destruct A as [_ E].
  unfold bounce, turn in B,C,E.
  destruct (short_spec (-10825-(k - -10825))) as [_ [i I]].
  destruct (short_spec (18756-(g-18756))) as [_ [j J]].
  destruct (short_spec (-6135-(a - -6135))) as [G _].
  assert (F : g-h = 37512+21650+65536*(j-i)) by lia. lia.
Qed.

(** Controller turn 146, the alternative approach through 1014 and
    the glancing 1041 contact after the supplied direction on 1201. *)
Definition bend_146 :=
  turns 7757 0 15514 /\ turns (-20277) 15514 9468 /\
  turns 14002 9468 18536 /\ turns (-18776) 18536 9448 /\
  turns 9784 1876 17692 /\ turns (-20277) 17692 7290 /\
  turns 13925 7290 20560 /\ turns (-6135) 20560 32706 /\
  ~ passes 18756 32706 /\
  (forall a, -32768 <= a <= 32767 -> turns 13925 a 20560 -> a = 7290).

Lemma route_checked : bend_146.
Proof.
  unfold bend_146. do 9 (split; [unfold turns, passes, bounce, turn, short;
    vm_compute; intuition discriminate|]).
  intros a H [_ B]. unfold bounce, turn in B.
  destruct (short_spec (13925-(a-13925))) as [_ [i I]]. lia.
Qed.

(** Can one extra ordinary turn bring the 1191 departure back to
    the two tested outgoing bins via a real turn on 1041? Retain
    every wall in the six generated groups, regardless of location. *)
Definition all_faces d := flat_map (InsideRail.at_index d) InsideRail.all_offsets.
Definition all_walls d := filter InsideRail.wall (all_faces d).
Definition away table t :=
  match surface_yaw table t with
  | Some n => negb ((5900 <=? n mod 32768) && (n mod 32768 <=? 7000))
  | None => false
  end.
Definition survey d table :=
  headers d && Nat.eqb (length (all_faces d)) 1126 &&
  Nat.eqb (length (all_walls d)) 606 && forallb (away table) (all_walls d).

Lemma extra_angle f n q r :
  32256 <= f <= 34304 -> turns n (short f) q -> turns 18756 q r ->
  -7632 <= r <= -7601 -> 5900 <= n mod 32768 <= 7000.
Proof.
  intros F [_ H] [_ K] R.
  unfold bounce, turn in H,K.
  destruct (short_spec f) as [_ [i I]].
  destruct (short_spec (n-(short f-n))) as [_ [j J]].
  destruct (short_spec (18756-(q-18756))) as [_ [k L]].
  pose proof (Z.div_mod n 32768 ltac:(lia)).
  pose proof (Z.mod_pos_bound n 32768 ltac:(lia)).
  assert (A : 2*(n mod 32768) = 37512 + f - r +
    65536*(k+i-j-n/32768)) by lia.
  lia.
Qed.

Definition one_extra d table :=
  survey d table = true /\
  forall t, In t (all_walls d) ->
    exists n, surface_yaw table t = Some n /\
    forall f q r, 32256 <= f <= 34304 -> turns n (short f) q ->
      turns 18756 q r -> ~ (-7632 <= r <= -7601).

Lemma extra_checked d table : survey d table = true -> one_extra d table.
Proof.
  intro H. split; [exact H|].
  unfold survey in H. apply andb_true_iff in H as [_ A].
  intros t T. apply (proj1 (forallb_forall _ _) A) in T.
  unfold away in T.
  destruct (surface_yaw table t) as [n|] eqn:E; [|discriminate].
  exists n. split; [reflexivity|].
  intros f q r F X Y R. apply negb_true_iff in T.
  apply andb_false_iff in T.
  pose proof (extra_angle _ _ _ _ F X Y R).
  destruct T as [T|T]; apply Z.leb_gt in T; lia.
Qed.

Definition sectors d :=
  Shortcut1194.sector d (lower (word 3210739712)) 3414 682 /\
  Shortcut1194.sector d (lower (word 1056964608)) 4438 682.

Local Open Scope R_scope.

(** 1205/1195, then 1014, then 1201/1202. Work back from the
    prepared 1201 headings before asking whether 1008/1009 can
    supply enough sideways travel. All headings are signed. *)
Definition approach1205 :=
  forall h j k r, (-32768 <= h <= 32767)%Z ->
    turns 9784 h j -> turns (-20277) j k -> turns 13925 k r ->
    (20452 <= r <= 20560)%Z ->
    h = (22436-r)%Z /\ (1876 <= h <= 1984)%Z /\
    forall i, (-32768 <= i <= 32767)%Z -> turns (-24245) i h ->
      i = (17046-h)%Z.

Lemma approach_checked : approach1205.
Proof.
  intros h j k r H [_ J] [_ K] [_ Rr] B.
  unfold bounce, turn in J,K,Rr.
  destruct (short_spec (9784-(h-9784))) as [_ [a A]].
  destruct (short_spec (-20277-(j- -20277))) as [_ [b D]].
  destruct (short_spec (13925-(k-13925))) as [_ [c C]].
  assert (F : (h+r = 22436+65536*(a-b+c+1))%Z) by lia.
  assert (E : (h = 22436-r)%Z) by lia.
  split; [exact E|]. split; [lia|].
  intros i I [_ U]. unfold bounce, turn in U.
  destruct (short_spec (-24245-(i- -24245))) as [_ [m M]]. lia.
Qed.

Definition tables1205 d :=
  Shortcut1194.sector d (Shortcut1194.upper (word 1044643840)) 117 8 /\
  Shortcut1194.sector d (lower (word 1065025536)) 1141 8.

(** A box around the two radius-50 offset segments. The box bounds
    are assumptions. The signed residuals u,v include all additional
    displacement, including intervening contacts and rounding. *)
Definition reach1205 (d:list init_data) := forall h a b (x z X Zp t u v:R),
  (1876 <= h <= 1984)%Z ->
  nth_error d (Z.to_nat (h/16)) = Some (Init_float32 a) ->
  nth_error d (Z.to_nat (1024+h/16)) = Some (Init_float32 b) ->
  -1454 <= x -> z <= -3419 -> X <= -1672 -> -4417 <= Zp ->
  0 <= t -> X = x - t*real32 a + u -> Zp = z - t*real32 b + v ->
  23 < 25/128*v-u.

Lemma reach_checked d : tables1205 d -> reach1205 d.
Proof.
  intros [U L] h a b x z X Zp t u v H A B I J K M T P Q.
  assert (G : (117 <= h/16 <= 124)%Z) by (split;
      [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (Shortcut1194.high _ _ (Shortcut1194.use_sector _ _ _ _ _ _ U A ltac:(lia))
      ltac:(vm_compute; reflexivity)) as F.
  pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ L B ltac:(lia))
      ltac:(vm_compute; reflexivity)) as W.
  change (real32 a <= 12845056 * /67108864) in F.
  change (16449536 * /16777216 <= real32 b) in W.
  pose proof (Rmult_le_compat_l _ _ _ T F).
  pose proof (Rmult_le_compat_l _ _ _ T W). lra.
Qed.

(** Final Z component for a negative-speed departure from 1041:
    either a true reflection of a positive approach, or an unchanged
    negative heading on the last update. Include pushes and rounding
    across all four updates in the signed residual e. *)
Definition last_tables d :=
  Shortcut1194.sector d (Shortcut1194.upper (word 3200253952)) 3843 3 /\
  Shortcut1194.sector d (lower (word 1052770304)) 4643 2.

Definition four_updates d := forall k a b (t prev dz e:R),
  (-7632 <= k <= -7601)%Z ->
  ((exists q, (-32768 <= q <= 32767)%Z /\ turns 18756 q k /\
      Shortcut1194.lookup d q a b /\ dz = prev + t*real32 b + e) \/
   (Shortcut1194.lookup d k a b /\ dz = prev - t*real32 b + e)) ->
  0 <= t -> prev <= 9534/10 -> 1248 <= dz ->
  2946/10 + 3/8*t <= e.

Lemma four_checked d : last_tables d -> four_updates d.
Proof.
  intros [U L] k a b t prev dz e K P T M D.
  destruct P as [[q [Q [[_ B] [[_ F] G]]]]|[[_ F] G]].
  - unfold bounce, turn in B.
    destruct (short_spec (18756-(q-18756))) as [_ [i I]].
    assert (Y : (-20423 <= q <= -20392)%Z) by lia.
    assert (A : (2819 <= Shortcut1194.index q <= 2821)%Z)
      by (unfold Shortcut1194.index; split;
        [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
    pose proof (Shortcut1194.high _ _ (Shortcut1194.use_sector _ _ _ _ _ _ U F ltac:(lia))
      ltac:(vm_compute; reflexivity)) as H.
    change (real32 b <= -12582912 * /33554432) in H.
    pose proof (Rmult_le_compat_l _ _ _ T H). lra.
  - assert (A : (3619 <= Shortcut1194.index k <= 3620)%Z)
      by (unfold Shortcut1194.index; split;
        [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
    pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ L F ltac:(lia))
      ltac:(vm_compute; reflexivity)) as H.
    change (12582912 * /33554432 <= real32 b) in H.
    pose proof (Rmult_le_compat_l _ _ _ T H). lra.
Qed.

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
  bend_geometry EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  bend_geometry EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  one_extra InsideRail.jp (gvar_init jp_math_util.v_gArctanTable) /\
  one_extra InsideRail.us (gvar_init us_math_util.v_gArctanTable) /\
  bend_bins /\ bend_skip /\ bend_shortcut /\ bend_146 /\
  approach1205 /\ reach1205 T11Facing.jp /\ reach1205 T11Facing.us /\
  four_updates T11Facing.jp /\ four_updates T11Facing.us /\
  angles /\ from_inner T11Facing.jp /\ from_inner T11Facing.us /\
  direct T11Facing.jp /\ direct T11Facing.us /\
  shallow T11Facing.jp /\ shallow T11Facing.us.

Theorem checked : boundary.
Proof.
  split; [unfold geometry; vm_compute; intuition reflexivity|].
  split; [unfold geometry; vm_compute; intuition reflexivity|].
  split; [unfold bend_geometry; vm_compute; reflexivity|].
  split; [unfold bend_geometry; vm_compute; reflexivity|].
  split; [apply extra_checked; vm_compute; reflexivity|].
  split; [apply extra_checked; vm_compute; reflexivity|].
  split; [exact bins_checked|]. split; [exact skip_checked|].
  split; [exact shortcut_checked|]. split; [exact route_checked|].
  split; [exact approach_checked|].
  split; [apply reach_checked; split; vm_compute; reflexivity|].
  split; [apply reach_checked; split; vm_compute; reflexivity|].
  split; [apply four_checked; split; vm_compute; reflexivity|].
  split; [apply four_checked; split; vm_compute; reflexivity|].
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
