(** Necessary speed and facing conditions for the PSS return.
    The speed estimates count the first crossing movement. They require
    controlled excess, not a claim that all actions obey a speed cap.
    Reflections use the previously checked ordinary ground-turn rule.
    Touching a triangle alone does not imply a turn. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh InsideRail EarlyGround Transport1042
  EastTurn SecondTurn LipTurns.
Import ListNotations PSSMesh Transport1042 EastTurn SecondTurn.
Module WallOrders.
Local Open Scope R_scope.

(** Prefix of the nine-cut road. End anywhere after the fifth cut. *)
Definition first_five d mx x z distance :=
  exists x1 x2 x3 z4 z5,
    at_cut d (slice 0) x1 /\ at_cut d (slice 1) x2 /\
    at_cut d (slice 2) x3 /\ at_cut d (slice 3) z4 /\ at_cut d (slice 4) z5 /\
    chord (x1-mx) (-1778-4067) + chord (x2-x1) (-2610- -1778) +
    chord (x3-x2) (-3173- -2610) + chord (-5267-x3) (z4- -3173) +
    chord (-4716- -5267) (z5-z4) + chord (x- -4716) (z-z5) <= distance.

Lemma prefix_bound d mx x z distance :
  data d = true -> first_five d mx x z distance ->
  828365388 + 99270*(x+4716) + 11990*(z+3712) <= 100000*distance.
Proof.
  intros H (x1&x2&x3&z4&z5&G1&G2&G3&G4&G5&L).
  unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 0) _ T ltac:(cbn [slice cuts nth In]; tauto) G1) as K1.
  change (1 * (x1 - (-5740)) <= 0) in K1.
  pose proof (gate_bound d (slice 1) _ T ltac:(cbn [slice cuts nth In]; tauto) G2) as K2.
  change (1 * (x2 - (-5716)) <= 0) in K2.
  pose proof (gate_bound d (slice 2) _ T ltac:(cbn [slice cuts nth In]; tauto) G3) as K3.
  change (1 * (x3 - (-5548)) <= 0) in K3.
  pose proof (gate_bound d (slice 3) _ T ltac:(cbn [slice cuts nth In]; tauto) G4) as K4.
  change (1 * (z4 - (-3493)) <= 0) in K4.
  pose proof (gate_bound d (slice 4) _ T ltac:(cbn [slice cuts nth In]; tauto) G5) as K5.
  change (1 * (z5 - (-3712)) <= 0) in K5.
  pose proof (project (x1-mx) (-1778-4067) 0 (-100000) ltac:(lra)).
  pose proof (project (x2-x1) (-2610- -1778) 2883 (-99958) ltac:(lra)).
  pose proof (project (x3-x2) (-3173- -2610) 28594 (-95824) ltac:(lra)).
  pose proof (project (-5267-x3) (z4- -3173) 65983 (-75141) ltac:(lra)).
  pose proof (project (-4716- -5267) (z5-z4) 92928 (-36935) ltac:(lra)).
  pose proof (project (x- -4716) (z-z5) 99270 11990 ltac:(lra)).
  lra.
Qed.

(** An exact set of conditional implications at the new 997 exit. *)
Definition exit997 d := forall mx x z v s l e,
  first_five d mx x z l -> steps v s l e ->
  -1636 <= x -> -3340 <= z ->
  1138577/100 < l /\
  (v <= 376784/1000 -> e <= 170 -> s <= 345784/1000) /\
  (v <= 359838/1000 -> 339776/1000 <= s -> 4039 < e) /\
  (e <= 0 -> 339776/1000 <= s -> 371305/1000 < v).

Lemma exit_checked d : data d = true -> exit997 d.
Proof.
  intros D mx x z v s l e A B X Zs.
  pose proof (prefix_bound _ _ _ _ _ D A).
  split; [lra|]. split.
  - intros V E. apply Rnot_lt_le. intro S.
    pose proof (at_most _ _ _ _ 30 _ B V ltac:(lra) ltac:(lra)). lra.
  - split.
    + intros V S. pose proof (at_most _ _ _ _ 20 _ B V ltac:(lra) ltac:(lra)). lra.
    + intros E S. apply Rnot_le_lt. intro V.
      pose proof (at_most _ _ _ _ 31 _ B V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Compute a certified upper bound for each travel estimate. Distances
    d are in hundred-thousandths and c is the crossing magnitude cap.
    k movements cannot cover d with at most 200 units of total excess.
    The fallback k = 0 only uses the nonincreasing speed property. *)
Local Open Scope Z_scope.
Fixpoint cost (fuel:nat) (c d:Z) : Z :=
  match fuel with
  | O => 0
  | S n => let k := Z.of_nat (S n) in
    if (k <=? c) && (100000*200 + 50000*k*(2*c-k+1) <? d)
    then k else cost n c d
  end.
Definition cap c d := c - cost 64 c d.

Local Open Scope R_scope.
Lemma cap_bound c d v s l e :
  steps v s l e -> v <= IZR c -> e <= 200 -> IZR d <= 100000*l ->
  s <= IZR (cap c d).
Proof.
  intros B V E L. unfold cap. generalize 64%nat.
  intro n. induction n as [|n IH].
  - change (s <= IZR (c-0)). rewrite Z.sub_0_r.
    destruct (allowance _ _ _ _ B) as [j [J [S _]]].
    assert (0 <= IZR j) by (apply IZR_le; exact J). lra.
  - cbn [cost]. set (k := Z.of_nat (S n)).
    destruct ((k <=? c)%Z && (100000*200 + 50000*k*(2*c-k+1) <? d)%Z) eqn:H;
      [|exact IH].
    apply andb_true_iff in H as [A F]. apply Z.leb_le in A. apply Z.ltb_lt in F.
    apply IZR_lt in F. apply IZR_le in A.
    repeat (rewrite plus_IZR in F || rewrite mult_IZR in F || rewrite minus_IZR in F).
    rewrite minus_IZR. apply Rnot_lt_le. intro T.
    assert (N : IZR (k-1) = IZR k - 1) by (rewrite minus_IZR; reflexivity).
    pose proof (at_most _ _ _ _ (k-1)%Z _ B V ltac:(lra) ltac:(lra)).
    rewrite N in H. lra.
Qed.

Local Open Scope Z_scope.
(** Explicit endpoint hypothesis. Not every pushed point must remain
    in this box, e.g. if several walls displace Mario on the same step. *)
Definition box (t:triangle) :=
  let '((x,_,z),(a,_,b),(p,_,q)) := t in
  (Z.min x (Z.min a p)-100, Z.min z (Z.min b q)-100, Z.max z (Z.max b q)+100).
Definition straight u w := 100000 * Z.max (u+5740) (4067-w).
Definition bend u v := 828365388 + 99270*(u+4716) + 11990*(v+3712).
Definition late u v := 1413200000 + 97609*(u-620) + 21735*(v+5702).

Local Open Scope R_scope.
Definition wall_caps d (t:triangle) :=
  let '(u,b,w) := box t in
  forall mx x z v s l e c, steps v s l e -> v <= IZR c -> e <= 200 ->
    IZR u <= x -> IZR b <= z -> z <= IZR w ->
    (mx <= -5740 -> chord (x-mx) (z-4067) <= l ->
       s <= IZR (cap c (straight u w))) /\
    (first_five d mx x z l -> s <= IZR (cap c (bend u b))) /\
    (on_road d mx x z l -> s <= IZR (cap c (late u b))).

Lemma caps_checked d t : data d = true -> wall_caps d t.
Proof.
  intro D. unfold wall_caps. destruct (box t) as [[u b] w].
  intros mx x z v s l e c B V E X Y Zs. split.
  - intros W L. apply (cap_bound _ _ _ _ _ _ B V E).
    unfold straight. destruct (Z.max_spec (u+5740) (4067-w)) as [[_ H]|[_ H]];
      rewrite H, mult_IZR.
    + pose proof (project (x-mx) (z-4067) 0 (-100000) ltac:(lra)).
      rewrite minus_IZR. lra.
    + pose proof (project (x-mx) (z-4067) 100000 0 ltac:(lra)).
      rewrite plus_IZR. lra.
  - split; intro A; apply (cap_bound _ _ _ _ _ _ B V E).
    + pose proof (prefix_bound _ _ _ _ _ D A).
      unfold bend. repeat (rewrite plus_IZR || rewrite mult_IZR). lra.
    + pose proof (length_bound _ _ _ _ _ D A).
      unfold late. repeat (rewrite plus_IZR || rewrite mult_IZR || rewrite minus_IZR). lra.
Qed.

Local Open Scope Z_scope.
(** Source labels start at 683 in the first group and 1661 in the
    camera group. The intervening and final groups have no walls.
    Compare the *whole ordered list* to the six-group mesh scan. *)
Definition labels := map (fun i => 683+Z.of_nat i) (seq 0 968) ++
                     map (fun i => 1661+Z.of_nat i) (seq 0 120).
Definition entry d i :=
  match face d i with
  | Some t => if InsideRail.wall t then [(i,t)] else []
  | None => [] end.
Definition walls d := flat_map (entry d) labels.
Definition census d table :=
  length (walls d) = 606%nat /\ map snd (walls d) = LipTurns.all_walls d /\
  forall i t, In (i,t) (walls d) ->
    wall_caps d t /\ exists n, surface_yaw table t = Some n.
Lemma census_checked d table :
  data d = true -> LipTurns.one_extra d table ->
  map snd (walls d) = LipTurns.all_walls d -> census d table.
Proof.
  intros D [S A] F. split.
  - rewrite <- (map_length snd), F.
    unfold LipTurns.survey in S. apply andb_true_iff in S as [S _].
    apply andb_true_iff in S as [_ C]. now apply Nat.eqb_eq.
  - split; [exact F|]. intros i t H.
    split; [exact (caps_checked d t D)|].
    assert (W : In t (LipTurns.all_walls d)).
    { rewrite <- F. exact (in_map snd _ (i,t) H). }
    destruct (A t W) as [n [N _]]. now exists n.
Qed.
Definition jp_atan := gvar_init jp_math_util.v_gArctanTable.
Definition us_atan := gvar_init us_math_util.v_gArctanTable.

(** Extract the actual values used by the proof, for offline inspection.
    Two sets of three columns use crossing magnitudes 360 and 377. *)
Definition report table (r:Z*triangle) :=
  let '(i,t) := r in let '(u,b,w) := box t in
  let c := fun v => (cap v (straight u w),cap v (bend u b),cap v (late u b)) in
  (i, surface_yaw table t, u, b, w, c 360, c 377).
Definition both := census InsideRail.jp jp_atan /\ census InsideRail.us us_atan /\
  walls InsideRail.jp = walls InsideRail.us /\ jp_atan = us_atan.
Lemma both_checked : both.
Proof.
  pose proof Transport1042.maps_checked as M. unfold maps in M.
  apply andb_true_iff in M as [U J].
  destruct lip_turns_checked as [_ [_ [_ [_ [A [B _]]]]]].
  split; [apply census_checked; [exact J|exact A|vm_compute; reflexivity]|].
  split; [apply census_checked; [exact U|exact B|vm_compute; reflexivity]|].
  split; vm_compute; reflexivity.
Qed.

(** A reusable replay of an ordered list of *turning* wall normals.
    The optional result is the signed facing. Speed flips once per turn.
    An intervening glancing push may displace Mario but cannot set yaw. *)
Definition accepted n h :=
  let a := Z.abs (short (n-h)) in (a <? 10922) || (21845 <? a).
Fixpoint forward ns h : option Z :=
  match ns with
  | [] => Some h
  | n::xs => if accepted n h then forward xs (bounce n h) else None
  end.
Inductive sequence : list Z -> Z -> Z -> Prop :=
| stop h : sequence [] h h
| more n xs a b c : turns n a b -> sequence xs b c -> sequence (n::xs) a c.

Lemma guard n h : accepted n h = true <-> passes n h.
Proof. unfold accepted, passes. rewrite orb_true_iff, !Z.ltb_lt. lia. Qed.
Lemma forward_checked ns h r : forward ns h = Some r <-> sequence ns h r.
Proof.
  split.
  - revert h. induction ns as [|n xs IH]; intros h A.
    + simpl in A. inversion A. constructor.
    + simpl in A. destruct (accepted n h) eqn:G; [|discriminate].
      eapply more; [split; [now apply guard|reflexivity]|now apply IH].
  - intro H. induction H as [|n xs a b c [G E] Q IH]; [reflexivity|].
    simpl. rewrite (proj2 (guard n a) G), E. exact IH.
Qed.

Definition normals d table :=
  map (yaw d table)
    [997;1001;1139;1140;1053;1054;1148;1149;1150;1208;1156;1207;
     1008;1009;1195;1205;1014;1201;1202;1199;1200;1191;1192;1037;1042;1189;1190;1135;1136;1129;1209] =
  map (@Some Z)
    [-27572;-27572;3307;3307;30854;30854;-2217;-2217;-5406;-5406;367;367;
     -24245;-24245;9784;9784;-20277;13925;13925;11548;11548;-6135;-6135;
     23664;23664;-10825;-10825;7757;7757;13468;-4605].

(** Eliminate the 1037/1042 bypass for a broad physical direction
    sector after 1189. Allow either sign by adding half a turn. *)
Definition bypass :=
  forall n i f g k r h, (n = 13925 \/ n = 11548) ->
    turns n i f -> turns (-6135) f g -> turns 23664 g k ->
    turns (-10825) k r -> -16337 <= h <= -7792 ->
    r <> h /\ r <> h+32768.

Lemma bypass_checked : bypass.
Proof.
  intros n i f g k r h N [G A] [_ B] [_ C] [_ D] H.
  unfold passes in G. unfold bounce, turn in A,B,C,D.
  destruct (short_spec (n-i)) as [F [p P]].
  destruct (short_spec (n-(i-n))) as [_ [a I]].
  destruct (short_spec (-6135-(f- -6135))) as [_ [b J]].
  destruct (short_spec (23664-(g-23664))) as [_ [c K]].
  destruct (short_spec (-10825-(k- -10825))) as [_ [d L]].
  assert (E : short (n-i) + n + r + 15712 = 65536*(p-a+b-c+d-1)) by lia.
  destruct N as [U|U]; subst n; split; intro Rr; apply G; lia.
Qed.

(** Back-propagate the range of early 1201 exits through the
    997 -> 1195/1205 -> 1014 -> 1201 turns. *)
Definition feed :=
  forall f h j k r, -32768 <= f <= 32767 ->
    turns (-27572) f h -> turns 9784 h j -> turns (-20277) j k ->
    turns 13925 k r -> 20452 <= r <= 20560 ->
    f = r - 12044 /\ 8408 <= f <= 8516 /\
    (forall i, ~ turns (-5406) i f) /\
    (forall i a, turns 30854 i a -> ~ turns (-2217) a f) /\
    (forall i a, -32768 <= i <= 32767 -> turns 30854 i a ->
       turns 367 a f -> i = f-4562 /\ a = 734-f) /\
    (forall i, -32768 <= i <= 32767 -> turns 3307 i f -> i = 6614-f).

Lemma feed_checked : feed.
Proof.
  intros f h j k r F [_ B] J K Rr H.
  unfold bounce, turn in B.
  destruct (short_spec (-27572-(f- -27572))) as [U [a A]].
  destruct (LipTurns.approach_checked h j k r ltac:(lia) J K Rr H) as [T _].
  assert (E : f = r-12044) by lia.
  split; [exact E|]. split; [lia|]. split.
  - intros i Q. apply (LipTurns.outgoing _ _ _ Q). lia.
  - split.
    + intros i b [G I] [_ L]. unfold passes in G. apply G.
      unfold bounce, turn in I,L.
      destruct (short_spec (30854-(i-30854))) as [_ [p P]].
      destruct (short_spec (-2217-(b- -2217))) as [_ [q Q]].
      destruct (short_spec (30854-i)) as [D [m M]].
      assert (N : short (30854-i) + f = -35288 + 65536*(m-p+q)) by lia.
      lia.
    + split.
      * intros i b V [_ I] [_ L]. unfold bounce, turn in I,L.
        destruct (short_spec (30854-(i-30854))) as [D [p P]].
        destruct (short_spec (367-(b-367))) as [_ [q Q]]. lia.
      * intros i V [_ I]. unfold bounce, turn in I.
        destruct (short_spec (3307-(i-3307))) as [_ [p P]]. lia.
Qed.

(** Raw triangle boxes intersecting the local region. This test can
    include walls far from Mario's actual path and includes 1041/1045. *)
Definition near (t:triangle) :=
  let '((x,y,z),(a,b,c),(p,q,r)) := t in
  (0 <=? Z.max x (Z.max a p)) && (Z.min x (Z.min a p) <=? 3300) &&
  (-2750 <=? Z.max y (Z.max b q)) && (Z.min y (Z.min b q) <=? -1700) &&
  (-7500 <=? Z.max z (Z.max c r)) && (Z.min z (Z.min c r) <=? -4300).
Definition local_normals :=
  [-15794;-14002;-8991;-5070;-499;2507;18591;-29805;31471;26640;21965;
   16730;-30222;32158;27556;23664;18756;16984;2963;-16058;-14177;-10825;
   -6135;-1297;32768;-21859;21859;10909;0;-10909].
Definition span (base:Z) (size:nat) := map (fun i => base+Z.of_nat i) (seq 0 size).
Definition starts :=
  span 32706 45 ++ span (-32078) 65 ++ span (-32006) 11 ++ span (-31947) 16.
Definition local_walls d := filter near (LipTurns.all_walls d).
Definition nearby d table :=
  length (local_walls d) = 60%nat /\
  forall t, In t (local_walls d) ->
    exists n, surface_yaw table t = Some n /\ In n local_normals.
Definition verify_local d table :=
  Nat.eqb (length (local_walls d)) 60 &&
  forallb (fun t => match surface_yaw table t with
      | Some n => existsb (Z.eqb n) local_normals
      | None => false end) (local_walls d).
Lemma local_checked d table : verify_local d table = true -> nearby d table.
Proof.
  unfold verify_local. rewrite andb_true_iff, Nat.eqb_eq.
  intros [H A]. split; [exact H|]. intros t T.
  apply (proj1 (forallb_forall _ _) A) in T.
  destruct (surface_yaw table t) as [n|] eqn:N; [|discriminate].
  apply existsb_exists in T as [k [K B]]. apply Z.eqb_eq in B. subst k.
  exists n. auto.
Qed.

(** Begin at negative speed, so one intermediate turn gives
    negative speed at the exit. Compare that heading after a half-turn.
    Treat signed facing and sign separately from the table discretization. *)
Definition check h ns delta :=
  match forward ns h with
  | None => true
  | Some r => (r-delta <? -14592) || (-13984 <? r-delta)
  end.
Definition outside h ns delta :=
  forall r, sequence ns h r -> ~ (-14592 <= r-delta <= -13984).
Lemma check_ok h ns delta : check h ns delta = true -> outside h ns delta.
Proof.
  unfold check,outside. intros H r S. apply forward_checked in S.
  rewrite S, orb_true_iff, !Z.ltb_lt in H. lia.
Qed.
Definition local_orders :=
  forall h, In h starts ->
    outside h [-10825] 0 /\
    forall n, In n local_normals ->
      outside h [n;-10825] 32768 /\
      forall m, In m local_normals -> outside h [n;m;-10825] 0.
Lemma orders_checked : local_orders.
Proof.
  assert (C : forallb (fun h => check h [-10825] 0 &&
    forallb (fun n => check h [n;-10825] 32768 &&
      forallb (fun m => check h [n;m;-10825] 0) local_normals)
      local_normals) starts = true) by (vm_compute; reflexivity).
  intros h H. apply (proj1 (forallb_forall _ _) C) in H.
  apply andb_true_iff in H as [A B]. split; [now apply check_ok|].
  intros n N. apply (proj1 (forallb_forall _ _) B) in N.
  apply andb_true_iff in N as [D E]. split; [now apply check_ok|].
  intros m M. apply (proj1 (forallb_forall _ _) E) in M. now apply check_ok.
Qed.

(** The new departure via the 1009 side no longer calls for +1920.
    Distinguish a preceding 1135/1136 from a 1139/1140 turn. *)
Definition via1009 :=
  forall i h j k r, -32768 <= i <= 32767 ->
    turns (-24245) i h -> turns 9784 h j -> turns (-20277) j k ->
    turns 13925 k r -> 19744 <= r <= 19808 ->
    i = r-5390 /\ h = 22436-r /\
    (forall a, ~ turns 3307 a i) /\
    (forall a, -32768 <= a <= 32767 -> turns 7757 a i -> a = 15514-i).
Lemma via_checked : via1009.
Proof.
  intros i h j k r I [_ A] [_ B] [_ C] [_ D] Rr.
  unfold bounce, turn in A,B,C,D.
  destruct (short_spec (-24245-(i- -24245))) as [F [a P]].
  destruct (short_spec (9784-(h-9784))) as [_ [b Q]].
  destruct (short_spec (-20277-(j- -20277))) as [_ [c U]].
  destruct (short_spec (13925-(k-13925))) as [_ [d V]].
  assert (E : h+r = 22436+65536*(b-c+d+1)) by lia.
  assert (J : h = 22436-r) by lia.
  assert (K : i = r-5390) by lia.
  split; [exact K|]. split; [exact J|]. split.
  - intros x M. apply (LipTurns.outgoing _ _ _ M). lia.
  - intros x X [_ Y]. unfold bounce, turn in Y.
    destruct (short_spec (7757-(x-7757))) as [_ [p W]]. lia.
Qed.

(** The same four choices of initial normal also exclude going
    directly from 1191/1192 to 1189/1190 at the working headings. *)
Definition direct_order :=
  forall n i f g r h, (n = 13925 \/ n = 11548) ->
    turns n i f -> turns (-6135) f g -> turns (-10825) g r ->
    -14592 <= h <= -13984 -> r <> h /\ r <> h+32768.
Lemma direct_checked : direct_order.
Proof.
  intros n i f g r h N [G A] [_ B] [_ C] H.
  unfold passes in G. unfold bounce, turn in A,B,C.
  destruct (short_spec (n-i)) as [F [p P]].
  destruct (short_spec (n-(i-n))) as [_ [a I]].
  destruct (short_spec (-6135-(f- -6135))) as [_ [b J]].
  destruct (short_spec (-10825-(g- -10825))) as [_ [c K]].
  assert (E : short (n-i) - r = 9380-n+65536*(p-a+b-c)) by lia.
  destruct N as [U|U]; subst n; split; intro Rr; apply G; lia.
Qed.

(** Compare the measured 1129 -> 1209 -> 1054 -> 1156 -> 997
    order against the 997 departure target. These are explicit
    endpoint boxes/slabs. No claim that all pushes stay in them. *)
Local Open Scope R_scope.
Definition walking_order := forall mx x1 z1 x2 z2 x3 z3 x4 z4 x5 z5 v s l e,
  z1 <= -2797 -> 964*(x1+6787) <= -277*(z1+2797) ->
  x2 <= -3325 -> 686*(z2+4339) <= 324*(x2+3325) ->
  x3 <= -2495 -> 624*(z3+3124) >= 116*(x3+2495) ->
  x4 <= -2174 -> z4 <= -3962 ->
  -1636 <= x5 -> -3340 <= z5 ->
  chord (x1-mx) (z1-4067) + chord (x2-x1) (z2-z1) +
  chord (x3-x2) (z3-z2) + chord (x4-x3) (z4-z3) + chord (x5-x4) (z5-z4) <= l ->
  steps v s l e -> v <= 376784/1000 ->
  1373076/100 < l /\ (339776/1000 <= s -> 115 < e).
Lemma walking_checked : walking_order.
Proof.
  intros mx x1 z1 x2 z2 x3 z3 x4 z4 x5 z5 v s l e A B C D E F G H I J L T V.
  pose proof (project (x1-mx) (z1-4067) 0 (-100000) ltac:(lra)).
  pose proof (project (x2-x1) (z2-z1) 91340 (-40705) ltac:(lra)).
  pose proof (project (x3-x2) (z3-z2) 26715 96365 ltac:(lra)).
  pose proof (project (x4-x3) (z4-z3) 59562 (-80326) ltac:(lra)).
  pose proof (project (x5-x4) (z5-z4) 59610 80290 ltac:(lra)).
  assert (W : 1373076/100 < l) by lra.
  split; [exact W|]. intro S.
  pose proof (at_most _ _ _ _ 37 _ T V ltac:(lra) ltac:(lra)). lra.
Qed.
Local Open Scope Z_scope.

(** The two corrections used by the new 5057 comparison. Include
    every static wall, with repetitions and no travel restrictions.
    Missing normals would add a zero candidate, never drop a wall. *)
Definition headings d table :=
  nodup Z.eq_dec (map (fun p =>
    match surface_yaw table (snd p) with Some n => n | None => 0 end)
    (walls d)).
Definition avoids a b (result:option Z) :=
  match result with
  | None => true
  | Some y => negb ((y =? a) || (y =? b))
  end.
Definition skip_two ns h a b :=
  forallb (fun n => avoids a b (forward [n] h) &&
    forallb (fun m => avoids a b (forward [n;m] h)) ns) ns.
Definition unavailable ns h a b :=
  forall n, In n ns ->
    (forall r, sequence [n] h r -> r <> a /\ r <> b) /\
    forall m, In m ns -> forall r, sequence [n;m] h r -> r <> a /\ r <> b.
Lemma avoided ns h r a b : avoids a b (forward ns h) = true ->
  sequence ns h r -> r <> a /\ r <> b.
Proof.
  intros H S. apply forward_checked in S.
  rewrite S in H. unfold avoids in H.
  now rewrite negb_true_iff, orb_false_iff, !Z.eqb_neq in H.
Qed.
Lemma skip_ok ns h a b : skip_two ns h a b = true -> unavailable ns h a b.
Proof.
  intros S n N. unfold skip_two in S. apply (proj1 (forallb_forall _ _) S) in N.
  apply andb_true_iff in N as [A B].
  split; [intro r; exact (avoided _ _ _ _ _ A)|].
  intros m M r. apply (proj1 (forallb_forall _ _) B) in M.
  exact (avoided _ _ _ _ _ M).
Qed.
Definition corrections d table :=
  let ns := headings d table in
  length ns = 150%nat /\
  (forall i t n, In (i,t) (walls d) -> surface_yaw table t = Some n -> In n ns) /\
  unavailable ns 0 1129 1130 /\
  unavailable ns (-32044) (-7408) (-7394) /\
  unavailable ns (-32045) (-7408) (-7394).
Definition checked_pairs ns :=
  Nat.eqb (length ns) 150 &&
  skip_two ns 0 1129 1130 &&
  skip_two ns (-32044) (-7408) (-7394) &&
  skip_two ns (-32045) (-7408) (-7394).
Lemma from_pairs d table :
  checked_pairs (headings d table) = true -> corrections d table.
Proof.
  unfold checked_pairs. rewrite !andb_true_iff, Nat.eqb_eq.
  intros [[[C A] B] D]. split; [exact C|]. split.
  - intros i t n I E. unfold headings. apply nodup_In.
    apply in_map_iff. exists (i,t). cbn [snd]. rewrite E. auto.
  - exact (conj (skip_ok _ _ _ _ A)
          (conj (skip_ok _ _ _ _ B) (skip_ok _ _ _ _ D))).
Qed.
Lemma corrections_checked : corrections InsideRail.jp jp_atan /\
                            corrections InsideRail.us us_atan.
Proof.
  assert (J : checked_pairs (headings InsideRail.jp jp_atan) = true)
    by (vm_compute; reflexivity).
  split; apply from_pairs; [exact J|].
  destruct both_checked as [_ [_ [W T]]].
  unfold headings. rewrite <- W, <- T. exact J.
Qed.

Definition examples :=
  forward [7757;-24245;9784;-20277;13925;-6135] 1130 = Some (-32044) /\
  forward [7757;-24245;9784;-20277;13925;-6135] 1129 = Some (-32045) /\
  forward [7757;-24245;9784;-20277;13925;-6135] 1140 = Some (-32034) /\
  forward [7757;-24245;9784;-20277;13925;-6135] 1141 = Some (-32033) /\
  forward [30854;367;-27572;9784;-20277;13925;-6135] 3910 = Some 32750 /\
  forward [-24245;9784;-20277;13925;-6135] 14394 = Some (-32054) /\
  forward [-10825] (-7408) = Some (-14242) /\
  forward [-6135;23664;-10825] (-1664) = Some (-14048).

Definition boundary :=
  both /\ normals InsideRail.jp jp_atan /\ normals InsideRail.us us_atan /\
  nearby InsideRail.jp jp_atan /\ nearby InsideRail.us us_atan /\
  (forall ns h r, forward ns h = Some r <-> sequence ns h r) /\
  corrections InsideRail.jp jp_atan /\ corrections InsideRail.us us_atan /\
  direct_order /\ walking_order /\ bypass /\ feed /\ via1009 /\ examples /\ local_orders /\
  exit997 InsideRail.jp /\ exit997 InsideRail.us.

Theorem checked : boundary.
Proof.
  split; [exact both_checked|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply local_checked; vm_compute; reflexivity|].
  split; [apply local_checked; vm_compute; reflexivity|].
  split; [exact forward_checked|].
  destruct corrections_checked as [C D]. split; [exact C|]. split; [exact D|].
  split; [exact direct_checked|].
  split; [exact walking_checked|]. split; [exact bypass_checked|].
  split; [exact feed_checked|]. split; [exact via_checked|].
  split; [vm_compute; intuition reflexivity|]. split; [exact orders_checked|].
  pose proof Transport1042.maps_checked as M. unfold maps in M.
  apply andb_true_iff in M as [U J].
  exact (conj (exit_checked _ J) (exit_checked _ U)).
Qed.
End WallOrders.

Theorem wall_orders_checked : WallOrders.boundary.
Proof. exact WallOrders.checked. Qed.

Local Set Printing Depth 20000.
Local Set Printing Width 150.
Redirect "proofs/WallOrders.table" Eval vm_compute in (map (WallOrders.report WallOrders.jp_atan) (WallOrders.walls InsideRail.jp)).
