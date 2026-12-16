(** A second turn on 1000/1002. Allow any ordinary third wall,
    then 1189/1190. These are conditions on turns, not an assertion
    that these contacts occur, that all hits turn or that no other
    action, push or trajectory is possible. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  EarlyGround SlideSpeed T11Ground T11Facing EastTurn.
Import ListNotations PSSMesh T11Ground EastTurn.
Module SecondTurn.
Local Open Scope Z_scope.

(** The positive test and the facing assignment are checked by EastTurn.
    Also locate the negative glancing interval in both ground routines. *)
Definition negative d s :=
  match s with
  | Ssequence
      (Sifthenelse (Ebinop Ole (Etempvar p _) (Eunop Oneg (Econst_int lo _) _) _)
        (Sset t (Ecast (Ebinop Oge (Etempvar q _) (Eunop Oneg (Econst_int hi _) _) _) _))
        (Sset u (Econst_int zero _)))
      (Sifthenelse (Etempvar v _) (Sreturn (Some (Econst_int k _))) Sskip) =>
      Pos.eqb p d && Pos.eqb q d && Pos.eqb t u && Pos.eqb u v &&
      Int.eq lo (Int.repr 10922) && Int.eq hi (Int.repr 21845) &&
      Int.eq zero Int.zero && Int.eq k Int.one
  | _ => false end.
Definition guards :=
  occurs (negative jp_mario_step._wallDYaw) (fn_body jp_mario_step.f_perform_ground_quarter_step) &&
  occurs (negative us_mario_step._wallDYaw) (fn_body us_mario_step.f_perform_ground_quarter_step).
Definition faces data table :=
  map (yaw data table) [1000;1002;1015;1019;1193;1194;
    1018;1010;1022;1026;1027;1031;1034;1038] =
  map (@Some Z) [-31561;-31561;-18776;-18776;-1297;-1297;
    -21643;-21643;-24858;-24858;-30222;-30222;27556;27556].

Definition short z := (z + 32768) mod 65536 - 32768.
Definition passes n a := ~ (10922 <= Z.abs (short (n-a)) <= 21845).
Definition bounce n a := short (turn n a).
Definition second h := bounce (-31561) (first h).
Definition start h := approach h /\ passes (-31561) (first h).
Definition third h n := bounce n (second h).
Definition finish h n := turn (-10825) (third h n) mod 65536.

Lemma short_spec z : -32768 <= short z <= 32767 /\ exists q, short z = z + 65536*q.
Proof.
  unfold short. pose proof (Z.mod_pos_bound (z+32768) 65536 ltac:(lia)).
  split; [lia|]. exists (-((z+32768)/65536)).
  pose proof (Z.div_mod (z+32768) 65536 ltac:(lia)). lia.
Qed.
Lemma small z : -32768 <= z <= 32767 -> short z = z.
Proof. intro Zs. unfold short. rewrite Z.mod_small by lia. lia. Qed.
Lemma second_range h : start h ->
  6614 <= first h <= 12129 /\ second h = 2414 - first h /\
  -9715 <= second h <= -4200.
Proof.
  intros [H G]. destruct (directions h H) as [_ [A _]].
  unfold passes in G.
  destruct (short_spec (-31561-first h)) as [I [k K]].
  assert (D : short (-31561-first h) = 33975-first h) by lia.
  rewrite D, Z.abs_eq in G by lia.
  unfold second, bounce, turn.
  destruct (short_spec (-31561-(first h - -31561))) as [J [m M]]. lia.
Qed.

(** A last upper-wall contact on 1015/1019 can only turn above the
    cutoff. A turn instead on 1193/1194 cannot turn next on 1189. *)
Lemma branches h : start h ->
  (passes (-18776) (second h) <-> 10269 <= first h) /\
  third h (-1297) = first h - 5008 /\
  ~ passes (-10825) (third h (-1297)).
Proof.
  intro H. destruct (second_range _ H) as [A [B C]].
  unfold third, bounce, turn, passes.
  rewrite (small (-18776-second h)) by lia.
  rewrite (small (-1297-(second h - -1297))) by lia.
  rewrite small by lia. rewrite !Z.abs_neq by lia. lia.
Qed.

(** 1018/1010 and then 1022/1026 are glancing over the entire
    second-heading interval. 1027/1031 has a different normal and a
    real angle window. Even there the next 1034/1038 contact glances.
    No assertion of contact, last-wall selection or continued grounding. *)
Definition bend h :=
  ~ passes (-21643) (second h) /\
  ~ passes (-24858) (second h) /\
  (passes (-30222) (second h) <-> first h <= 10790) /\
  (passes (-30222) (second h) ->
    third h (-30222) = first h + 2678 /\
    ~ passes 27556 (third h (-30222))).

Lemma bend_checked h : start h -> bend h.
Proof.
  intro H. destruct (second_range _ H) as [A [B C]].
  unfold bend, passes.
  rewrite (small (-21643-second h)), (small (-24858-second h)),
          (small (-30222-second h)) by lia.
  rewrite !Z.abs_neq by lia.
  split; [lia|]. split; [lia|]. split; [lia|]. intro T.
  assert (D : third h (-30222) = first h + 2678).
  { unfold third, bounce, turn.
    destruct (short_spec (-30222-(second h - -30222))) as [J [q Q]]. lia. }
  rewrite D. rewrite small by lia. rewrite Z.abs_eq by lia. lia.
Qed.

(** The replay heading after 1140 does fall inside that angle window.
    This witnesses the arithmetic hypotheses, not access to 1027. *)
Lemma skip_angle : start (-3885) /\ first (-3885) = 10499 /\
  passes (-30222) (second (-3885)) /\ third (-3885) (-30222) = 13177.
Proof.
  unfold start, approach, passes, third, second, first, bounce, turn, short.
  vm_compute; intuition discriminate.
Qed.

(** Whichever normal n is used, a turn changes the facing by at most
    21844 modulo 65536. At the second heading there is room on both
    sides without crossing the signed boundary. *)
Lemma one_more h n : start h -> passes n (second h) ->
  -31559 <= third h n <= 17644.
Proof.
  intros H G. destruct (second_range _ H) as [_ [_ B]].
  unfold passes in G. unfold third, bounce, turn.
  destruct (short_spec (n-second h)) as [I [k K]].
  destruct (short_spec (n-(second h-n))) as [J [m M]].
  remember (short (n-second h)) as d. remember (short (n-(second h-n))) as c.
  assert (L : c = second h + 2*d + 65536*(m-2*k)) by lia.
  generalize (m-2*k) L. clear K M k m L. intros q E.
  destruct (Z.abs_spec d); lia.
Qed.

Lemma bins h n : start h -> passes n (second h) -> passes (-10825) (third h n) ->
  (0 <= finish h n / 16 <= 6) \/ (1640 <= finish h n / 16 < 4096).
Proof.
  intros H G P. pose proof (one_more h n H G) as C.
  unfold passes in P. rewrite small in P by lia.
  unfold finish, turn. set (c := third h n) in *.
  destruct (Z_le_gt_dec c (-21650)).
  - rewrite Z.mod_small by lia. rewrite Z.abs_eq in P by lia.
    left. split; [apply Z.div_pos|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia.
  - replace (-10825 - (c - -10825)) with (43886 - c + (-1)*65536) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
    right. split; [apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound]; lia.
Qed.

Definition arcs (d:list init_data) :=
  (4096 <= length d)%nat /\
  forallb check (firstn 7 d) = true /\
  forallb check (firstn 2456 (skipn 1640 d)) = true.
Lemma arcs_jp : arcs T11Facing.jp.
Proof. split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.
Lemma arcs_us : arcs T11Facing.us.
Proof. split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.

Local Open Scope R_scope.
Definition exclusion d := forall h n,
  start h -> passes n (second h) -> passes (-10825) (third h n) ->
  exists a,
    nth_error d (Z.to_nat (finish h n / 16)) = Some (Init_float32 a) /\
    forall s p, finite32 s -> -496 <= real32 s <= 0 ->
      finite_position p -> 993 <= real32 p ->
      919 < real32 (coord p (Float32.mul a s)).
Lemma exclude d : arcs d -> exclusion d.
Proof.
  intros [Len [L U]] h n H G P. pose proof (bins _ _ H G P) as J.
  set (i := Z.to_nat (finish h n / 16)).
  assert (A : nth_error d i <> None) by (apply nth_error_Some; unfold i; lia).
  destruct (nth_error d i) as [e|] eqn:E; [|contradiction].
  assert (C : check e = true).
  { destruct J as [J|J].
    - apply forallb_forall with (x:=e) in L; [exact L|].
      apply (member d 0 7 i e); [unfold i; lia|exact E].
    - apply forallb_forall with (x:=e) in U; [exact U|].
      apply (member d 1640 2456 i e); [unfold i; lia|exact E]. }
  destruct e; try discriminate. eexists. split; [reflexivity|].
  intros s p. apply miss_entry. exact C.
Qed.

(** Distance left after 1193 or 1194. Count n complete movements
    before the launch and charge one further loss for the launch itself.
    Grant 309 per completed movement along Z, plus an aggregate allowance
    extra. No restriction on the intervening headings or wall identities. *)
Definition return_cost d := forall (n:Z) extra p q h a b s,
  (0 <= n)%Z -> In (Init_float32 a, Init_float32 b) (T11Facing.dirs d) ->
  finite_position p -> finite_position q -> small_speed s ->
  993 <= real32 p -> real32 q <= -5614 ->
  Rabs (real32 s) + IZR n + 1 <= 3089/10 ->
  real32 q <= -6693 + 309*IZR n + extra ->
  T11Facing.target false p q (Float32.mul a s) (Float32.mul b s) h ->
  (n <= 1)%Z /\ -5680 < real32 q /\ 704 < extra.

Lemma return_bound d : T11Facing.complete d = true -> T11Facing.cases d -> return_cost d.
Proof.
  intros D [[_ [_ [_ [_ [_ [_ [_ Min]]]]]]] _] n extra p q h a b s N I P Q S X Zs V T H.
  destruct (exact_int 993 ltac:(lia)) as [R9 _].
  destruct (exact_int (-5614) ltac:(lia)) as [R5 _].
  change (real32 (single_int 993) = 993) in R9.
  change (real32 (single_int (-5614)) = -5614) in R5.
  specialize (Min _ _ _ _ _ _ I P Q S ltac:(lra) ltac:(lra) H).
  assert (K : 3059/10 < real32 (word 1134099148)).
  { change (3059/10 < 10025676 * /32768). lra. }
  assert (J : (n <= 1)%Z).
  { destruct (Z_le_gt_dec n 1); [assumption|].
    assert (2 <= IZR n) by (apply IZR_le; lia). lra. }
  assert (B : 0 <= IZR n <= 1) by (split; apply IZR_le; lia).
  destruct (T11Facing.entry_data T11Facing.road_boxes _ _ _ D I (or_introl eq_refl))
    as [A [C _]].
  apply T11Facing.unit in A as [Fa U]. apply T11Facing.unit in C as [Fb W].
  destruct (T11Facing.product _ _ Fa U S) as [L La].
  destruct (T11Facing.product _ _ Fb W S) as [M Mb].
  pose proof (proj1 (T11Facing.needs_z _ _ _ _ _ _ P Q L M X Zs H)) as G.
  destruct (limits _ _ _ _ P Q L M X Zs G) as [[F _] [Y R]].
  assert (SV : -309 <= real32 s <= 309).
  { pose proof (Rle_abs (real32 s)). pose proof (Rle_abs (-real32 s)).
    rewrite Rabs_Ropp in *. lra. }
  destruct (exact_int (-309) ltac:(lia)) as [Rm _].
  destruct (exact_int 309 ltac:(lia)) as [Rp _].
  change (real32 (single_int (-309)) = -309) in Rm.
  change (real32 (single_int 309) = 309) in Rp.
  assert (VX : -309 <= real32 (Float32.mul a s)).
  { rewrite La, <- Rm. rewrite <- (rn_repr (single_int (-309))). apply rn_le.
    destruct (Rle_dec 0 (real32 s)); nra. }
  assert (VZ : real32 (Float32.mul b s) <= 309).
  { rewrite Mb, <- Rp. rewrite <- (rn_repr (single_int 309)). apply rn_le.
    destruct (Rle_dec 0 (real32 s)); nra. }
  unfold scalar_value in R. unfold expected, rate, err in F, Y.
  split; [exact J|]. split; lra.
Qed.

(** The inner rail bends at the common end of 1022/1026 and 1027/1031.
    The angle window alone overestimates access to its second segment.
    Use the table direction times any nonnegative distance t. Allow a
    net error (u,v), including pushes and rounding up to the query.
    No assumption that every route has the stated clearance or error. *)
Local Open Scope Z_scope.
Definition joint d :=
  face d 1022 = Some ((-365,-2742,-5453),(-365,-2640,-5453),(-78,-2542,-5725)) /\
  face d 1026 = Some ((-365,-2742,-5453),(-78,-2542,-5725),(-78,-2644,-5725)) /\
  face d 1027 = Some ((-78,-2644,-5725),(-78,-2542,-5725),(300,-2457,-5819)) /\
  face d 1031 = Some ((-78,-2644,-5725),(300,-2457,-5819),(300,-2559,-5819)).
Definition inbin h := (second h mod 65536) / 16.
Definition lower c e :=
  match e with
  | Init_float32 a => T11Facing.bounded a && negb (Float32.cmp Clt a c)
  | _ => false end.
Definition window d :=
  (4858 <= length d)%nat /\
  forallb (lower (word 3208183808)) (firstn 262 (skipn 3572 d)) = true /\
  forallb (lower (word 1060175872)) (firstn 262 (skipn 4596 d)) = true.
Lemma window_jp : joint EarlyGround.jp /\ window T11Facing.jp.
Proof. split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.
Lemma window_us : joint EarlyGround.us /\ window T11Facing.us.
Proof. split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; lia|]. split; vm_compute; reflexivity. Qed.

Local Open Scope R_scope.
Definition clearance d :=
  forall h, start h -> passes (-30222) (second h) ->
  exists a b,
    nth_error d (Z.to_nat (inbin h)) = Some (Init_float32 a) /\
    nth_error d (Z.to_nat (1024 + inbin h)) = Some (Init_float32 b) /\
    forall x z X Zp t u v,
    x <= -78 -> -272*(x+78) - 287*(z+5725) >= 19000 ->
    -78 <= X -> 0 <= t ->
    X = x - t*real32 a + u -> Zp = z - t*real32 b + v ->
    19*u + 20*v <= 260 ->
    20000 < -94*(X+78) - 378*(Zp+5725).
Lemma rail_bound d : window d -> clearance d.
Proof.
  intros [Len [A B]] h H P.
  destruct (second_range _ H) as [F [D R]].
  destruct (bend_checked _ H) as [_ [_ [G _]]]. apply G in P.
  assert (I : (3572 <= inbin h <= 3833)%Z).
  { unfold inbin.
    replace (second h mod 65536)%Z with (second h + 65536)%Z.
    - split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia.
    - rewrite <- (Z.mod_add (second h) 1 65536) by lia.
      rewrite Z.mod_small by lia. lia. }
  assert (J : nth_error d (Z.to_nat (inbin h)) <> None) by (apply nth_error_Some; lia).
  assert (K : nth_error d (Z.to_nat (1024 + inbin h)) <> None) by (apply nth_error_Some; lia).
  destruct (nth_error d (Z.to_nat (inbin h))) as [i|] eqn:E; [|contradiction].
  destruct (nth_error d (Z.to_nat (1024 + inbin h))) as [j|] eqn:Q; [|contradiction].
  apply forallb_forall with (x:=i) in A. 2: { eapply member; [|exact E]. lia. }
  apply forallb_forall with (x:=j) in B. 2: { eapply member; [|exact Q]. lia. }
  destruct i; try discriminate. destruct j; try discriminate.
  eexists; eexists; split; [reflexivity|]. split; [reflexivity|].
  unfold lower in A,B. rewrite andb_true_iff, negb_true_iff in A,B.
  destruct A as [U L]. destruct B as [V M].
  apply T11Facing.unit in U as [Fa _]. apply T11Facing.unit in V as [Fb _].
  apply T11Facing.no_lt in L; [|exact Fa|vm_compute; reflexivity].
  apply T11Facing.no_lt in M; [|exact Fb|vm_compute; reflexivity].
  assert (S : real32 (word 3208183808) = -185/256).
  { change (-12124160 * /16777216 = -185/256). lra. }
  assert (C : real32 (word 1060175872) = 177/256).
  { change (11599872 * /16777216 = 177/256). lra. }
  rewrite S in L. rewrite C in M.
  intros x z X Zp t u v W T Y N R1 R2 Err.
  assert (L1 := Rmult_le_compat_l t _ _ N L).
  assert (L2 := Rmult_le_compat_l t _ _ N M).
  lra.
Qed.

(** The yaw-zero rear departure and the later return via 1191.
    These are ordinary reflection calculations conditional on the
    selected walls. Additional contacts can change the calculation. *)
Local Open Scope Z_scope.
Definition planes data table :=
  map (yaw data table) [1135;1136;1008;1009;1200;1192;1191;1038;1034;1189;1190] =
  map (@Some Z) [7757;7757;-24245;-24245;11548;-6135;-6135;27556;27556;-10825;-10825].
Definition turns n a b := passes n a /\ bounce n a = b.
Definition return_angles :=
  turns 7757 0 15514 /\ turns (-24245) 15514 1532 /\
  turns 11548 1532 21564 /\ turns (-6135) 21564 31702 /\
  turns 27556 31702 23410 /\ turns (-10825) 23410 20476 /\
  turns 27556 28606 26506 /\ turns (-6135) 26506 26760.
Lemma angles_checked : return_angles.
Proof. unfold return_angles, turns, passes, bounce, turn, short.
  vm_compute; intuition discriminate. Qed.

(** Only the westward coordinate of a direct grade-1510 quarter.
    Even equality at 919 says nothing about Z or collision resolution. *)
Local Open Scope R_scope.
Definition along (d:list init_data) h a :=
  nth_error d (Z.to_nat (h / 16)) = Some (Init_float32 a).
Definition fast := word 1064085957.
Definition steep := word 1057725035.
Definition cutoff := word 3282224777.
Definition return_bins d := along d 20476 fast /\ along d 26760 steep.
Definition west_test a b :=
  forall s p, small_speed s -> finite_position p -> 993 <= real32 p ->
    real32 b <= real32 s -> 919 < real32 (coord p (Float32.mul a s)).
Lemma test_bound a b :
  T11Facing.bounded a = true -> Float32.cmp Clt a (single_int 0) = false ->
  small_speed b ->
  Float32.cmp Clt (single_int 919)
      (coord (single_int 993) (Float32.mul a b)) = true ->
  west_test a b.
Proof.
  intros D N B C s p S P X L.
  apply T11Facing.unit in D as [Fa U].
  apply (T11Facing.above _ 0 ltac:(lia) Fa) in N.
  destruct (exact_int 993 ltac:(lia)) as [R9 F9].
  destruct (exact_int 919 ltac:(lia)) as [R1 F1].
  change (real32 (single_int 993) = 993) in R9.
  change (real32 (single_int 919) = 919) in R1.
  assert (P9 : finite_position (single_int 993)) by (split; [exact F9|lra]).
  destruct (T11Facing.product _ s Fa U S) as [[Fx _] M].
  destruct (T11Facing.product _ b Fa U B) as [[Fy _] W].
  apply (proj1 (lt_float _ _ F1 (proj1 (coord_value _ _ P9 Fy)))) in C.
  rewrite <- R1. eapply Rlt_le_trans; [exact C|].
  apply coord_order; try assumption; [lra|].
  rewrite W,M. apply rn_le, Rmult_le_compat_l; assumption.
Qed.
Definition return_limit :=
  small_speed cutoff /\
  coord (single_int 993) (Float32.mul fast cutoff) = single_int 919 /\
  (forall s p, small_speed s -> finite_position p -> 993 <= real32 p ->
    real32 cutoff < real32 s -> 919 < real32 (coord p (Float32.mul fast s))) /\
  (forall s p, small_speed s -> finite_position p -> 993 <= real32 p ->
    919 < real32 (coord p (Float32.mul steep s))).
Lemma return_checked : return_limit.
Proof.
  assert (S : small_speed cutoff) by (apply T11Facing.small; vm_compute; reflexivity).
  split; [exact S|]. split.
  { rewrite <- (Float32.of_to_bits (coord _ _)), <- (Float32.of_to_bits (single_int 919)).
    f_equal. }
  split.
  - set (b := PSSGround.following cutoff).
    assert (B : small_speed b) by (apply T11Facing.small; vm_compute; reflexivity).
    assert (T : west_test fast b) by (apply test_bound; [| |exact B|]; vm_compute; reflexivity).
    intros s p V P X H. apply (T _ _ V P X).
    exact (PSSGround.successor _ _ (proj1 S) (proj1 B) H).
  - assert (T : west_test steep (single_int (-512))).
    { apply test_bound; [| |apply T11Facing.small|]; vm_compute; reflexivity. }
    intros s p V P X. apply (T _ _ V P X).
    rewrite (proj1 (exact_int (-512) ltac:(lia))). exact (proj1 (proj2 V)).
Qed.

(** A different last reflection, including the observed exit on 1191.
    Bound the magnitude of the two actual probe components together.
    Grant a nonnegative distance along this direction and net corrections
    (u,v) from the departure to the probe start, including all pushes. *)
Definition last_leg :=
  forall p q vx vz, finite_position p -> finite_position q ->
  small_speed vx -> small_speed vz ->
  993 <= real32 p -> real32 q <= -5614 ->
  real32 vx * real32 vx + real32 vz * real32 vz <= 323 * 323 ->
  gate p q vx vz = true ->
  real32 vx < -300 /\ real32 vz < 120 /\ -5640 < real32 q /\
  forall x z t u v, 0 <= t ->
    real32 p = x + t * real32 vx + u ->
    real32 q = z + t * real32 vz + v ->
    -5640 - z - 2/5*(x-993) < v + 2/5*u /\
    (x <= 1683 -> z <= -6206 -> 290 < v + 2/5*u).
Lemma last_checked : last_leg.
Proof.
  intros p q vx vz P Q V W X Zs C G.
  destruct (limits _ _ _ _ P Q V W X Zs G) as [[F L] [Y R]].
  unfold scalar_value in R. unfold expected, rate, err in F,Y.
  assert (A : real32 vx < -300) by lra.
  assert (B : -323 <= real32 vx) by nra.
  assert (D : real32 vz < 120) by nra.
  assert (K : -5640 < real32 q) by lra.
  split; [exact A|]. split; [exact D|]. split; [exact K|].
  intros x z t u v T H M.
  assert (E : t * real32 vz <= - (2/5) * (t * real32 vx)).
  { pose proof (Rmult_le_compat_l _ (real32 vz) (-(2/5)*real32 vx) T ltac:(lra)).
    lra. }
  lra.
Qed.

(** The 1038 to 1190 return. Explicit bounds on the starting
    projection, the two displacements, and the location of the last
    turning contact. No requirement on how the first point was reached.
    On the last leg measure departure from the direct probe direction. *)
Definition two_legs :=
  forall p q vx vz, finite_position p -> finite_position q ->
  small_speed vx -> small_speed vz ->
  993 <= real32 p -> real32 q <= -5614 ->
  real32 vx * real32 vx + real32 vz * real32 vz <= 323 * 323 ->
  gate p q vx vz = true ->
  forall x z a b t u v,
    z + 4/5*(x-1041) <= -5644 ->
    b-z + 4/5*(a-x) <= 128 ->
    b <= -6168 + 227/134*(a-1683) ->
    0 <= t -> real32 p = a + t * real32 vx + u ->
    real32 q = b + t * real32 vz + v ->
    135 < v + 2/5*u.
Lemma two_checked : two_legs.
Proof.
  intros p q vx vz P Q V W X Zs C G x z a b t u v I J L T H M.
  destruct (last_checked _ _ _ _ P Q V W X Zs C G) as [_ [_ [_ bound]]].
  specialize (bound a b t u v T H M).
  lra.
Qed.

(** Travel from the two fast exits, regardless of intervening headings.
    Count n updates through the direct quarter, including the launch
    update. Bound net displacement to the raw query point, before the
    two pushes. Both the distance budget and the speed losses are
    hypotheses. No claim about all exits or all actions. *)
Definition after_turn d := forall (n:Z) x z speed p q h a b s,
  (0 <= n)%Z -> 1654 <= x -> z <= -6197 ->
  In (Init_float32 a, Init_float32 b) (T11Facing.dirs d) ->
  finite_position p -> finite_position q -> small_speed s ->
  993 <= real32 p -> real32 q <= -5614 ->
  let vx := Float32.mul a s in let vz := Float32.mul b s in
  let dx := x - real32 (coord p vx) in let dz := real32 (coord q vz) - z in
  dx*dx + dz*dz <= (310*IZR n+16)*(310*IZR n+16) ->
  T11Facing.target true p q vx vz h ->
  (4 <= n)%Z /\
  (Rabs (real32 s) + IZR n <= speed -> 310 + 1496/32768 <= speed).

Lemma after_checked d :
  T11Facing.complete d = true -> T11Facing.cases d -> after_turn d.
Proof.
  intros D [_ [_ [_ [[_ [_ [_ [_ [_ [_ [_ Min]]]]]]] _]]]]
    n x z speed p q h a b s N X Zs I P Q S L R vx vz dx dz B H.
  destruct (T11Facing.entry_data T11Facing.road_boxes _ _ _ D I (or_introl eq_refl))
    as [A [C _]].
  apply T11Facing.unit in A as [Fa U]. apply T11Facing.unit in C as [Fb W].
  pose proof (proj1 (T11Facing.product _ _ Fa U S)) as V.
  pose proof (proj1 (T11Facing.product _ _ Fb W S)) as T.
  destruct (T11Facing.needs_z _ _ _ _ _ _ P Q V T L R H) as [G K].
  specialize (K eq_refl).
  destruct (limits _ _ _ _ P Q V T L R G) as [[_ J] _].
  assert (E : 735 <= dx) by (unfold dx,vx; lra).
  assert (F : 59656/100 <= dz) by (unfold dz,vz; lra).
  assert (Count : (4 <= n)%Z).
  { destruct (Z_le_gt_dec 4 n); [assumption|].
    assert (Y : 0 <= IZR n <= 3) by (split; apply IZR_le; lia).
    assert (DX : 735*735 <= dx*dx) by nra.
    assert (DZ : (59656/100)*(59656/100) <= dz*dz) by nra.
    assert (DM : (310*IZR n+16)*(310*IZR n+16) <= 946*946) by nra.
    lra. }
  split; [exact Count|]. intro Loss.
  destruct (exact_int 993 ltac:(lia)) as [R9 _].
  destruct (exact_int (-5614) ltac:(lia)) as [R5 _].
  change (real32 (single_int 993) = 993) in R9.
  change (real32 (single_int (-5614)) = -5614) in R5.
  specialize (Min _ _ _ _ _ _ I P Q S ltac:(lra) ltac:(lra) H).
  assert (D4 : 4 <= IZR n) by (apply IZR_le; lia).
  change (10028504 * /32768 <= Rabs (real32 s)) in Min. lra.
Qed.

Definition boundary :=
  after_turn T11Facing.jp /\ after_turn T11Facing.us /\
  two_legs /\ last_leg /\
  planes EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  planes EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  return_angles /\ return_bins T11Facing.jp /\ return_bins T11Facing.us /\ return_limit /\
  joint EarlyGround.jp /\ joint EarlyGround.us /\
  clearance T11Facing.jp /\ clearance T11Facing.us /\
  guards = true /\
  faces EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  faces EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  (forall h, start h -> bend h) /\
  (start (-3885)%Z /\ first (-3885) = 10499%Z /\
   passes (-30222) (second (-3885)) /\ third (-3885) (-30222) = 13177%Z) /\
  (forall h, start h ->
    (passes (-18776) (second h) <-> (10269 <= first h)%Z) /\
    third h (-1297) = (first h - 5008)%Z /\
    ~ passes (-10825) (third h (-1297))) /\
  exclusion T11Facing.jp /\ exclusion T11Facing.us /\
  return_cost T11Facing.jp /\ return_cost T11Facing.us.
Theorem checked : boundary.
Proof.
  destruct T11Facing.checked as [_ [U [J [US JP]]]].
  split; [exact (after_checked _ J JP)|]. split; [exact (after_checked _ U US)|].
  split; [exact two_checked|]. split; [exact last_checked|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact angles_checked|].
  split; [split; vm_compute; reflexivity|]. split; [split; vm_compute; reflexivity|].
  split; [exact return_checked|].
  split; [exact (proj1 window_jp)|]. split; [exact (proj1 window_us)|].
  split; [exact (rail_bound _ (proj2 window_jp))|].
  split; [exact (rail_bound _ (proj2 window_us))|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [exact bend_checked|]. split; [exact skip_angle|].
  exact (conj branches (conj (exclude _ arcs_jp) (conj (exclude _ arcs_us)
    (conj (return_bound _ J JP) (return_bound _ U US))))).
Qed.
End SecondTurn.
