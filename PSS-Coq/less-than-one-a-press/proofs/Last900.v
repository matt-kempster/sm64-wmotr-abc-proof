(** Two reverse requests on the last six moves into the assisted
    floor-1509 finish. These tests do not assume Mario entered the
    measured corridor or that a prescribed edit is controller-accessible. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST.
From PSS.Proofs Require Import Mesh RailGate Rail1177 T11Facing EarlyGround
  Brake868 InsideRail EastTurn SecondTurn WallOrders YawControl Yaw1201
  Return1509 Timing1015 Bidirectional.
Import ListNotations PSSMesh.
Module Last900.
Module W := WallOrders.
Module S := SecondTurn.
Module Y := Yaw1201.
Module D := Bidirectional.
Module F := Return1509.
Module B := Brake868.
Local Open Scope Z_scope.

Definition left := [-29805;2507;-8991].
Definition right := [-30222;-8991].
Definition data d tab :=
  map (EastTurn.yaw d tab) [1135;1007;1204;1015;1201;1022;1026;1184;1196;969;907;1027;900] =
    map (@Some Z) (Y.line ++ [-24858;-24858;2963;2963;-29805;2507;-30222;-8991]).
Definition witness :=
  W.forward (Y.line++[-24858]) 0 = Some (-2582) /\
  W.forward (Y.line++[-24858;2963]) 0 = Some 8508 /\
  W.forward [-24858] 18832 = Some (-3012) /\
  W.forward left (-3038) = Some (-14032) /\
  W.forward right 9042 = Some (-14032).
Lemma exact_budget ns h r : W.sequence ns h r ->
  YawControl.budget h (Y.unwind ns r) 0.
Proof.
  intro H. apply Y.unwind_budget.
  induction H as [a|n xs a b c T P I].
  - apply Y.finish, Y.keep.
  - exact (Y.via n xs a a b c 0 0 (Y.keep a) T I).
Qed.

Definition requests := forall h r, Y.signed_yaw h -> D.goal r ->
  (W.sequence left h r -> -3053 <= h <= -3038) /\
  (W.sequence right h r -> 9042 <= h <= 9057) /\
  (W.sequence (2963::right) h r -> -3131 <= h <= -3116).
Lemma requests_ok : requests.
Proof.
  intros h r H R. unfold Y.signed_yaw in H. unfold D.goal in R.
  split; [|split]; intro P; destruct (exact_budget _ _ _ P) as [i I];
    cbn [left right Y.unwind] in I; lia.
Qed.

(** Apply the guard to the *outgoing* angle. No assumption about the
    approach before the tested wall beyond the signed input. *)
Lemma exit_gap n h a : Y.signed_yaw h -> S.turns n h a ->
  Y.signed_yaw a /\ S.passes n a.
Proof.
  intros H T. split; [exact (Y.signed_after _ _ _ T)|exact (proj1 (Y.invert_turn _ _ _ H T))].
Qed.

Definition late := forall h a r k, Y.signed_yaw h -> D.goal r ->
  (S.turns (-24858) h a ->
    (Y.mixed left a r k -> 26 <= k) /\
    (Y.mixed (2963::right) a r k -> 104 <= k)) /\
  (S.turns 2963 h a -> YawControl.budget a r k -> 4851 <= k).
Lemma late_ok : late.
Proof.
  intros h a r k H R. unfold D.goal in R. split; intro P;
    destruct (exit_gap _ _ _ H P) as [A G];
    unfold Y.signed_yaw in A; unfold S.passes in G.
  - destruct (S.short_spec (-24858-a)) as [J [j N]].
    split; intro T; destruct (Y.unwind_budget _ _ _ _ T) as [i I];
      cbn [left right Y.unwind] in I; lia.
  - destruct (S.short_spec (2963-a)) as [J [j N]]. intros [i I]. lia.
Qed.
Definition blocked := forall h a r, Y.signed_yaw h -> D.goal r ->
  S.turns (-24858) h a ->
  ~W.sequence left a r /\ ~W.sequence (2963::right) a r.
Lemma blocked_ok : blocked.
Proof.
  intros h a r H R T. destruct (exit_gap _ _ _ H T) as [A G].
  destruct (requests_ok a r A R) as [L [_ Q]]. unfold S.passes in G.
  destruct (S.short_spec (-24858-a)) as [J [j N]]. split; intro P.
  - specialize (L P). lia.
  - specialize (Q P). lia.
Qed.

(** A last-turn screen, independent of every preceding turn. The
    three projection limits on residual displacement cover *total*
    subsequent pushes and rounding. *)
Definition allowed i := (i =? 975) || (i =? 976) || (i =? 1189) || (i =? 1190).
Definition keep (pair : Z*triangle) :=
  let '(i,t) := pair in
  (0 <? B.low B.y t) ||
  (B.high (F.axis 1 (-1)) t <? 6649) ||
  (B.high (F.axis 1 3) t <? -16299) ||
  (-46742 <? B.low (F.axis 2 9) t) ||
  (allowed i && (27183 <=? B.low (F.axis 5 (-3)) t)).
Definition scan d := forallb keep (W.walls d) = true.
Lemma jp : scan InsideRail.jp.
Proof. vm_compute. reflexivity. Qed.
Lemma us : scan InsideRail.us.
Proof.
  destruct W.both_checked as [_ [_ [H _]]]. unfold scan. rewrite <- H. exact jp.
Qed.
Definition test tab :=
  match F.at_slot tab 3219 with
  | Some (Init_float32 u, Init_float32 v) =>
    match Rail1177.scaled u, Rail1177.scaled v with
    | Some a, Some b =>
      (a-b <=? 0) && (a+3*b <=? 0) && (0 <=? 2*a+9*b)
    | _,_ => false end
  | _ => false end.
Lemma slot r : D.goal r -> F.slot r = 3219.
Proof.
  intro R. unfold D.goal in R. unfold F.slot.
  destruct (r <? 0) eqn:L; [|apply Z.ltb_ge in L; lia].
  pose proof (Z.div_mod (65536+r) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (65536+r) 16 ltac:(lia)). lia.
Qed.

Local Open Scope R_scope.
Definition limits dx dz :=
  dx-dz <= 50 /\ dx+3*dz <= 100 /\ -2*dx-9*dz <= 600.
Definition travel tab r dx dz :=
  exists u v q, F.at_slot tab (F.slot r) = Some (Init_float32 u, Init_float32 v) /\
    0 <= q /\ limits (dx-q*real32 u) (dz-q*real32 v).
Lemma forward tab r dx dz : test tab = true -> D.goal r ->
  travel tab r dx dz -> limits dx dz.
Proof.
  intros T R (u&v&q&J&Q&L). unfold test in T. rewrite (slot _ R) in J.
  rewrite J in T. destruct (Rail1177.scaled u) as [a|] eqn:A; try discriminate.
  destruct (Rail1177.scaled v) as [b|] eqn:C; try discriminate.
  apply Rail1177.scaled_exact in A,C. rewrite A,C in L.
  rewrite !andb_true_iff,!Z.leb_le in T. destruct T as [[I H] K].
  apply IZR_le in I,H,K. rewrite minus_IZR in I.
  rewrite plus_IZR,mult_IZR in H. rewrite plus_IZR,!mult_IZR in K.
  unfold limits in *. repeat split; nra.
Qed.

Definition screen d := forall i t x z X Z0,
  In (i,t) (W.walls d) -> F.near t x z -> F.window X Z0 ->
  limits (X-x) (Z0-z) ->
  (i=975 \/ i=976 \/ i=1189 \/ i=1190)%Z /\ 5282 <= 3*x.
Lemma screen_ok d : scan d -> screen d.
Proof.
  unfold scan. intros T i t x z X Z0 H (u&y&v&P&Y&L) [A C] [I [J K]].
  apply (proj1 (forallb_forall _ _) T) in H.
  unfold keep in H. rewrite !orb_true_iff,!Z.ltb_lt in H.
  destruct (F.extent _ _ _ _ P) as [U G].
  destruct H as [[[[H|H]|H]|H]|H].
  - apply IZR_lt in H. lra.
  - apply IZR_lt in H. specialize (G 1%Z (-1)%Z).
    pose proof (B.axis 1 (-1) (170/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_lt in H. specialize (G 1%Z 3%Z).
    pose proof (B.axis 1 3 (380/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_lt in H. specialize (G 2%Z 9%Z).
    pose proof (B.axis (-2) (-9) (1107/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply andb_true_iff in H as [M H]. split.
    + unfold allowed in M. rewrite !orb_true_iff,!Z.eqb_eq in M. tauto.
    + apply Z.leb_le, IZR_le in H. specialize (G 5%Z (-3)%Z).
      pose proof (B.axis (-5) 3 (700/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
Qed.
Definition coast d tab := forall i t x z X Z0 r,
  In (i,t) (W.walls d) -> F.near t x z -> F.window X Z0 ->
  D.goal r -> travel tab r (X-x) (Z0-z) ->
  (i=975 \/ i=976 \/ i=1189 \/ i=1190)%Z /\ 5282 <= 3*x.
Lemma coast_ok d tab : scan d -> test tab = true -> coast d tab.
Proof.
  intros H V i t x z X Z0 r G A C R L.
  exact (screen_ok d H i t x z X Z0 G A C (forward tab r _ _ V R L)).
Qed.
(** Count from a completed sample, including the next move in the
    remaining budget. Any number of intervening bends are allowed.
    The displacement budget must cover the two chords broken at the
    final turn. Timings use upper bounds on observed starting speeds. *)
Definition timing d := forall i t a b x z X Z0 n v s l e,
  In (i,t) (W.walls d) -> F.near t x z -> F.window X Z0 ->
  limits (X-x) (Z0-z) -> F.legs a b x z X Z0 l ->
  Timing1015.path n v s l e -> 316587/1000 <= s ->
  42256*2 - (24*a+7*b) - (24*X-7*Z0) <= 25*l /\
  (a <= -84 -> b <= -6231 -> v <= 323588/1000 -> 196 < e) /\
  (a <= -7 -> b <= -6534 -> v <= 322588/1000 -> 529 < e) /\
  (a <= 104 -> b <= -6720 -> v <= 321588/1000 -> 797 < e).
Lemma timing_ok d : scan d -> timing d.
Proof.
  intros D0 i t a b x z X Z0 n v s l e I J W0 K (p&q&P&Q&L) V S0.
  pose proof (proj2 (screen_ok _ D0 _ _ _ _ _ _ I J W0 K)) as H.
  pose proof (B.axis 24 7 25 _ _ _ ltac:(lra) ltac:(lra) P).
  pose proof (B.axis (-24) 7 25 _ _ _ ltac:(lra) ltac:(lra) Q).
  destruct W0 as [U A]. split; [lra|].
  pose proof (proj1 (proj2 (Timing1015.sum _ _ _ _ _ V))) as R.
  split; [|split]; intros E F0 V0; apply Rnot_le_lt; intro G.
  - pose proof (Timing1015.early _ _ _ _ _ 7%Z _ V V0 ltac:(lra)
      ltac:(unfold Timing1015.budget; lra)) as M.
    assert (N : (8 <= n)%Z) by lia. apply IZR_le in N. lra.
  - pose proof (Timing1015.early _ _ _ _ _ 6%Z _ V V0 ltac:(lra)
      ltac:(unfold Timing1015.budget; lra)) as M.
    assert (N : (7 <= n)%Z) by lia. apply IZR_le in N. lra.
  - pose proof (Timing1015.early _ _ _ _ _ 5%Z _ V V0 ltac:(lra)
      ltac:(unfold Timing1015.budget; lra)) as M.
    assert (N : (6 <= n)%Z) by lia. apply IZR_le in N. lra.
Qed.
(** The next calculator request after the final-wall cut starts with
    907. Before this turn the speed is negative, but the cosine from
    the game's facing table is positive. A drift towards larger Z is
    necessary, regardless of how short the nominal motion is. The same
    sign test along 3X+Z covers starts farther west at a higher Z. *)
Local Open Scope Z_scope.
Definition detour n := [2507;32768;n].
Definition needed n h := (n=21965 /\ -2575 <= h <= -2560) \/
  (n= -10825 /\ -2619 <= h <= -2604).
Definition rail : triangle := ((-31,-2542,-5634),(308,-3481,-5717),(308,-2457,-5717)).
Definition plus tab j :=
  match F.at_slot tab j with
  | Some (Init_float32 u, Init_float32 v) =>
    match Rail1177.scaled u, Rail1177.scaled v with
    | Some a, Some b => (0 <? b) && (0 <? 3*a+b)
    | _,_ => false end
  | _ => false end.
Definition read d atan tab :=
  face d 907 = Some rail /\
  map (EastTurn.yaw d atan) [907;1355;975;976;1189;1190] =
    map (@Some Z) [2507;32768;21965;21965;-10825;-10825] /\
  (plus tab 3932 && plus tab 3933 && plus tab 3935 && plus tab 3936) = true.
Lemma need h r n : (n=21965 \/ n= -10825) -> Y.signed_yaw h -> D.goal r -> W.sequence (detour n) h r ->
  needed n h /\ (F.slot h = 3932 \/ F.slot h = 3933 \/ F.slot h = 3935 \/ F.slot h = 3936).
Proof.
  intros N A R H. destruct (exact_budget _ _ _ H) as [k K].
  unfold Y.signed_yaw in A. unfold D.goal in R. cbn [detour Y.unwind] in K.
  assert (T : needed n h) by (unfold needed; lia). split; [exact T|].
  unfold needed in T.
  unfold F.slot. destruct (h <? 0) eqn:L; [|apply Z.ltb_ge in L; lia].
  pose proof (Z.div_mod (65536+h) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (65536+h) 16 ltac:(lia)). lia.
Qed.

Local Open Scope R_scope.
Definition north d tab := forall t h r x z b u v q n,
  (n=21965%Z \/ n=(-10825)%Z) ->
  face d 907 = Some t -> F.near t x z ->
  Y.signed_yaw h -> D.goal r -> W.sequence (detour n) h r ->
  F.at_slot tab (F.slot h) = Some (Init_float32 u, Init_float32 v) ->
  q <= 0 -> needed n h /\ -5837 <= z /\
  0 < real32 v /\ (b <= -5920 -> 83 <= z-b-q*real32 v) /\
  0 < 3*real32 u+real32 v /\
  (forall X e, B.length_at_most (x-X-q*real32 u) (z-b-q*real32 v) e ->
    -6107 <= 3*X+b+(253/80)*e /\ (e <= 80 -> -6360 <= 3*X+b)).
Lemma north_ok d atan tab : read d atan tab -> north d tab.
Proof.
  intros [M [_ I]] t h r x z b u v q n N T (a&y&c&P&_&L) A R H J Q.
  rewrite M in T. injection T as E. subst t.
  destruct (need _ _ _ N A R H) as [G D0]. rewrite !andb_true_iff in I.
  assert (C : plus tab (F.slot h) = true) by (destruct D0 as [D0|[D0|[D0|D0]]]; rewrite D0; tauto).
  unfold plus in C. rewrite J in C.
  destruct (Rail1177.scaled u) as [m|] eqn:U0; try discriminate.
  destruct (Rail1177.scaled v) as [k|] eqn:V; try discriminate.
  apply andb_true_iff in C as [C C3].
  apply Z.ltb_lt, IZR_lt in C,C3. rewrite plus_IZR,mult_IZR in C3.
  apply Rail1177.scaled_exact in V,U0.
  destruct (F.extent _ _ _ _ P) as [_ G0].
  pose proof (G0 0%Z 1%Z) as B0. pose proof (G0 3%Z 1%Z) as B3.
  change (IZR (B.low (F.axis 0 1) rail)) with (-5717) in B0.
  change (IZR (B.low (F.axis 3 1) rail)) with (-5727) in B3.
  pose proof (B.axis 0 (-1) 1 _ _ _ ltac:(lra) ltac:(lra) L).
  pose proof (B.axis (-3) (-1) (380/120) _ _ _ ltac:(lra) ltac:(lra) L).
  assert (U : 0 < real32 v) by lra.
  assert (U3 : 0 < 3*real32 u+real32 v) by lra.
  split; [exact G|]. split; [lra|]. split; [exact U|].
  split; [intro; nra|]. split; [exact U3|].
  intros X e E0.
  pose proof (B.axis 3 1 (253/80) _ _ _ ltac:(lra) ltac:(lra) E0).
  assert (M3 : q*(3*real32 u+real32 v) <= 0) by nra.
  split; [nra|intro; nra].
Qed.
(** Replacing 907 by 1027 changes both the direction slot and the
    contact plane. Here q is the accumulated signed scale of the
    displacement vector BEFORE adding horizontal corrections. The
    threshold on q is a hypothesis, not a consequence of speed alone. *)
Local Open Scope Z_scope.
Definition line1027 := [-30222;32768;-10825].
Definition wall1027 : triangle := ((-78,-2644,-5725),(-78,-2542,-5725),(300,-2457,-5819)).
Definition enough tab j :=
  match F.at_slot tab j with
  | Some (Init_float32 u, Init_float32 v) =>
    match Rail1177.scaled u, Rail1177.scaled v with
    | Some a, Some b => 91*67108864 <? 25*(a+4*b)
    | _,_ => false end
  | _ => false end.
Definition read1027 d atan tab :=
  face d 1027 = Some wall1027 /\
  map (EastTurn.yaw d atan) [1027;1355;1189;1190] =
    map (@Some Z) [-30222;32768;-10825;-10825] /\
  (enough tab 3937 && enough tab 3938) = true.
Lemma angle1027 h r : Y.signed_yaw h -> D.goal r -> W.sequence line1027 h r ->
  -2541 <= h <= -2526 /\ (F.slot h = 3937 \/ F.slot h = 3938).
Proof.
  intros A R H. destruct (exact_budget _ _ _ H) as [k K].
  unfold Y.signed_yaw in A. unfold D.goal in R. cbn [line1027 Y.unwind] in K.
  assert (T : -2541 <= h <= -2526) by lia. split; [exact T|].
  unfold F.slot. destruct (h <? 0) eqn:L; [|apply Z.ltb_ge in L; lia].
  pose proof (Z.div_mod (65536+h) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (65536+h) 16 ltac:(lia)). lia.
Qed.

Local Open Scope R_scope.
Definition approach1027 d tab := forall t h r x z X Z0 u v q e,
  face d 1027 = Some t -> F.near t x z ->
  Y.signed_yaw h -> D.goal r -> W.sequence line1027 h r ->
  F.at_slot tab (F.slot h) = Some (Init_float32 u, Init_float32 v) ->
  B.length_at_most (x-X-q*real32 u) (z-Z0-q*real32 v) e ->
  (-2541 <= h <= -2526)%Z /\ 91/25 < real32 u+4*real32 v /\
  (q <= -300 -> e <= 80 -> -22711 < X+4*Z0).
Lemma approach1027_ok d atan tab : read1027 d atan tab -> approach1027 d tab.
Proof.
  intros [M [_ I]] t h r x z X Z0 u v q e T (a&y&c&P&_&L) A R H J E.
  rewrite M in T. injection T as T0. subst t.
  destruct (angle1027 _ _ A R H) as [G D0]. apply andb_true_iff in I.
  assert (C : enough tab (F.slot h) = true) by (destruct D0 as [D0|D0]; rewrite D0; tauto).
  unfold enough in C. rewrite J in C.
  destruct (Rail1177.scaled u) as [m|] eqn:U; try discriminate.
  destruct (Rail1177.scaled v) as [k|] eqn:V; try discriminate.
  apply Z.ltb_lt, IZR_lt in C. rewrite mult_IZR,mult_IZR,plus_IZR,mult_IZR in C.
  apply Rail1177.scaled_exact in V,U.
  assert (K : 91/25 < real32 u+4*real32 v) by lra.
  split; [exact G|]. split; [exact K|]. intros Q E0.
  destruct (F.extent _ _ _ _ P) as [_ B0]. specialize (B0 1%Z 4%Z).
  change (IZR (B.low (F.axis 1 4) wall1027)) with (-22978) in B0.
  pose proof (B.axis (-1) (-4) (33/8) _ _ _ ltac:(lra) ltac:(lra) L).
  pose proof (B.axis 1 4 (33/8) _ _ _ ltac:(lra) ltac:(lra) E).
  assert (K0 : q*(real32 u+4*real32 v) < -1092) by nra.
  nra.
Qed.
Local Open Scope Z_scope.
Definition boundary :=
  W.both /\ T11Facing.code = true /\ S.guards = true /\
  data InsideRail.jp W.jp_atan /\ data InsideRail.us W.us_atan /\
  witness /\ requests /\ late /\ blocked /\
  read InsideRail.jp W.jp_atan T11Facing.jp /\ read InsideRail.us W.us_atan T11Facing.us /\
  W.forward (detour 21965) (-2560) = Some (-14032) /\
  W.forward (detour (-10825)) (-2604) = Some (-14032) /\
  north InsideRail.jp T11Facing.jp /\ north InsideRail.us T11Facing.us /\
  read1027 InsideRail.jp W.jp_atan T11Facing.jp /\ read1027 InsideRail.us W.us_atan T11Facing.us /\
  W.forward line1027 (-2526) = Some (-14032) /\
  approach1027 InsideRail.jp T11Facing.jp /\ approach1027 InsideRail.us T11Facing.us /\
  screen InsideRail.jp /\ screen InsideRail.us /\
  timing InsideRail.jp /\ timing InsideRail.us /\
  coast InsideRail.jp T11Facing.jp /\ coast InsideRail.us T11Facing.us.
Theorem checked : boundary.
Proof.
  split; [exact W.both_checked|]. split; [exact T11Facing.code_ok|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [exact requests_ok|]. split; [exact late_ok|]. split; [exact blocked_ok|].
  assert (J : read InsideRail.jp W.jp_atan T11Facing.jp) by (vm_compute; repeat split; reflexivity).
  assert (U : read InsideRail.us W.us_atan T11Facing.us) by (vm_compute; repeat split; reflexivity).
  split; [exact J|]. split; [exact U|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [exact (north_ok _ _ _ J)|]. split; [exact (north_ok _ _ _ U)|].
  assert (J1 : read1027 InsideRail.jp W.jp_atan T11Facing.jp) by (vm_compute; repeat split; reflexivity).
  assert (U1 : read1027 InsideRail.us W.us_atan T11Facing.us) by (vm_compute; repeat split; reflexivity).
  split; [exact J1|]. split; [exact U1|]. split; [vm_compute; reflexivity|].
  split; [exact (approach1027_ok _ _ _ J1)|]. split; [exact (approach1027_ok _ _ _ U1)|].
  split; [exact (screen_ok _ jp)|]. split; [exact (screen_ok _ us)|].
  split; [exact (timing_ok _ jp)|]. split; [exact (timing_ok _ us)|].
  split; apply coast_ok; [exact jp|vm_compute; reflexivity|exact us|vm_compute; reflexivity].
Qed.
End Last900.
Theorem last900_checked : Last900.boundary.
Proof. exact Last900.checked. Qed.
