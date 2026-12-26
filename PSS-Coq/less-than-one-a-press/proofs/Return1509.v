(** The last turn of a westbound approach to the recorded 1509 window.
    No prescribed wall order, outgoing yaw on 1184, or reflection formula.
    A turn away from a wall, or a coast outside the two displacement
    bounds, needs a different argument. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST.
From PSS.Proofs Require Import RailGate Rail1177 T11Facing EastTurn SecondTurn.
From PSS.Proofs Require Import Mesh EarlyGround Brake868 InsideRail Transport1042 WallOrders.
Import ListNotations PSSMesh.
Module Return1509.
Module B := Brake868.
Module E := EarlyGround.
Module W := WallOrders.
Module T := Transport1042.
Local Open Scope Z_scope.

Definition axis u v p := u * B.px p + v * B.z p.
Definition separate (t : triangle) :=
  (0 <? B.low B.y t) ||
  (B.high (axis 1 (-1)) t <? 6649) ||
  (B.high (axis 1 3) t <? -16299) ||
  (27183 <=? B.low (axis 5 (-3)) t) ||
  (39213 <=? B.low (axis 24 1) t).
Definition scan d := forallb (fun p => separate (snd p)) (W.walls d).
Definition here : triangle :=
 ((220,-2405,-6820),(220,-2303,-6820),(-533,-2446,-6600)).
Definition east : triangle :=
 ((2085,-2231,-5586),(2085,-2129,-5586),(1683,-2170,-6267)).
Definition mesh d := scan d = true /\ face d 1184 = Some here /\
  face d 1189 = Some east /\ In (1189,east) (W.walls d).

Lemma tagged d : face d 1189 = Some east -> In (1189,east) (W.walls d).
Proof.
  intro H. apply in_flat_map. exists 1189. split.
  - apply in_or_app. left. apply in_map_iff. exists 506%nat.
    split; [reflexivity|apply in_seq; lia].
  - unfold W.entry. rewrite H. left. reflexivity.
Qed.
Lemma jp_mesh : mesh InsideRail.jp.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  assert (H : face InsideRail.jp 1189 = Some east) by (vm_compute; reflexivity).
  split; [exact H|now apply tagged].
Qed.
Lemma us_mesh : mesh InsideRail.us.
Proof.
  split.
  - destruct W.both_checked as [_ [_ [H _]]]. unfold scan. rewrite <- H. exact (proj1 jp_mesh).
  - split; [vm_compute; reflexivity|].
    assert (H : face InsideRail.us 1189 = Some east) by (vm_compute; reflexivity).
    split; [exact H|now apply tagged].
Qed.

Local Open Scope R_scope.
Definition near t x z := exists u y v,
  E.projected t u y v /\ y <= 0 /\ B.length_at_most (x-u) (z-v) 120.
Definition window x z := 1212 <= x <= 1232 /\ -5677 <= z <= -5657.
Definition coast x z X Z0 := (X-x)-(Z0-z) <= 50 /\ (X-x)+3*(Z0-z) <= 100.
Definition turn d x z X Z0 :=
  window X Z0 /\ coast x z X Z0 /\
  exists tag t, In (tag,t) (W.walls d) /\ near t x z.

Lemma extent t x y z : E.projected t x y z ->
  IZR (B.low B.y t) <= y /\
  forall a b, IZR (B.low (axis a b) t) <= IZR a*x + IZR b*z <= IZR (B.high (axis a b) t).
Proof.
  intros (r&s&h&Rr&S&H&L&X&Y&Zs).
  split.
  - rewrite <- Y. exact (proj1 (B.linear_bounds B.y t r s h Rr S H L)).
  - intros a b. rewrite <- X, <- Zs.
    replace (IZR a * E.mix (fun p => fst (fst p)) t r s h + IZR b * E.mix E.pz t r s h)
      with (B.value (axis a b) t r s h).
    + apply B.linear_bounds; assumption.
    + destruct t as [[p q] u]. unfold B.value,E.mix,axis,B.px,B.z.
      rewrite !plus_IZR,!mult_IZR. ring.
Qed.

Lemma far d x z X Z0 : mesh d -> turn d x z X Z0 -> 36330 <= 24*x+z.
Proof.
  intros [M _] [[U V] [[C D] (tag&t&I&u&y&v&P&Y&L)]].
  unfold scan in M. apply (proj1 (forallb_forall _ _) M) in I.
  cbn [snd] in I. unfold separate in I.
  rewrite !orb_true_iff, !Z.ltb_lt, !Z.leb_le in I.
  destruct (extent _ _ _ _ P) as [J G].
  assert (K : -15919 <= x+3*z) by lra.
  destruct I as [[[[A|A]|A]|A]|A].
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. specialize (G 1%Z (-1)%Z).
    pose proof (B.axis 1 (-1) (170/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_lt in A. specialize (G 1%Z 3%Z).
    pose proof (B.axis 1 3 (380/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_le in A. specialize (G 5%Z (-3)%Z).
    pose proof (B.axis (-5) 3 (700/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_le in A. specialize (G 24%Z 1%Z).
    pose proof (B.axis (-24) (-1) (2883/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
Qed.

(** The leg budgets can include all intervening bends and pushes. *)
Definition legs a b x z X Z0 l := exists p q,
  B.length_at_most (x-a) (z-b) p /\ B.length_at_most (X-x) (Z0-z) q /\ p+q <= l.
Lemma distance d a b x z X Z0 l :
  mesh d -> turn d x z X Z0 -> legs a b x z X Z0 l ->
  36330 - (12*a+5*b) - (12*X-4*Z0) <= 13*l.
Proof.
  intros M H (p&q&P&Q&S). pose proof (far _ _ _ _ _ M H).
  pose proof (B.axis 12 5 13 _ _ _ ltac:(lra) ltac:(lra) P).
  pose proof (B.axis (-12) 4 13 _ _ _ ltac:(lra) ltac:(lra) Q). lra.
Qed.

Definition result d := forall a b x z X Z0 l,
  turn d x z X Z0 -> legs a b x z X Z0 l ->
  (near here a b -> 2210 < l /\
    forall v s e, T.steps v s l e -> v <= 321 -> e <= 170 -> s <= 315) /\
  (83 <= a <= 103 -> -6741 <= b <= -6721 -> 2400 < l /\
    forall v s e, T.steps v s l e -> v <= 321 -> e <= 170 -> s <= 314).
Lemma cost d : mesh d -> result d.
Proof.
  intros M a b x z X Z0 l H L. pose proof (distance _ _ _ _ _ _ _ _ M H L).
  destruct H as [[U V] _]. split.
  - intros (u&y&w&P&Y&Q).
    destruct (extent _ _ _ _ P) as [_ G]. specialize (G 12%Z 5%Z).
    change (IZR (B.high (axis 12 5) here)) with (-31460) in G.
    pose proof (B.axis 12 5 13 _ _ _ ltac:(lra) ltac:(lra) Q).
    assert (F : 2210 < l) by lra. split; [exact F|].
    intros v s e R S E0. apply Rnot_lt_le. intro J.
    pose proof (T.at_most _ _ _ _ 5%Z 321 R S ltac:(lra) ltac:(lra)). lra.
  - intros A D. assert (F : 2400 < l) by lra. split; [exact F|].
    intros v s e R S E0. apply Rnot_lt_le. intro J.
    pose proof (T.at_most _ _ _ _ 6%Z 321 R S ltac:(lra) ltac:(lra)). lra.
Qed.

(** Nonempty geometry. The two projected points use edges of 1184 and
    1189. No claim of a gameplay trajectory between these checkpoints. *)
Definition example d := near here 93 (-6730) /\
  turn d 1903 (-5795) 1222 (-5667) /\ legs 93 (-6730) 1903 (-5795) 1222 (-5667) 2800.
Lemma example_ok d : mesh d -> example d.
Proof.
  intros [_ [_ [_ I]]]. split.
  - exists (189/2), (-14471/6), (-20350/3). split.
    + exists (5/6), 0, (1/6). cbn [E.mix here E.py E.pz fst snd]. repeat split; lra.
    + unfold B.length_at_most. repeat split; lra.
  - split.
    + split; [unfold window; lra|]. split; [unfold coast; lra|].
      exists 1189%Z, east. split; [exact I|].
      exists 1951, (-6632/3), (-5813). split.
      * exists (2/3), 0, (1/3). cbn [E.mix east E.py E.pz fst snd]. repeat split; lra.
      * unfold B.length_at_most. repeat split; lra.
    + exists 2100,700. unfold B.length_at_most. repeat split; lra.
Qed.
(** A sign-changing final turn on either of the two eastern triangles.
    Both signs of speed are considered. Only the positive exit was used
    in the recorded successful comparison. *)
Module F := T11Facing.
Module S := SecondTurn.
Local Open Scope Z_scope.
Definition slot h := (if h <? 0 then 65536+h else h)/16.
Definition wanted (neg:bool) r := if neg then 18736 <= r <= 18751 else -14032 <= r <= -14017.
Definition need (neg:bool) i := if neg then 25135 <= i <= 25150 else -7633 <= i <= -7618.
Definition at_slot tab j := nth_error (F.dirs tab) (Z.to_nat j).
Definition test tab (neg:bool) j k :=
  match at_slot tab j, at_slot tab k with
  | Some (Init_float32 a, Init_float32 b), Some (Init_float32 c, Init_float32 e) =>
    match Rail1177.scaled a, Rail1177.scaled b, Rail1177.scaled c, Rail1177.scaled e with
    | Some u, Some v, Some w, Some z =>
      if neg then (u+v <=? 0) && (0 <=? w-z) && (0 <=? w+3*z) &&
                  (12*u+11*v <=? 0) && (0 <=? w+4*z)
      else (0 <=? u+v) && (w-z <=? 0) && (w+3*z <=? 0) &&
           (0 <=? 12*u+11*v) && (w+4*z <=? 0)
    | _,_,_,_ => false end
  | _,_ => false end.
Definition tables d atan tab :=
  map (EastTurn.yaw d atan) [1189;1190] = [Some (-10825);Some (-10825)] /\
  (test tab true 1570 1171 && test tab true 1571 1171 &&
   test tab false 3618 3219 && test tab false 3619 3219) = true.
Lemma jp_tables : tables InsideRail.jp W.jp_atan F.jp.
Proof. split; vm_compute; reflexivity. Qed.
Lemma us_tables : tables InsideRail.us W.us_atan F.us.
Proof. split; vm_compute; reflexivity. Qed.

Lemma directions d atan tab w n neg i r :
  tables d atan tab -> (w=1189 \/ w=1190) -> EastTurn.yaw d atan w = Some n ->
  -32768 <= i <= 32767 -> S.turns n i r -> wanted neg r ->
  need neg i /\ test tab neg (slot i) (slot r) = true.
Proof.
  intros [T C] W0 N I [_ A] R0.
  cbn [map] in T. injection T as P Q.
  assert (n= -10825) by (destruct W0; subst w; congruence). subst n.
  unfold S.bounce,EastTurn.turn in A.
  destruct (S.short_spec (-10825-(i- -10825))) as [_ [q B0]].
  rewrite !andb_true_iff in C.
  assert (L : need neg i) by (destruct neg; cbn [need wanted] in *; lia).
  split; [exact L|]. destruct neg; cbn [wanted need] in L,R0.
  - assert (J : slot i=1570 \/ slot i=1571).
    { unfold slot. destruct (_ <? _)%Z eqn:D; [apply Z.ltb_lt in D; lia|].
      pose proof (Z.div_mod i 16 ltac:(lia)).
      pose proof (Z.mod_pos_bound i 16 ltac:(lia)). lia. }
    assert (K : slot r=1171).
    { unfold slot. destruct (_ <? _)%Z eqn:D; [apply Z.ltb_lt in D; lia|].
      pose proof (Z.div_mod r 16 ltac:(lia)).
      pose proof (Z.mod_pos_bound r 16 ltac:(lia)). lia. }
    destruct J as [J|J]; rewrite J,K; tauto.
  - assert (J : slot i=3618 \/ slot i=3619).
    { unfold slot. destruct (_ <? _)%Z eqn:D; [|apply Z.ltb_ge in D; lia].
      pose proof (Z.div_mod (65536+i) 16 ltac:(lia)).
      pose proof (Z.mod_pos_bound (65536+i) 16 ltac:(lia)). lia. }
    assert (K : slot r=3219).
    { unfold slot. destruct (_ <? _)%Z eqn:D; [|apply Z.ltb_ge in D; lia].
      pose proof (Z.div_mod (65536+r) 16 ltac:(lia)).
      pose proof (Z.mod_pos_bound (65536+r) 16 ltac:(lia)). lia. }
    destruct J as [J|J]; rewrite J,K; tauto.
Qed.

Local Open Scope R_scope.
(** A straight leg has nonnegative total length scale p or q. The
    displacement residuals include rounding and any wall pushes. *)
Definition approach (tight:bool) tab (neg:bool) i r a b x z X Z0 :=
  exists u v w h p q,
    at_slot tab (slot i) = Some (Init_float32 u, Init_float32 v) /\
    at_slot tab (slot r) = Some (Init_float32 w, Init_float32 h) /\
    (if neg then 0 <= p /\ q <= 0 else p <= 0 /\ 0 <= q) /\
    (x-a-p*real32 u)+(z-b-p*real32 v) <= 120 /\
    coast 0 0 (X-x-q*real32 w) (Z0-z-q*real32 h) /\
    (tight=true ->
      12*(x-a-p*real32 u)+11*(z-b-p*real32 v) <= 1440 /\
      (X-x-q*real32 w)+4*(Z0-z-q*real32 h) <= 100).

Lemma rays tight tab neg i r a b x z X Z0 :
  test tab neg (slot i) (slot r) = true ->
  approach tight tab neg i r a b x z X Z0 ->
  x+z <= a+b+120 /\ coast x z X Z0 /\
  (tight=true -> 12*(x-a)+11*(z-b) <= 1440 /\ (X-x)+4*(Z0-z) <= 100).
Proof.
  intros C (u&v&w&h&p&q&U&V&D&A&B0&L0).
  unfold test in C. rewrite U,V in C.
  destruct (Rail1177.scaled u) as [uu|] eqn:E1; try discriminate.
  destruct (Rail1177.scaled v) as [vv|] eqn:E2; try discriminate.
  destruct (Rail1177.scaled w) as [ww|] eqn:E3; try discriminate.
  destruct (Rail1177.scaled h) as [hh|] eqn:E4; try discriminate.
  apply Rail1177.scaled_exact in E1,E2,E3,E4.
  unfold coast in *. rewrite E1,E2 in A. rewrite E3,E4 in B0. rewrite E1,E2,E3,E4 in L0.
  destruct neg; rewrite !andb_true_iff,!Z.leb_le in C;
    destruct C as [[[[C1 C2] C3] C4] C5]; apply IZR_le in C1,C2,C3,C4,C5;
    rewrite !plus_IZR in C1; rewrite !minus_IZR in C2;
    rewrite !plus_IZR,!mult_IZR in C3,C4,C5; repeat rewrite mult_IZR in C4.
  - destruct D as [D1 D2].
    pose proof (Rmult_le_compat_l p _ _ D1 C4).
    pose proof (Rmult_le_compat_l _ _ _ C5 D2).
    split; [nra|]. split; [split; nra|]. intro HH. destruct (L0 HH) as [L1 L2]. split; nra.
  - destruct D as [D1 D2].
    pose proof (Rmult_le_compat_l _ _ _ C4 D1).
    pose proof (Rmult_le_compat_l q _ _ D2 C5).
    split; [nra|]. split; [split; nra|]. intro HH. destruct (L0 HH) as [L1 L2]. split; nra.
Qed.
Definition handoff d atan tab := forall tight w n neg i r a b x z X Z0,
  (w=1189%Z \/ w=1190%Z) -> EastTurn.yaw d atan w = Some n ->
  (-32768 <= i <= 32767)%Z -> S.turns n i r -> wanted neg r ->
  (exists t, In (w,t) (W.walls d) /\ near t x z) -> window X Z0 ->
  approach tight tab neg i r a b x z X Z0 ->
  need neg i /\ -4254 < a+b /\ (tight=true -> -44577 < 12*a+11*b).
Lemma handoff_ok d atan tab : mesh d -> tables d atan tab -> handoff d atan tab.
Proof.
  intros M T0 tight w n neg i r a b x z X Z0 W0 N I A D (t&H&L) U V.
  destruct (directions _ _ _ _ _ _ _ _ T0 W0 N I A D) as [J C].
  split; [exact J|]. destruct (rays _ _ _ _ _ _ _ _ _ _ _ C V) as [F0 [G K]].
  assert (Y : turn d x z X Z0) by (split; [exact U|split; [exact G|now exists w,t]]).
  pose proof (far _ _ _ _ _ M Y). unfold coast in G. unfold window in U.
  split; [lra|]. intro A0. specialize (K A0). lra.
Qed.

Definition boundary := mesh InsideRail.jp /\ mesh InsideRail.us /\
  handoff InsideRail.jp W.jp_atan F.jp /\ handoff InsideRail.us W.us_atan F.us /\
  example InsideRail.jp /\ example InsideRail.us /\ result InsideRail.jp /\ result InsideRail.us.
Theorem checked : boundary.
Proof.
  split; [exact jp_mesh|]. split; [exact us_mesh|].
  split; [exact (handoff_ok _ _ _ jp_mesh jp_tables)|].
  split; [exact (handoff_ok _ _ _ us_mesh us_tables)|].
  split; [exact (example_ok _ jp_mesh)|]. split; [exact (example_ok _ us_mesh)|].
  exact (conj (cost _ jp_mesh) (cost _ us_mesh)).
Qed.
End Return1509.
