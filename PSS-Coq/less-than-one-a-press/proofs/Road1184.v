(** Can a ground quarter put Mario in freefall on the road through
    1201, 1026, 1184 and 1509? The list and floor-query tests are on
    generated JP and US triangles. Floor selection is a separate issue. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers.
From PSS.Proofs Require Import Mesh FloorWindow Source RailGate EarlyGround Brake868 Return1509 SecondTurn EastTurn.
Import PSSMesh PSSWindow ListNotations.
Module Road1184.
Module E := EarlyGround.
Module B := Brake868.
Local Open Scope Z_scope.

Definition road d := map (fun j => face d (1471+Z.of_nat j)) (seq 0 48).
Definition directions := [(-60,140,153);(-400,0,400);(-100,-140,173);
  (-140,140,198);(-180,-20,182);(0,-100,100);(-100,180,206);
  (-160,80,179);(-200,-80,216);(-60,20,64)].
Definition bound t u :=
  existsb (fun '(a,b,k) =>
    (0 <=? k) && (a*a+b*b <=? k*k) &&
    (B.high (B.score a b) t + k*225 <=? B.low (B.score a b) u + 800*75)) directions.
Definition pairs ts := forallb (fun p => match p with
  | Some t => (0 <? B.y (normal t)) && forallb (fun q =>
     match q with Some u => bound t u | _ => false end) ts
  | _ => false end) ts.

(** Hints for 26 X intervals. The first and second edges give the
    lower and upper Z limits. The ordered faces are merely proposals.
    Recheck their integer edge tests on every covered segment. *)
Definition hints x :=
  if x <? -1179 then (-1493,-5435,-1162,-6097,-1649,-4360,-1179,-4692,[1480;1476;1474;1471]) else
  if x <? -1162 then (-1493,-5435,-1162,-6097,-1179,-4692,-695,-4526,[1480;1476;1474;1473;1475]) else
  if x <? -1108 then (-1162,-6097,-533,-6600,-1179,-4692,-695,-4526,[1483;1481;1480;1476;1474;1473;1475]) else
  if x <? -844 then (-1162,-6097,-533,-6600,-1179,-4692,-695,-4526,[1483;1481;1478;1473;1475]) else
  if x <? -695 then (-1162,-6097,-533,-6600,-1179,-4692,-695,-4526,[1483;1484;1482;1477;1478;1473;1475]) else
  if x <? -562 then (-1162,-6097,-533,-6600,-695,-4526,-562,-5096,[1483;1484;1482;1477;1478;1473;1475]) else
  if x <? -533 then (-1162,-6097,-533,-6600,-562,-5096,-365,-5453,[1483;1484;1482;1477;1479]) else
  if x <? -445 then (-533,-6600,220,-6820,-562,-5096,-365,-5453,[1491;1484;1482;1477;1479]) else
  if x <? -365 then (-533,-6600,220,-6820,-562,-5096,-365,-5453,[1491;1484;1482;1485;1486;1479]) else
  if x <? -345 then (-533,-6600,220,-6820,-365,-5453,-78,-5725,[1491;1484;1482;1485;1486;1498]) else
  if x <? -172 then (-533,-6600,220,-6820,-365,-5453,-78,-5725,[1491;1490;1487;1485;1486;1498]) else
  if x <? -78 then (-533,-6600,220,-6820,-365,-5453,-78,-5725,[1491;1490;1487;1488;1489;1498]) else
  if x <? 220 then (-533,-6600,220,-6820,-78,-5725,300,-5819,[1491;1490;1487;1488;1489;1496]) else
  if x <? 252 then (220,-6820,999,-6723,-78,-5725,300,-5819,[1493;1490;1487;1488;1489;1496]) else
  if x <? 283 then (220,-6820,999,-6723,-78,-5725,300,-5819,[1493;1494;1492;1488;1489;1496]) else
  if x <? 300 then (220,-6820,999,-6723,-78,-5725,300,-5819,[1493;1494;1492;1495;1497;1496]) else
  if x <? 656 then (220,-6820,999,-6723,300,-5819,656,-5798,[1493;1494;1492;1495;1497;1505]) else
  if x <? 727 then (220,-6820,999,-6723,656,-5798,993,-5614,[1493;1494;1492;1495;1497;1505;1504;1511]) else
  if x <? 859 then (220,-6820,999,-6723,656,-5798,993,-5614,[1493;1494;1492;1495;1500;1503;1504;1511]) else
  if x <? 993 then (220,-6820,999,-6723,656,-5798,993,-5614,[1493;1494;1501;1502;1500;1503;1504;1511]) else
  if x <? 999 then (220,-6820,999,-6723,993,-5614,1280,-5272,[1493;1494;1501;1502;1500;1503;1504;1511;1510;1515]) else
  if x <? 1142 then (999,-6723,1683,-6267,993,-5614,1280,-5272,[1501;1502;1500;1503;1504;1511;1510;1515]) else
  if x <? 1280 then (999,-6723,1683,-6267,993,-5614,1280,-5272,[1501;1502;1500;1503;1506;1509;1510;1515]) else
  if x <? 1375 then (999,-6723,1683,-6267,1280,-5272,1410,-4710,[1501;1502;1500;1503;1506;1509;1510;1515;1516]) else
  if x <? 1388 then (999,-6723,1683,-6267,1280,-5272,1410,-4710,[1501;1502;1500;1503;1506;1509;1512;1514;1516]) else
  if x <? 1410 then (999,-6723,1683,-6267,1280,-5272,1410,-4710,[1501;1502;1507;1508;1506;1509;1512;1514;1516]) else
  (0,0,1,0,0,0,1,0,[]).
Definition range x :=
  let '(a,b,c,d,e,f,g,h,_) := hints x in
  (b-(a-x)*(d-b)/(c-a), f+(x-e)*(h-f)/(g-e)).
Definition ids x := snd (hints x).
Fixpoint cover (ts:list (option triangle)) ns x z top :=
  match ns with
  | [] => top <? z
  | i::rest =>
    match nth_error ts (Z.to_nat (i-1471)) with
    | Some (Some t) =>
      let last := E.lastz x t in
      if last <? z then cover ts rest x z top
      else E.inside x z t && E.inside x last t && cover ts rest x (last+1) top
    | _ => false end
  end.
Definition column ts x :=
  let '(z,top) := range x in (z <=? top) && cover ts (ids x) x z top.
Fixpoint scan ts x (n:nat) :=
  match n with O => true | S m => column ts x && scan ts (x+1) m end.
Definition check ts := pairs ts && scan ts (-1493) 2903.

Lemma jp : check (road E.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma same : road E.us = road E.jp. Proof. vm_compute. reflexivity. Qed.
Lemma us : check (road E.us) = true. Proof. now rewrite same. Qed.

Lemma lines ts ns x z top p :
  cover ts ns x z top = true -> z <= p <= top ->
  exists t, In (Some t) ts /\ passes x p t /\ E.positive x p t.
Proof.
  revert z. induction ns as [|i ns IH]; intros z H P.
  - apply Z.ltb_lt in H. lia.
  - cbn [cover] in H.
    destruct (nth_error ts (Z.to_nat (i-1471))) as [[t|]|] eqn:M; try discriminate.
    destruct (E.lastz x t <? z) eqn:L; [exact (IH _ H P)|].
    rewrite !andb_true_iff in H. destruct H as [[A B0] C].
    destruct (Z_le_gt_dec p (E.lastz x t)).
    + exists t. split; [eapply nth_error_In; exact M|eapply E.segment; [exact A|exact B0|lia]].
    + eapply IH; [exact C|lia].
Qed.
Lemma scanned ts x n j : scan ts x n = true -> x <= j < x+Z.of_nat n ->
  column ts j = true.
Proof.
  revert x. induction n as [|n IH]; intros x H J.
  - rewrite Nat2Z.inj_0 in J. lia.
  - apply andb_true_iff in H as [A C]. rewrite Nat2Z.inj_succ in J.
    destruct (Z.eq_dec x j); [now subst j|eapply IH; [exact C|lia]].
Qed.
Definition support d := forall x, -1493 <= x <= 1409 ->
  fst (range x) <= snd (range x) /\
  forall z, fst (range x) <= z <= snd (range x) ->
    exists t y, In (Some t) (road d) /\ passes x z t /\ E.projected t (IZR x) y (IZR z).
Lemma supported d : check (road d) = true -> support d.
Proof.
  intros H x X. apply andb_true_iff in H as [_ H].
  pose proof (scanned _ _ _ x H ltac:(change (Z.of_nat 2903) with 2903; lia)) as C.
  unfold column in C. destruct (range x) as [lo hi]. cbn [fst snd].
  apply andb_true_iff in C as [A B0]. split; [now apply Z.leb_le|].
  intros z K. destruct (lines _ _ _ _ _ _ B0 K) as (t&T&P&D).
  destruct (E.point_on_face _ _ _ P D) as [y V]. exists t,y. auto.
Qed.
Lemma choose ts t u : check ts = true -> In (Some t) ts -> In (Some u) ts ->
  exists a b k, 0 <= k /\ a*a+b*b <= k*k /\
    B.high (B.score a b) t + k*225 <= B.low (B.score a b) u + 800*75.
Proof.
  intros H T U. apply andb_true_iff in H as [H _].
  unfold pairs in H. rewrite forallb_forall in H. specialize (H _ T).
  apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H.
  specialize (H _ U). apply existsb_exists in H as [[[a b] k] [_ Q]].
  exists a,b,k. now rewrite !andb_true_iff,!Z.leb_le in Q.
Qed.

Local Open Scope R_scope.
Lemma score t x y z a b : E.projected t x y z ->
  IZR (B.low (B.score a b) t) <= IZR a*x + IZR b*z + 800*y <= IZR (B.high (B.score a b) t).
Proof.
  intros (r&s&h&L&M&N&S&X&Y&Z0).
  pose proof (B.linear_bounds (B.score a b) t r s h L M N S) as V.
  rewrite B.score_value in V. rewrite <- X, <- Y, <- Z0. exact V.
Qed.
Definition slope d := forall t u x y z X Y Z0,
  In (Some t) (road d) -> In (Some u) (road d) ->
  E.projected t x y z -> E.projected u X Y Z0 ->
  B.length_at_most (X-x) (Z0-z) 225 -> y-Y <= 75.
Lemma slope_ok d : check (road d) = true -> slope d.
Proof.
  intros H t u x y z X Y Z0 T U A D L.
  destruct (choose _ _ _ H T U) as (a&b&k&K&P&Q).
  apply IZR_le in K,P,Q. repeat rewrite plus_IZR in P. repeat rewrite plus_IZR in Q.
  repeat rewrite mult_IZR in P. repeat rewrite mult_IZR in Q.
  pose proof (B.axis _ _ _ _ _ _ K P L).
  pose proof (score _ _ _ _ a b A). pose proof (score _ _ _ _ a b D). lra.
Qed.

(** Allow one unit at each endpoint for height rounding. This checks the
    binary32 comparison used by perform_ground_quarter_step. *)
Definition guard d := forall t u x y z X Y Z0 old floor,
  In (Some t) (road d) -> In (Some u) (road d) ->
  E.projected t x y z -> E.projected u X Y Z0 ->
  B.length_at_most (X-x) (Z0-z) 225 ->
  finite32 old -> finite32 floor -> -8192 <= real32 floor <= 8192 ->
  y-1 <= real32 old <= y+1 -> Y-1 <= real32 floor <= Y+1 ->
  real32 floor - real32 old <= 77 /\
  Float32.cmp Cgt old (Float32.add floor (single_int 100)) = false.
Local Transparent Float32.cmp Float32.compare.
Lemma safe d : slope d -> guard d.
Proof.
  intros H t u x y z X Y Z0 old floor T U A D L O F R0 G J.
  pose proof (H _ _ _ _ _ _ _ _ T U A D L).
  assert (Rev : B.length_at_most (x-X) (z-Z0) 225).
  { unfold B.length_at_most in *. destruct L. split; nra. }
  pose proof (H _ _ _ _ _ _ _ _ U T D A Rev).
  split; [lra|].
  destruct (exact_int 100 ltac:(lia)) as [V C]. pose proof huge_size.
  destruct (add_small floor (single_int 100) 1 F C ltac:(lia) ltac:(lra))
    as [Fa [Ra _]].
  assert (L0 : real32 old <= real32 (Float32.add floor (single_int 100))).
  { rewrite Ra. rewrite <- (rn_repr old) at 1. apply rn_le. lra. }
  unfold Float32.cmp, Float32.compare, real32 in *.
  rewrite Bcompare_correct by assumption.
  destruct Rcompare eqn:Cmp; try reflexivity. apply Rcompare_Gt_inv in Cmp. lra.
Qed.

(** The mirrored 1184 -> 1190 line. Its two-leg correction fails even
    without fixing the incoming speed or the location along 1184. *)
Module R0 := Return1509.
Definition shortcut d atan tab := forall w n neg i r a b x z X Z0,
  R0.near R0.here a b ->
  (w=1189%Z \/ w=1190%Z) -> EastTurn.yaw d atan w = Some n ->
  (-32768 <= i <= 32767)%Z -> SecondTurn.turns n i r -> R0.wanted neg r ->
  (exists t, In (w,t) (R0.W.walls d) /\ R0.near t x z) -> R0.window X Z0 ->
  ~ R0.approach false tab neg i r a b x z X Z0.
Lemma shortcut_ok d atan tab : R0.handoff d atan tab -> shortcut d atan tab.
Proof.
  intros H w n neg i r a b x z X Z0 (u&y&v&P&Y&L) W N I A D T U V.
  destruct (H false w n neg i r a b x z X Z0 W N I A D T U V) as [_ [K _]].
  destruct (R0.extent _ _ _ _ P) as [_ F]. specialize (F 1%Z 1%Z).
  change (IZR (B.high (R0.axis 1 1) R0.here)) with (-6600) in F.
  pose proof (B.axis 1 1 (170/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
Qed.

Definition boundary :=
  shortcut E.jp R0.W.jp_atan R0.F.jp /\ shortcut E.us R0.W.us_atan R0.F.us /\
  E.drop_guards = true /\
  check (road E.jp) = true /\ check (road E.us) = true /\
  support E.jp /\ support E.us /\ slope E.jp /\ slope E.us /\ guard E.jp /\ guard E.us.
Theorem checked : boundary.
Proof.
  destruct R0.checked as [_ [_ [HJ [HU _]]]].
  split; [exact (shortcut_ok _ _ _ HJ)|]. split; [exact (shortcut_ok _ _ _ HU)|].
  pose proof (slope_ok _ jp) as J. pose proof (slope_ok _ us) as U.
  exact (conj E.drop_guards_ok (conj jp (conj us (conj (supported _ jp)
    (conj (supported _ us) (conj J (conj U (conj (safe _ J) (safe _ U))))))))).
Qed.
End Road1184.
