(** The low, controller-reached approach to BBMaths' target. Separate
    syntactic action checks, static terrain, and conditional motion.
    No claim that the listed launches exhaust the controller tree. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Proofs Require Import Mesh RailGate SlideSpeed EarlyGround Brake868 AirSteering
  SkipPin SkipGround SkipDistance Height868 Height1021 BounceClock
  Landing1494 Aim1001
  RoryThird SlideCarry BoxStar.
Import ListNotations PSSMesh.
Module NearFinish.
Module B := Brake868.
Module E := EarlyGround.
Module C := BounceClock.
Local Open Scope Z_scope.

(** Direct destinations only. Common cancels, external changes of
    action, and indirect calls are outside this inventory. *)
Definition vertical field (s:statement) :=
 match s with
 | Sassign (Ederef (Ebinop Oadd (Efield _ f _) (Econst_int i _) _) _)
     (Econst_single x _) =>
    if Pos.eqb field f && (Int.signed i =? 1)
    then [Int.unsigned (Float32.to_bits x)] else []
 | _ => [] end.
Definition calls setter fn := C.events (C.destinations setter) (fn_body fn).
Definition actions setter vel kick front back fall :=
 C.matches (calls setter kick) [67110001] &&
 forallb (fun fn => C.matches (calls setter fn) [201327154] &&
          C.matches (C.events (vertical vel) (fn_body fn)) [1106247680])
    [front;back] &&
 C.matches (firstn 2 (calls setter fall)) [25692298;8390825].
Module JP.
Import jp_mario_actions_airborne.
Definition test := actions _set_mario_action _vel f_act_jump_kick
 f_act_forward_rollout f_act_backward_rollout f_act_freefall.
End JP.
Module US.
Import us_mario_actions_airborne.
Definition test := actions _set_mario_action _vel f_act_jump_kick
 f_act_forward_rollout f_act_backward_rollout f_act_freefall.
End US.
Lemma action_checks : JP.test=true /\ US.test=true.
Proof. split; vm_compute; reflexivity. Qed.

(** i counts the impact update, j the subsequent full updates. Double
    the vertical coordinates so +37.5 and terminal speed stay exact.
    Grant a 79-unit floor snap with no loss on the impact quarter.
    An uninterrupted fall with no rebound is dominated by i=n, j=0. *)
Definition up i j :=
 let b := Z.min 75 (4*i) in
 let m := Z.min j ((b+157)/8) in b*m-4*m*(m-1)-150*(j-m).
Lemma up_step i j : 1<=i -> 0<=j ->
 up i (j+1)=up i j+Z.max (-150) (Z.min 75 (4*i)-8*j).
Proof.
 intros I J. unfold up. set (b:=Z.min 75 (4*i)).
 pose proof (Z.div_mod (b+157) 8 ltac:(lia)).
 pose proof (Z.mod_pos_bound (b+157) 8 ltac:(lia)).
 destruct (Z_le_gt_dec (j+1) ((b+157)/8)).
 - rewrite !Z.min_l by lia. rewrite Z.max_r by lia. nia.
 - rewrite !Z.min_r by lia. rewrite Z.max_l by lia. nia.
Qed.
Definition height i j := 158-2*SkipPin.drop (i-1)+up i j.
Definition clip i := Z.min i 30.
Lemma clip_i i j : 1<=i ->
 height i j=height (clip i) j-150*(i-clip i).
Proof.
 intro I. unfold clip. destruct (Z_le_gt_dec i 30).
 - rewrite Z.min_l by lia. lia.
 - rewrite Z.min_r by lia. unfold height,up,SkipPin.drop.
   rewrite (Z.min_l 75 (4*i)) by lia.
   replace (i-1<=?19) with false by (symmetry;apply Z.leb_gt;lia).
   change (Z.min 75 (4*30)) with 75.
   change (if 30-1<=?19 then 2*(30-1)*(30-1-1) else 75*(30-1)-741) with 1434.
   lia.
Qed.
Lemma clip_j i j : 0<=j ->
 height i j=height i (clip j)-150*(j-clip j).
Proof.
 intro J. unfold clip. destruct (Z_le_gt_dec j 30).
 - rewrite Z.min_l by lia. lia.
 - rewrite Z.min_r by lia. unfold height,up. set (b:=Z.min 75 (4*i)).
   assert (b<=75) by (unfold b; apply Z.le_min_l).
   pose proof (Z.div_mod (b+157) 8 ltac:(lia)).
   pose proof (Z.mod_pos_bound (b+157) 8 ltac:(lia)).
   rewrite !Z.min_r by lia. lia.
Qed.
Definition cell a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=height i j in
 (h+150*(i+j)<=?5067) &&
 ((i+j<?30) || ((h<=? -510) && (5*h+160*(i+j)<=?2250))).
Lemma finite : forallb (fun a => forallb (cell a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds i j : 1<=i -> 0<=j -> 30<=i+j ->
 height i j+150*(i+j)<=5067 /\ height i j<= -510 /\
 5*height i j+160*(i+j)<=2250.
Proof.
 intros I J K. pose proof finite as F.
 assert (A:1<=clip i<=30 /\ 0<=clip j<=30 /\ 30<=clip i+clip j)
  by (unfold clip;lia).
 rewrite forallb_forall in F.
 specialize (F (Z.to_nat (clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in F.
 specialize (F (Z.to_nat (clip j)) ltac:(apply in_seq;lia)).
 unfold cell in F. rewrite !Z2Nat.id in F by lia.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le,Z.ltb_lt in F.
 pose proof (clip_i i j I). pose proof (clip_j (clip i) j J).
 assert (clip i<=i /\ clip j<=j) by (unfold clip;lia). lia.
Qed.
Lemma waited n t b : C.segment n t b -> 30<(t+1) mod 65536 -> 30<=n.
Proof.
 intros S T. destruct (C.count _ _ _ S) as [N [U _]].
 destruct (Z_le_gt_dec 30 n);[lia|].
 rewrite Z.mod_small in U by lia. rewrite Z.mod_small in T by lia. lia.
Qed.

(** Each pair gives a collision-file line and a budget for mean
    downhill progress. File lines here skip the two group headers
    between the first group and the timer triangles. *)
Definition early : list (Z*Z) := [
   (1029,60);(1032,54);(1033,49);(1389,114);(1405,118);(1406,118);
   (1407,118);(1411,119);(1413,119);(1416,118);(1419,111);(1422,109);
   (1423,115);(1424,116);(1428,116);(1429,116);(1430,116);(1431,115);
   (1434,113);(1437,111);(1441,119);(1442,120);(1445,120);(1446,120);
   (1449,113);(1450,108);(1455,105);(1456,106);(1463,105);(1464,106);
   (1465,101);(1468,100);(1471,95);(1474,94);(1476,99);(1477,83);
   (1478,88);(1480,96);(1481,91);(1482,82);(1485,75);(1486,71);
   (1489,67);(1498,69)].
Definition final : list Z := [777;778;782;1410;1417;1585;1658;1659].
Definition rate (row:Z*Z) :=
 In row early \/ (In (fst row) final /\ snd row=160).
Definition index id := if id <? 1658 then id-683 else id-686.
Definition row d (r:Z*Z) :=
 let '(id,p):=r in
 match B.decode d (index id) with
 | Some t => (0 <? p) &&
   (((B.high B.z t<=? -1300) && ((2*B.high B.y t+13919)*p <? 150*6219)) ||
    ((p<=?160) && (B.high (SkipGround.plane 0 1 10) t<=? -41752) &&
                    (B.high B.y t<=? -4034)))
 | _ => false end.
Definition road d := forallb (row d) (early++map (fun id=>(id,160)) final).
(** Edge conditions and a ceiling on low finish-room floors.
    Use the exact projections of the static triangles. *)
Definition room_row d n :=
 match B.decode d (Z.of_nat n) with
 | Some t =>
   (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
   ((-4587<=? B.low B.y t) &&
    ((-4584<=? B.low B.y t) || (B.high B.px t<=? -6741) ||
     (-5973<=?B.low B.px t) || (B.high B.z t<=?5321) || (6089<=? B.low B.z t)) &&
    ((B.high B.y t<=? -4484) || (-3200 <? B.low B.y t) || (B.high B.z t<?4117)))
 | _ => false end.
Definition room d := forallb (room_row d) (seq 0 1126).
Lemma terrain : road E.jp=true /\ road E.us=true /\ room E.jp=true /\ room E.us=true.
Proof. split;[|split;[|split]]; vm_compute; reflexivity. Qed.

Local Open Scope R_scope.
Definition gap x z X Z0 :=
 201<X-x \/ 201<x-X \/ 201<Z0-z \/ 201<z-Z0.
Lemma room_geometry d : room d=true -> forall x y z,
 RoryThird.live d x y z ->
 -4587<=y /\ (4117<=z -> y<= -3200 -> y<= -4484) /\
 (y< -4584 -> forall a b X Y Z0,
   -1<=x-a<=1 -> -1<=z-b<=1 -> BoxStar.ready X Y Z0 -> gap a b X Z0).
Proof.
 intros H x y z (i&t&I&T&U&P&L).
 destruct (SkipGround.project _ _ _ _ P) as [A [D [G _]]].
 unfold SkipGround.spans in A,D,G.
 unfold room in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold room_row in H. rewrite Z2Nat.id in H by lia. rewrite T in H.
 rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.ltb_lt in H.
 destruct H as [[H|H]|[[H F] K]]; [lia|apply IZR_le in H;lra|].
 apply IZR_le in H. split;[lra|].
 split.
 - destruct K as [[K|K]|K]; [apply IZR_le in K|apply IZR_lt in K|apply IZR_lt in K];lra.
 - intros M a b X Y Z0 V W R0. apply BoxStar.exact_target in R0.
   destruct (BoxStar.outer_ok X Z0 (proj1 R0)) as [S J].
   unfold gap. destruct F as [[[[F|F]|F]|F]|F]; apply IZR_le in F; lra.
Qed.

(** Saturate horizontal progress on the upper road, in the entrance
    and beyond the rear edge. Static pushes are screened separately in
    near_bounce.cpp. The net progress premise includes all corrections. *)
Definition progress z := Rmin 5900 (Rmax (-1300) z) - Rmin 700 (Rmax 0 (z-4000)).
Lemma progress_bound z : progress z<=Rmax (-1300) z.
Proof. unfold progress,Rmax,Rmin. repeat destruct Rle_dec;lra. Qed.
Lemma needed z : 5653<z -> 4953<progress z.
Proof. unfold progress,Rmax,Rmin. repeat destruct Rle_dec;lra. Qed.
Definition flight d := forall id p t x y z i j n timer rebounds X Y Z0,
 rate (id,p) -> B.decode d (index id)=Some t -> E.projected t x y z ->
 (1<=i)%Z -> (0<=j)%Z -> (n<=i+j)%Z -> C.segment n timer rebounds ->
 (30<(timer+1) mod 65536)%Z ->
 2*(Y-y-2)<=IZR (height i j) ->
 progress Z0<=progress z+34+IZR p*IZR (i+j) ->
 ~BoxStar.ready X Y Z0.
Lemma road_block d : road d=true -> flight d.
Proof.
 intros H id p t x y z i j n timer b X Y Z0 R0 T P I J N S A V D R1.
 assert (L:In (id,p) (early++map (fun a=>(a,160%Z)) final)).
 { apply in_or_app. destruct R0 as [Q|[Q W]]; [left;exact Q|].
   simpl in Q,W. subst p. right. apply in_map_iff. exists id. auto. }
 unfold road in H. rewrite forallb_forall in H. specialize (H _ L).
 unfold row in H. rewrite T in H.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.ltb_lt,!Z.leb_le in H.
 pose proof (waited _ _ _ S A) as Age.
 destruct (bounds i j I J ltac:(lia)) as [F [G K]].
 apply IZR_le in F,K.
 rewrite plus_IZR, mult_IZR, plus_IZR in F.
 rewrite plus_IZR, mult_IZR, mult_IZR, plus_IZR in K.
 rewrite plus_IZR in D.
 apply BoxStar.exact_target in R1. destruct R1 as [R1 [Y1 Y2]].
 pose proof (needed _ (proj1 (proj2 (BoxStar.outer_ok X Z0 R1)))) as Z1.
 destruct (SkipGround.project _ _ _ _ P) as [_ [HY [HZ M]]].
 specialize (M 0%Z 1%Z 10%Z). unfold SkipGround.spans in HY,HZ,M.
 pose proof (progress_bound z) as Q.
 destruct H as [PP [[U W]|[[U W] W0]]];apply IZR_lt in PP.
 - apply IZR_le in U. apply IZR_lt in W.
   rewrite !mult_IZR,!plus_IZR,!mult_IZR in W.
   rewrite Rmax_left in Q by lra.
   assert (D2:150*(IZR i+IZR j)<=2*IZR (B.high B.y t)+13919) by lra.
   pose proof (Rmult_le_compat_r (IZR p) _ _ (Rlt_le _ _ PP) D2). nra.
 - apply IZR_le in U,W,W0.
   assert (D0:0<=IZR i+IZR j) by (apply IZR_le in I,J;lra).
   assert (D1:IZR p*(IZR i+IZR j)<=160*(IZR i+IZR j)) by nra.
   unfold Rmax in Q. destruct Rle_dec;lra.
Qed.

(** A fixed-facing freefall after a stored upward release. The model
    bounds progress toward one signed coordinate. m overestimates the
    part of the forward speed that can help. This can start at 10
    even for a faster outward-facing departure moving outward.
    Use .348 rather than .35 drag and allow .09 per update for error. *)
Inductive path (u v:R) : Z -> R -> R -> Prop :=
| leave : path u v 0 10 0
| move : forall n m d c s e,
  path u v n m d ->
  0<=c -> 0<=s -> c*c+s*s<=10001/10000 ->
  e<=u*(m-348/1000+1502/1000*c)+10002/1000*v*s+9/100 ->
  path u v (n+1) (m-348/1000+1502/1000*c) (d+e).
Definition budget u v k m :=
 k*u*m - (348/1000)*u*(k*(k+1)/2) + (51/10)*k +
 ((1502/1000*u)^2*(k*(k+1)*(2*k+1)/6) + (10002/1000*v)^2*k)/20.
Lemma unit_cost a b c s :
 c*c+s*s<=10001/10000 ->
 a*c+b*s+9/100 <= 51/10+(a*a+b*b)/20.
Proof.
 intro H. pose proof (Rle_0_sqr (a-10*c)). pose proof (Rle_0_sqr (b-10*s)).
 unfold Rsqr in *. nra.
Qed.
Lemma first_budget u v : 0<=u<=1 -> u*u+v*v<=10001/10000 ->
 budget u v 11 10 <201.
Proof.
 intros U H. unfold budget. assert (u*u<=1) by nra. nra.
Qed.
Lemma work u v n m d :
 0<=u<=1 -> u*u+v*v<=10001/10000 -> path u v n m d ->
 (n<=11)%Z -> (0<=n)%Z /\ 10-348/1000*IZR n<=m /\
 d+budget u v (11-IZR n) m<201.
Proof.
 intros U V P. induction P as [|n m d c s e P IH A B0 Q F];intro N.
 - split;[lia|]. split;[lra|]. replace (11-IZR 0) with 11 by lra.
   pose proof (first_budget _ _ U V). lra.
 - destruct (IH ltac:(lia)) as [J [K L]].
   split;[lia|]. rewrite plus_IZR. split;[lra|].
   pose proof (unit_cost (1502/1000*u*(11-IZR n)) (10002/1000*v) c s Q).
   unfold budget in *. change (IZR 1) with 1 in *. nra.
Qed.
Lemma distance u v n m d :
 0<=u<=1 -> u*u+v*v<=10001/10000 -> path u v n m d ->
 (n<=11)%Z -> d<201.
Proof.
 intros U V P H. destruct (work _ _ _ _ _ U V P H) as [N [M D]].
 apply IZR_le in H,N. set (k:=11-IZR n) in *.
 assert (KH:0<=k<=11) by (unfold k;lra).
 assert (0<=budget u v k m).
 { unfold budget. assert (KU:0<=k*u) by nra.
   assert (MN:0<=m-(348/1000)*((k+1)/2)) by lra.
   pose proof (Rmult_le_pos _ _ KU MN).
   assert (0<= k*(k+1)*(2*k+1)) by (apply Rmult_le_pos;nra).
   assert (0<= (1502/1000*u)^2 * (k*(k+1)*(2*k+1)/6)) by (apply Rmult_le_pos;nra).
   assert (0<= (10002/1000*v)^2 * k) by (apply Rmult_le_pos;nra).
   nra. }
 lra.
Qed.

(** Rise along a clean gravity-four arc, including the terminal cap.
    Only use this formula for the three small integer takeoff speeds. *)
Local Open Scope Z_scope.
Definition rise w n :=
 let m:=Z.min n ((w+78)/4) in w*m-2*m*(m-1)-75*(n-m).
Lemma rise_step w n : 0<=w -> 0<=n ->
 rise w (n+1)=rise w n+Z.max (-75) (w-4*n).
Proof.
 intros W N. unfold rise.
 pose proof (Z.div_mod (w+78) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (w+78) 4 ltac:(lia)).
 destruct (Z_le_gt_dec (n+1) ((w+78)/4)).
 - rewrite !Z.min_l by lia. rewrite Z.max_r by lia. nia.
 - rewrite !Z.min_r by lia. rewrite Z.max_l by lia. nia.
Qed.
Lemma arcs n : 0<=n ->
 rise 20 n<=60 /\ rise 30 n<=128 /\ (60<=rise 26 n <-> 3<=n<=11).
Proof.
 intro N. unfold rise. change ((20+78)/4) with 24.
 change ((30+78)/4) with 27. change ((26+78)/4) with 26.
 split; [destruct (Z.min_spec n 24) as [[L E]|[L E]];rewrite E;destruct (Z_le_gt_dec n 5);nia|].
 split; [destruct (Z.min_spec n 27) as [[L E]|[L E]];rewrite E;destruct (Z_le_gt_dec n 8);nia|].
 destruct (Z.min_spec n 26) as [[L E]|[L E]];rewrite E;
 destruct (Z_le_gt_dec n 2);destruct (Z_le_gt_dec n 11);split;nia.
Qed.
Local Open Scope R_scope.
Definition possible n r :=
 exists u v m, 0<=u<=1 /\ u*u+v*v<=10001/10000 /\ path u v n m r.
Definition punch d := forall x y z a b X Y Z0 n,
 RoryThird.live d x y z -> y< -4584 -> -1<=x-a<=1 -> -1<=z-b<=1 ->
 (0<=n)%Z -> Y<= -4484+IZR (rise 26 n) ->
 (forall r, r=X-a \/ r=a-X \/ r=Z0-b \/ r=b-Z0 -> possible n r) ->
 ~BoxStar.ready X Y Z0.
Lemma punch_block d : room d=true -> punch d.
Proof.
 intros R0 x y z a b X Y Z0 n H A B0 D N V P T.
 pose proof (proj2 (proj2 (room_geometry d R0 _ _ _ H)) A _ _ _ _ _ B0 D T) as G.
 apply BoxStar.exact_target in T. destruct T as [_ [L _]].
 assert (60<=IZR (rise 26 n)) by lra. apply le_IZR in H0.
 apply (proj2 (proj2 (arcs n N))) in H0.
 assert (Q:forall r, possible n r -> r<201).
 { intros r (u&v&m&U&W&J). exact (distance _ _ _ _ _ U W J (proj2 H0)). }
 unfold gap in G. destruct G as [G|[G|[G|G]]];
   apply (Rlt_asym _ _ G);apply Q;apply P;auto.
Qed.
Definition live_release d := forall x f z y Y i j t b,
 RoryThird.live d x f z -> (1<=i)%Z -> (0<=j)%Z -> C.segment (i+j) t b ->
 (30<(t+1) mod 65536)%Z -> 2*(Y-y-2)<=IZR (height i j) ->
 500<Y-f -> -4087<Y /\ -3834<y.
Lemma release_block d : room d=true -> live_release d.
Proof.
 intros R0 x f z y Y i j t b L I J S A V H.
 pose proof (proj1 (room_geometry d R0 _ _ _ L)).
 pose proof (proj1 (proj2 (bounds i j I J (waited _ _ _ S A)))) as G.
 apply IZR_le in G. split;lra.
Qed.

(** A slide rebounding in the finish room. The floor cannot be higher
    than the deck. Grant a landing on the first possible quarter,
    even if no actual floor can intercept that quarter. *)
Local Open Scope Z_scope.
Definition local_gain i j :=
 Z.min 0 (316-4*SkipPin.drop (i-1)-SkipPin.rate (i-1))+2*up i j.
Lemma local_grid :
 forallb (fun a => forallb (fun b =>
   local_gain (Z.of_nat a) (Z.of_nat b)<=?128) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma local_limit i j : 1<=i -> 0<=j -> local_gain i j<=128.
Proof.
 intros I J. pose proof local_grid as F.
 assert (A:1<=clip i<=30 /\ 0<=clip j<=30) by (unfold clip;lia).
 rewrite forallb_forall in F.
 specialize (F (Z.to_nat (clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in F.
 specialize (F (Z.to_nat (clip j)) ltac:(apply in_seq;lia)).
 rewrite !Z2Nat.id in F by lia. apply Z.leb_le in F.
 assert (JJ:clip j<=j) by (unfold clip;lia).
 pose proof (clip_j i j J) as T. unfold height in T.
 unfold local_gain in *. destruct (Z_le_gt_dec i 30).
 - replace (clip i) with i in F by (unfold clip;lia). lia.
 - replace (clip i) with 30 in F by (unfold clip;lia).
   pose proof (clip_i i (clip j) I) as U.
   replace (clip i) with 30 in U by (unfold clip;lia). unfold height in U.
   change (SkipPin.drop (30-1)) with 1434 in *.
   change (SkipPin.rate (30-1)) with 75 in *.
   unfold SkipPin.drop,SkipPin.rate in *.
   replace (i-1<=?19) with false in * by (symmetry;apply Z.leb_gt;lia). lia.
Qed.
Local Open Scope R_scope.
Lemma deck_miss i j X Y Z0 :
 (1<=i)%Z -> (0<=j)%Z -> 4*(Y+4484)<=IZR (local_gain i j) ->
 ~BoxStar.ready X Y Z0.
Proof.
 intros I J V H. apply BoxStar.exact_target in H. destruct H as [_ [L _]].
 pose proof (local_limit _ _ I J) as G. apply IZR_le in G. lra.
Qed.

(** The slide kick has a different timer. The generated guard follows
    an animation setup, calls the unturned update and uses argument 2.
    Check its floor comparison, freefall destination and timer writes. *)
Local Open Scope Z_scope.
Definition kick_timer m timer pos floor setter steer fn :=
 C.matches (C.events (C.writes timer) (fn_body fn)) [-1;0] &&
 match fn_body fn with
 | Ssequence _ (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence (Sset a read)
            (Sset b (Ecast (Ebinop Oadd (Etempvar a' _) (Econst_int one _) _) _)))
          (Sassign dst (Etempvar b' _)))
        (Sifthenelse (Ebinop Ogt (Etempvar b'' _) (Econst_int limit _) _)
          (Ssequence (Sset c p)
            (Ssequence (Sset d f)
              (Sset h (Ecast (Ebinop Ogt
                (Ebinop Osub (Etempvar c' _) (Etempvar d' _) _)
                (Econst_single gap0 _) _) _))))
          (Sset h' (Econst_int zero _))))
      (Sifthenelse (Etempvar h'' _)
        (Ssequence
          (Scall (Some r) (Evar setid _)
             [Etempvar m' _; Econst_int free _; Econst_int arg _])
          (Sreturn (Some (Etempvar r' _)))) Sskip))
    (Ssequence (Scall None (Evar turn _) [Etempvar m'' _]) _)) =>
    Aim1001.member m timer read && Aim1001.member m timer dst &&
    Pos.eqb a a' && Pos.eqb b b' && Pos.eqb b b'' &&
    Landing1494.int_eq one 1 && Landing1494.int_eq limit 30 &&
    Landing1494.yslot m pos p && Aim1001.member m floor f &&
    Pos.eqb c c' && Pos.eqb d d' && Int.eq (Float32.to_bits gap0) (Int.repr 1140457472) &&
    Pos.eqb h h' && Pos.eqb h h'' && Landing1494.int_eq zero 0 &&
    Pos.eqb setid setter && Pos.eqb m m' && Pos.eqb m m'' &&
    Landing1494.int_eq free 16779404 && Landing1494.int_eq arg 2 &&
    Pos.eqb r r' && Pos.eqb turn steer
 | _ => false end.
Module JKick.
Import jp_mario_actions_airborne.
Definition code := kick_timer _m _actionTimer _pos _floorHeight _set_mario_action
  _update_air_without_turn f_act_slide_kick.
End JKick.
Module UKick.
Import us_mario_actions_airborne.
Definition code := kick_timer _m _actionTimer _pos _floorHeight _set_mario_action
  _update_air_without_turn f_act_slide_kick.
End UKick.
Lemma kicks : JKick.code=true /\ UKick.code=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Slide kick starts at +12 and loses two per update. Earliest
    negative post-gravity impact is update 7. Count 30 movements
    after its timer reset. No later movement can raise the maximum. *)
Definition kick_rise n := if n<=?44 then n*(13-n) else -1364-75*(n-44).
Definition kick_apex i :=
 kick_rise (i-1)+79+15*Z.min 75 (2*i-12)-870.
Lemma kick_step n : 0<=n ->
 kick_rise (n+1)=kick_rise n+Z.max (-75) (12-2*n).
Proof.
 intro N. unfold kick_rise. destruct (Z.leb_spec (n+1) 44);
 destruct (Z.leb_spec n 44);destruct (Z.max_spec (-75) (12-2*n)) as [[A MX]|[A MX]];
 rewrite MX;nia.
Qed.
Lemma kick_limit n i : 30<=n -> 7<=i ->
 kick_rise n<= -510 /\ kick_apex i<= -479.
Proof.
 intros N I. unfold kick_apex,kick_rise. split.
 - destruct (Z.leb_spec n 44);nia.
 - pose proof (Z.le_min_r 75 (2*i-12)). pose proof (Z.le_min_l 75 (2*i-12)).
   destruct (Z.leb_spec (i-1) 44);destruct (Z_le_gt_dec i 22);nia.
Qed.

(** Consequences for a launch on any of the last eight triangles.
    Allow two vertical units for projection and accumulated error. *)
Local Open Scope R_scope.
Definition late d := forall id t x y z,
 In id final -> B.decode d (index id)=Some t -> E.projected t x y z ->
 y<= -4034.
Definition last_row d id :=
 match B.decode d (index id) with
 | Some t => (B.high B.y t <=? -4034)%Z
 | _ => false end.
Lemma last_rows :
 forallb (last_row E.jp) final=true /\ forallb (last_row E.us) final=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma last_y d : forallb (last_row d) final=true -> late d.
Proof.
 intros H id t x y z F T P. rewrite forallb_forall in H. specialize (H id F).
 unfold last_row in H. rewrite T in H. apply Z.leb_le in H. apply IZR_le in H.
 destruct (SkipGround.project _ _ _ _ P) as [_ [D _]].
 unfold SkipGround.spans in D. lra.
Qed.
Lemma kick_miss n i X Y Z0 y :
 (30<=n)%Z -> (7<=i)%Z -> y<= -4034 ->
 (Y<=y+2+IZR (kick_rise n) \/ Y<=y+2+IZR (kick_apex i)) ->
 Y<= -4511 /\ ~BoxStar.ready X Y Z0.
Proof.
 intros N I H D. destruct (kick_limit _ _ N I) as [A B0].
 apply IZR_le in A,B0. split; [lra|].
 intro T. apply BoxStar.exact_target in T. destruct T as [_ [L _]]. lra.
Qed.
(** A speed requirement independent of the observed speeds. Grant
    34 on takeoff and two extra horizontal units on each update. *)
Definition reach y z v a i j :=
 (1<=i)%Z /\ (0<=j)%Z /\ (30<=i+j)%Z /\
 exists X Y Z0, BoxStar.ready X Y Z0 /\
 2*(Y-y-2)<=IZR (height i j) /\
 progress Z0<=progress z+34+(v+2)*IZR (i+j)+a/2*IZR (i+j)*(IZR (i+j)+1).
Definition limits := forall y z v a i j, z<= -1300 -> 0<=a<=4/25 ->
 reach y z v a i j ->
 (y<= -3135 -> (i+j<=50)%Z /\ 1183/10<v /\
    (a<=153/1000 -> 1184785/10000<v)) /\
 (y<= -3345 -> (i+j<=48)%Z /\ (a<=153/1000 -> 123814/1000<v)).
Lemma cutoff : limits.
Proof.
 intros y z v a i j Z1 A (I&J&N&X&Y&Z0&T&H&D).
 apply BoxStar.exact_target in T. destruct T as [P [L _]].
 pose proof (needed _ (proj1 (proj2 (BoxStar.outer_ok X Z0 P)))) as Need.
 pose proof (progress_bound z) as W. rewrite Rmax_left in W by lra.
 pose proof (proj1 (bounds i j I J N)) as Q. apply IZR_le in Q.
 rewrite plus_IZR,mult_IZR in Q.
 assert (K:0<=IZR (i+j)) by (apply IZR_le in N;lra).
 assert (M:forall k w b, IZR (i+j)<=k -> a<=b -> 0<=w ->
    (w+2+b/2*(k+1))*k<=6219 -> w<v).
 { intros k w b R0 G U B0. apply Rnot_le_lt. intro S0.
   assert (R1:v+2+a/2*(IZR (i+j)+1)<=w+2+b/2*(k+1)) by nra.
   pose proof (Rmult_le_compat_r _ _ _ K R1) as Product.
   assert (Pos0:0<=w+2+b/2*(k+1)) by nra.
   pose proof (Rmult_le_compat_l _ _ _ Pos0 R0). nra. }
 split; intro Y0.
 - assert (Lt:IZR (i+j)<51) by lra. apply lt_IZR in Lt.
   assert (N0:(i+j<=50)%Z) by lia. split;[exact N0|]. apply IZR_le in N0.
   split;[apply (M 50 _ (4/25))|intro;apply (M 50 _ (153/1000))];lra.
 - assert (Lt:IZR (i+j)<49) by lra. apply lt_IZR in Lt.
   assert (N0:(i+j<=48)%Z) by lia. split;[exact N0|]. apply IZR_le in N0.
   intro. apply (M 48 _ (153/1000));lra.
Qed.
Definition second_block := forall x z m t gx gz f y q a i j,
 small_speed x -> small_speed z -> 100<real32 (speed32 x z) ->
 SlideCarry.small m 1 -> SlideCarry.small t 1 ->
 SlideCarry.small gx 11 -> SlideCarry.small gz 11 -> SlideCarry.dragOK f ->
 y<= -3135 -> q<= -1300 -> 0<=a<=4/25 ->
 ~reach y q (real32 (SlideCarry.second x z m t gx gz f)) a i j.
Lemma capped : second_block.
Proof.
 intros x z m t gx gz f y q a i j X Z0 C0 M T G H F Y Q A P.
 pose proof (SlideCarry.carry_checked _ _ _ _ _ _ _ X Z0 C0 M T G H F).
 destruct (proj1 (cutoff _ _ _ _ _ _ Q A P) Y) as [_ [V _]]. lra.
Qed.
Definition study d := room d=true /\ road d=true /\ late d /\
 flight d /\ punch d /\ live_release d.
Lemma study_ok d : room d=true -> road d=true -> forallb (last_row d) final=true -> study d.
Proof.
 intros R0 D L. exact (conj R0 (conj D (conj (last_y _ L)
   (conj (road_block _ D) (conj (punch_block _ R0) (release_block _ R0)))))).
Qed.
Definition boundary :=
 JP.test=true /\ US.test=true /\ JKick.code=true /\ UKick.code=true /\
 Height1021.JP.timer=true /\ Height1021.US.timer=true /\ C.source /\
 Height868.slide_stores=true /\ AirSteering.air_code=true /\ SlideCarry.boundary /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z ->
   up i (j+1)= (up i j+Z.max (-150) (Z.min 75 (4*i)-8*j))%Z) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> (30<=i+j)%Z ->
   (height i j<= -510)%Z) /\
 (height 15 15= -510)%Z /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> (local_gain i j<=128)%Z) /\
 (forall i j X Y Z0, (1<=i)%Z -> (0<=j)%Z ->
   4*(Y+4484)<=IZR (local_gain i j) -> ~BoxStar.ready X Y Z0) /\
 (forall n, (0<=n)%Z ->
  (rise 20 n<=60 /\ rise 30 n<=128 /\ (60<=rise 26 n <-> 3<=n<=11))%Z) /\
 (forall n i X Y Z0 y, (30<=n)%Z -> (7<=i)%Z -> y<= -4034 ->
  (Y<=y+2+IZR (kick_rise n) \/ Y<=y+2+IZR (kick_apex i)) ->
  Y<= -4511 /\ ~BoxStar.ready X Y Z0) /\
 limits /\ second_block /\ study E.jp /\ study E.us.
Theorem checked : boundary.
Proof.
 destruct terrain as [D [F [R0 S]]]. destruct last_rows as [L W].
 destruct action_checks as [J U]. destruct kicks as [K V].
 destruct Height1021.inputs as [A [B0 _]].
 split; [exact J|]. split; [exact U|]. split; [exact K|]. split; [exact V|].
 split; [exact A|]. split; [exact B0|]. split; [exact C.source_ok|].
 split; [exact Height868.stores_ok|]. split; [exact AirSteering.air_code_ok|].
 split; [exact SlideCarry.checked|]. split; [exact up_step|].
 split; [intros i j I H N; exact (proj1 (proj2 (bounds _ _ I H N)))|].
 split; [reflexivity|]. split; [exact local_limit|]. split; [exact deck_miss|].
 split; [exact arcs|]. split; [exact kick_miss|].
 split; [exact cutoff|]. split; [exact capped|].
 exact (conj (study_ok _ R0 D L) (study_ok _ S F W)).
Qed.
End NearFinish.
Theorem near_finish_checked : NearFinish.boundary.
Proof. exact NearFinish.checked. Qed.
