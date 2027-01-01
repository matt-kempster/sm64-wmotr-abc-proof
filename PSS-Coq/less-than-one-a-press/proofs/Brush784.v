(** Motion directed into the east wall after the box break. The normal
    and slope data are taken from the JP and US tables. This is a bound on
    ordinary sliding, not a proof every controller history stays in it. *)
From Coq Require Import List Bool Reals ZArith Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround EastTurn
  SecondTurn YawControl SlideOffset GlanceExit ClimbBarrier ClimbRoute
  BendWest CrestReturn Oblique982 HillFuel HillRoute Uphill.
Import ListNotations PSSMesh SecondTurn YawControl.
Module Brush784.
Module M := ClimbBarrier.
Local Open Scope Z_scope.

Inductive road := FlatSide | Bank | Seam.
Definition target t := match t with
 | FlatSide => BendWest.t1389 | Bank => BendWest.t1404 | Seam => BendWest.t1409 end.
Definition line t := match t with
 | FlatSide => 1389 | Bank => 1404 | Seam => 1409 end.
Definition values t := match t with
 | FlatSide => (word 0, word 1067618598)
 | Bank => (word 1051815948, word 1065810177)
 | Seam => (word 3193320837, word 1066231540) end.
Definition arc_test arc n :=
 let i:=Z.of_nat n in
 match nth_error arc n with
 | Some (Init_int16 v) =>
    let a:=Int.signed v in
    (0<=?a) && (a<=?8192) &&
    ((32<?i) || (a<=?350)) &&
    ((i<?572) || (5177<?a)) &&
    ((i<?600) || (5528<=?a))
 | _ => false end.
Definition data d arc dirs :=
 (forall t, PSSMesh.face d (line t)=Some (target t) /\
  M.push arc dirs (target t)=Some (values t)) /\
 (forall w:bool, EastTurn.yaw d arc (if w then 783 else 784)=Some (-16669)) /\
 forallb (arc_test arc) (seq 0 1025)=true.

(** h is a representative modulo a half turn, since either orientation
    can brush the same wall. *)
Definition rep h a := exists q, h=a+32768*q.
Lemma delta d r : -32768<=d<=32767 -> -16384<r<16384 ->
 (d=r \/ d=r+32768 \/ d=r-32768) ->
 d-adjusted d=Z.min 512 (Z.max (-512) r).
Proof.
 intros D R B. unfold adjusted.
 repeat match goal with
 | |- context[if ?b then _ else _] =>
    let H:=fresh in destruct b eqn:H;
    [rewrite andb_true_iff in H;repeat rewrite Z.ltb_lt in H;
     try rewrite Z.leb_le in H;lia|rewrite andb_false_iff in H;
     repeat rewrite Z.ltb_ge in H;try rewrite Z.leb_gt in H]
 end. lia.
Qed.
Lemma face_step h a s :
 rep h a -> -16384<a-s<16384 ->
 rep (slide h s) (a-Z.min 512 (Z.max (-512) (a-s))).
Proof.
 intros [j J] A. unfold slide.
 destruct (short_spec (h-s)) as [D [k K]].
 pose proof (delta _ _ D A ltac:(lia)) as B.
 destruct (short_spec (s+adjusted (short (h-s)))) as [_ [m L]].
 exists (j+2*k+2*m). lia.
Qed.
Lemma east_limit h a : rep h a -> -5500<=a<=5700 ->
 GlanceExit.glance (-16669) h -> a<=5177.
Proof.
 intros [k K] A H. unfold GlanceExit.glance in H.
 destruct (short_spec (-16669-h)) as [_ [j J]]. lia.
Qed.
Local Transparent Float32.of_bits.
Local Open Scope R_scope.

Definition gravity g i := -21/100<=g<=35/100 /\ 105/100<=i<=1271/1000.
Lemma slopes t : gravity (real32 (fst (values t))) (real32 (snd (values t))).
Proof.
 destruct t.
 - change (gravity 0 (10653990/8388608)). unfold gravity;split;lra.
 - change (gravity (11628556/33554432) (8845569/8388608)). unfold gravity;split;lra.
 - change (gravity (-14038405/67108864) (9266932/8388608)). unfold gravity;split;lra.
Qed.

(** Allow an entire lookup index of error on either side of the
    mathematical ratio. No assumption of continuous angle control. *)
Definition rounded u v n := -v<=1024*u-IZR (Z.of_nat n)*v<=v.
Definition yaw arc p q s :=
 exists (n:nat) v, (n<1025)%nat /\ nth_error arc n=Some (Init_int16 v) /\
 ((-q<=p<=0 /\ rounded (-p) q n /\ s=(-Int.signed v)%Z) \/
  (0<=p<=q /\ rounded p q n /\ s=Int.signed v) \/
  (q<=p /\ rounded q p n /\ s=(16384-Int.signed v)%Z)).
Lemma angles d arc dirs p q s :
 data d arc dirs -> 0<q -> -3/100*q<=p ->
 yaw arc p q s ->
 (-350<=s<=16384)%Z /\
 (56/100*q<p -> (5177<s)%Z) /\
 (p<=1701/1000*q -> (s<=10856)%Z).
Proof.
 intros [_ [_ T]] Q P (n&v&N&L&H).
 rewrite forallb_forall in T. specialize (T n ltac:(apply in_seq;lia)).
 unfold arc_test in T. rewrite L in T. cbn beta iota zeta in T.
 repeat (rewrite andb_true_iff in T || rewrite orb_true_iff in T ||
         rewrite Z.leb_le in T || rewrite Z.ltb_lt in T).
 destruct H as [(A&B&S)|[(A&B&S)|(A&B&S)]];unfold rounded in B.
 - assert (U:(Z.of_nat n<=32)%Z).
   { destruct (Z_le_dec (Z.of_nat n) 32);[assumption|].
     assert (C:(33<=Z.of_nat n)%Z) by lia. apply IZR_le in C. nra. }
   repeat split;intros;try lra;lia.
 - repeat split;try lia. intro F.
   assert (U:(572<=Z.of_nat n)%Z).
   { destruct (Z_le_dec 572 (Z.of_nat n));[assumption|].
     assert (C:(Z.of_nat n<=571)%Z) by lia. apply IZR_le in C. nra. }
   lia.
 - repeat split;try lia. intro F.
   assert (U:(600<=Z.of_nat n)%Z).
   { destruct (Z_le_dec 600 (Z.of_nat n));[assumption|].
     assert (C:(Z.of_nat n<=599)%Z) by lia. apply IZR_le in C. nra. }
   lia.
Qed.

Lemma hard_angle d arc dirs p q s :
 data d arc dirs -> 0<q -> 60/100*q<p -> yaw arc p q s ->
 (5347<=s<=16384)%Z.
Proof.
 intros [_ [_ T]] Q P (n&v&N&L&H).
 rewrite forallb_forall in T. specialize (T n ltac:(apply in_seq;lia)).
 unfold arc_test in T. rewrite L in T. cbn beta iota zeta in T.
 repeat (rewrite andb_true_iff in T || rewrite orb_true_iff in T ||
         rewrite Z.leb_le in T || rewrite Z.ltb_lt in T).
 destruct H as [(A&B&S)|[(A&B&S)|(A&B&S)]];unfold rounded in B.
 - lra.
 - assert (U:(600<=Z.of_nat n)%Z).
   { destruct (Z_le_dec 600 (Z.of_nat n));[assumption|].
     assert (C:(Z.of_nat n<=599)%Z) by lia. apply IZR_le in C. nra. }
   lia.
 - lia.
Qed.


(** The new incoming cuboids already use up the facing allowance. *)
Lemma hard_turn a g i p q :
 6<=ClimbRoute.vz a ->
 ClimbRoute.vz a<=ClimbRoute.vx a<=10*ClimbRoute.vz a ->
 gravity g i -> HillRoute.command a g i p q ->
 0<q /\ 60/100*q<p.
Proof.
 intros Z0 X [G I] C.
 destruct (HillRoute.sticks _ _ _ _ _ C) as (k&r&f&e&j&T&D&F&E&J&_&P&Q).
 set (x:=ClimbRoute.vx a) in *. set (z:=ClimbRoute.vz a) in *.
 set (u:=x+z*k) in *.
 assert (U:94/100*z<=u<=101/10*z) by (unfold u;nra).
 assert (V:49/100*z<=z-u*k<=151/100*z) by (clear - Z0 T U;nra).
 (* Keep the dependence between u and the Z correction. *)
 assert (W:30/100*z<=u-60/100*(z-u*k)) by (clear - Z0 U T;nra).
 assert (L:0<(z-u*k)*r+j+i) by (clear - Z0 V D J I;nra).
 assert (B:60/100*((z-u*k)*r+j+i)<u*r+e+g) by
   (clear - Z0 W D J I G E;nra).
 rewrite P,Q. split;[apply Rmult_lt_0_compat;lra|].
 rewrite <-Rmult_assoc. apply Rmult_lt_compat_r;lra.
Qed.
Definition stop d arc dirs := forall a p q h alpha s t (w:bool) gx gz n,
 (4666<=alpha<=5177)%Z -> rep h alpha ->
 6<=ClimbRoute.vz a ->
 ClimbRoute.vz a<=ClimbRoute.vx a<=10*ClimbRoute.vz a ->
 M.push arc dirs (target t)=Some (gx,gz) ->
 HillRoute.command a (real32 gx) (real32 gz) p q ->
 yaw arc p q s ->
 EastTurn.yaw d arc (if w then 783 else 784)=Some n ->
 passes n (slide h s) /\
 (h=(-27933)%Z -> slide h s=(-27421)%Z /\ short (n-slide h s)=10752%Z).
Lemma terminal d arc dirs : data d arc dirs -> stop d arc dirs.
Proof.
 intros T a p q h alpha s t w gx gz n H L Z0 X V C S W.
 pose proof T as [A [N R]].
 assert (E:values t=(gx,gz)) by (rewrite (proj2 (A t)) in V;congruence).
 pose proof (slopes t) as G. rewrite E in G. cbn [fst snd] in G.
 destruct (hard_turn _ _ _ _ _ Z0 X G C) as [Q P].
 pose proof (hard_angle d arc dirs p q s T Q P S) as B.
 rewrite (N w) in W. inversion W;subst n.
 pose proof (face_step h alpha s L ltac:(lia)) as J.
 replace (alpha-Z.min 512 (Z.max (-512) (alpha-s)))%Z with
   (Z.min (alpha+512) s) in J by lia.
 split.
 - intro K. pose proof (east_limit _ _ J ltac:(lia) K);lia.
 - intro O. subst h. unfold slide.
   destruct (short_spec ((-27933)-s)) as [D [k K]].
   pose proof (delta _ (4835-s)%Z D ltac:(lia) ltac:(lia)) as F.
   destruct (short_spec (s+adjusted (short (-27933-s)))) as [A0 [l B0]].
   assert (P0:short (s+adjusted (short (-27933-s)))=(-27421)%Z) by lia.
   rewrite P0. split;reflexivity.
Qed.

Lemma maps : data EarlyGround.jp M.aj M.dj /\ data EarlyGround.us M.au M.du.
Proof.
 split;unfold data;split.
 - intro t;split.
   + destruct t;vm_compute;reflexivity.
   + apply CrestReturn.same_ok;destruct t;vm_compute;reflexivity.
 - split;[intros []|];vm_compute;reflexivity.
 - intro t;split.
   + destruct t;vm_compute;reflexivity.
   + apply CrestReturn.same_ok;destruct t;vm_compute;reflexivity.
 - split;[intros []|];vm_compute;reflexivity.
Qed.

(** n tracks consecutive updates above the safe tangent-angle limit.
    Each row bounds the ratio of eastward to downhill slide velocity.
    The final row is only an intermediate bound before the facing check. *)
Definition m (n:nat) : R :=
 (match n with
 | 0%nat => 560
 | 1%nat => 627
 | 2%nat => 697
 | 3%nat => 772
 | 4%nat => 852
 | 5%nat => 939
 | 6%nat => 1033
 | 7%nat => 1137
 | 8%nat => 1252
 | 9%nat => 1382
 | 10%nat => 1530
 | 11%nat => 1701
 | 12%nat => 1902
 | 13%nat => 2143
 | 14%nat => 2439
 | 15%nat => 2814
 | 16%nat => 3308
 | 17%nat => 3991
 | 18%nat => 5005
 | 19%nat => 6678
 | 20%nat => 9991
 | _ => 19768
 end)/1000.
Lemma table n : (n<=20)%nat ->
 56/100<=m n<=10 /\ 56/100<=m (S n) /\
 ((n<=10)%nat -> m (S n)<=1701/1000) /\
 (m n+5001/100000)*102+351/1000 <=
 m (S n)*((1-5001/100000*(m n+5001/100000))*102+1049/1000).
Proof.
 intros N. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]];try lia;
 unfold m;cbn beta iota;repeat split;try lra;intros;lia.
Qed.

Lemma interpolate m l t :
 56/100<=l -> 0<=t<=102 ->
 (m+5001/100000)*102+351/1000 <=
 l*((1-5001/100000*(m+5001/100000))*102+1049/1000) ->
 (m+5001/100000)*t+351/1000 <=
 l*((1-5001/100000*(m+5001/100000))*t+1049/1000).
Proof.
 intros L T H.
 destruct (Rle_dec (m+5001/100000) (l*(1-5001/100000*(m+5001/100000)))) as [R|R].
 - pose proof (Rmult_le_compat_r _ _ _ (proj1 T) R). nra.
 - assert (D:l*(1-5001/100000*(m+5001/100000)) <= m+5001/100000) by lra.
   assert (A:0<=102-t) by lra. pose proof (Rmult_le_compat_r _ _ _ A D). nra.
Qed.

Lemma next_ratio x z g i p q n :
 (n<=20)%nat -> 18/10<=z<=101 -> -3/100*z<=x<=m n*z ->
 gravity g i -> HillFuel.turn x z g i p q ->
 18/10<=q /\ p<=m (S n)*q.
Proof.
 intros N Z0 X [G I] (k&r&f&e&j&T&D&F&E&J&_&P&Q).
 destruct (table _ N) as (A&B&_&S0).
 set (u:=x+z*k) in *.
 assert (U: -((m n+5001/100000)*z)<=u<=(m n+5001/100000)*z)
   by (clear - T Z0 A X;unfold u;nra).
 assert (K: u*k<=5001/100000*((m n+5001/100000)*z))
   by (clear - T U;destruct (Rle_dec 0 u);nra).
 assert (D0:0<=r) by lra.
 assert (Y: (1-5001/100000*(m n+5001/100000))*(z*r)<=(z-u*k)*r)
   by (clear - K D0;pose proof (Rmult_le_compat_r _ _ _ D0 K);nra).
 assert (L: 19/10<=(z-u*k)*r+j+i).
 { clear - D I J Z0 K A.
   assert (J0: 49/100*z<=z-u*k) by nra.
   assert (J1:0<=z-u*k) by lra. nra. }
 assert (V: u*r+e+g<=m (S n)*((z-u*k)*r+j+i)).
 { pose proof (interpolate _ _ (z*r) B ltac:(nra) S0) as C.
   clear - E J G I B C U Y D0.
   assert (X0:u*r<=(m n+5001/100000)*(z*r)) by (pose proof (Rmult_le_compat_r _ _ _ D0 (proj2 U));nra).
   assert (Z1:(1-5001/100000*(m n+5001/100000))*(z*r)+1049/1000 <=
              (z-u*k)*r+j+i) by lra.
   assert (B0:0<=m (S n)) by lra.
   pose proof (Rmult_le_compat_l _ _ _ B0 Z1). nra. }
 rewrite P,Q. split.
 - clear - L F. nra.
 - rewrite <-Rmult_assoc. apply Rmult_le_compat_r;lra.
Qed.

Definition sector x z h := 18/10<=z /\ -3/100*z<=x /\
 exists n a, (n<=20)%nat /\ rep h a /\
 (-5500+512*Z.of_nat n<=a<=5177)%Z /\ x<=m n*z.
Lemma sector_bound x z h : sector x z h -> 18/10<=z /\ x<=10*z.
Proof.
 intros (Z0&_&n&a&N&_&_&X).
 pose proof (table _ N) as [B _]. split;[exact Z0|nra].
Qed.

Definition pressure arc :=
 forall h x z g i p q s,
 sector x z h -> z<=101 -> gravity g i ->
 HillFuel.turn x z g i p q -> -3/100*q<=p -> yaw arc p q s ->
 GlanceExit.glance (-16669) (slide h s) ->
 sector p q (slide h s).
Lemma push d arc dirs : data d arc dirs -> pressure arc.
Proof.
 intros D h x z g i p q s (Z0&X&n&a&N&H&A&Y) L G T P S0 K.
 destruct (next_ratio _ _ _ _ _ _ n N (conj Z0 L) (conj X Y) G T) as [Q V].
 destruct (angles d arc dirs p q s D ltac:(lra) P S0) as [B [C E]].
 assert (F:(-16384<a-s<16384)%Z).
 { destruct (Nat.le_gt_cases n 10) as [N0|N0];[|lia].
   pose proof (proj1 (proj2 (proj2 (table _ N))) N0).
   specialize (E ltac:(nra)). lia. }
 pose proof (face_step _ _ _ H F) as R.
 set (b:=(a-Z.min 512 (Z.max (-512) (a-s)))%Z) in *.
 assert (U:(-5500<=b<=5700)%Z) by (unfold b;lia).
 pose proof (east_limit _ _ R U K) as W.
 split;[exact Q|]. split;[exact P|].
 destruct (Z_le_dec s 5177) as [J|J].
 - exists 0%nat,b. split;[lia|]. split;[assumption|].
   split;[lia|]. unfold m;cbn beta iota.
   destruct (Rle_dec p (56/100*q));[lra|].
   specialize (C ltac:(lra)). lia.
 - assert (O:(b=a+512)%Z) by (unfold b in *;lia).
   exists (S n),b. split;[lia|]. split;[assumption|]. split;[lia|assumption].
Qed.

(** Consecutive glances only. Each update keeps the computed vector.
    A missed brush, a speed cap, or a new action can leave this relation.
    The lower bound on p models continued pressure, allowing a little
    more westward motion than the wall's normal requires. *)
Inductive streak arc : R -> R -> Z -> Prop :=
 | start : forall x z h a, rep h a -> (-5500<=a<=5177)%Z ->
     18/10<=z -> -3/100*z<=x<=56/100*z -> streak arc x z h
 | advance : forall h x z g i p q s,
     streak arc x z h -> z<=101 -> gravity g i ->
     HillFuel.turn x z g i p q -> -3/100*q<=p -> yaw arc p q s ->
     GlanceExit.glance (-16669) (slide h s) ->
     streak arc p q (slide h s).

Definition drift arc := forall x z h,
 streak arc x z h -> 18/10<=z /\ x<=10*z.
Lemma continued d arc dirs : data d arc dirs -> drift arc.
Proof.
 intros D x z h H. apply (sector_bound x z h).
 induction H as [x z h a R L Z0 X|h x z g i p q s _ IH Z0 G T P S0 K].
 - split;[assumption|]. split;[lra|].
   exists 0%nat,a. split;[lia|]. split;[assumption|].
   split;[lia|]. unfold m;cbn beta iota;lra.
 - exact (push _ _ _ D h x z g i p q s IH Z0 G T P S0 K).
Qed.

Definition boundary := SlideOffset.boundary /\ Uphill.angles /\
 Oblique982.code=true /\
 data EarlyGround.jp M.aj M.dj /\ data EarlyGround.us M.au M.du /\
 stop EarlyGround.jp M.aj M.dj /\ stop EarlyGround.us M.au M.du /\
 drift M.aj /\ drift M.au.
Theorem checked : boundary.
Proof.
 destruct maps as [J U].
 exact (conj slide_offset_checked (conj Uphill.angles_ok
   (conj Oblique982.code_checked (conj J (conj U
   (conj (terminal _ _ _ J) (conj (terminal _ _ _ U)
   (conj (continued _ _ _ J) (continued _ _ _ U))))))))).
Qed.
End Brush784.
Theorem brush784_checked : Brush784.boundary.
Proof. exact Brush784.checked. Qed.
