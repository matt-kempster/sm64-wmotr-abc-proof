(** Slow east-wall retreats after the box break. Keep the original
    pressure invariant and narrow the horizontal ratios at each face.
    Coordinates x,z in this file are the two velocity components. *)
From Coq Require Import Reals ZArith Lra Lia.
From PSS.Proofs Require Import Brush784 HillFuel GlanceExit YawControl.
Import Brush784 YawControl.
Module BrushSlow.
Local Open Scope R_scope.

(** Row n allows a face at least -5500 + 512*n, modulo a half turn.
    Row 21 is checked before rejecting the corresponding face. *)
Definition limit (n:nat) : R :=
 (match n with
 | 0%nat => 52000
 | 1%nat => 57280
 | 2%nat => 62575
 | 3%nat => 67913
 | 4%nat => 73322
 | 5%nat => 78832
 | 6%nat => 84475
 | 7%nat => 90286
 | 8%nat => 96304
 | 9%nat => 102573
 | 10%nat => 109143
 | 11%nat => 116073
 | 12%nat => 123433
 | 13%nat => 131305
 | 14%nat => 139790
 | 15%nat => 149012
 | 16%nat => 159125
 | 17%nat => 170325
 | 18%nat => 182866
 | 19%nat => 197081
 | 20%nat => 213419
 | _ => 232500
 end)/100000.
Definition cap := 1845/100.
Definition fits b c t :=
 (b+5001/100000)*t+351/1000 <=
 c*((1-5001/100000*(b+5001/100000))*t+1049/1000).
Lemma rows n : (n<=20)%nat ->
 1/2<=limit n<=213419/100000 /\ 1/2<=limit (S n) /\
 ((n<=10)%nat -> limit (S n)<=1701/1000) /\
 fits (limit n) (limit (S n)) cap.
Proof.
 intros N. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]]]]]]]]];try lia;
 unfold fits,cap,limit;cbn beta iota;repeat split;try lra;intros;lia.
Qed.

Lemma between b c t :
 1/2<=c -> 0<=t<=cap -> fits b c cap -> fits b c t.
Proof.
 unfold fits,cap. intros L T H.
 destruct (Rle_dec (b+5001/100000) (c*(1-5001/100000*(b+5001/100000)))) as [R|R].
 - pose proof (Rmult_le_compat_r _ _ _ (proj1 T) R). nra.
 - assert (D:c*(1-5001/100000*(b+5001/100000)) <= b+5001/100000) by lra.
   assert (A:0<=1845/100-t) by lra.
   pose proof (Rmult_le_compat_r _ _ _ A D). nra.
Qed.

Lemma narrow x z g i p q n :
 (n<=20)%nat -> 18/10<=z<=184/10 -> -3/100*z<=x<=limit n*z ->
 gravity g i -> HillFuel.turn x z g i p q ->
 p<=limit (S n)*q.
Proof.
 intros N Z0 X [G I] (k&r&f&e&j&T&D&F&E&J&_&P&Q).
 destruct (rows _ N) as (A&B&_&S0).
 set (u:=x+z*k) in *.
 assert (U: -((limit n+5001/100000)*z)<=u<=(limit n+5001/100000)*z)
   by (clear - T Z0 A X;unfold u;nra).
 assert (K: u*k<=5001/100000*((limit n+5001/100000)*z))
   by (clear - T U;destruct (Rle_dec 0 u);nra).
 assert (D0:0<=r) by lra.
 assert (Y: (1-5001/100000*(limit n+5001/100000))*(z*r)<=(z-u*k)*r)
   by (clear - K D0;pose proof (Rmult_le_compat_r _ _ _ D0 K);nra).
 assert (V: u*r+e+g<=limit (S n)*((z-u*k)*r+j+i)).
 { pose proof (between _ _ (z*r) B ltac:(clear - D Z0;unfold cap;nra) S0) as C.
   unfold fits in C.
   clear - E J G I B C U Y D0.
   assert (X0:u*r<=(limit n+5001/100000)*(z*r)) by
    (clear - U D0;pose proof (Rmult_le_compat_r _ _ _ D0 (proj2 U));nra).
   assert (Z1:(1-5001/100000*(limit n+5001/100000))*(z*r)+1049/1000 <=
              (z-u*k)*r+j+i) by lra.
   assert (B0:0<=limit (S n)) by lra.
   pose proof (Rmult_le_compat_l _ _ _ B0 Z1). nra. }
 rewrite P,Q,<-Rmult_assoc. apply Rmult_le_compat_r;lra.
Qed.

Inductive retreat arc : R -> R -> Z -> Prop :=
 | first : forall x z h a, rep h a -> (-5500<=a<=5177)%Z ->
     18/10<=z -> -3/100*z<=x<=52/100*z -> retreat arc x z h
 | brush : forall h x z g i p q s,
     retreat arc x z h -> z<=184/10 -> gravity g i ->
     HillFuel.turn x z g i p q -> -3/100*q<=p -> yaw arc p q s ->
     GlanceExit.glance (-16669) (slide h s) ->
     retreat arc p q (slide h s).

Lemma invariant d arc dirs x z h : data d arc dirs -> retreat arc x z h ->
 sector x z h /\ exists n a, (n<=20)%nat /\ rep h a /\
 (-5500+512*Z.of_nat n<=a<=5177)%Z /\ x<=limit n*z.
Proof.
 intros D H. induction H as [x z h a R L Z0 X|h x z g i p q s _ IH L G T P S0 K].
 - split.
   + split;[assumption|]. split;[lra|].
     exists 0%nat,a. split;[lia|]. split;[assumption|]. split;[lia|].
     unfold m;cbn beta iota;lra.
   + exists 0%nat,a. split;[lia|]. split;[assumption|]. split;[lia|].
     unfold limit;cbn beta iota;lra.
 - destruct IH as (I&n&a&N&H&A&Y).
   pose proof (Brush784.push _ _ _ D h x z g i p q s I ltac:(lra) G T P S0 K) as J.
   split;[exact J|]. destruct J as [Q _]. destruct I as [Z0 [X _]].
   pose proof (narrow _ _ _ _ _ _ n N (conj Z0 L) (conj X Y) G T) as V.
   destruct (angles d arc dirs p q s D ltac:(lra) P S0) as [B [C E]].
   assert (F:(-16384<a-s<16384)%Z).
   { destruct (Nat.le_gt_cases n 10) as [N0|N0];[|lia].
     pose proof (proj1 (proj2 (proj2 (rows _ N))) N0) as Y0.
     specialize (E ltac:(clear - Q V Y0;nra)). lia. }
   pose proof (face_step _ _ _ H F) as R.
   set (b:=(a-Z.min 512 (Z.max (-512) (a-s)))%Z) in *.
   assert (U:(-5500<=b<=5700)%Z) by (unfold b;lia).
   pose proof (east_limit _ _ R U K) as W.
   destruct (Z_le_dec (a+512) b) as [O|O].
   + exists (S n),b. split;[lia|]. split;[assumption|]. split;[lia|assumption].
   + (* A shorter turn puts the face at least at -350. The new
        motion is then in the 0.56 cone, so even row 2 suffices. *)
     assert (A0:(-350<=b /\ s<=5177)%Z) by (unfold b in *;lia).
     exists 2%nat,b. split;[lia|]. split;[assumption|].
     split;[lia|]. unfold limit;cbn beta iota.
     destruct (Rle_dec p (56/100*q));[lra|].
     specialize (C ltac:(lra)). lia.
Qed.

Definition bound arc := forall x z h,
 retreat arc x z h ->
 18/10<=z /\ x<=213419/100000*z /\ (24<=x -> 11245/1000<z).
Lemma slow d arc dirs : data d arc dirs -> bound arc.
Proof.
 intros D x z h R.
 destruct (invariant _ _ _ _ _ _ D R) as ([Z0 _]&n&a&N&_&_&V).
 pose proof (rows _ N) as [A _].
 assert (B:x<=213419/100000*z) by nra. split;[assumption|]. split;[assumption|lra].
Qed.

Definition boundary := bound M.aj /\ bound M.au.
Theorem checked : boundary.
Proof. destruct maps as [J U]. exact (conj (slow _ _ _ J) (slow _ _ _ U)). Qed.
End BrushSlow.
Theorem brush_slow_checked : BrushSlow.boundary.
Proof. exact BrushSlow.checked. Qed.
