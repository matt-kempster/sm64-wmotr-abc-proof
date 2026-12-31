(** Two potentials for an arbitrary number of sliding movements.
    Used with the map-specific projections and controller calculation in
    ClimbRoute. No assumption on the number of brushes or reflections. *)
From Coq Require Import Reals Lra.
Module ClimbLimit.
Local Open Scope R_scope.

Definition sqpos x := if Rle_dec x 0 then 0 else x*x.
Lemma cost x : 0<=sqpos x.
Proof. unfold sqpos. destruct Rle_dec; nra. Qed.

(** v is the projected velocity before the wall response. f is the
    common loss factor. e includes steering and rounding in this axis. *)
Definition drift w g v := exists e f,
 e<=1/4 /\ 95/100<=f<=1001/1000 /\ v=(w+g+e)*f.
Lemma decrease w g v : drift w g v -> g<= -3/5 -> w<=451/100 ->
 v<= -17/100 \/ v<=w-33/100.
Proof.
 intros (e&f&T&F&E) G U.
 destruct (Rle_dec v (-17/100));[now left|right].
 assert (-1/5<w+g+e) by nra.
 destruct (Rle_dec (w+g+e) 0); nra.
Qed.
Lemma slow u g v : drift u g v -> g<= -23/16 -> u<=9/2 ->
 v<= -2 \/ v<=u-1.
Proof.
 intros (e&f&T&F&E) G U.
 destruct (Rle_dec v (-2));[now left|right].
 assert (-11/5<u+g+e) by nra.
 destruct (Rle_dec (u+g+e) 0); nra.
Qed.

(** d is excess over the inner tolerance of the contact band.
    49/200 is the minimum normal-Y times one quarter. Even a
    cancelled movement can leave the position unchanged. *)
Definition safe d w := 0<=d /\ sqpos (w-1/10)<=64/100*d.
Definition possible d v := d<=4/100+v \/ d<=4/100+49/200*v.
Definition movement d v b :=
 d<=b \/ d-b<=v+1/100 \/ d-b<=98/100*v+1/100.
Lemma wall d w v b :
 safe d w -> (v<= -17/100 \/ v<=w-33/100) ->
 ~possible d v /\ (movement d v b -> 0<=b -> safe b v).
Proof.
 intros [D S] V. unfold sqpos in S. destruct Rle_dec as [L|L].
 - assert (v<= -17/100) by lra.
   split; [unfold possible; lra|]. unfold safe,sqpos.
   destruct Rle_dec; intros; lra.
 - split.
   + unfold possible.
     pose proof (Rle_0_sqr (w-1/10-49/625)) as H.
     pose proof (Rle_0_sqr (w-1/10-8/25)) as K. unfold Rsqr in H,K.
     destruct V; intros [A|A]; nra.
   + intros M B. split;[exact B|]. unfold sqpos.
     destruct Rle_dec as [N|N];[lra|].
     assert (T:v+23/100<=w-1/10) by lra.
     assert (J:(v+23/100)*(v+23/100)<=(w-1/10)*(w-1/10)) by nra.
     unfold movement in M. clear - J S M N. destruct M as [M|[M|M]]; nra.
Qed.

Lemma far d b w : 37<=d -> d-b<=13/2 -> w<=451/100 -> safe b w.
Proof.
 intros. unfold safe,sqpos. destruct Rle_dec;split; nra.
Qed.
Lemma reset d w : 0<=d -> w<=1/10 -> safe d w.
Proof. intros. unfold safe,sqpos. destruct Rle_dec;split;lra. Qed.

(** Allow 1.35 per poll beyond the pre-response uphill component on
    a brush. After separation, allow 0.2. No positive movement is
    charged for a cancelled or a downhill poll. *)
Definition budget c u := sqpos (u+c)/2.
Lemma remaining c u : 0<=budget c u.
Proof. unfold budget. pose proof (cost (u+c)). lra. Qed.
Lemma cap c u : 0<=c -> u<=9/2 -> budget c u<=(9/2+c)*(9/2+c)/2.
Proof. unfold budget,sqpos. destruct Rle_dec; intros; nra. Qed.
Lemma pay c u v delta : 0<=c<=27/20 ->
 (v<= -2 \/ v<=u-1) -> (delta<=0 \/ delta<=v+c) ->
 delta+budget c v<=budget c u.
Proof.
 intros C V D. unfold budget,sqpos.
 destruct (Rle_dec (v+c) 0);destruct (Rle_dec (u+c) 0);
 destruct V;destruct D;try lra;nra.
Qed.
(** Project the sequential steering pair x+t*z, z-t*(x+t*z).
    For the axis (a,b) the quadratic term is -b*z*t*t.
    e includes the other rounding errors expressed before friction. *)
Definition disk x z := x*x+z*z<=81/4.
Definition axis a b := -1<=b<=1 /\ a*a+b*b<=10001/10000.
Lemma projection a b x z : axis a b -> disk x z ->
 -451/100<=a*x+b*z<=451/100 /\ -451/100<=a*z-b*x<=451/100.
Proof.
 intros [_ A] D. unfold disk in D.
 pose proof (Rle_0_sqr (a*z-b*x)) as P. pose proof (Rle_0_sqr (a*x+b*z)) as Q.
 unfold Rsqr in *.
 assert (B:(a*x+b*z)*(a*x+b*z)+(a*z-b*x)*(a*z-b*x)<=10001/10000*(81/4)).
 { replace ( (a*x+b*z)*(a*x+b*z)+(a*z-b*x)*(a*z-b*x)) with
      ((a*a+b*b)*(x*x+z*z)) by ring.
   apply Rmult_le_compat; nra. }
 clear - P Q B. repeat split;nra.
Qed.

Lemma turn w q z b r t :
 -451/100<=w<=451/100 -> -451/100<=q<=451/100 -> -9/2<=z<=9/2 ->
 -1<=b<=1 -> 998/1000<=r<=1002/1000 -> -5001/100000<=t<=5001/100000 ->
 (w+q*t-b*z*(t*t))*r-w<=248/1000.
Proof.
 intros W Q Z0 B R T.
 assert (L:q*t<=22555/100000) by nra.
 assert (J:-9/2<=b*z<=9/2) by nra.
 assert (K:0<=t*t<=2502/1000000) by nra.
 assert (M:-1126/100000<=b*z*(t*t)) by nra.
 assert (N:(w+q*t-b*z*(t*t))*r<=(w+237/1000)*r)
   by (apply Rmult_le_compat_r;lra).
 clear - W R N. nra.
Qed.

Definition update x z gx gz t r f p q :=
 -5001/100000<=t<=5001/100000 /\ 998/1000<=r<=1002/1000 /\
 95/100<=f<=1001/1000 /\ exists ex ez,
 -1/1000<=ex<=1/1000 /\ -1/1000<=ez<=1/1000 /\
 p=((x+z*t)*r+gx+ex)*f /\ q=((z-(x+z*t)*t)*r+gz+ez)*f.

Lemma steering a b x z gx gz t r f p q :
 -1<=a<=1 -> axis a b -> disk x z -> update x z gx gz t r f p q ->
 drift (a*x+b*z) (a*gx+b*gz) (a*p+b*q).
Proof.
 intros A H D [T [R [F [ex [ez [X [Z0 [P Q]]]]]]]].
 destruct (projection a b x z H D) as [I J]. destruct H as [B _].
 assert (Z1:-9/2<=z<=9/2) by (unfold disk in D;nra).
 pose proof (turn _ _ _ _ _ _ I J Z1 B R T) as K.
 exists (((a*x+b*z)+(a*z-b*x)*t-b*z*(t*t))*r-(a*x+b*z)+a*ex+b*ez),f.
 split.
 - assert (a*ex<=1/1000) by nra. assert (b*ez<=1/1000) by nra. lra.
 - split;[exact F|]. rewrite P,Q. ring.
Qed.
End ClimbLimit.
