(** The last open stretch before an east-wall contact. Distances and
    steering errors are hypotheses on the intervening ground steps.
    There is no minimum advance requirement on the contact itself. *)
From Coq Require Import Reals Lra.
From PSS.Proofs Require Import HillFuel Brush784.
Module BrushEntry.
Local Open Scope R_scope.

Definition change m := 5001/100000*(1+m*m).
Definition lift m := 95/100*(1049/1000-351/1000*m).
Definition cost m := 710*(1-m)*(1-m).

Lemma margin m : 0<=m<=1 ->
 1420*(1-m+change m)*change m*change m <=
 4*(99/100*lift m-1/100*change m).
Proof.
 intros B.
 enough (0<=4*(99/100*lift m-1/100*change m)-
          1420*(1-m+change m)*change m*change m) by lra.
 set (w:=m-2/3).
 assert (H:-2/3<=w<=1/3) by (unfold w;lra).
 set (h:=(4789372505930893260/729000000000000000)+w*((2071084667403059280/729000000000000000)+(-129475154028735180/729000000000000000)*w)).
 set (j:=(4135762245780845820/729000000000000000)+(7977549666815984160/729000000000000000)*w+w*w*h).
 replace (4*(99/100*lift m-1/100*change m)-
          1420*(1-m+change m)*change m*change m) with
   ((42257909506780260/729000000000000000)+(32461520672160720/729000000000000000)*w+w*w*j)
   by (unfold j,h,w,lift,change;field).
 assert (H4:9/2<=h) by (unfold h;nra).
 assert (H2:0<=j).
 { unfold j. pose proof (Rmult_le_compat_l (w*w) _ _ (Rle_0_sqr w) H4).
   nra. }
 apply Rplus_le_le_0_compat;[lra|].
 apply Rmult_le_pos;[apply Rle_0_sqr|assumption].
Qed.

Lemma basic m : 87/1000<=m<=1 ->
 36/1000<=m-change m /\ 5001/100000<=change m /\ 66/100<=lift m.
Proof. unfold change,lift. intros. repeat split;nra. Qed.

Lemma slope m u v g i p q :
 87/1000<=m<=1 -> m*u<=v -> 0<=v ->
 Brush784.gravity g i -> HillFuel.turn u v g i p q -> 0<p ->
 (m-change m)*p+lift m<=q.
Proof.
 intros M S V [G I] (k&r&f&e&j&K&R&F&E&J&_&P&Q) T.
 set (a:=u+v*k) in *.
 destruct (basic _ M) as [D [B C]].
 assert (L: -351/1000<a*r).
 { clear - T P E G F. nra. }
 assert (A: -(351/1000)*change m <=
         (v-a*k)*r-(m-change m)*(a*r)).
 { destruct (Rle_dec 0 a) as [Pa|Na].
   - assert (U:m*a<=(1+5001/100000*m)*v) by
       (unfold a;clear - S K M V;
        pose proof (Rmult_le_compat_l (m*v) _ _ ltac:(nra) (proj2 K));nra).
     assert (W:(m-5001/100000*m*m)*a<=v).
     { pose proof (Rmult_le_compat_l (1-5001/100000*m) _ _ ltac:(lra) U).
       assert (0<=m*m*v) by (apply Rmult_le_pos;[apply Rle_0_sqr|assumption]).
       clear - H H0. nra. }
     assert (X:0<=v-a*k-(m-change m)*a) by
       (clear - W K Pa;unfold change;nra).
     pose proof (Rmult_le_compat_r r _ _ ltac:(lra) X) as W0. clear - W0 B. nra.
   - assert (U:a*r<=0) by nra.
     assert (W:0<=v*r) by nra.
     clear - U W K B L D.
     assert (J0:(a*r)*k<=(a*r)*(-5001/100000)) by nra.
     assert (J1:(a*r)*(m-change m)<=0) by nra.
     clear - W J0 J1 B L. nra. }
 assert (Y:1049/1000-351/1000*m <=
        ((v-a*k)*r+j+i) - (m-change m)*(a*r+e+g)).
 { clear - G I E J A D.
   pose proof (Rmult_le_compat_l (m-change m) (e+g) (351/1000) ltac:(lra) ltac:(lra)).
   clear - H A I J. nra. }
 unfold lift. rewrite P,Q. clear - M Y F.
 pose proof (Rmult_le_compat_l f _ _ ltac:(lra) Y).
 assert (A0:95/100*(1049/1000-351/1000*m)<=f*(1049/1000-351/1000*m))
   by (apply Rmult_le_compat_r;lra).
 clear - H A0. nra.
Qed.


Lemma spent m n p dx :
 87/1000<=m<=1 -> n<m -> 0<p ->
 (m-change m)*p+lift m<=n*p -> 99/100*p-1/100<=dx ->
 cost n<=cost m+dx.
Proof.
 intros M N P T D.
 pose proof (margin m ltac:(lra)) as U.
 destruct (basic _ M) as [A [B C]].
 set (d:=m-n).
 assert (L:0<d) by (unfold d;lra).
 assert (E:lift m<=(change m-d)*p) by (unfold d;nra).
 assert (J:0<change m-d) by (clear - E C P;nra).
 assert (F:cost n-cost m<=1420*(1-m+change m)*d)
   by (unfold cost,d in *;clear - M N J;nra).
 enough (cost n-cost m<=dx) by lra.
 apply Rmult_le_reg_r with (change m-d);[assumption|].
 pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ J) F) as X.
 pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ J) D) as Y.
 assert (V:4*d*(change m-d)<=change m*change m)
   by (clear - L;pose proof (Rle_0_sqr (change m-2*d));unfold Rsqr in *;nra).
 pose proof (Rmult_le_compat_l (1420*(1-m+change m)) _ _ ltac:(lra) V) as W.
 clear - X Y U W L E. nra.
Qed.

(** x0 can be the last open-road location where downhill motion
    dominates eastward motion. We need no history before that. *)
Inductive stretch (x0:R) : R -> R -> R -> Prop :=
 | begin_at : forall u v, x0<= -5870 -> 0<=v -> u<=v -> stretch x0 x0 u v
 | move : forall x u v g i p q y,
     stretch x0 x u v -> Brush784.gravity g i -> HillFuel.turn u v g i p q ->
     0<p -> x<=y -> 99/100*p-1/100<=y-x -> y<= -5870 -> stretch x0 y p q.

Lemma angle x0 x u v : -6461<=x0 -> stretch x0 x u v ->
 x<= -5870 /\ 0<=v /\ exists m, 87/1000<=m<=1 /\ m*u<=v /\ cost m<=x-x0.
Proof.
 intros X H. induction H as [u v Y V U|x u v g i p q y H IH G T P D A Y].
 - split;[assumption|]. split;[assumption|]. exists 1. unfold cost;lra.
 - destruct IH as [_ [V [m [M [S C]]]]].
   pose proof (slope m u v g i p q M S V G T P) as L.
   destruct (basic _ M) as [B [_ F]].
   assert (Q:0<=q) by (clear - P B F L;nra).
   split;[assumption|]. split;[assumption|].
   destruct (Rle_dec (m*p) q) as [K|K].
   + exists m. repeat split;lra.
   + set (n:=q/p).
     assert (E:n*p=q) by (unfold n;field;lra).
     assert (N:n<m) by (clear - E K P;nra).
     rewrite <- E in L.
     pose proof (spent _ _ _ _ M N P L A) as W.
     assert (O:87/1000<=n).
     { assert (J:cost n<=591) by lra. unfold cost in J. clear - J;nra. }
     exists n. repeat split;lra.
Qed.

Definition entry := forall x0 x u v g i p q, -6461<=x0 ->
 stretch x0 x u v -> Brush784.gravity g i -> HillFuel.turn u v g i p q ->
 0<p -> 36/1000*p+66/100<=q /\ (-5950<=x0 -> 59/100*p+66/100<=q).
Lemma check_entry : entry.
Proof.
 intros x0 x u v g i p q X H G T P.
 destruct (angle _ _ _ _ X H) as [Y [V [m [M [S C]]]]].
 pose proof (slope m u v g i p q M S V G T P) as L.
 destruct (basic _ M) as [B [_ F]].
 split;[clear - P B F L;nra|]. intro A.
 assert (R:664/1000<=m) by (unfold cost in C;clear - Y C A;nra).
 assert (U:59/100<=m-change m) by (unfold change;clear - R M;nra).
 clear - U F L P;nra.
Qed.
Definition boundary := Brush784.boundary /\ entry.
End BrushEntry.
Theorem brush_entry_checked : BrushEntry.boundary.
Proof. exact (conj brush784_checked BrushEntry.check_entry). Qed.
