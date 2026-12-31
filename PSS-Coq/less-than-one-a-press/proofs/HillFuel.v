(** A downhill retreat can gain kinetic energy. Track it together with
    height. Leave the normalization error and the displacement across
    a seam or wall explicit. No limit of 4.5 is imposed here. *)
From Coq Require Import Reals Lra Lia.
From PSS.Proofs Require Import ClimbLimit.
Module HillFuel.
Local Open Scope R_scope.

Definition sq x z := x*x+z*z.
Definition term g h p q := sq p q - 2*(g*p+h*q).
Definition turn x z g h p q :=
 exists k r f e j,
 -5001/100000<=k<=5001/100000 /\ 998/1000<=r<=1002/1000 /\
 95/100<=f<=10000015/10000000 /\
 -1/1000<=e<=1/1000 /\ -1/1000<=j<=1/1000 /\
 let a:=(x+z*k)*r+e in let b:=(z-(x+z*k)*k)*r+j in
 sq a b<=sq x z+4/100 /\ p=(a+g)*f /\ q=(b+h)*f.

Lemma pay s a b g h f : sq a b<=s+4/100 -> s<=10201 ->
 sq g h<=5 -> 95/100<=f<=10000015/10000000 ->
 term g h ((a+g)*f) ((b+h)*f)<=s+1/10-95/100*sq g h.
Proof.
 intros V D T F.
 unfold term.
 replace (sq ((a+g)*f) ((b+h)*f)-2*(g*((a+g)*f)+h*((b+h)*f))) with
   (f*sq a b-f*sq g h+f*(f-1)*sq (a+g) (b+h)) by (unfold sq;ring).
 assert (R:0<=sq (a+g) (b+h)<=22000) by
   (pose proof (Rle_0_sqr (a-g));pose proof (Rle_0_sqr (b-h));
    pose proof (Rle_0_sqr (a+g));pose proof (Rle_0_sqr (b+h));
    unfold sq,Rsqr in *;split;lra).
 assert (A:0<=sq a b) by (unfold sq;nra).
 assert (B:0<=sq g h) by (unfold sq;nra).
 assert (K:f*sq a b<=s+56/1000) by nra.
 assert (J:f*(f-1)<=16/10000000) by nra.
 assert (Q:f*(f-1)*sq (a+g) (b+h)<=36/1000) by nra.
 nra.
Qed.
Lemma cost x z g h p q : turn x z g h p q -> sq x z<=10201 -> sq g h<=5 ->
 term g h p q<=sq x z+1/10-95/100*sq g h.
Proof.
 intros (k&r&f&e&j&_&_&F&_&_&N&P&Q) D T. rewrite P,Q.
 exact (pay _ _ _ _ _ _ N D T F).
Qed.

Lemma joint a b g h v u :
 0<=v -> 0<=u -> sq a b<=v*v -> sq g h<=u*u ->
 sq (a+g) (b+h)<=(v+u)*(v+u).
Proof.
 intros V U A G. unfold sq in *.
 assert (Q:(a*g+b*h)*(a*g+b*h)<=v*v*(u*u)).
 { eapply Rle_trans with ((a*a+b*b)*(g*g+h*h)).
   - pose proof (Rle_0_sqr (a*h-b*g)). unfold Rsqr in *. nra.
   - apply Rmult_le_compat;nra. }
 assert (J:a*g+b*h<=v*u) by (pose proof (Rmult_le_pos _ _ V U);nra). nra.
Qed.
Lemma norm x z g h p q R d :
 turn x z g h p q -> 4<=R<=16 -> 1<=d<=2 ->
 sq x z<=R*R -> sq g h<=(d-6/1000)*(d-6/1000) ->
 sq p q<=(R+d)*(R+d).
Proof.
 intros (k&r&f&e&j&_&_&F&_&_&N&P&Q) K L A B. rewrite P,Q.
 pose proof (joint ((x+z*k)*r+e) ((z-(x+z*k)*k)*r+j) g h (R+5/1000) (d-6/1000) ltac:(lra) ltac:(lra)
   ltac:(eapply Rle_trans;[exact N|];nra) B) as D.
 unfold sq in *.
 assert (J:(R+5/1000+(d-6/1000))*f<=R+d) by nra.
 set (a:=(x+z*k)*r+e+g) in *. set (b:=(z-(x+z*k)*k)*r+j+h) in *.
 replace (a*f*(a*f)+b*f*(b*f)) with ((a*a+b*b)*(f*f)) by ring.
 eapply Rle_trans;[apply Rmult_le_compat_r;[nra|exact D]|].
 clear - J L K F.
 replace ((R+5/1000+(d-6/1000))*(R+5/1000+(d-6/1000))*(f*f)) with
  (((R+5/1000+(d-6/1000))*f)*((R+5/1000+(d-6/1000))*f)) by ring.
 apply Rmult_le_compat;nra.
Qed.

Lemma direction x z g h p q a b R :
 turn x z g h p q -> sq x z<=R*R -> 4<=R<=16 ->
 ClimbLimit.axis a b -> -1<=a<=1 ->
 exists f, 95/100<=f<=10000015/10000000 /\
 a*p+b*q<=(a*x+b*z+(a*g+b*h)+56/1000*R+3/1000)*f.
Proof.
 intros (k&r&f&e&j&T&D&F&X&Z0&_&P&Q) N U [B H] A.
 unfold sq in N.
 assert (C:(a*x+b*z)*(a*x+b*z)+(a*z-b*x)*(a*z-b*x)<=10001/10000*(R*R)).
 { replace ((a*x+b*z)*(a*x+b*z)+(a*z-b*x)*(a*z-b*x)) with
    ((a*a+b*b)*(x*x+z*z)) by ring. apply Rmult_le_compat;nra. }
 assert (W:-1001/1000*R<=a*x+b*z<=1001/1000*R /\
           -1001/1000*R<=a*z-b*x<=1001/1000*R).
 { pose proof (Rle_0_sqr (a*x+b*z)) as I. pose proof (Rle_0_sqr (a*z-b*x)) as J.
   unfold Rsqr in *. clear - C U I J. repeat split;nra. }
 assert (Z1:-R<=z<=R) by nra.
 assert (V: forall u v, -1001/1000*R<=u<=1001/1000*R ->
           -1001/1000*R<=v<=1001/1000*R ->
           (u+v*k-b*z*(k*k))*r-u<=56/1000*R).
 { clear - B T Z1 D U. intros u v L M.
   assert (I:v*k<=501/10000*R) by nra.
   assert (J:-R<=b*z<=R) by nra.
   assert (K:0<=k*k<=2502/1000000) by nra.
   assert (Y: -26/10000*R<=b*z*(k*k)) by nra.
   assert (S:(u+v*k-b*z*(k*k))*r<=(u+53/1000*R)*r)
    by (apply Rmult_le_compat_r;lra).
   clear - S L D U. nra. }
 specialize (V _ _ (proj1 W) (proj2 W)).
 exists f. split;[exact F|]. rewrite P,Q.
 replace (a*(((x+z*k)*r+e+g)*f)+b*(((z-(x+z*k)*k)*r+j+h)*f)) with
  (((a*x+b*z+(a*z-b*x)*k-b*z*(k*k))*r+a*e+b*j+(a*g+b*h))*f) by ring.
 apply Rmult_le_compat_r;[lra|].
 assert (a*e<=1/1000) by nra. assert (b*j<=1/1000) by nra. lra.
Qed.

(** Windows lasting six or seven updates. There is no bound on the
    number of times a path may enter these windows. *)
Definition rise (e:bool) := if e then 181/100 else 165/100.
Definition rate (e:bool) := if e then 27/10 else 23/10.
Definition live (e:bool) k := (k < if e then 6 else 7)%nat.
Definition radius e k := 401/100 + INR k*rise e.
Definition distance e k := INR k*(402/100+(1+INR k)*rise e/2).
Definition gate k := match k with
 | 0%nat => 10/100 | 1%nat => -26/100 | 2%nat => -51/100
 | 3%nat => -65/100 | 4%nat => -69/100 | 5%nat => -63/100
 | 6%nat => -48/100 | _ => -20/100 end.
Lemma schedule e k : live e k ->
 4<=radius e k<=16 /\ distance e k<=(if e then 49 else 61) /\
 (gate k+56/1000*radius e k+3/1000-61/100)*(95/100)<=gate (S k) /\
 gate (S k)<= -17/100.
Proof.
 unfold live,radius,distance,rise.
 destruct k as [|[|[|[|[|[|[|k]]]]]]];destruct e;intro T;try lia;
 cbn [INR gate];repeat split;lra.
Qed.
Lemma advance e k :
 radius e (S k)=radius e k+rise e /\
 distance e (S k)=distance e k+radius e (S k)+1/100.
Proof. unfold radius,distance. rewrite S_INR. split;field. Qed.
Lemma spent e k : ~live e k -> 1601/100-INR k*rate e<=0.
Proof.
 unfold live,rate. destruct e;intro T.
 - assert (6<=INR k) by (pose proof (le_INR 6 k ltac:(lia)) as G;cbn [INR] in G;lra). lra.
 - assert (7<=INR k) by (pose proof (le_INR 7 k ltac:(lia)) as G;cbn [INR] in G;lra). lra.
Qed.

Lemma recoil e k v u t : live e k -> v<=gate k -> u<= -61/100 ->
 (exists f,95/100<=f<=10000015/10000000 /\
 t<=(v+u+56/1000*radius e k+3/1000)*f) ->
 t<=gate (S k) /\ t<= -17/100.
Proof.
 intros K V U (f&F&T). destruct (schedule _ _ K) as [_ [_ [A B]]].
 assert (v+u+56/1000*radius e k+3/1000<=0) by lra.
 assert ((v+u+56/1000*radius e k+3/1000)*f<=
   (v+u+56/1000*radius e k+3/1000)*(95/100)) by
   (set (m:=v+u+56/1000*radius e k+3/1000) in *;nra).
 split;lra.
Qed.
Lemma travel e k p q : sq p q<=radius e (S k)*radius e (S k) ->
 -radius e (S k)<=p<=radius e (S k) /\ -radius e (S k)<=q<=radius e (S k).
Proof.
 intro T. unfold sq in T.
 assert (0<=radius e (S k)).
 { unfold radius,rise. pose proof (pos_INR (S k)). destruct e;lra. }
 repeat split;nra.
Qed.
End HillFuel.
