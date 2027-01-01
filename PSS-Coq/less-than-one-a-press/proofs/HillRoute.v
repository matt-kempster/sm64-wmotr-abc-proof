(** A return can include faster slides, downhill retreats and multiple
    speed-four contacts. The step interface lists the unproved physics
    conditions. In particular, it is not a semantics of every PSS action. *)
From Coq Require Import Arith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround ChargeLimit
 Oblique982 Uphill Plane32 ClimbLimit ClimbBarrier ClimbBand ClimbRoute
 HillPatch HillFuel.
Import PSSMesh ClimbRoute HillFuel HillPatch.
Module HillRoute.
Local Open Scope R_scope.

Definition kinetic a := sq (vx a) (vz a).
Definition total a h := kinetic a + 20*(h+3879).
Definition level a h := -4/10<=y a-h<=4/10.
(** Any movement, including air and action changes, is allowed up to
    this height-dependent horizontal speed. It need not be a slide. *)
Definition fresh a := kinetic a<=20*(-38794/10-y a).
Lemma restart a h : level a h -> fresh a -> total a h<=0.
Proof. unfold level,fresh,total. lra. Qed.
Lemma thresholds a :
 ((y a<= -4390 /\ kinetic a<=10201) \/
  (y a<= -4368 /\ kinetic a<=9604) \/
  (y a<= -4000 /\ kinetic a<=2401) \/
  (y a<= -394099/100 /\ kinetic a<=1225) \/
  (y a<= -3900 /\ kinetic a<=400) \/
  (y a<= -3881 /\ kinetic a<=1601/100)) -> fresh a.
Proof. unfold fresh. intros [V|[V|[V|[V|[V|V]]]]];lra. Qed.

Definition command a gx gz p q :=
 exists m t f r ex ez,
 Oblique982.stick m t f /\ 998/1000<=r<=1002/1000 /\
 -1/1000<=ex<=1/1000 /\ -1/1000<=ez<=1/1000 /\
 let k:=real32 m*real32 t/20 in
 let loss:=real32 (Oblique982.factor m f) in
 let u:=(vx a+vz a*k)*r+ex in
 let v:=(vz a-(vx a+vz a*k)*k)*r+ez in
 sq u v<=kinetic a+4/100 /\ p=(u+gx)*loss /\ q=(v+gz)*loss.
Lemma sticks a gx gz p q : command a gx gz p q ->
 turn (vx a) (vz a) gx gz p q.
Proof.
 intros (m&t&f&r&ex&ez&S&R&X&Z0&V).
 pose proof (Oblique982.friction _ _ _ S) as F.
 destruct S as [_ [B [_ [_ D]]]]. unfold ChargeLimit.squares in D.
 exists (real32 m*real32 t/20),r,(real32 (Oblique982.factor m f)),ex,ez.
 split.
 - assert (-10001/10000<=real32 t<=10001/10000) by nra. nra.
 - split;[exact R|]. split;[nra|]. exact (conj X (conj Z0 V)).
Qed.

(** Height is measured on a continuous surface h, close to the sampled
    height y. A seam or wall may add work up to the amount lost in the
    slide. A response resetting to four is treated separately. *)
Definition residual h j g i p q := 20*(j-h)+2*(g*p+i*q).
Definition response b p q loss :=
 (kinetic b + loss<=sq p q) \/
 (loss<=sq p q /\ kinetic b<=1601/100 /\ exists e,
    near e b /\ w (vx b) (vz b) e<=1/10).
Definition clear_step a h b j g i p q := forall e,
 patch e a -> 0<=gap e a -> w p q e<= -17/100 ->
 vx b=p /\ vz b=q /\ 0<=gap e b /\
 -Rabs p-1/100<=x b-x a<=Rabs p+1/100 /\
 -Rabs q-1/100<=z b-z a<=Rabs q+1/100 /\
 residual h j g i p q<=1/10.
Definition move arc dirs t a h b j :=
 kinetic a<=10201 /\ exists gx gz p q,
 ClimbBarrier.push arc dirs t=Some (gx,gz) /\
 let g:=real32 gx in let i:=real32 gz in
 sq g i<=5 /\ command a g i p q /\
 response b p q (residual h j g i p q+1/10-95/100*sq g i) /\
 clear_step a h b j g i p q.

Definition recent e k a h :=
 live e k /\ (k=0%nat -> total a h<=kinetic a) /\ total a h<=1601/100-INR k*rate e /\
 kinetic a<=radius e k*radius e k /\ w (vx a) (vz a) e<=gate k /\
 0<=gap e a /\ exists X Z0, startbox e X Z0 /\
 -distance e k<=x a-X<=distance e k /\ -distance e k<=z a-Z0<=distance e k.
Definition safe a h := total a h<=0 \/ exists e k, recent e k a h.
Lemma limit_y a h : safe a h -> level a h -> y a<= -7755599/2000.
Proof.
 intros T L0. unfold level in L0.
 assert (B:0<=kinetic a) by (unfold kinetic,sq;nra).
 destruct T as [T|(e&k&_&_&T&_)];unfold total in T;[lra|].
 pose proof (pos_INR k). unfold rate in T. destruct e;lra.
Qed.

Lemma begin_window d a h b j arc dirs t u :
 data d arc dirs -> Plane32.all_faces d -> surface d b u -> level b j ->
 total a h<=0 -> move arc dirs t a h b j -> safe b j.
Proof.
 intros [D _] F S L0 T [K (gx&gz&p&q&_&G&C&R&_)].
 pose proof (cost _ _ _ _ _ _ (sticks _ _ _ _ _ C) K G) as U.
 unfold term in U. change (sq p q-2*(real32 gx*p+real32 gz*q)<=
  kinetic a+1/10-95/100*sq (real32 gx) (real32 gz)) in U.
 unfold response,residual in R. unfold total in T.
 destruct (Rle_dec (total b j) 0) as [Z0|Z0];[left;assumption|].
 unfold total in Z0. destruct R as [R|[R [B (e&N&V)]]];[exfalso;lra|].
 assert (A:0<=kinetic b) by (unfold kinetic,sq;nra).
 assert (Y: -38803/10<=y b<= -38785/10) by (unfold level in L0;lra).
 pose proof (box d b u e D S F Y N) as P.
 right. exists e,0%nat. unfold recent,radius,distance,gate,live,total.
 cbn [INR]. split;[destruct e;lia|].
 split;[intros _;lra|].
 split;[lra|]. split;[lra|]. split;[lra|].
 split;[exact (proj1 N)|]. exists (x b),(z b). split;[exact P|]. split;lra.
Qed.

Lemma away e k a gx gz p q :
 gravity e gx gz -> live e k -> kinetic a<=radius e k*radius e k ->
 w (vx a) (vz a) e<=gate k -> turn (vx a) (vz a) gx gz p q ->
 w p q e<=gate (S k) /\ w p q e<= -17/100.
Proof.
 intros [G _] L0 K V C.
 apply (recoil e k (w (vx a) (vz a) e) (w gx gz e) (w p q e) L0 V);[destruct e;lra|].
 pose proof (fun u v => direction _ _ _ _ _ _ u v (radius e k) C K (proj1 (schedule _ _ L0))) as A.
 destruct e;unfold w,ClimbBand.east,ClimbBand.west.
 - destruct (A (563/580) (137/580) ltac:(unfold ClimbLimit.axis;split;lra) ltac:(lra))
     as (f&F&B). exists f. split;[exact F|]. lra.
 - destruct (A (-964/1003) (-277/1003) ltac:(unfold ClimbLimit.axis;split;lra) ltac:(lra))
     as (f&F&B). exists f. split;[exact F|]. lra.
Qed.

Lemma window d a h b j arc dirs t e k :
 data d arc dirs -> Plane32.all_faces d -> surface d a t -> level a h ->
 recent e k a h -> move arc dirs t a h b j -> safe b j.
Proof.
 intros [D M0] F A H0 I [K (gx&gz&p&q&U&G&C&_&R)].
 assert (L0:safe a h) by (right;exists e,k;exact I).
 pose proof (limit_y _ _ L0 H0) as Y.
 destruct I as (L1&_&J&N&V&B&X&Z0&Box&X0&Z1).
 destruct (schedule _ _ L1) as [Ra [Di _]].
 assert (W0:patch e a).
 { clear - Box X0 Z1 Di. destruct e;unfold patch,startbox in *;repeat split;lra. }
 pose proof (stay d a t e D A F ltac:(lra) W0) as E0. subst t.
 rewrite (M0 e) in U. assert (P:values e=(gx,gz)) by congruence.
 pose proof (slopes e) as S0. rewrite P in S0. cbn [fst snd] in S0.
 pose proof (sticks _ _ _ _ _ C) as C0.
 destruct (away e k a _ _ p q S0 L1 N V C0) as [Gate Out].
 destruct (R e W0 B Out) as (P0&Q0&Gap&DX&DZ&Loss).
 destruct S0 as [_ Sl].
 assert (Speed:sq p q<=radius e (S k)*radius e (S k)).
 { rewrite (proj1 (advance e k)). eapply norm;[exact C0|exact Ra| |exact N|];
    destruct e;unfold rise; try unfold sq; lra. }
 assert (Pay:total b j<=1601/100-INR (S k)*rate e).
 { pose proof (cost _ _ _ _ _ _ C0 K G) as T.
   rewrite S_INR. unfold total,kinetic in J |- *. rewrite P0,Q0.
   unfold term,sq in T. unfold sq in J |- *. unfold residual in Loss.
   clear - T Loss J Sl. destruct e;unfold rate in *;lra. }
 destruct (lt_dec (S k) (if e then 6%nat else 7%nat)) as [L2|L2].
 - right. exists e,(S k). unfold recent. split;[exact L2|]. split;[discriminate|]. split;[exact Pay|].
   unfold kinetic. rewrite P0,Q0. split;[exact Speed|]. split;[exact Gate|]. split;[exact Gap|].
   exists X,Z0. split;[exact Box|]. rewrite (proj2 (advance e k)).
   destruct (travel e k p q Speed) as [TP TQ].
   assert (Rabs p<=radius e (S k)) by (apply Rabs_le;exact TP).
   assert (Rabs q<=radius e (S k)) by (apply Rabs_le;exact TQ).
   split;lra.
 - left. eapply Rle_trans;[exact Pay|]. apply spent. exact L2.
Qed.

(** Any other action may start a new segment at any fresh sample.
    There is no restriction on how many times this happens. *)
Definition above_step d arc dirs a h b j :=
 exists t u, surface d a t /\ surface d b u /\ move arc dirs t a h b j.
Inductive path d arc dirs : sample -> R -> Prop :=
| initial a h : level a h -> fresh a -> path d arc dirs a h
| later a h b j : path d arc dirs a h -> level b j ->
  (fresh b \/ above_step d arc dirs a h b j) -> path d arc dirs b j.

Definition bound d arc dirs := forall a h,
 path d arc dirs a h -> y a<= -7755599/2000.
(** Eliminate h and the entire response history from the falsification
    test. At age zero only the stored vector can receive the reset.
    A later step has already paid at least one unit of the rate. *)
Definition excess a := kinetic a+20*(y a+38794/10).
Definition visible a :=
 y a<= -7755829/2000 /\
 (excess a<=16 \/
   (excess a<=3201/100 /\ kinetic a<=256 /\ exists e, patch e a)).
Lemma sample_test a h : safe a h -> level a h -> visible a.
Proof.
 intros T L. unfold level in L.
 assert (P:0<=kinetic a) by (unfold kinetic,sq;nra).
 unfold visible,excess.
 destruct T as [T|(e&k&Live&Age&Pay&K&_&_&X&Z0&Box&X0&Z1)].
 - unfold total in T. split;[lra|left;lra].
 - destruct (schedule _ _ Live) as [Ra [Di _]].
   assert (W:patch e a).
   { clear - Box X0 Z1 Di. destruct e;unfold patch,startbox in *;repeat split;lra. }
   assert (M:kinetic a<=256) by (clear - K Ra;nra).
   assert (N:0<=INR k) by apply pos_INR.
   unfold total in Age,Pay. split.
   + destruct k as [|k].
     * specialize (Age eq_refl). lra.
     * rewrite S_INR in Pay. pose proof (pos_INR k).
       destruct e;unfold rate in Pay;lra.
   + right. split;[destruct e;unfold rate in Pay;lra|].
     exact (conj M (ex_intro _ e W)).
Qed.
Definition screen d arc dirs := forall a h, path d arc dirs a h -> visible a.
Lemma forever d arc dirs : data d arc dirs -> Plane32.all_faces d -> screen d arc dirs.
Proof.
 intros D F a h P.
 assert (I:safe a h /\ level a h).
 { induction P as [a h L0 R|a h b j P [I L0] L1 R].
   - split;[left;exact (restart _ _ L0 R)|exact L0].
   - split;[|exact L1]. destruct R as [R|(t&u&A&S&R)].
     + left. exact (restart _ _ L1 R).
     + destruct I as [I|(e&k&I)].
       * exact (begin_window d a h b j arc dirs t u D F S L1 I R).
       * exact (window d a h b j arc dirs t e k D F A L0 I R). }
 exact (sample_test a h (proj1 I) (proj2 I)).
Qed.
Lemma original d arc dirs : screen d arc dirs -> bound d arc dirs.
Proof. intros S a h P. pose proof (proj1 (S a h P));lra. Qed.
Definition observable :=
 screen EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 screen EarlyGround.us ClimbBarrier.au ClimbBarrier.du.
Theorem both : observable.
Proof.
 destruct Plane32.checked as [J U].
 exact (conj (forever _ _ _ (proj1 maps) J) (forever _ _ _ (proj2 maps) U)).
Qed.
Definition boundary :=
 Uphill.source=true /\ Oblique982.code=true /\
 bound EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 bound EarlyGround.us ClimbBarrier.au ClimbBarrier.du.
Theorem checked : boundary.
Proof.
 exact (conj Uphill.source_ok (conj Oblique982.code_checked
   (conj (original _ _ _ (proj1 both)) (original _ _ _ (proj2 both))))).
Qed.
End HillRoute.
Theorem hill_route_checked : HillRoute.boundary.
Proof. exact HillRoute.checked. Qed.

Theorem hill_screen_checked : HillRoute.observable.
Proof. exact HillRoute.both. Qed.
