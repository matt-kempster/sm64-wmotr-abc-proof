(** A turning stick and a forward stick compete for the same magnitude.
    Certificate for every positive high-speed airborne butt-slide leg
    tested in the direct return to 1033. Position corrections are free.
    The yaw and speed updates must still agree with RorySteering.tick. *)
From Coq Require Import List ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate T11Facing RorySteering Drift.
Import PSSMesh.
Module RailTurn.
Module K := RorySteering.
Module F := T11Facing.
Local Open Scope R_scope.

Inductive leg (table:list init_data) (a:Z) (v:float32) : Z -> Z -> float32 -> Prop :=
| initial : leg table a v 0 a v
| air : forall n b u c w, leg table a v n b u -> K.tick table b u c w ->
    leg table a v (n+1) c w.

Definition radius := 1000001/1000000.
Lemma combine n x z p q :
 0<=n -> x*x+z*z<=radius*n*n -> p*p+q*q<=radius ->
 (x+p)*(x+p)+(z+q)*(z+q)<=radius*(n+1)*(n+1).
Proof.
 intros N A B.
 destruct (Req_dec n 0) as [E|E].
 - subst n. assert (x=0 /\ z=0) by (split;nra).
   destruct H;subst. nra.
 - assert (T:0<n) by lra.
   pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr n) B) as C.
   unfold Rsqr in C.
   pose proof (Rle_0_sqr (x-n*p)) as S.
   pose proof (Rle_0_sqr (z-n*q)) as W.
   unfold Rsqr in S,W.
   assert (V:2*n*(x*p+z*q)<=2*radius*n*n) by nra.
   assert (U:x*p+z*q<=radius*n).
   { apply Rmult_le_reg_l with (2*n);[lra|]. nra. }
   nra.
Qed.

Lemma vector table a v b w :
 K.tables table -> Drift.almost table -> K.tick table a v b w ->
 exists x z, x*x+z*z<=radius /\
 -101/100<=IZR (b-a)-512*x<=101/100 /\
 real32 w<=real32 v-1347/1000+3/2*z.
Proof.
 intros T D (ang&s&c&m&H&V&U&M&L&Y&->).
 destruct (T _ _ _ H) as [_ [_ [C [R _]]]].
 destruct (K.speed_estimate _ _ _ V U M L C R) as [_ [_ B]].
 exists (real32 s*real32 m),(real32 c*real32 m).
 split.
 - pose proof (D _ _ _ H) as I.
   pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr (real32 m)) I) as J.
   unfold Rsqr in J. unfold radius. nra.
 - split; nra.
Qed.

Lemma sum table a v n b w :
 K.tables table -> Drift.almost table -> leg table a v n b w ->
 0<=IZR n /\ exists x z, x*x+z*z<=radius*IZR n*IZR n /\
 -101/100*IZR n<=IZR (b-a)-512*x<=101/100*IZR n /\
 real32 w<=real32 v-1347/1000*IZR n+3/2*z.
Proof.
 intros T D H. induction H as [|n b u c w H [N (x&z&B&Y&V)] P].
 - rewrite Z.sub_diag. split;[lra|]. exists 0,0. repeat split;lra.
 - destruct (vector _ _ _ _ _ T D P) as (p&q&S&R&A).
   rewrite plus_IZR. split;[lra|]. exists (x+p),(z+q).
   split;[exact (combine _ _ _ _ _ N B S)|].
   rewrite minus_IZR in Y,R|-*. split;lra.
Qed.

(** U is an upward-rounded launch speed in thousandths. Turn is a
    lower bound on absolute required yaw AFTER ground steering. *)
Local Open Scope Z_scope.
Definition lateral n turn := Z.max 0 (100*turn-101*n).
Definition forward n U := 301080+1347*n-U.
Definition fails n turn U :=
 0<forward n U /\
 2250000*(1000001*n*n*51200*51200-1000000*lateral n turn*lateral n turn) <
 1000000*51200*51200*forward n U*forward n U.
Local Open Scope R_scope.
Definition rejection table :=
 forall a v n b w turn U,
 leg table a v n b w -> (turn<=Z.abs (b-a))%Z -> 1000*real32 v<=IZR U ->
 fails n turn U -> real32 w < 30108/100.

Lemma sq_bound (x y:R) : 0<=x -> x<=y -> x*x<=y*y.
Proof. intros U V. apply Rmult_le_compat; lra. Qed.

Lemma reject table : K.tables table -> Drift.almost table -> rejection table.
Proof.
 intros T D a v n b w turn U H G V [P E].
 destruct (sum _ _ _ _ _ _ T D H) as [N (x&z&B&Y&A)].
 apply IZR_lt in E,P. rewrite !mult_IZR,!minus_IZR,!mult_IZR in E.
 set (l:=IZR (lateral n turn)) in *.
 set (f:=IZR (forward n U)) in *.
 assert (Q:0<=l /\ l*l<=51200*51200*x*x).
 { unfold l,lateral. destruct (Z_le_gt_dec 0 (100*turn-101*n)) as [S|S].
   - rewrite Z.max_r by lia. split;[apply IZR_le;exact S|].
     apply IZR_le in S. rewrite minus_IZR,!mult_IZR in S|-*.
     destruct (Z_le_gt_dec 0 (b-a)) as [R|R].
     + rewrite Z.abs_eq in G by lia. apply IZR_le in G.
       eapply Rle_trans;[apply sq_bound with (y:=51200*x);lra|]. nra.
     + rewrite Z.abs_neq in G by lia. apply IZR_le in G. rewrite opp_IZR in G.
       eapply Rle_trans;[apply sq_bound with (y:= -51200*x);lra|]. nra.
   - rewrite Z.max_l by lia. split; nra. }
 assert (W:f<=1500*z -> f*f<=2250000*z*z).
 { intro I. pose proof (sq_bound f _ (Rlt_le _ _ P) I). nra. }
 assert (J:f=301080+1347*IZR n-IZR U).
 { unfold f,forward. rewrite minus_IZR,plus_IZR,mult_IZR. reflexivity. }
 unfold radius in B. destruct (Rlt_dec (real32 w) (30108/100)) as [L|L];[exact L|].
 specialize (W ltac:(lra)). nra.
Qed.
Definition boundary := rejection F.jp /\ rejection F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U].
 split;[exact (reject _ (proj1 J) (Drift.almost_ok _ Drift.jp_circle))|
        exact (reject _ (proj1 U) (Drift.almost_ok _ Drift.us_circle))].
Qed.
End RailTurn.
Theorem rail_turn_checked : RailTurn.boundary.
Proof. exact RailTurn.checked. Qed.
