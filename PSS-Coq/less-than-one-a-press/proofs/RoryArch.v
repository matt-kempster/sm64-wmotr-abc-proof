(** Direct downhill braking at two different PSS corners.  We bound
    a flight of grounded quarters by its total signed displacement along
    a fixed heading and its net corrections.  The contact windows are
    hypotheses, including the two wall radii.  No controller is supplied. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed SlideSpeed T11Ground T11Facing EarlyGround Rail1177 Brake868 RoryThird Rory890.
Import PSSMesh ListNotations.

Module RoryArch.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module T := RoryThird.
Local Open Scope Z_scope.

Definition road : triangle :=
 ((2275,-1812,-1477),(1456,-1945,-2810),(1456,-1812,-1477)).
Definition front : triangle :=
 ((1456,-1443,-1668),(1405,-2343,-1668),(1456,-2343,-1668)).
Definition front2 : triangle :=
 ((1456,-1443,-1668),(1405,-1421,-1668),(1405,-2343,-1668)).
Definition side : triangle :=
 ((1456,-2343,-1668),(1456,-1443,-1719),(1456,-1443,-1668)).
Definition mesh d :=
 face d 1220 = Some road /\ face d 1687 = Some front /\
 face d 1688 = Some front2 /\ face d 1689 = Some side /\
 face d 894 = Some T.endface /\ face d 1050 = Some T.rail.
Lemma jp_mesh : mesh E.jp. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma us_mesh : mesh E.us. Proof. vm_compute. repeat split; reflexivity. Qed.

(** The ordinary slide trigger uses the float32 comparison against
    0.9998477f. Discard triangles below the usable level, far downhill,
    or already inside the two projection bounds before computing it. *)
Definition slippery t := Float32.cmp Clt (normal_y (normal t)) (word 1065350661).
Definition shallow p := 25*B.px p - 12*B.z p.
Definition diagonal p := 16*B.px p - 13*B.z p.
Definition roof i := (i =? 1010) || (i =? 1011).
Definition row i t :=
 (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
 (B.high B.z t <? -3000) ||
 ((B.high diagonal t <=? 58747) &&
  (roof i || (B.high shallow t <=? 68455))) || slippery t.
Definition scan d := forallb (fun n =>
 let i := Z.of_nat n in match B.decode d i with
 | Some t => row i t | _ => false end) (seq 0 1126).
Lemma jp_scan : scan E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition start d i x z :=
 exists t x0 y0 z0, (0 <= i < 1126)%Z /\ B.decode d i = Some t /\
 (0 < B.y (normal t))%Z /\ E.projected t x0 y0 z0 /\
 -8191 < y0 /\ -3000 <= z0 /\ slippery t = false /\
 x0-1 <= x <= x0+1 /\ z0-1 <= z <= z0+1.

Definition limits d := forall i x z, start d i x z ->
 16*x-13*z <= 58776 /\ (roof i = false -> 25*x-12*z <= 68492).
Lemma limits_ok d : scan d = true -> limits d.
Proof.
 intros Q i x z (t&x0&y0&z0&I&D&N&(a&b&c&A&M&C&Sum&U&H&V)&Y&Z0&S&X&Z1).
 unfold scan in Q. rewrite forallb_forall in Q.
 specialize (Q (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, D in Q by lia.
 unfold row in Q. rewrite S, orb_false_r, !orb_true_iff, andb_true_iff,
   orb_true_iff, !Z.leb_le, Z.ltb_lt in Q.
 pose proof (B.linear_bounds B.y t _ _ _ A M C Sum) as BY.
 pose proof (B.linear_bounds B.z t _ _ _ A M C Sum) as BZ.
 change (B.value B.px t a b c = x0) in U.
 change (B.value B.y t a b c = y0) in H.
 change (B.value B.z t a b c = z0) in V.
 rewrite H in BY. rewrite V in BZ.
 destruct Q as [[[Q|Q]|Q]|[K W]].
 - lia.
 - apply IZR_le in Q. lra.
 - apply IZR_lt in Q. lra.
 - pose proof (B.linear_bounds diagonal t _ _ _ A M C Sum) as G.
   pose proof (B.linear_bounds shallow t _ _ _ A M C Sum) as L.
   assert (G0:B.value diagonal t a b c = 16*x0-13*z0).
   { rewrite <- U, <- V. destruct t as [[p q] r]. unfold B.value,E.mix,diagonal.
     rewrite !minus_IZR,!mult_IZR. ring. }
   assert (L0:B.value shallow t a b c = 25*x0-12*z0).
   { rewrite <- U, <- V. destruct t as [[p q] r]. unfold B.value,E.mix,shallow.
     rewrite !minus_IZR,!mult_IZR. ring. }
   rewrite G0 in G. rewrite L0 in L. apply IZR_le in K.
   split; [lra|]. intro R0. destruct W as [W|W]; [congruence|].
   apply IZR_le in W. lra.
Qed.

(** Nonnegative lengths absorb speed and floor grade, including changes
    along the route. Each link can also include other net motion.  The
    weighted cost is signed, so helpful and harmful pushes can cancel. *)
Inductive path (a c p q:R) : R -> R -> R -> R -> R -> Prop :=
| still : forall x z, path a c p q x z x z 0
| step : forall x z u v l e f k, path a c p q x z u v k ->
    0 <= l -> path a c p q x z (u+a*l+e) (v+c*l+f) (k+p*e-q*f).

Lemma travel a c p q x z u v k : path a c p q x z u v k ->
 exists d, 0 <= d /\ (p*u-q*v)-(p*x-q*z) = (p*a-q*c)*d + k.
Proof.
 intro P. induction P as [x z|x z u v l e f k _ [d [D H]] L].
 - exists 0. split; [lra|ring].
 - exists (d+l). split; [lra|nra].
Qed.

(** A paired query is at most one radius beyond the Z end. We allow the
    side face to extend down to X 1405 and allow small projection slack.
    The return box allows 0.4 unit on X and 0.7 on Z. *)
Definition radius r := r=24 \/ r=50.
Definition query r x z :=
 radius r /\ 1405 <= x <= 1456+1/20 /\ -2810-r-1/20 <= z <= -2810+1/20.
Definition reset r x z :=
 1456+r-4/10 <= x <= 1456+r+4/10 /\
 -2810+r-7/10 <= z <= -2810+r+1/20.
Definition between a c r s :=
 exists x z u v k, reset r x z /\ path a c 25 12 x z u v k /\
 query s u v /\ -5 <= k.
Lemma next_radius a c r s :
 12*c <= 25*a -> radius r -> between a c r s -> r=24 /\ s=50.
Proof.
 intros H R0 (x&z&u&v&k&X&P&[S Q]&K).
 destruct (travel _ _ _ _ _ _ _ _ _ P) as [l [L D]].
 assert (G:0 <= (25*a-12*c)*l) by nra.
 unfold reset in X. destruct R0, S; lra.
Qed.

Definition triple d := forall i x z a c r s t u v k,
 start d i x z -> roof i = false -> path a c 25 12 x z u v k ->
 k <= 350 -> query r u v -> between a c r s -> ~ between a c s t.
Lemma triple_ok d : limits d -> triple d.
Proof.
 intros H i x z a c r s t u v k S R0 P K [R1 Q] M N.
 destruct (H i x z S) as [_ J]. specialize (J R0).
 destruct (Rle_dec (12*c) (25*a)) as [A|A].
 - destruct (next_radius _ _ _ _ A R1 M) as [_ G].
   destruct M as (?&?&?&?&?&_&_&[S0 _]&_).
   destruct (next_radius _ _ _ _ A S0 N) as [F0 _]. lra.
 - destruct (travel _ _ _ _ _ _ _ _ _ P) as [l [L D]].
   assert (W:(25*a-12*c)*l <= 0) by nra. lra.
Qed.

Definition no_first d := forall i x z a c r u v k,
 start d i x z -> 16*a <= 13*c -> path a c 16 13 x z u v k ->
 k <= 224 -> ~ query r u v.
Lemma no_first_ok d : limits d -> no_first d.
Proof.
 intros H i x z a c r u v k S C P K [_ Q].
 destruct (H i x z S) as [J _].
 destruct (travel _ _ _ _ _ _ _ _ _ P) as [l [L D]].
 assert (W:(16*a-13*c)*l <= 0) by nra. lra.
Qed.

(** Real projection budgets for paths made of the game's binary32
    products, division by four and position addition.  Each coordinate
    may differ from the exact implementation by another 1/4096 in axis.
    A fixed sign includes ordinary backwards travel in the other case. *)
Definition signed (rev:bool) x := if rev then -real32 x else real32 x.
Inductive coast (rev:bool) (a c:float32) :
 nat -> float32 -> float32 -> float32 -> float32 -> Prop :=
| here : forall x z, coast rev a c O x z x z
| move : forall n x z u v g s h j,
    coast rev a c n x z u v ->
    Rail1177.axis u g a s h -> Rail1177.axis v g c s j ->
    small_speed s -> 0 <= signed rev s ->
    coast rev a c (S n) x z h j.

Lemma projection rev a c n x z u v p q :
 0 <= p -> 0 <= q -> coast rev a c n x z u v ->
 exists k, path (signed rev a) (signed rev c) p q
    (real32 x) (real32 z) (real32 u) (real32 v) k /\
    -(p+q)*IZR (Z.of_nat n)/1024 <= k <= (p+q)*IZR (Z.of_nat n)/1024.
Proof.
 intros P Q H. induction H as [x z|n x z u v g s h j _ [k [M K]] X Z0 V A].
 - exists 0. split; [constructor|rewrite Nat2Z.inj_0; lra].
 - pose proof (Rail1177.error _ _ _ _ _ X V) as W.
   pose proof (Rail1177.error _ _ _ _ _ Z0 V) as D.
   destruct X as [_ [_ [G _]]].
   set (l:=real32 g * signed rev s / 4).
   assert (L:0<=l) by (unfold l; nra).
   set (e:=real32 h-real32 u-signed rev a*l).
   set (f:=real32 j-real32 v-signed rev c*l).
   assert (J:-1/1024 <= e <= 1/1024 /\ -1/1024 <= f <= 1/1024).
   { unfold e,f,l,signed in *. destruct rev; split; nra. }
   exists (k+p*e-q*f). split.
   + pose proof (step _ _ _ _ _ _ _ _ l e f _ M L) as U.
     replace (real32 u + signed rev a*l+e) with (real32 h) in U by (unfold e;ring).
     replace (real32 v + signed rev c*l+f) with (real32 j) in U by (unfold f;ring).
     exact U.
   + rewrite Nat2Z.inj_succ, succ_IZR.
     assert (-p/1024 <= p*e <= p/1024) by nra.
     assert (-q/1024 <= q*f <= q/1024) by nra. split; nra.
Qed.

Definition close_pair rev a c r s :=
 exists x z u v n, reset r (real32 x) (real32 z) /\
 coast rev a c n x z u v /\ (n <= 138)%nat /\ query s (real32 u) (real32 v).
Lemma between_ok rev a c r s : close_pair rev a c r s ->
 between (signed rev a) (signed rev c) r s.
Proof.
 intros (x&z&u&v&n&X&P&N&U).
 destruct (projection _ _ _ _ _ _ _ _ 25 12 ltac:(lra) ltac:(lra) P) as [k [C K]].
 exists (real32 x),(real32 z),(real32 u),(real32 v),k.
 assert (L:IZR (Z.of_nat n) <= 138) by (apply IZR_le;lia).
 split; [exact X|]. split; [exact C|]. split; [exact U|lra].
Qed.

Definition ordinary d := forall i x z rev a c n u v r s t,
 start d i (real32 x) (real32 z) -> roof i = false ->
 coast rev a c n x z u v -> (Z.of_nat n <= 9686)%Z ->
 query r (real32 u) (real32 v) -> close_pair rev a c r s ->
 ~ close_pair rev a c s t.
Lemma ordinary_ok d : triple d -> ordinary d.
Proof.
 intros D i x z rev a c n u v r s t S R0 P N V L W.
 destruct (projection _ _ _ _ _ _ _ _ 25 12 ltac:(lra) ltac:(lra) P) as [k [C K]].
 assert (H:IZR (Z.of_nat n) <= 9686) by (apply IZR_le;lia).
 exact (D _ _ _ _ _ _ _ _ _ _ _ S R0 C ltac:(lra) V
   (between_ok _ _ _ _ _ L) (between_ok _ _ _ _ _ W)).
Qed.

(** Check the diagonal family directly in each generated sine table.
    All yaws -25600 .. -22529 at positive speed are covered. *)
Local Open Scope Z_scope.
Definition window k := (2496 <=? k) && (k <=? 2687).
Definition slope (p:init_data * init_data) :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
    match Rail1177.scaled a, Rail1177.scaled c with
    | Some u, Some v => 16*u <=? 13*v
    | _,_ => false end
 | _ => false end.
Fixpoint survey k (tab:list (init_data*init_data)) :=
 match tab with
 | [] => true
 | p::r => (negb (window k) || slope p) && survey (k+1) r
 end.
Lemma jp_survey : survey 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_survey : survey 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick tab i k p : survey k tab = true -> nth_error tab i = Some p ->
 window (k + Z.of_nat i) = true -> slope p = true.
Proof.
 revert i k. induction tab as [|q r IH]; intros [|i] k H T0 W; try discriminate.
 - simpl in T0. inversion T0; subst q. rewrite Z.add_0_r in W.
   apply andb_true_iff in H as [H _]. rewrite W in H. exact H.
 - apply andb_true_iff in H as [_ H].
   replace (k + Z.of_nat (S i)) with (k+1+Z.of_nat i) in W by lia.
   exact (IH _ _ H T0 W).
Qed.

Local Open Scope R_scope.
Definition barred d table := forall i x z b a c n u v r,
 start d i (real32 x) (real32 z) -> (-25600 <= b <= -22529)%Z ->
 Rory890.direction table b a c -> coast false a c n x z u v ->
 (Z.of_nat n <= 7900)%Z -> ~ query r (real32 u) (real32 v).
Lemma barred_ok d table :
 no_first d -> survey 0 (F.dirs table) = true -> barred d table.
Proof.
 intros H G i x z b a c n u v r S Y M P N V.
 unfold Rory890.direction in M.
 assert (W:window (0 + Z.of_nat (Z.to_nat (T.slot b))) = true).
 { unfold window,T.slot. rewrite andb_true_iff,!Z.leb_le.
   destruct (b <? 0)%Z eqn:L; [apply Z.ltb_lt in L|apply Z.ltb_ge in L;lia].
   pose proof (Z.div_mod (65536+b) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (65536+b) 16 ltac:(lia)). lia. }
 pose proof (pick _ _ _ _ G M W) as U. unfold slope in U.
 destruct (Rail1177.scaled a) as [j|] eqn:J; [|discriminate].
 destruct (Rail1177.scaled c) as [l|] eqn:F0; [|discriminate].
 apply Z.leb_le in U. apply IZR_le in U. rewrite !mult_IZR in U.
 assert (T0:16*signed false a <= 13*signed false c).
 { unfold signed. rewrite (Rail1177.scaled_exact _ _ J), (Rail1177.scaled_exact _ _ F0). lra. }
 destruct (projection _ _ _ _ _ _ _ _ 16 13 ltac:(lra) ltac:(lra) P) as [k [C K]].
 assert (L:IZR (Z.of_nat n) <= 7900) by (apply IZR_le;lia).
 exact (H _ _ _ _ _ _ _ _ _ S T0 C ltac:(lra) V).
Qed.

Definition result d table := mesh d /\ limits d /\ triple d /\ no_first d /\
 ordinary d /\ barred d table.
Lemma result_ok d table : mesh d -> scan d = true ->
 survey 0 (F.dirs table) = true -> result d table.
Proof.
 intros M S W. pose proof (limits_ok _ S) as L. pose proof (triple_ok _ L) as T0.
 pose proof (no_first_ok _ L) as F0.
 exact (conj M (conj L (conj T0 (conj F0
  (conj (ordinary_ok _ T0) (barred_ok _ _ F0 W)))))).
Qed.
Definition boundary := result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 exact (conj (result_ok _ _ jp_mesh jp_scan jp_survey)
   (result_ok _ _ us_mesh us_scan us_survey)).
Qed.
End RoryArch.
