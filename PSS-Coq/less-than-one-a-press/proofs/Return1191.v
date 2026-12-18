(** Can a different approach to 1191 move the last 1037 turn to
    the working 1508 return? Use the rounded edge tests, plane and
    single radius-50 push, then bound the signed displacement which
    would be needed in addition to travel along the table direction. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed ChargeLimit T11Ground T11Pair T11Post T11Facing T11Floor
  EastTurn SecondTurn Shortcut1194.
Module Return1191.
Import T11Floor T11Ground T11Pair.
Local Open Scope R_scope.
Local Transparent Float32.sub Float32.cmp Float32.compare.

Lemma minus18 a b : finite32 a -> finite32 b ->
  -262144 <= real32 a - real32 b <= 262144 ->
  finite32 (Float32.sub a b) /\
  -/64 <= real32 (Float32.sub a b) - (real32 a - real32 b) <= /64.
Proof.
  intros A B H. pose proof (ChargeLimit.r18 _ H) as E.
  assert (T : Rabs (rn (real32 a - real32 b)) < huge).
  { apply Rabs_lt.
    assert (L : 500000 < huge) by (change (500000 < 340282366920938463463374607431768211456); lra).
    lra. }
  pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE a b A B) as M.
  fold rn in M. rewrite Rlt_bool_true in M by exact T.
  destruct M as [R [F _]]. split; [exact F|].
  change (real32 (Float32.sub a b) = rn (real32 a - real32 b)) in R.
  rewrite R. exact E.
Qed.

Lemma subtract_exact p q :
  (-8192 <= p <= 8192)%Z -> (-8192 <= q <= 8192)%Z ->
  (-8192 <= p-q <= 8192)%Z ->
  finite32 (Float32.sub (single_int p) (single_int q)) /\
  real32 (Float32.sub (single_int p) (single_int q)) = IZR (p-q).
Proof.
  intros P Q C.
  destruct (exact_int _ P) as [A F]. destruct (exact_int _ Q) as [B G].
  destruct (exact_int _ C) as [V _].
  pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE (single_int p) (single_int q) F G) as M.
  fold rn in M. fold real32 in M. rewrite A,B,<-minus_IZR,<-V,rn_repr,V in M.
  assert (U : -8192 <= IZR (p-q) <= 8192) by (split; apply IZR_le; lia).
  assert (T : Rabs (IZR (p-q)) < huge) by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in M by exact T.
  destruct M as [R [H _]]. split; assumption.
Qed.

Lemma edge_term x (p:Z) t : finite32 x -> finite32 t ->
  (-8192 <= p <= 8192)%Z ->
  -1200 <= IZR p - real32 x <= 1200 ->
  -262000 <= (IZR p - real32 x)*real32 t <= 262000 ->
  -342 <= real32 t <= 342 ->
  let k := Float32.mul (Float32.sub (single_int p) x) t in
  finite32 k /\
  -6 <= real32 k - (IZR p - real32 x)*real32 t <= 6.
Proof.
  intros X T P B C U k.
  destruct (exact_int _ P) as [R F].
  destruct (minus18 _ _ F X ltac:(lra)) as [G D]. rewrite R in D.
  assert (L : -11/2 <= (real32 (Float32.sub (single_int p) x) -
    (IZR p - real32 x))*real32 t <= 11/2) by nra.
  destruct (ChargeLimit.mult _ _ G T ltac:(lra)) as [H W].
  pose proof (ChargeLimit.r18 (real32 (Float32.sub (single_int p) x)*real32 t) ltac:(lra)).
  unfold k. split; [exact H|]. rewrite W. lra.
Qed.

Lemma small_edge p q : finite32 p -> finite32 q ->
  -262144 <= real32 p - real32 q <= 262144 ->
  negb (Float32.cmp Cgt (Float32.sub p q) (single_int 0)) = true ->
  real32 p - real32 q <= /64.
Proof.
  intros P Q H N. destruct (minus18 _ _ P Q H) as [F E].
  apply negb_true_iff in N.
  destruct (exact_int 0 ltac:(lia)) as [R G].
  unfold Float32.cmp, Float32.compare in N.
  rewrite Bcompare_correct in N by assumption.
  apply Rnot_lt_le. intro H1.
  rewrite Rcompare_Gt in N by (fold (real32 (single_int 0)); fold (real32 (Float32.sub p q)); lra).
  discriminate.
Qed.

(** The last two projected determinants sum to 102 * (5272 + z)
    before rounding. Use a loose bound so no exact-edge convention
    or assumption that the input is inside the vertex box is needed. *)
Lemma upper_z z y : finite32 z -> finite32 y ->
  -6000 <= real32 z <= -4800 -> -2500 <= real32 y <= -2000 ->
  edge true (Float32.neg z) y 5614 (-2267) 5272 (-2177) = true ->
  edge true (Float32.neg z) y 5272 (-2177) 5614 (-2369) = true ->
  real32 z < -5271.
Proof.
  intros Zs Y W V E D. unfold edge in E,D. cbv zeta in E,D.
  destruct (subtract_exact 5272 5614 ltac:(lia) ltac:(lia) ltac:(lia)) as [LA A].
  destruct (subtract_exact (-2177) (-2267) ltac:(lia) ltac:(lia) ltac:(lia)) as [LB B].
  destruct (subtract_exact 5614 5272 ltac:(lia) ltac:(lia) ltac:(lia)) as [LC C].
  destruct (subtract_exact (-2369) (-2177) ltac:(lia) ltac:(lia) ltac:(lia)) as [LJ J].
  change (real32 (Float32.sub (single_int 5272) (single_int 5614)) = -342) in A.
  change (real32 (Float32.sub (single_int (-2177)) (single_int (-2267))) = 90) in B.
  change (real32 (Float32.sub (single_int 5614) (single_int 5272)) = 342) in C.
  change (real32 (Float32.sub (single_int (-2369)) (single_int (-2177))) = -192) in J.
  destruct (edge_term y (-2267) (Float32.sub (single_int 5272) (single_int 5614)) Y
    LA
    ltac:(lia) ltac:(lra) ltac:(rewrite A; lra) ltac:(lra)) as [Fa L].
  destruct (edge_term (Float32.neg z) 5614
    (Float32.sub (single_int (-2177)) (single_int (-2267))) (neg_finite _ Zs)
    LB ltac:(lia) ltac:(rewrite neg_value; lra)
    ltac:(rewrite neg_value,B; lra) ltac:(lra)) as [Fb M].
  destruct (edge_term y (-2177) (Float32.sub (single_int 5614) (single_int 5272)) Y
    LC ltac:(lia) ltac:(lra)
    ltac:(rewrite C; lra) ltac:(lra)) as [Fc N].
  destruct (edge_term (Float32.neg z) 5272
    (Float32.sub (single_int (-2369)) (single_int (-2177))) (neg_finite _ Zs)
    LJ ltac:(lia) ltac:(rewrite neg_value; lra)
    ltac:(rewrite neg_value,J; lra) ltac:(lra)) as [Fd O].
  rewrite A in L. rewrite neg_value,B in M. rewrite C in N. rewrite neg_value,J in O.
  pose proof (small_edge _ _ Fa Fb ltac:(lra) E).
  pose proof (small_edge _ _ Fc Fd ltac:(lra) D). lra.
Qed.

Definition corrected p c d :=
  Float32.add p (Float32.mul c (Float32.sub (single_int 50) d)).
Definition query x z y :=
  finite32 x /\ finite32 z /\ finite32 y /\
  0 <= real32 x <= 3000 /\ -6000 <= real32 z <= -4800 /\
  -2500 <= real32 y <= -2000 /\ in_radius (side_distance x z) = true /\
  edge true (Float32.neg z) y 5614 (-2267) 5272 (-2177) = true /\
  edge true (Float32.neg z) y 5272 (-2177) 5614 (-2369) = true.
Lemma single_push x z y : query x z y ->
  let d := side_distance x z in
  real32 (corrected x side_x d) < 1347 /\ real32 (corrected z side_z d) < -5270.
Proof.
  intros [Fx [Fz [Fy [X [Zs [Y [I [E D]]]]]]]] d.
  pose proof (upper_z z y Fz Fy Zs Y E D) as H.
  assert (A : real32 side_x = 12851576/16777216) by reflexivity.
  assert (B : real32 side_z = -10784802/16777216) by reflexivity.
  assert (C : real32 side_o = -8948669/2048) by reflexivity.
  assert (Fa : finite32 side_x) by (vm_compute; reflexivity).
  assert (Fb : finite32 side_z) by (vm_compute; reflexivity).
  assert (Fc : finite32 side_o) by (vm_compute; reflexivity).
  destruct (mul13 _ _ Fa Fx ltac:(rewrite A; lra)) as [Fu [_ U]].
  destruct (mul13 _ _ Fb Fz ltac:(rewrite B; lra)) as [Fv [_ V]].
  rewrite A in U. rewrite B in V.
  destruct (plus13 _ _ Fu Fv ltac:(lra)) as [Fw [_ W]].
  destruct (plus13 _ _ Fw Fc ltac:(lra)) as [Fd [_ L]].
  fold (side_distance x z) in Fd,L. fold d in Fd,L,I.
  unfold in_radius in I. rewrite negb_true_iff,orb_false_iff in I.
  destruct (exact_int (-50) ltac:(lia)) as [Rm Fm].
  destruct (exact_int 50 ltac:(lia)) as [Rp Fp].
  pose proof (T11Facing.no_lt _ _ Fd Fm (proj1 I)).
  pose proof (T11Facing.no_lt _ _ Fp Fd (proj2 I)).
  destruct (T11Post.radius13 d Fd ltac:(lra)) as [Fr Rr].
  destruct (mul13 _ _ Fa Fr ltac:(rewrite A; lra)) as [Fg [_ G]].
  destruct (mul13 _ _ Fb Fr ltac:(rewrite B; lra)) as [Fk [_ K]].
  rewrite A in G. rewrite B in K.
  destruct (plus13 _ _ Fx Fg ltac:(lra)) as [_ [_ P]].
  destruct (plus13 _ _ Fz Fk ltac:(lra)) as [_ [_ Q]].
  unfold corrected. split; lra.
Qed.

(** The working 1189 sector from Shortcut1194 includes -7328 as
    incoming yaw. Allow arbitrary distances and account for every
    intervening push and all rounding in u and v. *)
Definition coast d := forall x z y h a b X Zp t u v,
  query x z y -> (-7666 <= h <= -7058)%Z ->
  Shortcut1194.lookup d h a b ->
  0 <= t -> 1850 <= X -> -5648 <= Zp ->
  let m := side_distance x z in
  X = real32 (corrected x side_x m) - t*real32 a + u ->
  Zp = real32 (corrected z side_z m) - t*real32 b + v ->
  170 < v + 47/43*u.

Lemma coast_checked d : Shortcut1194.tables d -> coast d.
Proof.
  intros [_ [_ [_ [_ [_ [A B]]]]]] x z y h a b X Zp t u v Q H [J K] T P R m M N.
  destruct (single_push _ _ _ Q) as [U V].
  assert (I : (3616 <= Shortcut1194.index h <= 3654)%Z)
    by (unfold Shortcut1194.index; split;
      [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ A J ltac:(lia))
    ltac:(vm_compute; reflexivity)) as L.
  pose proof (Shortcut1194.low _ _ (Shortcut1194.use_sector _ _ _ _ _ _ B K ltac:(lia))
    ltac:(vm_compute; reflexivity)) as O.
  change (-11272192 * /16777216 <= real32 a) in L.
  change (12320768 * /16777216 <= real32 b) in O.
  pose proof (Rmult_le_compat_l t _ _ T L).
  pose proof (Rmult_le_compat_l t _ _ T O).
  unfold m in *. lra.
Qed.

Definition boundary :=
  T11Floor.geometry (gvar_init jp_pss_collision.v_pss_seg7_collision) /\
  T11Floor.geometry (gvar_init us_pss_collision.v_pss_seg7_collision) /\
  (forall x z y, query x z y ->
    let d := side_distance x z in
    real32 (corrected x side_x d) < 1347 /\ real32 (corrected z side_z d) < -5270) /\
  coast T11Facing.jp /\ coast T11Facing.us.
Theorem checked : boundary.
Proof.
  destruct T11Floor.checked as [_ [_ [U [J _]]]].
  exact (conj J (conj U (conj single_push
    (conj (coast_checked _ Shortcut1194.jp_table) (coast_checked _ Shortcut1194.us_table))))).
Qed.
End Return1191.
