(** From the lower air-return test to the next stomach-slide release.
    Uses the oldSpeed/newSpeed renormalization, slope and loss operation.
    The two steering outputs are allowed to vary independently. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require us_mario_actions_moving jp_mario_actions_moving.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData SlideSpeed.
Import ListNotations.
Local Open Scope R_scope.
Module ChargeLimit.

(** Check the exact operations which connect the old speed to the new
    components and finally to the argument of the signed speed store. *)
Definition norm_store (sx sz root out : ident) (s : statement) :=
  match s with
  | Ssequence
    (Ssequence (Sset a (Efield _ x1 _))
    (Ssequence (Sset b (Efield _ x2 _))
    (Ssequence (Sset c (Efield _ z1 _))
    (Ssequence (Sset d (Efield _ z2 _))
      (Scall (Some res) (Evar f _)
        [Ebinop Oadd (Ebinop Omul (Etempvar aa _) (Etempvar bb _) _)
                     (Ebinop Omul (Etempvar cc _) (Etempvar dd _) _) _])))))
    (Sset dst (Etempvar r _)) =>
      Pos.eqb sx x1 && Pos.eqb sx x2 && Pos.eqb sz z1 && Pos.eqb sz z2 &&
      Pos.eqb a aa && Pos.eqb b bb && Pos.eqb c cc && Pos.eqb d dd &&
      Pos.eqb f root && Pos.eqb res r && Pos.eqb out dst
  | _ => false
  end.

Definition renorm_store (field old new : ident) (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ x _))
    (Sassign (Efield _ y _) (Ebinop Odiv
      (Ebinop Omul (Etempvar b _) (Etempvar o _) _) (Etempvar n _) _)) =>
    Pos.eqb x field && Pos.eqb y field && Pos.eqb a b &&
    Pos.eqb old o && Pos.eqb new n
  | _ => false
  end.

Definition slope_store (field accel steep : ident) (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ x _))
    (Ssequence (Sset trig (Ederef _ _))
    (Sassign (Efield _ y _) (Ebinop Oadd (Etempvar aa _)
      (Ebinop Omul (Ebinop Omul (Etempvar c _) (Etempvar d _) _)
        (Etempvar t _) _) _))) =>
    Pos.eqb x field && Pos.eqb y field && Pos.eqb a aa &&
    Pos.eqb accel c && Pos.eqb steep d && Pos.eqb trig t
  | _ => false
  end.

Definition loss_store (field loss : ident) (s : statement) :=
  match s with
  | Ssequence (Sset a (Efield _ x _))
      (Sassign (Efield _ y _) (Ebinop Omul (Etempvar b _) (Etempvar c _) _)) =>
    Pos.eqb x field && Pos.eqb y field && Pos.eqb a b && Pos.eqb loss c
  | _ => false
  end.

Definition checks sx sz x z root old new accel steep loss sliding angle :=
  occurs (norm_store sx sz root old) sliding &&
  occurs (norm_store sx sz root new) sliding &&
  occurs (norm_store x z root steep) angle &&
  forallb (fun field =>
    occurs (renorm_store field old new) sliding &&
    occurs (slope_store field accel steep) angle &&
    occurs (loss_store field loss) angle) [sx;sz].

Module US.
Import us_mario_actions_moving.
Definition code := checks _slideVelX _slideVelZ _x _z _sqrtf _oldSpeed _newSpeed
  _accel _steepness _lossFactor (fn_body f_update_sliding) (fn_body f_update_sliding_angle).
End US.
Module JP.
Import jp_mario_actions_moving.
Definition code := checks _slideVelX _slideVelZ _x _z _sqrtf _oldSpeed _newSpeed
  _accel _steepness _lossFactor (fn_body f_update_sliding) (fn_body f_update_sliding_angle).
End JP.

Inductive side := East | West.
Definition gain side := match side with
  | East => word 1066372184
  | West => word 1068719410
  end.
Definition gain_at d side :=
  match PSSMesh.face d (match side with East => 982 | West => 1131 end) with
  | Some t =>
      let '(x,_,z) := PSSMesh.normal t in
      let coef := FrontData.fac t in
      FrontData.same (Float32.mul (single_int 10)
        (speed32 (FrontData.mul_i coef x) (FrontData.mul_i coef z))) (gain side)
  | None => false
  end.

Definition source := US.code && JP.code &&
  forallb (fun s => gain_at (gvar_init us_pss_collision.v_pss_seg7_collision) s &&
                    gain_at (gvar_init jp_pss_collision.v_pss_seg7_collision) s) [East;West].

Lemma source_checked : source = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rounding x k : - bpow radix2 k <= x <= bpow radix2 k ->
  Rabs (rn x - x) <= /2 * bpow radix2 (FLT_exp (3-128-24) 24 (k + 1)).
Proof.
  intro B. unfold rn. eapply Rle_trans.
  - apply error_le_half_ulp. apply FLT_exp_valid. reflexivity.
  - apply Rmult_le_compat_l; [lra|]. rewrite <- ulp_bpow.
    apply ulp_le.
    + apply FLT_exp_valid. reflexivity.
    + apply FLT_exp_monotone.
    + rewrite (Rabs_right (bpow radix2 k)) by (left; apply bpow_gt_0).
      apply Rabs_le. exact B.
Qed.

Lemma r10 x : -1024 <= x <= 1024 -> -/16384 <= rn x - x <= /16384.
Proof.
  intro B. pose proof (rounding x 10 B) as H.
  change (Rabs (rn x - x) <= /2 * /8192) in H. apply Rabs_le_inv in H. lra.
Qed.

Lemma r18 x : -262144 <= x <= 262144 -> -/64 <= rn x - x <= /64.
Proof.
  intro B. pose proof (rounding x 18 B) as H.
  change (Rabs (rn x - x) <= /2 * /32) in H. apply Rabs_le_inv in H. lra.
Qed.

Lemma r19 x : -524288 <= x <= 524288 -> -/32 <= rn x - x <= /32.
Proof.
  intro B. pose proof (rounding x 19 B) as H.
  change (Rabs (rn x - x) <= /2 * /16) in H. apply Rabs_le_inv in H. lra.
Qed.

Definition squares (u v : R) := u*u + v*v.
Lemma speed_err x z : small_speed x -> small_speed z ->
  let t := real32 (speed32 x z) in
  t <= 730 /\ -/4 <= t*t - squares (real32 x) (real32 z) <= /4.
Proof.
  intros X Zs t.
  destruct (sq_correct _ X) as [_ [Mx Bx]].
  destruct (sq_correct _ Zs) as [_ [Mz Bz]].
  unfold t, squares. rewrite (speed_formula _ _ X Zs).
  rewrite <- Mx, <- Mz.
  destruct X as [_ X]. destruct Zs as [_ Zs].
  pose proof (r18 (real32 x * real32 x) ltac:(nra)) as Ex.
  pose proof (r18 (real32 z * real32 z) ltac:(nra)) as Ez.
  rewrite <- Mx in Ex. rewrite <- Mz in Ez.
  set (a := real32 (Float32.mul x x) + real32 (Float32.mul z z)).
  pose proof (r19 a ltac:(unfold a; lra)) as Ea.
  destruct (exact_int 0 ltac:(lia)) as [E0 _].
  assert (L : 0 <= rn a).
  { rewrite <- E0 at 1. rewrite <- rn_repr. apply rn_le. unfold a. lra. }
  assert (U : rn a <= 524289) by (unfold a in *; lra).
  pose proof (Rsqr_sqrt (rn a) L) as Q. unfold Rsqr in Q.
  pose proof (sqrt_pos (rn a)).
  assert (R : 0 <= sqrt (rn a) <= 725) by nra.
  pose proof (r10 (sqrt (rn a)) ltac:(lra)) as E.
  assert (P : -/8 <= rn (sqrt (rn a))*rn (sqrt (rn a)) - sqrt (rn a)*sqrt (rn a) <= /8).
  { nra. }
  unfold a in *. lra.
Qed.

Lemma notzero x : real32 x <> 0 -> finite32 x.
Proof. destruct x; try reflexivity; intros H; exfalso; apply H; reflexivity. Qed.

Lemma mult x y : finite32 x -> finite32 y ->
  -262144 <= real32 x * real32 y <= 262144 ->
  finite32 (Float32.mul x y) /\
  real32 (Float32.mul x y) = rn (real32 x * real32 y).
Proof.
  intros Fx Fy B.
  pose proof (Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE x y) as M.
  fold rn in M. fold real32 in M.
  assert (T : Rabs (rn (real32 x * real32 y)) < huge).
  { apply Rabs_lt. pose proof (r18 _ B).
    assert (500000 < huge) by (change (500000 < 340282366920938463463374607431768211456); lra).
    lra. }
  rewrite Rlt_bool_true in M by exact T. destruct M as [R [F _]].
  unfold finite32 in Fx, Fy. rewrite Fx, Fy in F. split; [exact F|exact R].
Qed.

Definition normed (old new v : float32) :=
  Float32.div (Float32.mul v old) new.

Lemma normed_err old new v : 0 < real32 old <= 401 -> 300 <= real32 new <= 730 ->
  small_speed v ->
  let w := normed old new v in
  finite32 w /\ -1/10 <= real32 w * real32 new - real32 v * real32 old <= 1/10.
Proof.
  intros O N [Fv V] w.
  assert (B : -206000 <= real32 v * real32 old <= 206000) by nra.
  destruct (mult v old Fv (notzero old ltac:(lra)) ltac:(lra)) as [Fm M].
  pose proof (r18 (real32 v * real32 old) ltac:(lra)) as D. rewrite <- M in D.
  set (p := Float32.mul v old) in *.
  assert (Z : real32 new <> 0) by lra.
  set (q := real32 p / real32 new).
  assert (Q : q * real32 new = real32 p) by (unfold q; field; assumption).
  assert (L : -1024 <= q <= 1024) by nra.
  pose proof (r10 _ L) as E.
  pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new Z) as J.
  fold rn in J. fold real32 in J. fold q in J.
  assert (T : Rabs (rn q) < huge) by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in J by exact T.
  destruct J as [I [G _]].
  change (real32 w = rn q) in I.
  split; [exact (eq_trans G Fm)|]. rewrite I. nra.
Qed.

Definition disc (x z r : R) :=
  forall u v : R, squares u v <= 1 -> u*x + v*z <= r.

Lemma disc_of x z r : 0 <= r -> squares x z <= r*r -> disc x z r.
Proof.
  unfold disc, squares. intros R B u v D.
  assert (A : (u*x+v*z)*(u*x+v*z) <= (u*u+v*v)*(x*x+z*z)).
  { pose proof (Rle_0_sqr (u*z-v*x)). unfold Rsqr in *. nra. }
  assert ((u*u+v*v)*(x*x+z*z) <= 1*(x*x+z*z)).
  { apply Rmult_le_compat_r; nra. }
  nra.
Qed.

Lemma disc_inv x z r : disc x z r -> squares x z <= r*r.
Proof.
  unfold disc. intro D.
  destruct (Req_dec (squares x z) 0) as [E|E]; [rewrite E; nra|].
  assert (B : 0 < squares x z) by (unfold squares in *; nra).
  pose proof (sqrt_lt_R0 _ B) as U.
  pose proof (Rsqr_sqrt _ (Rlt_le _ _ B)) as V. unfold Rsqr in V.
  set (a := sqrt (squares x z)) in *.
  assert (J : squares (x/a) (z/a) <= 1).
  { apply Req_le. transitivity (squares x z / (a*a)).
    - unfold squares. field. lra.
    - rewrite <- V. field. lra. }
  specialize (D _ _ J).
  assert (R : x/a*x + z/a*z = a).
  { transitivity (squares x z / a).
    - unfold squares. field. lra.
    - rewrite <- V. field. lra. }
  nra.
Qed.

Lemma perturbed u v x z : squares u v <= 1 ->
  -1/10 <= x <= 1/10 -> -1/10 <= z <= 1/10 -> u*x+v*z <= 1/5.
Proof.
  unfold squares. intros A B C.
  assert (-1 <= u <= 1 /\ -1 <= v <= 1) by nra. nra.
Qed.

Lemma normed_disc old x z :
  0 < real32 old <= 401 -> small_speed x -> small_speed z ->
  300 <= real32 (speed32 x z) ->
  let a := normed old (speed32 x z) x in let b := normed old (speed32 x z) z in
  finite32 a /\ finite32 b /\ disc (real32 a) (real32 b) (real32 old + 14/10000).
Proof.
  intros O X Zs L a b.
  destruct (speed_err _ _ X Zs) as [U E].
  destruct (normed_err old (speed32 x z) x O (conj L U) X) as [Fa Ea].
  destruct (normed_err old (speed32 x z) z O (conj L U) Zs) as [Fb Eb].
  split; [exact Fa|]. split; [exact Fb|].
  fold a in Ea. fold b in Eb. set (n := real32 (speed32 x z)) in *.
  assert (D : disc (real32 x) (real32 z) (n+5/10000)).
  { apply disc_of; nra. }
  intros u v W. specialize (D u v W).
  pose proof (perturbed _ _ _ _ W Ea Eb) as K.
  pose proof (Rmult_le_compat_r (real32 old) _ _ (Rlt_le _ _ (proj1 O)) D) as R.
  apply Rmult_le_reg_r with n; [lra|]. lra.
Qed.

Definition gain_cap s := match s with East => 11215/10000 | West => 14013/10000 end.
Lemma gain_ok s : finite32 (gain s) /\ 0 <= real32 (gain s) <= gain_cap s /\
  1 <= gain_cap s <= 2.
Proof.
  split; [destruct s; vm_compute; reflexivity|].
  destruct s; unfold gain_cap.
  - change (0 <= 9407576 * /8388608 <= 11215/10000 /\ 1 <= 11215/10000 <= 2). lra.
  - change (0 <= 11754802 * /8388608 <= 14013/10000 /\ 1 <= 14013/10000 <= 2). lra.
Qed.

Definition accelerate s loss trig a :=
  Float32.mul (Float32.add a (Float32.mul (gain s) trig)) loss.

Lemma accel_err s loss trig a :
  finite32 loss -> 0 <= real32 loss <= 1 ->
  finite32 trig -> -2 <= real32 trig <= 2 ->
  finite32 a -> -402 <= real32 a <= 402 ->
  let w := accelerate s loss trig a in
  small_speed w /\
  -2/10000 <= real32 w - (real32 a + real32 (gain s) * real32 trig) * real32 loss <= 2/10000.
Proof.
  intros Fl L Ft T Fa A w.
  destruct (gain_ok s) as [Fg [B K]].
  destruct (mult _ _ Fg Ft ltac:(nra)) as [Fp P].
  pose proof (r10 (real32 (gain s) * real32 trig) ltac:(nra)) as R. rewrite <- P in R.
  assert (Y : -5 <= real32 (Float32.mul (gain s) trig) <= 5) by nra.
  destruct (add_small _ _ 1 Fa Fp ltac:(lia) ltac:(pose proof huge_size; lra)) as [Fu [U _]].
  pose proof (r10 (real32 a + real32 (Float32.mul (gain s) trig)) ltac:(lra)) as E.
  rewrite <- U in E.
  set (u := Float32.add a (Float32.mul (gain s) trig)) in *.
  assert (W : -410 <= real32 u * real32 loss <= 410) by nra.
  destruct (mult _ _ Fu Fl ltac:(lra)) as [Fw H].
  pose proof (r10 (real32 u * real32 loss) ltac:(lra)) as D.
  rewrite <- H in D.
  change (-/16384 <= real32 w - real32 u * real32 loss <= /16384) in D.
  split; [split; [exact Fw|lra]|].
  nra.
Qed.

Definition release s x z a b si co loss :=
  let old := speed32 x z in let new := speed32 a b in
  speed32 (accelerate s loss si (normed old new a))
          (accelerate s loss co (normed old new b)).

Definition regular x z a b si co loss :=
  0 < real32 (speed32 x z) /\
  small_speed a /\ small_speed b /\ 300 <= real32 (speed32 a b) /\
  finite32 si /\ finite32 co /\ squares (real32 si) (real32 co) <= 10001/10000 /\
  finite32 loss /\ 0 <= real32 loss <= 1.

Lemma accel_disc s loss si co a b t :
  finite32 loss -> 0 <= real32 loss <= 1 ->
  finite32 si -> finite32 co -> squares (real32 si) (real32 co) <= 10001/10000 ->
  finite32 a -> finite32 b -> disc (real32 a) (real32 b) t -> 0 <= t <= 402 ->
  let x := accelerate s loss si a in let z := accelerate s loss co b in
  small_speed x /\ small_speed z /\ disc (real32 x) (real32 z) (t + gain_cap s + 6/10000).
Proof.
  intros Fl L Fi Fc Tr Fa Fb D T x z.
  pose proof (disc_inv _ _ _ D) as J.
  assert (Q : -402 <= real32 a <= 402 /\ -402 <= real32 b <= 402)
    by (unfold squares in J; nra).
  assert (K : -2 <= real32 si <= 2 /\ -2 <= real32 co <= 2)
    by (unfold squares in Tr; nra).
  destruct (accel_err s _ _ _ Fl L Fi (proj1 K) Fa (proj1 Q)) as [X Bx].
  destruct (accel_err s _ _ _ Fl L Fc (proj2 K) Fb (proj2 Q)) as [Zs Bz].
  split; [exact X|]. split; [exact Zs|].
  fold x in Bx. fold z in Bz.
  intros u v U. specialize (D u v U).
  assert (R : u*real32 si+v*real32 co <= 10001/10000).
  { apply disc_of; lra. }
  destruct (gain_ok s) as [_ [G H]].
  assert (P : u*(real32 a+real32 (gain s)*real32 si)
             +v*(real32 b+real32 (gain s)*real32 co) <= t+gain_cap s+2/10000) by nra.
  assert (M : -1 <= u <= 1 /\ -1 <= v <= 1) by (unfold squares in U; nra).
  assert (W : (u*(real32 a+real32 (gain s)*real32 si)
             +v*(real32 b+real32 (gain s)*real32 co))*real32 loss <= t+gain_cap s+2/10000) by nra.
  nra.
Qed.

Lemma final_bound s x z a b si co loss :
  regular x z a b si co loss -> real32 (speed32 x z) <= 401 ->
  real32 (release s x z a b si co loss) < real32 (speed32 x z) + gain_cap s + 25/10000 \/
  real32 (release s x z a b si co loss) < 300.
Proof.
  intros [O [A [B [N [Fi [Fc [Tr [Fl L]]]]]]]] U.
  destruct (normed_disc _ _ _ (conj O U) A B N) as [Fa [Fb D]].
  destruct (accel_disc s _ _ _ _ _ _ Fl L Fi Fc Tr Fa Fb D ltac:(lra)) as [X [Zs R]].
  pose proof (disc_inv _ _ _ R) as G.
  destruct (speed_err _ _ X Zs) as [_ E].
  fold (release s x z a b si co loss) in E.
  set (q := real32 (release s x z a b si co loss)) in *.
  destruct (Rlt_dec q 300) as [Y|Y]; [now right|left].
  pose proof (proj2 (proj2 (gain_ok s))). nra.
Qed.

Definition upper_x (s : PSSMesh.site) (c : PSSGround.section) :=
  if Z.eqb (PSSGround.boundary c) (-1728) then true else
  Float32.cmp Clt (PSSGround.candidate c) (word 1128873984).

(** A direct near-edge departure on the five short sites can reach 309
    only with a very large sideways component, even with no air hypothesis. *)
Definition short_demand :=
  forall s c x v, In (s,c) PSSGround.rows -> PSSGround.boundary c <> (-1728)%Z ->
  finite32 x -> finite32 v -> 0 <= real32 v ->
  PSSGround.within c (PSSGround.grade s) v ->
  309 <= real32 (speed32 x (PSSGround.dir c v)) -> 234 < Rabs (real32 x).

Lemma demand_checked : short_demand.
Proof.
  intros s c x v H K X V P W T.
  assert (G : forallb (fun r => upper_x (fst r) (snd r)) PSSGround.rows = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in G. specialize (G _ H).
  cbn [fst snd] in G. unfold upper_x in G.
  apply Z.eqb_neq in K. rewrite K in G.
  pose proof (proj2 PSSGround.bounds _ H) as B. unfold PSSGround.row_bound in B.
  destruct B as [F [_ [_ [_ M]]]].
  specialize (M _ V W).
  assert (C : finite32 (word 1128873984)) by (vm_compute; reflexivity).
  apply (proj1 (lt_float _ _ F C)) in G.
  assert (J : real32 (word 1128873984) = 20125/100).
  { change (13189120 * /65536 = 20125/100). lra. } rewrite J in G.
  assert (D : small_speed (PSSGround.dir c v)).
  { unfold PSSGround.dir, small_speed. destruct (PSSGround.increasing c).
    - split; [exact V|lra].
    - split; [now apply neg_finite|]. rewrite neg_value. lra. }
  apply Rnot_le_lt. intro A. apply Rabs_le_inv in A.
  assert (S : small_speed x) by (split; [exact X|lra]).
  destruct (speed_err x _ S D) as [_ E].
  unfold squares, PSSGround.dir in *. destruct (PSSGround.increasing c);
    try rewrite neg_value in E; nra.
Qed.

Definition reset x z := finite32 x /\ finite32 z /\ 0 <= real32 z /\ passes Lower z = true.

Lemma old_limits x z : reset x z -> Rabs (real32 x) <= 10 ->
  real32 (speed32 x z) <= 400126/1000 /\
  (Rabs (real32 x) <= 1 -> real32 (speed32 x z) <= 400002/1000).
Proof.
  intros [Fx [Fz [N P]]] R.
  destruct (axis_speed_maximum Lower) as [_ [_ [_ A]]].
  specialize (A _ Fz P). unfold ceiling in A.
  apply Rabs_le_inv in R.
  assert (X : small_speed x) by (split; [exact Fx|lra]).
  assert (Zs : small_speed z) by (split; [exact Fz|lra]).
  pose proof (speed_err x z X Zs) as E.
  cbn zeta in E. unfold squares in E.
  split; [nra|]. intro B. apply Rabs_le_inv in B. nra.
Qed.

Definition narrow s := match s with East => 401126/1000 | West => 401406/1000 end.
Definition wide s := match s with East => 401250/1000 | West => 401530/1000 end.
Definition release_limits :=
  forall s x z a b si co loss, reset x z -> Rabs (real32 x) <= 10 ->
    regular x z a b si co loss ->
    let m := real32 (release s x z a b si co loss) in
    m < wide s /\ (Rabs (real32 x) <= 1 -> m < narrow s).
Lemma release_checked : release_limits.
Proof.
  intros s x z a b si co loss H T D m.
  destruct (old_limits x z H T) as [W N].
  pose proof (final_bound s _ _ _ _ _ _ _ D ltac:(lra)) as B.
  fold m in B. split.
  - destruct s; unfold wide, gain_cap in *; lra.
  - intro X. specialize (N X). destruct s; unfold narrow, gain_cap in *; lra.
Qed.

(** Positive arithmetic control. The deliberately idealized axis direction
    is a member of the relaxation. No claim that a controller can select it. *)
Definition control :=
  let x := single_int 0 in let z := AxisSpeed.last Lower in let one := single_int 1 in
  reset x z /\ Rabs (real32 x) <= 1 /\ regular x z x z x one one /\
  release East x z x z x one one = word 1137217429.

Lemma bits_eq (x y : float32) : FrontData.same x y = true -> x = y.
Proof.
  unfold FrontData.same. intro H. apply Int.same_if_eq in H.
  rewrite <- (Float32.of_to_bits x), <- (Float32.of_to_bits y), H. reflexivity.
Qed.

Lemma control_ok : control.
Proof.
  destruct (exact_int 0 ltac:(lia)) as [R0 F0].
  destruct (exact_int 1 ltac:(lia)) as [R1 F1].
  destruct (axis_speed_maximum Lower) as [Fz [P [Zs _]]]. unfold ceiling in Zs.
  assert (M : speed32 (single_int 0) (AxisSpeed.last Lower) = AxisSpeed.last Lower).
  { apply bits_eq. vm_compute. reflexivity. }
  cbv beta zeta delta [control reset regular small_speed squares].
  rewrite M, R0, R1, Zs, Rabs_R0.
  split; [repeat split; try assumption; lra|].
  split; [lra|]. split; [repeat split; try assumption; lra|].
  apply bits_eq. vm_compute; reflexivity.
Qed.

Definition boundary := source = true /\ release_limits /\ short_demand /\ control.
Theorem checked : boundary.
Proof. exact (conj source_checked (conj release_checked (conj demand_checked control_ok))). Qed.
End ChargeLimit.
