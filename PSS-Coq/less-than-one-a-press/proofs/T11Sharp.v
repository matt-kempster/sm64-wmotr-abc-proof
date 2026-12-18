(** Sharp componentwise bounds for the direct T11 launch.
    The half-open floor cells matter at the corner. All horizontal
    components here are the velocities actually used in the quarter. *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource
  GroundSpeed SlideSpeed FrontData ChargeLimit T11Ground T11Pair T11Post T11Facing T11Floor.

Module T11Sharp.
Import T11Ground T11Pair T11Post T11Floor.
Local Open Scope R_scope.

Definition cut := word 3316581213.
Definition w0 := word 1147518791.
Definition w1 := word 1147518899.
Definition w2 := word 1147518946.
Definition w3 := word 1147518966.
Definition w4 := single_int 919.
Definition box x z :=
  finite32 x /\ finite32 z /\ 800 <= real32 x <= 919 /\
  -7200 <= real32 z <= -5600.

Lemma offsets x z : box x z ->
  finite32 (distance x z) /\ -2049 <= real32 (distance x z) <= 2049 /\
  finite32 (inner_distance x z) /\ -2049 <= real32 (inner_distance x z) <= 2049 /\
  real32 (inner_distance x z) =
    rn (rn (rn (16079855/33554432 * real32 x) +
            rn (-14725302/16777216 * real32 z)) + -11065856/2048).
Proof.
  intros [Fx [Fz [X Zs]]].
  assert (N : real32 nx = -15676908 / 33554432) by reflexivity.
  assert (P : real32 nz = 14833530 / 16777216) by reflexivity.
  assert (O : real32 origin = 10918045 / 2048) by reflexivity.
  assert (I : real32 ix = 16079855 / 33554432) by reflexivity.
  assert (J : real32 iz = -14725302 / 16777216) by reflexivity.
  assert (K : real32 inner_origin = -11065856 / 2048) by reflexivity.
  destruct (offset13 nx nz origin x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite N; lra) ltac:(rewrite P; lra) ltac:(rewrite N,P,O; lra)) as [Fd D].
  rewrite N,P,O in D. split; [exact Fd|]. split; [unfold distance; lra|].
  destruct (mul13 ix x ltac:(vm_compute; reflexivity) Fx ltac:(rewrite I; lra)) as [Fa [A X1]].
  destruct (mul13 iz z ltac:(vm_compute; reflexivity) Fz ltac:(rewrite J; lra)) as [Fb [B Z1]].
  rewrite I in A,X1. rewrite J in B,Z1.
  destruct (plus13 _ _ Fa Fb ltac:(lra)) as [Fc [C C1]].
  destruct (plus13 _ inner_origin Fc ltac:(vm_compute; reflexivity) ltac:(lra)) as [Fe [E E1]].
  unfold inner_distance. split; [exact Fe|]. split; [lra|].
  rewrite E, C, A, B, K. reflexivity.
Qed.

(** [u] is the largest base X. The two correction offsets still use
    the same original (x,z), even for a mixed upper bound. *)
Definition mixed u x z := push u nx ix (distance x z) (inner_distance x z).
Lemma formula u x z : finite32 u -> 800 <= real32 u <= 919 -> box x z ->
  finite32 (mixed u x z) /\
  real32 (mixed u x z) =
    rn (rn (real32 u + rn (-15676908/33554432 * rn (50 - real32 (distance x z)))) +
                  rn (16079855/33554432 * rn (50 - real32 (inner_distance x z)))).
Proof.
  intros Fu U G. destruct (offsets _ _ G) as [D [L [E [R _]]]].
  destruct (radius_value _ D L) as [Fa [A X]].
  destruct (radius_value _ E R) as [Fb [B Zs]].
  assert (N : real32 nx = -15676908 / 33554432) by reflexivity.
  assert (I : real32 ix = 16079855 / 33554432) by reflexivity.
  destruct (mul13 nx _ ltac:(vm_compute; reflexivity) Fa ltac:(rewrite N; lra)) as [Fc [C S]].
  destruct (mul13 ix _ ltac:(vm_compute; reflexivity) Fb ltac:(rewrite I; lra)) as [Fd [H T]].
  rewrite N in S,C. rewrite I in T,H.
  destruct (plus13 _ _ Fu Fc ltac:(lra)) as [F [V W]].
  destruct (plus13 _ _ F Fd ltac:(lra)) as [K [Y _]].
  split; [exact K|]. unfold mixed,push. rewrite Y,V,H,C,A,B. reflexivity.
Qed.

Lemma dominates x z lo hi :
  box x z -> box lo cut -> finite32 hi -> real32 hi <= 919 ->
  real32 lo <= real32 x <= real32 hi -> real32 z <= real32 cut ->
  Float32.cmp Clt (mixed hi lo cut) (single_int 919) = true ->
  real32 (mixed x x z) < 919.
Proof.
  intros X Y F B A C T.
  pose proof X as [Fx [Fz [U V]]]. pose proof Y as [Fl [Fc [H J]]].
  destruct (formula x _ _ Fx U X) as [_ E1].
  destruct (formula hi _ _ F ltac:(lra) Y) as [Fm E2].
  destruct (exact_int 919 ltac:(lia)) as [K F9].
  apply (proj1 (lt_float _ _ Fm F9)) in T. rewrite K in T.
  eapply Rle_lt_trans; [|exact T].
  destruct (plane_order x z lo cut Fx Fz Fl Fc ltac:(lra) ltac:(lra)
    ltac:(lra) ltac:(lra) ltac:(lra) C) as [_ [_ O]].
  assert (R : real32 (inner_distance lo cut) <= real32 (inner_distance x z)).
  { destruct (offsets _ _ X) as [_ [_ [_ [_ I]]]].
    destruct (offsets _ _ Y) as [_ [_ [_ [_ L]]]].
    rewrite L,I. apply rn_le, Rplus_le_compat_r, rn_le, Rplus_le_compat; apply rn_le; lra. }
  rewrite E1,E2. apply rn_le, Rplus_le_compat.
  - apply rn_le, Rplus_le_compat; [lra|]. apply rn_le.
    pose proof (rn_le (50-real32 (distance lo cut)) (50-real32 (distance x z)) ltac:(lra)).
    lra.
  - apply rn_le. apply Rmult_le_compat_l; [lra|]. apply rn_le. lra.
Qed.

Lemma z_needed x z : finite32 x -> finite32 z ->
  800 <= real32 x <= 919 -> -7200 <= real32 z ->
  919 <= real32 (mixed x x z) -> real32 cut < real32 z.
Proof.
  intros Fx Fz X Zs Hit. apply Rnot_le_lt. intro C.
  assert (K : real32 cut = -11469661/2048) by reflexivity.
  assert (B0 : real32 w0 = 15056711/16384) by reflexivity.
  assert (B1 : real32 w1 = 15056819/16384) by reflexivity.
  assert (B2 : real32 w2 = 15056866/16384) by reflexivity.
  assert (B3 : real32 w3 = 15056886/16384) by reflexivity.
  assert (B4 : real32 w4 = 919) by (apply (proj1 (exact_int 919 ltac:(lia)))).
  apply (Rlt_irrefl 919). eapply Rle_lt_trans; [exact Hit|].
  destruct (Rle_dec (real32 x) (real32 w0)).
  { apply west_both; auto; lra. }
  assert (G : box x z) by (unfold box; repeat split; auto; lra).
  destruct (Rle_dec (real32 x) (real32 w1)).
  - apply (dominates x z w0 w1 G); try assumption;
      try solve [vm_compute; reflexivity]; try lra.
    unfold box. repeat split; try solve [vm_compute; reflexivity]; lra.
  - destruct (Rle_dec (real32 x) (real32 w2)).
    + apply (dominates x z w1 w2 G); try assumption;
        try solve [vm_compute; reflexivity]; try lra.
      unfold box. repeat split; try solve [vm_compute; reflexivity]; lra.
    + destruct (Rle_dec (real32 x) (real32 w3)).
      * apply (dominates x z w2 w3 G); try assumption;
          try solve [vm_compute; reflexivity]; try lra.
        unfold box. repeat split; try solve [vm_compute; reflexivity]; lra.
      * apply (dominates x z w3 w4 G); try assumption;
          try solve [vm_compute; reflexivity]; try lra.
        unfold box. repeat split; try solve [vm_compute; reflexivity]; lra.
Qed.

Definition vx_min (clean:bool) :=
  if clean then word 3281419009 else word 3281419001.
Definition vz_min (clean:bool) :=
  if clean then word 1113386305 else word 1113385784.
Definition prev_z (clean:bool) :=
  if clean then word 1113386304 else word 1113385783.
Definition display (clean:bool) :=
  if clean then word 1134100054 else word 1134100034.

(** A necessary condition common to 903 followed by either inner
    triangle. No Y, projected edge or contact-order requirement is
    used for exclusion beyond the right edge of 903. *)
Definition necessary p q a b :=
  Float32.cmp Clt (single_int 919) (coord p a) = false /\
  919 <= real32 (T11Facing.corrected p q a b).

Lemma target_necessary p q a b h :
  T11Facing.target true p q a b h -> necessary p q a b.
Proof.
  intros [G H]. unfold T11Pair.pair in G. cbv zeta in G.
  do 10 (apply andb_true_iff in G as [G _]).
  unfold gate in G. rewrite negb_true_iff, orb_false_iff in G.
  exact (conj (proj1 G) (H eq_refl)).
Qed.

Lemma attained c :
  small_speed (vx_min c) /\ small_speed (vz_min c) /\
  real32 (vx_min c) <= 0 /\ 0 <= real32 (vz_min c) /\
  T11Facing.target true (px c) (pz c) (vx_min c) (vz_min c) home /\
  speed32 (vx_min c) (vz_min c) = display c.
Proof.
  split; [apply T11Facing.small; destruct c; vm_compute; reflexivity|].
  split; [apply T11Facing.small; destruct c; vm_compute; reflexivity|].
  split; [apply (T11Facing.below _ 0 ltac:(lia)); destruct c; vm_compute; reflexivity|].
  split; [apply (T11Facing.above _ 0 ltac:(lia)); destruct c; vm_compute; reflexivity|].
  split.
  - split; [destruct c; vm_compute; reflexivity|].
    intro. apply (T11Facing.above _ 919 ltac:(lia)); destruct c; vm_compute; reflexivity.
  - apply ChargeLimit.bits_eq. destruct c; vm_compute; reflexivity.
Qed.

Lemma components c p q h a b :
  finite_position p -> finite_position q -> start c p q h ->
  small_speed a -> small_speed b -> -307 <= real32 a ->
  necessary p q a b ->
  real32 a <= real32 (vx_min c) /\ real32 (vz_min c) <= real32 b.
Proof.
  intros P Q T A B L [X Hit].
  pose proof (near _ _ P A L X) as U.
  destruct (slot p q (proj1 T) U) as [M [N _]].
  destruct (reduce _ _ _ _ P Q T U) as [Dx Dz].
  destruct (base c) as [F [G _]].
  destruct (coordinate _ _ P A) as [Fx Tx].
  destruct (coordinate _ _ Q B) as [Fz Tz].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  apply (T11Facing.no_lt _ _ F9 Fx) in X.
  rewrite R9 in X.
  destruct (attained c) as [[V _] _].
  split.
  - exact (west _ (vx_min c) _ _ F V ltac:(destruct c; vm_compute; reflexivity)
      ltac:(destruct c; vm_compute; reflexivity) P (proj1 A) Dx X).
  - unfold expected,rate,err in Tx,Tz.
    destruct B as [Fb B]. destruct Q as [Fq Q].
    pose proof (z_needed _ _ Fx Fz ltac:(lra) ltac:(lra) Hit) as J.
    assert (K : real32 (PSSGround.following (prev_z c)) = real32 (vz_min c))
      by (destruct c; reflexivity).
    rewrite <- K. apply PSSGround.successor; try solve [destruct c; vm_compute; reflexivity].
    apply Rnot_le_lt. intro S.
    pose proof (coord_order _ _ _ (prev_z c) (conj Fq Q) G Fb
      ltac:(destruct c; vm_compute; reflexivity) Dz S) as D.
    assert (C : real32 (coord (pz c) (prev_z c)) = real32 cut)
      by (destruct c; reflexivity). lra.
Qed.


(** Use the exact component bounds in the competitive region. A
    component beyond that region already exceeds the witness length. *)
Lemma cost_min c p q h a b :
  finite_position p -> finite_position q -> start c p q h ->
  finite32 a -> finite32 b -> necessary p q a b ->
  cost (vx_min c) (vz_min c) <= cost a b.
Proof.
  intros P Q T A B J.
  assert (K : cost (vx_min c) (vz_min c) <= 307*307).
  { destruct c; unfold cost.
    - change ((-9861889/32768)*(-9861889/32768) +
              (14478657/262144)*(14478657/262144) <= 307*307). lra.
    - change ((-9861881/32768)*(-9861881/32768) +
              (14478136/262144)*(14478136/262144) <= 307*307). lra. }
  destruct (Rle_dec (307*307) (cost a b)) as [D|D]; [lra|].
  unfold cost in D.
  assert (V : -307 <= real32 a <= 307) by nra.
  assert (W : -307 <= real32 b <= 307) by nra.
  assert (Va : small_speed a) by (split; [assumption|lra]).
  assert (Vb : small_speed b) by (split; [assumption|lra]).
  destruct (components _ _ _ _ _ _ P Q T Va Vb (proj1 V) J) as [M N].
  destruct (attained c) as [_ [_ [U [Y _]]]].
  unfold cost. nra.
Qed.

Lemma displayed_min c p q h a b :
  finite_position p -> finite_position q -> start c p q h ->
  small_speed a -> small_speed b -> necessary p q a b ->
  real32 (display c) <= real32 (speed32 a b).
Proof.
  intros P Q T A B J.
  destruct (attained c) as [V [W [U [Y [_ E]]]]].
  destruct (Rle_dec (-307) (real32 a)) as [D|D].
  - destruct (components _ _ _ _ _ _ P Q T A B D J) as [M N].
    rewrite <- E, (speed_formula _ _ V W), (speed_formula _ _ A B).
    apply rn_le, sqrt_le_1_alt, rn_le, Rplus_le_compat; apply rn_le; nra.
  - destruct (exact_int (-307) ltac:(lia)) as [R F].
    destruct (exact_int 0 ltac:(lia)) as [Z0 G].
    assert (S : small_speed (single_int (-307))) by (split; [exact F|lra]).
    assert (O : small_speed (single_int 0)) by (split; [exact G|lra]).
    apply Rle_trans with (real32 (speed32 (single_int (-307)) (single_int 0))).
    + assert (L : real32 (speed32 (single_int (-307)) (single_int 0)) = 307).
      { change (10059776 * /32768 = 307). lra. }
      rewrite L. apply (T11Facing.below _ 307 ltac:(lia)); destruct c; vm_compute; reflexivity.
    + rewrite (speed_formula _ _ S O), (speed_formula _ _ A B).
      apply rn_le, sqrt_le_1_alt, rn_le, Rplus_le_compat; apply rn_le; nra.
Qed.

Definition minimum (c:bool) :=
  start c (px c) (pz c) home /\
  T11Facing.target true (px c) (pz c) (vx_min c) (vz_min c) home /\
  speed32 (vx_min c) (vz_min c) = display c /\
  (forall p q h a b, finite_position p -> finite_position q -> start c p q h ->
    finite32 a -> finite32 b -> necessary p q a b ->
    magnitude (vx_min c) (vz_min c) <= magnitude a b) /\
  (forall p q h a b, finite_position p -> finite_position q -> start c p q h ->
    small_speed a -> small_speed b -> necessary p q a b ->
    real32 (display c) <= real32 (speed32 a b)).

Lemma minimum_checked c : minimum c.
Proof.
  destruct (base c) as [_ [_ [_ D]]].
  destruct (attained c) as [_ [_ [_ [_ [H E]]]]].
  refine (conj D (conj H (conj E (conj _ (displayed_min c))))).
  intros p q h a b P Q T A B J. unfold magnitude.
  apply sqrt_le_1_alt. exact (cost_min _ _ _ _ _ _ P Q T A B J).
Qed.

Definition boundary := minimum false /\ minimum true /\
  (forall p q a b h, T11Facing.target true p q a b h -> necessary p q a b) /\
  real32 (display false) = 10026562/32768 /\
  real32 (display true) = 10026582/32768.
Theorem checked : boundary.
Proof.
  split; [apply minimum_checked|]. split; [apply minimum_checked|].
  split; [exact target_necessary|].
  split; reflexivity.
Qed.
End T11Sharp.
