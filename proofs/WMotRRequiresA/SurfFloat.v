(* ===================================================================== *)
(* SurfFloat (GOAL 2): integer bounds on the float32 arithmetic of       *)
(* transform_object_vertices (2026-12-25).  Rounding is monotone and      *)
(* fixes the integers up to 2^24, so an integer bound on the exact value  *)
(* is a bound on the rounded one: no ulp is ever counted.                 *)
(*   fb a f     : f finite, |f| <= a                                      *)
(*   fin lo hi f: f finite, lo <= f <= hi                                 *)
(* ===================================================================== *)
From Coq Require Import ZArith Reals Lra Lia.
From compcert Require Ctypesdefs.
From compcert Require Import Coqlib Floats Integers Values AST Ctypes Cop Memory IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA Require WpKit.
Local Open Scope R_scope.
Local Transparent Float32.add Float32.mul Float32.neg.

Definition fb (a : Z) (f : float32) : Prop := F32 f = true /\ Rabs (R2 f) <= IZR a.
Definition fin (lo hi : Z) (f : float32) : Prop := F32 f = true /\ IZR lo <= R2 f <= IZR hi.

Lemma fb_fin : forall a f, fb a f <-> fin (- a) a f.
Proof.
  intros a f. unfold fb, fin. rewrite opp_IZR. split; intros (F & H); (split; [ exact F | ]).
  - apply Rabs_le_inv in H. exact H.
  - apply Rabs_le. exact H.
Qed.
Lemma fb_le : forall a b f, (a <= b)%Z -> fb a f -> fb b f.
Proof. intros a b f H (F & B). split; [ exact F | ]. apply IZR_le in H. lra. Qed.
Lemma fb_pos : forall a f, fb a f -> (0 <= a)%Z.
Proof. intros a f (_ & H). apply le_IZR. pose proof (Rabs_pos (R2 f)). lra. Qed.

Lemma lt_128 : forall x, Rabs x <= IZR 16777216 -> Rlt_bool (Rabs x) (bpow radix2 128) = true.
Proof.
  intros x H. apply Rlt_bool_true. eapply Rle_lt_trans; [ exact H | ].
  change (IZR 16777216) with (bpow radix2 24). apply bpow_lt. lia.
Qed.
Lemma rnd_in : forall x lo hi, (-16777216 <= lo)%Z -> (hi <= 16777216)%Z -> (lo <= hi)%Z -> IZR lo <= x <= IZR hi -> IZR lo <= rnd x <= IZR hi.
Proof. intros x lo hi A B C (H1 & H2). split; [ apply rnd_ge_int; [ lia | exact H1 ] | apply rnd_le_int; [ lia | exact H2 ] ]. Qed.
Lemma in_abs : forall x lo hi, (-16777216 <= lo)%Z -> (hi <= 16777216)%Z -> IZR lo <= x <= IZR hi -> Rabs x <= IZR 16777216.
Proof. intros x lo hi A B (H1 & H2). apply IZR_le in A, B. apply Rabs_le. change (IZR (-16777216)) with (- IZR 16777216) in A. lra. Qed.

Lemma add_fin : forall a b c d f g, (-16777216 <= a + c)%Z -> (b + d <= 16777216)%Z -> fin a b f -> fin c d g -> fin (a + c) (b + d) (Float32.add f g).
Proof.
  intros a b c d f g L U (Ff & Hf) (Fg & Hg).
  assert (S : IZR (a + c) <= R2 f + R2 g <= IZR (b + d)) by (rewrite !plus_IZR; lra).
  assert (O : (a + c <= b + d)%Z) by (apply le_IZR; lra).
  pose proof (rnd_in _ _ _ L U O S) as S'. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bplus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite (lt_128 _ (in_abs _ _ _ L U S')) in HB. destruct HB as (V & F & _). split; [ exact F | rewrite V; exact S' ].
Qed.
Lemma add_fb : forall a b f g, (a + b <= 16777216)%Z -> fb a f -> fb b g -> fb (a + b) (Float32.add f g).
Proof.
  intros a b f g H A B. apply fb_fin in A, B. apply fb_fin. replace (- (a + b))%Z with (- a + - b)%Z by lia.
  apply add_fin; [ lia | exact H | exact A | exact B ].
Qed.
Lemma mul_fb : forall a b f g, (a * b <= 16777216)%Z -> fb a f -> fb b g -> fb (a * b) (Float32.mul f g).
Proof.
  intros a b f g H A B. pose proof (fb_pos _ _ A) as Pa. pose proof (fb_pos _ _ B) as Pb. destruct A as (Ff & Hf), B as (Fg & Hg).
  assert (S : Rabs (R2 f * R2 g) <= IZR (a * b)).
  { rewrite Rabs_mult, mult_IZR. apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  apply Rabs_le_inv in S. rewrite <- opp_IZR in S. assert (0 <= a * b)%Z by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (rnd_in _ (- (a * b)) (a * b) ltac:(lia) ltac:(lia) ltac:(lia) S) as S'. apply fb_fin. unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite (lt_128 _ (in_abs _ (- (a * b)) (a * b) ltac:(lia) ltac:(lia) S')) in HB. destruct HB as (V & F & _).
  split; [ rewrite F, Ff, Fg; reflexivity | rewrite V; exact S' ].
Qed.
Lemma neg_fb : forall a f, fb a f -> fb a (Float32.neg f).
Proof.
  intros a f (F & H). unfold Float32.neg. split; [ rewrite Binary.is_finite_Bopp; exact F | rewrite Binary.B2R_Bopp, Rabs_Ropp; exact H ].
Qed.
Lemma int_fb : forall z, (-32768 <= z < 32768)%Z -> fb (Z.abs z) (Float32.of_int (Int.repr z)).
Proof.
  intros z H. destruct (of_int_val (Int.repr z)) as (A & B).
  { rewrite Int.signed_repr by (cbn; lia). rewrite <- abs_IZR. apply IZR_le. clear - H. lia. }
  rewrite Int.signed_repr in A by (cbn; lia). split; [ exact B | rewrite A, <- abs_IZR; apply Rle_refl ].
Qed.
(* x*a + y*b + z*c + t, as the loop computes it *)
Lemma dot_fin : forall x y z B K lo hi a b c t, (0 <= B)%Z -> (K <= 100000)%Z -> (-100000 <= lo)%Z -> (hi <= 100000)%Z ->
  (-32768 <= x < 32768)%Z -> (-32768 <= y < 32768)%Z -> (-32768 <= z < 32768)%Z ->
  (B * (Z.abs x + Z.abs y + Z.abs z) <= K)%Z -> fb B a -> fb B b -> fb B c -> fin lo hi t ->
  fin (lo - K) (hi + K) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr y)) b))
     (Float32.mul (Float32.of_int (Int.repr z)) c)) t).
Proof.
  intros x y z B K lo hi a b c t HB HK Hlo Hhi Hx Hy Hz HS A1 A2 A3 T.
  pose proof (Z.abs_nonneg x). pose proof (Z.abs_nonneg y). pose proof (Z.abs_nonneg z).
  assert (E : (Z.abs x * B + Z.abs y * B + Z.abs z * B <= K)%Z) by (ring_simplify; ring_simplify in HS; lia).
  assert (0 <= Z.abs x * B)%Z by (apply Z.mul_nonneg_nonneg; lia). assert (0 <= Z.abs y * B)%Z by (apply Z.mul_nonneg_nonneg; lia).
  assert (0 <= Z.abs z * B)%Z by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (mul_fb (Z.abs x) B _ _ ltac:(lia) (int_fb x Hx) A1) as M1. pose proof (mul_fb (Z.abs y) B _ _ ltac:(lia) (int_fb y Hy) A2) as M2.
  pose proof (mul_fb (Z.abs z) B _ _ ltac:(lia) (int_fb z Hz) A3) as M3.
  pose proof (add_fb (Z.abs x * B + Z.abs y * B) (Z.abs z * B) _ _ ltac:(lia) (add_fb (Z.abs x * B) (Z.abs y * B) _ _ ltac:(lia) M1 M2) M3) as S. apply (fb_le _ K _ E) in S.
  apply fb_fin in S. replace (lo - K)%Z with (- K + lo)%Z by lia. replace (hi + K)%Z with (K + hi)%Z by lia.
  apply add_fin; [ lia | lia | exact S | exact T ].
Qed.
(* the s16 cast *)
Lemma cast_fin : forall ge_m f lo hi v, (-32768 <= lo)%Z -> (hi < 32768)%Z -> fin lo hi f ->
  sem_cast (Vsingle f) Ctypesdefs.tfloat Ctypesdefs.tshort ge_m = Some v ->
  exists z, v = Vint (Int.repr z) /\ (lo <= z <= hi)%Z.
Proof.
  intros m f lo hi v Hl Hh (F & B) H.
  change (match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end = Some v) in H.
  destruct (Float32.to_int f) as [i|] eqn:T; [ | discriminate H ]. injection H as <-. pose proof (to_int_val _ _ T) as V.
  assert (R : (lo <= Int.signed i <= hi)%Z).
  { destruct V as (_ & V1 & V2). split; apply Zlt_succ_le; apply lt_IZR; unfold Z.succ; rewrite plus_IZR; lra. }
  exists (Int.signed i). split; [ | exact R ]. f_equal.
  rewrite <- (Int.repr_signed i) at 1. apply WpKit.sext_small. lia.
Qed.
(* a dot product with a flat vertex (y = 0) and no tilt (a = c = 0) is t *)
Lemma add_z0 : forall g t, fb 0 g -> F32 t = true -> F32 (Float32.add g t) = true /\ R2 (Float32.add g t) = R2 t.
Proof.
  intros g t (Fg & Hg) Ft. assert (Zg : R2 g = 0%R) by (destruct (Req_dec (R2 g) 0) as [E | N]; [ exact E | apply Rabs_pos_lt in N; lra ]).
  unfold Float32.add. pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE g t Fg Ft) as C.
  rewrite Zg, Rplus_0_l in C. rewrite Generic_fmt.round_generic in C; [ | apply BinarySingleNaN.valid_rnd_round_mode | apply Binary.generic_format_B2R ].
  rewrite Raux.Rlt_bool_true in C by apply Binary.abs_B2R_lt_emax. destruct C as (C1 & C2 & _). exact (conj C2 C1).
Qed.
Local Transparent Float32.to_int.
Lemma to_int_R : forall f g, F32 f = true -> F32 g = true -> R2 f = R2 g -> Float32.to_int f = Float32.to_int g.
Proof.
  intros f g Ff Fg E. unfold Float32.to_int. unfold IEEE754_extra.ZofB_range. rewrite !IEEE754_extra.ZofB_correct, Ff, Fg, E. reflexivity.
Qed.
Local Opaque Float32.to_int.
Lemma flat_int : forall x z B a b c t, (-32768 <= x < 32768)%Z -> (-32768 <= z < 32768)%Z -> fb B b -> fb 0 a -> fb 0 c -> F32 t = true ->
  Float32.to_int (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr 0)) b))
     (Float32.mul (Float32.of_int (Int.repr z)) c)) t) = Float32.to_int t.
Proof.
  intros x z B a b c t Hx Hz Hb Ha Hc Ft.
  pose proof (mul_fb (Z.abs x) 0 _ _ ltac:(lia) (int_fb x Hx) Ha) as M1. pose proof (mul_fb (Z.abs 0) B _ _ ltac:(cbn; lia) (int_fb 0 ltac:(lia)) Hb) as M2.
  pose proof (mul_fb (Z.abs z) 0 _ _ ltac:(lia) (int_fb z Hz) Hc) as M3. rewrite Z.mul_0_r in M1, M3. change (Z.abs 0 * B)%Z with 0%Z in M2.
  destruct (add_z0 _ t (add_fb 0 0 _ _ ltac:(lia) (add_fb 0 0 _ _ ltac:(lia) M1 M2) M3) Ft) as (F & E). exact (to_int_R _ _ F Ft E).
Qed.
(* exact values: fin a a *)
Lemma fin_fb : forall s f, fin s s f -> (0 <= s)%Z -> fb s f.
Proof. intros s f (F & A & B) H. apply fb_fin. split; [ exact F | split; [ | exact B ] ]. eapply Rle_trans; [ apply IZR_le | exact A ]. lia. Qed.
Lemma fb0_fin : forall f, fb 0 f <-> fin 0 0 f.
Proof. intros f. exact (fb_fin 0 f). Qed.
Lemma mul_fin : forall a b f g, (-16777216 <= a * b <= 16777216)%Z -> fin a a f -> fin b b g -> fin (a * b) (a * b) (Float32.mul f g).
Proof.
  intros a b f g H (Ff & A1 & A2) (Fg & B1 & B2). assert (Ea : R2 f = IZR a) by lra. assert (Eb : R2 g = IZR b) by lra.
  assert (S : IZR (a * b) <= R2 f * R2 g <= IZR (a * b)) by (rewrite Ea, Eb, mult_IZR; lra).
  pose proof (rnd_in _ (a * b) (a * b) ltac:(lia) ltac:(lia) ltac:(lia) S) as S'. unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite (lt_128 _ (in_abs _ (a * b) (a * b) ltac:(lia) ltac:(lia) S')) in HB. destruct HB as (V & F & _).
  split; [ rewrite F, Ff, Fg; reflexivity | rewrite V; exact S' ].
Qed.
Lemma int_fin : forall z, (-32768 <= z < 32768)%Z -> fin z z (Float32.of_int (Int.repr z)).
Proof.
  intros z H. destruct (of_int_val (Int.repr z)) as (A & B).
  { rewrite Int.signed_repr by (cbn; lia). rewrite <- abs_IZR. apply IZR_le. clear - H. lia. }
  rewrite Int.signed_repr in A by (cbn; lia). split; [ exact B | rewrite A; split; apply Rle_refl ].
Qed.
Lemma one_fin : fin 1 1 (Float32.of_bits (Int.repr 1065353216)).
Proof.
  split; [ reflexivity | ]. replace (R2 (Float32.of_bits (Int.repr 1065353216))) with 1%R; [ split; apply Rle_refl | ].
  symmetry. vm_compute (Float32.of_bits (Int.repr 1065353216)). unfold Binary.B2R, Defs.F2R. cbn [Defs.Fnum Defs.Fexp Zaux.cond_Zopp].
  change (Raux.bpow Zaux.radix2 (-23)) with (/ IZR 8388608)%R. field.
Qed.
(* a coordinate of a turned vertex: x and z of an untilted matrix do not see the vertex's y *)
Lemma dotx_fin : forall x y z s lo hi a b c t, (0 <= s <= 8)%Z -> (-100000 <= lo)%Z -> (hi <= 100000)%Z ->
  (-32768 <= x < 32768)%Z -> (-32768 <= y < 32768)%Z -> (-32768 <= z < 32768)%Z ->
  fb s a -> fb 0 b -> fb s c -> fin lo hi t ->
  fin (lo - s * (Z.abs x + Z.abs z)) (hi + s * (Z.abs x + Z.abs z)) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr y)) b))
     (Float32.mul (Float32.of_int (Int.repr z)) c)) t).
Proof.
  intros x y z s lo hi a b c t Hs Hlo Hhi Hx Hy Hz A1 A2 A3 T.
  assert (0 <= Z.abs x * s <= 262144)%Z by nia. assert (0 <= Z.abs z * s <= 262144)%Z by nia.
  pose proof (mul_fb (Z.abs x) s _ _ ltac:(lia) (int_fb x Hx) A1) as M1. pose proof (mul_fb (Z.abs y) 0 _ _ ltac:(lia) (int_fb y Hy) A2) as M2.
  pose proof (mul_fb (Z.abs z) s _ _ ltac:(lia) (int_fb z Hz) A3) as M3. rewrite Z.mul_0_r in M2.
  pose proof (add_fb (Z.abs x * s + 0) (Z.abs z * s) _ _ ltac:(lia) (add_fb (Z.abs x * s) 0 _ _ ltac:(lia) M1 M2) M3) as S.
  apply fb_fin in S. replace (lo - s * (Z.abs x + Z.abs z))%Z with (- (Z.abs x * s + 0 + Z.abs z * s) + lo)%Z by ring.
  replace (hi + s * (Z.abs x + Z.abs z))%Z with (Z.abs x * s + 0 + Z.abs z * s + hi)%Z by ring.
  apply add_fin; [ lia | lia | exact S | exact T ].
Qed.
(* and its y is the scaled y of the vertex, moved *)
Lemma doty_fin : forall x y z s lo hi a b c t, (0 <= s <= 8)%Z -> (-100000 <= lo)%Z -> (hi <= 100000)%Z ->
  (-32768 <= x < 32768)%Z -> (-32768 <= y < 32768)%Z -> (-32768 <= z < 32768)%Z ->
  fb 0 a -> fin s s b -> fb 0 c -> fin lo hi t ->
  fin (lo + s * y) (hi + s * y) (Float32.add (Float32.add (Float32.add (Float32.mul (Float32.of_int (Int.repr x)) a) (Float32.mul (Float32.of_int (Int.repr y)) b))
     (Float32.mul (Float32.of_int (Int.repr z)) c)) t).
Proof.
  intros x y z s lo hi a b c t Hs Hlo Hhi Hx Hy Hz A1 A2 A3 T.
  assert (-262144 <= y * s <= 262144)%Z by nia.
  pose proof (mul_fb (Z.abs x) 0 _ _ ltac:(lia) (int_fb x Hx) A1) as M1. pose proof (mul_fin y s _ _ ltac:(lia) (int_fin y Hy) A2) as M2.
  pose proof (mul_fb (Z.abs z) 0 _ _ ltac:(lia) (int_fb z Hz) A3) as M3. rewrite Z.mul_0_r in M1, M3. apply fb0_fin in M1, M3.
  replace (lo + s * y)%Z with (0 + y * s + 0 + lo)%Z by ring. replace (hi + s * y)%Z with (0 + y * s + 0 + hi)%Z by ring.
  apply add_fin; [ lia | lia | | exact T ]. apply add_fin; [ lia | lia | | exact M3 ]. apply add_fin; [ lia | lia | exact M1 | exact M2 ].
Qed.
Local Open Scope Z_scope.
Lemma cast_fin2 : forall (Q : Prop) ge_m f lo hi lo2 hi2 v, -32768 <= lo -> hi < 32768 -> fin lo hi f -> (Q -> fin lo2 hi2 f) ->
  sem_cast (Vsingle f) Ctypesdefs.tfloat Ctypesdefs.tshort ge_m = Some v ->
  exists z, v = Vint (Int.repr z) /\ lo <= z <= hi /\ (Q -> lo2 <= z <= hi2).
Proof.
  intros Q m f lo hi lo2 hi2 v Hl Hh B B2 H. destruct (cast_fin m f lo hi v Hl Hh B H) as (z & E & R). exists z. split; [ exact E | split; [ exact R | ] ].
  intros q. destruct B as (F & L1 & U1). destruct (B2 q) as (_ & L2 & U2).
  assert (B3 : fin (Z.max lo lo2) (Z.min hi hi2) f).
  { split; [ exact F | ]. split; [ destruct (Z.max_spec lo lo2) as [(_ & ->) | (_ & ->)] | destruct (Z.min_spec hi hi2) as [(_ & ->) | (_ & ->)] ]; assumption. }
  destruct (cast_fin m f (Z.max lo lo2) (Z.min hi hi2) v ltac:(lia) ltac:(lia) B3 H) as (z' & E' & R'). rewrite E in E'. assert (E0 : Int.repr z = Int.repr z') by congruence. clear E'. rename E0 into E'.
  assert (z = z'); [ | lia ]. apply (f_equal Int.signed) in E'. rewrite !Int.signed_repr in E' by (cbn; lia). exact E'.
Qed.
Definition z0b (f : float32) : bool := match f with Binary.B754_zero _ _ _ => true | _ => false end.
Lemma z0b_fb : forall f, z0b f = true -> fb 0 f.
Proof. intros f H. destruct f; try discriminate H. split; [ reflexivity | cbn; rewrite Rabs_R0; lra ]. Qed.
(* |f| <= 1, by computation *)
Definition sb1 (f : float32) : bool :=
  match f with
  | Binary.B754_zero _ _ _ => true
  | Binary.B754_finite _ _ _ x e _ => (e <=? 0) && (Zpos x <=? 2 ^ (- e))
  | _ => false
  end.
Lemma sb1_fb : forall f, sb1 f = true -> fb 1 f.
Proof.
  intros f H. destruct f as [s | s | s pl H0 | s x e H0]; try discriminate H.
  - split; [ reflexivity | ]. cbn. rewrite Rabs_R0. lra.
  - apply andb_prop in H as [He Hx]. apply Z.leb_le in He, Hx.
    split; [ reflexivity | ]. cbn [Binary.B2R]. rewrite <- Float_prop.F2R_Zabs.
    unfold Defs.F2R. cbn [Defs.Fnum Defs.Fexp]. rewrite Zaux.abs_cond_Zopp. cbn [Z.abs].
    replace e with (- (- e)) at 1 by lia. rewrite Raux.bpow_opp.
    rewrite <- (Raux.IZR_Zpower Zaux.radix2 (- e)) by lia.
    assert (P : (0 < IZR (2 ^ (- e)))%R) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
    change (Zaux.radix_val Zaux.radix2) with 2.
    apply (Rmult_le_reg_r (IZR (2 ^ (- e)))); [ exact P | ].
    rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r, Rmult_1_l. apply IZR_le. exact Hx.
Qed.
