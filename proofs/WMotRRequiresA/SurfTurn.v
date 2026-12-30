(* SurfTurn.v -- a transform's horizontal part is a turn: (C, -S; S, C) with |C| or |S| at least 11/16 of the scale.        *)
(* Without it a mirrored matrix passes, and an object's floors load as ceilings (Unwired/LoadFlip).                        *)
(*   ev r f   f is finite with value r *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST Memory IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Round_NE.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat SurfFloat.
Local Open Scope R_scope.
Local Transparent Float32.add Float32.mul Float32.neg Float32.cmp.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).

Definition ev (r : R) (f : float32) : Prop := F32 f = true /\ R2 f = r.
Definition big (r : R) (B : Z) : Prop := 11 / 16 * IZR B <= Rabs r.
Lemma ev_lt : forall f, Rlt_bool (Rabs (rnd (R2 f))) (bpow radix2 128) = true.
Proof. intros f. rewrite rnd_B2R. apply Rlt_bool_true. apply Binary.abs_B2R_lt_emax. Qed.
Lemma ev_mul : forall f g h, F32 f = true -> F32 g = true -> R2 f * R2 g = R2 h -> ev (R2 h) (Float32.mul f g).
Proof.
  intros f g h Ff Fg E. unfold Float32.mul.
  match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite E, ev_lt in HB. destruct HB as (V & F & _). rewrite Ff, Fg in F. rewrite rnd_B2R in V. exact (conj F V).
Qed.
Lemma ev_add : forall f g h, F32 f = true -> F32 g = true -> R2 f + R2 g = R2 h -> ev (R2 h) (Float32.add f g).
Proof.
  intros f g h Ff Fg E. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bplus_correct p e g1 g2 nan md f g Ff Fg) as HB end.
  rewrite E, ev_lt in HB. destruct HB as (V & F & _). rewrite rnd_B2R in V. exact (conj F V).
Qed.
Lemma fin_v : forall z g, fin z z g -> F32 g = true /\ R2 g = IZR z.
Proof. intros z g (F & A & B). split; [ exact F | lra ]. Qed.
Lemma ev_m1r : forall r f g, ev r f -> fin 1 1 g -> ev r (Float32.mul f g).
Proof. intros r f g (F & <-) G. apply fin_v in G as (G & E). apply ev_mul; [ exact F | exact G | rewrite E; ring ]. Qed.
Lemma ev_m1l : forall r f g, ev r f -> fin 1 1 g -> ev r (Float32.mul g f).
Proof. intros r f g (F & <-) G. apply fin_v in G as (G & E). apply ev_mul; [ exact G | exact F | rewrite E; ring ]. Qed.
Lemma ev_a0r : forall r f g, ev r f -> fb 0 g -> ev r (Float32.add f g).
Proof. intros r f g (F & <-) G. apply fb0_fin, fin_v in G as (G & E). apply ev_add; [ exact F | exact G | rewrite E; ring ]. Qed.
Lemma ev_a0l : forall r f g, ev r f -> fb 0 g -> ev r (Float32.add g f).
Proof. intros r f g (F & <-) G. apply fb0_fin, fin_v in G as (G & E). apply ev_add; [ exact G | exact F | rewrite E; ring ]. Qed.
Lemma ev_neg : forall r f, ev r f -> ev (- r) (Float32.neg f).
Proof. intros r f (F & <-). unfold Float32.neg. split; [ rewrite Binary.is_finite_Bopp; exact F | apply Binary.B2R_Bopp ]. Qed.

(* scaled *)
Lemma ev_scale : forall r f g B s, (0 <= B * s <= 16)%Z -> (0 <= s)%Z -> fb B f -> ev r f -> fin s s g -> ev (rnd (r * IZR s)) (Float32.mul f g).
Proof.
  intros r f g B s H Hs (_ & Bf) (F & <-) G. pose proof (fin_v _ _ G) as (Fg & Eg).
  assert (S : Rabs (R2 f * IZR s) <= IZR (B * s)).
  { rewrite Rabs_mult, mult_IZR, (Rabs_pos_eq (IZR s)) by (apply IZR_le; exact Hs). apply Rmult_le_compat_r; [ apply IZR_le; exact Hs | exact Bf ]. }
  apply Rabs_le_inv in S. rewrite <- opp_IZR in S. pose proof (rnd_in _ (- (B * s)) (B * s) ltac:(lia) ltac:(lia) ltac:(lia) S) as S'.
  unfold Float32.mul. match goal with |- context [Binary.Bmult ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Binary.Bmult_correct p e g1 g2 nan md f g) as HB end.
  rewrite Eg, (lt_128 _ (in_abs _ (- (B * s)) (B * s) ltac:(lia) ltac:(lia) S')) in HB. destruct HB as (V & Fm & _). rewrite F, Fg in Fm. exact (conj Fm V).
Qed.
Lemma rnd_opp : forall x, rnd (- x) = - rnd x.
Proof. intros x. exact (round_NE_opp radix2 fexp32 x). Qed.
Lemma rnd_16 : forall n, (0 <= n <= 1000)%Z -> rnd (IZR n / 16) = IZR n / 16.
Proof.
  intros n H. apply round_generic; [ exact _ | ]. apply (generic_format_FLT radix2 (-149) 24). exists (Float radix2 n (-4)).
  - unfold F2R. cbn [Fnum Fexp]. change (bpow radix2 (-4)) with (/ 16). reflexivity.
  - cbn [Fnum]. rewrite Z.abs_eq by lia. apply (Z.le_lt_trans _ 1000); [ lia | reflexivity ].
  - cbn [Fexp]. lia.
Qed.
Lemma big_scale : forall r B s, (0 <= B)%Z -> (0 <= s)%Z -> (B * s <= 16)%Z -> big r B -> big (rnd (r * IZR s)) (B * s).
Proof.
  intros r B s HB Hs H K. unfold big in *. assert (P : 0 <= IZR s) by (apply IZR_le; exact Hs).
  assert (E : 11 / 16 * IZR (B * s) = IZR (11 * (B * s)) / 16) by (rewrite !mult_IZR; field). rewrite E, <- (rnd_16 (11 * (B * s))) by lia.
  assert (M : IZR (11 * (B * s)) / 16 <= Rabs (r * IZR s)).
  { rewrite <- E, mult_IZR, Rabs_mult, (Rabs_pos_eq (IZR s) P). rewrite <- Rmult_assoc. apply Rmult_le_compat_r; assumption. }
  assert (A : rnd (Rabs (r * IZR s)) <= Rabs (rnd (r * IZR s))).
  { destruct (Rle_or_lt 0 (r * IZR s)) as [Q | Q]; [ rewrite (Rabs_pos_eq (r * IZR s)) by exact Q; apply Rle_abs | ].
    rewrite (Rabs_left (r * IZR s)) by exact Q. rewrite rnd_opp, <- Rabs_Ropp. apply Rle_abs. }
  exact (Rle_trans _ _ _ (rnd_mono _ _ M) A).
Qed.

Lemma turn_scale : forall C S B s f0 f2 g0 g2 s0 s2, (0 <= B)%Z -> (0 <= s)%Z -> (B * s <= 16)%Z -> fb B f0 -> fb B f2 -> fb B g0 -> fb B g2 -> fin s s s0 -> fin s s s2 ->
  (ev C f0 /\ ev (- S) f2 /\ ev S g0 /\ ev C g2) /\ (big C B \/ big S B) ->
  exists C' S', (ev C' (Float32.mul f0 s0) /\ ev (- S') (Float32.mul f2 s0) /\ ev S' (Float32.mul g0 s2) /\ ev C' (Float32.mul g2 s2)) /\ (big C' (B * s) \/ big S' (B * s)).
Proof.
  intros C S B s f0 f2 g0 g2 s0 s2 HB Hs H B0 B2 D0 D2 Z0 Z2 ((V0 & V2 & W0 & W2) & Bg). assert (R : (0 <= B * s <= 16)%Z) by nia.
  exists (rnd (C * IZR s)), (rnd (S * IZR s)). split.
  - split; [ exact (ev_scale _ _ _ _ _ R Hs B0 V0 Z0) | split; [ | split; [ exact (ev_scale _ _ _ _ _ R Hs D0 W0 Z2) | exact (ev_scale _ _ _ _ _ R Hs D2 W2 Z2) ] ] ].
    rewrite <- rnd_opp, Ropp_mult_distr_l. exact (ev_scale _ _ _ _ _ R Hs B2 V2 Z0).
  - destruct Bg as [K | K]; [ left | right ]; exact (big_scale _ _ _ HB Hs H K).
Qed.

(* the four entries, and the table's test for |f| >= 11/16 *)
Definition turnm (m : mem) (b : block) (o B : Z) : Prop := exists C S f0 f2 g0 g2,
  Mem.load Mfloat32 m b (o + 16 * 0 + 4 * 0) = Some (Vsingle f0) /\ Mem.load Mfloat32 m b (o + 16 * 0 + 4 * 2) = Some (Vsingle f2)
  /\ Mem.load Mfloat32 m b (o + 16 * 2 + 4 * 0) = Some (Vsingle g0) /\ Mem.load Mfloat32 m b (o + 16 * 2 + 4 * 2) = Some (Vsingle g2)
  /\ (ev C f0 /\ ev (- S) f2 /\ ev S g0 /\ ev C g2) /\ (big C B \/ big S B).
Definition c11 : float32 := Float32.of_bits (Int.repr 1060110336).
Definition far (f : float32) : bool := F32 f && (Float32.cmp Cge f c11 || Float32.cmp Cle f (Float32.neg c11)).
Lemma c11_v : F32 c11 = true /\ R2 c11 = 11 / 16.
Proof. split; [ reflexivity | ]. unfold c11. vm_compute (Float32.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma far_big : forall f, far f = true -> big (R2 f) 1.
Proof.
  intros f H. unfold far in H. apply andb_prop in H as (F & H). destruct c11_v as (Fc & Vc). unfold big. rewrite Rmult_1_r.
  assert (Vn : F32 (Float32.neg c11) = true /\ R2 (Float32.neg c11) = - (11 / 16)) by (unfold Float32.neg; rewrite Binary.is_finite_Bopp, Binary.B2R_Bopp, Vc; exact (conj Fc eq_refl)).
  destruct Vn as (Fn & Vn). unfold Float32.cmp, Float32.compare in H. rewrite !Binary.Bcompare_correct in H by assumption. rewrite Vc, Vn in H.
  apply orb_prop in H as [H | H].
  - destruct (Rcompare_spec (R2 f) (11 / 16)) as [L | L | L]; try discriminate H; (eapply Rle_trans; [ | apply Rle_abs ]; lra).
  - destruct (Rcompare_spec (R2 f) (- (11 / 16))) as [L | L | L]; try discriminate H; (rewrite <- Rabs_Ropp; eapply Rle_trans; [ | apply Rle_abs ]; lra).
Qed.
(* turnm by computation, at scale 1 *)
Definition turnb (f0 f2 g0 g2 : float32) : bool := (F32 f0 && F32 f2 && F32 g0 && F32 g2)
  && (Float32.cmp Ceq f0 g2 && Float32.cmp Ceq f2 (Float32.neg g0)) && (far f0 || far g0).
Lemma feq : forall a b, F32 a = true -> F32 b = true -> Float32.cmp Ceq a b = true -> R2 a = R2 b.
Proof.
  intros a b Fa Fb H. unfold Float32.cmp, Float32.compare in H. rewrite Binary.Bcompare_correct in H by assumption.
  destruct (Rcompare_spec (R2 a) (R2 b)) as [L | L | L]; try discriminate H. exact L.
Qed.
Lemma turnb_ok : forall m b o f0 f2 g0 g2, turnb f0 f2 g0 g2 = true ->
  Mem.load Mfloat32 m b (o + 16 * 0 + 4 * 0) = Some (Vsingle f0) -> Mem.load Mfloat32 m b (o + 16 * 0 + 4 * 2) = Some (Vsingle f2) ->
  Mem.load Mfloat32 m b (o + 16 * 2 + 4 * 0) = Some (Vsingle g0) -> Mem.load Mfloat32 m b (o + 16 * 2 + 4 * 2) = Some (Vsingle g2) -> turnm m b o 1.
Proof.
  intros m b o f0 f2 g0 g2 H L1 L2 L3 L4. unfold turnb in H. rewrite !andb_true_iff in H. destruct H as (((((F0 & F2) & G0) & G2) & (E1 & E2)) & Fa).
  exists (R2 f0), (R2 g0), f0, f2, g0, g2. do 4 (split; [ assumption | ]). split.
  - split; [ exact (conj F0 eq_refl) | split; [ | split; [ exact (conj G0 eq_refl) | exact (conj G2 (eq_sym (feq _ _ F0 G2 E1))) ] ] ].
    destruct (ev_neg _ _ (conj G0 eq_refl : ev (R2 g0) g0)) as (Fn & Vn). split; [ exact F2 | rewrite <- Vn; exact (feq _ _ F2 Fn E2) ].
  - apply orb_prop in Fa as [K | K]; [ left | right ]; exact (far_big _ K).
Qed.
