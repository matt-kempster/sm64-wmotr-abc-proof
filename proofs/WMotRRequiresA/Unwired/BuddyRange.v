(* ======================================================================= *)
(* BuddyRange.v -- the buddy's height and vertical speed.                    *)
(*   yr       y = -2738 and speed 0: his floor, where the script's drop puts  *)
(*            him at his first update.  There is no fall in between          *)
(*   yr_rng   the range the distance and wall lemmas ask                     *)
(*   ystep    calc_new_obj_vel_and_pos_y's arithmetic on (y, vy): gravity,   *)
(*            the cap at -75, the snap to the floor h, the bounce            *)
(*   yr_step  on that floor the step gives yr back; the cap at 75 not used   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat TerrainBound FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import SurfFloat.
From SM64.Proofs.WMotRRequiresA Require FfComplete.
Local Open Scope R_scope.
Local Transparent Float32.neg Float32.cmp Float.cmp Float.of_single.

Definition bf (n : Z) : float32 := Float32.of_bits (Int.repr n).
Definition f_g : float32 := bf 1075838976.      (* 2.5 *)
Definition f_m75 : float32 := bf 3264610304.    (* -75 *)
Definition f_75 : float32 := bf 1117126656.
Definition f_m17 : float32 := bf 3247177728.    (* -17.5 *)
Definition f_2 : float32 := Float32.of_int (Int.repr 2).
Definition vcap (v : float32) : float32 := let v1 := Float32.sub v f_g in if Float32.cmp Clt v1 f_m75 then f_m75 else v1.
Definition ystep (y v h : float32) : float32 * float32 :=
  let v2 := vcap v in let y1 := Float32.add y v2 in
  if Float32.cmp Clt y1 h then (h, if Float32.cmp Clt v2 f_m17 then Float32.neg (Float32.div v2 f_2) else Float32.zero) else (y1, v2).
Definition f_flr0 : float32 := bf 3307937792.   (* -2738 *)
Definition yr (y v : float32) : Prop := y = f_flr0 /\ v = Float32.zero.

Lemma ffv : forall f s m e, B2FF 24 128 f = F754_finite s m e -> R2 f = FF2R radix2 (F754_finite s m e).
Proof. intros f s m e H. rewrite <- H. symmetry. apply FF2R_B2FF. Qed.
Lemma g_val : F32 f_g = true /\ R2 f_g = 5 / 2.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_g false 10485760 (-22)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma m75_val : F32 f_m75 = true /\ R2 f_m75 = -75.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_m75 true 9830400 (-17)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma p75_val : F32 f_75 = true /\ R2 f_75 = 75.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_75 false 9830400 (-17)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma two_val : F32 f_2 = true /\ R2 f_2 = 2.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_2 false 8388608 (-22)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma m17_fin : F32 f_m17 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ov2 : forall z, Rabs z <= 20000 -> Rabs z <= bpow radix2 100.
Proof. intros z H. apply b30_le_b100. lra. Qed.
Lemma yr_real : yr f_flr0 Float32.zero.
Proof. split; reflexivity. Qed.
Lemma yr_rng : forall y v, yr y v -> F32 y = true /\ F32 v = true /\ -8200 <= R2 y <= -2000.
Proof.
  intros y v (-> & ->). split; [ vm_compute; reflexivity | split; [ reflexivity | ] ].
  rewrite (ffv f_flr0 true 11214848 (-12)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra.
Qed.
Theorem yr_step : forall y v, yr y v -> Float32.cmp Cgt (Float32.sub v f_g) f_75 = false /\ yr (fst (ystep y v f_flr0)) (snd (ystep y v f_flr0)).
Proof.
  assert (E : forall a b, Int.eq (Float32.to_bits a) (Float32.to_bits b) = true -> a = b) by exact FfComplete.f32_eq_bits.
  intros y v (-> & ->). split; [ vm_compute; reflexivity | split; apply E; vm_compute; reflexivity ].
Qed.

(* a test of a widened float against a widened constant *)
Lemma dcmp : forall c a b, F32 a = true -> F32 b = true -> Float.cmp c (Float.of_single a) (Float.of_single b) = Float32.cmp c a b.
Proof.
  intros c a b Fa Fb.
  assert (W : forall f, F32 f = true -> B2R 53 1024 (Float.of_single f) = R2 f /\ is_finite 53 1024 (Float.of_single f) = true).
  { intros f F. unfold Float.of_single. match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md f] =>
      pose proof (Bconv_widen_exact p e p2 e2 g1 eq_refl g2 ltac:(lia) ltac:(lia) nan md f F) as (X1 & X2 & _) end. split; assumption. }
  destruct (W a Fa) as (Va & Ga). destruct (W b Fb) as (Vb & Gb). unfold Float.cmp, Float32.cmp, Float.compare, Float32.compare.
  rewrite (Bcompare_correct 53 1024 _ _ Ga Gb), (Bcompare_correct 24 128 _ _ Fa Fb), Va, Vb. reflexivity.
Qed.
