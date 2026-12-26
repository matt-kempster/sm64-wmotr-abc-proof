(** Positive-speed approaches to Rory's guardrail. Horizontal terms are
    real projections at the generated binary32 directions. The budget for
    rounding and departures from this model is explicit in [clearance]. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import RailGate T11Facing Rail1177.
Import ListNotations.

Module RoryCosine.
Module F := T11Facing.
Local Open Scope Z_scope.

(** Cumulative lost Z relative to the forward speed caps, in tenths.
    Charge only for the first eight movements, then allow any direction. *)
Definition debt n :=
  if n <? 8 then
    match n with
    | 1 => 415 | 2 => 763 | 3 => 1050 | 4 => 1282
    | 5 => 1464 | 6 => 1602 | 7 => 1702 | _ => 0 end
  else 1770.
Definition loss i := debt i - debt (i-1).

Lemma small i : 1 <= i -> 0 <= loss i <= 415.
Proof.
  intros H. destruct (Z_lt_ge_dec 8 i).
  - unfold loss, debt. rewrite (proj2 (Z.ltb_ge i 8) ltac:(lia)), (proj2 (Z.ltb_ge (i-1) 8) ltac:(lia)). lia.
  - assert (i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8) by lia.
    repeat match goal with H : _ \/ _ |- _ => destruct H end; subst i; vm_compute; intuition congruence.
Qed.

(** The small cosines around -16384 need not fit the fixed-point scale.
    A comparison with one half suffices for them. *)
Definition half := word 1056964608.
Definition check k c :=
  match Rail1177.scaled c with
  | Some t => forallb (fun j =>
      let i := Z.of_nat j in
      (59036 + 512*i <? 16*k) ||
        (2590*t <=? (2590-loss i)*67108864)) (seq 1 8)
  | None => negb (Float32.cmp Clt half c)
  end.
Fixpoint scan k (d : list (init_data * init_data)) :=
  match d with
  | [] => true
  | p::r =>
    ((k <? 2816) || (3945 <? k) ||
     match snd p with Init_float32 c => check k c | _ => false end) &&
    scan (k+1) r
  end.

Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma scanned d k j a c :
  scan k d = true -> nth_error d j = Some (Init_float32 a, Init_float32 c) ->
  2816 <= k + Z.of_nat j <= 3945 -> check (k + Z.of_nat j) c = true.
Proof.
  revert k j. induction d as [|p r IH]; intros k [|j] S H L; try discriminate.
  - simpl in H. inversion H; subst p. apply andb_true_iff in S as [S _].
    rewrite !orb_true_iff, !Z.ltb_lt in S.
    replace (k + Z.of_nat 0) with k by lia. destruct S as [[S|S]|S]; [lia|lia|exact S].
  - simpl in H. apply andb_true_iff in S as [_ S].
    replace (k + Z.of_nat (Datatypes.S j)) with (k + 1 + Z.of_nat j) by lia.
    exact (IH _ _ S H ltac:(lia)).
Qed.

Definition bin yaw := Z.to_nat ((yaw mod 65536)/16).
Local Open Scope R_scope.

Lemma charge table i yaw a c :
  F.complete table = true -> scan 0 (F.dirs table) = true ->
  (1 <= i)%Z -> (-16384 - 512*i <= yaw <= -6500 + 512*i)%Z ->
  nth_error (F.dirs table) (bin yaw) = Some (Init_float32 a, Init_float32 c) ->
  real32 c <= 1 - IZR (loss i)/2590.
Proof.
  intros C S I Y H.
  destruct (F.entry_data F.road_boxes _ _ _ C (nth_error_In _ _ H)
    (or_introl eq_refl)) as [_ [B _]].
  apply F.unit in B as [Fc U].
  destruct (Z_lt_ge_dec 8 i).
  { assert (loss i = 0%Z) as E by (unfold loss, debt; rewrite (proj2 (Z.ltb_ge i 8) ltac:(lia)), (proj2 (Z.ltb_ge (i-1) 8) ltac:(lia)); lia).
    rewrite E. lra. }
  assert (D : (yaw mod 65536 = 65536+yaw)%Z).
  { symmetry. apply Z.mod_unique with (-1)%Z; lia. }
  assert (K : (2816 <= (65536+yaw)/16 <= 3945)%Z).
  { split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia. }
  unfold bin in H. rewrite D in H.
  pose proof (scanned _ _ _ _ _ S H ltac:(rewrite Z2Nat.id; lia)) as L.
  rewrite Z.add_0_l, Z2Nat.id in L by lia.
  unfold check in L. destruct (Rail1177.scaled c) as [t|] eqn:T.
  - rewrite forallb_forall in L. specialize (L (Z.to_nat i) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in L by lia.
    rewrite orb_true_iff, Z.ltb_lt, Z.leb_le in L.
    destruct L as [L|L].
    + pose proof (Z.mul_div_le (65536+yaw) 16 ltac:(lia)). lia.
    + apply IZR_le in L. rewrite !mult_IZR, minus_IZR in L.
      rewrite (Rail1177.scaled_exact _ _ T). lra.
  - apply negb_true_iff in L.
    assert (M : finite32 half) by (vm_compute; reflexivity).
    pose proof (F.no_lt _ _ M Fc L) as P.
    rewrite (Rail1177.scaled_exact half 33554432 eq_refl) in P.
    pose proof (IZR_le _ _ (proj2 (small _ I))). lra.
Qed.

(** Unwrap the yaw so crossing zero or a half turn is harmless. Each
    direction is looked up *after* steering. No additional sideways
    velocity is included in the sum. *)
Inductive path table : Z -> Z -> R -> Prop :=
| start : forall y, (-16384 <= y <= -6500)%Z -> path table 0%Z y 0
| move : forall n y dz y' a c v,
    path table n y dz ->
    (-512 <= y' - y <= 512)%Z ->
    nth_error (F.dirs table) (bin y') = Some (Init_float32 a, Init_float32 c) ->
    0 <= v <= 259 + 4/25 * IZR (n+1) ->
    path table (n+1)%Z y' (dz + v * real32 c).

Definition projection table n dz := exists y, path table n y dz.
Definition cap n := 259 * IZR n + 2/25 * IZR n * (IZR n + 1) - IZR (debt n)/10.

Lemma term i v c :
  (1 <= i)%Z -> 0 <= v <= 259 + 4/25 * IZR i ->
  c <= 1 - IZR (loss i)/2590 ->
  v * c <= 259 + 4/25 * IZR i - IZR (loss i)/10.
Proof.
  intros I [L U] C.
  pose proof (IZR_le _ _ I) as P.
  destruct (small _ I) as [H K]. apply IZR_le in H, K.
  apply Rle_trans with ((259 + 4/25 * IZR i) * (1 - IZR (loss i)/2590)).
  - apply Rle_trans with (v * (1 - IZR (loss i)/2590)).
    + apply Rmult_le_compat_l; assumption.
    + apply Rmult_le_compat_r; lra.
  - nra.
Qed.

Lemma distance table n y dz :
  F.complete table = true -> scan 0 (F.dirs table) = true ->
  path table n y dz ->
  (0 <= n)%Z /\ (-16384 - 512*n <= y <= -6500 + 512*n)%Z /\
  0 <= IZR (debt n) /\ dz <= cap n.
Proof.
  intros C S H. induction H as [y Y|n y dz w a c v H [N [Y [D L]]] W J V].
  - unfold cap. change (debt 0) with 0%Z. repeat split; first [lia|lra].
  - pose proof (charge _ (n+1)%Z w _ _ C S ltac:(lia) ltac:(lia) J) as P.
    pose proof (term (n+1)%Z v (real32 c) ltac:(lia) V P) as Q.
    pose proof (IZR_le _ _ (proj1 (small (n+1) ltac:(lia)))) as M.
    unfold loss in M, Q. replace (n+1-1)%Z with n in M, Q by lia.
    rewrite minus_IZR in M, Q. unfold cap in L |- *.
    rewrite plus_IZR in Q |- *. repeat split; first [lia|lra|nra].
Qed.

(** The mesh supplies the slope inequality separately. The plus-one Z
    and plus-two clearance allowances are totals for the entire path. *)
Definition clearance table :=
  forall n dz z rise drop gap,
    projection table n dz ->
    z <= dz + 1 ->
    rise <= 75/2 * IZR n - 2 * IZR n * (IZR n - 1) ->
    4825 * drop <= 456 * z + 2905 ->
    gap <= rise + drop + 2 ->
    gap < 500.

Lemma clear table :
  F.complete table = true -> scan 0 (F.dirs table) = true -> clearance table.
Proof.
  intros C S n dz z rise drop gap [y H] Zb Rb Db Gb.
  destruct (distance _ _ _ _ C S H) as [N [_ [D L]]].
  unfold cap in L. destruct (Z_lt_ge_dec n 8) as [E|E].
  - assert (U : (n <= 7)%Z) by lia. apply IZR_le in U, N. nra.
  - assert (E' : debt n = 1770%Z) by (unfold debt; rewrite (proj2 (Z.ltb_ge n 8) ltac:(lia)); reflexivity).
    rewrite E' in L.
    pose proof (Rle_0_sqr (IZR n - 30872798 / 1922704)) as B.
    unfold Rsqr in B. nra.
Qed.

Definition boundary := clearance F.jp /\ clearance F.us.
Theorem checked : boundary.
Proof. exact (conj (clear _ F.jp_ok jp_scan) (clear _ F.us_ok us_scan)). Qed.
End RoryCosine.
