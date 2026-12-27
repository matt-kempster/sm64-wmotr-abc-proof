(** A fast release from the upper arch versus the road-side 544 bypass.
    Reuse the ordinary airborne butt-slide speed and turning rule. The
    projection error budget includes position rounding and all pushes. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate T11Facing EarlyGround
  Rail1177 RoryThird RoryArch RoryCosine RorySteering.
Import ListNotations PSSMesh.
Module Arch544.
Module K := RorySteering.
Module F := T11Facing.
Module E := EarlyGround.
Local Open Scope Z_scope.

(** Negative X under any stick in the first fourteen updates. The first
    six updates spend at least 42 percent of forward speed going west. *)
Definition angle i := 16*i - 65536.
Definition west i (p:init_data*init_data) :=
  match fst p with
  | Init_float32 a =>
    if angle i <? -32272 then true else
    if -16880 <? angle i then true else
    negb (Float32.cmp Clt (single_int 0) a) &&
      ((angle i <? -28160) ||
        match Rail1177.scaled a with
        | Some x => 100*x <=? -42*67108864
        | None => false end)
  | _ => false end.
Fixpoint scan i l :=
  match l with
  | [] => true
  | p::r => west i p && scan (i+1) r
  end.
Lemma jp : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma at_bin i l n p : scan i l = true -> nth_error l n = Some p ->
  west (i+Z.of_nat n) p = true.
Proof.
  revert i n. induction l as [|a r IH]; intros i [|n] H D; try discriminate.
  - inversion D; subst a. rewrite Z.add_0_r. now apply andb_true_iff in H as [H _].
  - apply andb_true_iff in H as [_ B].
    replace (i+Z.of_nat (S n)) with (i+1+Z.of_nat n) by lia. exact (IH _ _ B D).
Qed.

Local Open Scope R_scope.
Lemma bounds table h a c : K.tables table -> scan 0 (F.dirs table) = true ->
  K.lookup table h a c -> (-32262 <= h <= -16887)%Z ->
  -1 <= real32 c /\ real32 a <= 0 /\ ((-28158 <= h)%Z -> real32 a <= -42/100).
Proof.
  intros T S L H. destruct (T _ _ _ L) as [A [_ [_ [C _]]]].
  assert (B : (-32272 <= angle (0+Z.of_nat (RoryCosine.bin h)) <= h /\
    (-28158 <= h -> -28160 <= angle (0+Z.of_nat (RoryCosine.bin h))))%Z).
  { unfold angle,RoryCosine.bin.
    replace (h mod 65536)%Z with (h+65536)%Z by
      (pose proof (Z.div_mod h 65536 ltac:(lia)); pose proof (Z.mod_pos_bound h 65536 ltac:(lia));lia).
    rewrite Z2Nat.id by (apply Z.div_pos;lia).
    pose proof (Z.div_mod (h+65536) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (h+65536) 16 ltac:(lia)). lia. }
  pose proof (at_bin _ _ _ _ S L) as R. unfold west in R. cbn [fst] in R.
  rewrite (proj2 (Z.ltb_ge _ _) (proj1 (proj1 B))),
    (proj2 (Z.ltb_ge (-16880) (angle (0+Z.of_nat (RoryCosine.bin h)))) ltac:(lia)) in R.
  apply andb_true_iff in R as [R J]. apply negb_true_iff in R.
  destruct (exact_int 0 ltac:(lia)) as [O U]. change (real32 (single_int 0)=0) in O.
  pose proof (F.no_lt _ _ U A R). split; [lra|]. split; [lra|].
  intros Q. apply orb_true_iff in J as [J|J]; [apply Z.ltb_lt in J; lia|].
  destruct (Rail1177.scaled a) as [s|] eqn:M; [|discriminate].
  apply Z.leb_le in J. apply IZR_le in J. rewrite !mult_IZR in J.
  rewrite (Rail1177.scaled_exact _ _ M). lra.
Qed.

(** Each full tick uses a fresh analog input. The final step may be
    partial. The speed in the bound is the one at the endpoint. *)
Inductive flight table : Z -> Z -> float32 -> R -> R -> Prop :=
| launch : forall y v, (-25080 <= y <= -24069)%Z -> flight table 0 y v 0 0
| full : forall n y v x z w u a c,
    flight table n y v x z -> K.tick table y v w u -> K.lookup table w a c ->
    flight table (n+1)%Z w u (x+real32 u*real32 a) (z+real32 u*real32 c).

Definition tax n v := -42/100*IZR (Z.min n 6)*(real32 v-4/25*IZR n).
Lemma totals table n w u x z :
  K.result table -> scan 0 (F.dirs table) = true ->
  flight table n w u x z -> (n <= 14)%Z ->
  (0 <= n /\ -25080-513*n <= w <= -24069+513*n)%Z /\
  x <= tax n u /\ ((n <= 6)%Z -> x <= 42/100*z).
Proof.
  intros [T [C _]] S H. induction H as [y v Y|n y v x z w u a c H IH P L]; intro N.
  - split; [lia|]. unfold tax. rewrite Z.min_l by lia. split; [lra|intros;lra].
  - destruct (IH ltac:(lia)) as [[D Y] [X Z0]].
    destruct (C _ _ _ _ P) as [_ [U [W [V _]]]].
    destruct (bounds _ _ _ _ T S L ltac:(lia)) as [G [A M]].
    split; [lia|]. unfold tax in *. destruct (Z_le_gt_dec (n+1) 6) as [J|J].
    + specialize (M ltac:(lia)). specialize (Z0 ltac:(lia)).
      rewrite Z.min_l in X by lia. rewrite Z.min_l by lia. rewrite plus_IZR.
      apply IZR_le in D. split; [nra|intros;nra].
    + rewrite Z.min_r in X by lia. rewrite Z.min_r by lia. rewrite plus_IZR.
      split; [nra|intros;lia].
Qed.

Definition crossing table dx dz :=
  exists n y v x z w u a c r,
    flight table n y v x z /\ (n < 14)%Z /\
    K.tick table y v w u /\ K.lookup table w a c /\
    90 <= real32 u /\ 0 <= r <= 1 /\
    dx = x + r*(real32 u*real32 a) /\ dz = z + r*(real32 u*real32 c).
Definition drift table := forall dx dz, crossing table dx dz ->
  dz <= -500 -> dx <= -210.
Lemma drift_ok table : K.result table -> scan 0 (F.dirs table) = true -> drift table.
Proof.
  intros R S dx dz (n&y&v&x&z&w&u&a&c&r&H&N&P&L&V&Q&->&->) D.
  destruct (totals _ _ _ _ _ _ R S H ltac:(lia)) as [[I Y] [X Z0]].
  destruct R as [T [C _]]. destruct (C _ _ _ _ P) as [_ [_ [W [U _]]]].
  destruct (bounds _ _ _ _ T S L ltac:(lia)) as [G [A M]].
  destruct (Z_lt_ge_dec n 6) as [J|J].
  - specialize (M ltac:(lia)). specialize (Z0 ltac:(lia)).
    assert (B : real32 u*real32 a <= 42/100 * (real32 u*real32 c)) by nra.
    pose proof (Rmult_le_compat_l r _ _ (proj1 Q) B). lra.
  - unfold tax in X. rewrite Z.min_r in X by lia.
    assert (B : IZR n <= 13) by (apply IZR_le;lia).
    assert (A0 : real32 u*real32 a <= 0) by nra.
    pose proof (Rmult_le_compat_l r _ _ (proj1 Q) A0). lra.
Qed.

(** The two checkpoints are the road-side launch area and the short
    end face itself. Measure extra X to the east, extra Z downhill. *)
Definition entry table := forall x z dx dz east,
  x <= 1480 -> -1880 <= z -> crossing table dx dz ->
  z + dz - 20 <= -2400 -> 1405 <= x + dx + east -> 135 <= east.
Definition rail d table := forall t X Y Z0 x z dx dz east,
  face d 894 = Some t -> E.projected t X Y Z0 ->
  x <= 1480 -> -1880 <= z -> crossing table dx dz ->
  z + dz - 20 <= Z0 -> X <= x + dx + east -> 84 <= east.
Definition result d table := drift table /\ entry table /\ rail d table.
Lemma result_ok d table : RoryArch.mesh d -> K.result table ->
  scan 0 (F.dirs table) = true -> result d table.
Proof.
  intros [_ [_ [_ [_ [R _]]]]] K0 S. pose proof (drift_ok _ K0 S) as D.
  split; [exact D|]. split.
  - intros x z dx dz east X Z0 F0 G B. pose proof (D _ _ F0 ltac:(lra)). lra.
  - intros t X Y Z0 x z dx dz east A (a&b&c&L&M&U&V&P&_&Q) H I F0 J O.
    rewrite R in A. inversion A; subst t.
    cbv beta iota zeta delta [RoryThird.endface E.mix E.pz fst snd] in P,Q.
    assert (B : 1354 <= X /\ Z0 = -2810) by (split;lra).
    pose proof (D _ _ F0 ltac:(lra)). lra.
Qed.
Definition boundary := result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
  destruct K.checked as [J U]. split.
  - exact (result_ok _ _ RoryArch.jp_mesh J jp).
  - exact (result_ok _ _ RoryArch.us_mesh U us).
Qed.
End Arch544.
Theorem arch544_checked : Arch544.boundary.
Proof. exact Arch544.checked. Qed.
