(** Conditional ground Z limits for the ten surveyed rows.
    The boundary is inclusive. Staying short of a side edge and passing
    the full width of a front are distinct tests. Neither certifies the
    rest of collision resolution, a landing or a full charging cycle. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource.
Import ListNotations.
Local Open Scope R_scope.

Module PSSGround.
Record section := Cut {
  increasing : bool;
  initial : float32;
  boundary : Z;
  candidate : float32
}.

(** Same ordering as PSSMesh.sites. For the slanted 881/882 entrance
    use the starting Z of the prepared test. Use -2810 as a Z cut,
    not as a substitute for the oblique plane equation. *)
Definition sections : list section :=
  [Cut true  (single_int (-1828)) (-1778) (word 1128873695);
   Cut true  (single_int (-1828)) (-1728) (word 1137263889);
   Cut true  (single_int (-1828)) (-1728) (word 1137311292);
   Cut true  (single_int (-1828)) (-1728) (word 1137311088);
   Cut false (single_int (-2760)) (-2810) (word 1128857176);
   Cut false (single_int (-1618)) (-1668) (word 1128857159);
   Cut true  (single_int (-1828)) (-1728) (word 1137310909);
   Cut true  (single_int (-1828)) (-1728) (word 1137264321);
   Cut false (word 3308027932) (-2810) (word 1128855375);
   Cut false (single_int (-1618)) (-1668) (word 1128857159)].
Definition rows := combine PSSMesh.sites sections.
Definition grade (s : PSSMesh.site) := normal_y (PSSMesh.raw_normal s).
Definition dir (c : section) (x : float32) :=
  if increasing c then x else Float32.neg x.
Definition probe c n v :=
  dir c (Float32.add (initial c)
    (Float32.mul n (Float32.div (dir c v) (single_int 4)))).
Definition stop c := dir c (single_int (boundary c)).
Definition within c n v := real32 (probe c n v) <= real32 (stop c).
Definition following := Bsucc 24 128 eq_refl eq_refl.

(** Concrete checks use only binary operations, without expanding reals. *)
Definition check (r : PSSMesh.site * section) :=
  let '(s,c) := r in let n := grade s in let v := candidate c in
  is_finite 24 128 n && Float32.cmp Clt (single_int 0) n &&
  Float32.cmp Clt n (single_int 1) &&
  is_finite 24 128 (initial c) &&
  Float32.cmp Clt (single_int (-4096)) (initial c) &&
  Float32.cmp Clt (initial c) (single_int 4096) &&
  is_finite 24 128 (stop c) &&
  is_finite 24 128 v && is_finite 24 128 (following v) &&
  negb (Float32.cmp Clt (stop c) (probe c n (single_int 0))) &&
  negb (Float32.cmp Clt (stop c) (probe c n v)) &&
  Float32.cmp Clt (stop c) (probe c n (following v)).

Lemma table_checked : length rows = length PSSMesh.sites /\ forallb check rows = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma product n q :
  finite32 n -> 0 < real32 n < 1 -> finite32 q ->
  - (huge/4) <= real32 q <= huge/4 ->
  finite32 (Float32.mul n q) /\ real32 (Float32.mul n q) = rn (real32 n * real32 q) /\
  - (huge/4) <= real32 (Float32.mul n q) <= huge/4.
Proof.
  intros Fn N Fq B. pose proof huge_size.
  destruct (room (real32 n * real32 q) 1 ltac:(lia) ltac:(nra)) as [L T].
  pose proof (Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE n q) as Hm.
  fold rn in Hm. rewrite Rlt_bool_true in Hm by exact T.
  destruct Hm as [E [F _]]. unfold finite32 in Fn, Fq. rewrite Fn, Fq in F.
  change (real32 (Float32.mul n q) = rn (real32 n * real32 q)) in E.
  split; [exact F|]. rewrite E. split; [reflexivity|lra].
Qed.

Definition admissible c n :=
  finite32 n /\ 0 < real32 n < 1 /\ finite32 (initial c) /\
  -4096 < real32 (initial c) < 4096.

Lemma probe_value c n v : admissible c n -> finite32 v ->
  finite32 (probe c n v) /\ real32 (probe c n v) =
    if increasing c then rn (real32 (initial c) + rn (real32 n * rn (real32 v / 4)))
    else - rn (real32 (initial c) + rn (real32 n * rn (-real32 v / 4))).
Proof.
  intros [Fn [N [Fi I]]] Fv. pose proof huge_size.
  assert (Fd : finite32 (dir c v))
    by (unfold dir; destruct (increasing c); auto using neg_finite).
  destruct (quarter _ Fd) as [Fq [Q Bq]].
  destruct (product _ _ Fn N Fq Bq) as [Fp [P Bp]].
  destruct (add_small _ _ 2 Fi Fp ltac:(lia) ltac:(lra)) as [Fa [A _]].
  split.
  - unfold probe, dir in *. destruct (increasing c); auto using neg_finite.
  - unfold probe, dir in *. destruct (increasing c);
      try rewrite neg_value; rewrite A, P, Q; try rewrite neg_value; reflexivity.
Qed.

Lemma monotone c n v w : admissible c n -> finite32 v -> finite32 w ->
    real32 v <= real32 w -> real32 (probe c n v) <= real32 (probe c n w).
Proof.
  intros G Fv Fw H. rewrite (proj2 (probe_value _ _ _ G Fv)), (proj2 (probe_value _ _ _ G Fw)).
  destruct G as [_ [N _]]. destruct (increasing c); [|apply Ropp_le_contravar];
    apply rn_le; apply Rplus_le_compat_l; apply rn_le; apply Rmult_le_compat_l;
    [lra|apply rn_le; lra|lra|apply rn_le; lra].
Qed.

Lemma successor v w : finite32 v -> finite32 (following v) ->
    real32 v < real32 w -> real32 (following v) <= real32 w.
Proof.
  intros Fv Fn H.
  pose proof (Bsucc_correct 24 128 eq_refl eq_refl v Fv) as E.
  destruct Rlt_bool in E.
  - destruct E as [S _]. unfold real32, following. rewrite S.
    apply succ_le_lt; try apply generic_format_B2R; try exact H;
      apply FLT_exp_valid; reflexivity.
  - unfold finite32, following in Fn. destruct (Bsucc _ _ _ _ v); discriminate.
Qed.
Definition row_bound (r : PSSMesh.site * section) : Prop :=
  let '(s,c) := r in let n := grade s in let v := candidate c in
  finite32 v /\ 0 <= real32 v /\
  within c n (single_int 0) /\ within c n v /\
  forall w, finite32 w -> within c n w -> real32 w <= real32 v.

Lemma checked_bound r : check r = true -> row_bound r.
Proof.
  destruct r as [s c]. unfold check, row_bound.
  repeat rewrite andb_true_iff. repeat rewrite negb_true_iff.
  intros [[[[[[[[[[[Fn Ln] Un] Fi] Li] Ui] Fs] Fv] Fb] Z0] End] Next].
  destruct (exact_int 0 ltac:(lia)) as [R0 F0].
  destruct (exact_int 1 ltac:(lia)) as [R1 F1].
  destruct (exact_int (-4096) ltac:(lia)) as [Rl Fl].
  destruct (exact_int 4096 ltac:(lia)) as [Rh Fh].
  apply (proj1 (lt_float _ _ F0 Fn)) in Ln.
  apply (proj1 (lt_float _ _ Fn F1)) in Un.
  apply (proj1 (lt_float _ _ Fl Fi)) in Li.
  apply (proj1 (lt_float _ _ Fi Fh)) in Ui.
  rewrite R0 in Ln. rewrite R1 in Un. rewrite Rl in Li. rewrite Rh in Ui.
  assert (G : admissible c (grade s)) by (unfold admissible; auto).
  assert (Min : within c (grade s) (single_int 0)).
  { apply Rnot_lt_le. intro H.
    apply (proj2 (lt_float _ _ Fs (proj1 (probe_value _ _ _ G F0)))) in H.
    congruence. }
  assert (Max : within c (grade s) (candidate c)).
  { apply Rnot_lt_le. intro H.
    apply (proj2 (lt_float _ _ Fs (proj1 (probe_value _ _ _ G Fv)))) in H.
    congruence. }
  assert (B : forall w, finite32 w -> within c (grade s) w ->
                       real32 w <= real32 (candidate c)).
  { intros w Fw W. apply Rnot_lt_le. intro H.
    apply (proj1 (lt_float _ _ Fs (proj1 (probe_value _ _ _ G Fb)))) in Next.
    pose proof (monotone _ _ _ _ G Fb Fw (successor _ _ Fv Fb H)) as D.
    unfold within in W. exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ Next (Rle_trans _ _ _ D W))). }
  refine (conj Fv (conj _ (conj Min (conj Max B)))).
  rewrite <- R0. exact (B _ F0 Min).
Qed.

Theorem bounds :
  length rows = length PSSMesh.sites /\ forall r, In r rows -> row_bound r.
Proof.
  destruct table_checked as [L T]. split; [exact L|].
  rewrite forallb_forall in T. intros r H. apply checked_bound. exact (T r H).
Qed.
End PSSGround.
