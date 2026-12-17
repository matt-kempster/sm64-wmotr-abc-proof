(** The lip jump kick reaches the exact 6249 position after 69 movements.
    Bound all paths through the generated nine cuts, independently of their
    headings or wall order. Measured first speed and assisted final speed
    are dyadic comparison values. These premises do not certify a replay. *)
From Coq Require Import Bool Reals Lra Lia.
From PSS.Proofs Require Import InsideRail Transport1042.
Import Transport1042.
Module Lip1189.
Local Open Scope R_scope.

Definition mouth := 11623643/32768.
Definition finish := 10246299/32768.
Definition route_bound d :=
  forall mx v s l e,
    on_road d mx (1934650/1024) (-11917623/2048) l ->
    steps v s l e ->
    15345494/1000 < l /\
    (v <= mouth -> e <= 63 -> s <= mouth - 46) /\
    (v <= mouth -> finish <= s -> 9953/10 < e) /\
    (e <= 239 -> finish <= s -> finish + 45 <= v).

Lemma estimate d : data d = true -> route_bound d.
Proof.
  intros H mx v s l e Road Moves.
  pose proof (length_bound _ _ _ _ _ H Road) as L.
  assert (D : 15345494/1000 < l) by lra.
  split; [exact D|]. unfold mouth, finish.
  split.
  - intros V E. apply Rnot_lt_le. intro U.
    pose proof (at_most _ _ _ _ 45 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - split.
    + intros V S.
      pose proof (at_most _ _ _ _ 42 _ Moves V ltac:(lra) ltac:(lra)). lra.
    + intros E S. apply Rnot_lt_le. intro V.
      destruct (allowance _ _ _ _ Moves) as [n [N [A B]]].
      assert (0 <= IZR n) by (apply IZR_le; exact N).
      pose proof (at_most _ _ _ _ 44 v Moves (Rle_refl _) ltac:(lra) ltac:(lra)).
      lra.
Qed.

(** The aimed walk reaches 1190 after 74 movements including the
    crossing. The new prepared 903/1038 finish starts at that position.
    Count movements before using any measured timings. *)
Definition walk := 5893055/16384.
Definition other := 336281/1024.
Definition later_bound d :=
  forall mx v s l e,
    on_road d mx (7481559/4096) (-12135341/2048) l ->
    steps v s l e -> other <= s ->
    15261134/1000 < l /\
    (v <= walk -> 4247 < e) /\
    (e <= 193 -> other + 43 <= v) /\
    (v <= 377 -> e <= 193 ->
      forall n : Z, 0 <= IZR n -> s <= v - IZR n ->
      l <= (IZR n + 1)*(v - IZR n/2) + e -> 42 <= IZR n <= 48).

Lemma later_checked d : data d = true -> later_bound d.
Proof.
  intros H mx v s l e Road Moves S.
  pose proof (length_bound _ _ _ _ _ H Road) as L.
  assert (D : 15261134/1000 < l) by lra.
  split; [exact D|]. unfold other in *.
  split.
  - intro V. unfold walk in V.
    pose proof (at_most _ _ _ _ 31 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - split.
    + intro E. apply Rnot_lt_le. intro V.
      destruct (allowance _ _ _ _ Moves) as [n [N [A B]]].
      assert (0 <= IZR n) by (apply IZR_le; exact N).
      pose proof (at_most _ _ _ _ 42 v Moves (Rle_refl _) ltac:(lra) ltac:(lra)). lra.
    + intros V E n N A B. split.
      * apply Rnot_lt_le. intro J.
        assert (I : (n < 42)%Z) by (apply lt_IZR; exact J).
        assert (W : IZR n <= 41) by (apply IZR_le; lia).
        pose proof (Rmult_le_pos (41 - IZR n) (377 - (41+IZR n)/2) ltac:(lra) ltac:(lra)).
        pose proof (Rmult_le_compat_l (IZR n + 1) v 377 ltac:(lra) V). nra.
      * assert (I : (n < 49)%Z) by (apply lt_IZR; lra).
        apply IZR_le. lia.
Qed.

(** Earlier targets on the schedule starting at 376.783966...
    Each row is independent. Use a slightly higher crossing cap and
    round the requested final magnitudes down. *)
Definition fast_bound d :=
  forall mx x z v s l e,
    on_road d mx x z l -> steps v s l e -> v <= 376784/1000 ->
    (1004 <= x -> -5514 <= z -> 3377/10 <= s -> 256 < e) /\
    (1309 <= x -> -5639 <= z -> 3367/10 <= s -> 190 < e) /\
    (1615 <= x -> -5765 <= z -> 3357/10 <= s -> 125 < e) /\
    (1866 <= x -> -5858 <= z -> 3347/10 <= s -> 15 < e).

Lemma fast_checked d : data d = true -> fast_bound d.
Proof.
  intros H mx x z v s l e Road Moves V.
  pose proof (length_bound _ _ _ _ _ H Road).
  repeat split; intros X Z S.
  - pose proof (at_most _ _ _ _ 39 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (at_most _ _ _ _ 40 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (at_most _ _ _ _ 41 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (at_most _ _ _ _ 42 _ Moves V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Tests from intermediate positions. Here the first step is the
    NEXT movement. No cut or heading premise is needed. dx,dz are the
    differences of endpoint coordinates, with signs. *)
Definition remaining :=
  forall dx dz v s l e, chord dx dz <= l -> steps v s l e ->
    (2801 <= dx -> dz <= -1977 -> v <= 337784/1000 -> 3287/10 <= s -> 93 < e) /\
    (2254 <= dx -> 1046 <= dz -> v <= 324784/1000 -> 3197/10 <= s -> 551 < e) /\
    (1255 <= dx -> 1555 <= dz -> v <= 320698/1000 -> 31569/100 <= s -> 88 < e) /\
    (1311 <= dx -> 1678 <= dz -> v <= 320698/1000 -> 31669/100 <= s -> 535 < e) /\
    (127 <= dx -> 491 <= dz -> v <= 315698/1000 -> 31569/100 <= s -> 191 < e) /\
    (3638 <= dx -> 0 <= dz -> v <= 328784/1000 -> 31869/100 <= s -> 76 < e) /\
    (2276 <= dx -> 700 <= dz -> v <= 324784/1000 -> 31869/100 <= s -> 126 < e).

Lemma remaining_checked : remaining.
Proof.
  intros dx dz v s l e L Moves. repeat split; intros X Z V S.
  - pose proof (project dx dz 81600 (-57700) ltac:(lra)).
    pose proof (at_most _ _ _ _ 9 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 90700 42100 ltac:(lra)).
    pose proof (at_most _ _ _ _ 5 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 62800 77800 ltac:(lra)).
    pose proof (at_most _ _ _ _ 5 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 61500 78800 ltac:(lra)).
    pose proof (at_most _ _ _ _ 4 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 25000 96800 ltac:(lra)).
    pose proof (at_most _ _ _ _ 0 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 100000 0 ltac:(lra)).
    pose proof (at_most _ _ _ _ 10 _ Moves V ltac:(lra) ltac:(lra)). lra.
  - pose proof (project dx dz 95500 29300 ltac:(lra)).
    pose proof (at_most _ _ _ _ 6 _ Moves V ltac:(lra) ltac:(lra)). lra.
Qed.

Definition boundary :=
  code = true /\ maps = true /\ route_bound InsideRail.jp /\ route_bound InsideRail.us /\
  later_bound InsideRail.jp /\ later_bound InsideRail.us /\
  fast_bound InsideRail.jp /\ fast_bound InsideRail.us /\ remaining.
Theorem checked : boundary.
Proof.
  pose proof maps_checked as M.
  split; [exact code_checked|]. split; [exact M|].
  unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (estimate _ J) (conj (estimate _ U)
    (conj (later_checked _ J) (conj (later_checked _ U)
    (conj (fast_checked _ J) (conj (fast_checked _ U) remaining_checked)))))).
Qed.
End Lip1189.

Theorem lip1189_checked : Lip1189.boundary.
Proof. exact Lip1189.checked. Qed.
