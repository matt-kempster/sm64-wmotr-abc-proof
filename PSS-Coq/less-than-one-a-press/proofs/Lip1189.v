(** The lip jump kick reaches the exact 6249 position after 69 movements.
    Bound all paths through the generated nine cuts, independently of their
    headings or wall order. Measured first speed and assisted final speed
    are dyadic comparison values. These premises do not certify a replay. *)
From Coq Require Import Bool Reals Lra.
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

Definition boundary :=
  code = true /\ maps = true /\ route_bound InsideRail.jp /\ route_bound InsideRail.us.
Theorem checked : boundary.
Proof.
  pose proof maps_checked as M.
  split; [exact code_checked|]. split; [exact M|].
  unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (estimate _ J) (estimate _ U)).
Qed.
End Lip1189.

Theorem lip1189_checked : Lip1189.boundary.
Proof. exact Lip1189.checked. Qed.
