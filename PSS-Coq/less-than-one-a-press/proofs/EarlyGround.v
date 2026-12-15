(** Can a quarter step across the road up to 1135 lose enough height
    for the freefall test? Use both generated collision initializers and
    the actual comparison in each perform_ground_quarter_step. The facts
    below are conditional on floor selection and the height error bound. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Mesh FloorWindow Source RailGate.
Import PSSMesh ListNotations.
Local Open Scope Z_scope.
Module EarlyGround.

Definition ids := [776;777;778;782;1658;1659;1585;1389;
    1404;1405;1406;1407;1408;1409;1410;1411;1412;1413;1414;
    1415;1416;1417;1419;1420;1421;1423].

(** Mesh.face normally skips the timer groups. Read the two timer-end
    triangles using the same checked offsets and vertex decoder. *)
Definition lookup d i :=
  if (1658 <=? i) && (i <=? 1659) then
    match words3 d (end_group+2+3*(i-1658)) with
    | Some (a,b,c) =>
        match vertex d a, vertex d b, vertex d c with
        | Some x,Some y,Some z => Some (x,y,z)
        | _,_,_ => None
        end
    | None => None
    end
  else face d i.

Definition py (p : point) := snd (fst p).
Definition pz (p : point) := snd p.
Definition weight q p := 1000 * py p + q * pz p.
Definition hi q (t : triangle) :=
  let '(a,b,c) := t in Z.max (weight q a) (Z.max (weight q b) (weight q c)).
Definition lo q (t : triangle) :=
  let '(a,b,c) := t in Z.min (weight q a) (Z.min (weight q b) (weight q c)).

(** Separate each ordered pair by one of four slopes in the YZ plane.
    Taking extrema at vertices covers the entire filled triangles. *)
Definition separated t u :=
  existsb (fun q => (0 <=? q) && (q <=? 210) && (hi q t - lo q u <=? 28530))
    [95;135;155;210].
Definition table d := map (lookup d) ids.
Definition rows d :=
  let ts := table d in
  headers d && forallb (fun t => forallb (fun u =>
     match t,u with Some a,Some b => separated a b | _,_ => false end) ts) ts.

Definition jp := gvar_init jp_pss_collision.v_pss_seg7_collision.
Definition us := gvar_init us_pss_collision.v_pss_seg7_collision.
Lemma jp_ok : rows jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_ok : rows us = true. Proof. vm_compute. reflexivity. Qed.

Lemma bound d t u :
  rows d = true -> In (Some t) (table d) -> In (Some u) (table d) ->
  exists q, 0 <= q <= 210 /\ hi q t - lo q u <= 28530.
Proof.
  unfold rows. rewrite andb_true_iff. intros [_ H] T U.
  rewrite forallb_forall in H. specialize (H _ T).
  rewrite forallb_forall in H. specialize (H _ U).
  change (separated t u = true) in H. unfold separated in H.
  apply existsb_exists in H as [q [_ H]]. exists q.
  now rewrite !andb_true_iff, !Z.leb_le in H.
Qed.

Definition leaves s :=
  match s with
  | Ssequence (Sset tmp (Ederef (Ebinop Oadd (Etempvar next _)
       (Econst_int axis _) _) _))
     (Sifthenelse (Ebinop Ogt (Etempvar tmp' _)
       (Ebinop Oadd (Etempvar height _) (Econst_single k _) _) _) body Sskip) =>
      Pos.eqb tmp tmp' && Pos.eqb next jp_mario_step._nextPos &&
      Int.eq axis Int.one && Pos.eqb height jp_mario_step._floorHeight &&
      Int.eq (Float32.to_bits k) (Float32.to_bits (single_int 100)) &&
      occurs (fun r => match r with
        | Sreturn (Some (Econst_int v _)) => Int.eq v Int.zero
        | _ => false end) body
  | _ => false
  end.

Definition drop_guards :=
  occurs leaves (fn_body jp_mario_step.f_perform_ground_quarter_step) &&
  occurs leaves (fn_body us_mario_step.f_perform_ground_quarter_step).
Lemma drop_guards_ok : drop_guards = true. Proof. vm_compute. reflexivity. Qed.

(** A second certificate rules out holes in the projected strip. Each
    vertical slice is covered by a chain of 15 triangles. Integer division
    merely proposes a cut. Rechecking both endpoints suffices by affinity. *)
Import PSSWindow.
Definition chain := [1414;1415;1413;1411;1412;1409;1404;1389;
                     1410;1417;1585;1658;1659;782;778].
Definition endz x (a b : point) :=
  let '(ax,_,az) := a in let '(bx,_,bz) := b in
  if ax <? bx then az - ((ax-x)*(bz-az) + (bx-ax)-1)/(bx-ax) else 4067.
Definition lastz x (t : triangle) :=
  let '(a,b,c) := t in Z.min (endz x a b) (Z.min (endz x b c) (endz x c a)).
Definition inside x z (t : triangle) :=
  let '(a,b,c) := t in
  (0 <=? det x z a b) && (0 <=? det x z b c) && (0 <=? det x z c a) &&
  (0 <? det x z a b + det x z b c + det x z c a).

Fixpoint cover ts x start :=
  match ts with
  | [] => 4067 <? start
  | Some t :: rest =>
      let stop := lastz x t in
      inside x start t && inside x stop t && cover rest x (stop+1)
  | None :: _ => false
  end.

Definition positive x z (t : triangle) :=
  let '(a,b,c) := t in 0 < det x z a b + det x z b c + det x z c a.
Lemma between x z l h a b :
  l <= z <= h -> 0 <= det x l a b -> 0 <= det x h a b -> 0 <= det x z a b.
Proof.
  destruct a as [[ax ay] az], b as [[bx by0] bz]. unfold det.
  intros Z L H. destruct (Z_le_gt_dec ax bx); nia.
Qed.

Lemma segment x l h z t :
  inside x l t = true -> inside x h t = true ->
  l <= z <= h -> passes x z t /\ positive x z t.
Proof.
  destruct t as [[a b] c]. unfold inside,passes,positive.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt.
  intros [[[A B] C] D] [[[E F] G] _] L.
  split; [repeat split; eapply between; eassumption|].
  destruct a as [[ax ay] az], b as [[bx by0] bz], c as [[cx cy] cz].
  unfold det in *. nia.
Qed.

Lemma covered ts x l z :
  cover ts x l = true -> l <= z <= 4067 ->
  exists t, In (Some t) ts /\ passes x z t /\ positive x z t.
Proof.
  revert l. induction ts as [|[t|] rest IH]; intros l C Z.
  - apply Z.ltb_lt in C. lia.
  - cbn [cover] in C. rewrite !andb_true_iff in C.
    destruct C as [[A B] C]. destruct (Z_le_gt_dec z (lastz x t)).
    + exists t. split; [left;reflexivity|]. eapply segment; [exact A|exact B|lia].
    + destruct (IH _ C ltac:(lia)) as [u [U P]]. exists u. split; [right;exact U|exact P].
  - discriminate.
Qed.

Definition xs := [-5901;-5900;-5899;-5898;-5897;-5896;-5895].
Definition check_strip d :=
  let ts := map (lookup d) chain in forallb (fun x => cover ts x (-4370)) xs.
Lemma line_in i : In i chain -> In i ids.
Proof.
  assert (H : forallb (fun j => existsb (Z.eqb j) ids) chain = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. specialize (H i I).
  apply existsb_exists in H as [j [J H]]. apply Z.eqb_eq in H. congruence.
Qed.

Definition strip d :=
  forall x z, -5901 <= x <= -5895 -> -4370 <= z <= 4067 ->
    exists t, In (Some t) (table d) /\ passes x z t /\ positive x z t.
Lemma complete d : check_strip d = true -> strip d.
Proof.
  unfold check_strip,strip. rewrite forallb_forall. intros H x z X Z.
  assert (I : In x xs) by (unfold xs; simpl; lia).
  destruct (covered _ _ _ _ (H x I) Z) as [t [T Q]].
  exists t. split; [|exact Q]. apply in_map_iff in T as [i [A B]].
  apply in_map_iff. exists i. split; [exact A|now apply line_in].
Qed.
Lemma jp_strip : strip jp. Proof. apply complete. vm_compute. reflexivity. Qed.
Lemma us_strip : strip us. Proof. apply complete. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition mix (f : point -> Z) (t : triangle) (r s v : R) :=
  let '(a,b,c) := t in r*IZR (f a) + s*IZR (f b) + v*IZR (f c).
Definition projected (t : triangle) x y z :=
  exists r s v, 0 <= r /\ 0 <= s /\ 0 <= v /\ r+s+v = 1 /\
    mix (fun p => fst (fst p)) t r s v = x /\
    mix py t r s v = y /\ mix pz t r s v = z.

(** Translate the three successful integer edge tests to an actual
    point on that projected triangle. *)
Lemma point_on_face t x z :
  passes x z t -> positive x z t ->
  exists y, projected t (IZR x) y (IZR z).
Proof.
  destruct t as [[a b] c]. unfold passes,positive.
  intros [C [A B]] D.
  set (i := det x z b c) in *. set (j := det x z c a) in *.
  set (k := det x z a b) in *. set (m := (k+i+j)%Z) in *.
  assert (H : 0 < IZR m) by (apply IZR_lt; exact D).
  assert (NZ : IZR m <> 0) by lra.
  assert (scale : forall f : point -> Z, forall w,
    (i*f a+j*f b+k*f c = w*m)%Z ->
    mix f (a,b,c) (IZR i/IZR m) (IZR j/IZR m) (IZR k/IZR m) = IZR w).
  { intros f w E. apply (f_equal IZR) in E.
    rewrite !plus_IZR,!mult_IZR in E. unfold mix.
    transitivity ((IZR i*IZR (f a) + IZR j*IZR (f b) + IZR k*IZR (f c))/IZR m).
    - field. exact NZ.
    - rewrite E. field. exact NZ. }
  exists (mix py (a,b,c) (IZR i/IZR m) (IZR j/IZR m) (IZR k/IZR m)).
  exists (IZR i/IZR m),(IZR j/IZR m),(IZR k/IZR m).
  split; [apply Rmult_le_pos; [apply IZR_le;exact A|apply Rlt_le, Rinv_0_lt_compat; exact H]|].
  split; [apply Rmult_le_pos; [apply IZR_le;exact B|apply Rlt_le, Rinv_0_lt_compat; exact H]|].
  split; [apply Rmult_le_pos; [apply IZR_le;exact C|apply Rlt_le, Rinv_0_lt_compat; exact H]|].
  split.
  - assert (E : IZR m = IZR k + IZR i + IZR j) by (unfold m; now rewrite !plus_IZR).
    transitivity ((IZR k + IZR i + IZR j)/IZR m).
    + field. exact NZ.
    + rewrite <- E. field. exact NZ.
  - split; [|split; [reflexivity|]]; apply scale;
      destruct a as [[ax ay] az], b as [[bx by0] bz], c as [[cx cy] cz];
      unfold m,i,j,k,det,pz; cbn [fst snd]; ring.
Qed.

Definition support d :=
  forall x z, (-5901 <= x <= -5895)%Z -> (-4370 <= z <= 4067)%Z ->
    exists t y, In (Some t) (table d) /\ passes x z t /\ projected t (IZR x) y (IZR z).
Lemma support_ok d : strip d -> support d.
Proof.
  intros S x z X Z. destruct (S x z X Z) as [t [T [P H]]].
  destruct (point_on_face _ _ _ P H) as [y Y]. exists t,y. auto.
Qed.

Lemma interval t x y z q : projected t x y z ->
  IZR (lo q t) <= 1000*y + IZR q*z <= IZR (hi q t).
Proof.
  destruct t as [[a b] c]. intros (r&s&v&R0&S0&V0&Sum&_&Y&Z0).
  assert (P : forall p, p=a \/ p=b \/ p=c ->
      IZR (lo q (a,b,c)) <= 1000*IZR (py p)+IZR q*IZR (pz p) <= IZR (hi q (a,b,c))).
  { intros p E.
    replace (1000*IZR (py p)+IZR q*IZR (pz p)) with (IZR (weight q p))
      by (unfold weight; rewrite plus_IZR,!mult_IZR; reflexivity).
    split; apply IZR_le; unfold lo,hi; destruct E as [-> | [-> | ->]]; lia. }
  specialize (P a (or_introl eq_refl)) as A.
  specialize (P b (or_intror (or_introl eq_refl))) as B.
  specialize (P c (or_intror (or_intror eq_refl))) as C.
  clear P. subst y z. unfold mix.
  pose proof (f_equal (fun t => t * IZR (lo q (a,b,c))) Sum) as L.
  pose proof (f_equal (fun t => t * IZR (hi q (a,b,c))) Sum) as H.
  destruct A as [A A'], B as [B B'], C as [C C'].
  pose proof (Rmult_le_compat_l _ _ _ R0 A).
  pose proof (Rmult_le_compat_l _ _ _ S0 B).
  pose proof (Rmult_le_compat_l _ _ _ V0 C).
  pose proof (Rmult_le_compat_l _ _ _ R0 A').
  pose proof (Rmult_le_compat_l _ _ _ S0 B').
  pose proof (Rmult_le_compat_l _ _ _ V0 C').
  lra.
Qed.
Definition slope_bound d :=
  forall t u x y z x' y' z',
  In (Some t) (table d) -> In (Some u) (table d) ->
  projected t x y z -> projected u x' y' z' ->
  y - y' <= 28530/1000 + (210/1000)*Rmax 0 (z'-z).

Lemma slope d : rows d = true -> slope_bound d.
Proof.
  intros H t u x y z x' y' z' T U A B.
  destruct (bound _ _ _ H T U) as (q&[Ql Qu]&S).
  pose proof (proj2 (interval _ _ _ _ q A)) as M.
  pose proof (proj1 (interval _ _ _ _ q B)) as N.
  apply IZR_le in S. rewrite minus_IZR in S.
  apply IZR_le in Ql. apply IZR_le in Qu.
  pose proof (Rmax_l 0 (z'-z)). pose proof (Rmax_r 0 (z'-z)).
  assert (L : IZR q*(z'-z) <= 210*Rmax 0 (z'-z)).
  { eapply Rle_trans; [apply Rmult_le_compat_l; eassumption|].
    apply Rmult_le_compat_r; assumption. }
  lra.
Qed.

(** One unit of error at each endpoint is allowed between the exact plane
    at the projected query and the reported binary32 height. Include up
    to 300 units of positive Z motion from sideways pushes. *)
Definition guard_bound d :=
  forall t u x y z x' y' z' old floor,
  In (Some t) (table d) -> In (Some u) (table d) ->
  projected t x y z -> projected u x' y' z' ->
  z'-z <= 300 ->
  finite32 old -> finite32 floor -> -8192 <= real32 floor <= 8192 ->
  real32 old <= y+1 -> y'-1 <= real32 floor ->
  Float32.cmp Cgt old (Float32.add floor (single_int 100)) = false.

Local Transparent Float32.cmp Float32.compare.
Lemma safe d : slope_bound d -> guard_bound d.
Proof.
  intros D t u x y z x' y' z' old floor T U P Q Delta O F H E G.
  pose proof (D _ _ _ _ _ _ _ _ T U P Q).
  assert (Z : Rmax 0 (z'-z) <= 300) by (apply Rmax_lub; lra).
  destruct (exact_int 100 ltac:(lia)) as [V C].
  pose proof huge_size.
  destruct (add_small floor (single_int 100) 1 F C ltac:(lia) ltac:(lra))
    as [Fa [Ra _]].
  assert (L : real32 old <= real32 (Float32.add floor (single_int 100))).
  { rewrite Ra. rewrite <- (rn_repr old) at 1. apply rn_le. lra. }
  unfold Float32.cmp, Float32.compare, real32 in *.
  rewrite Bcompare_correct by assumption.
  destruct Rcompare eqn:Cmp; try reflexivity.
  apply Rcompare_Gt_inv in Cmp. lra.
Qed.

Definition boundary :=
  drop_guards = true /\ rows jp = true /\ rows us = true /\
  support jp /\ support us /\ slope_bound jp /\ slope_bound us /\ guard_bound jp /\ guard_bound us.

Theorem checked : boundary.
Proof.
  pose proof (slope jp jp_ok) as J. pose proof (slope us us_ok) as U.
  exact (conj drop_guards_ok (conj jp_ok (conj us_ok
    (conj (support_ok _ jp_strip) (conj (support_ok _ us_strip) (conj J (conj U (conj (safe jp J) (safe us U))))))))).
Qed.
End EarlyGround.
