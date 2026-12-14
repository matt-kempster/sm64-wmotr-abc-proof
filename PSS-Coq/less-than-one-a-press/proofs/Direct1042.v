(** Can an uninterrupted 1042 -> 1189 turn feed the low-speed
    direct 1510 entry? Keep normal and tangential travel separate.
    The projected travel assumptions allow rounding and pushes. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Clight Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed InsideRail T11Ground T11Pair T11Facing Transport1042.
Import ListNotations.

Module Direct1042.
Import T11Ground.
Local Open Scope Z_scope.

Definition geometry d :=
  match PSSMesh.face d 1042, PSSMesh.face d 1189 with
  | Some ((993,-2369,-5614),(1280,-2177,-5272),(1280,-2280,-5272)),
    Some ((2085,-2231,-5586),(2085,-2129,-5586),(1683,-2170,-6267)) =>
      FrontData.coefficients d 1042 (word 1061427576) (word 3206844450) (word 3314060221) &&
      FrontData.coefficients d 1189 (word 3210507397) (word 1057104627) (word 1167120637) &&
      FrontData.coefficients d 1190 (word 3210507397) (word 1057104627) (word 1167120637)
  | _,_ => false
  end.

Local Open Scope R_scope.
Definition side x z := (8528627*x + 14447749*z)/16777216.
Definition normal x z := (-14447749*x + 8528627*z)/16777216.
Definition gap x z := normal x z + 9492733/2048.
Definition wall42 x z := (12851576*x - 10784802*z)/16777216 - 8948669/2048.
Definition data :=
  geometry InsideRail.us = true /\ geometry InsideRail.jp = true /\
  real32 (word 1061427576) = 12851576/16777216 /\
  real32 (word 3206844450) = -10784802/16777216 /\
  real32 (word 3314060221) = -8948669/2048 /\
  real32 (word 3210507397) = -14447749/16777216 /\
  real32 (word 1057104627) = 8528627/16777216 /\
  real32 (word 1167120637) = 9492733/2048.

Lemma data_checked : data.
Proof. unfold data. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  repeat split; reflexivity.
Qed.

(** A quarter contributes floor normal Y times forward magnitude / 4.
    No floor ordering assumption. Upper speed bound is per leg. *)
Inductive travel (s cap : R) : Z -> R -> Prop :=
| start : travel s cap 0 0
| more : forall n l v g, travel s cap n l -> s <= v <= cap ->
    97/100 <= g <= 1 -> travel s cap (n+1) (l+g*v/4).

Lemma lengths s cap n l : 0 <= s -> travel s cap n l ->
  0 <= IZR n /\ IZR n * (97/100*s/4) <= l <= IZR n * (cap/4).
Proof.
  intros S T. induction T as [|n l v g _ [N [L H]] V G].
  - simpl. lra.
  - rewrite plus_IZR. split; [lra|]. split; nra.
Qed.

(** A and B are the two departure points. C is the T11 query before
    the paired push. The first leg has a whole number of updates.
    The second ends on any quarter. The second speed cap allows the
    earlier updates at unit deceleration. Net normal corrections can
    oppose displacement without limit. The tangential allowance is 10. *)
Definition route ax az bx bz cx cz s u w a b :=
  exists (i q : Z) (l r : R),
    az <= -5272 /\ wall42 ax az <= 501/10 /\
    499/10 <= gap bx bz <= 501/10 /\
    travel s 360 (4*i)%Z l /\
    travel s (s + IZR ((q-1)/4)) q r /\
    normal u w >= -1001/1000 /\ normal a b <= 1001/1000 /\
    side u w <= side a b + 3/1000 /\
    gap bx bz >= gap ax az + l*normal u w - 1 /\
    gap cx cz <= gap bx bz + r*normal a b + 1 /\
    side cx cz <= side ax az + l*side u w + r*side a b + 10.

Lemma turn ax az bx bz cx cz s u w a b :
  300 <= s <= 310 -> 916 <= cx <= 919 -> -560044/100 < cz ->
  side a b <= -285/1000 ->
  ~ route ax az bx bz cx cz s u w a b.
Proof.
  intros S X Zs D [i [q [l [r [A [B [C [L [R [U [V [W [J [K M]]]]]]]]]]]]]].
  assert (H : 796 < gap ax az) by (unfold gap, normal, wall42 in *; lra).
  assert (F : 996 < gap cx cz) by (unfold gap, normal; lra).
  assert (T : side ax az - side cx cz < 502) by (unfold wall42, side in *; lra).
  destruct (lengths s _ _ _ ltac:(lra) L) as [N [L1 L2]].
  destruct (lengths s _ _ _ ltac:(lra) R) as [P [R1 R2]].
  assert (L0 : 0 <= l) by (clear - L1 S N; nra).
  assert (R0 : 0 <= r) by (clear - R1 S P; nra).
  assert (I : (3 <= i)%Z).
  { destruct (Z_le_gt_dec 3 i); [assumption|].
    assert (IZR (4*i) <= 8) by (apply IZR_le; lia).
    assert (l * normal u w >= l * (-1001/1000)) by (clear - L0 U; nra). exfalso. lra. }
  assert (Q : (13 <= q)%Z).
  { destruct (Z_le_gt_dec 13 q); [assumption|].
    assert (IZR q <= 12) by (apply IZR_le; lia).
    assert (Zq : ((q-1)/4 < 3)%Z) by (apply Z.div_lt_upper_bound; lia).
    assert (IZR ((q-1)/4) <= 2) by (apply IZR_le; lia).
    assert (E : IZR q * ((s+IZR ((q-1)/4))/4) <= IZR q * 78) by (apply Rmult_le_compat_l; lra).
    assert (r <= 936) by lra.
    assert (r * normal a b <= r*(1001/1000)) by (clear - R0 V; nra). exfalso. lra. }
  assert (12 <= IZR (4*i)) by (apply IZR_le; lia).
  assert (13 <= IZR q) by (apply IZR_le; lia).
  assert (873 <= l) by nra. assert (945 <= r) by nra.
  assert (side u w <= -282/1000) by lra.
  assert (l*side u w <= l*(-282/1000)) by nra.
  assert (r*side a b <= r*(-285/1000)) by nra. lra.
Qed.

(** Use the actual forward table at the launch. Projecting X forces a
    nearly westward velocity, hence a large component along 1189. *)
Definition no_low_turn d :=
  forall ax az bx bz u w p q h a b s,
    In (Init_float32 a, Init_float32 b) (T11Facing.dirs d) ->
    real32 a * real32 a + real32 b * real32 b <= 10001/10000 ->
    finite_position p -> finite_position q -> 993 <= real32 p -> real32 q <= -5614 ->
    finite32 s -> 0 <= real32 s <= 310 ->
    let vx := Float32.mul a s in let vz := Float32.mul b s in
    T11Facing.target true p q vx vz h ->
    ~ route ax az bx bz (real32 (coord p vx)) (real32 (coord q vz))
            (real32 s) u w (real32 a) (real32 b).

Lemma excludes d : T11Facing.complete d = true -> no_low_turn d.
Proof.
  intros C ax az bx bz u w p q h a b s I Norm P Q X Zs F S vx vz Hit.
  destruct (T11Facing.entry_data T11Facing.road_boxes d a b C I (or_introl eq_refl))
    as [A [B _]].
  apply T11Facing.unit in A as [Fa A]. apply T11Facing.unit in B as [Fb B].
  assert (U : small_speed s) by (split; [exact F|lra]).
  pose proof (proj1 (T11Facing.product _ _ Fa A U)) as V.
  pose proof (proj1 (T11Facing.product _ _ Fb B U)) as W.
  fold vx in V. fold vz in W.
  destruct (T11Facing.needs_z _ _ _ _ _ _ P Q V W X Zs Hit) as [G K].
  specialize (K eq_refl).
  pose proof (proj1 (road _ _ _ _ P Q V W X Zs G)) as J.
  destruct (limits _ _ _ _ P Q V W X Zs G) as [[L R] _].
  pose proof (proj2 (proj2 (mul13 _ _ Fa F ltac:(nra)))) as D.
  fold vx in D.
  assert (H : -310 <= real32 a * real32 s) by nra.
  assert (M : 300 <= real32 s) by nra.
  assert (Y : real32 a <= -9708/10000) by nra.
  assert (O : real32 b <= 241/1000) by nra.
  apply turn; [lra|unfold expected, rate, err in L; lra|exact K|].
  unfold side. lra.
Qed.

(** Before the new prepared 1042 reflection. *)
Definition budget d :=
  forall mx x z v s l e, Transport1042.on_road d mx x z l ->
    Transport1042.steps v s l e ->
    1576 <= x -> -5507 <= z -> 336107/1000 <= s ->
    (v <= 376808/1000 -> 478 < e) /\ (e = 0 -> 378107/1000 <= v).
Lemma budget_ok d : Transport1042.data d = true -> budget d.
Proof.
  intros H mx x z v s l e R S X Zs U.
  pose proof (Transport1042.length_bound _ _ _ _ _ H R) as B.
  split.
  - intro V. pose proof (Transport1042.at_most _ _ _ _ 40 _ S V ltac:(lra) ltac:(lra)). lra.
  - intro E. apply Rnot_lt_le. intro V.
    destruct (Transport1042.allowance _ _ _ _ S) as [n [N [A D]]].
    assert ((n < 42)%Z) by (apply lt_IZR; lra).
    assert (0 <= IZR n <= 41) by (split; apply IZR_le; lia).
    assert (0 <= (41 - IZR n)*(v - (41+IZR n+1)/2)) by (apply Rmult_le_pos; lra). nra.
Qed.

Definition boundary :=
  data /\ no_low_turn T11Facing.us /\ no_low_turn T11Facing.jp /\
  budget InsideRail.us /\ budget InsideRail.jp.
Theorem checked : boundary.
Proof.
  pose proof Transport1042.maps_checked as M.
  unfold Transport1042.maps in M. apply andb_true_iff in M as [U J].
  exact (conj data_checked (conj (excludes _ T11Facing.us_ok)
    (conj (excludes _ T11Facing.jp_ok) (conj (budget_ok _ U) (budget_ok _ J))))).
Qed.
End Direct1042.
