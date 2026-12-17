(** A turn on 1189 after 1038. Infer the incoming slope from the
    outgoing facing, including both low-bit roundings of the table
    index. Displacement errors include every push and rounding error.
    No assumption of a controller route to either collision. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
  EarlyGround SlideSpeed T11Ground T11Facing EastTurn SecondTurn.
Import ListNotations PSSMesh T11Ground EastTurn SecondTurn.
Module Shortcut1194.
Local Open Scope Z_scope.

Definition walls data table :=
  map (EastTurn.yaw data table) [1194;1038;1189] = map (@Some Z) [-1297;27556;-10825].
Definition chain i j k h :=
  turns (-1297) i j /\ turns 27556 j k /\ turns (-10825) k h.
Definition incoming h := -21650-h.
Definition index h := (65536+h)/16.
Definition reverse_turn := forall k h,
  -32768 <= k <= 32767 -> -16384 <= h < 0 ->
  bounce (-10825) k = h -> k = incoming h.
Lemma reverse_checked : reverse_turn.
Proof.
  unfold reverse_turn, bounce, turn, incoming. intros k h K H E.
  destruct (short_spec (-10825-(k - -10825))) as [_ [m M]]. lia.
Qed.
Definition angles :=
  chain (-6858) 4264 (-14688) (-6962) /\ chain 213 (-2807) (-7617) (-14033) /\
  (forall i j k h, -32768 <= i <= 32767 -> -32768 <= j <= 32767 ->
    -32768 <= k <= 32767 -> chain i j k h -> -14592 <= h <= -13984 ->
    k = incoming h /\ j = 11226 + h /\ i = -13820 - h).
Lemma angles_checked : angles.
Proof.
  split; [unfold chain, turns, passes, bounce, turn, short; vm_compute; intuition discriminate|].
  split; [unfold chain, turns, passes, bounce, turn, short; vm_compute; intuition discriminate|].
  intros i j k h I J K [[_ A] [[_ B] [_ C]]] H.
  pose proof (reverse_checked k h K ltac:(lia) C) as D.
  unfold incoming in *. unfold bounce, turn in A,B.
  destruct (short_spec (27556-(j-27556))) as [_ [r Rr]].
  destruct (short_spec (-1297-(i - -1297))) as [_ [s Ss]]. lia.
Qed.

Definition upper c e :=
  match e with
  | Init_float32 a => T11Facing.bounded a && negb (Float32.cmp Clt c a)
  | _ => false end.
Definition sector (d : list init_data) f start count := forallb f (firstn count (skipn start d)) = true.
Definition tables (d:list init_data) :=
  sector d (lower (single_int (-1))) 3072 248 /\
  sector d (lower (word 3211640832)) 3320 776 /\
  sector d (upper (word 1052639232)) 4096 248 /\
  sector d (lower (word 3209166848)) 3518 249 /\
  sector d (lower (word 1059061760)) 4542 249 /\
  sector d (lower (word 3207331840)) 3616 39 /\
  sector d (lower (word 1060896768)) 4640 39.
Definition lookup (d:list init_data) h a b :=
  nth_error d (Z.to_nat (index h)) = Some (Init_float32 a) /\
  nth_error d (Z.to_nat (1024+index h)) = Some (Init_float32 b).
Lemma use_sector d f start count i a :
  sector d f start count -> nth_error d i = Some a ->
  (start <= i < start+count)%nat -> f a = true.
Proof.
  intros D E B. unfold sector in D.
  apply (proj1 (forallb_forall _ _) D). exact (member _ _ _ _ _ B E).
Qed.

Local Open Scope R_scope.
Lemma low a c :
  lower c (Init_float32 a) = true -> finite32 c -> real32 c <= real32 a.
Proof.
  unfold lower. rewrite andb_true_iff, negb_true_iff. intros [U L] F.
  apply T11Facing.unit in U as [A _]. exact (T11Facing.no_lt _ _ A F L).
Qed.
Lemma high a c :
  upper c (Init_float32 a) = true -> finite32 c -> real32 a <= real32 c.
Proof.
  unfold upper. rewrite andb_true_iff, negb_true_iff. intros [U L] F.
  apply T11Facing.unit in U as [A _]. exact (T11Facing.no_lt _ _ F A L).
Qed.
Definition aimed d := forall h a b,
  (-14592 <= h <= -13984)%Z -> lookup d (incoming h) a b ->
  forall x z X Zp t u v,
    x <= 1041 -> z + 4/5*(x-1041) <= -5644 ->
    1888 <= X -> -5820 <= Zp -> 0 <= t ->
    X = x - t*real32 a + u -> Zp = z - t*real32 b + v ->
    749 < v + 47/43*u.
Lemma aimed_checked d : tables d -> aimed d.
Proof.
  intros [_ [_ [_ [_ [_ [A B]]]]]] h a b H [J K] x z X Zp t u v W O P Q T M N.
  assert (I : (3616 <= index (incoming h) <= 3654)%Z)
    by (unfold index, incoming; split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (low _ _ (use_sector _ _ _ _ _ _ A J ltac:(lia))
    ltac:(vm_compute; reflexivity)) as L.
  pose proof (low _ _ (use_sector _ _ _ _ _ _ B K ltac:(lia))
    ltac:(vm_compute; reflexivity)) as Rb.
  change (-11272192 * /16777216 <= real32 a) in L.
  change (12320768 * /16777216 <= real32 b) in Rb.
  pose proof (Rmult_le_compat_l t _ _ T L).
  pose proof (Rmult_le_compat_l t _ _ T Rb). lra.
Qed.

(** For a positive-speed direct quarter the gate gives an X bound.
    Use it twice. First remove the shallow section of the outgoing
    quadrant. Then bound both the incoming and outgoing slopes. *)
Definition crossing d := forall k h a b c e s p q,
  (-32768 <= k <= 32767)%Z -> (-16384 <= h < 0)%Z ->
  bounce (-10825) k = h -> lookup d k a b -> lookup d h c e ->
  small_speed s -> 0 <= real32 s <= 323 ->
  let vx := Float32.mul c s in let vz := Float32.mul e s in
  finite_position p -> finite_position q -> small_speed vx -> small_speed vz ->
  993 <= real32 p -> real32 q <= -5614 -> gate p q vx vz = true ->
  (h <= -12417)%Z /\
  forall x z X Zp t u v r w y,
    z + 4/5*(x-1041) <= -5644 -> Zp <= -6168 + 227/134*(X-1683) ->
    0 <= t -> X = x - t*real32 a + u -> Zp = z - t*real32 b + v ->
    0 <= r -> real32 p = X + r*real32 vx + w -> real32 q = Zp + r*real32 vz + y ->
    v + 4/5*u <= 128 -> 135 < y + 2/5*w.

Lemma crossing_checked d : tables d -> crossing d.
Proof.
  intros [Unit [A [B [C [D _]]]]] k h a b c e s p q K H E [L M] [J O] S U
    vx vz P Q V W Xg Zg G.
  destruct (limits _ _ _ _ P Q V W Xg Zg G) as [[F Lx] [Y Rz]].
  unfold expected, rate, err in F,Y. unfold scalar_value in Rz.
  assert (West : real32 vx < -300) by lra.
  assert (Ang : (h <= -12417)%Z).
  { destruct (Z_le_gt_dec h (-12417)); [assumption|].
    assert (I : (3320 <= index h <= 4095)%Z) by (unfold index;
      split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
    pose proof (use_sector _ _ _ _ _ _ A J ltac:(lia)) as T.
    pose proof (low _ _ T ltac:(vm_compute; reflexivity)) as N.
    change (-15581184 * /16777216 <= real32 c) in N.
    unfold lower in T. apply andb_true_iff in T as [T _].
    apply T11Facing.unit in T as [Fc Cc].
    pose proof (proj2 (T11Facing.product _ _ Fc Cc S)) as Mul.
    destruct (exact_int (-300) ltac:(lia)) as [R3 _].
    change (real32 (single_int (-300)) = -300) in R3.
    assert (-300 <= real32 vx).
    { unfold vx. rewrite Mul, <- R3, <- (rn_repr (single_int (-300))).
      apply rn_le. clear -U R3 N. nra. }
    lra. }
  assert (I : (3072 <= index h <= 3319)%Z) by (unfold index;
      split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (use_sector _ _ _ _ _ _ B O ltac:(lia)) as T.
  pose proof (high _ _ T ltac:(vm_compute; reflexivity)) as N.
  change (real32 e <= 12451840 * /33554432) in N.
  unfold upper in T. apply andb_true_iff in T as [T _].
  apply T11Facing.unit in T as [Fe Ce].
  pose proof (proj2 (T11Facing.product _ _ Fe Ce S)) as Mul.
  destruct (exact_int 120 ltac:(lia)) as [R1 _].
  change (real32 (single_int 120) = 120) in R1.
  assert (South : real32 vz <= 120).
  { unfold vz. rewrite Mul, <- R1, <- (rn_repr (single_int 120)).
    apply rn_le. clear -U R1 N. nra. }
  assert (WestMax : -323 <= real32 vx).
  { pose proof (use_sector _ _ _ _ _ _ Unit J ltac:(lia)) as T1.
    unfold lower in T1. apply andb_true_iff in T1 as [T1 _].
    apply T11Facing.unit in T1 as [Fc Cc].
    pose proof (proj2 (T11Facing.product _ _ Fc Cc S)) as Mx.
    destruct (exact_int (-323) ltac:(lia)) as [Rm _].
    change (real32 (single_int (-323)) = -323) in Rm.
    unfold vx. rewrite Mx, <- Rm, <- (rn_repr (single_int (-323))).
    apply rn_le. clear -U Rm Cc. nra. }
  assert (Start : -5640 < real32 q) by lra.
  split; [exact Ang|].
  pose proof (reverse_checked k h K H E) as Rev.
  assert (Bin : (3518 <= index k <= 3766)%Z)
    by (unfold incoming in Rev; unfold index;
      split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
  pose proof (low _ _ (use_sector _ _ _ _ _ _ C L ltac:(lia))
    ltac:(vm_compute; reflexivity)) as Lo.
  pose proof (low _ _ (use_sector _ _ _ _ _ _ D M ltac:(lia))
    ltac:(vm_compute; reflexivity)) as Hi.
  change (-13107200 * /16777216 <= real32 a) in Lo.
  change (10485760 * /16777216 <= real32 b) in Hi.
  intros x z X Zp t u v r w y Init Last Dt Ax Az Dr Bx Bz Cor.
  pose proof (Rmult_le_compat_l t _ _ Dt Lo).
  pose proof (Rmult_le_compat_l t _ _ Dt Hi).
  assert (B2 : r * real32 vz <= - (2/5) * (r * real32 vx)).
  { pose proof (Rmult_le_compat_l r (real32 vz) (-(2/5)*real32 vx) Dr ltac:(lra)).
    lra. }
  lra.
Qed.

Definition boundary :=
  walls EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
  walls EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
  reverse_turn /\ angles /\ aimed T11Facing.jp /\ aimed T11Facing.us /\
  crossing T11Facing.jp /\ crossing T11Facing.us.
Lemma jp_table : tables T11Facing.jp.
Proof. do 6 (split; [vm_compute; reflexivity|]). vm_compute; reflexivity. Qed.
Lemma us_table : tables T11Facing.us.
Proof. do 6 (split; [vm_compute; reflexivity|]). vm_compute; reflexivity. Qed.
Theorem checked : boundary.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact reverse_checked|]. split; [exact angles_checked|].
  split; [exact (aimed_checked _ jp_table)|]. split; [exact (aimed_checked _ us_table)|].
  exact (conj (crossing_checked _ jp_table) (crossing_checked _ us_table)).
Qed.
End Shortcut1194.

Theorem shortcut1194_checked : Shortcut1194.boundary.
Proof. exact Shortcut1194.checked. Qed.
