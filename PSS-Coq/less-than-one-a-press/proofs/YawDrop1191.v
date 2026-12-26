(** Escaping 1191 after changing the approach. Use a separating line
    parallel to 1191, so a velocity need not point east to be excluded.
    No fixed start, incoming yaw, speed sign or first/lower push. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed ChargeLimit
  T11Ground T11Facing AirSteering Return1191 Flight1191 Void1191 Drop1191
  YawControl Yaw1201 Timing1015 InsideRail WallOrders.
Import ListNotations.
Module YawDrop1191.
Module G := T11Ground.
Module D := Drop1191.
Module A := Flight1191.
Module F := T11Facing.
Local Open Scope R_scope.

Definition line (x z:float32) := 3*real32 z - 2*real32 x.
Definition speed v := finite32 v /\ -512 <= real32 v <= 512.
Definition motion v := Float32.mul D.grade (D.divide v).
Lemma motion_ok v : speed v ->
  finite32 (motion v) /\
  -1/1000 <= real32 (motion v) - 16593842/67108864 * real32 v <= 1/1000.
Proof.
  intros [V H]. destruct (quarter _ V) as [U [P _]].
  pose proof (G.round8 (real32 v / 4) ltac:(lra)).
  assert (E : real32 D.grade = 16593842/16777216) by reflexivity.
  unfold motion,D.divide.
  destruct (G.mul13 D.grade _ ltac:(vm_compute; reflexivity) U
    ltac:(rewrite E; lra)) as [J [_ K]]. rewrite E in K. split; [exact J|lra].
Qed.

(** Coordinates at the radius-50 query may include any prior pushes.
    Keep the full width of this triangle plus margins. *)
Definition upper x z :=
  finite32 x /\ finite32 z /\ 800 <= real32 x <= 1900 /\
  -7000 <= real32 z <= -5900 /\
  finite32 (D.dist x z) /\ -50 <= real32 (D.dist x z) <= 50.
Lemma nx : real32 D.nx = -9306325/16777216. Proof. reflexivity. Qed.
Lemma nz : real32 D.nz = 13959488/16777216. Proof. reflexivity. Qed.
Lemma push x z : upper x z ->
  finite32 (D.shift 50 x z) /\ -1 <= real32 (D.shift 50 x z) <= 101 /\
  -1/50 <= real32 (D.shift 50 x z) -
   (50 - (-9306325/16777216*real32 x + 13959488/16777216*real32 z + 12591145/2048)) <= 1/50.
Proof.
  intros (X&Z0&H&I&J&L).
  assert (E : real32 D.off = 12591145/2048) by reflexivity.
  destruct (G.mul13 D.nx x ltac:(vm_compute; reflexivity) X ltac:(rewrite nx; lra))
    as [B [_ P]]. rewrite nx in P.
  destruct (G.mul13 D.nz z ltac:(vm_compute; reflexivity) Z0 ltac:(rewrite nz; lra))
    as [C [_ Q]]. rewrite nz in Q.
  destruct (G.plus13 _ _ B C ltac:(lra)) as [K [_ R]].
  destruct (G.plus13 _ D.off K ltac:(vm_compute; reflexivity) ltac:(lra)) as [_ [_ S]].
  destruct (exact_int 50 ltac:(lia)) as [M N].
  destruct (Return1191.minus18 _ _ N J ltac:(lra)) as [U T].
  split; [exact U|]. unfold D.shift, D.dist in *. lra.
Qed.

Definition attempt p n k v := Float32.add (D.step p n k) (motion v).
Lemma attempted p n k v :
  finite32 p -> -7000 <= real32 p <= 7000 ->
  finite32 n -> -1 <= real32 n <= 1 ->
  finite32 k -> -1 <= real32 k <= 101 -> speed v ->
  finite32 (attempt p n k v) /\
  -1/400 <= real32 (attempt p n k v) -
   (real32 p + real32 n * real32 k + 16593842/67108864 * real32 v) <= 1/400.
Proof.
  intros P H N I K J V. destruct (motion_ok _ V) as [B R]. destruct V.
  assert (Q : -101 <= real32 n * real32 k <= 101) by nra.
  destruct (G.mul13 _ _ N K ltac:(lra)) as [C [_ S]].
  destruct (G.plus13 _ _ P C ltac:(lra)) as [U [_ T]].
  destruct (G.plus13 _ _ U B ltac:(lra)) as [W [_ L]].
  split; [exact W|]. unfold attempt,D.step. lra.
Qed.

Definition exit1191 x z vx vz p q :=
  upper x z /\ speed vx /\ speed vz /\
  p = attempt x D.nx (D.shift 50 x z) vx /\
  q = attempt z D.nz (D.shift 50 x z) vz /\
  1683 < real32 p /\ real32 q < -6267.
Definition separation := forall x z vx vz p q,
  exit1191 x z vx vz p q -> line p q < -22167 /\ line vx vz < -728.
Lemma separate : separation.
Proof.
  intros x z vx vz p q (H&V&W&E&F0&M&N).
  split; [unfold line; lra|]. subst p q.
  destruct (push _ _ H) as [K [J L]].
  destruct H as (X&Z0&A0&B&_).
  destruct (attempted x D.nx _ _ X ltac:(lra) ltac:(vm_compute; reflexivity)
    ltac:(rewrite nx; lra) K J V) as [_ P].
  destruct (attempted z D.nz _ _ Z0 ltac:(lra) ltac:(vm_compute; reflexivity)
    ltac:(rewrite nz; lra) K J W) as [_ Q].
  rewrite nx in P. rewrite nz in Q. unfold line. lra.
Qed.

(** Check the original sine tables. For negative speed the relevant
    heading is half a revolution away. The tests use the same rounded
    projection for both signs. *)
Local Open Scope Z_scope.
Definition dot a b := Float32.sub (Float32.mul (single_int 3) b)
                                  (Float32.mul (single_int 2) a).
Definition inner i := (1076 <=? i) && (i <? 2252).
Definition outer i := (692 <=? i) && (i <? 2636).
Definition test i r :=
  (inner i || negb (Float32.cmp Clt r (word 3222274048))) &&
  (inner ((i+2048) mod 4096) || negb (Float32.cmp Clt (word 1074790400) r)) &&
  (negb (outer i) || Float32.cmp Clt r (word 3196583936)) &&
  (negb (outer ((i+2048) mod 4096)) || Float32.cmp Clt (word 1049100288) r).
Definition near i := (916 <=? i) && (i <? 2412).
Definition angular i a b :=
  (negb (near i) || Float32.cmp Clt (word 1048576000) (Float32.sub a b)) &&
  (negb (near ((i+2048) mod 4096)) || Float32.cmp Clt (Float32.sub a b) (word 3196059648)).
Definition entry i t :=
  match t with
  | (Init_float32 a, Init_float32 b) =>
     F.bounded a && F.bounded b && test i (dot a b) && angular i a b
  | _ => false end.
Fixpoint scan i l :=
  match l with
  | [] => true
  | t::rest => if entry i t then scan (i+1) rest else false end.
Definition table d := scan 0 (F.dirs d).
Lemma jp : table F.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : table F.us = true. Proof. vm_compute. reflexivity. Qed.
Lemma row l n t : nth_error l n = Some t ->
  forall i, scan i l = true -> entry (i + Z.of_nat n) t = true.
Proof.
  revert l. induction n as [|n IH]; intros [|a l] E i H; try discriminate;
    cbn [scan] in H; destruct (entry i a) eqn:A0; try discriminate.
  - injection E as U. subst. rewrite Z.add_0_r. exact A0.
  - replace (i + Z.of_nat (S n)) with (i+1+Z.of_nat n) by lia.
    exact (IH l E _ H).
Qed.
Definition index h := (h mod 65536)/16.
Lemma read d h a b : table d = true ->
  A.lookup d h = Some (Init_float32 a, Init_float32 b) ->
  F.bounded a = true /\ F.bounded b = true /\ test (index h) (dot a b) = true /\ angular (index h) a b = true.
Proof.
  intros T R. pose proof (row _ _ _ R 0 T) as E.
  change (entry (0 + Z.of_nat (Z.to_nat (index h))) (Init_float32 a, Init_float32 b) = true) in E.
  rewrite Z2Nat.id, Z.add_0_l in E by (unfold index; apply Z.div_pos; [apply Z.mod_pos_bound|]; lia).
  cbn [entry] in E. rewrite !andb_true_iff in E. tauto.
Qed.
Local Open Scope R_scope.
Definition proj a b := 3*real32 b - 2*real32 a.
Lemma rounded a b : F.bounded a = true -> F.bounded b = true ->
  finite32 (dot a b) /\ -17/1000 <= real32 (dot a b) - proj a b <= 17/1000.
Proof.
  intros U V. destruct (F.unit _ U) as [X H]. destruct (F.unit _ V) as [Z0 I].
  destruct (exact_int 3 ltac:(lia)) as [L M]. destruct (exact_int 2 ltac:(lia)) as [P Q].
  destruct (G.mul13 _ _ M Z0 ltac:(rewrite L; lra)) as [B [_ Y]].
  destruct (G.mul13 _ _ Q X ltac:(rewrite P; lra)) as [C [_ S]].
  rewrite L in Y. rewrite P in S.
  destruct (Return1191.minus18 _ _ B C ltac:(lra)) as [K D0].
  split; [exact K|]. unfold dot,proj. lra.
Qed.

(** Use velocity, not facing, to determine the sector. *)
Definition inside h v :=
  (0 <= real32 v /\ inner (index h) = true) \/
  (real32 v <= 0 /\ inner ((index h+2048) mod 4096) = true).
Lemma cone d h a b v : table d = true ->
  A.lookup d h = Some (Init_float32 a, Init_float32 b) ->
  finite32 v -> -320 <= real32 v <= 320 ->
  line (Float32.mul a v) (Float32.mul b v) < -728 -> inside h v.
Proof.
  intros T L V S H.
  destruct (read _ _ _ _ T L) as [X [Z0 [K _]]].
  destruct (rounded _ _ X Z0) as [U B].
  destruct (F.unit _ X) as [P I]. destruct (F.unit _ Z0) as [Q J].
  destruct (G.mul13 _ _ P V ltac:(nra)) as [_ [_ R]].
  destruct (G.mul13 _ _ Q V ltac:(nra)) as [_ [_ W]].
  assert (G0 : proj a b * real32 v < -727).
  { unfold line in H. unfold proj. nra. }
  unfold test in K. rewrite !andb_true_iff in K.
  destruct K as [[[K M] _] _]. unfold inside.
  destruct (Rle_dec 0 (real32 v)) as [N|N].
  - left. split; [exact N|]. apply orb_true_iff in K as [K|K]; [exact K|].
    apply negb_true_iff in K.
    pose proof (F.no_lt _ (word 3222274048) U ltac:(vm_compute; reflexivity) K).
    assert (E : real32 (word 3222274048) = -9437184/4194304) by reflexivity.
    assert (-2267/1000 <= proj a b) by lra. exfalso. nra.
  - right. split; [lra|]. apply orb_true_iff in M as [M|M]; [exact M|].
    apply negb_true_iff in M.
    pose proof (F.no_lt (word 1074790400) _ ltac:(vm_compute; reflexivity) U M).
    assert (E : real32 (word 1074790400) = 9437184/4194304) by reflexivity.
    assert (proj a b <= 2267/1000) by lra. exfalso. nra.
Qed.

Local Open Scope Z_scope.
Lemma lift h j :
  exists i, 0 <= h + 16*j - 16*((index h+j) mod 4096) + 65536*i <= 15.
Proof.
  exists (-(h/65536+(index h+j)/4096)).
  pose proof (Z.div_mod h 65536 ltac:(lia)).
  pose proof (Z.div_mod (h mod 65536) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (h mod 65536) 16 ltac:(lia)).
  pose proof (Z.div_mod (index h+j) 4096 ltac:(lia)).
  unfold index in *. lia.
Qed.
Lemma enlarge h r k j : YawControl.budget h r k -> k <= 6144 ->
  inner ((index h+j) mod 4096) = true ->
  outer ((index r+j) mod 4096) = true /\
  (k <= 2560 -> near ((index r+j) mod 4096) = true).
Proof.
  intros [i B] A0. unfold inner,outer,near.
  rewrite !andb_true_iff,!Z.leb_le,!Z.ltb_lt.
  destruct (lift h j) as [a P]. destruct (lift r j) as [b Q].
  pose proof (Z.mod_pos_bound (index r+j) 4096 ltac:(lia)).
  intros H0. assert (i-b+a=0) by lia. lia.
Qed.
Lemma base_index h : (index h+0) mod 4096 = index h.
Proof.
  rewrite Z.add_0_r. apply Z.mod_small. unfold index.
  pose proof (Z.mod_pos_bound h 65536 ltac:(lia)).
  pose proof (Z.div_mod (h mod 65536) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (h mod 65536) 16 ltac:(lia)). lia.
Qed.

Definition boundary := D.boundary /\ separation /\
  table F.jp = true /\ table F.us = true.
Theorem checked : boundary.
Proof. exact (conj drop1191_checked (conj separate (conj jp us))). Qed.
End YawDrop1191.
Theorem yaw_drop1191_checked : YawDrop1191.boundary.
Proof. exact YawDrop1191.checked. Qed.
