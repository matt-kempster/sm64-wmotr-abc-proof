(** The final grounded update into the j=1, n=21 finish.
    The calculator supplies the position, yaw band and wall ceiling.
    The speed computation uses the pre-cap slide components throughout
    this update, without extra wind, current or a change of action. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 SlideSpeed ChargeLimit T11Ground T11Facing Plane32 WallOrders
 RorySteering Rebound14.
Module FourBridge.
Local Open Scope Z_scope.

Definition bounded a := match a with
 | Init_int16 v => (0<=?Int.signed v) && (Int.signed v<=?8192)
 | _=>false end.
Definition scan tab := forallb bounded tab=true.
Lemma scans : scan WallOrders.jp_atan /\ scan WallOrders.us_atan.
Proof. split;vm_compute;reflexivity. Qed.

(** In the positive-Z dominant branch atan2s(z,x) returns plus or
    minus a lookup. Grant every table index and either sign, and any
    signed-16 representative of both angles. *)
Definition near_z tab slide := exists i t k,
 nth_error tab i=Some (Init_int16 t) /\
 (slide-65536*k=Int.signed t \/ slide-65536*k= -Int.signed t).
Definition forward slide yaw := exists k, -16384<=yaw-slide-65536*k<=16384.
Lemma incompatible tab slide yaw : scan tab -> near_z tab slide ->
 forward slide yaw -> -35014<=yaw<= -30917 -> False.
Proof.
 intros T (i&t&k&I&H) [r R] Y.
 unfold scan in T. rewrite forallb_forall in T.
 specialize (T _ (nth_error_In _ _ I)).
 change ((0<=?Int.signed t) && (Int.signed t<=?8192)=true) in T.
 rewrite andb_true_iff,!Z.leb_le in T. lia.
Qed.

Local Open Scope R_scope.
Lemma upper t y v n z u : RorySteering.tables t ->
 Rebound14.leg t y v n z u -> real32 v<=real32 u+2.853*IZR n.
Proof.
 intros T L. induction L as [|n z u w r L H D];[lra|].
 destruct D as (ang&a&c&m&K&V&X&M&N&W&->).
 destruct (T _ _ _ K) as [_ [_ [C A]]].
 pose proof (Rebound14.lower _ _ _ V X M N C (proj1 A)).
 rewrite plus_IZR. nra.
Qed.

Definition approach t tab x z := exists yaw slide b w a u,
 (-35014<=yaw<= -30917)%Z /\ forward slide yaw /\
 (-real32 z<real32 x<real32 z -> near_z tab slide) /\
 small_speed x /\ small_speed z /\ 0<real32 (speed32 x z) /\
 Rebound14.leg t yaw (speed32 x z) 1 b w /\
 Rebound14.leg t b w 21 a u /\ real32 u<=293.
Lemma velocity t tab x z : RorySteering.tables t -> scan tab ->
 approach t tab x z -> real32 (speed32 x z)<=356 /\ real32 z<=255.
Proof.
 intros T A (yaw&slide&b&w&a&u&Y&F&D&X&Z0&P&L&M&U).
 pose proof (upper _ _ _ _ _ _ T L).
 pose proof (upper _ _ _ _ _ _ T M).
 assert (S:real32 (speed32 x z)<=356) by lra. split;[exact S|].
 destruct (Rle_dec (real32 z) 255) as [B|B];[exact B|].
 destruct (ChargeLimit.speed_err _ _ X Z0) as [_ Q]. unfold ChargeLimit.squares in Q.
 assert (G:real32 x*real32 x<real32 z*real32 z) by nra.
 exfalso. refine (incompatible _ _ _ A _ F Y). apply D;split;nra.
Qed.

Definition raw p ny z :=
 Float32.add p (Float32.mul ny (Float32.div z (single_int 4))).
Lemma step p ny z : finite32 p -> -8192<=real32 p<=8192 ->
 finite32 ny -> 0<=real32 ny<=1.001 ->
 small_speed z -> real32 z<=255 ->
 real32 (raw p ny z)<=real32 p+64.
Proof.
 intros P B F Y [Z0 L] U.
 destruct (quarter _ Z0) as [Q [E _]].
 pose proof (T11Ground.round8 (real32 z/4) ltac:(lra)) as R.
 rewrite <-E in R.
 assert (K: -130<=real32 ny*real32 (Float32.div z (single_int 4))<=63.9) by (split;nra).
 destruct (T11Ground.mul13 _ _ F Q ltac:(lra)) as [G [_ M]].
 destruct (Plane32.plus15 _ _ P G ltac:(lra)) as [_ H]. unfold raw. lra.
Qed.

(** Accept arbitrary corrections that leave Z no higher than the
    larger of the requested coordinate and 563. *)
Inductive ground z (p:float32) : Z -> float32 -> Prop :=
 | start : ground z p 0 p
 | move n q ny r : ground z p n q ->
   finite32 q -> -8192<=real32 q<=8192 ->
   finite32 ny -> 0<=real32 ny<=1.001 ->
   (real32 r<=real32 (raw q ny z) \/ real32 r<=563) ->
   ground z p (n+1) r.
Lemma distance z p n r : small_speed z -> real32 z<=255 ->
 real32 p<=563 -> ground z p n r -> (0<=n)%Z /\ real32 r<=563+64*IZR n.
Proof.
 intros S U B G. induction G as [|n q ny r G [N J] Q X F Y R].
 - split;[lia|lra].
 - pose proof (step q ny z Q X F Y S U). split;[lia|].
   apply IZR_le in N. rewrite plus_IZR. lra.
Qed.
Definition bridge t tab := forall x z p n r,
 approach t tab x z -> real32 p<=563 -> (1<=n<=4)%Z -> ground z p n r ->
 real32 (speed32 x z)<=356 /\ real32 z<=255 /\
 real32 r<=819 /\ real32 r<851.15234375.
Lemma bridge_ok t tab : RorySteering.tables t -> scan tab -> bridge t tab.
Proof.
 intros T A x z p n r C B [_ N] G.
 destruct (velocity _ _ _ _ T A C) as [L U].
 destruct C as (yaw&slide&b&w&a&u&Y&F&D&X&Z0&_).
 destruct (distance _ _ _ _ Z0 U B G) as [_ H]. apply IZR_le in N.
 repeat split;lra.
Qed.
Definition boundary := speed_source=true /\
 bridge T11Facing.jp WallOrders.jp_atan /\ bridge T11Facing.us WallOrders.us_atan.
Theorem checked : boundary.
Proof.
 destruct RorySteering.checked as [[J _] [U _]]. destruct scans as [A B].
 exact (conj speed_source_checked (conj (bridge_ok _ _ J A) (bridge_ok _ _ U B))).
Qed.
End FourBridge.
Theorem four_bridge_checked : FourBridge.boundary.
Proof. exact FourBridge.checked. Qed.
