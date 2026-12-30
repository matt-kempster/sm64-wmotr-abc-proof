(** Target the fresh pre-slide heading that feeds the 1585 rebound.
    Begin AFTER 1188. Grant all 58 nearby wall normals in any order.
    Each counted turn passes the ordinary glancing guard and reverses
    speed sign. Positive speed at both ends implies pairs of turns in
    this model. Pushes without a turn have no bearing on the angle.
    We assume the deceleration budget explicitly and do not assume
    the controller can trigger a fresh slide at the endpoint. *)
From Coq Require Import List ZArith Lia Reals Lra.
From PSS.Proofs Require Import InsideRail EastTurn SecondTurn RoryThird
  WallOrders LipTurns Before1050.
Module AimTurns.
Module B := Before1050.
Module T := SecondTurn.
Module W := WallOrders.
Local Open Scope Z_scope.

(** When the incoming heading is close enough to a Z axis, the
    long rails give glancing contacts only. The two sides of the
    interval differ because the allowed normals have positive bias. *)
Lemma small_in a b j : B.edge a b -> -4861<=a-32768*j<=5461 ->
 exists i, 0<=a+b-32768*i<=204.
Proof.
 intros [n [P T0]] A.
 destruct (B.classify n P) as [q [d [D E]]].
 destruct (RoryThird.guards _ _ _ T0) as [_ [[i I] _]].
 destruct E as [L|L].
 - exists (2*q+2*i). lia.
 - exfalso. destruct T0 as [G _]. apply G.
   destruct (T.short_spec (n-a)) as [R [k K]].
   assert (Y:10923<=d-(a-32768*j)<=21845) by lia.
   assert (X:T.short (n-a)=32768*(q-j+2*k)+(d-(a-32768*j))) by lia.
   assert (P0:q-j+2*k=0 \/ q-j+2*k= -1) by lia.
   destruct P0.
   + rewrite Z.abs_eq by lia. lia.
   + rewrite Z.abs_neq by lia. lia.
Qed.

(** Track a signed representative modulo 32768. The first four
    pairs can each change this representative by at most 204. *)
Definition near_start a := -4249<=a<= -4057.
Lemma slow a k y : B.pairs a k y -> near_start a -> Z.of_nat k<=4 ->
 exists j, a-204*Z.of_nat k<=y-32768*j<=a+204*Z.of_nat k.
Proof.
 intros H A. unfold near_start in A.
 induction H as [|k b c y L IH E F]; intro K.
 - exists 0. rewrite Nat2Z.inj_0. lia.
 - rewrite Nat2Z.inj_succ in K |- *.
   destruct (IH ltac:(lia)) as [j J].
   destruct (small_in b c j E ltac:(lia)) as [p P].
   destruct (small_in c y (p-j) F ltac:(lia)) as [q Q].
   exists (j+q-p). lia.
Qed.

(** Subsequent pairs change this angle by at most 1200. Crossing
    the axis by pair 14 would put the original heading too close
    to that axis on unwinding the ordinary glancing tests. *)
Lemma window a k y : B.pairs a k y -> near_start a ->
 exists j, a-816-1200*Z.max 0 (Z.of_nat k-4)<=y-32768*j<=
           -1200+1200*Z.max 0 (Z.of_nat k-14).
Proof.
 intros H A. unfold near_start in A.
 induction H as [|k b c y L IH E F].
 - exists 0. rewrite Nat2Z.inj_0. lia.
 - destruct (Z_le_gt_dec (Z.of_nat (S k)) 4) as [K|K].
   + destruct (slow _ _ _ (B.more a k b c y L E F) A K) as [j J].
     exists j. lia.
   + destruct IH as [j J].
     destruct (B.one _ _ E) as [p P]. destruct (B.one _ _ F) as [q Q].
     exists (j+q-p). rewrite Nat2Z.inj_succ in K |- *.
     split;[lia|].
     destruct (Z_le_gt_dec (Z.of_nat k) 13);[|lia].
     destruct (Z_le_gt_dec (y-32768*(j+q-p)) (-1200));[lia|].
     assert (Ax:B.axial y 1200) by (exists (j+q-p);lia).
     pose proof (B.unwind _ _ _ (B.more a k b c y L E F) 1200) as U.
     rewrite Nat2Z.inj_succ in U.
     destruct (U ltac:(lia) Ax) as [v V]. lia.
Qed.

Lemma parity a k y : B.pairs a k y -> exists d, y=a+2*d.
Proof.
 intro H. induction H as [|k b c y L IH E F].
 - exists 0. lia.
 - destruct IH as [d D]. destruct E as [n [_ N]]. destruct F as [m [_ M]].
   destruct (RoryThird.guards _ _ _ N) as [_ [[i I] _]].
   destruct (RoryThird.guards _ _ _ M) as [_ [[j J] _]].
   exists (d+m-n+32768*(j-i)). lia.
Qed.
Definition sector y := -23408-512<=y<= -23408+512.
Definition bin y := -23216<=y<= -23201.
Lemma cost a k y : B.pairs a k y -> near_start a ->
 (sector y -> 38<=2*Z.of_nat k) /\
 (bin y -> 40<=2*Z.of_nat k) /\
 (a= -4196 -> y<> -23215).
Proof.
 intros H A. destruct (window _ _ _ H A) as [j J].
 destruct (parity _ _ _ H) as [d D].
 unfold near_start in A. unfold sector,bin. split;[lia|]. split;lia.
Qed.

(** The broader 1193 or 1194 to 1188 exit range already suffices
    for the budget exclusion without the slow first four pairs. *)
Lemma broad a k y : B.pairs a k y -> -5211<=a<= -3256 ->
  Z.of_nat k<=14 ->
  exists j, a-1200*Z.of_nat k<=y-32768*j<= -1200+1200*Z.max 0 (Z.of_nat k-10).
Proof.
 intros H A. induction H as [|k b c y L IH E F]; intro K.
 - exists 0. rewrite Nat2Z.inj_0. lia.
 - destruct (Z_le_gt_dec (Z.of_nat (S k)) 10).
   + destruct (B.sector _ _ _ (B.more a k b c y L E F)
                ltac:(lia) ltac:(lia) ltac:(lia)) as [j J].
     exists j. lia.
   + rewrite Nat2Z.inj_succ in *.
     destruct (IH ltac:(lia)) as [i I]. destruct (B.one _ _ E) as [p P].
     destruct (B.one _ _ F) as [q Q]. exists (i+q-p). lia.
Qed.
Lemma all_exits a k y : B.pairs a k y -> -5211<=a<= -3256 ->
 sector y -> 30<=2*Z.of_nat k.
Proof.
 intros H A Y. destruct (Z_le_gt_dec (Z.of_nat k) 14) as [K|K];[|lia].
 destruct (broad _ _ _ H A K) as [j J]. unfold sector in Y. lia.
Qed.

(** A path from the generated mesh uses actual triangle normals.
    Reachability, contact order and positioning are relaxed. *)
Definition wall d table a b :=
 exists tri n, In tri (LipTurns.all_walls d) /\ B.near tri=true /\
   EastTurn.surface_yaw table tri=Some n /\ T.turns n a b.
Inductive route d table (a:Z) : nat -> Z -> Prop :=
 | start : route d table a O a
 | pair : forall k b c y, route d table a k b ->
    wall d table b c -> wall d table c y -> route d table a (S k) y.
Lemma relax d table : B.data d table -> forall a k y,
 route d table a k y -> B.pairs a k y.
Proof.
 intros D a k y H. induction H as [|k b c y L IH E F].
 - apply B.none.
 - destruct E as (t&n&I&P&Y&T0). destruct F as (u&m&H&Q&V&R).
   exact (B.more a k b c y IH (B.includes _ _ D _ _ _ _ I P Y T0)
      (B.includes _ _ D _ _ _ _ H Q V R)).
Qed.
Definition checked_mesh d table :=
 B.data d table /\ EastTurn.yaw d table 1188=Some (-14177) /\
 forall a k y, route d table a k y ->
 (near_start a -> (sector y -> 38<=2*Z.of_nat k) /\
     (bin y -> 40<=2*Z.of_nat k) /\ (a= -4196 -> y<> -23215)) /\
 (forall h m, 16384<=h<=32767 -> T.turns (-1297) h m ->
   T.turns (-14177) m a -> sector y -> 30<=2*Z.of_nat k) /\
 (forall s:R, (291264/1000<=s)%R ->
   (s + IZR (2*Z.of_nat k) <= 10023270/32768 + 1/2)%R ->
   -5211<=a<= -3256 -> (2*Z.of_nat k<=14 /\ ~sector y)).
Lemma mesh d table : B.data d table -> EastTurn.yaw d table 1188=Some (-14177) ->
 checked_mesh d table.
Proof.
 intros D A. split;[exact D|]. split;[exact A|].
 intros a k y H. pose proof (relax _ _ D _ _ _ H) as L.
 split;[exact (cost _ _ _ L)|]. split.
 - intros h m R E F. apply (all_exits _ _ _ L).
   exact (proj1 (RoryThird.pair_ok _ _ _ E F) R).
 - intros s P V R.
   assert (K:2*Z.of_nat k<=14).
   { destruct (Z_le_gt_dec (2*Z.of_nat k) 14); [assumption|].
     assert (J:16<=2*Z.of_nat k) by lia. apply IZR_le in J. lra. }
   split;[exact K|]. intro Y. pose proof (all_exits _ _ _ L R Y). lia.
Qed.

Definition boundary := checked_mesh InsideRail.jp W.jp_atan /\
 checked_mesh InsideRail.us W.us_atan /\
 T.turns (-1297) 21564 (-24158) /\ T.turns (-14177) (-24158) (-4196) /\
 sector (-23215) /\ bin (-23215).
Theorem checked : boundary.
Proof.
 split;[apply mesh;[exact B.jp|vm_compute;reflexivity]|].
 split;[apply mesh;[exact B.us|vm_compute;reflexivity]|].
 unfold T.turns,T.passes,T.bounce,EastTurn.turn,T.short,sector,bin.
 vm_compute; intuition discriminate.
Qed.
End AimTurns.
Theorem aim_turns_checked : AimTurns.boundary.
Proof. exact AimTurns.checked. Qed.
