(** Earlier airborne steering on the uphill return from 1188.
    We grant a change to airborne butt slide within 512 of the observed
    heading and allow a fresh stick each movement. The target band also
    grants 512 on the next ground launch. This is a necessary test for
    the recorded exit, not a characterization of all possible exits. *)
From Coq Require Import Reals Lra ZArith Lia List Bool.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import RailGate T11Facing AirLip RorySteering
 NearFinish Direct1597 AimLaunch EarlyGround StaticGap Headroom PinLastWall
 Brake868 Plane32 SkipGround.

Module AimAir.
Module A := AirLip.
Module S := RorySteering.
Module N := NearFinish.
Module D := Direct1597.
Module F := T11Facing.
Module E := EarlyGround.
Local Open Scope R_scope.

Definition fast b v := real32 b<=308 /\ 291264/1000<=real32 v.
Definition approach table n b v :=
 exists a y k, (-4708<=a<= -3684 /\ -23920<=y<= -22896)%Z /\
   A.flight (S.tick table) a b n (y+65536*k)%Z v.

Lemma time table n b v : A.forward_bound table -> approach table n b v ->
 (36<=n)%Z /\ (fast b v -> (47<=n)%Z).
Proof.
 intros B (a&y&k&[L U]&P).
 destruct (B _ _ _ _ _ P) as [T [_ R]].
 assert (D0:(18188<=Z.abs (y+65536*k-a))%Z)
  by (destruct (Z_le_gt_dec k 0);lia).
 split; [lia|]. intros [M V]. apply IZR_le in D0.
 destruct (Z_le_gt_dec n 46) as [K|K]; [apply IZR_le in K;exfalso;lra|lia].
Qed.

(** No bounce. D.ordinary includes the rounded vertical add on each
    quarter. Grant the final landing up to 80 above the proposed Y. *)
Definition direct n start Y :=
 exists q mid, (1<=q<=4)%Z /\ D.ordinary start (4*(n-1)+q)%Z mid /\
 Y<=real32 mid+80.
Lemma falling n start Y : (36<=n)%Z -> direct n start Y ->
 Y+1822<=real32 start /\ ((47<=n)%Z -> Y+2647<=real32 start).
Proof.
 intros T (q&mid&Q&P&H).
 set (m:=(4*(n-1)+q)%Z) in *.
 pose proof (proj2 (D.height _ _ _ P)) as U.
 assert (I:(141<=m)%Z) by (unfold m;lia).
 unfold D.dist in U.
 replace (m <? 76)%Z with false in U by (symmetry;apply Z.ltb_ge;lia).
 rewrite plus_IZR,mult_IZR,minus_IZR in U.
 split.
 - apply IZR_le in I. lra.
 - intro T1. assert (J:(185<=m)%Z) by (unfold m;lia).
   apply IZR_le in J. lra.
Qed.

(** One bounce before landing. N.height uses half units and grants
    the first contact a snap of 79 and a full rebound. The final
    movement can rise by up to 37.5 before another snap. Allow 120
    total for that movement, final snap and accumulated error. *)
Definition rebound n start Y :=
 exists i j, (1<=i /\ 0<=j /\ i+j=n-1)%Z /\
  2*(Y-real32 start-120)<=IZR (N.height i j).
Lemma bounced n start Y : (36<=n)%Z -> rebound n start Y ->
 Y+215<=real32 start /\ ((47<=n)%Z -> Y+1593/2<=real32 start).
Proof.
 intros T (i&j&[I [J K]]&H).
 destruct (N.bounds i j I J ltac:(lia)) as [B [_ C]].
 split.
 - assert (L:(N.height i j<= -670)%Z) by lia.
   apply IZR_le in L. lra.
 - intro T1. assert (L:(N.height i j<= -1833)%Z) by lia.
   apply IZR_le in L. lra.
Qed.

Definition prices table := forall n b v start Y, approach table n b v ->
 (direct n start Y \/ rebound n start Y) ->
 (36<=n)%Z /\ Y+215<=real32 start /\
 (fast b v -> (47<=n)%Z /\ Y+1593/2<=real32 start).
Lemma prices_ok table : A.forward_bound table -> prices table.
Proof.
 intros H n b v start Y P R. destruct (time _ _ _ _ H P) as [T U].
 split; [exact T|].
 destruct R as [R|R].
 - destruct (falling _ _ _ T R) as [L K].
   split;[lra|]. intro V. specialize (U V). specialize (K U). split; [exact U|lra].
 - destruct (bounced _ _ _ T R) as [L K].
   split; [exact L|]. intro V. exact (conj (U V) (K (U V))).
Qed.

(** Compare with the entire generated pair of road triangles.
    Query projection and use of this support are explicit. *)
Definition required d table := forall i t x y z n b v start,
 StaticGap.is_face StaticGap.upward d i t ->
 (t=PinLastWall.start_floor \/ t=PinLastWall.end_floor) ->
 (-8192<=x<=8192 /\ -8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) ->
 approach table n b v ->
 let Y := real32 (Headroom.height t x z) in
 (direct n start Y \/ rebound n start Y) ->
 -1731<=real32 start /\ (fast b v -> -2299/2<=real32 start) /\
 (direct n start Y -> -124<=real32 start /\ (fast b v -> 701<=real32 start)).
Lemma target d table : A.forward_bound table -> AimLaunch.level d -> required d table.
Proof.
 intros H G i t x y z n b v start F0 U [X Z0] P R Y M.
 destruct (proj2 (G _ _ _ _ _ F0 X Z0 P) U) as [L _].
 change (-1946<=Y) in L.
 destruct (prices_ok _ H _ _ _ _ _ R M) as [T [B C]].
 split; [lra|]. split.
 - intro V. destruct (C V) as [_ K]. lra.
 - intro W. destruct (falling _ _ _ T W) as [Q K].
   split; [lra|]. intro V. specialize (K (proj1 (C V))). lra.
Qed.

(** Static source region along the 1188 return. Only the much higher
    road can evade this ceiling. Require the actual selected launch
    height to lie at or below zero. *)
Module B := Brake868.
Module D0 := StaticGap.
Local Open Scope Z_scope.
Definition safe t :=
 (B.high B.px t <? 850) || (2500 <? B.low B.px t) ||
 (B.high B.z t <? -5800) || (-2600 <? B.low B.z t) ||
 (B.high B.y t <=? -1812) || (1 <=? B.low B.y t).
Definition scan d :=
 forallb (fun a=>match a with Some t=>safe t | _=>false end)
    (D0.group D0.upward (D0.whole d))=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition source d start :=
 exists i t x y z, D0.is_face D0.upward d i t /\
 (850<=x<=2500 /\ -5800<=z<= -2600)%Z /\
 E.projected t (IZR x) y (IZR z) /\
 start=Headroom.height t x z /\ real32 start<=0.
Lemma low d start : scan d -> Plane32.all_faces d ->
 source d start -> real32 start<= -1811.
Proof.
 intros M F0 (i&t&x&y&z&T&[X Z0]&Q&->&S0).
 unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ (D0.member _ _ _ _ T)). change (safe t=true) in M.
 unfold safe in M. rewrite !orb_true_iff,!Z.ltb_lt,!Z.leb_le in M.
 destruct T as [I [J W]]. unfold D0.upward in W.
 apply andb_true_iff in W as [_ W]. apply negb_true_iff in W.
 destruct (proj2 (F0 i t I J W) x y z ltac:(lia) ltac:(lia) Q) as [_ U].
 destruct (SkipGround.project _ _ _ _ Q) as [A [L [C _]]].
 unfold SkipGround.spans in A,L,C.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 assert (Y:(B.high B.y t<= -1812 \/ 1<=B.low B.y t)%Z) by lia.
 unfold Headroom.height in *. destruct Y as [K|K]; apply IZR_le in K;lra.
Qed.
Definition blocked d table := forall n b v start Y,
 source d start -> approach table n b v -> -1946<=Y ->
 (direct n start Y \/ rebound n start Y) -> False.
Lemma block d table : scan d -> Plane32.all_faces d -> prices table -> blocked d table.
Proof.
 intros M F0 T n b v start Y L Q H V. pose proof (low _ _ M F0 L).
 destruct (T _ _ _ _ _ Q V) as [_ [K _]]. lra.
Qed.
Definition boundary :=
 blocked E.jp F.jp /\ blocked E.us F.us /\
 prices F.jp /\ prices F.us /\
 required E.jp F.jp /\ required E.us F.us.
Theorem checked : boundary.
Proof.
 destruct A.checked as [_ [_ [[_ [_ [J _]]] [_ [_ [U _]]]]]].
 destruct AimLaunch.checked as [_ [_ [L [M _]]]].
 destruct scans as [C D1]. destruct Plane32.checked as [P Q].
 split;[exact (block _ _ C P (prices_ok _ J))|].
 split;[exact (block _ _ D1 Q (prices_ok _ U))|].
 exact (conj (prices_ok _ J) (conj (prices_ok _ U)
   (conj (target _ _ J L) (target _ _ U M)))).
Qed.
End AimAir.
Theorem aim_air_checked : AimAir.boundary.
Proof. exact AimAir.checked. Qed.
