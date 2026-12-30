(** One movement before the quarter-two landing on 1541 or 1220.
    The inverse X/Z enclosures and candidate list come from airlead.cpp.
    This file checks the independent clock and vertical consequences,
    plus the exact vertical trajectories of the five listed examples. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source RailGate Mesh Brake868 EarlyGround Plane32
 T11Ground T11Facing PinLastWall PinShift AimBoxes Headroom Spent1541 Late1541
 BounceClock Flight1191 Direct1597.
Import ListNotations.
Module AirLead.
Local Open Scope Z_scope.

(** Use the same inputs, quarter steps and two ground lookups as AimBoxes.
    Record both floor heights independently of the approaching Y. *)
Definition cuts table second yaw x z :=
 let '(y,v):=AimBoxes.arrive table yaw in
 match PinShift.dir table y with
 | Some (Init_float32 a, Init_float32 c) =>
   let q:=AimBoxes.airq a c v in
   let p:=q (word x,word 3303968783,word z) in
   let '(u,_,w):=p in let '(r,_,s):=q p in
   match PinLastWall.ground true u w,PinLastWall.ground second r s with
   | Some h,Some k=>Some (PinLastWall.bits h,PinLastWall.bits k)
   | _,_=>None end
 | _=>None end.
Definition levels table :=
 cuts table true (-23728) 1153895687 3307760058=Some (3304208926,3304245707) /\
 cuts table false (-23727) 1153861183 3307758910=Some (3304208926,3304245707) /\
 cuts table true (-23721) 1153894999 3307762425=Some (3304209743,3304245707).
Lemma levels_ok : levels T11Facing.jp /\ levels T11Facing.us.
Proof. split; unfold levels; split; try split; vm_compute; reflexivity. Qed.

(** Vertical replay on the mesh. The input index is the zero-based
    collision triangle, with the runtime offset 683 for this group. *)
Fixpoint replay (j:Z) (n:nat) (h:float32) : float32 :=
 match n with
 | O=>h
 | S k=>Flight1191.air (replay j k h) (Spent1541.half (Spent1541.vel j (Z.of_nat k))) end.
Definition witness d j n id x z :=
 match Brake868.decode d (id-683) with
 | None=>false
 | Some t=> EarlyGround.inside x z t &&
   Float32.cmp Cge (Plane32.cy (Plane32.make t)) (word 1065098332) &&
   (Spent1541.vel j (4*n)=? -150) &&
   (PinLastWall.bits (replay j (Z.to_nat (4*n)) (Headroom.height t x z))=?3303968783)
 end.
Definition five d :=
 witness d 1 32 1599 5371 5860 && witness d 2 31 1601 4573 5935 &&
 witness d 3 29 1615 3104 6592 && witness d 4 28 1619 2720 5790 &&
 witness d 4 29 1615 3073 6116.
Lemma examples : five EarlyGround.jp=true /\ five EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

(** For the fourth poll back, the clock on entry to that update is
    total - 4. Reuse the generated mesh exclusion and the rounded
    comparison, even if the floor list picks a different triangle. *)
Definition limit d := forall total t x y z h,
 4<=total<65536 -> BounceClock.segment (total-4) t 1 ->
 Late1541.patch x y z -> finite32 y -> Late1541.surface d x z h ->
 Headroom.accepts_floor y h ->
 ((t+1) mod 65536<=30 \/ Float32.cmp Cgt (Float32.sub y h) (single_int 500)=false) ->
 total<=33.
Lemma limited d : Late1541.far d -> limit d.
Proof.
 intros G total t x y z h T C U V W X Y.
 destruct (BounceClock.count _ _ _ C) as [_ [K _]].
 rewrite Z.mod_small in K by lia.
 destruct Y as [Y|Y].
 - rewrite Z.mod_small in Y by lia. lia.
 - rewrite (proj2 (G _ _ _ _ U V W X)) in Y. discriminate.
Qed.

Definition timings j n := 1<=j /\ 0<=n /\ j+n<=33 /\ Spent1541.vel j (4*n)= -150.
Definition tests := flat_map (fun a=>map (fun b=>(Z.of_nat a,Z.of_nat b))
 (seq 0 34)) (seq 1 33).
Definition possible (r:Z*Z) :=
 let '(j,n):=r in (j+n<=?33) && (Spent1541.vel j (4*n)=? -150).
Definition selected := filter possible tests.
Definition bounds (r:Z*Z) :=
 let '(j,n):=r in let v:=Spent1541.sum j (Z.to_nat (4*n)) in
 (j<=?9) && (20<=?n) && (-12960<=?v) && (v<=? -5152).
Lemma survey : length selected=65%nat /\ forallb bounds selected=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma restrict j n : timings j n -> j<=9 /\ 20<=n /\
 -12960<=Spent1541.sum j (Z.to_nat (4*n))<= -5152.
Proof.
 intros [J [N [U V]]]. pose proof (proj2 survey) as C.
 rewrite forallb_forall in C. specialize (C (j,n)).
 assert (K:In (j,n) selected).
 { apply filter_In. split.
   - unfold tests. apply in_flat_map. exists (Z.to_nat j). split;[apply in_seq;lia|].
     apply in_map_iff. exists (Z.to_nat n). split;[rewrite !Z2Nat.id by lia;reflexivity|apply in_seq;lia].
   - unfold possible. rewrite andb_true_iff,Z.leb_le,Z.eqb_eq. auto. }
 specialize (C K). unfold bounds in C. rewrite !andb_true_iff,!Z.leb_le in C. tauto.
Qed.

Local Open Scope R_scope.
Definition fall (y:float32) := Float32.add y (word 3247833088).
Definition crossing := forall y, finite32 y -> -1919<=real32 y<= -1905 ->
 real32 (word 3304208926)<real32 (fall y) /\
 real32 (word 3304209743)<real32 (fall y) /\
 real32 (word 3304245707)-78<=real32 (fall (fall y))<=real32 (word 3304245707).
Lemma crosses : crossing.
Proof.
 intros y F0 Y.
 assert (A0:finite32 (word 3247833088)) by (vm_compute;reflexivity).
 assert (V:real32 (word 3247833088)= -75/4).
 { change (-9830400 * /524288= -75/4). lra. }
 destruct (T11Ground.plus13 _ _ F0 A0 ltac:(lra)) as [B0 [_ C]].
 destruct (T11Ground.plus13 _ _ B0 A0 ltac:(lra)) as [_ [_ D0]].
 unfold fall.
 change (real32 (word 3304208926)) with (-15874590 * /8192).
 change (real32 (word 3304209743)) with (-15875407 * /8192).
 change (real32 (word 3304245707)) with (-15911371 * /8192). lra.
Qed.
Definition needed := forall j n b y,
 timings j n -> Spent1541.arc j b (Z.to_nat (4*n)) y ->
 -1920<=real32 y<= -1904 ->
 -1277<real32 b< -283 /\
 (-1909<=real32 y -> -1266<real32 b).
Lemma enough : needed.
Proof.
 intros j n b y T R Y.
 destruct (restrict _ _ T) as [_ [_ [K M]]].
 destruct T as [J [N [U V]]].
 pose proof (Spent1541.height _ _ _ _ R) as X. rewrite Z2Nat.id in X by lia.
 apply IZR_le in K,M.
 assert (L0:IZR (4*n)<=128) by (apply IZR_le;lia).
 split;[lra|intros;lra].
Qed.
(** The last supported departure cannot be arbitrarily low. Grant a
    snap of 80 at the first bounce, including atypical early contact. *)
Definition launch := forall j n b y s k h,
 timings j n -> Spent1541.arc j b (Z.to_nat (4*n)) y ->
 -1920<=real32 y<= -1904 ->
 Direct1597.ordinary s k h -> (k<=4*j)%Z -> real32 b<=real32 h+80 ->
 -1358<real32 s /\ (-1909<=real32 y -> -1347<real32 s).
Lemma release : launch.
Proof.
 intros j n b y s k h T A0 Z0 W U V.
 destruct (enough _ _ _ _ T A0 Z0) as [[L M] Q].
 destruct (Direct1597.height _ _ _ W) as [K X].
 pose proof (proj1 (restrict _ _ T)).
 pose proof (Spent1541.mono 0 k ltac:(lia)) as G.
 change (0<=Direct1597.dist k)%Z in G.
 assert (J:IZR k<=36) by (apply IZR_le;lia).
 apply IZR_le in G. split;[lra|intro N;specialize (Q N);lra].
Qed.
Definition boundary :=
 levels T11Facing.jp /\ levels T11Facing.us /\ crossing /\
 five EarlyGround.jp=true /\ five EarlyGround.us=true /\
 limit EarlyGround.jp /\ limit EarlyGround.us /\ length selected=65%nat /\
 (forall j n, timings j n -> (j<=9 /\ 20<=n)%Z) /\ needed /\ launch.
Theorem checked : boundary.
Proof.
 destruct Late1541.checked as [_ [_ [_ [_ [J [U _]]]]]].
 destruct levels_ok as [A0 A1]. destruct examples as [C D0].
 split;[exact A0|]. split;[exact A1|]. split;[exact crosses|].
 split;[exact C|]. split;[exact D0|]. split;[exact (limited _ J)|].
 split;[exact (limited _ U)|]. split;[exact (proj1 survey)|].
 split;[intros j n T;pose proof (restrict _ _ T);tauto|exact (conj enough release)].
Qed.
End AirLead.
Theorem air_lead_checked : AirLead.boundary.
Proof. exact AirLead.checked. Qed.
