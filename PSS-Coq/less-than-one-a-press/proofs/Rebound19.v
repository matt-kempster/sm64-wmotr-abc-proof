(** Ordinary entry into the aimed 1606 and 1601 rebound boxes.
    The inverse wall/air enclosures are calculator inputs. Check here
    the ground-quarter budget and the impossibility of the resulting
    support regions on both generated meshes. No yaw restriction. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 SlideSpeed ChargeLimit T11Ground T11Facing T11Floor Rail1177 EarlyGround
 Brake868 MeshCasts FloorWindow SkipGround StaticGap InsideRail Plane32
 Headroom Outer975 Return1191 RorySteering Rebound14 SlideCarry Rebound19Cells.
Import ListNotations PSSMesh.
Module Rebound19.
Module G := SkipGround.
Module E := EarlyGround.
Module B := Brake868.
Module P := Plane32.
Module S := StaticGap.
Module Rb := Rebound14.
Module T := T11Facing.
Local Open Scope Z_scope.

(** A point on any qualifying face lies in the convex hull of its
    vertices. Use two tilted planes to separate the low regions near
    the edge. The bounds include integer coordinate truncation. *)
Definition separate (t:triangle) :=
 ((B.high B.px t <? 3770) || (4232 <? B.low B.px t) ||
  (B.high B.z t <? 6668) || (6990 <? B.low B.z t) ||
  (B.high B.y t <? -570) || (-480 <? B.low B.y t) ||
  (B.high (G.plane 15 36 (-100)) t <? 351000)) &&
 ((B.high B.px t <? 3280) || (3800 <? B.low B.px t) ||
  (B.high B.z t <? 6775) || (7330 <? B.low B.z t) ||
  (B.high B.y t <? -610) || (-500 <? B.low B.y t) ||
  (B.high (G.plane 7 39 (-100)) t <? 341300)) &&
 ((B.high B.px t <? 4543) || (4585 <? B.low B.px t) ||
  (B.high B.z t <? 6313) || (6552 <? B.low B.z t) ||
  (B.y (fst (fst t)) <? -318) || (-450 <=? B.low B.y t)) &&
 ((B.high B.px t <? 3380) || (4650 <? B.low B.px t) ||
  (B.high B.z t <? 6000) || (7240 <? B.low B.z t) ||
  (B.high B.y t <? -1000) || (B.high (G.plane 14 0 (-100)) t <=? 107200)).
Definition road : triangle :=
 ((5288,-318,6187),(4329,-450,6074),(4549,-420,6654)).
Definition survey d :=
 forallb (fun u => match u with Some t => separate t | _=>false end)
    (S.group S.upward (S.whole d))=true.
Definition data d := survey d /\ S.is_face S.upward d 919 road.
Lemma meshes : data E.jp /\ data E.us.
Proof.
 split;split;[vm_compute;reflexivity| |vm_compute;reflexivity|];
 (unfold S.is_face;split;[lia|split;vm_compute;reflexivity]).
Qed.
Lemma read d i t : data d -> S.is_face S.upward d i t -> separate t=true.
Proof.
 intros [D _] F. unfold survey in D. rewrite forallb_forall in D.
 exact (D _ (S.member _ _ _ _ F)).
Qed.

Local Open Scope R_scope.
Definition site x y z :=
 (3770<=x<=4232 /\ 6668<=z<=6990 /\ -570<=y<= -480 /\
  351000<=15*x+36*z-100*y) \/
 (3280<=x<=3800 /\ 6775<=z<=7330 /\ -610<=y<= -500 /\
  341300<=7*x+39*z-100*y) \/
 (3380<=x<=4650 /\ 6000<=z<=7240 /\ -610<=y<= -480 /\
  107400<=14*x-100*y).
Definition query d i t x z :=
 S.is_face S.upward d i t /\ (-8192<=x<=8192)%Z /\
 (-8192<=z<=8192)%Z /\ MeshCasts.accepts x z t.
Definition at_cell t x z := P.at_height (P.make t) x z.
Lemma located d i t x z :
 P.all_faces d -> query d i t x z ->
 exists y, E.projected t (IZR x) y (IZR z) /\
 finite32 (at_cell t x z) /\ -1/8<=real32 (at_cell t x z)-y<=1/8.
Proof.
 intros D [[I [A W]] [X [Z0 Q]]].
 unfold S.upward in W. rewrite andb_true_iff,negb_true_iff in W.
 destruct (MeshCasts.projected _ _ _ Q) as [y L]. exists y.
 split;[exact L|]. exact (proj2 (D _ _ I A (proj2 W)) x y z X Z0 L).
Qed.
(** A common bound for every projected live floor in the departure
    corridor, including faces which cross its boundary. *)
Definition corridor x z := 3380<=x<=4650 /\ 6000<=z<=7240.
Lemma terrain d i t x z y :
 data d -> S.is_face S.upward d i t -> E.projected t x y z ->
 corridor x z -> (-1000<=B.high B.y t)%Z -> 14*x-100*y<=107200.
Proof.
 intros D F Q [X Z0] K. pose proof (read _ _ _ D F) as V.
 unfold separate in V. apply andb_true_iff in V as [_ V].
 destruct (G.project _ _ _ _ Q) as [A [_ [C R]]].
 specialize (R 14%Z 0%Z (-100)%Z). unfold G.spans in *.
 change (IZR (B.low (G.plane 14 0 (-100)) t)<=14*x+0*z+ -100*y<=
         IZR (B.high (G.plane 14 0 (-100)) t)) in R.
 rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in V. apply IZR_le in K.
 destruct V as [[[[[V|V]|V]|V]|V]|V];
    first [apply IZR_lt in V|apply IZR_le in V];lra.
Qed.
Local Transparent Float32.cmp Float32.compare.
Definition dry d := forall x z y i t,
 query d i t x z -> (-1000<=B.high B.y t)%Z ->
 corridor (IZR x) (IZR z) -> Rb.here y -> 98950<=14*IZR x-100*real32 y ->
 real32 y-real32 (at_cell t x z)<83 /\
 Float32.cmp Cgt y (Float32.add (at_cell t x z) (single_int 100))=false.
Lemma dry_ok d : P.all_faces d -> data d -> dry d.
Proof.
 intros A D x z y i t Q K R [W N] U.
 destruct (located _ _ _ _ _ A Q) as [h [M [F0 B0]]].
 pose proof (terrain _ _ _ _ _ _ D (proj1 Q) M R K).
 assert (Hi:-8192<=h<=8192).
 { destruct (proj1 Q) as [I [Q0 F1]].
   unfold S.upward in F1. rewrite andb_true_iff,negb_true_iff in F1.
   exact (proj1 (P.fit _ _ (proj1 (A _ _ I Q0 (proj2 F1))) _ _ _ M)). }
 destruct (exact_int 100 ltac:(lia)) as [C C0].
 destruct (P.plus15 _ _ F0 C0 ltac:(lra)) as [S0 S1].
 split;[lra|]. unfold Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Lt by (fold real32;lra).
 reflexivity.
Qed.

Definition empty d := forall i t x z y,
 S.is_face S.upward d i t -> E.projected t x y z -> ~site x y z.
Lemma empty_ok d : data d -> empty d.
Proof.
 intros D i t x z y F Q. pose proof (read _ _ _ D F) as V.
 unfold separate in V. repeat rewrite andb_true_iff in V.
 destruct V as [[[A B0] _] _].
 destruct (G.project _ _ _ _ Q) as [X [Y [Z0 R]]].
 unfold G.spans in *. intros [[L [M [N K]]]|[[L [M [N K]]]|[L [M [N K]]]]].
 - specialize (R 15%Z 36%Z (-100)%Z).
   change (IZR (B.low (G.plane 15 36 (-100)) t)<=15*x+36*z+ -100*y<=
           IZR (B.high (G.plane 15 36 (-100)) t)) in R.
   rewrite !orb_true_iff,!Z.ltb_lt in A.
   repeat destruct A as [A|A];apply IZR_lt in A;lra.
 - specialize (R 7%Z 39%Z (-100)%Z).
   change (IZR (B.low (G.plane 7 39 (-100)) t)<=7*x+39*z+ -100*y<=
           IZR (B.high (G.plane 7 39 (-100)) t)) in R.
   rewrite !orb_true_iff,!Z.ltb_lt in B0.
   repeat destruct B0 as [B0|B0];apply IZR_lt in B0;lra.
 - assert (J:(-1000<=B.high B.y t)%Z) by (apply le_IZR;lra).
   pose proof (terrain _ _ _ _ _ _ D F Q (conj L M) J). lra.
Qed.

(** Tighter than the old 130 per axis. Start with the length of the
    uncapped vector at update_sliding_angle. The loss bound charges
    every steering update, even if the route uses a wraparound. *)
Definition aim p n v :=
 Float32.add p (Float32.mul n (Float32.div v (single_int 4))).
Lemma component p n v :
 finite32 p -> -8192<=real32 p<=8192 -> finite32 n -> -1<=real32 n<=1 ->
 finite32 v -> -371<=real32 v<=371 ->
 -94<=real32 (aim p n v)-real32 p<=94.
Proof.
 intros F0 L F1 N V M. destruct (quarter _ V) as [Q [A _]].
 pose proof (T11Ground.round8 (real32 v/4) ltac:(lra)).
 assert (J:-93<=real32 (Float32.div v (single_int 4))<=93) by lra.
 destruct (T11Ground.mul13 _ _ F1 Q ltac:(nra)) as [U [_ C]].
 assert (K:-93<=real32 n*real32 (Float32.div v (single_int 4))<=93) by nra.
 destruct (P.plus15 _ _ F0 U ltac:(lra)) as [_ W]. unfold aim. lra.
Qed.
Definition run t px pz n vx vz j v :=
 Rb.here px /\ Rb.here pz /\ finite32 n /\ -1<=real32 n<=1 /\
 small_speed vx /\ small_speed vz /\
 (exists a b, Rb.leg t a (speed32 vx vz) j b v) /\
 (1<=j<=3)%Z /\ real32 v<=3604/10.
Definition budget t := forall px pz n vx vz j v,
 run t px pz n vx vz j v ->
 real32 (speed32 vx vz)<370 /\
 -94<=real32 (aim px n vx)-real32 px<=94 /\
 -94<=real32 (aim pz n vz)-real32 pz<=94.
Lemma budget_ok t : Rb.fast t -> budget t.
Proof.
 intros D px pz n vx vz j v [[A X] [[B0 Z0] [C [K [U [W [[a [b M]] [[J H] V]]]]]]]].
 pose proof (D _ _ _ _ _ M) as L. apply IZR_le in H.
 pose proof (IZR_le _ _ (Z.abs_nonneg (b-a))).
 assert (T0:real32 (speed32 vx vz)<370) by lra.
 pose proof (SlideCarry.positive _ _ U W).
 destruct (ChargeLimit.speed_err _ _ U W) as [_ G0]. unfold ChargeLimit.squares in G0.
 split;[exact T0|]. split.
 - apply component;try assumption;[exact (proj1 U)|nra].
 - apply component;try assumption;[exact (proj1 W)|nra].
Qed.

(** The calculator undoes all allowed pushes and encloses the support
    for any final ground attempt within the given per-axis budget.
    A floor at a large height gap from the feet is a separate case. *)
Definition covered px pz n vx vz x z h :=
 -94<=real32 (aim px n vx)-real32 px<=94 ->
 -94<=real32 (aim pz n vz)-real32 pz<=94 ->
 forall y, -9/8<=y-h<=9/8 -> site (IZR x) y (IZR z).
Definition reject d table := forall px pz n vx vz j v i t x z h,
 run table px pz n vx vz j v -> covered px pz n vx vz x z h ->
 query d i t x z -> ~(-1<=real32 (at_cell t x z)-h<=1).
Lemma reject_ok d table : P.all_faces d -> empty d -> budget table -> reject d table.
Proof.
 intros D A B0 px pz n vx vz j v i t x z h L C Q H.
 destruct (B0 _ _ _ _ _ _ _ L) as [_ [X Z0]].
 destruct (located _ _ _ _ _ D Q) as [y [M [_ F0]]].
 exact (A i t _ _ _ (proj1 Q) M (C X Z0 y ltac:(lra))).
Qed.

(** For 1601, undoing the two air updates puts the departure back
    on 1602. Prove this floor passes the query, and even an earlier
    eligible static floor in first-vertex order cannot give a drop. *)
Definition region (x z:Z) y :=
 (4543<=x<=4585 /\ 6313<=z<=6552)%Z /\ finite32 y /\ -483<=real32 y<= -399.
Lemma on_road d x z y :
 data d -> region x z y -> query d 919 road x z.
Proof.
 intros [_ D] [[X Z0] _]. split;[exact D|]. split;[lia|]. split;[lia|].
 left. split;[vm_compute;reflexivity|].
 unfold PSSWindow.passes,road,PSSWindow.det. cbn zeta. lia.
Qed.

Local Transparent Float32.cmp Float32.compare.
Lemma eligible d x z y : P.all_faces d -> data d -> region x z y ->
 Headroom.accepts_floor y (at_cell road x z).
Proof.
 intros A D R.
 destruct (located _ _ _ _ _ A (on_road _ _ _ _ D R)) as
  [h [(a&b&c&L&M&N&K&X&Y&Z0) [F0 B0]]].
 destruct R as [[[U V] [I J]] [W Q]].
 apply IZR_le in U,V,I,J.
 cbv beta iota zeta delta [road E.mix E.py E.pz fst snd] in X,Y,Z0.
 assert (G0:-425<=real32 (at_cell road x z)<= -410) by lra.
 pose proof (Outer975.trunc y) as T0.
 assert (G1:(-16384<=T11Floor.index y<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (Headroom.large_exact _ G1) as [P0 P1].
 destruct (exact_int 78 ltac:(lia)) as [B1 D1].
 pose proof (neg_value (single_int 78)) as D0.
 destruct (P.plus15 _ _ F0 (neg_finite _ D1) ltac:(lra)) as [H R].
 destruct (Return1191.minus18 _ _ P1 H ltac:(lra)) as [K0 R0].
 destruct (exact_int 0 ltac:(lia)) as [Z1 Z2].
 unfold Headroom.accepts_floor,Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra).
 reflexivity.
Qed.

Definition no_drop d := forall x z y, region x z y ->
 query d 919 road x z /\ Headroom.accepts_floor y (at_cell road x z) /\
 (forall i t, query d i t x z -> (-318<=B.y (fst (fst t)))%Z ->
 real32 y-real32 (at_cell t x z)<52 /\
 Float32.cmp Cgt y (Float32.add (at_cell t x z) (single_int 100))=false).
Lemma no_drop_ok d : P.all_faces d -> data d -> no_drop d.
Proof.
 intros A D x z y R. split;[exact (on_road _ _ _ _ D R)|].
 split;[exact (eligible _ _ _ _ A D R)|]. intros i t Q K.
 destruct (located _ _ _ _ _ A Q) as [h [M [F0 B0]]].
 destruct (G.project _ _ _ _ M) as [X [Y [Z0 _]]].
 destruct R as [[[U V] [I J]] [W N]]. apply IZR_le in U,V,I,J,K.
 pose proof (read _ _ _ D (proj1 Q)) as L. unfold separate in L.
 apply andb_true_iff in L as [L _]. apply andb_true_iff in L as [_ L].
 rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in L.
 unfold G.spans in X,Y,Z0.
 assert (Lo:-450<=h).
 { destruct L as [[[[[L|L]|L]|L]|L]|L];
    first [apply IZR_lt in L|apply IZR_le in L];lra. }
 assert (Hi:h<=8192).
 { destruct (proj1 Q) as [H [Q0 F1]].
   unfold S.upward in F1. rewrite andb_true_iff,negb_true_iff in F1.
   destruct (P.fit _ _ (proj1 (A _ _ H Q0 (proj2 F1))) _ _ _ M) as [[_ L0] _].
   exact L0. }
 destruct (exact_int 100 ltac:(lia)) as [C C0].
 destruct (P.plus15 _ _ F0 C0 ltac:(lra)) as [S0 S1].
 split;[lra|]. unfold Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Lt by (fold real32;lra).
 reflexivity.
Qed.

(** Consume every numbered inverse result. [bridge] describes the
    remaining calculator obligation: that this attempted launch and
    any required earlier support are enclosed by the reported boxes.
    Projection error is handled on the Rocq side. *)
Module C := Rebound19Cells.
Import C.
Local Open Scope Z_scope.
Definition sane r := (xl r <=? xh r) && (yl r <=? yh r) && (zl r <=? zh r).
Definition prior_ok r :=
 ((3770<=?xl r) && (xh r<=?4232) && (6668<=?zl r) && (zh r<=?6990) &&
  (-570<=?yl r) && (yh r<=? -480) && (351000<=?15*xl r+36*zl r-100*yh r)) ||
 ((3280<=?xl r) && (xh r<=?3800) && (6775<=?zl r) && (zh r<=?7330) &&
  (-610<=?yl r) && (yh r<=? -500) && (341300<=?7*xl r+39*zl r-100*yh r)) ||
 ((3380<=?xl r) && (xh r<=?4650) && (6000<=?zl r) && (zh r<=?7240) &&
  (-610<=?yl r) && (yh r<=? -480) && (107400<=?14*xl r-100*yh r)).
Definition gate_ok r :=
 (3380<=?xl r) && (xh r<=?4650) && (6000<=?zl r) && (zh r<=?7240) &&
 (98950<=?14*xl r-100*yh r).
Definition check r :=
 gate_ok (launch r) && (match prior r with Some p=>prior_ok p && sane p | _=>true end)
 && (sane (launch r) && (1<=?age r) && (age r<=?3)).
Definition all_rows := map key rows = seq 0 164 /\ forallb check rows=true.
Lemma checked_rows : all_rows. Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Definition inside r x y z :=
 IZR (xl r)<=IZR x<=IZR (xh r) /\ IZR (zl r)<=IZR z<=IZR (zh r) /\
 IZR (yl r)<=y<=IZR (yh r).
Ltac convert_bounds V :=
 rewrite !andb_true_iff,!Z.leb_le in V;
 repeat match type of V with _ /\ _ => let K:=fresh in destruct V as [V K];apply IZR_le in K;
  rewrite ?minus_IZR,?plus_IZR,?mult_IZR in K end; apply IZR_le in V.
Lemma in_prior r x y z : prior_ok r=true -> inside r x y z ->
 site (IZR x) y (IZR z).
Proof.
 unfold prior_ok,inside,site. rewrite !orb_true_iff.
 intros [[U|U]|U] [A [B0 D]].
 - left. convert_bounds U. split;[lra|]. split;[lra|]. split;lra.
 - right;left. convert_bounds U. split;[lra|]. split;[lra|]. split;lra.
 - right;right. convert_bounds U. split;[lra|]. split;[lra|]. split;lra.
Qed.
Lemma in_gate r x y z : gate_ok r=true -> inside r x y z ->
 corridor (IZR x) (IZR z) /\ 98950<=14*IZR x-100*y.
Proof.
 unfold gate_ok,inside,corridor. intros V [A [B0 D]]. convert_bounds V.
 split;[split;lra|lra].
Qed.

Definition bridge r t x y z px pz n vx vz u w :=
 inside (launch r) x (real32 y) z /\
 ((B.high B.y t< -1000)%Z ->
   -94<=real32 (aim px n vx)-real32 px<=94 ->
   -94<=real32 (aim pz n vz)-real32 pz<=94 ->
   exists p, prior r=Some p /\
     (forall h, -9/8<=h-real32 y<=9/8 -> inside p u h w)).
Definition blocked d table := forall r i t x y z px pz n vx vz v k s u w,
 In r rows -> Rb.here y -> query d i t x z -> query d k s u w ->
 run table px pz n vx vz (age r) v ->
 bridge r t x y z px pz n vx vz u w ->
 -1<=real32 (at_cell s u w)-real32 y<=1 ->
 Float32.cmp Cgt y (Float32.add (at_cell t x z) (single_int 100))=false.
Lemma blocked_ok d table : dry d -> reject d table -> blocked d table.
Proof.
 intros D R r i t x y z px pz n vx vz v k s u w I Y Q P0 L [A B0] H.
 destruct checked_rows as [_ W]. rewrite forallb_forall in W.
 specialize (W _ I). unfold check in W. apply andb_true_iff in W as [W _].
 apply andb_true_iff in W as [G0 V].
 destruct (Z_le_gt_dec (-1000) (B.high B.y t)) as [M|M].
 - destruct (in_gate _ _ _ _ G0 A) as [J U]. exact (proj2 (D _ _ _ _ _ Q M J Y U)).
 - exfalso. refine (R px pz n vx vz (age r) v k s u w (real32 y) L _ P0 H).
   intros DX DZ h H0. destruct (B0 ltac:(lia) DX DZ) as [p [E0 C0]].
   rewrite E0 in V. apply andb_true_iff in V as [V _].
   exact (in_prior p u h w V (C0 h H0)).
Qed.

Definition boundary :=
 T11Ground.source=true /\ ground_source=true /\ speed_source=true /\ Headroom.code /\ E.drop_guards=true /\
 dry E.jp /\ dry E.us /\ budget T.jp /\ budget T.us /\ empty E.jp /\ empty E.us /\
 reject E.jp T.jp /\ reject E.us T.us /\ no_drop E.jp /\ no_drop E.us /\
 all_rows /\ blocked E.jp T.jp /\ blocked E.us T.us.
Theorem checked : boundary.
Proof.
 destruct Rb.scans as [I J]. destruct RorySteering.checked as [[X _] [Y _]].
 destruct meshes as [A B0]. destruct P.checked as [D F0].
 pose proof (budget_ok _ (Rb.fast_ok _ I X)) as V.
 pose proof (budget_ok _ (Rb.fast_ok _ J Y)) as W.
 pose proof (empty_ok _ A) as G0. pose proof (empty_ok _ B0) as G1.
 split;[exact T11Ground.source_checked|]. split;[exact ground_source_checked|]. split;[exact speed_source_checked|].
 split;[exact Headroom.code_ok|]. split;[exact E.drop_guards_ok|].
 split;[exact (dry_ok _ D A)|]. split;[exact (dry_ok _ F0 B0)|].
 split;[exact V|]. split;[exact W|]. split;[exact G0|]. split;[exact G1|].
 split;[exact (reject_ok _ _ D G0 V)|]. split;[exact (reject_ok _ _ F0 G1 W)|].
 split;[exact (no_drop_ok _ D A)|]. split;[exact (no_drop_ok _ F0 B0)|].
 split;[exact checked_rows|]. split.
 - exact (blocked_ok _ _ (dry_ok _ D A) (reject_ok _ _ D G0 V)).
 - exact (blocked_ok _ _ (dry_ok _ F0 B0) (reject_ok _ _ F0 G1 W)).
Qed.
End Rebound19.
Theorem rebound19_checked : Rebound19.boundary.
Proof. exact Rebound19.checked. Qed.
