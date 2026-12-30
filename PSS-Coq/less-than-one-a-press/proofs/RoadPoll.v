(** Eight regions of support after the timer's 30th update.
    X,Z here are the game's integer floor-query coordinates after the
    body passes. Y is the single-precision foot height. This certificate
    does not assume any particular way of reaching the regions. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Integers Floats IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Floor Flight1191 Return1191 EarlyGround Brake868 SkipGround
 FloorWindow MeshCasts Outer975 Plane32 StaticGap Headroom BounceClock BounceLift Late1541.
Import ListNotations PSSMesh.
Module RoadPoll.
Module B := Brake868.
Module D := StaticGap.
Module G := SkipGround.
Module P := Plane32.
Module E := EarlyGround.
Module H := Headroom.
Module W := PSSWindow.
Local Open Scope Z_scope.

Record box := cell { tick:Z; label:Z; x0:Z; x1:Z; z0:Z; z1:Z; y0:Z; y1:Z }.
Definition blocks := [
 cell 31 1518 1526 1567 (-4063) (-4031) (-2097) (-1604);
 cell 32 1518 1431 1473 (-4385) (-4344) (-2097) (-1648);
 cell 33 1043 1343 1388 (-4702) (-4661) (-1995) (-1602);
 cell 34 1040 1294 1319 (-5037) (-4995) (-2087) (-1750);
 cell 35 1515 1231 1266 (-5366) (-5331) (-2279) (-1837);
 cell 36 1509 1192 1229 (-5697) (-5660) (-2256) (-1870);
 cell 37 1500 1160 1208 (-6028) (-5989) (-2324) (-1960);
 cell 38 1501 1155 1203 (-6358) (-6317) (-2271) (-1960)].
Definition inside r x z := x0 r<=x<=x1 r /\ z0 r<=z<=z1 r.
Definition edge r a b :=
 let x:=if B.z a <=? B.z b then x0 r else x1 r in
 let z:=if B.px a <=? B.px b then z1 r else z0 r in
 0<=?W.det x z a b.
Lemma on_edge r x z a b : inside r x z -> edge r a b=true -> 0<=W.det x z a b.
Proof.
 destruct a as [[u v] w],b as [[p q] s]. intros [[A B0] [C D0]].
 unfold edge,B.z,B.px,E.pz,W.det. cbn [fst snd].
 destruct (w<=?s) eqn:F;destruct (u<=?p) eqn:T;
 try apply Z.leb_le in F;try apply Z.leb_gt in F;
 try apply Z.leb_le in T;try apply Z.leb_gt in T;intros L;apply Z.leb_le in L;nia.
Qed.
Definition within r := (-8192<=?x0 r)&&(x1 r<=?8192)&&(-8192<=?z0 r)&&(z1 r<=?8192)
 &&(-8192<=?y0 r)&&(y1 r<=?8192)&&(x0 r<=?x1 r)&&(z0 r<=?z1 r)&&(y0 r<=?y1 r).
Definition under r t :=
 let '(a,b,c):=t in
 D.upward t && edge r a b && edge r b c && edge r c a && (B.high B.y t <? y0 r).
Definition start r := label r-683.
Definition anchor d r :=
 match B.decode d (start r) with
 | None=>false
 | Some t => (0<=?start r)&&(start r<?968)&&under r t end.
Definition priority (t:triangle) := B.y (fst (fst t)).
(** For slopes crossing the first two boxes, Y alone is too coarse.
    Bound 1000 Y - 135 Z at the triangle vertices as well. *)
Definition safe r base t :=
 (priority t <? priority base) ||
 (B.high B.px t <? x0 r) || (x1 r <? B.low B.px t) ||
 (B.high B.z t <? z0 r) || (z1 r <? B.low B.z t) ||
 (y1 r-499 <=? B.low B.y t) ||
 (1000*(y1 r-499) <=? B.low (G.plane 0 (-135) 1000) t + 135*z0 r).
Definition check d all r :=
 within r && anchor d r &&
 match B.decode d (start r) with
 | Some base=>forallb (fun p=>match p with Some t=>safe r base t | _=>false end) all
 | _=>false end.
Definition scan d :=
 forallb (check d (D.group D.upward (D.whole d))) blocks=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare.
Definition over r x y z :=
 inside r x z /\ finite32 y /\ IZR (y0 r)<=real32 y<=IZR (y1 r).
Definition available d x y z i t :=
 D.is_face D.upward d i t /\ W.passes x z t /\ H.accepts_floor y (H.height t x z).
Definition near y f := finite32 f /\ real32 y-real32 f<=500 /\
 Float32.cmp Cgt (Float32.sub y f) (single_int 500)=false.
Lemma accepts y f : finite32 y -> -8192<=real32 y<=8192 ->
 finite32 f -> -8193<=real32 f<=8193 -> real32 f<=real32 y -> H.accepts_floor y f.
Proof.
 intros U V F Q S. pose proof (Outer975.trunc y).
 assert (L:(-16384<=T11Floor.index y<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (H.large_exact _ L) as [A B0]. destruct (exact_int 78 ltac:(lia)) as [C K].
 destruct (exact_int 0 ltac:(lia)) as [N T]. pose proof (neg_value (single_int 78)).
 destruct (P.plus15 _ _ F (neg_finite _ K) ltac:(lra)) as [M R0].
 destruct (Return1191.minus18 _ _ B0 M ltac:(lra)) as [J J1].
 unfold H.accepts_floor,Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra). reflexivity.
Qed.
Lemma nearby y f : finite32 y -> -8192<=real32 y<=8192 ->
 finite32 f -> -8193<=real32 f<=8193 -> real32 y-real32 f<=499+1/8 -> near y f.
Proof.
 intros U V F Q S. split;[exact F|]. split;[lra|].
 destruct (Return1191.minus18 _ _ U F ltac:(lra)) as [X Y].
 destruct (exact_int 500 ltac:(lia)) as [A B0].
 unfold Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Lt by (fold real32;lra). reflexivity.
Qed.
Lemma heights d i t x z : P.all_faces d -> D.is_face D.upward d i t ->
 W.passes x z t -> (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 exists q,E.projected t (IZR x) q (IZR z) /\ -8192<=q<=8192 /\
 finite32 (H.height t x z) /\ -1/8<=real32 (H.height t x z)-q<=1/8.
Proof.
 intros A [I [J T]] V X Z0. unfold D.upward in T.
 rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in T.
 destruct (MeshCasts.projected _ _ _ (or_introl (conj (proj1 T) V))) as [q Q].
 destruct (A _ _ I J (proj2 T)) as [Fit Check].
 exists q. split;[exact Q|]. split;[exact (proj1 (P.fit _ _ Fit _ _ _ Q))|exact (Check _ _ _ X Z0 Q)].
Qed.

Lemma has_floor d r x y z : scan d -> P.all_faces d -> In r blocks -> over r x y z ->
 exists t,available d x y z (start r) t.
Proof.
 intros M F I [V [FY Y]]. unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ I). unfold check in M. rewrite !andb_true_iff in M.
 destruct M as [[L A] _]. unfold anchor in A.
 destruct (B.decode d (start r)) as [t|] eqn:K;try discriminate.
 rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in A.
 destruct A as [[U J] H0]. destruct t as [[p q] s]. unfold under in H0.
 rewrite !andb_true_iff,Z.ltb_lt in H0. destruct H0 as [[[[T E1] E2] E3] Top].
 assert (G0:D.is_face D.upward d (start r) (p,q,s)) by
  (unfold D.is_face;split;[lia|auto]).
 assert (Pass:W.passes x z (p,q,s)).
 { unfold W.passes. repeat split;apply (on_edge r _ _ _ _ V);assumption. }
 exists (p,q,s). split;[exact G0|]. split;[exact Pass|].
 unfold within in L. rewrite !andb_true_iff,!Z.leb_le in L.
 assert (YY: -8192<=real32 y<=8192).
 { assert (K1:-8192<=IZR (y0 r)) by (apply IZR_le;lia).
   assert (K2:IZR (y1 r)<=8192) by (apply IZR_le;lia). lra. }
 unfold inside in V.
 destruct (heights _ _ _ _ _ F G0 Pass ltac:(lia) ltac:(lia)) as (m&Proj&R0&Fin&A).
 destruct (G.project _ _ _ _ Proj) as [_ [S _]]. unfold G.spans in S.
 assert (P0:IZR (B.high B.y (p,q,s))+1<=IZR (y0 r)).
 { assert (Q0:IZR (Z.succ (B.high B.y (p,q,s)))<=IZR (y0 r)) by (apply IZR_le;lia). rewrite succ_IZR in Q0. exact Q0. }
 apply accepts;try assumption;lra.
Qed.
Lemma clear d r x y z base i t : scan d -> P.all_faces d -> In r blocks -> over r x y z ->
 B.decode d (start r)=Some base -> (priority base<=priority t)%Z ->
 D.is_face D.upward d i t -> W.passes x z t -> near y (H.height t x z).
Proof.
 intros M F I [V [FY Y]] U J T Pass. unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ I). unfold check in M. rewrite U,!andb_true_iff in M.
 destruct M as [[L _] A]. rewrite forallb_forall in A.
 specialize (A _ (D.member _ _ _ _ T)). change (safe r base t=true) in A.
 unfold within in L. rewrite !andb_true_iff,!Z.leb_le in L.
 assert (YY: -8192<=real32 y<=8192).
 { assert (K1:-8192<=IZR (y0 r)) by (apply IZR_le;lia).
   assert (K2:IZR (y1 r)<=8192) by (apply IZR_le;lia). lra. }
 unfold inside in V.
 destruct (heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Proj&R0&Fin&E0).
 destruct (G.project _ _ _ _ Proj) as [X [S [Z0 D0]]]. specialize (D0 0%Z (-135)%Z 1000%Z).
 unfold G.spans in X,S,Z0,D0. unfold safe in A.
 rewrite !orb_true_iff,!Z.ltb_lt,!Z.leb_le in A.
 destruct V as [[X0 X1] [Z1 Z2]]. apply IZR_le in X0,X1,Z1,Z2.
 assert (Low:IZR (y1 r)-499<=m).
 { destruct A as [[[[[[W0|W0]|W0]|W0]|W0]|W0]|W0].
   - lia.
   - apply IZR_lt in W0;lra.
   - apply IZR_lt in W0;lra.
   - apply IZR_lt in W0;lra.
   - apply IZR_lt in W0;lra.
   - apply IZR_le in W0. rewrite minus_IZR in W0. lra.
   - apply IZR_le in W0. rewrite mult_IZR,minus_IZR,plus_IZR,mult_IZR in W0. lra. }
 apply nearby;try assumption;lra.
Qed.
Definition support d := forall r x y z, In r blocks -> over r x y z ->
 exists base,available d x y z (start r) base /\
 forall i t, D.is_face D.upward d i t -> W.passes x z t ->
 (priority base<=priority t)%Z ->
 near y (H.height t x z) /\
 (forall n b, BounceClock.segment n b 1 ->
   BounceClock.segment (n+1) ((b+1) mod 65536) 1).
Lemma supported d : scan d -> P.all_faces d -> support d.
Proof.
 intros M F r x y z I V. destruct (has_floor _ _ _ _ _ M F I V) as [base A].
 exists base. split;[exact A|]. intros i t T X J.
 pose proof (clear _ _ _ _ _ _ _ _ M F I V (proj1 (proj2 (proj1 A))) J T X) as Q.
 split;[exact Q|]. intros n b B0.
 apply (BounceClock.continue n b 1 (real32 y-real32 (H.height t x z)) B0).
 right;exact (proj1 (proj2 Q)).
Qed.
(** Independent of the sampled landing grid. A downward start with
    a rebound on update 2 or 3 has spent at least 27 gravity updates
    by the poll on 31. Bound the rise used in a reverse step. *)
Module L := BounceLift.
Lemma slant age v n : Late1541.incoming age v ->
 L.range (L.drop n (L.rebound age v)) /\
 (real32 (L.drop n (L.rebound age v))= -75 \/
  real32 (L.drop n (L.rebound age v)) <=
    75/2+1/65536 - (4-1/65536)*IZR (Z.of_nat n)).
Proof.
 intro A. induction n as [|n [I V]].
 - pose proof (proj1 (Late1541.launch _ _ A)) as R0.
   destruct A as [_ [C _]]. pose proof (proj1 (L.order age _ _ C C (Rle_refl _))) as U.
   destruct (L.half _ U) as [_ J]. fold (L.rebound age v) in J.
   destruct U as [_ W0]. pose proof (T11Ground.round8 (-real32 (L.drop age v)/2) ltac:(lra)).
   split;[exact R0|right]. change (IZR (Z.of_nat 0)) with 0. cbn [L.drop]. lra.
 - destruct (L.tick_real _ I) as [J Q]. cbn [L.drop]. split;[exact J|].
   destruct I as [_ F]. rewrite Q,Nat2Z.inj_succ,succ_IZR.
   pose proof (T11Ground.round8 (real32 (L.drop n (L.rebound age v))-4) ltac:(lra)).
   unfold Rmax. destruct (Rle_dec _ _);destruct V;intuition lra.
Qed.
Definition reverse := forall age v n y,
 Late1541.incoming age v -> (30<=age+n)%nat -> finite32 y -> -8192<=real32 y<=8192 ->
 let w:=Flight1191.air y (L.drop n (L.rebound age v)) in
 finite32 w /\ 1762/100<=real32 y-real32 w<=1876/100.
Lemma reverse_ok : reverse.
Proof.
 intros age v n y I T F Y. destruct (slant _ _ n I) as [[M B0] A].
 assert (U:27<=IZR (Z.of_nat n)) by (destruct I as [J _];apply IZR_le;lia).
 set (k:=L.drop n (L.rebound age v)) in *.
 assert (X: -75<=real32 k<= -70499/1000) by (destruct A;lra).
 destruct (quarter _ M) as [V [W0 _]].
 pose proof (T11Ground.round8 (real32 k/4) ltac:(lra)).
 destruct (P.plus15 _ _ F V ltac:(lra)) as [K N].
 unfold Flight1191.air. split;[exact K|lra].
Qed.
(** The discarded late polls of the T11 approach lie beyond the east
    edge. Farther south the road ends at a different X. Exclude the
    high road using the floor query's actual Y acceptance rule. *)
Local Open Scope Z_scope.
Definition east x z := (2379<=x<=4900 /\ -8191<=z<= -970) \/
                       (2328<=x<=4900 /\ -2809<=z<= -970).
Definition away t :=
 (B.high B.px t <?2328) || (4900 <? B.low B.px t) ||
 (B.high B.z t <? -8191) || (-970 <? B.low B.z t) ||
 ((B.high B.px t <?2379) && (B.high B.z t <? -2809)) ||
 (B.high B.y t <=? -8191) || (81 <=? B.low B.y t).
Definition clear_scan d := forallb (fun p=>match p with
 | Some t=>away t | _=>false end) (D.group D.upward (D.whole d))=true.
Lemma clear_scans : clear_scan E.jp /\ clear_scan E.us.
Proof. split;vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Definition outside d := forall x y z i t, east x z -> finite32 y -> -7600<=real32 y<=0 ->
 available d x y z i t ->
 real32 (H.height t x z)< -8190 /\
 Float32.cmp Cgt (Float32.sub y (H.height t x z)) (single_int 500)=true.
Lemma outside_ok d : clear_scan d -> P.all_faces d -> outside d.
Proof.
 intros M F x y z i t V FY Y [T [Pass Acc]].
 unfold clear_scan in M. rewrite forallb_forall in M.
 specialize (M _ (D.member _ _ _ _ T)). change (away t=true) in M.
 unfold east in V. unfold away in M.
 rewrite !orb_true_iff,!andb_true_iff,!Z.ltb_lt,!Z.leb_le in M.
 destruct (heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (q&Q&R0&Fin&U).
 destruct (G.project _ _ _ _ Q) as [X [S [Z0 _]]]. unfold G.spans in X,S,Z0.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 assert (L:(B.high B.y t<= -8191 \/ 81<=B.low B.y t)%Z) by lia.
 pose proof (H.rise_ok y _ ltac:(lra) Fin ltac:(lra) Acc) as Bound.
 assert (A: q<= -8191) by (destruct L as [L|L];apply IZR_le in L;lra).
 destruct (Return1191.minus18 _ _ FY Fin ltac:(lra)) as [V1 V2].
 destruct (exact_int 500 ltac:(lia)) as [V3 V4].
 split;[lra|exact (H.gt _ _ V1 V4 ltac:(lra))].
Qed.
Definition boundary := Late1541.boundary /\ BounceClock.boundary /\ H.boundary /\
 map tick blocks=[31;32;33;34;35;36;37;38]%Z /\
 reverse /\ support E.jp /\ support E.us /\ outside E.jp /\ outside E.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct scans as [A C]. destruct clear_scans as [X Z0].
 split;[exact Late1541.checked|]. split;[exact BounceClock.checked|].
 split;[exact H.checked|]. split;[reflexivity|]. split;[exact reverse_ok|].
 exact (conj (supported _ A J) (conj (supported _ C U)
       (conj (outside_ok _ X J) (outside_ok _ Z0 U)))).
Qed.
End RoadPoll.
Theorem road_poll_checked : RoadPoll.boundary.
Proof. exact RoadPoll.checked. Qed.
