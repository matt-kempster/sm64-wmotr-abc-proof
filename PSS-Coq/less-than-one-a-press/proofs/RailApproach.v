(** Before the 1067 turn. The ground query uses integer X,Z after
    body corrections. Exhibit a passing base and constrain all admitted
    static faces of equal or higher list priority. Installation of the
    static list, its traversal and the actual movement remain external. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers IEEE754_extra.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate GroundSource
  EarlyGround Brake868 SkipGround StaticGap Plane32 T11Ground T11Floor
  Headroom RoadPoll Return1191 Outer975 RoryArch ClimbLedge DeckPound Height868 NearFinish.
Import PSSMesh ListNotations.
Module RailApproach.
Module E := EarlyGround.
Module B := Brake868.
Module R0 := RoadPoll.
Module D := StaticGap.
Module W := PSSWindow.
Module G := SkipGround.
Module H := Headroom.
Module P := Plane32.
Local Open Scope Z_scope.

Definition a : triangle :=
 ((-6439,-3913,-2723),(-6460,-4034,-1778),(-5845,-4034,-1778)).
Definition b : triangle :=
 ((-5923,-3941,-2629),(-6439,-3913,-2723),(-5845,-4034,-1778)).
Definition c : triangle :=
 ((-5822,-3941,-2610),(-5923,-3941,-2629),(-5845,-4034,-1778)).
Definition faces d := D.is_face D.upward d 706 a /\
 D.is_face D.upward d 721 b /\ D.is_face D.upward d 726 c.
Lemma maps : faces E.jp /\ faces E.us.
Proof.
 unfold faces,D.is_face.
 split; (split;[|split]); (split;[lia|split;vm_compute;reflexivity]).
Qed.
Definition region x z := -5940<=x<= -5846 /\ -2610<=z<= -1778.
Lemma cover d x z : faces d -> region x z ->
 exists i t, D.is_face D.upward d i t /\ W.passes x z t /\ -4034<=R0.priority t /\ B.high B.y t<= -3900.
Proof.
 intros [A [B0 C]] [[X Y] [Z0 T]].
 assert (L: W.passes x z a \/ W.passes x z b \/ W.passes x z c).
 { unfold a,b,c,W.passes,W.det. lia. }
 destruct L as [L|[L|L]].
 - exists 706,a. split;[exact A|]. split;[exact L|]. split;vm_compute;easy.
 - exists 721,b. split;[exact B0|]. split;[exact L|]. split;vm_compute;easy.
 - exists 726,c. split;[exact C|]. split;[exact L|]. split;vm_compute;easy.
Qed.

(** Bound 1000 Y + 109 Z on the part of a triangle inside the
    rectangle. Each extra term is nonnegative inside that rectangle.
    This avoids enumerating 79,135 individual cells. *)
Definition tight t :=
 (-4227802 <=? B.low (G.plane 0 109 1000) t) &&
 ((B.high (G.plane 0 109 1000) t <=? -4224800) ||
  (B.high (G.plane 31 109 1000) t + 31*5940 <=? -4224800) ||
  (B.high (G.plane 0 95 1000) t - 14*1778 <=? -4224800) ||
  (B.high (G.plane 0 146 1000) t + 37*2610 <=? -4224800) ||
  (B.high (G.plane 0 175 1000) t + 66*2610 <=? -4224800)).
Definition safe t :=
 (R0.priority t <? -4034) ||
 (B.high B.px t <? -5940) || (-5846 <? B.low B.px t) ||
 (B.high B.z t <? -2610) || (-1778 <? B.low B.z t) ||
 (-2027 <=? B.low B.y t) || (tight t && RoryArch.slippery t).
Definition scan d := forallb (fun o=>match o with Some t=>safe t | _=>false end)
 (D.group D.upward (D.whole d))=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare.
Definition band y z := -4227927<=1000*y+109*IZR z<= -4224675.
Lemma slice t x z q : tight t=true -> region x z ->
 E.projected t (IZR x) q (IZR z) ->
 -4227802<=1000*q+109*IZR z<= -4224800.
Proof.
 intros L [[X Y] [Z0 T]] Q.
 apply IZR_le in X. apply IZR_le in Y. apply IZR_le in Z0. apply IZR_le in T.
 unfold tight in L. rewrite andb_true_iff,!orb_true_iff,!Z.leb_le in L.
 destruct (G.project _ _ _ _ Q) as [_ [_ [_ M]]].
 unfold G.spans in M. pose proof (M 0%Z 109%Z 1000%Z) as F.
 destruct L as [K L]. apply IZR_le in K. split;[lra|].
 destruct L as [[[[L|L]|L]|L]|L]; apply IZR_le in L.
 - lra.
 - specialize (M 31%Z 109%Z 1000%Z). rewrite plus_IZR,mult_IZR in L. lra.
 - specialize (M 0%Z 95%Z 1000%Z). rewrite minus_IZR,mult_IZR in L. lra.
 - specialize (M 0%Z 146%Z 1000%Z). rewrite plus_IZR,mult_IZR in L. lra.
 - specialize (M 0%Z 175%Z 1000%Z). rewrite plus_IZR,mult_IZR in L. lra.
Qed.
Lemma classify d i t x z : scan d -> P.all_faces d -> region x z ->
 D.is_face D.upward d i t -> W.passes x z t -> (-4034<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ -8193<=real32 (H.height t x z)<=8193 /\
 (-2028<=real32 (H.height t x z) \/
  (band (real32 (H.height t x z)) z /\ RoryArch.slippery t=true)).
Proof.
 intros M F V T Pass J. unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ (D.member _ _ _ _ T)). change (safe t=true) in M.
 unfold safe in M. rewrite !orb_true_iff,andb_true_iff,!Z.ltb_lt,Z.leb_le in M.
 pose proof V as V0. unfold region in V0.
 destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&R1&Fin&U).
 destruct (G.project _ _ _ _ Q) as [X [S [Z0 _]]]. unfold G.spans in X,S,Z0.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 split;[exact Fin|]. split;[lra|].
 destruct M as [[L|L]|[L K]].
 - lia.
 - left. apply IZR_le in L. lra.
 - right. split;[|exact K]. pose proof (slice _ _ _ _ L V Q). unfold band. lra.
Qed.
Lemma accepts y f : finite32 y -> -8192<=real32 y<=8192 ->
 finite32 f -> -8193<=real32 f<=8193 -> real32 f<=real32 y+75 -> H.accepts_floor y f.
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
Lemma stays y f : finite32 y -> finite32 f -> -8193<=real32 f<=8193 ->
 real32 y-real32 f<=99 ->
 Float32.cmp Cgt y (Float32.add f (single_int 100))=false.
Proof.
 intros Y F T K. destruct (exact_int 100 ltac:(lia)) as [A B0].
 destruct (P.plus15 _ _ F B0 ltac:(lra)) as [M N].
 unfold Float32.cmp,Float32.compare. rewrite Bcompare_correct by assumption.
 rewrite Rcompare_Lt by (fold real32;lra). reflexivity.
Qed.

Definition corridor d := forall x z old y, region x z ->
 (-2610<=old<= -1778 /\ old-z<=600)%Z ->
 finite32 y -> -4227927<=1000*real32 y+109*IZR old<= -4220000 ->
 exists i base, R0.available d x y z i base /\
 forall j t, R0.available d x y z j t -> (R0.priority base<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ band (real32 (H.height t x z)) z /\
 RoryArch.slippery t=true /\
 Float32.cmp Cgt y (Float32.add (H.height t x z) (single_int 100))=false.
Lemma supported d : faces d -> scan d -> P.all_faces d -> corridor d.
Proof.
 intros A M F x z old y V [[O I] S] Y K.
 destruct (cover _ _ _ A V) as (i&t&T&Pass&J&Low).
 destruct (classify _ _ _ _ _ M F V T Pass J) as (F1&R&L).
 apply IZR_le in O. apply IZR_le in I. apply IZR_le in S. rewrite minus_IZR in S.
 pose proof V as [_ [Z1 Z2]]. apply IZR_le in Z1. apply IZR_le in Z2.
 assert (B0:-8192<=real32 y<=8192) by lra.
 assert (D0:real32 (H.height t x z)<= -3899).
 { pose proof V as V0. unfold region in V0.
   destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&_&_&U).
   destruct (G.project _ _ _ _ Q) as [_ [N _]]. unfold G.spans in N.
   apply IZR_le in Low. lra. }
 exists i,t. split.
 - split;[exact T|]. split;[exact Pass|].
   apply accepts;try assumption. destruct L as [L|[L _]];[|unfold band in L;lra].
   exfalso. lra.
 - intros j u [T2 [Pass2 Acc]] P0.
   destruct (classify _ _ _ _ _ M F V T2 Pass2 ltac:(lia)) as (F2&R2&L2).
   pose proof (H.rise_ok y _ B0 F2 R2 Acc).
   destruct L2 as [L2|[L2 Q]];[lra|].
   split;[exact F2|]. split;[exact L2|]. split;[exact Q|].
   apply stays;try assumption. unfold band in L2. lra.
Qed.
(** Read the actual action arguments and the conditional masking of
    A/B by INPUT_ABOVE_SLIDE. These are syntax checks, separate from
    the floor arithmetic and from a full action execution theorem. *)
Module M := jp_mario_actions_moving.
Module V := us_mario_actions_moving.
Module J := jp_mario_actions_airborne.
Module U := us_mario_actions_airborne.
Definition belly id s := match s with
 | Scall _ (Evar v _) [_;_;Econst_int k _;_] =>
    Pos.eqb v id && Int.eq k (Int.repr 16779404)
 | _ => false end.
Definition forwards id air s := match s with
 | Scall _ (Evar v _) [_;_;Etempvar k _;_] =>
    Pos.eqb v id && Pos.eqb k air
 | _ => false end.
Definition rollout_guard s := match s with
 | Sifthenelse (Eunop Onotbool (Ebinop Oand _ (Econst_int k _) _) _)
   (Ssequence _ (Sset v (Ecast
      (Ebinop Oand _ (Ebinop Oor (Econst_int a0 _) (Econst_int b0 _) _) _) _)))
   (Sset w (Econst_int off _)) =>
    Int.eq k (Int.repr 8) && Int.eq a0 (Int.repr 2) &&
    Int.eq b0 (Int.repr 8192) && Pos.eqb v w && Int.eq off Int.zero
 | _ => false end.
Definition grabs id s := match s with
 | Scall _ (Evar v _) [_;_;_;Econst_int k _] =>
    Pos.eqb v id && Int.eq k Int.one
 | _ => false end.
Definition handlers :=
 occurs (belly M._stomach_slide_action) (fn_body M.f_act_stomach_slide) &&
 occurs (belly V._stomach_slide_action) (fn_body V.f_act_stomach_slide) &&
 occurs (forwards M._common_slide_action M._airAction) (fn_body M.f_stomach_slide_action) &&
 occurs (forwards V._common_slide_action V._airAction) (fn_body V.f_stomach_slide_action) &&
 occurs rollout_guard (fn_body M.f_stomach_slide_action) &&
 occurs rollout_guard (fn_body V.f_stomach_slide_action) &&
 occurs (grabs J._common_air_action_step) (fn_body J.f_act_freefall) &&
 occurs (grabs U._common_air_action_step) (fn_body U.f_act_freefall).
Lemma handlers_ok : handlers=true. Proof. vm_compute;reflexivity. Qed.

(** Grant a transition to freefall even without the ground drop. On
    the same 1409 face the road can still intercept the first quarter.
    Sharpen the general Plane32 error using the large Y normal here. *)
Lemma large_y : 9/10<=real32 (P.cy (P.make c)).
Proof.
 assert (K:exists v, P.fixed35 (P.cy (P.make c))=Some v /\
   (31000000000<=v)%Z).
 { eexists. split;[vm_compute;reflexivity|]. lia. }
 destruct K as [v [L M0]]. apply IZR_le in M0.
 rewrite (proj2 (P.fixed_value _ _ L)). unfold P.den. lra.
Qed.
Lemma ratio u k y : 9/10<=k -> -3/500<=u-k*y<=3/500 ->
 -1/150<=u/k-y<=1/150.
Proof.
 intros T L. assert (A:u/k*k=u) by (field;lra). nra.
Qed.
Lemma fine t x y z : P.good (P.make t) t -> 9/10<=real32 (P.cy (P.make t)) ->
 (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 E.projected t (IZR x) y (IZR z) ->
 -1/125<=real32 (H.height t x z)-y<=1/125.
Proof.
 intros K A0 L N Q. unfold H.height,P.at_height,Height868.height.
 set (p:=P.make t) in *. destruct K as [A B0 C D0 U0 V0 W0 K0 G0 J0 S].
 destruct (S _ _ _ Q) as [Y R1].
 destruct (exact_int x L) as [X X0]. destruct (exact_int z N) as [Z0 Z1].
 assert (X1:-8192<=IZR x<=8192) by (destruct L as [L1 L2];apply IZR_le in L1,L2;lra).
 assert (Z2:-8192<=IZR z<=8192) by (destruct N as [L1 L2];apply IZR_le in L1,L2;lra).
 assert (BX:-8192<=real32 (single_int x)*real32 (P.cx p)<=8192) by (rewrite X;nra).
 assert (BZ:-8192<=real32 (P.cz p)*real32 (single_int z)<=8192) by (rewrite Z0;nra).
 destruct (T11Ground.mul13 _ _ X0 A BX) as [P1 [_ D1]].
 destruct (T11Ground.mul13 _ _ C Z1 BZ) as [P2 [_ D2]].
 destruct (P.plus15 _ _ P1 P2 ltac:(lra)) as [P3 D3].
 destruct (P.plus15 _ _ P3 D0 ltac:(lra)) as [P4 D4].
 set (sum:=Float32.add _ (P.origin p)) in *.
 assert (R:-3/500<=real32 (Float32.neg sum)-real32 (P.cy p)*y<=3/500).
 { rewrite neg_value. rewrite X in D1. rewrite Z0 in D2. lra. }
 pose proof (ratio _ _ _ A0 R).
 destruct (P.quotient (Float32.neg sum) (P.cy p) (neg_finite _ P4) ltac:(lra) ltac:(lra))
  as [T H0]. lra.
Qed.
Lemma point x z : region x z -> W.passes x z c ->
 exists q, -1767*IZR x+9393*IZR z+84469*q= -347120585 /\
 -1/125<=real32 (H.height c x z)-q<=1/125.
Proof.
 intros V0 T. unfold region in V0.
 destruct (R0.heights _ _ _ _ _ (proj1 P.checked) (proj2 (proj2 (proj1 maps)))
    T ltac:(lia) ltac:(lia)) as (q&Q&_).
 exists q. split.
 - destruct (G.project _ _ _ _ Q) as [_ [_ [_ F]]].
   specialize (F (-1767)%Z 9393%Z 84469%Z).
   change (-347120585<= -1767*IZR x+9393*IZR z+84469*q<= -347120585) in F. lra.
 - apply fine;try exact large_y;try exact Q;try lia. apply P.sound. vm_compute. reflexivity.
Qed.
Definition uphill := forall x z u v feet,
 region x z -> region u v -> W.passes x z c -> W.passes u v c ->
 (1400<=1767*(u-x)+9393*(z-v))%Z ->
 feet<=real32 (H.height c x z) -> feet<real32 (H.height c u v).
Lemma intercepted : uphill.
Proof.
 intros x z u v feet V0 V1 T Q I L.
 destruct (point _ _ V0 T) as (a0&A&B0). destruct (point _ _ V1 Q) as (b0&C&D0).
 apply IZR_le in I. rewrite plus_IZR,!mult_IZR,!minus_IZR in I. lra.
Qed.

(** Even downhill a first quarter dropping at least 0.99 from road
    level cannot stay clear if it loses at most six integer cells
    west and gains at most six downhill. This includes truncation. *)
Definition falling := forall x z u v feet,
 region x z -> region u v -> W.passes x z c -> W.passes u v c ->
 (x-u<=6 /\ v-z<=6)%Z ->
 feet<=real32 (H.height c x z)-99/100 -> feet<real32 (H.height c u v).
Lemma too_fast : falling.
Proof.
 intros x z u v feet V0 V1 T Q [I K] L.
 destruct (point _ _ V0 T) as (a0&A&B0). destruct (point _ _ V1 Q) as (b0&C&D0).
 apply IZR_le in I,K. rewrite minus_IZR in I,K. lra.
Qed.

(** An ordinary arc from below the bend. n counts completed movements
    before the attempted grab. Grant the best height at either endpoint
    of the next movement, plus two units. *)
Local Open Scope Z_scope.
Lemma past w n : 0<=w<=30 -> 12<=n -> (w<=25 \/ 15<=n) ->
 NearFinish.rise w n<=36.
Proof.
 intros A L Q. unfold NearFinish.rise.
 assert (K:19<=(w+78)/4) by (apply Z.div_le_lower_bound;lia).
 set (m:=Z.min n ((w+78)/4)).
 assert (N:12<=m<=n) by (unfold m;lia).
 destruct Q as [Q|Q].
 - assert (0<=(m-12)*(2*m-3)) by nia. nia.
 - assert (15<=m) by (unfold m;lia).
   assert (0<=(m-15)*(2*m-2)) by nia. nia.
Qed.
Local Open Scope R_scope.
Definition early := forall w n z y,
 (0<=w<=30 /\ 0<=n /\ -2610<=z<= -2193 /\
    -1778-z<=32*(n+1)+2 /\ (w<=25 \/ z<= -2261))%Z ->
 band y z ->
 -4033+2+IZR (Z.max (NearFinish.rise w n) (NearFinish.rise w (n+1)))<y.
Lemma too_low : early.
Proof.
 intros w n z y [W0 [N [[L T] [D0 A]]]] R. unfold band in R.
 assert (K:(Z.max (NearFinish.rise w n) (NearFinish.rise w (n+1))<=36)%Z).
 { apply Z.max_lub;apply past;lia. }
 apply IZR_le in K,T. lra.
Qed.

Definition boundary := E.drop_guards=true /\ DeckPound.inventory /\
 ClimbLedge.source=true /\ handlers=true /\ faces E.jp /\ faces E.us /\
 corridor E.jp /\ corridor E.us /\ uphill /\ falling /\ early.
Lemma checked : boundary.
Proof.
 destruct maps as [A B0]. destruct scans as [C D0]. destruct P.checked as [Q T].
 exact (conj E.drop_guards_ok (conj DeckPound.observed (conj ClimbLedge.source_ok
   (conj handlers_ok (conj A (conj B0 (conj (supported _ A C Q)
    (conj (supported _ B0 D0 T) (conj intercepted (conj too_fast too_low)))))))))).
Qed.
End RailApproach.
Theorem rail_approach_checked : RailApproach.boundary.
Proof. exact RailApproach.checked. Qed.
