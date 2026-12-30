(** The earlier ordinary launch for the third-update 1597 target.
    The calculator supplies three horizontal query windows. Bound the
    height of every potential static support on both generated meshes,
    then check the floor tolerance one quarter before contact. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Integers Floats IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
 T11Floor Outer975 Return1191 Flight1191 Landing1494
 Brake868 FloorWindow SkipPinData SkipGround StaticGap Plane32 MeshCasts Headroom.
Import PSSMesh ListNotations.
Module Launch1597.
Import SkipPinData.
Module G := SkipGround.
Module P := Plane32.
Module D := StaticGap.
Module C := MeshCasts.
Local Open Scope Z_scope.

Definition window x z := 4700<=x<=5210 /\ 5770<=z<=6400.
(** Each alternative bounds y at or below -287.25. The three
    oblique inequalities cover triangles whose high vertices lie
    outside the rectangle even though their bounding boxes meet it. *)
Definition low t :=
 (B.high B.px t <? 4700) || (5210 <? B.low B.px t) ||
 (B.high B.z t <? 5770) || (6400 <? B.low B.z t) ||
 (B.high B.y t <=? -288) ||
 (B.high (G.plane (-1) 0 7) t <=? -7221) ||
 (B.high (G.plane (-13) (-11) 44) t <=? -150769) ||
 (B.high (G.plane (-2) (-5) 1) t <=? -42708).
Definition survey d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | Some t => negb (D.upward t) || low t
 | None => false end) (seq 0 1126).
Lemma surveys : survey E.jp=true /\ survey E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma roof t x y z : low t=true ->
 4700<=x<=5210 -> 5770<=z<=6400 -> E.projected t x y z ->
 y<= -1149/4.
Proof.
 intros L X Z0 Q. destruct (G.project _ _ _ _ Q) as [A [B0 [H F]]].
 pose proof (F (-1)%Z 0%Z 7%Z) as U.
 pose proof (F (-13)%Z (-11)%Z 44%Z) as V.
 pose proof (F (-2)%Z (-5)%Z 1%Z) as W.
 unfold G.spans in A,B0,H,U,V,W. unfold low in L.
 rewrite !orb_true_iff,!Z.ltb_lt,!Z.leb_le in L.
 destruct L as [[[[[[[L|L]|L]|L]|L]|L]|L]|L];
 [apply IZR_lt in L|apply IZR_lt in L|apply IZR_lt in L|apply IZR_lt in L|
  apply IZR_le in L|apply IZR_le in L|apply IZR_le in L|apply IZR_le in L];lra.
Qed.

Definition result d := forall i t x z,
 D.is_face D.upward d i t -> window x z -> PSSWindow.passes x z t ->
 let h:=Headroom.height t x z in
 finite32 h /\ real32 h<= -287 /\
 forall y, y-real32 h<=1 -> y<= -286.

Lemma result_ok d : survey d=true -> P.all_faces d -> result d.
Proof.
 intros S T i t x z [I [J U]] [[X1 X2] [Z1 Z2]] M.
 unfold survey in S. rewrite forallb_forall in S.
 specialize (S (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,J,U in S by lia. change (low t=true) in S.
 unfold D.upward in U. rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in U.
 destruct (C.projected x z t (or_introl (conj (proj1 U) M))) as [y Y].
 destruct (T _ _ I J (proj2 U)) as [_ A].
 destruct (A x y z ltac:(lia) ltac:(lia) Y) as [F K].
 apply IZR_le in X1,X2,Z1,Z2.
 pose proof (roof _ _ _ _ S (conj X1 X2) (conj Z1 Z2) Y) as H.
 unfold Headroom.height. split; [exact F|]. split;[lra|]. intros; lra.
Qed.

(** Two spatial intervals supplied by the inverse calculation. The
    earlier one is wholly inside 1597, one air quarter before contact. *)
Definition face : triangle :=
 ((5736,-217,5427),(5191,-245,5215),(4860,-347,5748))%Z.
Definition mesh d := D.is_face D.upward d 914 face.
Lemma meshes : mesh E.jp /\ mesh E.us.
Proof.
 split;unfold mesh,D.is_face;split;[lia|split;vm_compute;reflexivity|lia|split;vm_compute;reflexivity].
Qed.
Definition prior x z := (5130<=x<=5177 /\ 5343<=z<=5391)%Z.
Definition final x z := (5152<=x<=5192 /\ 5272<=z<=5312)%Z.
Definition h := Headroom.height face.
Lemma earlier x z : prior x z -> PSSWindow.passes x z face.
Proof.
 unfold prior,PSSWindow.passes,face,PSSWindow.det. cbn zeta. intros. lia.
Qed.
Lemma levels d x z : mesh d -> P.all_faces d -> (prior x z \/ final x z) ->
 PSSWindow.passes x z face -> finite32 (h x z) /\
 (prior x z -> -27392/100<=real32 (h x z)<= -262) /\
 (final x z -> -2616/10<=real32 (h x z)<= -252).
Proof.
 intros [I [J U]] T R M.
 unfold D.upward in U. rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in U.
 destruct (C.projected x z face (or_introl (conj (proj1 U) M))) as [y Y].
 destruct (T _ _ I J (proj2 U)) as [_ A].
 unfold prior,final in R.
 destruct (A x y z ltac:(lia) ltac:(lia) Y) as [F K].
 destruct (G.project _ _ _ _ Y) as [_ [_ [_ N]]].
 specialize (N (-36548)%Z 46322%Z 360657%Z).
 change (-36512403<= -36548*IZR x+46322*IZR z+360657*y<= -36512403) in N.
 unfold h,Headroom.height. split;[exact F|].
 split;intros [[X1 X2] [Z1 Z2]];apply IZR_le in X1,X2,Z1,Z2;lra.
Qed.

Local Transparent Float32.cmp Float32.compare.
Lemma in_reach y f : -8192<=real32 y<=8192 -> finite32 f ->
 -274<=real32 f<= -262 -> real32 y>= -3388/10 -> Headroom.accepts_floor y f.
Proof.
 intros Y F0 U L. pose proof (Outer975.trunc y) as T.
 assert (R:(-16384<=T11Floor.index y<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (Headroom.large_exact _ R) as [V O]. destruct (exact_int 78 ltac:(lia)) as [A B0].
 destruct (exact_int 0 ltac:(lia)) as [N F3]. pose proof (neg_value (single_int 78)).
 destruct (P.plus15 _ _ F0 (neg_finite _ B0) ltac:(lra)) as [G M].
 destruct (Return1191.minus18 _ _ O G ltac:(lra)) as [K R0].
 unfold Headroom.accepts_floor,Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra).
 reflexivity.
Qed.

(** An ordinary departure with no intervening landing. Count the
    completed quarters up to the query immediately before contact. *)
Definition rate (k:Z) := if (k <? 4)%Z then 0%Z else if (k <? 8)%Z then 1%Z else 2%Z.
Definition distance (k:Z) := if (k <? 4)%Z then 0%Z else if (k <? 8)%Z then (k-4)%Z else (2*k-12)%Z.
Definition velocity (k:Z) :=
 let a:=single_int 0 in let b:=Landing1494.next true a in
 if (k <? 4)%Z then a else if (k <? 8)%Z then b else Landing1494.next true b.
Lemma dy k : Float32.div (velocity k) (single_int 4)=single_int (-rate k).
Proof.
 assert (Q:forall a b, Float32.to_bits a=Float32.to_bits b -> a=b).
 { intros a b K. rewrite <- (Float32.of_to_bits a), <- (Float32.of_to_bits b),K. reflexivity. }
 apply Q. unfold velocity,rate. destruct (k <? 4)%Z,(k <? 8)%Z;vm_compute;reflexivity.
Qed.
Inductive ordinary (s:float32) : Z -> float32 -> Prop :=
 | start : ordinary s 0 s
 | step k y : ordinary s k y -> finite32 y -> -8192<=real32 y<=8192 ->
   ordinary s (k+1) (Flight1191.air y (velocity k)).
Lemma distance_ok s k y : ordinary s k y ->
 real32 y<=real32 s-IZR (distance k)+IZR k/512.
Proof.
 intro T. induction T as [|k y L IH F R].
 - change (IZR (distance 0)) with 0. lra.
 - assert (V:(0<=rate k<=2)%Z).
   { unfold rate. destruct (k <? 4)%Z,(k <? 8)%Z;lia. }
   assert (I:(distance (k+1)=distance k+rate k)%Z).
   { unfold distance,rate. destruct (Z.ltb_spec (k+1) 4), (Z.ltb_spec (k+1) 8),
      (Z.ltb_spec k 4), (Z.ltb_spec k 8);lia. }
   destruct (exact_int (-rate k) ltac:(lia)) as [A B0].
   destruct V as [V0 V1]. apply IZR_le in V0,V1.
   rewrite opp_IZR in A.
   destruct (P.plus15 _ _ F B0 ltac:(lra)) as [_ H].
   unfold Flight1191.air. rewrite dy,I,!plus_IZR. lra.
Qed.

(** If the intended contact could pass the game's floor tolerance,
    1597 was already eligible one quarter earlier. When it is tested
    then and Mario is still above it, the launch had to exceed -270. *)
Definition need := forall u v x z s k y,
 prior u v -> final x z -> PSSWindow.passes x z face ->
 (8<=k<=11)%Z -> ordinary s k y ->
 finite32 y -> -8192<=real32 y<=8192 ->
 let a:=Flight1191.air y (velocity k) in
 -8192<=real32 a<=8192 -> Headroom.accepts_floor a (h x z) ->
 PSSWindow.passes u v face /\ Headroom.accepts_floor y (h u v) /\
 (real32 (h u v)<real32 y -> -270<real32 s).

Lemma need_ok d : mesh d -> P.all_faces d -> need.
Proof.
 intros G0 T u v x z s k y U X M K O Y B0 a R F.
 pose proof (earlier _ _ U) as W.
 destruct (levels d u v G0 T (or_introl U) W) as [P0 [L _]].
 destruct (levels d x z G0 T (or_intror X) M) as [P1 [_ N]].
 specialize (L U). specialize (N X).
 pose proof (Headroom.rise_ok _ _ R P1 ltac:(lra) F) as A.
 assert (I:(rate k=2 /\ 4<=distance k)%Z).
 { unfold rate,distance. destruct (Z.ltb_spec k 4), (Z.ltb_spec k 8);lia. }
 destruct (exact_int (-2) ltac:(lia)) as [D0 D1].
 pose proof (P.plus15 _ _ Y D1 ltac:(lra)) as [_ J].
 unfold a,Flight1191.air in A. rewrite dy,(proj1 I) in A.
 change (real32 (h x z)-real32 (Float32.add y (single_int (-2)))<=7902/100) in A.
 split;[exact W|]. split.
 - apply in_reach; [assumption|assumption|lra|].
   clear - J A N D0. lra.
 - pose proof (distance_ok _ _ _ O).
   pose proof (IZR_le _ _ (proj2 I)). pose proof (IZR_le _ _ (proj2 K)). lra.
Qed.

Definition excluded d := forall i t sx sz u v x z s k y,
 D.is_face D.upward d i t -> window sx sz -> PSSWindow.passes sx sz t ->
 real32 s-real32 (Headroom.height t sx sz)<=1 ->
 prior u v -> final x z -> PSSWindow.passes x z face ->
 (8<=k<=11)%Z -> ordinary s k y ->
 finite32 y -> -8192<=real32 y<=8192 ->
 let a:=Flight1191.air y (velocity k) in
 -8192<=real32 a<=8192 -> Headroom.accepts_floor a (h x z) ->
 PSSWindow.passes u v face /\ Headroom.accepts_floor y (h u v) /\
 real32 y<=real32 (h u v).
Lemma excluded_ok d : result d -> need -> excluded d.
Proof.
 intros T N i t sx sz u v x z s k y G L J B0 U X M K O Y R a A F.
 destruct (T _ _ _ _ G L J) as [_ [_ S]].
 destruct (N _ _ _ _ _ _ _ U X M K O Y R A F) as [W [V H]].
 specialize (S _ B0). split;[exact W|]. split;[exact V|]. lra.
Qed.
Definition boundary := C.boundary /\ E.drop_guards=true /\ Headroom.code /\
 Landing1494.boundary /\ mesh E.jp /\ mesh E.us /\ result E.jp /\ result E.us /\
 need /\ excluded E.jp /\ excluded E.us.
Theorem checked : boundary.
Proof.
 destruct surveys as [I J]. destruct P.checked as [A B0]. destruct meshes as [K L].
 pose proof (result_ok _ I A) as X. pose proof (result_ok _ J B0) as Y.
 pose proof (need_ok _ K A) as N.
 split;[exact C.checked|]. split;[exact E.drop_guards_ok|]. split;[exact Headroom.code_ok|].
 split;[exact Landing1494.checked|]. split;[exact K|]. split;[exact L|].
 split;[exact X|]. split;[exact Y|]. split;[exact N|].
 exact (conj (excluded_ok _ X N) (excluded_ok _ Y N)).
Qed.
End Launch1597.
Theorem launch1597_checked : Launch1597.boundary.
Proof. exact Launch1597.checked. Qed.
