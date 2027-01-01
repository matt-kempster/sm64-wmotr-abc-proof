(** The speed supplied to perform_ground_step, before either wall call.
    Controls include all simultaneous side, slope and friction choices
    in the indicated ranges. Poll displacement is NOT charged as speed. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
 GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Floor
 EarlyGround SlideCarry LipBound TwinCuboids TwinPillar RailApproach.
Import ListNotations.
Module BellyStep.
Module G := T11Ground.
Module O := Oblique982.
Module F := T11Floor.
Module T := TwinPillar.
Module C := TwinCuboids.
Import ChargeLimit SlideCarry.
Local Open Scope Z_scope.

Definition roads : list Z :=
 [1389;1404;1405;1406;1407;1408;1409;1410;1411;1412;1413;1414;
  1415;1416;1417;1418;1419;1420;1421;1422;1423;1424;1425;1426;
  1427;1428;1429;1430;1585].
Definition gain t :=
 let '(x,_,z) := PSSMesh.normal t in
 let k:=FrontData.fac t in
 Float32.mul (single_int 10) (speed32 (FrontData.mul_i k x) (FrontData.mul_i k z)).
Definition grade t := normal_y (PSSMesh.normal t).
Definition valid x top :=
 is_finite 24 128 x && C.le (single_int 0) x && C.le x top.
Definition test d i :=
 match PSSMesh.face d i with
 | Some t=>valid (gain t) (word 1074266112) && valid (grade t) (single_int 1)
 | None=>false end.
Definition survey d := forallb (test d) roads.
Lemma data : survey EarlyGround.jp=true /\ survey EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition normal n := finite32 n /\ 0<=real32 n<=1.
Definition local d t := exists id, In id roads /\ PSSMesh.face d id=Some t.
Lemma ranges d t : survey d=true -> local d t ->
 normal (grade t) /\ small (gain t) (17/8).
Proof.
 intros W (i&A&B). unfold survey in W. rewrite forallb_forall in W.
 specialize (W i A). unfold test in W. rewrite B in W. unfold valid in W.
 rewrite !andb_true_iff in W. destruct W as [[[K L] M] [[N U] V]].
 apply C.le_ok in L,M,U,V.
 assert (J:real32 (word 1074266112)=8912896/4194304) by reflexivity.
 destruct (exact_int 0 ltac:(lia)) as [Z0 _].
 destruct (exact_int 1 ltac:(lia)) as [Z1 _].
 split;split;[exact N|lra|exact K|lra].
Qed.

Definition coord p n v :=
 Float32.add p (Float32.mul n (Float32.div v (single_int 4))).
Definition here p := finite32 p /\ -8000<=real32 p<= -160.
Definition within p q (r:Z) := (Z.abs (F.index q-F.index p)<=r)%Z.
Lemma truncated p : real32 p<=0 -> real32 p<=IZR (F.index p)<real32 p+1.
Proof.
 intro Q. unfold F.index. rewrite Ztrunc_ceil by lra.
 pose proof (Zceil_lb (real32 p)). pose proof (Zceil_ub (real32 p)). lra.
Qed.
Lemma cells p n v (r:Z) :
 here p -> normal n -> (1<=r<=128)%Z ->
 small v (4*IZR r-1/100) ->
 finite32 (coord p n v) /\ within p (coord p n v) r.
Proof.
 intros [P A] [N B] R [V W]. destruct R as [Ra Rb]. apply IZR_le in Ra,Rb.
 destruct (quarter _ V) as [Q [D _]].
 pose proof (G.round8 (real32 v/4) ltac:(lra)) as E. rewrite <- D in E.
 destruct (G.mul13 _ _ N Q ltac:(nra)) as [K [_ L]].
 assert (J:-IZR r+1/1000<=real32 (Float32.mul n (Float32.div v (single_int 4)))
                        <=IZR r-1/1000) by nra.
 destruct (G.plus13 _ _ P K ltac:(lra)) as [H [_ I]].
 unfold coord. split;[exact H|].
 pose proof (truncated p ltac:(lra)) as X.
 pose proof (truncated (Float32.add p (Float32.mul n (Float32.div v (single_int 4)))) ltac:(lra)) as Y.
 assert (M: (-r-1 < F.index (Float32.add p (Float32.mul n (Float32.div v (single_int 4)))) - F.index p < r+1)%Z).
 { split;apply lt_IZR;rewrite !minus_IZR;[rewrite opp_IZR|rewrite plus_IZR];lra. }
 unfold within. lia.
Qed.

Definition cost := forall p n v r, here p -> normal n -> finite32 v ->
 (1<=r<=128)%Z -> ~within p (coord p n v) r -> 4*IZR r-1/100<Rabs (real32 v).
Lemma costs : cost.
Proof.
 intros p n v r P N V R H. apply Rnot_le_lt;intro Q.
 apply Rabs_le_inv in Q. apply H.
 exact (proj2 (cells p n v r P N R (conj V Q))).
Qed.

Definition tuned a old len g j f :=
 LipBound.apply_loss (normed old len a) (Float32.mul g j) f.
Lemma component a old len g j f :
 small (normed old len a) (10114/100) ->
 small g (17/8) -> small j 1 -> dragOK f ->
 small (tuned a old len g j f) (4*IZR 26-1/100).
Proof.
 intros [U M] [G0 V] [J W] [K L].
 destruct (G.mul13 _ _ G0 J ltac:(nra)) as [H [_ B]].
 assert (A:small (normed old len a) 102) by (split;[exact U|lra]).
 assert (C0:small (Float32.mul g j) 11) by (split;[exact H|nra]).
 destruct (applied _ _ _ A C0 (conj K L)) as [[Q _] D].
 assert (Z1: -213/100<=real32 (Float32.mul g j)<=213/100) by nra.
 set (v:=real32 (normed old len a)+real32 (Float32.mul g j)) in *.
 assert (Z2: -10327/100<=v<=10327/100) by (unfold v;lra).
 assert (Z3: -1035/10<=v*real32 f<=1035/10) by nra.
 unfold tuned. split;[exact Q|lra].
Qed.
Definition moved x z m side f g s c :=
 let a:=O.rot x z m side in let b:=rotz x z m side in
 let run w j := tuned w (speed32 x z) (speed32 a b) g j (O.factor m f) in
 (run a s,run b c).
Definition next d := forall road support px pz x z m side f s c,
 local d road -> local d support ->
 here px -> here pz -> small_speed x -> small_speed z ->
 20<=real32 (speed32 x z)<=101 -> T.controls m side f s c ->
 let '(u,v):=moved x z m side f (gain road) s c in
 within px (coord px (grade support) u) 26 /\
 within pz (coord pz (grade support) v) 26.
Lemma travel d : survey d=true -> next d.
Proof.
 intros W road support px pz x z m side f s c R S X Z0 U V L (M&N&J&F0&E&A&B).
 destruct (ranges _ _ W R) as [_ G0]. destruct (ranges _ _ W S) as [K _].
 pose proof (T.drag _ _ M N F0 E) as D.
 destruct (T.rotated _ _ _ _ U V L M J) as [I [Q H]].
 destruct (T.renorm (speed32 x z) _ _ ltac:(lra) I Q H) as [P [Y T0]].
 pose proof (disc_inv _ _ _ T0) as T1.
 unfold squares in T1. assert (W0:0<=real32 (speed32 x z)+14/100) by lra.
 set (a:=O.rot x z m side) in *.
 set (b:=rotz x z m side) in *.
 set (old:=speed32 x z) in *.
 set (len:=speed32 a b) in *.
 assert (J2:(real32 old+14/100)*(real32 old+14/100)<=(10114/100)*(10114/100)) by nra.
 assert (Ua:small (normed old len a) (10114/100)) by (split;[exact P|nra]).
 assert (Ub:small (normed old len b) (10114/100)) by (split;[exact Y|nra]).
 split.
 - exact (proj2 (cells _ _ _ 26 X K ltac:(lia) (component _ _ _ _ _ _ Ua G0 A D))).
 - exact (proj2 (cells _ _ _ 26 Z0 K ltac:(lia) (component _ _ _ _ _ _ Ub G0 B D))).
Qed.
Definition boundary := RailApproach.handlers=true /\ ground_source=true /\
 G.source=true /\ SlideCarry.code=true /\ O.code=true /\ cost /\
 next EarlyGround.jp /\ next EarlyGround.us.
Lemma checked : boundary.
Proof.
 destruct data as [A B].
 exact (conj RailApproach.handlers_ok (conj ground_source_checked
  (conj G.source_checked (conj SlideCarry.syntax (conj O.code_checked
   (conj costs (conj (travel _ A) (travel _ B)))))))).
Qed.
End BellyStep.
Theorem belly_step_checked : BellyStep.boundary.
Proof. exact BellyStep.checked. Qed.
