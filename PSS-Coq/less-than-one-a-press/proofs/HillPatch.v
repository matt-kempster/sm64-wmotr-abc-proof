(** Post-box recovery. Bound the possible sites of a high speed-four
    restoration using all static floors and the two pairs of wall planes. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow Headroom RoadPoll StaticGap SkipGround Plane32 ClimbRoad
 BendWest ClimbBarrier ClimbBand ClimbRoute CrestReturn.
Import ListNotations PSSMesh ClimbRoute.
Module HillPatch.
Module B := Brake868.
Module D := StaticGap.
Module E := EarlyGround.
Module M := ClimbBarrier.
Module H := ClimbBand.
Local Open Scope Z_scope.

Definition region t :=
 ((B.low B.px t <=? -5726) && (-5836 <=? B.high B.px t) &&
  (B.low B.z t <=? -2931) && (-3050 <=? B.high B.z t)) ||
 ((B.low B.px t <=? -6698) && (-6834 <=? B.high B.px t) &&
  (B.low B.z t <=? -2803) && (-2947 <=? B.high B.z t)).
Definition use t :=
 ((B.low B.y t <=? -3878) && (-3881 <=? B.high B.y t)) ||
 ((B.low B.y t <=? -3100) && (-8190 <=? B.high B.y t) && region t).
Definition selected d :=
 flat_map (fun n=>let i:=Z.of_nat n in
 match B.decode d i with
 | None => []
 | Some t => if D.upward t && negb (ClimbRoad.on_lip i) && use t then [t] else []
 end) (seq 0 1126).
Definition faces := [BendWest.t1405;BendWest.t1407;BendWest.t1411;BendWest.t1412;BendWest.t1416;BendWest.t1420].
Definition target (east:bool) := if east then BendWest.t1420 else BendWest.t1416.
Definition values (east:bool) :=
 if east then (word 3212827819,word 1069429324)
 else (word 1049146840,word 1070488224).
Definition data d arc dirs := selected d=faces /\
 (forall e, M.push arc dirs (target e)=Some (values e)).
Lemma maps : data E.jp M.aj M.dj /\ data E.us M.au M.du.
Proof.
 split;split.
 - vm_compute;reflexivity.
 - intros [];apply CrestReturn.same_ok;vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - intros [];apply CrestReturn.same_ok;vm_compute;reflexivity.
Qed.
Local Open Scope R_scope.
Definition gap (e:bool) a := if e then H.de (x a) (z a) else H.dw (x a) (z a).
Definition near e a := 0<=gap e a<=1/5.
Definition startbox (e:bool) X Z0 :=
 if e then -5786<=X<= -5776 /\ -3000<=Z0<= -2981
 else -6772<=X<= -6760 /\ -2885<=Z0<= -2865.
Definition patch (e:bool) a :=
 if e then -5835<=x a<= -5727 /\ -3049<=z a<= -2932
 else -6833<=x a<= -6699 /\ -2946<=z a<= -2804.

Lemma pick d t i : selected d=faces -> D.is_face D.upward d i t ->
 ClimbRoad.on_lip i=false -> use t=true -> In t faces.
Proof.
 intros L [A [C Q]] R S. rewrite <-L. apply in_flat_map.
 exists (Z.to_nat i). split;[apply in_seq;lia|].
 cbv beta zeta. rewrite Z2Nat.id by lia. change (B.decode d i=Some t) in C. rewrite C,Q,R,S. simpl;auto.
Qed.
Lemma narrow d a t : selected d=faces -> H.support d (x a) (y a) (z a) t ->
 Plane32.all_faces d -> y a<= -3101 ->
 (-38803/10<=y a<= -38785/10 \/ (exists e, patch e a)) ->
 In t faces /\ exists X Y Z0, E.projected t X Y Z0 /\
 -1<x a-X<1 /\ -1<z a-Z0<1 /\ -1/8<=y a-Y<=1/8.
Proof.
 intros L (i&u&v&T&O&W0&X0&Z0&A&C&Y&J) F K V.
 destruct (RoadPoll.heights d i t u v F T W0 X0 Z0) as (q&Q&_&_&R).
 rewrite <-Y in R. split;[|exists (IZR u),q,(IZR v);auto].
 apply (pick d t i L T O).
 destruct (SkipGround.project _ _ _ _ Q) as [G [U [P _]]].
 unfold SkipGround.spans in G,U,P.
 assert (low : (-8190<=B.high B.y t)%Z).
 { destruct (Z_le_dec (-8190) (B.high B.y t));[assumption|].
   assert (I:(B.high B.y t<= -8191)%Z) by lia. apply IZR_le in I. lra. }
 apply IZR_le in low.
 unfold use,region. repeat (rewrite orb_true_iff || rewrite andb_true_iff || rewrite Z.leb_le).
 destruct V as [V|[[] V]].
 - left. split;apply le_IZR;lra.
 - unfold patch in V. right. split;[|left];repeat split;apply le_IZR;lra.
 - unfold patch in V. right. split;[|right];repeat split;apply le_IZR;lra.
Qed.

(** Intersect the plane strip with the height band on each triangle.
    All supports here are integer lookup cells, enlarged by one unit. *)
Lemma box d a t e : selected d=faces -> H.support d (x a) (y a) (z a) t ->
 Plane32.all_faces d -> -38803/10<=y a<= -38785/10 ->
 near e a -> startbox e (x a) (z a).
Proof.
 intros L S F A N.
 destruct (narrow _ _ _ L S F ltac:(lra) (or_introl A)) as
   [I (X&Y&Z0&(r&s&v&P&Q&R&U&G&K&J)&V&T&C)].
 unfold faces in I. cbn [In] in I.
 destruct I as [I|[I|[I|[I|[I|[I|I]]]]]];[subst t|subst t|subst t|subst t|subst t|subst t|contradiction];
 cbv beta iota zeta delta [BendWest.t1405 BendWest.t1407 BendWest.t1411 BendWest.t1412 BendWest.t1416 BendWest.t1420
   E.mix E.py E.pz fst snd] in G,K,J;
 destruct e;unfold near,gap,H.de,H.dw,H.east,H.west in N;
 unfold startbox;repeat split;lra.
Qed.
Lemma stay d a t e : selected d=faces -> H.support d (x a) (y a) (z a) t ->
 Plane32.all_faces d -> y a<= -3101 -> patch e a -> t=target e.
Proof.
 intros L S F K V.
 destruct (narrow _ _ _ L S F K (or_intror (ex_intro _ e V))) as [I _].
 destruct S as (i&u&v&_&_&P&_&_&X&Z0&_).
 assert (A:if e then (-5836<=u<= -5726 /\ -3050<=v<= -2931)%Z
              else (-6834<=u<= -6698 /\ -2947<=v<= -2803)%Z).
 { destruct e;unfold patch in V;repeat split;apply le_IZR;lra. }
 unfold faces in I. cbn [In] in I.
 destruct I as [I|[I|[I|[I|[I|[I|I]]]]]];[subst t|subst t|subst t|subst t|subst t|subst t|contradiction];
 destruct e;try reflexivity;
 cbv beta iota zeta delta [BendWest.t1405 BendWest.t1407 BendWest.t1411 BendWest.t1412 BendWest.t1416 BendWest.t1420 PSSWindow.passes PSSWindow.det] in P;lia.
Qed.
Local Transparent Float32.of_bits.
Definition gravity (e:bool) gx gz :=
 w gx gz e<= (if e then -61/100 else -69/100) /\
 (if e then 320/100 else 266/100)<=gx*gx+gz*gz<=
 (if e then 322/100 else 268/100).
Lemma slopes e : gravity e (real32 (fst (values e))) (real32 (snd (values e))).
Proof.
 destruct e.
 - change (gravity true (-16768171/16777216) (12464716/8388608)).
   unfold gravity,w,H.east. repeat split;lra.
 - change (gravity false (8959448/33554432) (13523616/8388608)).
   unfold gravity,w,H.west. repeat split;lra.
Qed.
End HillPatch.
