(** The final supported quarter of an immediate relaunch. The labels
    refer to static query results, not necessarily the landing triangle.
    No premise fixes the actions, headings, speeds or number of pushes.
    See docs/relaunch.md for void queries and the scope of the result. *)
From Coq Require Import ZArith List Bool Lia Reals Lra.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate GroundSource
 EarlyGround Brake868 InsideRail SkipPinData SkipGround StaticGap Plane32
 MeshCasts Headroom.
Import PSSMesh ListNotations.

Module Relaunch.
Import SkipPinData.
Module D := StaticGap.
Module G := SkipGround.
Module P := Plane32.
Module C := MeshCasts.
Module H := Headroom.
Local Open Scope Z_scope.

Definition live t := D.upward t && (-8191 <? B.high B.y t).
Definition floors d := D.group live (D.whole d).
Definition keep (a b:option triangle) :=
 match a,b with Some t,Some u => negb (G.apart t u) | _,_=>false end.
Definition row ts a := filter (keep a) ts.
Definition table d :=
 let ts:=floors d in map (fun a=>(a,row ts a)) ts.
Definition census d :=
 let rows:=table d in
 let sizes:=map (fun r=>Z.of_nat (length (snd r))) rows in
 (Z.of_nat (length sizes) =? 465) &&
 (Z.of_nat (length (filter (fun n=>0 <? n) sizes)) =? 261) &&
 (fold_right Z.add 0 sizes =? 2428).

Local Open Scope R_scope.
Lemma apart a b x y z u v w :
 E.projected a x y z -> E.projected b u v w ->
 -200<=u-x<=200 -> -200<=w-z<=200 ->
 G.apart a b=true -> y-v<98.
Proof.
 intros A B0 X Z0 T.
 pose proof (G.project _ _ _ _ A) as F1. pose proof (G.project _ _ _ _ B0) as F2.
 unfold G.spans in F1,F2.
 unfold G.apart in T. destruct (_ || _)%bool eqn:F.
 - rewrite !orb_true_iff,!Z.ltb_lt in F.
   destruct F as [[[[F|F]|F]|F]|F]; apply IZR_lt in F;
    rewrite ?plus_IZR,?minus_IZR in F; lra.
 - apply existsb_exists in T as [[[r s] k] [_ T]].
   unfold G.separates in T. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T.
   destruct T as [K T]. apply IZR_le in K. apply IZR_lt in T.
   rewrite !plus_IZR,!mult_IZR,!plus_IZR in T.
   destruct F1 as [_ [_ [_ L1]]]. destruct F2 as [_ [_ [_ L2]]].
   specialize (L1 r s k). specialize (L2 r s k).
   pose proof (G.horizontal r _ _ X) as R. pose proof (G.horizontal s _ _ Z0) as S.
   clear - R S T K L1 L2. nra.
Qed.

Definition site d i t x z :=
 D.is_face live d i t /\ C.here x /\ C.here z /\ PSSWindow.passes x z t.
Lemma project d i t x z : P.all_faces d -> site d i t x z ->
 exists y, E.projected t (IZR x) y (IZR z) /\
 -8193 <= real32 (H.height t x z) <= 8193 /\
 finite32 (H.height t x z) /\ -1/8 <= real32 (H.height t x z)-y <= 1/8.
Proof.
 intros M [[I [J U]] [X [Z0 L]]].
 unfold live,D.upward in U. rewrite !andb_true_iff,Z.ltb_lt,negb_true_iff in U.
 destruct U as [[K W] _].
 destruct (C.projected x z t (or_introl (conj K L))) as [y Y].
 destruct (M _ _ I J W) as [G0 A]. destruct (P.fit _ _ G0 _ _ _ Y) as [Y0 _].
 destruct (A _ _ _ X Z0 Y) as [F V]. fold (H.height t x z) in F,V.
 exists y. split;[exact Y|]. split;[lra|exact (conj F V)].
Qed.

Definition leaves a b x z u w :=
 Float32.cmp Cgt (H.height a x z)
   (Float32.add (H.height b u w) (single_int 100)) = true.
Local Transparent Float32.cmp Float32.compare.
Lemma necessary d i j a b x z u w :
 P.all_faces d -> site d i a x z -> site d j b u w ->
 (-200<=u-x<=200)%Z -> (-200<=w-z<=200)%Z ->
 leaves a b x z u w -> G.apart a b=false.
Proof.
 intros M A B0 [X1 X2] [Z1 Z2] L.
 destruct (project _ _ _ _ _ M A) as (y&Y&_&F&Q).
 destruct (project _ _ _ _ _ M B0) as (v&V&T&K&S).
 destruct (exact_int 100 ltac:(lia)) as [N C0].
 destruct (P.plus15 _ _ K C0 ltac:(lra)) as [O W].
 apply IZR_le in X1,X2,Z1,Z2. rewrite minus_IZR in X1,X2,Z1,Z2.
 unfold leaves,Float32.cmp,Float32.compare in L.
 rewrite Bcompare_correct in L by assumption.
 destruct Rcompare eqn:R; try discriminate. apply Rcompare_Gt_inv in R.
 fold real32 in R. destruct (G.apart a b) eqn:D0;[|reflexivity].
 pose proof (apart _ _ _ _ _ _ _ _ Y V ltac:(lra) ltac:(lra) D0). lra.
Qed.

Definition listed d a b :=
 exists l, In (Some a,l) (table d) /\ In (Some b) l.
Definition complete d := forall i j a b x z u w,
 site d i a x z -> site d j b u w -> leaves a b x z u w ->
 (200 < Z.abs (u-x))%Z \/ (200 < Z.abs (w-z))%Z \/ listed d a b.
Lemma complete_ok d : P.all_faces d -> complete d.
Proof.
 intros P0 i j a b x z u w A B0 L.
 destruct (Z_lt_dec 200 (Z.abs (u-x))) as [X|X];[now left|right].
 destruct (Z_lt_dec 200 (Z.abs (w-z))) as [Z0|Z0];[now left|right].
 pose proof (necessary _ _ _ _ _ _ _ _ _ P0 A B0 ltac:(lia) ltac:(lia) L) as U.
 exists (row (floors d) (Some a)). split.
 - unfold table. apply in_map_iff. exists (Some a).
   split;[reflexivity|]. unfold floors. exact (D.member _ _ _ _ (proj1 A)).
 - unfold row. apply filter_In. split.
   + unfold floors. exact (D.member _ _ _ _ (proj1 B0)).
   + change (negb (G.apart a b)=true). rewrite U. reflexivity.
Qed.

Lemma jp : census E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : census E.us=true. Proof. vm_compute. reflexivity. Qed.
(** Zero-based mesh indices, deliberately not collision source lines.
    In particular 721..835 includes 1509 and 1510; 1094..1112 covers
    1782..1800. A different last support is a different case. *)
Local Open Scope Z_scope.
Definition ranges : list (nat*nat) :=
 [(93,3);(99,1);(104,2);(130,1);(133,1);(179,2);(551,2);
  (569,1);(573,1);(585,2);(676,1);(679,2);(692,1);(695,2);
  (698,1);(706,1);(708,1);(710,3);(721,115);(853,4);(865,6);
  (872,1);(876,2);(880,4);(895,2);(899,2);(902,1);(905,1);
  (908,2);(914,4);(920,1);(923,1);(931,2);(936,1);(938,1);
  (970,4);(1094,19);(1123,3)]%nat.
Definition blocked := map Z.of_nat (flat_map (fun r=>seq (fst r) (snd r)) ranges).
Definition closed d :=
 let ts:=floors d in
 forallb (fun i=>match B.decode d i with
 | Some t => live t && forallb (fun dest=>negb (keep (Some t) dest)) ts
 | None=>false end) blocked.
Definition bounce d :=
 let ts:=floors d in
 let flat:=filter (fun f=>match f with Some t=>high_enough t | None=>false end) ts in
 Nat.eqb (length flat) 250.
Lemma survey_jp : closed E.jp=true /\ bounce E.jp=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma survey_us : closed E.us=true /\ bounce E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Definition exclusion d := forall i j a b x z u w,
 In i blocked -> site d i a x z -> site d j b u w ->
 -200<=u-x<=200 -> -200<=w-z<=200 ->
 Float32.cmp Cgt (H.height a x z)
   (Float32.add (H.height b u w) (single_int 100)) = false.
Lemma exclusion_ok d : P.all_faces d -> closed d=true -> exclusion d.
Proof.
 intros M L i j a b x z u w I A B0 X Z0.
 destruct (Float32.cmp _ _ _) eqn:T;[|reflexivity].
 change (leaves a b x z u w) in T.
 pose proof (necessary _ _ _ _ _ _ _ _ _ M A B0 X Z0 T) as V.
 unfold closed in L. rewrite forallb_forall in L. specialize (L _ I).
 destruct (proj1 A) as [_ [J _]]. rewrite J in L. apply andb_true_iff in L as [_ L].
 rewrite forallb_forall in L. specialize (L _ (D.member _ _ _ _ (proj1 B0))).
 change (negb (negb (G.apart a b))=true) in L. rewrite V in L. discriminate.
Qed.
Definition boundary := E.drop_guards=true /\ census E.jp=true /\ census E.us=true /\
 complete E.jp /\ complete E.us /\ bounce E.jp=true /\ bounce E.us=true /\
 exclusion E.jp /\ exclusion E.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U].
 destruct survey_jp as [CJ BJ]. destruct survey_us as [CU BU].
 exact (conj E.drop_guards_ok (conj jp (conj us
   (conj (complete_ok _ J) (conj (complete_ok _ U) (conj BJ (conj BU
     (conj (exclusion_ok _ J CJ) (exclusion_ok _ U CU))))))))).
Qed.
End Relaunch.

Theorem relaunch_checked : Relaunch.boundary.
Proof. exact Relaunch.checked. Qed.
