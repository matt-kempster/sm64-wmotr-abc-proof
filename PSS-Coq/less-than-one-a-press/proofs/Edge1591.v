(** Reverse edge test. The controller/slide velocity enclosure and the
    absence of pushes are external to this theorem. Once the displacement
    bounds hold, every next query stays on the road and rises slightly.
    This includes all integer cells and both sides of the diagonal. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh FloorWindow Source GroundSource RailGate
  EarlyGround SkipGround StaticGap Brake868 Plane32 MeshCasts Headroom Relaunch
  Flight1591 Outer975 T11Floor Return1191.
Import ListNotations PSSMesh.
Module Edge1591.
Module E := EarlyGround.
Module G := SkipGround.
Module P := Plane32.
Module H := Headroom.
Module R0 := Relaunch.
Module F := PSSWindow.
Local Open Scope Z_scope.
Definition a := Flight1591.crest.
Definition b : triangle := ((5944,-112,4533),(5191,-245,5215),(5736,-217,5427)).
Definition mesh d :=
 StaticGap.is_face R0.live d 908 a /\ StaticGap.is_face R0.live d 909 b.
Lemma meshes : mesh E.jp /\ mesh E.us.
Proof. unfold mesh, StaticGap.is_face. repeat split;first [lia|vm_compute;reflexivity]. Qed.
Definition side x z := 690*(x-5191)+189*(z-5215).
Definition band q x z :=
 0<=q<=4 /\ 5191+21*q<=x<=5317+59*q /\ 5025-75*q<=z<=5228-44*q /\
 1300*q<=side x z.
Definition step x z u w :=
 21<=u-x<=59 /\ -75<=w-z<= -44 /\ 1300<=690*(u-x)+189*(w-z).
Definition road t x z := (t=a \/ t=b) /\ F.passes x z t.
Lemma start x z t : 5191<=x<=5317 -> 5025<=z<=5228 ->
 road t x z -> band 0 x z.
Proof.
 unfold band,side,road. intros X Z0 [[-> | ->] T];
  cbv [F.passes F.det a b Flight1591.crest] in T;lia.
Qed.
Lemma next q x z u w : band q x z -> q<4 -> step x z u w ->
 band (q+1) u w /\ (F.passes u w a \/ F.passes u w b).
Proof.
 unfold band,side,step. intros B K S. split;[lia|].
 cbv [F.passes F.det a b Flight1591.crest]. lia.
Qed.
Lemma site d q x z t : mesh d -> band q x z -> road t x z ->
 exists i, R0.site d i t x z.
Proof.
 intros [A B] V [[-> | ->] L]; [exists 908|exists 909];
 unfold R0.site; split;try assumption;
 unfold MeshCasts.here,band in *;intuition lia.
Qed.

Local Open Scope R_scope.
(** Both planes are lower bounds for the upper envelope on their
    union. One is exact, including on the common edge. *)
Definition planes x y z :=
 (88336477<= -19478*x+54681*z+390672*y /\
 -107611427<= -47292*x+51401*z+531326*y) /\
 (88336477= -19478*x+54681*z+390672*y \/
 -107611427= -47292*x+51401*z+531326*y).
Lemma project t x y z :
 t=a \/ t=b -> E.projected t x y z -> planes x y z.
Proof.
 intros C T. destruct (G.project _ _ _ _ T) as [_ [_ [_ K]]].
 pose proof (K (-19478)%Z 54681%Z 390672%Z) as L.
 pose proof (K (-47292)%Z 51401%Z 531326%Z) as M.
 clear K T. unfold G.spans in L,M.
 destruct C as [-> | ->];unfold planes.
 - change (88336477<= -19478*x+54681*z+390672*y<=88336477) in L.
   change (-107611427<= -47292*x+51401*z+531326*y<= -95695749) in M.
   lra.
 - change (88336477<= -19478*x+54681*z+390672*y<=100252155) in L.
   change (-107611427<= -47292*x+51401*z+531326*y<= -107611427) in M.
   lra.
Qed.
Lemma shift x z u w h k :
 planes (IZR x) h (IZR z) -> planes (IZR u) k (IZR w) ->
 step x z u w -> 6<=k-h<=27/2.
Proof.
 intros [A B] [C D] [[X Y] [[Z0 T] Q]].
 apply IZR_le in X,Y,Z0,T. rewrite minus_IZR in X,Y,Z0,T.
 destruct B,D;lra.
Qed.

Local Transparent Float32.cmp Float32.compare.
Lemma accepts v f :
 finite32 v -> finite32 f -> -8193<=real32 v<=8193 ->
 -8193<=real32 f<=8193 -> 5<=real32 f-real32 v<=14 ->
 H.accepts_floor v f /\ Float32.cmp Cgt v (Float32.add f (single_int 100))=false.
Proof.
 intros V F0 R S D. pose proof (Outer975.trunc v) as T.
 assert (L:(-16384<=T11Floor.index v<=16384)%Z) by (split;apply le_IZR;lra).
 destruct (H.large_exact _ L) as [K J].
 destruct (exact_int 78 ltac:(lia)) as [N A].
 destruct (exact_int 0 ltac:(lia)) as [O B0].
 destruct (exact_int 100 ltac:(lia)) as [C U].
 pose proof (neg_value (single_int 78)) as Z0.
 destruct (P.plus15 _ _ F0 (neg_finite _ A) ltac:(lra)) as [G0 M].
 destruct (Return1191.minus18 _ _ J G0 ltac:(lra)) as [P0 R1].
 destruct (P.plus15 _ _ F0 U ltac:(lra)) as [N0 R2].
 split.
 - unfold H.accepts_floor,Float32.cmp,Float32.compare.
   rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra).
   reflexivity.
 - unfold Float32.cmp,Float32.compare. rewrite Bcompare_correct by assumption.
   rewrite Rcompare_Lt by (fold real32;lra). reflexivity.
Qed.

Definition result d := mesh d /\ forall q x z t u w,
 band q x z -> (q<4)%Z -> road t x z -> step x z u w ->
 band (q+1) u w /\ (F.passes u w a \/ F.passes u w b) /\
 forall s, road s u w ->
 let v:=H.height t x z in let f:=H.height s u w in
 5<=real32 f-real32 v<=14 /\ H.accepts_floor v f /\
 Float32.cmp Cgt v (Float32.add f (single_int 100))=false.
Lemma proved d : mesh d -> P.all_faces d -> result d.
Proof.
 intros D T. split;[exact D|]. intros q x z t u w B0 L A S.
 destruct (next _ _ _ _ _ B0 L S) as [B1 W].
 split;[exact B1|]. split;[exact W|]. intros s R.
 destruct (site _ _ _ _ _ D B0 A) as [i I].
 destruct (site _ _ _ _ _ D B1 R) as [j J].
 destruct (R0.project _ _ _ _ _ T I) as (h&Q&H1&Y1&C1).
 destruct (R0.project _ _ _ _ _ T J) as (k&N&H2&Y2&C2).
 pose proof (shift _ _ _ _ _ _ (project _ _ _ _ (proj1 A) Q)
    (project _ _ _ _ (proj1 R) N) S).
 cbv zeta. split;[lra|]. apply accepts;try assumption;lra.
Qed.
Definition boundary :=
 mesh E.jp /\ mesh E.us /\
 (forall x z t, (5191<=x<=5317)%Z -> (5025<=z<=5228)%Z -> road t x z -> band 0 x z) /\
 result E.jp /\ result E.us.
Theorem checked : boundary.
Proof.
 destruct meshes as [J U]. destruct Plane32.checked as [P1 P2].
 exact (conj J (conj U (conj start (conj (proved _ J P1) (proved _ U P2))))).
Qed.
End Edge1591.
Theorem edge_1591_checked : Edge1591.boundary.
Proof. exact Edge1591.checked. Qed.
