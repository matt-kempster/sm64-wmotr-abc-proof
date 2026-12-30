(** Can a second find_floor at unchanged integer X/Z leave Mario
    substantially below the new floor after a snap to the first one?
    Allow arbitrary choices of both static live surfaces. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
  Brake868 SkipPinData SkipGround StaticGap Plane32 MeshCasts Headroom Relaunch.
Import ListNotations PSSMesh.
Module Layers.
Module B := Brake868.
Module E := EarlyGround.
Module H := Headroom.
Module G := SkipGround.
Module D := StaticGap.
Module R0 := Relaunch.
Local Open Scope Z_scope.

Definition sub (a b:point) : point :=
 (B.px a-B.px b,B.y a-B.y b,B.z a-B.z b).
Definition edges (t:triangle) :=
 let '(a,b,c):=t in [sub a c;sub b a;sub c b].
Definition cross (a b:point) := normal ((0,0,0),a,b).
Definition test a b (v:point) :=
 let '(x,y,z):=v in
 let '(i,j,k):=if y <? 0 then (-x,-z,-y) else (x,z,y) in
 let f:=G.plane i j k in
 if k =? 0 then (B.high f b <? B.low f a) || (B.high f a <? B.low f b)
 else (0 <? k) && ((B.high f b <=? B.low f a) ||
                   (B.high f a + 80*k <=? B.low f b)).
Definition axes a b :=
 let s:=edges a in let t:=edges b in
 normal a :: normal b ::
 (flat_map (fun u=>map (cross u) t) s ++ map (cross (0,1,0)) (s++t)).
Definition simple a b :=
 (B.high B.y b <=? B.low B.y a) || (B.high B.y a+80 <=? B.low B.y b) ||
 (B.high B.px a <? B.low B.px b) || (B.high B.px b <? B.low B.px a) ||
 (B.high B.z a <? B.low B.z b) || (B.high B.z b <? B.low B.z a).
Definition stair a b :=
 (-4587 <=? B.low B.y a) && (B.high B.y b <=? -4484) &&
 (-6741 <=? B.low B.px b) && (B.high B.px b <=? -5973) &&
 (5117 <=? B.low B.z b) && (B.high B.z b <=? 5342).
Definition good a b :=
 if simple a b then true else
 if existsb (test a b) (axes a b) then true else stair a b.
Definition all (l:list (option triangle)) :=
 forallb (fun a=>match a with Some t=>
 forallb (fun b=>match b with Some u=>good t u | _=>false end) l
 | _=>false end) l.
Definition census d := all (R0.floors d).
Lemma jp : census E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : census E.us=true. Proof. vm_compute. reflexivity. Qed.
Local Opaque D.whole D.group.

Lemma take l a b :
 all l=true -> In (Some a) l -> In (Some b) l -> good a b=true.
Proof.
 unfold all. rewrite forallb_forall. intros V A T. specialize (V _ A).
 cbn beta iota in V. rewrite forallb_forall in V. exact (V _ T).
Qed.
Local Opaque all.
Local Open Scope R_scope.
Definition stairs x y z h :=
 -6741<=x<= -5973 /\ 5117<=z<=5342 /\ -4587<=y /\ h<= -4484.
Lemma geometry a b x y z h :
 E.projected a x y z -> E.projected b x h z -> good a b=true ->
 h<=y \/ y+80<=h \/ stairs x y z h.
Proof.
 intros A T V. destruct (G.project _ _ _ _ A) as [X [Y [Z0 U]]].
 destruct (G.project _ _ _ _ T) as [P [Q [W L]]].
 unfold G.spans in *. unfold good in V.
 destruct (simple a b) eqn:S.
 - unfold simple in S. rewrite !orb_true_iff,!Z.leb_le,!Z.ltb_lt in S.
   destruct S as [[[[[S|S]|S]|S]|S]|S];
    first [apply IZR_le in S|apply IZR_lt in S];try rewrite plus_IZR in S;lra.
 - destruct (existsb _ _) eqn:J.
   + apply existsb_exists in J as [[[r s] t] [_ C]].
     unfold test in C. cbn beta iota zeta in C.
     destruct (if (s <? 0)%Z then ((-r,-t,-s)%Z) else (r,t,s)) as [[i j] k] eqn:M.
     specialize (U i j k). specialize (L i j k).
     destruct (k =? 0)%Z eqn:F.
     * apply Z.eqb_eq in F. subst k. rewrite orb_true_iff,!Z.ltb_lt in C.
       destruct C as [C|C];apply IZR_lt in C;lra.
     * rewrite andb_true_iff,orb_true_iff,Z.ltb_lt,!Z.leb_le in C.
       destruct C as [K C]. apply IZR_lt in K.
       destruct C as [C|C];apply IZR_le in C.
       -- left. nra.
       -- right;left. rewrite plus_IZR,mult_IZR in C. nra.
   + unfold stair in V. rewrite !andb_true_iff,!Z.leb_le in V.
     destruct V as [[[[[A1 A2] A3] A4] A5] A6].
     apply IZR_le in A1,A2,A3,A4,A5,A6. right;right. unfold stairs. lra.
Qed.

(** Center of the proof: the next query accepts the second surface at
    the first surface's rounded Y. Neither priority nor yaw is assumed. *)
Definition bound d := forall i j a b x z,
 R0.site d i a x z -> R0.site d j b x z ->
 -8192<=real32 (H.height a x z)<=8192 ->
 H.accepts_floor (H.height a x z) (H.height b x z) ->
 real32 (H.height b x z)-real32 (H.height a x z)<=1/4 \/
 (-6741<=x<= -5973 /\ 5117<=z<=5342)%Z /\
 -4587-1/8<=real32 (H.height a x z) /\ real32 (H.height b x z)<= -4484+1/8.
Lemma prove d : Plane32.all_faces d -> census d=true -> bound d.
Proof.
 intros T V i j a b x z A B0 P Q.
 destruct (R0.project _ _ _ _ _ T A) as (y&Y&_&_&K).
 destruct (R0.project _ _ _ _ _ T B0) as (h&F&W&L&N).
 pose proof (H.rise_ok _ _ P L W Q) as C.
 unfold census, R0.floors in V.
 pose proof (take (D.group R0.live (D.whole d)) a b V
  (D.member R0.live d i a (proj1 A)) (D.member R0.live d j b (proj1 B0))) as J.
 destruct (geometry _ _ _ _ _ _ Y F J) as [G0|[G0|G0]].
 - left;lra.
 - exfalso;lra.
 - unfold stairs in G0. right. split;[repeat split;apply le_IZR;lra|lra].
Qed.
Definition boundary := census E.jp=true /\ census E.us=true /\ bound E.jp /\ bound E.us.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [J U].
 exact (conj jp (conj us (conj (prove _ J jp) (prove _ U us)))).
Qed.
End Layers.
Theorem layers_checked : Layers.boundary. Proof. exact Layers.checked. Qed.
