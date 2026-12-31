(** First improvement after the box. For any two valid static supports
    the test uses the corrected floor coordinates. It does not matter how
    many previous wall contacts occurred, or which action issued the query. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow SkipGround StaticGap Headroom Plane32 RoadPoll ClimbRoute.
Import ListNotations PSSMesh.
Module RiseToRail.
Module B := Brake868.
Module D := StaticGap.
Module G := SkipGround.
Module H := Headroom.
Local Open Scope Z_scope.

Definition rails := [981;982;1131;1133].
Definition directions : list (Z*Z) :=
 [(-150,26);(-36,140);(54,94);(0,176);(26,112);(18,157)].
Definition plane a b (p:Z*Z) :=
 let f:=G.plane (fst p) (snd p) 1000 in
 102000 <=? B.low f b - B.high f a.
Definition low t := D.upward t && (B.low B.y t <=? -3941).
Definition inventory d := let l:=D.group low (D.whole d) in
 Nat.eqb (length l) 50 &&
 forallb (fun id => match B.decode d (id-683) with
 | None=>false
 | Some b => forallb (fun o=>match o with
    | Some a => existsb (plane a b) directions | None => false end) l
 end) rails.
Lemma checked_maps : inventory EarlyGround.jp=true /\ inventory EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Opaque D.whole D.group.
Lemma choose d i j a b : inventory d=true ->
 D.is_face D.upward d i a -> B.low B.y a<= -3941 ->
 D.is_face D.upward d j b -> In (683+j) rails ->
 existsb (plane a b) directions=true.
Proof.
 intros L [I [T U]] Y [_ [V _]] N.
 assert (A:D.is_face low d i a).
 { split;[exact I|]. split;[exact T|]. unfold low. rewrite U. apply Z.leb_le in Y.
   now rewrite Y. }
 apply D.member in A.
 unfold inventory in L. cbv zeta in L.
 apply andb_true_iff in L as [_ L]. rewrite forallb_forall in L.
 specialize (L _ N). replace (683+j-683) with j in L by lia.
 change (B.decode d j=Some b) in V. rewrite V in L.
 rewrite forallb_forall in L. exact (L _ A).
Qed.

Local Open Scope R_scope.
Lemma difference a b x y z X Y Z0 r :
 EarlyGround.projected a x y z -> EarlyGround.projected b X Y Z0 ->
 existsb (plane a b) directions=true ->
 0<=r -> -r<=X-x<=r -> -r<=Z0-z<=r ->
 102000<=1000*(Y-y)+176*r.
Proof.
 intros S T L R J K.
 apply existsb_exists in L as ([p q]&A&V).
 destruct (G.project _ _ _ _ S) as [_ [_ [_ U]]].
 destruct (G.project _ _ _ _ T) as [_ [_ [_ W]]].
 specialize (U p q 1000%Z). specialize (W p q 1000%Z).
 unfold plane in V. cbn [fst snd] in V.
 apply Z.leb_le,IZR_le in V. rewrite minus_IZR in V.
 unfold G.spans in U,W. unfold directions in A. cbn [In] in A.
 destruct A as [A|[A|[A|[A|[A|[A|A]]]]]];[| | | | | |contradiction];
 inversion A;subst p q;lra.
Qed.

Definition cell d i t x z := D.is_face D.upward d i t /\ PSSWindow.passes x z t /\
 (-8192<=x<=8192)%Z /\ (-8192<=z<=8192)%Z.
Definition bound d := forall i j a b x z X Z0 r,
 cell d i a x z -> cell d j b X Z0 ->
 -8192<=real32 (H.height a x z)<=real32 ClimbRoute.crest ->
 In (683+j)%Z rails -> 0<=r -> -r<=IZR X-IZR x<=r -> -r<=IZR Z0-IZR z<=r ->
 let h:=real32 (H.height a x z) in
 let k:=H.height b X Z0 in
 10175/100<=real32 k-h+176/1000*r /\
 (forall v, -8192<=real32 v<=8192 -> H.accepts_floor v k ->
  2273/100<=real32 v-h+176/1000*r) /\
 (r<=129 -> ~H.accepts_floor (H.height a x z) k).
Local Transparent Float32.of_bits.
Lemma upper d : inventory d=true -> Plane32.all_faces d -> bound d.
Proof.
 intros L P i j a b x z X Z0 r (I&A&U&V) (J&C&W&F) K N R S T.
 destruct (RoadPoll.heights d i a x z P I A U V) as (y&Q&G0&FI&E).
 destruct (RoadPoll.heights d j b X Z0 P J C W F) as (Y&D0&G1&FJ&E1).
 assert (M:real32 ClimbRoute.crest= -16142319/4096) by reflexivity.
 destruct (G.project _ _ _ _ Q) as [_ [Span _]]. unfold G.spans in Span.
 assert (Q0:(B.low B.y a<= -3941)%Z).
 { destruct (Z_le_dec (B.low B.y a) (-3941));[assumption|].
   assert (O:(-3940<=B.low B.y a)%Z) by lia. apply IZR_le in O. lra. }
 pose proof (difference a b _ _ _ _ _ _ r Q D0 (choose d i j a b L I Q0 J N) R S T) as Z1.
 cbv zeta. split;[lra|].
 assert (C0: -8193<=real32 (H.height b X Z0)<=8193) by lra.
 split.
 - intros v B0 OK. pose proof (H.rise_ok _ _ B0 FJ C0 OK). lra.
 - intros B0 OK.
   assert (Z2:-8192<=real32 (H.height a x z)<=8192).
   { lra. }
   pose proof (H.rise_ok _ _ Z2 FJ C0 OK). lra.
Qed.
Definition boundary := H.code /\ bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [P Q]. destruct checked_maps as [A B0].
 exact (conj (proj1 H.checked) (conj (upper _ A P) (upper _ B0 Q))).
Qed.
End RiseToRail.
Theorem rise_to_rail_checked : RiseToRail.boundary.
Proof. exact RiseToRail.checked. Qed.
