(** First transfer from a nonrail support to a charging rail after the
    box break. The boxes use integer floor coordinates AFTER corrections.
    No restrictions on controller, action, facing, or previous duration. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import Floats.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow SkipGround StaticGap Headroom Plane32 RoadPoll ClimbRoute RiseToRail.
Import ListNotations PSSMesh.
Module RailBands.
Module B := Brake868.
Module D := StaticGap.
Module G := SkipGround.
Module H := Headroom.
Module R0 := RiseToRail.
Local Open Scope Z_scope.

Definition rails := [981;982;983;984;1125;1131;1132;1133].
Definition dirs : list (Z*Z) :=
 [(-1500,260);(-360,1400);(540,940);(0,1760);(260,1120);(180,1570);
  (-270,1480);(0,1758);(10000,0);(-10000,0);(0,10000);(0,-10000)].
Definition plane a b r m (p:Z*Z) :=
 let f:=G.plane (fst p) (snd p) 10000 in
 m+r*(Z.abs (fst p)+Z.abs (snd p)) <=? B.low f b-B.high f a.
Definition check a b := (-3788 <=? B.low B.y b) ||
 (existsb (plane a b 129 792960) dirs && existsb (plane a b 26 974046) dirs).
Definition test d n :=
 let i:=Z.of_nat n in
 existsb (Z.eqb (683+i)) rails ||
 match B.decode d i with
 | None=>false
 | Some a=>negb (D.upward a) || (-3878 <? B.low B.y a) ||
    forallb (fun s=>match B.decode d (s-683) with
       | None=>false | Some b=>check a b end) rails
 end.
Definition inventory d := forallb (test d) (seq 0 1126).
Lemma maps : inventory EarlyGround.jp=true /\ inventory EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Lemma choose d i j a b : inventory d=true -> D.is_face D.upward d i a ->
 D.is_face D.upward d j b -> ~In (683+i) rails -> In (683+j) rails ->
 B.low B.y a<= -3878 -> check a b=true.
Proof.
 intros L [I [T U]] [_ [V _]] A N Y.
 unfold inventory in L. rewrite forallb_forall in L.
 specialize (L (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold test in L. rewrite Z2Nat.id in L by lia. cbv zeta in L.
 change (B.decode d i=Some a) in T. rewrite T,U in L.
 apply orb_true_iff in L as [E|E].
 - apply existsb_exists in E as (s&S&K). apply Z.eqb_eq in K. subst s. contradiction.
 - apply orb_true_iff in E as [F|F].
   + apply orb_true_iff in F as [F|F];[discriminate|apply Z.ltb_lt in F;lia].
   + rewrite forallb_forall in F. specialize (F _ N).
     replace (683+j-683) with j in F by lia. change (B.decode d j=Some b) in V.
     now rewrite V in F.
Qed.

Local Open Scope R_scope.
Lemma difference a b x y z X Y Z0 (r m:Z) :
 EarlyGround.projected a x y z -> EarlyGround.projected b X Y Z0 ->
 existsb (plane a b r m) dirs=true ->
 -IZR r<=X-x<=IZR r -> -IZR r<=Z0-z<=IZR r ->
 IZR m<=10000*(Y-y).
Proof.
 intros S T L J K.
 apply existsb_exists in L as ([p q]&A&V).
 destruct (G.project _ _ _ _ S) as [_ [_ [_ U]]].
 destruct (G.project _ _ _ _ T) as [_ [_ [_ W]]].
 specialize (U p q 10000%Z). specialize (W p q 10000%Z).
 unfold plane in V. cbn [fst snd] in V.
 apply Z.leb_le,IZR_le in V. rewrite minus_IZR,plus_IZR,mult_IZR in V.
 unfold G.spans in U,W.
 assert (axis:forall (t:Z) d, -IZR r<=d<=IZR r ->
          IZR t*d<=IZR r*IZR (Z.abs t)).
 { intros t d R. destruct (Z_le_dec 0 t) as [F|F].
   - rewrite Z.abs_eq by lia. apply IZR_le in F. nra.
   - rewrite Z.abs_neq by lia. rewrite opp_IZR.
     assert (G:(t<=0)%Z) by lia. apply IZR_le in G. nra. }
 rewrite plus_IZR in V.
 pose proof (axis p _ J). pose proof (axis q _ K). lra.
Qed.

Definition limits h v x z X Z0 :=
 (let gap:=real32 v-real32 h in
  (-129<=IZR X-IZR x<=129 -> -129<=IZR Z0-IZR z<=129 -> 26/1000<=gap) /\
  (-26<=IZR X-IZR x<=26 -> -26<=IZR Z0-IZR z<=26 -> 107/10<=gap)).
Definition bound d := forall i j a b x z X Z0 v,
 R0.cell d i a x z -> R0.cell d j b X Z0 -> ~In (683+i)%Z rails -> In (683+j)%Z rails ->
 -8192<=real32 (H.height a x z)<= -7755829/2000 -> -8192<=real32 v<=8192 ->
 H.accepts_floor v (H.height b X Z0) -> limits (H.height a x z) v x z X Z0.
Lemma upper d : inventory d=true -> Plane32.all_faces d -> bound d.
Proof.
 intros L P i j a b x z X Z0 v (I&A&U&V) (J&C&W&F) Out In0 K B0 OK.
 destruct (RoadPoll.heights d i a x z P I A U V) as (y&Q&G0&FI&E).
 destruct (RoadPoll.heights d j b X Z0 P J C W F) as (Y&D0&G1&FJ&E1).
 assert (C0: -8193<=real32 (H.height b X Z0)<=8193) by lra.
 pose proof (H.rise_ok _ _ B0 FJ C0 OK) as R.
 destruct (G.project _ _ _ _ Q) as [_ [Span _]]. unfold G.spans in Span.
 assert (Q0:(B.low B.y a<= -3878)%Z).
 { destruct (Z_le_dec (B.low B.y a) (-3878));[assumption|].
   assert (O:(-3877<=B.low B.y a)%Z) by lia. apply IZR_le in O. lra. }
 pose proof (choose d i j a b L I J Out In0 Q0) as T.
 unfold check in T. rewrite orb_true_iff,Z.leb_le,andb_true_iff in T.
 unfold limits. destruct T as [T|[T1 T2]].
 - destruct (G.project _ _ _ _ D0) as [_ [Span1 _]]. unfold G.spans in Span1.
   apply IZR_le in T. split;intros;lra.
 - split; intros S1 S2.
   + pose proof (difference _ _ _ _ _ _ _ _ _ _ Q D0 T1 S1 S2). lra.
   + pose proof (difference _ _ _ _ _ _ _ _ _ _ Q D0 T2 S1 S2). lra.
Qed.
Definition boundary := H.code /\ bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [P Q]. destruct maps as [A B0].
 exact (conj (proj1 H.checked) (conj (upper _ A P) (upper _ B0 Q))).
Qed.
End RailBands.
Theorem rail_bands_checked : RailBands.boundary.
Proof. exact RailBands.checked. Qed.
