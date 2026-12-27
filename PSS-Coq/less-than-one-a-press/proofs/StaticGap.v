(** There is no narrow positive floor-to-ceiling clearance in the
    static collision file. Exact geometry at a common horizontal point.
    A separate step is needed to relate returned binary32 heights. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From compcert Require Import AST.
From PSS.Proofs Require Import Mesh EarlyGround Brake868 InsideRail
 SkipPinData SkipGround.
Import PSSMesh ListNotations.
Module StaticGap.
Import SkipPinData.
Module G := SkipGround.
Local Open Scope Z_scope.

Definition upward t := (0 <? B.y (normal t)) && negb (InsideRail.wall t).
Definition downward t := (B.y (normal t) <? 0) && negb (InsideRail.wall t).
Definition whole d := map (fun i => B.decode d (Z.of_nat i)) (seq 0 1126).
Definition group (f:triangle -> bool) l :=
 filter (fun a => match a with Some t => f t | _ => false end) l.
Definition axis : list (Z*Z*Z) :=
 [(25075,30052,212651);(-366054,107357,1590966);(203,-58,835);
  (0,23,208);(0,-5,1181);(0,-133,1333);(-1,0,1);(-1024,-127,127)].
Definition separates a b d :=
 let '(i,j,k):=d in let f:=G.plane i j k in
 (0 <? k) && ((B.high f b <=? B.low f a) ||
  (517280*k <=? 1333*(B.low f b-B.high f a))).
Definition gap a b :=
 if (B.high B.y b <=? B.low B.y a) ||
   (517280 <=? 1333*(B.low B.y b-B.high B.y a)) ||
   (B.high B.px a <? B.low B.px b) || (B.high B.px b <? B.low B.px a) ||
   (B.high B.z a <? B.low B.z b) || (B.high B.z b <? B.low B.z a)
 then true else existsb (separates a b) axis.
Definition check d :=
 let all:=whole d in let floors:=group upward all in let roofs:=group downward all in
 Nat.eqb (length floors) 467 && Nat.eqb (length roofs) 53 &&
 forallb (fun x=>match x with None=>false|_=>true end) all &&
 forallb (fun a => match a with Some t =>
 forallb (fun b => match b with Some u => gap t u | _=>false end) roofs
 | _=>false end) floors.
Lemma jp : check E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : check E.us=true. Proof. vm_compute. reflexivity. Qed.
Definition is_face f d i t :=
 0<=i<1126 /\ B.decode d i=Some t /\ f t=true.
Lemma member f d i t : is_face f d i t -> In (Some t) (group f (whole d)).
Proof.
 intros [H [C Y]]. apply filter_In. split.
 - apply in_map_iff. exists (Z.to_nat i). rewrite Z2Nat.id by lia.
   split; [exact C|apply in_seq;lia].
 - exact Y.
Qed.
Local Opaque whole group.
Definition fits (l : list (option triangle)) :=
 forallb (fun a => match a with Some t =>
 forallb (fun b => match b with Some u => gap t u | _=>false end) (group downward l)
 | _=>false end) (group upward l).
Lemma get_gap (l:list(option triangle)) a b :
 fits l=true -> In (Some a) (group upward l) -> In (Some b) (group downward l) ->
 gap a b=true.
Proof.
 intros H U V. unfold fits in H. rewrite forallb_forall in H.
 specialize (H _ U). cbn beta iota in H.
 rewrite forallb_forall in H. exact (H _ V).
Qed.
Lemma checked_pair d i j a b :
 check d=true -> is_face upward d i a -> is_face downward d j b -> gap a b=true.
Proof.
 intros H A B0. unfold check in H. cbv zeta in H.
 apply andb_true_iff in H as [_ H].
 exact (get_gap (whole d) a b H (member _ _ _ _ A) (member _ _ _ _ B0)).
Qed.

Definition floor1541 : triangle :=
 ((2275,-1812,-1477),(2275,-1945,-2810),(1456,-1945,-2810)).
Definition ceil1664 : triangle :=
 ((2275,-1443,-1719),(2275,-1443,-1668),(2254,-1421,-1668)).
Definition data d := is_face upward d 858 floor1541 /\ is_face downward d 977 ceil1664.
Lemma witness : data E.jp /\ data E.us.
Proof. unfold data,is_face. repeat split;first [lia|vm_compute;reflexivity]. Qed.

Local Open Scope R_scope.
Definition minimum := 517280/1333.
Lemma separated a b x y z h :
 E.projected a x y z -> E.projected b x h z -> gap a b=true ->
 h<=y \/ minimum<=h-y.
Proof.
 intros A C H. destruct (G.project _ _ _ _ A) as [X [Y [Z0 U]]].
 destruct (G.project _ _ _ _ C) as [P [Q [R V]]].
 unfold G.spans in *. unfold minimum. unfold gap in H.
 destruct (_ || _)%bool eqn:L.
 - rewrite !orb_true_iff,!Z.leb_le,!Z.ltb_lt in L.
   destruct L as [[[[[L|L]|L]|L]|L]|L];
   first [apply IZR_le in L|apply IZR_lt in L];try rewrite mult_IZR,minus_IZR in L;lra.
 - apply existsb_exists in H as ([[i j] k]&_&D).
   cbn [separates] in D.
   rewrite andb_true_iff,orb_true_iff,Z.ltb_lt,!Z.leb_le in D.
   destruct D as [K0 D]. apply IZR_lt in K0. specialize (U i j k). specialize (V i j k).
   destruct D as [D|D];apply IZR_le in D; [left;nra|].
   rewrite !mult_IZR,minus_IZR in D. right. nra.
Qed.
Definition lower d := forall i j a b x y z h,
 is_face upward d i a -> is_face downward d j b ->
 E.projected a x y z -> E.projected b x h z -> y<h -> minimum<=h-y.
Lemma lower_ok d : check d=true -> lower d.
Proof.
 intros D i j a b x y z h A C F0 T H.
 destruct (separated _ _ _ _ _ _ F0 T (checked_pair _ _ _ _ _ D A C));lra.
Qed.
Definition attained d := exists i j a b x y z h,
 is_face upward d i a /\ is_face downward d j b /\
 E.projected a x y z /\ E.projected b x h z /\ y<h /\ h-y=minimum.
Lemma attained_ok d : data d -> attained d.
Proof.
 intros [F0 C]. exists 858%Z,977%Z,floor1541,ceil1664,2275,(-1443-minimum),(-1668),(-1443).
 split;[exact F0|]. split;[exact C|]. unfold minimum.
 split.
 - exists (1142/1333),(191/1333),0. cbn [E.mix floor1541 E.py E.pz fst snd]. repeat split;lra.
 - split.
   + exists 0,1,0. cbn [E.mix ceil1664 E.py E.pz fst snd]. repeat split;lra.
   + split;lra.
Qed.
Definition boundary := check E.jp=true /\ check E.us=true /\
 lower E.jp /\ lower E.us /\ attained E.jp /\ attained E.us.
Theorem checked : boundary.
Proof.
 exact (conj jp (conj us (conj (lower_ok _ jp) (conj (lower_ok _ us)
  (conj (attained_ok _ (proj1 witness)) (attained_ok _ (proj2 witness))))))).
Qed.
End StaticGap.
Theorem static_gap_checked : StaticGap.boundary.
Proof. exact StaticGap.checked. Qed.
