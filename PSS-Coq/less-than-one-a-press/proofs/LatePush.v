(** Eastward wall corrections after the first rebound.  The geometry and
    arithmetic of the three pairs below are checked here.  Which queries
    occur, the loss between them, and the flight envelope come separately. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground InsideRail WallOrders Plane32 RemotePush Late1541.
Import ListNotations PSSMesh.
Module LatePush.
Module P := Plane32.
Module W := WallOrders.
Module G := T11Ground.
Local Open Scope Z_scope.

Inductive bend := top | middle | foot.
Definition labels g : list Z := match g with
 | top=>[1292;1293] | middle=>[1296;1297] | foot=>[1298;1300] end.
Definition ax g : Z := match g with top=>639868 | middle=>350565 | foot=>104847 end.
Definition az g : Z := match g with top=>768485 | middle=>936538 | foot=>994488 end.
Definition base g : Z := match g with top=> -1450748 | middle=>302179 | foot=>1364845 end.
Definition near (f:float32) scale value slack :=
 match P.fixed35 f with
 | Some n => Z.abs (scale*n-P.scale*value) <=? P.scale*slack
 | None=>false end.
Definition match_plane g t :=
 let p:=P.make t in
 near (P.cx p) 1000000 (ax g) 1 && near (P.cy p) 1 0 0 &&
 near (P.cz p) 1000000 (-az g) 1 && near (P.origin p) 1000 (base g) 1.
Definition faces d g := filter (fun q=>existsb (Z.eqb (fst q)) (labels g)) (W.walls d).
Definition survey d := forall g,
 map fst (faces d g)=labels g /\ forallb (fun q=>match_plane g (snd q)) (faces d g)=true.
Lemma surveys : survey InsideRail.jp /\ survey InsideRail.us.
Proof.
 assert (J:survey InsideRail.jp) by (intros [];vm_compute;split;reflexivity).
 split;[exact J|]. unfold survey,faces. rewrite <- (proj1 (proj2 (proj2 W.both_checked))). exact J.
Qed.

Local Open Scope R_scope.
Definition a g := IZR (ax g)/1000000.
Definition b g := IZR (az g)/1000000.
Definition c g := IZR (base g)/1000.
Definition h g x z := a g*x-b g*z+c g.
Definition cap g := match g with top=>640/1000 | middle=>351/1000 | foot=>105/1000 end.
Definition south g := match g with top=>769/1000 | middle=>937/1000 | foot=>995/1000 end.
Lemma numbers g :
 0<a g<1 /\ 0<b g<1 /\ a g+b g<=3/2 /\ -1500<=c g<=1500 /\
 a g+1/1000000<=cap g /\ b g+1/1000000<=south g /\
 cap g<=1 /\ south g<=1 /\
 999/1000<=a g*(a g-1/1000000)+b g*(b g-1/1000000).
Proof. destruct g;unfold a,b,c,cap,south;cbn [ax az base];lra. Qed.

Lemma near_ok f s i e : near f s i e=true ->
 finite32 f /\ -IZR e<=IZR s*real32 f-IZR i<=IZR e.
Proof.
 unfold near. destruct (P.fixed35 f) as [v|] eqn:Q;try discriminate.
 intros L. apply Z.leb_le in L. destruct (P.fixed_value _ _ Q) as [F U].
 split;[exact F|]. rewrite U. unfold P.den.
 apply Z.abs_le in L. destruct L as [L H]. apply IZR_le in L,H.
 rewrite opp_IZR, !mult_IZR,minus_IZR,!mult_IZR in L.
 rewrite minus_IZR,!mult_IZR in H. unfold P.scale in L,H. lra.
Qed.
Record coeff g p : Prop := {
 fx : finite32 (P.cx p); fy : finite32 (P.cy p);
 fz : finite32 (P.cz p); fo : finite32 (P.origin p);
 ex : -1/1000000<=real32 (P.cx p)-a g<=1/1000000;
 ey : real32 (P.cy p)=0;
 ez : -1/1000000<=real32 (P.cz p)+b g<=1/1000000;
 eo : -1/1000<=real32 (P.origin p)-c g<=1/1000
}.
Lemma coeff_ok d g i t : survey d -> In (i,t) (faces d g) -> coeff g (P.make t).
Proof.
 intros S M. destruct (S g) as [_ T]. rewrite forallb_forall in T.
 specialize (T _ M). change (match_plane g t=true) in T. unfold match_plane in T.
 rewrite !andb_true_iff in T. destruct T as [[[X Y] Z0] O].
 apply near_ok in X,Y,Z0,O. rewrite opp_IZR in Z0.
 constructor;unfold a,b,c;try tauto;lra.
Qed.

Definition coord x := finite32 x /\ -8192<=real32 x<=8192.
Lemma perturb u v : -1/1000000<=u<=1/1000000 -> -8192<=v<=8192 ->
 -9/1000<=u*v<=9/1000.
Proof. intros A B. destruct (Rle_dec v 0);nra. Qed.
Lemma term f x : finite32 f -> -1<=real32 f<=1 -> coord x ->
 finite32 (Float32.mul f x) /\
 -1/2048<=real32 (Float32.mul f x)-real32 f*real32 x<=1/2048 /\
 -8193<=real32 (Float32.mul f x)<=8193.
Proof.
 intros F L [C B]. assert (V: -8192<=real32 f*real32 x<=8192) by
  (destruct (Rle_dec (real32 x) 0);nra).
 destruct (G.mul13 _ _ F C V) as [K [_ E]]. split;[exact K|lra].
Qed.
Lemma measure g p x y z : coeff g p -> coord x -> coord y -> coord z ->
 finite32 (RemotePush.offset p x y z) /\
 -3/100<=real32 (RemotePush.offset p x y z)-h g (real32 x) (real32 z)<=3/100.
Proof.
 intros [X Y Z0 O A B C D] U V W0. pose proof (numbers g).
 destruct (term _ _ X ltac:(lra) U) as [M [E1 H1]].
 destruct (term _ _ Y ltac:(lra) V) as [N [E2 H2]]. rewrite B in E2.
 destruct (term _ _ Z0 ltac:(lra) W0) as [Q [E3 H3]].
 destruct (P.plus15 _ _ M N ltac:(lra)) as [F1 T1].
 destruct (P.plus15 _ _ F1 Q ltac:(lra)) as [F2 T2].
 destruct (P.plus15 _ _ F2 O ltac:(lra)) as [F3 T3].
 pose proof (perturb _ _ A (proj2 U)) as S1. rewrite Rmult_minus_distr_r in S1.
 pose proof (perturb _ _ C (proj2 W0)) as S2. rewrite Rmult_plus_distr_r in S2.
 unfold RemotePush.offset,h. split;[exact F3|lra].
Qed.
Local Transparent Float32.sub.
Lemma radial r o : finite32 r -> finite32 o -> 0<=real32 r<=50 ->
 -real32 r<=real32 o<=real32 r ->
 finite32 (Float32.sub r o) /\ 0<=real32 (Float32.sub r o)<=real32 r-real32 o+1/2048.
Proof.
 intros A B C D. pose proof (G.round13 (real32 r-real32 o) ltac:(lra)) as E.
 assert (T:Rabs (rn (real32 r-real32 o))<huge).
 { apply Rabs_lt. pose proof huge_size. lra. }
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE r o A B) as M.
 fold rn in M. rewrite Rlt_bool_true in M by exact T. destruct M as [R0 [F _]].
 change (real32 (Float32.sub r o)=rn (real32 r-real32 o)) in R0.
 split;[exact F|]. rewrite R0. pose proof (rn_le 0 (real32 r-real32 o) ltac:(lra)).
 assert (Z0:rn 0=0) by (unfold rn;apply round_0; apply valid_rnd_round_mode). lra.
Qed.

Definition add x n k := Float32.add x (Float32.mul n k).
Definition point x := finite32 x /\ -8000<=real32 x<=8000.
Lemma write x n k : point x -> finite32 n -> -1<=real32 n<=1 ->
 finite32 k -> 0<=real32 k<=101 ->
 -1/1000<=(real32 (add x n k)-real32 x)-real32 n*real32 k<=1/1000.
Proof.
 intros [X Y] N W0 K U. assert (B: -101<=real32 n*real32 k<=101) by nra.
 destruct (G.mul13 _ _ N K ltac:(lra)) as [F [_ E]].
 destruct (G.plus13 _ _ X F ltac:(lra)) as [_ [_ V]]. unfold add. lra.
Qed.

(** x,z are the common query position. u,v are the running accumulator
    before the particular face is applied. The plane test admits both
    radii and even grants both triangles on the diagonal. *)
Definition hit d g H k dx dz :=
 exists i t x y z r u v,
 In (i,t) (faces d g) /\ coord x /\ coord y /\ coord z /\
 point u /\ point v /\ finite32 r /\ 0<=real32 r<=50 /\
 let p:=P.make t in let o:=RemotePush.offset p x y z in
 -real32 r<=real32 o<=real32 r /\
 H=h g (real32 x) (real32 z) /\
 let w:=Float32.sub r o in
 k=real32 w /\ dx=real32 (add u (P.cx p) w)-real32 u /\
 dz=real32 (add v (P.cz p) w)-real32 v.

Definition bounds g k dx dz :=
 -1/1000<=dx<=cap g*k+1/1000 /\ -south g*k-1/1000<=dz<=1/1000 /\
 999/1000*k-15/10000<=a g*dx-b g*dz.
Lemma project g k x z dx dz :
 0<=k -> -1/1000000<=x-a g<=1/1000000 ->
 -1/1000000<=z+b g<=1/1000000 ->
 -1/1000<=dx-x*k<=1/1000 -> -1/1000<=dz-z*k<=1/1000 ->
 bounds g k dx dz.
Proof.
 intros K X Z0 U V. pose proof (numbers g) as N.
 assert (A:(a g-1/1000000)*k-1/1000<=dx<=cap g*k+1/1000) by nra.
 assert (B:(b g-1/1000000)*k-1/1000<= -dz<=south g*k+1/1000) by nra.
 assert (C:1/1000000<=a g /\ 1/1000000<=b g) by
    (destruct g;unfold a,b;cbn [ax az];lra).
 unfold bounds. split;[nra|]. split;[nra|].
 pose proof (Rmult_le_compat_l (a g) _ _ ltac:(lra) (proj1 A)).
 pose proof (Rmult_le_compat_l (b g) _ _ ltac:(lra) (proj1 B)).
 assert (D:999/1000<=a g*(a g-1/1000000)+b g*(b g-1/1000000)) by tauto.
 pose proof (Rmult_le_compat_r k _ _ K D). nra.
Qed.
Lemma single d g H k x z : survey d -> hit d g H k x z ->
 -5003/100<=H<=5003/100 /\ 0<=k<=5004/100-H /\ bounds g k x z.
Proof.
 intros S (i&t&r&y&s&u&v&w&I&A&B&C&V&W0&F&R0&O&->&->&->&->).
 pose proof (coeff_ok _ _ _ _ S I) as Q.
 destruct (measure _ _ _ _ _ Q A B C) as [K E].
 destruct (radial _ _ F K R0 O) as [U D].
 split;[lra|]. split;[lra|].
 destruct Q as [X Y Z0 T J L M N]. pose proof (numbers g).
 apply (project _ _ (real32 (P.cx (P.make t))) (real32 (P.cz (P.make t))));try lra.
 - apply write;[exact V|exact X|lra|exact U|lra].
 - apply write;[exact W0|exact Z0|lra|exact U|lra].
Qed.

Inductive query d g H : R->R->R->Prop :=
 | one k x z : hit d g H k x z -> query d g H k x z
 | two k x z l u v : hit d g H k x z -> hit d g H l u v ->
     query d g H (k+l) (x+u) (z+v).
Lemma bundle d g H k x z : survey d -> query d g H k x z ->
 -5003/100<=H<=5003/100 /\ 0<=k<=2*(5004/100-H) /\
 -2/1000<=x<=cap g*k+2/1000 /\ -south g*k-2/1000<=z<=2/1000 /\
 999/1000*k-3/1000<=a g*x-b g*z.
Proof.
 intros S Q. destruct Q as [k x z U|k x z l u v U V].
 - pose proof (single _ _ _ _ _ _ S U) as M. unfold bounds in M. lra.
 - pose proof (single _ _ _ _ _ _ S U) as M.
   pose proof (single _ _ _ _ _ _ S V) as N. unfold bounds in M,N.
   rewrite !Rmult_plus_distr_l. lra.
Qed.
(** H is the projected distance just before the first query of this
    group. E charges any backward motion of this projection until the
    next such query. A double hit consumes one query. *)
Inductive trace d g : R->R->R->R->R->R->Prop :=
 | last H k x z : query d g H k x z -> trace d g 1 H 0 k x z
 | then_more n H J E D k x z l u v :
   query d g H k x z -> trace d g n J D l u v ->
   0<=E -> H+a g*x-b g*z-E<=J ->
   trace d g (1+n) H (E+D) (k+l) (x+u) (z+v).

Lemma telescope d g n H D k x z : survey d -> trace d g n H D k x z ->
 -5003/100<=H /\ 0<=k /\
 999/1000*k<=15011/100-H+D+3/1000*n /\
 -2/1000*n<=x<=cap g*k+2/1000*n /\
 -south g*k-2/1000*n<=z<=2/1000*n.
Proof.
 intros S R0. induction R0 as [H k x z Q|n H J E D k x z l u v Q T IH U V].
 - pose proof (bundle _ _ _ _ _ _ S Q). lra.
 - pose proof (bundle _ _ _ _ _ _ S Q).
   rewrite !Rmult_plus_distr_l. lra.
Qed.

(** Even intervening hits from a different group can cost at most
    .003 per query along this normal. Two other groups with at most
    100 queries each cost at most .6 in total. *)
Lemma other d g f H k x z : survey d -> query d f H k x z ->
 -3/1000<=a g*x-b g*z.
Proof.
 intros S Q. pose proof (bundle _ _ _ _ _ _ S Q) as M.
 pose proof (numbers g) as N.
 pose proof (Rmult_le_compat_l (a g) (-2/1000) x ltac:(lra) ltac:(lra)).
 pose proof (Rmult_le_compat_l (b g) z (2/1000) ltac:(lra) ltac:(lra)).
 lra.
Qed.
Definition allowance g := match g with top=>6 | _=>1 end.
Definition amount g := (2005/10+allowance g)/(999/1000).
Definition total d g x z :=
 (x=0 /\ z=0) \/ exists n H D k,
 trace d g n H D k x z /\ n<=100 /\ D<=allowance g.
Lemma total_ok d g x z : survey d -> total d g x z ->
 -1/5<=x<=cap g*amount g+1/5 /\ -south g*amount g-1/5<=z<=1/5.
Proof.
 intros S [[-> ->]|(n&H&D&k&T&N&V)].
 - destruct g;unfold amount,allowance,cap,south;lra.
 - pose proof (telescope _ _ _ _ _ _ _ _ S T).
   assert (K:k<=amount g) by (unfold amount;lra).
   pose proof (numbers g).
   pose proof (Rmult_le_compat_l (cap g) _ _ ltac:(lra) K).
   pose proof (Rmult_le_compat_l (south g) _ _ ltac:(lra) K). lra.
Qed.

Definition accounted d x z := exists x1 z1 x2 z2 x3 z3,
 total d top x1 z1 /\ total d middle x2 z2 /\ total d foot x3 z3 /\
 x=x1+x2+x3 /\ z=z1+z2+z3.
Definition ceiling x z := -1<=x<=224869/1000 /\ -549246/1000<=z<=1.
Lemma combined d x z : survey d -> accounted d x z -> ceiling x z.
Proof.
 intros S (x1&z1&x2&z2&x3&z3&A&B&C&->&->).
 apply (total_ok _ _ _ _ S) in A,B,C.
 unfold cap,amount,allowance,south in A,B,C. unfold ceiling. lra.
Qed.

(** The interval pass only needs to account for the next prefix if
    previous corrections have stayed inside the larger box. No such
    assumption on the final correction is needed. *)
Definition box x z := -1<=x<=252 /\ -595<=z<=1.
Inductive prefixes d : R->R->Prop :=
 | zero : prefixes d 0 0
 | extend u v x z : prefixes d u v -> (box u v -> accounted d x z) -> prefixes d x z.
Lemma bootstrap d x z : survey d -> prefixes d x z -> ceiling x z.
Proof.
 intros S T. induction T as [|u v x z Q IH L].
 - unfold ceiling;lra.
 - apply (combined d _ _ S),L. unfold box. unfold ceiling in IH. lra.
Qed.

(** The same trajectory must supply both the movement and the correction.
    For the smaller deficits the external wall census excludes the last
    pair. Express that fact separately from the universal ceiling. *)
Definition without_foot d x := exists x1 z1 x2 z2,
 total d top x1 z1 /\ total d middle x2 z2 /\ x=x1+x2.
Lemma pair_limit d x : survey d -> without_foot d x -> x<=203490/1000.
Proof.
 intros S (x1&z1&x2&z2&A&B&->).
 apply (total_ok _ _ _ _ S) in A,B.
 unfold cap,amount,allowance in A,B. lra.
Qed.

(** baseX includes the initial position and all ordinary movement with
    rounding. Outside the middle interval the calculator only allows
    nonpositive net X. The weaker original deficit alone suffices. *)
Definition conclusion d := survey d /\
 (forall g f H k x z, query d f H k x z -> -3/1000<=a g*x-b g*z) /\
 (forall x z, prefixes d x z -> ceiling x z) /\
 (forall x, without_foot d x -> x<=203490/1000) /\
 (forall baseX outside x z,
    452653/1000<=1489-baseX -> outside<=0 -> prefixes d x z ->
    baseX+outside+x<=1489-227784/1000) /\
 (forall baseX outside x z,
    452653/1000<=1489-baseX -> outside<=0 -> prefixes d x z ->
    (931851/1000<=1489-baseX \/ without_foot d x) ->
    baseX+outside+x<=1489-249163/1000).
Lemma conclude d : survey d -> conclusion d.
Proof.
 intro S. split;[exact S|]. split;[intros; eapply other;eassumption|].
 split;[intros;apply (bootstrap _ _ _ S);assumption|].
 split;[intros;apply (pair_limit _ _ S);assumption|].
 split.
 - intros B E x z L U T. pose proof (bootstrap _ _ _ S T) as V. unfold ceiling in V. lra.
 - intros B E x z L U T [K|K].
   + pose proof (bootstrap _ _ _ S T) as V. unfold ceiling in V. lra.
   + pose proof (pair_limit _ _ S K). lra.
Qed.
Definition boundary := Late1541.boundary /\ W.both /\
 conclusion InsideRail.jp /\ conclusion InsideRail.us.
Theorem checked : boundary.
Proof.
 destruct surveys as [J U].
 exact (conj Late1541.checked (conj W.both_checked (conj (conclude _ J) (conclude _ U)))).
Qed.
End LatePush.
Theorem late_push_checked : LatePush.boundary.
Proof. exact LatePush.checked. Qed.
