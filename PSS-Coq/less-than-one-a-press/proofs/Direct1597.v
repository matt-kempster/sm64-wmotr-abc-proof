(** Direct 1597 departures. Does the timer have enough time AND
    clearance to switch to freefall on the way to the 1541 patch?
    The supplied launch cells come from the calculator. The ordinary
    suffix may start anywhere, at any yaw before the proposed switch. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 EarlyGround Brake868 Plane32 MeshCasts FloorWindow StaticGap Headroom T11Floor
 Outer975 T11Ground T11Facing AirSteering Return1191 Flight1191
 Landing1494 BounceClock PinLastWall PinLate PinFeed Flight1591 RorySteering.
Import ListNotations PSSMesh.
Module Direct1597.
Module P := Plane32.
Module E := EarlyGround.
Module C := MeshCasts.
Module D := StaticGap.
Module H := Headroom.
Module F := PinFeed.
Module R0 := PinLastWall.
Module S := RorySteering.
Module T := T11Facing.
Local Open Scope Z_scope.

Definition cells := [(5262,4995);(5256,4995);(5279,5001);
                     (5273,5001);(5267,5002);(5260,5003)].
Definition release x z := H.height Flight1591.crest x z.
Definition check h lo hi :=
 match P.fixed35 h with
 | Some a => (lo*P.scale <=? a) && (a <=? hi*P.scale)
 | None=>false end.
Definition terrain d :=
 D.is_face D.upward d 908 Flight1591.crest /\
 D.is_face D.upward d 537 R0.start_floor /\
 D.is_face D.upward d 858 R0.end_floor.
Lemma meshes : terrain E.jp /\ terrain E.us.
Proof.
 unfold terrain,D.is_face.
 split; (split;[|split]); (split;[lia|split;vm_compute;reflexivity]).
Qed.
Lemma six : forallb (fun p=>check (release (fst p) (snd p)) (-212) (-210)) cells=true.
Proof. vm_compute. reflexivity. Qed.

(** The terminal velocity is reached on movement 20. Count distance in
    fourths of one unit. Verify the complete short prefix, then use
    the affine expression for every subsequent quarter. *)
Definition speed k := if k <? 76 then 4*(k/4) else 75.
Definition dist k := if k <? 76 then
 8*(k/4)*(k/4-1)+4*(k/4)*(k mod 4) else 2736+75*(k-76).
Definition dy k := single_int (-speed k).
Definition row k :=
 (dist (k+1) =? dist k + speed k) &&
 (0 <=? speed k) && (speed k <=? 75) &&
 Int.eq (Float32.to_bits (Flight1591.gravity (dy k))) (Float32.to_bits (dy (k+4))).

Lemma prefix : forallb (fun i=>row (Z.of_nat i)) (seq 0 76)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bits a b : Int.eq (Float32.to_bits a) (Float32.to_bits b)=true -> a=b.
Proof.
 intro J. apply Int.same_if_eq in J.
 rewrite <- (Float32.of_to_bits a), <- (Float32.of_to_bits b),J. reflexivity.
Qed.
Lemma law k : 0<=k ->
 dist (k+1)=dist k+speed k /\ 0<=speed k<=75 /\
 Flight1591.gravity (dy k)=dy (k+4).
Proof.
 intros L. destruct (Z_lt_ge_dec k 76) as [A|A].
 - pose proof prefix as Q. rewrite forallb_forall in Q.
   specialize (Q (Z.to_nat k) ltac:(apply in_seq;lia)).
   rewrite Z2Nat.id in Q by lia. unfold row in Q.
   apply andb_true_iff in Q as [Q V].
   apply andb_true_iff in Q as [Q K].
   apply andb_true_iff in Q as [I J].
   split;[apply Z.eqb_eq;exact I|]. split;[split;apply Z.leb_le;assumption|].
   exact (bits _ _ V).
 - unfold dy,dist,speed.
   assert (U:(k <? 76)=false) by (apply Z.ltb_ge;lia).
   assert (V:(k+1 <? 76)=false) by (apply Z.ltb_ge;lia).
   assert (W:(k+4 <? 76)=false) by (apply Z.ltb_ge;lia).
   rewrite U,V,W. split;[lia|]. split;[lia|apply bits;vm_compute;reflexivity].
Qed.

Local Open Scope R_scope.
Definition band s := -220<=real32 s<= -205.
Lemma starts x z : In (x,z) cells -> band (release x z).
Proof.
 intro K. pose proof six as A. rewrite forallb_forall in A.
 specialize (A _ K). change (check (release x z) (-212) (-210)=true) in A.
 unfold check in A. destruct (P.fixed35 (release x z)) as [i|] eqn:I;[|discriminate].
 rewrite andb_true_iff,!Z.leb_le in A. destruct A as [L U].
 apply IZR_le in L,U. unfold P.scale in L,U. rewrite !mult_IZR in L,U.
 destruct (P.fixed_value _ _ I) as [_ R]. unfold P.den in R. unfold band. lra.
Qed.

Definition part k :=
 let v:=Float32.div (dy k) (single_int 4) in
 finite32 v /\ real32 v= -IZR (speed k)/4.
Lemma division k : (0<=k)%Z -> part k.
Proof.
 intros L.
 assert (K: forall n, (0<=n<=75)%Z ->
  P.fixed35 (Float32.div (single_int (-n)) (single_int 4))=Some (-n*8589934592)%Z).
 { intros n N.
   assert (X:forallb (fun j=>let m:=Z.of_nat j in
      match P.fixed35 (Float32.div (single_int (-m)) (single_int 4)) with
      | Some a => (a =? -m*8589934592)%Z | None=>false end) (seq 0 76)=true)
       by (vm_compute;reflexivity).
   rewrite forallb_forall in X. specialize (X (Z.to_nat n) ltac:(apply in_seq;lia)).
   rewrite Z2Nat.id in X by lia. cbn zeta in X.
   destruct (P.fixed35 (Float32.div (single_int (-n)) (single_int 4))) as [a|] eqn:J;
     [apply Z.eqb_eq in X;rewrite X;reflexivity|discriminate]. }
 destruct (P.fixed_value _ _ (K (speed k) (proj1 (proj2 (law k L))))) as [I J].
 unfold part,dy. split;[exact I|]. rewrite J,mult_IZR,opp_IZR. unfold P.den. lra.
Qed.

Inductive ordinary (s:float32) : Z -> float32 -> Prop :=
 | begin : ordinary s 0 s
 | next k y : ordinary s k y -> finite32 y -> -8100<=real32 y<=8100 ->
   ordinary s (k+1) (Flight1191.air y (dy k)).
Lemma height s k y : ordinary s k y ->
 (0<=k)%Z /\
 -IZR k/2048<=real32 y-real32 s+IZR (dist k)/4<=IZR k/2048.
Proof.
 intro O. induction O as [|k y W [N Q] B Y].
 - change (IZR (dist 0)) with 0. split;[lia|lra].
 - destruct (law k N) as [D [[L U] _]].
   apply IZR_le in L,U. destruct (division k N) as [I J].
   destruct (T11Ground.plus13 _ _ B I ltac:(lra)) as [_ [_ A]].
   unfold Flight1191.air. rewrite D,!plus_IZR. split;[lia|lra].
Qed.
(** Bounds from the actual direction tables, independent of the
    controller path before the switch. Even a different permitted
    direction and sideways velocity on every quarter is allowed. *)
Definition piece t x z p q :=
 exists v a b, F.speed t v a b /\ real32 v<=307 /\
 PinLate.valid x /\ PinLate.valid z /\
 p=Flight1191.air x a /\ q=Flight1191.air z b.
Lemma quarter t x z p q : F.data t -> piece t x z p q ->
 F.segment t x z p q /\ real32 x-6355/100<=real32 p.
Proof.
 intros D (v&dx&dz&V&M&X&Z0&J&K).
 split;[exists v,dx,dz;tauto|].
 destruct V as (y&a&c&b&e&s&Y&A&B&U&L&S0&N&I&_).
 destruct X as [G R]. subst p dx.
 destruct (F.angles _ _ _ _ D Y A) as [Fa [_ [W _]]].
 destruct ((proj2 D) _ _ _ B) as [Fb [T0 _]].
 destruct (F.part _ _ _ _ _ _ U L Fa W ltac:(lra) ltac:(lra) S0 N Fb T0) as [O E0].
 destruct (Flight1191.air_ok _ _ G R O ltac:(lra)) as [_ Q]. lra.
Qed.
Inductive run t (x z:float32) : Z -> float32 -> float32 -> Prop :=
 | still : run t x z 0 x z
 | advance n a b p q : run t x z n a b -> piece t a b p q ->
   run t x z (n+1) p q.
Lemma travel t x z n p q : F.data t -> run t x z n p q ->
 F.flight t x z n p q /\ real32 x-6355/100*IZR n<=real32 p.
Proof.
 intros D0 R. induction R as [|n a b p q K [L M] O].
 - split;[constructor|lra].
 - destruct (quarter _ _ _ _ _ D0 O) as [U V].
   split;[econstructor;eassumption|rewrite plus_IZR;lra].
Qed.

(** The two triangles meet along a diagonal across the whole road. *)
Definition road u := u=R0.start_floor \/ u=R0.end_floor.
Definition site x z := 1489<=real32 x<=22746/10 /\ -2788<=real32 z<= -1937.
Definition inside x z u :=
 road u /\ PSSWindow.passes (T11Floor.index x) (T11Floor.index z) u.
Lemma cover x z : site x z -> exists u, inside x z u.
Proof.
 intros [A B]. pose proof (Outer975.trunc x). pose proof (Outer975.trunc z).
 assert (I:(1488<=T11Floor.index x<2276 /\ -2789<=T11Floor.index z<= -1936)%Z)
   by (repeat split;first [apply le_IZR|apply lt_IZR];lra).
 assert (J:PSSWindow.passes (T11Floor.index x) (T11Floor.index z) R0.start_floor \/
           PSSWindow.passes (T11Floor.index x) (T11Floor.index z) R0.end_floor)
   by (unfold PSSWindow.passes,R0.start_floor,R0.end_floor,PSSWindow.det;cbn beta iota zeta;lia).
 destruct J as [L|L]; [exists R0.start_floor|exists R0.end_floor];unfold inside,road;tauto.
Qed.
Definition level x z u := H.height u (T11Floor.index x) (T11Floor.index z).
Lemma slope u x b z : road u -> E.projected u x b z ->
 1333*(b+1812)=133*(z+1477).
Proof.
 intros U (i&j&k&A&B&L&K&X&Y&Z0).
 destruct (PinLate.plane u i j k K) as [_ R].
 change (Brake868.value Brake868.y u i j k=b) in Y.
 change (Brake868.value Brake868.z u i j k=z) in Z0. rewrite Y,Z0 in R.
 assert (J:Brake868.value PinLate.grade u i j k=0).
 { destruct U as [->| ->];change (i*0+j*0+k*0=0);ring. }
 lra.
Qed.
Lemma level_ok d x z u : terrain d -> P.all_faces d -> site x z -> inside x z u ->
 finite32 (level x z u) /\
 -300<=F.grade_at (real32 (level x z u)) (real32 z)<=300.
Proof.
 intros [_ [A B]] T0 [X Z0] [U V].
 assert (J:exists i,D.is_face D.upward d i u).
 { destruct U as [->| ->];[exists 537%Z|exists 858%Z];assumption. }
 destruct J as [i [I [M Q]]].
 unfold D.upward in Q. rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in Q.
 destruct (C.projected _ _ _ (or_introl (conj (proj1 Q) V))) as [b R].
 pose proof (slope _ _ _ _ U R).
 destruct (T0 _ _ I M (proj2 Q)) as [_ O].
 pose proof (Outer975.trunc x). pose proof (Outer975.trunc z).
 destruct (O (T11Floor.index x) b (T11Floor.index z) ltac:(split;apply le_IZR;lra) ltac:(split;apply le_IZR;lra) R)
   as [F0 G].
 unfold level,H.height,F.grade_at. split;[assumption|lra].
Qed.

(** Even the last pre-contact position has to be over this road.
    At 132 completed quarters Mario is already below it. *)
Lemma latest d t s k y x z p q u :
 terrain d -> P.all_faces d -> F.data t -> band s -> ordinary s k y ->
 F.segment t x z p q -> F.patch p q -> inside x z u ->
 real32 (level x z u)<=real32 y -> (k<132)%Z.
Proof.
 intros I J D0 Y O M [X Z0] U A.
 destruct (F.movement _ _ _ _ _ D0 M) as [G [R _]].
 assert (B:site x z) by (unfold site;lra).
 destruct (level_ok _ _ _ _ I J B U) as [_ V]. unfold F.grade_at in V.
 destruct (height _ _ _ O) as [_ K]. unfold band in Y.
 destruct (Z_lt_ge_dec k 132) as [L|L];[assumption|].
 assert (N:132<=IZR k) by (apply IZR_le;lia).
 assert (E0:(k <? 76)%Z=false) by (apply Z.ltb_ge;lia).
 unfold dist in K. rewrite E0,plus_IZR,mult_IZR,minus_IZR in K. lra.
Qed.
Lemma poll_height s n y : band s -> (30<=n<=32)%Z ->
 ordinary s (4*n) y -> -1880<=real32 y<= -1713.
Proof.
 intros Y [A B] O. destruct (height _ _ _ O) as [_ K]. unfold band in Y.
 assert (E0:(4*n <? 76)%Z=false) by (apply Z.ltb_ge;lia).
 unfold dist in K. rewrite E0 in K. repeat rewrite plus_IZR in K.
 repeat rewrite mult_IZR in K. rewrite minus_IZR in K. repeat rewrite mult_IZR in K.
 apply IZR_le in A,B. lra.
Qed.
Local Transparent Float32.cmp Float32.compare.
Definition safe y f :=
 H.accepts_floor y f /\
 Float32.cmp Cgt (Float32.sub y f) (single_int 500)=false.
Lemma low_gap y f : finite32 y -> finite32 f ->
 -1880<=real32 y<= -1713 -> -1946<=real32 f<= -1856 -> safe y f.
Proof.
 intros Y F0 B R.
 pose proof (Outer975.trunc y) as T0.
 assert (I:(-16384<=T11Floor.index y<=16384)%Z) by (split; apply le_IZR;lra).
 destruct (H.large_exact _ I) as [L M].
 destruct (exact_int 78 ltac:(lia)) as [G W]. pose proof (neg_value (single_int 78)).
 destruct (exact_int 0 ltac:(lia)) as [A U].
 destruct (H.large_exact 500 ltac:(lia)) as [C0 V].
 destruct (P.plus15 _ _ F0 (neg_finite _ W) ltac:(lra)) as [D0 N].
 destruct (Return1191.minus18 _ _ M D0 ltac:(lra)) as [J O].
 destruct (Return1191.minus18 _ _ Y F0 ltac:(lra)) as [K Q].
 unfold safe,H.accepts_floor,Float32.cmp,Float32.compare.
 split;rewrite Bcompare_correct by assumption.
 - rewrite Rcompare_Gt by (fold real32;lra). reflexivity.
 - rewrite Rcompare_Lt by (fold real32;lra). reflexivity.
Qed.

(** n movements before the switch, r remaining quarters before the
    last quarter. No assumption about where the switch takes place.
    Prove coverage at the last pre-contact step and at the switch.
    At the former point ordinary flight must still be above the road. *)
Definition limit t s := forall n timer r x y z a b c p q,
 BounceClock.segment n timer 0 ->
 (30 < (timer+1) mod 65536)%Z ->
 ordinary s (4*n) y -> finite32 y ->
 ordinary s (4*n+r) b ->
 run t x z r a c -> piece t a c p q -> F.patch p q ->
 (exists u,inside a c u) /\
 ((forall u,inside a c u -> real32 (level a c u)<=real32 b) ->
   (30<=n<=32 /\ r+1<=12)%Z /\
   (exists v,inside x z v) /\
   (forall v,inside x z v -> safe y (level x z v))).
Lemma limit_ok d t s : terrain d -> P.all_faces d -> F.data t -> band s -> limit t s.
Proof.
 intros I J D0 U n timer r x y z a b c p q C0 A V Y W R Last K.
 destruct (quarter _ _ _ _ _ D0 Last) as [O LastBound].
 destruct (BounceClock.count _ _ _ C0) as [N [M _]].
 assert (L:(30<=n)%Z).
 { destruct (Z_lt_ge_dec n 30) as [B|B];[|lia].
   rewrite Z.mod_small in M by lia. subst timer. rewrite Z.mod_small in A by lia. lia. }
 assert (Z1:site a c).
 { destruct (F.movement _ _ _ _ _ D0 O) as [G [T0 _]]. unfold F.patch in K.
   unfold site. lra. }
 pose proof (cover _ _ Z1) as Q. split;[assumption|]. intro Above.
 destruct Q as [u B].
 pose proof (latest _ _ _ _ _ _ _ _ _ _ I J D0 U W O K B (Above u B)) as Before.
 destruct (travel _ _ _ _ _ _ D0 R) as [G X].
 destruct (F.travel _ _ _ _ _ _ D0 G) as [G0 [P0 [H0 _]]].
 assert (N0:(0<=r)%Z) by (apply le_IZR;lra).
 assert (N1:(30<=n<=32)%Z) by lia.
 split;[lia|].
 assert (D1:IZR r<=11) by (apply IZR_le;lia).
 destruct (F.movement _ _ _ _ _ D0 O) as [P1 [Z2 _]].
 assert (X0:site x z) by (unfold site;unfold F.patch in K;lra).
 split;[apply cover;assumption|].
 intros v B0. destruct (level_ok _ _ _ _ I J X0 B0) as [T0 T1].
 apply low_gap;[exact Y|exact T0|exact (poll_height _ _ _ U N1 V)|].
 unfold site in X0. unfold F.grade_at in T1. lra.
Qed.

Definition result t := (forall s,band s -> limit t s) /\
 (forall x z,In (x,z) cells -> limit t (release x z)).
Lemma result_ok d t : terrain d -> P.all_faces d -> F.data t -> result t.
Proof.
 intros I J G. split; [intros s U;exact (limit_ok _ _ _ I J G U)|].
 intros x z B. exact (limit_ok _ _ _ I J G (starts _ _ B)).
Qed.
Definition boundary := BounceClock.boundary /\ F.boundary /\ C.boundary /\
 H.code /\ terrain E.jp /\ terrain E.us /\
 (forall k,(0<=k)%Z -> Flight1591.gravity (dy k)=dy (k+4)) /\
 result T.jp /\ result T.us.
Theorem checked : boundary.
Proof.
 destruct meshes as [I J]. destruct P.checked as [U V].
 destruct S.checked as [[A _] [B _]]. destruct F.band as [K L].
 split;[exact BounceClock.checked|]. split;[exact F.checked|].
 split;[exact C.checked|]. split;[exact H.code_ok|].
 split;[exact I|]. split;[exact J|].
 split;[intros k Q;exact (proj2 (proj2 (law k Q)))|].
 split;[exact (result_ok _ _ I U (conj K A))|exact (result_ok _ _ J V (conj L B))].
Qed.
End Direct1597.
Theorem direct1597_checked : Direct1597.boundary.
Proof. exact Direct1597.checked. Qed.
