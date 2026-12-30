(** Delaying the 1541 landing. The horizontal inverse and the initial
    descent bound are external. Here we check the vertical time, clock
    phase and required absence of support at a late steering poll. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Floor Flight1191 Return1191 EarlyGround Brake868 SkipGround
 FloorWindow MeshCasts Outer975 Plane32 StaticGap Headroom BounceClock
 PinFeed Direct1597 BounceLift.
Import ListNotations.
Module Late1541.
Module L := BounceLift.
Module D := StaticGap.
Module G := SkipGround.
Module E := EarlyGround.
Module B := Brake868.
Module P := Plane32.
Module H := Headroom.
Local Open Scope Z_scope.

(** An upward face that overlaps the rectangle is either too high
    for the floor query or no higher than the death plane. *)
Definition apart t :=
 (B.high B.px t <? 2276) || (3501 <? B.low B.px t) ||
 (B.high B.z t <? -2809) || (-969 <? B.low B.z t) ||
 (B.high B.y t <=? -8191) || (-1421 <=? B.low B.y t).
Definition survey d := forallb (fun p=>match p with
 | Some t=>apart t | _=>false end) (D.group D.upward (D.whole d))=true.
Lemma surveys : survey E.jp /\ survey E.us.
Proof. split;vm_compute;reflexivity. Qed.

(** Lower envelope for post-bounce velocity, before allowing for
    individual arithmetic errors. The last movement can stop early. *)
Definition lo (k:nat) := Z.max (-75) (19-4*Z.of_nat (k/4)).
Fixpoint sum (k:nat) := match k with
 | O=>0 | S i=>sum i+lo i end.
Lemma sums : forall k, (k<=136)%nat -> -5592<=sum k.
Proof.
 assert (C:forallb (fun k=> -5592<=?sum k) (seq 0 137)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in C. intros k K. apply Z.leb_le. apply C. apply in_seq;lia.
Qed.

Local Open Scope R_scope.
Definition patch x y z := 2277<=real32 x<=3500 /\
 -7600<=real32 y<= -1510 /\ -2808<=real32 z<= -970.
Definition surface d x z h := exists i t,
 D.is_face D.upward d i t /\ PSSWindow.passes (T11Floor.index x) (T11Floor.index z) t /\
 h=H.height t (T11Floor.index x) (T11Floor.index z).
Definition far d := forall x y z h, patch x y z -> finite32 y -> surface d x z h -> H.accepts_floor y h ->
 real32 h < -8190 /\ Float32.cmp Cgt (Float32.sub y h) (single_int 500)=true.
Lemma far_ok d : survey d -> P.all_faces d -> far d.
Proof.
 intros M F x y z h [X [Y Z0]] U (i&t&A&V&->) Acc.
 pose proof (Outer975.trunc x). pose proof (Outer975.trunc z).
 unfold survey in M. rewrite forallb_forall in M. specialize (M _ (D.member _ _ _ _ A)).
 change (apart t=true) in M. unfold apart in M.
 rewrite !orb_true_iff,!Z.ltb_lt,!Z.leb_le in M.
 destruct A as [I [J W]]. unfold D.upward in W.
 rewrite andb_true_iff,Z.ltb_lt,negb_true_iff in W.
 destruct (MeshCasts.projected _ _ _ (or_introl (conj (proj1 W) V))) as [q Q].
 destruct (G.project _ _ _ _ Q) as [A [C [K _]]]. unfold G.spans in A,C,K.

 destruct (F _ _ I J (proj2 W)) as [Fit Check].
 destruct (P.fit _ _ Fit _ _ _ Q) as [T _].
 destruct (Check (T11Floor.index x) q (T11Floor.index z) ltac:(split;apply le_IZR;lra) ltac:(split;apply le_IZR;lra) Q)
  as [B0 N]. fold (H.height t (T11Floor.index x) (T11Floor.index z)) in B0,N.
 pose proof (H.rise_ok y _ ltac:(lra) B0 ltac:(lra) Acc) as W0.
 assert (R:q<= -8191).
 { destruct M as [[[[[M|M]|M]|M]|M]|M];[apply IZR_lt in M|apply IZR_lt in M|
     apply IZR_lt in M|apply IZR_lt in M|apply IZR_le in M|apply IZR_le in M];lra. }
 destruct (Return1191.minus18 _ _ U B0 ltac:(lra)) as [V1 V2].
 destruct (exact_int 500 ltac:(lia)) as [V3 V4].
 split;[lra|exact (H.gt _ _ V1 V4 ltac:(lra))].
Qed.

(** A first rebound on update two or three after a downward start. *)
Definition incoming age v := (age=2%nat \/ age=3%nat) /\
 L.range v /\ real32 v<= -30.
Definition high v := L.range v /\ 19<=real32 v<=38.
Lemma launch age v : incoming age v -> high (L.rebound age v).
Proof.
 intros [A [V X]]. destruct (exact_int (-30) ltac:(lia)) as [M F].
 assert (B0:L.range (single_int (-30))) by (split;[exact F|lra]).
 pose proof (L.antitone age _ _ V B0 ltac:(lra)) as N.
 assert (Y:19<=real32 (L.rebound age (single_int (-30)))).
 { destruct A as [->| ->].
   - assert (J:L.rebound 2 (single_int (-30))=single_int 19)
      by (apply Direct1597.bits;vm_compute;reflexivity).
     rewrite J,(proj1 (exact_int 19 ltac:(lia))). lra.
   - assert (J:L.rebound 3 (single_int (-30))=single_int 21)
      by (apply Direct1597.bits;vm_compute;reflexivity).
     rewrite J,(proj1 (exact_int 21 ltac:(lia))). lra. }
 pose proof (proj1 (L.order age _ _ V V (Rle_refl _))) as K.
 destruct (L.half _ K) as [T I]. fold (L.rebound age v) in T,I.
 destruct K as [_ R]. pose proof (T11Ground.round8 (-real32 (L.drop age v)/2) ltac:(lra)).
 unfold high,L.range. split;[split;[exact T|lra]|lra].
Qed.
Lemma drift v n : high v ->
 L.range (L.drop n v) /\
 19-4*IZR (Z.of_nat n)-IZR (Z.of_nat n)/65536<=real32 (L.drop n v) /\
 (real32 (L.drop n v)= -75 \/ real32 (L.drop n v)<=38-399/100*IZR (Z.of_nat n)).
Proof.
 intros [R M]. induction n as [|n [I [U W]]].
 - change (L.range v /\ 19-4*0-0/65536<=real32 v /\ (real32 v= -75 \/ real32 v<=38-399/100*0)).
   split;[exact R|]. split;[lra|right;lra].
 - destruct (L.tick_real _ I) as [J Q]. cbn [L.drop]. split;[exact J|].
   destruct I as [_ F]. rewrite Q,Nat2Z.inj_succ,succ_IZR.
   pose proof (T11Ground.round8 (real32 (L.drop n v)-4) ltac:(lra)) as T.
   unfold Rmax. destruct (Rle_dec _ _);destruct W; intuition lra.
Qed.
Lemma terminal v n : high v -> (29<=n)%nat -> real32 (L.drop n v)= -75.
Proof.
 intros A K. destruct (drift _ n A) as [[_ M] [_ W]].
 assert (U:29<=IZR (Z.of_nat n)) by (apply IZR_le;lia).
 destruct W;lra.
Qed.

(** The post-bounce arc counts accepted quarters before the contact snap.
    The ordinary airborne code updates vertical speed after each four. *)
Inductive arc (b v:float32) : nat -> float32 -> Prop :=
 | start : arc b v O b
 | next k y : arc b v k y -> finite32 y -> -8192<=real32 y<=8192 ->
   arc b v (S k) (Flight1191.air y (L.drop (k/4) v)).
Lemma short b v k y : high v -> arc b v k y -> (k<=136)%nat ->
 real32 b+IZR (sum k)/4-IZR (Z.of_nat k)*21/1000<=real32 y.
Proof.
 intros A R. induction R as [|k y W IH F Y].
 - intro. change (real32 b+0/4-0*21/1000<=real32 b). lra.
 - intro K. specialize (IH ltac:(lia)).
   destruct (drift _ (k/4)%nat A) as [[P M] [N _]].
   destruct (Flight1191.air_ok _ _ F Y P ltac:(lra)) as [_ U].
   assert (T:IZR (Z.of_nat (k/4))<=34).
   { apply IZR_le. change (Z.of_nat (k/4)<=Z.of_nat 34)%Z. apply Nat2Z.inj_le. apply Nat.lt_succ_r. apply Nat.div_lt_upper_bound;lia. }
   assert (Q:IZR (lo k)-34/65536<=real32 (L.drop (k/4) v)).
   { unfold lo.
     destruct (Z.max_spec (-75) (19-4*Z.of_nat (k/4))) as [[_ G]|[_ G]]; rewrite G;
       try rewrite minus_IZR,mult_IZR; lra. }
   change (sum (S k)) with (sum k+lo k)%Z.
   rewrite plus_IZR,Nat2Z.inj_succ,succ_IZR. lra.
Qed.
Lemma limit b v k y : high v -> arc b v k y -> (116<=k)%nat ->
 real32 y<=8226-18*(IZR (Z.of_nat k)-116).
Proof.
 intros A R. induction R as [|k y W IH F Y].
 - lia.
 - intro K. destruct (drift _ (k/4)%nat A) as [[P M] _].
   destruct (Flight1191.air_ok _ _ F Y P ltac:(lra)) as [_ U].
   destruct (Nat.eq_dec k 115) as [->|J].
   + change (real32 (Flight1191.air y (L.drop (115/4) v))<=8226-18*(116-116)). lra.
   + specialize (IH ltac:(lia)). pose proof (terminal v (k/4)%nat A ltac:(apply Nat.div_le_lower_bound;lia)).
     rewrite Nat2Z.inj_succ,succ_IZR. lra.
Qed.
Definition contact age v b n q y :=
 incoming age v /\ -532<=real32 b /\
 (0<=n /\ 1<=q<=4)%Z /\
 arc b (L.rebound age v) (Z.to_nat (4*n+q)) y /\
 -2024<=real32 y<= -1939.
Lemma clock age v b n q y : contact age v b n q y ->
 (34<=n<256)%Z /\
 (37<=Z.of_nat age+n+1)%Z /\
 (forall m, (n-4<=Z.of_nat m)%Z -> real32 (L.drop m (L.rebound age v))= -75).
Proof.
 intros [I [B0 [N [R Y]]]]. pose proof (launch _ _ I) as A.
 set (k:=Z.to_nat (4*n+q)) in *.
 assert (U:(137<=k)%nat).
 { destruct (le_lt_dec 137 k);[assumption|].
   pose proof (short _ _ _ _ A R ltac:(lia)).
   pose proof (IZR_le _ _ (sums k ltac:(lia))).
   assert (J:IZR (Z.of_nat k)<=136) by (apply IZR_le;lia). exfalso;lra. }
 pose proof (limit _ _ _ _ A R ltac:(lia)).
 assert (K:(Z.of_nat k<1024)%Z) by (apply lt_IZR;lra).
 destruct I as [Age _]. unfold k in *. split;[lia|]. split;[lia|].
 intros m M. exact (terminal _ m A ltac:(lia)).
Qed.

(** The fifth-to-last poll increments the clock before the comparison.
    Its position comes from the separate horizontal inverse. *)
Definition cutoff d := forall age v b n q y x h z f t,
 contact age v b n q y -> patch x h z -> finite32 h ->
 surface d x z f -> H.accepts_floor h f ->
 BounceClock.segment (Z.of_nat age+n-4) t 1 ->
 (30 < (t+1) mod 65536)%Z /\
 Float32.cmp Cgt (Float32.sub h f) (single_int 500)=true.
Lemma cutoff_ok d : far d -> cutoff d.
Proof.
 intros F age v b n q y x h z f t C P0 M S0 Q T.
 destruct (clock _ _ _ _ _ _ C) as [N [K _]].
 destruct (BounceClock.count _ _ _ T) as [_ [V _]].
 destruct C as [[A _] _].
 rewrite Z.mod_small in V by lia. rewrite V, Z.mod_small by lia.
 split;[lia|exact (proj2 (F _ _ _ _ P0 M S0 Q))].
Qed.
Definition boundary := BounceClock.boundary /\ H.boundary /\ L.boundary /\
 (forall a v b n q y, contact a v b n q y -> (34<=n<256)%Z /\
 (37<=Z.of_nat a+n+1)%Z /\
 (forall m, (n-4<=Z.of_nat m)%Z -> real32 (L.drop m (L.rebound a v))= -75)) /\
 far E.jp /\ far E.us /\ cutoff E.jp /\ cutoff E.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct surveys as [A B0].
 pose proof (far_ok _ A J) as X. pose proof (far_ok _ B0 U) as Y.
 exact (conj BounceClock.checked (conj H.checked (conj L.checked
  (conj clock (conj X (conj Y (conj (cutoff_ok _ X) (cutoff_ok _ Y)))))))).
Qed.
End Late1541.
Theorem late1541_checked : Late1541.boundary.
Proof. exact Late1541.checked. Qed.
