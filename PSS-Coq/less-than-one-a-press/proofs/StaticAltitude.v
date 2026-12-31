(** Limits on static floor returns, including the eight lower rails.
    The upper bound uses only horizontal tests and applies independently
    of action, entry speed, floor priority, and the caller's query Y.
    The smaller sets below also use the game's vertical acceptance test.
    Airborne feet and heights supplied by objects are separate questions. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 Height868 FrontData ChargeLimit FloorWindow SkipGround StaticGap Plane32
 Headroom RoadPoll ClimbRoute.
Import ListNotations PSSMesh.
Module StaticAltitude.
Module B := Brake868.
Module D := StaticGap.
Module P := Plane32.
Module H := Headroom.
Local Open Scope Z_scope.

Definition roof t :=
 let p := P.make t in
 FrontData.same (P.cx p) (single_int 0) &&
 FrontData.same (P.cz p) (single_int 0) &&
 FrontData.same (P.cy p) (single_int 1) &&
 FrontData.same (P.origin p) (single_int (-7035)).
Definition check d n :=
 let i := Z.of_nat n in
 match B.decode d i with
 | None => false
 | Some t => negb (D.upward t) || (B.high B.y t <=? 6144) ||
    (((i =? 5) || (i =? 6)) && roof t)
 end.
Definition ids d bound :=
 flat_map (fun n =>
   let i := Z.of_nat n in
   match B.decode d i with
   | Some t => if D.upward t && (-3941 <=? B.high B.y t) && (B.low B.y t <=? bound)
     then [683+i] else []
   | None => []
   end) (seq 0 1126).
Definition first := [1389;1404;1405;1406;1408;1409;1411;1412;1420].
Definition ordinary := [981;982;1131;1133;1389;1404;1405;1406;1407;1408;
 1409;1411;1412;1416;1420].
Definition ledge := [977;981;982;983;984;985;1125;1131;1132;1133;
 1389;1404;1405;1406;1407;1408;1409;1411;1412;1413;1414;1415;1416;
 1418;1419;1420;1421;1422;1425;1426;1427].
Definition inventory d :=
 forallb (check d) (seq 0 1126)=true /\
 ids d (-3940)=first /\ ids d (-3862)=ordinary /\ ids d (-3702)=ledge.
Lemma maps : inventory EarlyGround.jp /\ inventory EarlyGround.us.
Proof.
 split;unfold inventory.
 all:split;[vm_compute;reflexivity|].
 all:split;[vm_compute;reflexivity|].
 all:split;vm_compute;reflexivity.
Qed.
Lemma inside d t i bound : D.is_face D.upward d i t ->
 -3941 <= B.high B.y t -> B.low B.y t <= bound ->
 In (683+i) (ids d bound).
Proof.
 intros [I [C U]] Y X. apply in_flat_map. exists (Z.to_nat i).
 split;[apply in_seq;lia|]. cbv beta zeta. rewrite Z2Nat.id by lia.
 change (B.decode d i=Some t) in C. apply Z.leb_le in Y,X.
 rewrite C,U,Y,X. simpl;auto.
Qed.

Local Open Scope R_scope.
Local Transparent Float32.of_bits.
Lemma flat x z :
 finite32 x -> finite32 z ->
 Float32.div (Float32.neg (Float32.add
   (Float32.add (Float32.mul x (single_int 0)) (Float32.mul (single_int 0) z))
     (single_int (-7035)))) (single_int 1)=single_int 7035.
Proof.
 destruct x as [s| | |s m e A],z as [p| | |p n h C];try discriminate;
 destruct s,p;intros;apply ChargeLimit.bits_eq;vm_compute;reflexivity.
Qed.
Lemma roof_ok t x z : roof t=true ->
 (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 real32 (H.height t x z)=7035.
Proof.
 unfold roof. rewrite !andb_true_iff. intros [[[A C] M] N] X Z0.
 unfold H.height,P.at_height,Height868.height.
 rewrite (ChargeLimit.bits_eq _ _ A),(ChargeLimit.bits_eq _ _ C),
   (ChargeLimit.bits_eq _ _ M),(ChargeLimit.bits_eq _ _ N).
 rewrite (flat _ _ (proj2 (exact_int _ X)) (proj2 (exact_int _ Z0))).
 exact (proj1 (exact_int 7035 ltac:(lia))).
Qed.

Definition bound d := forall i t x z,
 D.is_face D.upward d i t -> PSSWindow.passes x z t ->
 (-8192<=x<=8192)%Z -> (-8192<=z<=8192)%Z ->
 let h:=real32 (H.height t x z) in
 h<=7035 /\ (6144+1/8<h -> ((683+i=688 \/ 683+i=689)%Z /\ h=7035)) /\
 (real32 ClimbRoute.crest<h ->
  (h<=real32 ClimbRoute.crest+1 -> In (683+i)%Z first) /\
  (forall y, -8192<=real32 y<=real32 ClimbRoute.crest ->
   (H.accepts_floor y (H.height t x z) -> In (683+i)%Z ordinary) /\
   (finite32 y -> H.accepts_floor (Float32.add y (single_int 160)) (H.height t x z) ->
    In (683+i)%Z ledge))).
Lemma upper d : inventory d -> P.all_faces d -> bound d.
Proof.
 intros [Scan [S1 [S2 S3]]] P0 i t x z T Pass X Z0.
 destruct (RoadPoll.heights d i t x z P0 T Pass X Z0) as (q&Q&Y&F&Error).
 destruct (SkipGround.project _ _ _ _ Q) as [_ [Span _]]. unfold SkipGround.spans in Span.
 assert (C:real32 ClimbRoute.crest= -16142319/4096) by reflexivity.
 cbv zeta.
 assert (K:real32 (H.height t x z)<=6144+1/8 \/
   ((683+i=688 \/ 683+i=689)%Z /\ real32 (H.height t x z)=7035)).
 { destruct T as [I [D0 U]].
   rewrite forallb_forall in Scan. specialize (Scan (Z.to_nat i) ltac:(apply in_seq;lia)).
   unfold check in Scan. rewrite Z2Nat.id,D0,U in Scan by lia.
   rewrite !orb_true_iff,andb_true_iff,orb_true_iff,Z.leb_le,!Z.eqb_eq in Scan.
   destruct Scan as [[N|L]|[R G]];[discriminate| |].
   - apply IZR_le in L. left;lra.
   - right. split;[lia|exact (roof_ok _ _ _ G X Z0)]. }
 split;[destruct K as [K|[_ K]];lra|].
 split;[intros;destruct K as [K|K];[exfalso;lra|exact K]|].
 intro V.
 assert (High:(-3941<=B.high B.y t)%Z).
 { destruct (Z_le_dec (-3941) (B.high B.y t));[assumption|].
   assert (I:(B.high B.y t<= -3942)%Z) by lia. apply IZR_le in I;lra. }
 assert (Low:forall a, q<IZR (a+1) -> (B.low B.y t<=a)%Z).
 { intros a L. destruct (Z_le_dec (B.low B.y t) a);[assumption|].
   assert (I:(a+1<=B.low B.y t)%Z) by lia. apply IZR_le in I;lra. }
 split.
 - intro R. rewrite <-S1. apply (inside _ _ _ _ T High). apply Low. change (q< -3939). lra.
 - intros y A. split.
   + intro R. rewrite <-S2. apply (inside _ _ _ _ T High). apply Low. change (q< -3861).
     pose proof (H.rise_ok y _ ltac:(lra) F ltac:(lra) R). lra.
   + intros Fy R. rewrite <-S3. apply (inside _ _ _ _ T High). apply Low. change (q< -3701).
     destruct (exact_int 160 ltac:(lia)) as [B0 V0].
     destruct (P.plus15 y _ Fy V0 ltac:(lra)) as [_ J].
     pose proof (H.rise_ok (Float32.add y (single_int 160)) _ ltac:(lra) F ltac:(lra) R).
     lra.
Qed.

Definition boundary := H.code /\ bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct maps as [A C].
 exact (conj (proj1 H.checked) (conj (upper _ A J) (upper _ C U))).
Qed.
End StaticAltitude.
Theorem static_altitude_checked : StaticAltitude.boundary.
Proof. exact StaticAltitude.checked. Qed.
