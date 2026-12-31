(** Eliminate the choice of support across the entire road strip.
    Quantities in map tests use integers or the actual binary32 operations.
    Dynamics use real bounds lifted from those checks. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 T11Facing SkipGround Plane32 InsideRail StaticGap ClimbRoad RoryArch
 FloorWindow Headroom RoadPoll ClimbBarrier.
Import PSSMesh ListNotations.
Module ClimbBand.
Module M := ClimbBarrier.
Module B := Brake868.
Module G := SkipGround.
Module E := EarlyGround.
Module F := T11Facing.
Module P := Plane32.
Module D := StaticGap.
Local Open Scope R_scope.

Definition east x z := (563*x+137*z)/580.
Definition west x z := -(964*x+277*z)/1003.
Definition de x z := -east x z-3635356/580-4993/100.
Definition dw x z := -west x z+7369493/1003-4998/100.

Definition support d x y z t := exists i a b,
 D.is_face D.upward d i t /\ ClimbRoad.on_lip i=false /\
 PSSWindow.passes a b t /\ (-8192<=a<=8192)%Z /\ (-8192<=b<=8192)%Z /\
 -1<x-IZR a<1 /\ -1<z-IZR b<1 /\
 y=real32 (Headroom.height t a b) /\ -8190<=y.

Definition force arc dirs t x z := exists a b,
 M.push arc dirs t=Some (a,b) /\ finite32 a /\ finite32 b /\
 23/16<=real32 b /\
 (de x z<37 -> east (real32 a) (real32 b)<= -3/5) /\
 (dw x z<37 -> west (real32 a) (real32 b)<= -3/5).

Local Transparent Float32.of_bits.
Lemma slopes arc dirs t x y z u v :
 M.slope arc dirs t=true -> E.projected t u y v ->
 -1<x-u<1 -> -1<z-v<1 -> -2960<=v<= -2925 -> force arc dirs t x z.
Proof.
 intros S H X Z0 V.
 destruct (G.project _ _ _ _ H) as [_ [_ [_ A]]].
 unfold M.slope in S. destruct (M.push arc dirs t) as [[a b]|] eqn:K;try discriminate.
 rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!negb_true_iff in S.
 destruct S as [[[[I J] B0] L] R].
 change (finite32 a) in I. change (finite32 b) in J.
 exists a,b. split;[exact K|]. split;[exact I|]. split;[exact J|].
 pose proof (F.no_lt b (word 1069023232) J ltac:(vm_compute;reflexivity) B0) as Z1.
 change (12058624/8388608<=real32 b) in Z1. split;[lra|]. split.
 - unfold de,east. intro C. destruct L as [L|[L M0]].
   + specialize (A (-563)%Z 27%Z 0%Z). unfold G.spans in A.
     unfold M.east_far in L. apply Z.leb_le,IZR_le in L.
     change (IZR 3207276<=IZR (B.low (G.plane (-563) 27 0) t)) in L. lra.
   + pose proof (F.no_lt (word 3212640256) a ltac:(vm_compute;reflexivity) I L) as U.
     pose proof (F.no_lt (word 1069547520) b ltac:(vm_compute;reflexivity) J M0) as Q.
     change (real32 a<= -16580608/16777216) in U. change (real32 b<=12582912/8388608) in Q. lra.
 - unfold dw,west. intro C. destruct R as [R|R].
   + specialize (A 964%Z 107%Z 0%Z). unfold G.spans in A.
     unfold M.west_far in R. apply Z.leb_le,IZR_le in R.
     change (IZR (-6777026)<=IZR (B.low (G.plane 964 107 0) t)) in R. lra.
   + pose proof (F.no_lt a (word 1048576000) I ltac:(vm_compute;reflexivity) R) as U.
     change (8388608/33554432<=real32 a) in U. lra.
Qed.

Lemma clip t u y v : E.projected t u y v -> -2960<=v ->
 existsb (M.high_ok t) [0;153;167;168;146;156;176]%Z=true ->
 y<= -7729/2.
Proof.
 intros H V L. apply existsb_exists in L. destruct L as [k [K A]].
 assert (J:(0<=k)%Z) by (cbn [In] in K;lia).
 apply IZR_le in J. unfold M.high_ok in A. apply Z.leb_le,IZR_le in A.
 rewrite plus_IZR,mult_IZR in A.
 destruct (G.project _ _ _ _ H) as [_ [_ [_ Q]]].
 specialize (Q 0%Z k 1000%Z). unfold G.spans in Q. nra.
Qed.

Definition result d arc dirs := forall x y z t,
 support d x y z t -> y<= -3101 -> -2960<=z ->
 y<= -30915/8 /\ (z<= -2925 -> RoryArch.slippery t=true /\ force arc dirs t x z).

Lemma checked d arc dirs : M.survey d arc dirs=true -> P.all_faces d ->
 result d arc dirs.
Proof.
 intros L F0 x y z t (i&a&b&T&O&W&X&Z0&U&V&Y&H) h Z1.
 destruct (RoadPoll.heights d i t a b F0 T W X Z0) as (q&Q&_&_&G0).
 rewrite <-Y in G0.
 destruct T as [I [D0 UP]].
 unfold M.survey in L. apply andb_true_iff in L. destruct L as [_ L].
 rewrite forallb_forall in L. specialize (L (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold M.row in L. rewrite Z2Nat.id,D0,UP,O in L by lia.
 rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!andb_true_iff,
   !Z.leb_le,!Z.ltb_lt in L.
 destruct (G.project _ _ _ _ Q) as [_ [Y0 [Z2 _]]]. unfold G.spans in Y0,Z2.
 assert (K:(-2960<=b)%Z).
 { destruct (Z_le_dec (-2960) b);[assumption|].
   assert (A:(b<= -2961)%Z) by lia. apply IZR_le in A. lra. }
 apply IZR_le in K.
 destruct L as [[[[[L|L]|L]|L]|L]|[A C]];try discriminate.
 - apply IZR_le in L. lra.
 - apply IZR_lt in L. lra.
 - apply IZR_lt in L. lra.
 - split;[pose proof (clip _ _ _ _ Q K A);lra|].
   intro m. assert (J:(b<= -2925)%Z).
   { destruct (Z_le_dec b (-2925));[assumption|].
     assert (R:(-2924<=b)%Z) by lia. apply IZR_le in R. lra. }
   apply IZR_le in J. destruct C as [C|[C S]].
   + apply IZR_lt in C. lra.
   + split;[exact C|]. exact (slopes arc dirs t x q z _ _ S Q U V (conj K J)).
Qed.
End ClimbBand.
