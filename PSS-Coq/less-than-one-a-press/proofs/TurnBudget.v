(** Link the speeds used by successive moves. A loss now lowers every
    later velocity until recovered. Keep a free coefficient h for the
    initial speed and choose it at the desired end time. *)
From Coq Require Import List ZArith Lia Reals Lra Bool.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate RorySteering SkipPinData
 Drift ArchExit TurnEnvelope.
Import PSSMesh ListNotations.
Module TurnBudget.
Import TurnEnvelope SkipPinData.
Local Open Scope Z_scope.

(** The first component multiplies the remaining speed, in hundredths.
    The second is the credit for allowed speed changes and side drift.
    If the first is -1000 then a gain of 0.16 costs 16000 here. *)
Definition raise_credit p q n (line:Z*Z) :=
 let '(u,b) := line in
 (u+curve p (Z.min q n), b+Z.max (-16*u) (286*u)+1000*size p).
Fixpoint along p q h (n:nat) : Z*Z :=
 match n with
 | O => (-h,0)
 | S k => raise_credit p q (Z.of_nat n) (along p q h k)
 end.
Definition coeff p q h n := along p q h (Z.to_nat n).
Lemma tick p q h n : 0<=n ->
 coeff p q h (n+1)=raise_credit p q (n+1) (coeff p q h n).
Proof.
 intro N. unfold coeff. replace (n+1) with (Z.succ n) by lia.
 rewrite Z2Nat.inj_succ by lia. cbn [along]. rewrite Nat2Z.inj_succ,Z2Nat.id by lia. reflexivity.
Qed.

Definition acceptable p q low high top n :=
 let h:=fst (coeff p q 0 n) in
 let '(u,b):=coeff p q h n in
 (u =? 0) && (100*Z.max (h*low) (h*high)+b <=? top).
Definition window (f:Z -> bool) i j :=
 forallb (fun k => f (Z.of_nat k)) (seq (Z.to_nat i) (Z.to_nat (j+1-i))).
Lemma take f i j n : window f i j=true -> 0<=i -> i<=n<=j -> f n=true.
Proof.
 intros W I N. unfold window in W. rewrite forallb_forall in W.
 specialize (W (Z.to_nat n) ltac:(apply in_seq;lia)).
 now rewrite Z2Nat.id in W by lia.
Qed.
Definition screen p q low high i j top := (0 <=? q) && (q <=? cap p) &&
 (0 <=? i) && window (acceptable p q low high top) i j.
Local Opaque window.

Local Open Scope R_scope.
(** Ordinary full moves. q can exceed n. A later fixed heading allows
    freefall, and still receives the full perpendicular drift allowance. *)
Inductive path (table:list init_data) (p:profile) (v:float32) (q:Z) :
 Z -> Z -> float32 -> R -> R -> Prop :=
| start : forall j, cone p 0 j -> path table p v q 0%Z j v 0 0
| move : forall n j s dx dz w u r a c,
    path table p v q n j s dx dz ->
    ArchExit.regular table j s w u r -> ((q<=n)%Z -> w=j) ->
    K.lookup table w a c ->
    path table p v q (n+1)%Z w u
     (dx+(real32 u*real32 a+r*real32 c)) (dz+(real32 u*real32 c-r*real32 a)).
Definition cost (line:Z*Z) v := 100*IZR (fst line)*v+IZR (snd line).

Lemma pay p q n (b:Z*Z) s u a c r :
 limits p=true -> a*a+c*c<=1000001/1000000 ->
 -286/100<=u-s<=4/25 -> 0<=u -> -10<=r<=10 ->
 1000*dot p a c<=IZR (curve p (Z.min q n)) ->
 cost b s+100000*dot p (u*a+r*c) (u*c-r*a) <= cost (raise_credit p q n b) u.
Proof.
 intros L C V U R D. pose proof (across _ _ _ _ L C R) as J.
 destruct b as [k b].
 assert (A:100*IZR k*(s-u)<=IZR (Z.max (-16*k) (286*k))).
 { destruct (Z_le_gt_dec k 0) as [K0|K0].
   - rewrite Z.max_l by lia. rewrite mult_IZR. apply IZR_le in K0. nra.
   - rewrite Z.max_r by lia. rewrite mult_IZR.
     assert (Y:(0<=k)%Z) by lia. apply IZR_le in Y. nra. }
 pose proof (Rmult_le_compat_l _ _ _ U D) as F0.
 assert (E:dot p (u*a+r*c) (u*c-r*a)=u*dot p a c+r*dot p c (-a))
  by (unfold dot;ring).
 rewrite E. unfold cost,raise_credit. cbn [fst snd].
 rewrite !plus_IZR,mult_IZR. lra.
Qed.

Lemma combine p x z t m : dot p (x+t) (z+m)=dot p x z+dot p t m.
Proof. unfold dot;ring. Qed.
Lemma init p q h : coeff p q h 0=(-h,0)%Z.
Proof. reflexivity. Qed.
Local Opaque coeff.
Lemma track table p v q h n j s x z :
 limits p=true -> bounds table p -> ArchExit.ranges table -> Drift.almost table ->
 (0<=q<=cap p)%Z -> path table p v q n j s x z ->
 (0<=n)%Z /\ cone p (Z.min q n) j /\
 100000*dot p x z<=100*IZR h*real32 v+cost (coeff p q h n) (real32 s).
Proof.
 intros L D A T Q P. induction P as [j Y|n j s x z w u r a c P IH H G B].
 - rewrite Z.min_r by lia. split; [lia|]. split; [exact Y|].
   rewrite init. unfold cost,dot. cbn [fst snd]. rewrite opp_IZR. nra.
 - destruct IH as [N [Y B0]]. destruct (A _ _ _ _ _ H) as [J [U [V R]]].
   assert (W:cone p (Z.min q (n+1)) w).
   { unfold cone in *. destruct (Z_le_gt_dec q n);[specialize (G ltac:(lia))|];lia. }
   pose proof (D (Z.min q (n+1)) _ _ _ ltac:(lia) W B) as C.
   pose proof (pay _ q _ (coeff p q h n) _ _ _ _ _ L (T _ _ _ B) V U R C) as X.
   split; [lia|]. split; [exact W|]. rewrite combine,tick by lia. lra.
Qed.
Definition bounded table p q low high i j top :=
 forall v n h s dx dz,
 IZR low<=real32 v<=IZR high -> (i<=n<=j)%Z ->
 path table p v q n h s dx dz -> 100000*dot p dx dz<=IZR top.
Lemma conclude table p q low high i j top :
 limits p=true -> bounds table p -> ArchExit.ranges table -> Drift.almost table ->
 screen p q low high i j top=true -> bounded table p q low high i j top.
Proof.
 intros L D A T S v n w s x z V N P.
 unfold screen in S. rewrite !andb_true_iff,!Z.leb_le in S.
 destruct S as [[Q I] F0]. pose proof (take _ _ _ _ F0 I N) as J.
 unfold acceptable in J. cbn zeta in J.
 set (h:=fst (coeff p q 0 n)) in *.
 destruct (track _ _ _ _ h _ _ _ _ _ L D A T Q P) as [_ [_ X]].
 destruct (coeff p q h n) as [u b]. rewrite andb_true_iff,Z.eqb_eq,Z.leb_le in J.
 destruct J as [-> Y]. unfold cost in X. cbn [fst snd] in X.
 assert (E:IZR h*real32 v<=IZR (Z.max (h*low) (h*high))).
 { destruct (Z_le_gt_dec h 0) as [H|H].
   - apply Rle_trans with (IZR (h*low)).
     + rewrite mult_IZR. apply IZR_le in H. nra.
     + apply IZR_le. apply Z.le_max_l.
   - apply Rle_trans with (IZR (h*high)).
     + rewrite mult_IZR. assert (Y0:(0<=h)%Z) by lia. apply IZR_le in Y0. nra.
     + apply IZR_le. apply Z.le_max_r. }
 apply IZR_le in Y. rewrite plus_IZR,mult_IZR in Y. lra.
Qed.

Definition dual p q low high i j top :=
 bounded F.jp p q low high i j top /\ bounded F.us p q low high i j top.
Theorem checked p q low high i j top :
 valid p -> screen p q low high i j top=true -> dual p q low high i j top.
Proof.
 intros [L [J U]] B.
 destruct K.checked as [J0 U0]. destruct Drift.checked as [_ [G1 [G2 [H1 [H2 _]]]]].
 exact (conj (conclude _ _ _ _ _ _ _ _ L J (ArchExit.ranges_ok _ J0 H1) G1 B)
             (conclude _ _ _ _ _ _ _ _ L U (ArchExit.ranges_ok _ U0 H2) G2 B)).
Qed.
End TurnBudget.
