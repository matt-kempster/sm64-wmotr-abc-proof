(** Outward-rounded integer intervals for a short prefix of a retreat.
    The bound on the lateral coefficient is rounded up to .051 here. *)
From Coq Require Import List Bool Reals ZArith Lra Lia.
From PSS.Proofs Require Import ClimbLimit.
Module CrestMotion.
Local Open Scope Z_scope.
Definition iv := (Z*Z)%type.
Definition inc (a b:iv) : iv := (fst a+fst b,snd a+snd b).
Definition neg (a:iv) : iv := (-snd a,-fst a).
Definition mul (a b:iv) : iv :=
 let p:=fst a*fst b in let q:=fst a*snd b in
 let r:=snd a*fst b in let s:=snd a*snd b in
 (Z.min (Z.min p q) (Z.min r s) /1000,
  - ((- Z.max (Z.max p q) (Z.max r s)) /1000)).
Definition initial := ((-5875862,-5875860),(-2620160,-2620157),(-1327,-1325),(-607,-605)).
Definition box := (iv*iv*iv*iv)%type.
Definition next (first:bool) (c:box) : box :=
 let '(x,z,a,b):=c in
 let k:=(-51,51) in let m:=(998,1002) in
 let u:=inc a (mul b k) in let v:=inc b (neg (mul u k)) in
 let gx:=if first then (-278,-271) else (-211,-205) in
 let gz:=if first then (1450,1470) else (1100,1110) in
 let adjust j g:=mul (inc (inc (mul j m) g) (-1,1)) (950,1001) in
 let A:=adjust u gx in let B:=adjust v gz in
 let travel X V:=inc X (inc (mul (980,1000) V) (-10,10)) in
 (travel x A,travel z B,A,B).
Fixpoint boxes (n:nat) := match n with
 | O => initial
 | S k => next (Nat.eqb k 0) (boxes k)
 end.

Local Open Scope R_scope.
Definition has (a:iv) x := IZR (fst a)<=1000*x<=IZR (snd a).
Lemma add a b x y : has a x -> has b y -> has (inc a b) (x+y).
Proof.
 unfold has,inc;cbn [fst snd]. rewrite !plus_IZR. intros; lra.
Qed.
Lemma negative a x : has a x -> has (neg a) (-x).
Proof.
 unfold has,neg;cbn [fst snd]. rewrite !opp_IZR. intros; lra.
Qed.
Lemma corners a b x c d y l h :
 a<=x<=b -> c<=y<=d ->
 l<=a*c<=h -> l<=a*d<=h -> l<=b*c<=h -> l<=b*d<=h ->
 l<=x*y<=h.
Proof.
 intros X Y AC AD BC BD.
 assert (C:l<=x*c<=h) by (destruct (Rle_dec 0 c);split;nra).
 assert (D:l<=x*d<=h) by (destruct (Rle_dec 0 d);split;nra).
 destruct (Rle_dec 0 x);split;nra.
Qed.
Lemma scale n : (1000*(n/1000)<=n)%Z.
Proof.
 pose proof (Z.div_mod n 1000 ltac:(lia)).
 pose proof (Z.mod_pos_bound n 1000 ltac:(lia)). lia.
Qed.
Lemma product a b x y : has a x -> has b y -> has (mul a b) (x*y).
Proof.
 intros X Y. unfold has in X,Y.
 assert (S:forall u v,(u=fst a \/ u=snd a) -> (v=fst b \/ v=snd b) ->
     1000*IZR (fst (mul a b))<=IZR u*IZR v<=1000*IZR (snd (mul a b))).
 { intros u v U V. rewrite <- !(mult_IZR u v).
   change (IZR 1000*IZR (fst (mul a b))<=IZR (u*v)<=IZR 1000*IZR (snd (mul a b))). rewrite <- !mult_IZR.
   split;apply IZR_le; unfold mul; cbn [fst snd].
   - eapply Z.le_trans;[apply scale|]. destruct U,V;subst;lia.
   - pose proof (scale (-Z.max (Z.max (fst a*fst b) (fst a*snd b))
                   (Z.max (snd a*fst b) (snd a*snd b)))) as T.
     destruct U,V;subst;lia. }
 pose proof (corners _ _ _ _ _ _ _ _ X Y (S _ _ (or_introl eq_refl) (or_introl eq_refl))
 (S _ _ (or_introl eq_refl) (or_intror eq_refl))
 (S _ _ (or_intror eq_refl) (or_introl eq_refl))
 (S _ _ (or_intror eq_refl) (or_intror eq_refl))).
 unfold has. nra.
Qed.

Definition inside (c:box) x z a b := let '(i,j,k,l):=c in
 has i x /\ has j z /\ has k a /\ has l b.
Definition slopes (first:bool) gx gz :=
 has (if first then (-278,-271)%Z else (-211,-205)%Z) gx /\
 has (if first then (1450,1470)%Z else (1100,1110)%Z) gz.
Definition moved x a y := exists m e, 98/100<=m<=1 /\ -1/100<=e<=1/100 /\ y=x+(m*a+e).
Lemma travel x a y i k : has i x -> has k a -> moved x a y ->
 has (inc i (inc (mul (980,1000)%Z k) (-10,10)%Z)) y.
Proof.
 intros X A (m&e&M&E&Y). rewrite Y. apply add;[exact X|].
 apply add;[apply product;[|exact A]|];unfold has;cbn [fst snd];lra.
Qed.
Lemma bound c first x z a b p q X Z0 gx gz k r f :
 inside c x z a b -> slopes first gx gz ->
 ClimbLimit.update a b gx gz k r f p q ->
 moved x p X -> moved z q Z0 ->
 inside (next first c) X Z0 p q.
Proof.
 destruct c as [[[i j] l] h]. intros [A [B [U V]]] [G H]
 [K [R [F [e [d [E [D [P Q]]]]]]]] M N.
 assert (T:has (-51,51)%Z k) by (unfold has;cbn [fst snd];lra).
 assert (Y:has (998,1002)%Z r) by (unfold has;cbn [fst snd];lra).
 assert (L:has (950,1001)%Z f) by (unfold has;cbn [fst snd];lra).
 assert (I:has (-1,1)%Z e) by (unfold has;cbn [fst snd];lra).
 assert (J:has (-1,1)%Z d) by (unfold has;cbn [fst snd];lra).
 pose proof (add _ _ _ _ U (product _ _ _ _ V T)) as A1.
 pose proof (add _ _ _ _ V (negative _ _ (product _ _ _ _ A1 T))) as B1.
 pose proof (product _ _ _ _ (add _ _ _ _ (add _ _ _ _ (product _ _ _ _ A1 Y) G) I) L) as P1.
 pose proof (product _ _ _ _ (add _ _ _ _ (add _ _ _ _ (product _ _ _ _ B1 Y) H) J) L) as Q1.
 rewrite <-P in P1. unfold Rminus in Q. rewrite <-Q in Q1.
 exact (conj (travel _ _ _ _ _ A P1 M) (conj (travel _ _ _ _ _ B Q1 N) (conj P1 Q1))).
Qed.

Local Open Scope Z_scope.
Definition segment (c:box) :=
 let '(x,z,a,b):=c in
 (-5912200<=?fst x) && (snd x<=? -5877300) &&
 (-2619500<=?fst z) && (snd z<=? -2553300) &&
 (snd a<=? -40) && (731<=?fst b).
Lemma all n : (1<=n<=10)%nat -> segment (boxes n)=true.
Proof.
 assert (C: List.forallb (fun k=>segment (boxes k)) (List.seq 1 10)=true)
   by (vm_compute;reflexivity).
 rewrite List.forallb_forall in C. intro I. exact (C n ltac:(apply List.in_seq;lia)).
Qed.
Local Open Scope R_scope.
Lemma positions n x z a b : (1<=n<=10)%nat -> inside (boxes n) x z a b ->
 -5912200<=1000*x<= -5877300 /\ -2619500<=1000*z<= -2553300 /\
 1000*a<= -40 /\ 731<=1000*b.
Proof.
 intros K I. pose proof (all n K) as C.
 destruct (boxes n) as [[[i j] u] v]. unfold segment in C.
 rewrite !Bool.andb_true_iff,!Z.leb_le in C.
 destruct C as [[[[[D E] F] G] H] J].
 apply IZR_le in D,E,F,G,H,J.
 unfold inside,has in I. repeat split;lra.
Qed.
Lemma ten x z a b : inside (boxes 10) x z a b ->
 1000*x<= -5886400 /\ -2579900<=1000*z /\ 6750<=1000*b.
Proof.
 change (inside ((-5912162,-5886494),(-2579875,-2553376),(-6411,-40),(6751,12787))%Z x z a b -> 1000*x<= -5886400 /\ -2579900<=1000*z /\ 6750<=1000*b).
 unfold inside,has. cbn [fst snd]. intros. repeat split;lra.
Qed.
End CrestMotion.
