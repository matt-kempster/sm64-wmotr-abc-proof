(** Necessary last-launch heights. Slice every upward triangle by Y and
    use a Z upper bound for each band. Heights in the table are doubled,
    including half-integral bounce thresholds. No launch pose is supplied. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh Brake868 EarlyGround SkipGround RoryThird
 BoxStar NearFinish ReturnHeight.
Import PSSMesh ListNotations.
Module ReturnBands.
Module B := Brake868.
Module G := SkipGround.
Module N := NearFinish.
Module H := ReturnHeight.
Local Open Scope Z_scope.

Definition bands : list (Z*Z*Z*Z) := [
 (-7576,-7114,-2753,7);
 (-7114,-6878,-3209,-1);
 (-7114,-6805,-3137,0);
 (-7114,-6294,-2855,0);
 (-7114,-6114,-2921,0);
 (-7114,-4536,-2628,0);
 (-4536,-4054,-3320,-7);
 (-7114,-5991,-2713,0);
 (-5991,-5841,-2871,0);
 (-5841,-5541,-3187,6);
 (-5541,-4341,-4451,-6)].

Definition cut t lo hi c k :=
 (2*B.high B.y t <? lo) || (hi <=? 2*B.low B.y t) ||
 (B.high B.z t <=? c) ||
 (2*B.high (G.plane 0 1 k) t <=? 2*c + k*(if 0<=?k then lo else hi)).
Definition row d n :=
 match B.decode d (Z.of_nat n) with
 | None => false
 | Some t => (B.y (normal t)<=?0) || (2*B.high B.y t <? -7576) ||
             (-4054 <=? 2*B.low B.y t) ||
     forallb (fun r => let '(lo,hi,c,k):=r in cut t lo hi c k) bands
 end.
Definition scan d := forallb (row d) (seq 0 1126).
Lemma maps : scan EarlyGround.jp=true /\ scan EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Definition test a b :=
 let i:=Z.of_nat a in let j:=Z.of_nat b in let h:=N.height i j in
 (h+120*(i+j)<=?3689) && (h+136*(i+j)<=?4407) &&
 (h+150*(i+j)<=?5067).
Lemma grid : forallb (fun a=>forallb (test a) (seq 0 31)) (seq 1 30)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma bounce i j : 1<=i -> 0<=j ->
 N.height i j+120*(i+j)<=3689 /\ N.height i j+136*(i+j)<=4407 /\
 N.height i j+150*(i+j)<=5067.
Proof.
 intros I J. pose proof grid as A.
 assert (1<=N.clip i<=30 /\ 0<=N.clip j<=30 /\
         N.clip i<=i /\ N.clip j<=j) by (unfold N.clip;lia).
 rewrite forallb_forall in A.
 specialize (A (Z.to_nat (N.clip i)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in A.
 specialize (A (Z.to_nat (N.clip j)) ltac:(apply in_seq;lia)).
 unfold test in A. rewrite !Z2Nat.id in A by lia.
 rewrite !andb_true_iff,!Z.leb_le in A.
 pose proof (N.clip_i i j I). pose proof (N.clip_j (N.clip i) j J). lia.
Qed.
Lemma ordinary w n : 0<=w<=30 -> 0<=n -> N.rise w n+75*n<=1431.
Proof.
 intros W T. unfold N.rise. set (m:=Z.min n ((w+78)/4)).
 assert (M:0<=m<=27).
 { assert (L:0<=(w+78)/4<=27) by (split;[apply Z.div_pos|apply Z.div_le_upper_bound];lia). unfold m;lia. }
 assert (0<=(30-w)*m) by (apply Z.mul_nonneg_nonneg;lia).
 destruct (Z_le_gt_dec m 26);nia.
Qed.
Lemma kick n : 0<=n ->
 (35<=n -> N.kick_rise n<= -770) /\ (37<=n -> N.kick_rise n<= -888) /\
 (42<=n -> N.kick_rise n<= -1218) /\ (43<=n -> N.kick_rise n<= -1290).
Proof. intros T. unfold N.kick_rise. destruct (Z.leb_spec n 44);repeat split;intros;nia. Qed.

Local Open Scope R_scope.
Definition bounded y z := forall lo hi c k,
 In (lo,hi,c,k) bands -> IZR lo<=2*y<IZR hi -> z<=IZR c.
Lemma bands_ok (lo hi c k:Z) : In (lo,hi,c,k) bands ->
 (-7576<=lo /\ hi<= -4054)%Z.
Proof.
 unfold bands. cbn [In]. intros A. destruct A as [A|[A|[A|[A|[A|[A|[A|[A|[A|[A|[A|A]]]]]]]]]]];try contradiction;inversion A;lia.
Qed.
Lemma geometry d x y z : scan d=true -> RoryThird.live d x y z -> bounded y z.
Proof.
 intros D (i&t&I&E&U&P&_) lo hi c k V L.
 destruct (bands_ok _ _ _ _ V) as [A F]. apply IZR_le in A,F.
 destruct (G.project _ _ _ _ P) as [_ [Y [Z0 Q]]].
 specialize (Q 0%Z 1%Z k). unfold G.spans in Y,Z0,Q.
 unfold scan in D. rewrite forallb_forall in D.
 specialize (D (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold row in D. rewrite Z2Nat.id,E in D by lia.
 rewrite !orb_true_iff,Z.leb_le,Z.ltb_lt,Z.leb_le in D.
 destruct D as [[[D|D]|D]|D].
 - lia.
 - apply IZR_lt in D. rewrite mult_IZR in D. lra.
 - apply IZR_le in D. rewrite mult_IZR in D. lra.
 - rewrite forallb_forall in D. specialize (D _ V).
   cbv beta iota zeta in D. unfold cut in D.
   rewrite !orb_true_iff,Z.ltb_lt,!Z.leb_le in D.
   destruct D as [[[D|D]|D]|D].
   + apply IZR_lt in D. rewrite mult_IZR in D. lra.
   + apply IZR_le in D. rewrite mult_IZR in D. lra.
   + apply IZR_le in D. lra.
   + destruct (Z.leb_spec 0 k) as [K|K].
     * apply IZR_le in D,K. rewrite plus_IZR,!mult_IZR in D.
       assert (IZR k * IZR lo <= IZR k*(2*y)) by (apply Rmult_le_compat_l;lra). lra.
     * apply IZR_le in D. apply IZR_lt in K. rewrite plus_IZR,!mult_IZR in D.
       assert (IZR k * IZR hi <= IZR k*(2*y)) by nra. lra.
Qed.
(** From a travel allowance to a lower bound on the integer timer. *)
Lemma count (n t:Z) : IZR t - 1 < IZR n -> (t<=n)%Z.
Proof.
 intro H. destruct (Z_le_dec t n);[assumption|].
 assert (V:(n+1<=t)%Z) by lia. apply IZR_le in V. rewrite plus_IZR in V. lra.
Qed.

Definition limits y z Y Z0 :=
 (forall w n, (0<=w<=30)%Z -> (0<=n)%Z -> Y<=y+2+IZR (N.rise w n) ->
   (y< -3057 -> Z0<=z+150+234*IZR n -> Y< -4325) /\
   (y< -2027 -> Z0<=z+150+173*IZR n -> (y<= -4484 -> (w<=17)%Z) -> Y< -4435)) /\
 (forall n, (0<=n)%Z -> Y<=y+2+IZR (N.kick_rise n) ->
   (y< -3439 -> Z0<=z+150+242*IZR n -> Y< -4325) /\
   (y< -3147 -> Z0<=z+150+199*IZR n -> Y< -4435)) /\
 (forall i j, (1<=i)%Z -> (0<=j)%Z -> 2*(Y-y-2)<=IZR (N.height i j) ->
   (2*y< -6805 -> Z0<=z+150+192*IZR (i+j) -> Y< -4325) /\
   (2*y< -4341 -> (30<=i+j)%Z -> Z0<=z+150+158*IZR (i+j) -> Y< -4435)).

Ltac band Q lo hi c k :=
 let V:=fresh "V" in
 pose proof (Q lo%Z hi%Z c%Z k%Z ltac:(unfold bands;cbn [In];repeat (first [left;reflexivity|right]);reflexivity) ltac:(lra)) as V.
Ltac time_lower n t :=
 let A:=fresh "Time" in assert (A:(t<=n)%Z) by (apply count;lra);apply IZR_le in A.

Lemma high y z Y Z0 : bounded y z -> -3788<=y -> 5653<Z0 -> limits y z Y Z0.
Proof.
 intros Q U S.
 assert (A:y< -3557 -> z<= -2753).
 { intro V. band Q (-7576)%Z (-7114)%Z (-2753)%Z 7%Z. lra. }
 split.
 - intros w n W T H0. pose proof (ordinary w n W T) as B0.
   apply IZR_le in B0. rewrite plus_IZR,mult_IZR in B0.
   split.
   + intros D G0. destruct (Rlt_dec y (-3557)) as [K|K].
     * specialize (A K). time_lower n 36%Z. lra.
     * band Q (-7114)%Z (-6114)%Z (-2921)%Z 0%Z. time_lower n 37%Z. lra.
   + intros D G0 _. destruct (Rlt_dec y (-2268)) as [K|K].
     * assert (z<= -2628).
       { destruct (Rlt_dec y (-3557)) as [R|R];[specialize (A R);lra|].
         band Q (-7114)%Z (-4536)%Z (-2628)%Z 0%Z. lra. }
       time_lower n 48%Z. lra.
     * band Q (-4536)%Z (-4054)%Z (-3320)%Z (-7)%Z. time_lower n 52%Z. lra.
 - split.
   + intros n T H0. destruct (kick n T) as [B0 [B1 [B2 B3]]].
     split;intros D G0;destruct (Rlt_dec y (-3557)) as [K|K].
     * specialize (A K). specialize (B0 ltac:(apply count;lra)). apply IZR_le in B0. lra.
     * band Q (-7114)%Z (-6878)%Z (-3209)%Z (-1)%Z.
       specialize (B1 ltac:(apply count;lra)). apply IZR_le in B1. lra.
     * specialize (A K). specialize (B2 ltac:(apply count;lra)). apply IZR_le in B2. lra.
     * band Q (-7114)%Z (-6294)%Z (-2855)%Z 0%Z.
       specialize (B3 ltac:(apply count;lra)). apply IZR_le in B3. lra.
   + intros i j I J H0. destruct (bounce i j I J) as [B0 [B1 B2]].
     set (h:=N.height i j) in *. set (n:=(i+j)%Z) in *. clearbody h n.
     apply IZR_le in B0,B1,B2. rewrite plus_IZR,mult_IZR in B0,B1,B2.
     split.
     * intros D G0. destruct (Rlt_dec y (-3557)) as [K|K].
       -- specialize (A K). time_lower n 44%Z. lra.
       -- band Q (-7114)%Z (-6805)%Z (-3137)%Z 0%Z. time_lower n 46%Z. lra.
     * intros D _ G0.
       destruct (Rlt_dec (2*y) (-5991)) as [K|K].
       { assert (z<= -2713).
         { destruct (Rlt_dec y (-3557)) as [R|R];[specialize (A R);lra|].
           band Q (-7114)%Z (-5991)%Z (-2713)%Z 0%Z. lra. }
         time_lower n 53%Z. lra. }
       destruct (Rlt_dec (2*y) (-5841)) as [L|L].
       { band Q (-5991)%Z (-5841)%Z (-2871)%Z 0%Z. time_lower n 54%Z. lra. }
       destruct (Rlt_dec (2*y) (-5541)) as [M|M].
       { band Q (-5841)%Z (-5541)%Z (-3187)%Z 6%Z. time_lower n 56%Z. lra. }
       band Q (-5541)%Z (-4341)%Z (-4451)%Z (-6)%Z. time_lower n 64%Z. lra.
Qed.

Definition threshold d := forall x y z X Y Z0, RoryThird.live d x y z ->
 BoxStar.radius_test X Z0 -> limits y z Y Z0.
Lemma extend d : scan d=true -> H.lower_road d -> threshold d.
Proof.
 intros C L x y z X Y Z0 P R. destruct (Rlt_dec y (-3788)) as [Y0|Y0].
 - destruct (L _ _ _ _ Y _ P Y0 R) as [F [K T]].
   split.
   + intros w n W N0 A. destruct (F w n W N0 A) as [G0 G1]. split;auto.
   + split.
     * intros n N0 A. destruct (K n N0 A) as [G0 G1]. split;auto.
     * intros i j I J A. destruct (T i j I J A) as [G0 G1]. split;auto.
 - exact (high _ _ _ _ (geometry _ _ _ _ C P) ltac:(lra) (proj1 (proj2 (BoxStar.outer_ok _ _ R)))).
Qed.
Definition boundary := threshold EarlyGround.jp /\ threshold EarlyGround.us.
Theorem checked : boundary.
Proof.
 exact (conj (extend _ (proj1 maps) (H.low_exclude _ (proj1 H.walls)))
             (extend _ (proj2 maps) (H.low_exclude _ (proj2 H.walls)))).
Qed.
End ReturnBands.
Theorem return_bands_checked : ReturnBands.boundary.
Proof. exact ReturnBands.checked. Qed.
