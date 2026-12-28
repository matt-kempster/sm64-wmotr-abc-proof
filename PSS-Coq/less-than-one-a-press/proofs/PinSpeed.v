(** Two consecutive ordinary quarters inside Rory's guardrail pin.
    An upper-body pair on 894 and 1050 reads both offsets at one
    position. Projecting the corrected point onto 1050 cancels most
    of the Z contribution when the next lower pair is tested. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  FrontData T11Ground T11Pair T11Post T11Facing EarlyGround Rory890
  RoryCosine RorySteering SkipPinData HoldPairs.
Module PinSpeed.
Module F := T11Facing.
Module G := T11Ground.
Module K := RorySteering.
Module D := SkipPinData.
Local Open Scope Z_scope.
Definition n := word 1065352939.
Definition t := word 3149670924.
Definition o := word 3300393876.
Definition b := word 1065353215.
Definition k := word 1160749055.
Definition floor := word 1065270326.
Definition mesh d :=
  FrontData.coefficients d 894 (single_int 0) b k &&
  FrontData.coefficients d 1050 n t o &&
  match PSSMesh.face d 1541 with
  | Some tri => FrontData.same (normal_y (PSSMesh.normal tri)) floor
  | _ => false end.
Definition source := ground_source && G.source && HoldPairs.source &&
  T11Pair.inputs && F.code && mesh EarlyGround.jp && mesh EarlyGround.us.
Lemma source_ok : source=true.
Proof.
 unfold source. rewrite ground_source_checked,G.source_checked,HoldPairs.source_ok,
 T11Pair.inputs_checked,F.code_ok. vm_compute. reflexivity.
Qed.

Definition scale := 17179869184.
Definition sector p :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i, Some j =>
     (0<=?i) || (0<=?j) || (10000000*i <=? -7092728*scale) ||
     (100*j <=? -72*scale) ||
     ((100*i <=? -69*scale) && (1000*j <=? -706*scale))
   | _,_ => false end
 | _ => false end.
Definition coeff table y :=
 match nth_error (F.dirs table) (RoryCosine.bin y) with
 | Some (Init_float32 a,_) => D.fixed a | _ => None end.
Definition survey table := forallb sector (F.dirs table)=true /\
 coeff table (-24075)=Some (-12711730176) /\
 coeff table (-24128)=Some (-12658412544).
Lemma jp_scan : survey F.jp. Proof. vm_compute. repeat split;reflexivity. Qed.
Lemma us_scan : survey F.us. Proof. vm_compute. repeat split;reflexivity. Qed.

Local Open Scope R_scope.
Definition cap y := if Z.eqb y (-24075) then 40125/100 else
                    if Z.eqb y (-24128) then 402934/1000 else 418581/1000.
Definition grade := 8347163/8388608.
Definition ax := 16776939/16777216.
Definition az := -3082883/536870912.
Definition velocity v a := Float32.mul a v.
Definition move p v a := Float32.add p (Float32.mul floor
                          (Float32.div (velocity v a) (single_int 4))).
Definition side x z := Float32.add (Float32.add (Float32.mul n x) (Float32.mul t z)) o.
Definition head z := Float32.add (Float32.mul b z) k.
Definition afterX x z := Float32.add x (Float32.mul n (Float32.sub (single_int 50) (side x z))).
Definition afterZ x z := T11Pair.push z b t (head z) (side x z).
Definition window x z := 1350<=real32 x<=14561/10 /\ -2950<=real32 z<= -28099/10.
Definition direct table y v :=
 finite32 v /\ 0<=real32 v<=512 /\
 exists a c p q, K.lookup table y a c /\ finite32 p /\ finite32 q /\
 14796/10<=real32 p<=148005/100 /\ -27867/10<=real32 q<= -278595/100 /\
 let x:=move p v a in let z:=move q v c in
 let u:=move (afterX x z) v a in let w:=move (afterZ x z) v c in
 window x z /\ window u w /\
 -50<=real32 (head z)<=50 /\ -50<=real32 (side x z)<=50 /\
 -24<=real32 (head w)<=24 /\ -24<=real32 (side u w)<=24.
Definition limit table := forall y v, direct table y v -> real32 v < cap y.

Lemma round11 x : -2048<=x<=2048 -> x-/8192<=rn x<=x+/8192.
Proof.
 intro H. pose proof (G.round_bound x 11 H) as Q.
 change (Rabs (rn x-x)<= /2 * /4096) in Q. apply Rabs_le_inv in Q. lra.
Qed.

Lemma step p v a : finite32 p -> -4000<=real32 p<=4000 ->
 finite32 v -> 0<=real32 v<=512 -> finite32 a -> -1<=real32 a<=1 ->
 finite32 (move p v a) /\
 -7/10000<=real32 (move p v a)-real32 p-grade*real32 v*real32 a/4<=7/10000.
Proof.
 intros P X V S A Y.
 assert (H:real32 floor=grade) by (change (16694326 * /16777216 = 8347163/8388608);lra).
 assert (J:finite32 floor) by (vm_compute;reflexivity).
 destruct (G.mul13 _ _ A V ltac:(nra)) as [I [_ T]].
 destruct (quarter _ I) as [Q [B E]].
 destruct (PSSGround.product _ _ J ltac:(unfold grade in H;lra) Q E) as [L [M R]].
 rewrite H,B in M. unfold grade in *.
 assert (U: -512<=real32 a*real32 v<=512) by nra.
 pose proof (G.round8 (real32 (Float32.mul a v)/4) ltac:(lra)).
 pose proof (G.round8 (8347163/8388608*rn (real32 (Float32.mul a v)/4)) ltac:(lra)).
 destruct (G.plus13 _ _ P L ltac:(lra)) as [F0 [_ R0]].
 split;[exact F0|]. unfold move,velocity. lra.
Qed.

Lemma offsets x z : finite32 x -> finite32 z -> window x z ->
 finite32 (side x z) /\ finite32 (head z) /\
 -4/10000<=real32 (side x z)-(ax*(real32 x-1456)+az*(real32 z+2810))<=4/10000 /\
 -12/10000<=real32 (head z)-(real32 z+2810)<=12/10000.
Proof.
 intros X Z0 [A C].
 assert (N:real32 n=16776939/16777216) by reflexivity.
 assert (T:real32 t= -3082883/536870912) by (change (-12331532 * /2147483648 = -3082883/536870912);lra).
 assert (O:real32 o= -3014885/2048) by (change (-12059540 * /8192 = -3014885/2048);lra).
 assert (B:real32 b=16777215/16777216) by reflexivity.
 assert (K0:real32 k=11509759/4096) by reflexivity.
 destruct (G.mul13 n x ltac:(vm_compute;reflexivity) X ltac:(rewrite N;lra)) as [P [L _]].
 destruct (G.mul13 t z ltac:(vm_compute;reflexivity) Z0 ltac:(rewrite T;lra)) as [Q [M _]].
 rewrite N in L. rewrite T in M.
 pose proof (round11 (16776939/16777216*real32 x) ltac:(lra)).
 pose proof (G.round8 (-3082883/536870912*real32 z) ltac:(lra)).
 destruct (G.plus13 _ _ P Q ltac:(lra)) as [R [U _]].
 pose proof (round11 (real32 (Float32.mul n x)+real32 (Float32.mul t z)) ltac:(lra)).
 destruct (G.plus13 _ o R ltac:(vm_compute;reflexivity) ltac:(lra)) as [F0 [W _]].
 pose proof (G.round8 (real32 (Float32.add (Float32.mul n x) (Float32.mul t z))+real32 o) ltac:(lra)).
 destruct (G.mul13 b z ltac:(vm_compute;reflexivity) Z0 ltac:(rewrite B;lra)) as [I [_ J]].
 rewrite B in J.
 destruct (G.plus13 _ k I ltac:(vm_compute;reflexivity) ltac:(lra)) as [F1 [_ V]].
 split;[exact F0|]. split;[exact F1|]. unfold side,head,ax,az. split; lra.
Qed.

Lemma correction x z : finite32 x -> finite32 z -> window x z ->
 -50<=real32 (head z)<=50 -> -50<=real32 (side x z)<=50 ->
 finite32 (afterX x z) /\ finite32 (afterZ x z) /\
 -4000<=real32 (afterX x z)<=4000 /\ -4000<=real32 (afterZ x z)<=4000 /\
 -11/10000<=real32 (afterX x z)-real32 x-ax*(50-real32 (side x z))<=11/10000 /\
 -4/1000<=real32 (afterZ x z)+2760-az*(50-real32 (side x z))<=4/1000.
Proof.
 intros X Z0 W H E.
 destruct (offsets _ _ X Z0 W) as [I [J [_ L]]]. destruct W as [P Q].
 assert (N:real32 n=16776939/16777216) by reflexivity.
 assert (T:real32 t= -3082883/536870912) by (change (-12331532 * /2147483648 = -3082883/536870912);lra).
 assert (B:real32 b=16777215/16777216) by reflexivity.
 destruct (T11Post.radius13 _ I ltac:(lra)) as [A U].
 destruct (T11Post.radius13 _ J ltac:(lra)) as [C V].
 destruct (G.mul13 n _ ltac:(vm_compute;reflexivity) A ltac:(rewrite N;lra)) as [F0 [M _]].
 rewrite N in M.
 pose proof (G.round8 (16776939/16777216 * real32 (Float32.sub (single_int 50) (side x z))) ltac:(lra)).
 destruct (G.plus13 _ _ X F0 ltac:(lra)) as [F1 [_ R]].
 destruct (G.mul13 t _ ltac:(vm_compute;reflexivity) A ltac:(rewrite T;lra)) as [F2 [_ Y]].
 destruct (G.mul13 b _ ltac:(vm_compute;reflexivity) C ltac:(rewrite B;lra)) as [F3 [_ D0]].
 rewrite T in Y. rewrite B in D0.
 destruct (G.plus13 _ _ Z0 F3 ltac:(lra)) as [F4 [_ D1]].
 destruct (G.plus13 _ _ F4 F2 ltac:(lra)) as [F5 [_ D2]].
 split;[exact F1|]. split;[exact F5|].
 unfold afterX,afterZ,T11Pair.push,ax,az. repeat split; lra.
Qed.

Definition corridor dx dz :=
 -73855/1000<=dx<0 /\ -7401/100<=dz<0 /\ (dx<= -718/10 -> -7346/100<=dz).

Lemma pair_math p q x z u w h j d e g dx dz :
 14796/10<=p<=148005/100 -> -27867/10<=q<= -278595/100 ->
 x<=14561/10 -> -2950<=z<= -28099/10 ->
 -7/10000<=x-p-dx<=7/10000 -> -7/10000<=z-q-dz<=7/10000 ->
 -7/10000<=u-h-dx<=7/10000 -> -7/10000<=w-j-dz<=7/10000 ->
 -50<=d<=50 -> -24<=e<=24 ->
 -4/10000<=d-(ax*(x-1456)+az*(z+2810))<=4/10000 ->
 -4/10000<=e-(ax*(u-1456)+az*(w+2810))<=4/10000 ->
 -12/10000<=g-(w+2810)<=12/10000 -> -24<=g<=24 ->
 -11/10000<=h-x-ax*(50-d)<=11/10000 ->
 -4/1000<=j+2760-az*(50-d)<=4/1000 ->
 corridor dx dz.
Proof.
 unfold corridor,ax,az. intros. repeat split; intros; lra.
Qed.

Lemma projected table y v a c p q :
 finite32 v -> 0<=real32 v<=512 -> K.tables table ->
 K.lookup table y a c -> finite32 p -> finite32 q ->
 14796/10<=real32 p<=148005/100 -> -27867/10<=real32 q<= -278595/100 ->
 let x:=move p v a in let z:=move q v c in
 let u:=move (afterX x z) v a in let w:=move (afterZ x z) v c in
 window x z /\ window u w /\
 -50<=real32 (head z)<=50 /\ -50<=real32 (side x z)<=50 /\
 -24<=real32 (head w)<=24 /\ -24<=real32 (side u w)<=24 ->
 corridor (grade*real32 v*real32 a/4) (grade*real32 v*real32 c/4).
Proof.
 intros V S T L P Q A C x z u w (B&D0&E&I&J&M).
 destruct (T _ _ _ L) as [Fa [Ra [Fc [Rc _]]]].
 destruct (step _ _ _ P ltac:(lra) V S Fa Ra) as [X X1].
 destruct (step _ _ _ Q ltac:(lra) V S Fc Rc) as [Z0 Z1].
 destruct (correction x z X Z0 B E I) as [H [G0 [R [Y [U W]]]]].
 destruct (step _ _ _ H R V S Fa Ra) as [X2 X3].
 destruct (step _ _ _ G0 Y V S Fc Rc) as [Z2 Z3].
 destruct (offsets _ _ X Z0 B) as [_ [_ [I0 _]]].
 destruct (offsets _ _ X2 Z2 D0) as [_ [_ [I1 J1]]].
 exact (pair_math _ _ _ _ _ _ _ _ _ _ _ _ _ A C (proj2 (proj1 B))
        (proj2 B) X1 Z1 X3 Z3 I M I0 I1 J1 J U W).
Qed.

Definition angular y a c :=
 (a>=0 \/ c>=0 \/ a<= -7092728/10000000 \/ c<= -72/100 \/
      (a<= -69/100 /\ c<= -706/1000)) /\
 (y=(-24075)%Z -> a<= -73992/100000) /\
 (y=(-24128)%Z -> a<= -7368165/10000000).
Lemma angles table y a c : survey table -> K.lookup table y a c ->
 angular y (real32 a) (real32 c).
Proof.
 intros [H [U V]] L. rewrite forallb_forall in H.
 specialize (H _ (nth_error_In _ _ L)). cbn [sector] in H.
 destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !orb_true_iff,!andb_true_iff,!Z.leb_le in H.
 rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
 unfold angular,scale in *.
 split.
 - destruct H as [[[[H|H]|H]|H]|[H H0]].
   + apply IZR_le in H. left; lra.
   + apply IZR_le in H. right;left;lra.
   + apply IZR_le in H. rewrite !mult_IZR in H. right;right;left;lra.
   + apply IZR_le in H. rewrite !mult_IZR in H. right;right;right;left;lra.
   + apply IZR_le in H,H0. rewrite !mult_IZR in H,H0.
     right;right;right;right;split;lra.
 - split; intro Y; subst y; unfold coeff in *.
   + rewrite L,I in U. inversion U;subst;lra.
   + rewrite L,I in V. inversion V;subst;lra.
Qed.

Lemma bound y v a c :
 0<=v -> angular y a c ->
 corridor (grade*v*a/4) (grade*v*c/4) -> v<cap y.
Proof.
 unfold corridor,grade,cap. intros S [L [U V]] [X [Z0 H]].
 destruct (Z.eqb_spec y (-24075)) as [A|A]; [specialize (U A);nra|].
 destruct (Z.eqb_spec y (-24128)) as [B|B]; [specialize (V B);nra|].
 destruct L as [P|[P|[P|[P|[P Q]]]]].
 - unfold Rge in P. (* The upper bounds on displacement must be strict. *)
   nra.
 - unfold Rge in P. nra.
 - nra.
 - nra.
 - destruct (Rlt_dec v (418581/1000)); [assumption|].
   specialize (H ltac:(nra)). nra.
Qed.

Lemma proof table : K.tables table -> survey table -> limit table.
Proof.
 intros T D0 y v (V&S&a&c&p&q&L&P&Q&A&C&R).
 exact (bound _ _ _ _ (proj1 S) (angles _ _ _ _ D0 L)
     (projected _ _ _ _ _ _ _ V S T L P Q A C R)).
Qed.
Theorem jp : limit F.jp.
Proof. exact (proof _ (proj1 (proj1 K.checked)) jp_scan). Qed.
Theorem us : limit F.us.
Proof. exact (proof _ (proj1 (proj2 K.checked)) us_scan). Qed.

(** The three last measured speeds pass the *local* necessary tests
    at a common point in the reset box. This is not a controller path. *)
Definition witness table :=
 direct table (-24075) (word 1137218971) /\
 direct table (-24128) (word 1137272726) /\
 direct table (-24544) (word 1137785466).
Lemma box_ok x z : 1350<=real32 x<=1456 -> -2950<=real32 z<= -2810 -> window x z.
Proof. unfold window. intros;split;lra. Qed.
Lemma startX : 14796/10<=real32 (single_int 1480)<=148005/100.
Proof. destruct (exact_int 1480 ltac:(lia)) as [J _]. rewrite J. lra. Qed.
Lemma startZ : -27867/10<=real32 (single_int (-2786))<= -278595/100.
Proof. destruct (exact_int (-2786) ltac:(lia)) as [J _]. rewrite J. lra. Qed.

Ltac test_range a c :=
 apply (F.finite_between _ a c); [lia|lia|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
Ltac test_cell x z :=
 unfold direct; split;[vm_compute;reflexivity|];split;[test_range 0%Z 512%Z|];
 exists (word x),(word z),(single_int 1480),(single_int (-2786));
 split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|];
 split;[vm_compute;reflexivity|];split;[exact startX|];split;[exact startZ|];
 split; [apply box_ok;[test_range 1350%Z 1456%Z|test_range (-2950)%Z (-2810)%Z]|];
 split; [apply box_ok;[test_range 1350%Z 1456%Z|test_range (-2950)%Z (-2810)%Z]|];
 split;[test_range (-50)%Z 50%Z|];split;[test_range (-50)%Z 50%Z|];
 split;test_range (-24)%Z 24%Z.
Ltac examples :=
 split; [test_cell 3208473447%Z 3207345593%Z|];
 split; [test_cell 3208421379%Z 3207402601%Z|test_cell 3207959271%Z 3207886479%Z].
Lemma jp_witness : witness F.jp. Proof. examples. Qed.
Lemma us_witness : witness F.us. Proof. examples. Qed.
Definition boundary := source=true /\ limit F.jp /\ limit F.us /\ witness F.jp /\ witness F.us.
Theorem checked : boundary.
Proof. exact (conj source_ok (conj jp (conj us (conj jp_witness us_witness)))). Qed.
End PinSpeed.
Theorem pin_speed_checked : PinSpeed.boundary.
Proof. exact PinSpeed.checked. Qed.
