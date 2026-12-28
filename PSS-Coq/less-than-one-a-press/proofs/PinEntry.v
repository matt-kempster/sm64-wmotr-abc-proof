(** Minimum for the local 50 -> 24 capture at Rory's corner.
    Use the 1541 grade, a common heading and speed during two
    consecutive quarters, both upper offsets from the same point.
    Tighten the two vertical projection edges at the lower query.
    Entry at the first contact, sustaining braking and a controller
    path to this position are separate questions. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSpeed FrontData
 T11Ground T11Pair T11Facing T11Floor EarlyGround RoryCosine RorySteering
 SkipPinData ChargeLimit PinSpeed BrakePeaks RoryThird.
Module PinEntry.
Module P := PinSpeed.
Module F := T11Facing.
Module K := RorySteering.
Module D := SkipPinData.
Local Open Scope Z_scope.
Definition a0 := word 3207959271.
Definition c0 := word 3207886479.
Definition px := word 1152974838.
Definition pz := word 3308134968.
Definition first := word 1133335116.
Definition base := word 1133333708.
Definition exceptional a c := FrontData.same a a0 && FrontData.same c c0.
Definition sector pair :=
 match pair with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i,Some j =>
     (-698*P.scale <=? 1000*i) || (-695*P.scale <=? 1000*j) ||
     ((-7082*P.scale <=? 10000*i) && (-72*P.scale <=? 100*j)) ||
     ((-72*P.scale <=? 100*i) && (-70388*P.scale <=? 100000*j)) ||
     exceptional a c
   | _,_ => false end
 | _ => false end.
Definition survey table := forallb sector (F.dirs table)=true.
Lemma scan_jp : survey F.jp. Proof. vm_compute. reflexivity. Qed.
Lemma scan_us : survey F.us. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition other a c :=
 -698/1000<=a \/ -695/1000<=c \/
 (-7082/10000<=a /\ -72/100<=c) \/
 (-72/100<=a /\ -70388/100000<=c).
Lemma classify table y a c : survey table -> K.lookup table y a c ->
 other (real32 a) (real32 c) \/ (a=a0 /\ c=c0).
Proof.
 unfold survey. intros H L. rewrite forallb_forall in H.
 specialize (H _ (nth_error_In _ _ L)). cbn [sector] in H.
 destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !orb_true_iff,!andb_true_iff,!Z.leb_le in H.
 destruct H as [H|H].
 - left. rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J).
   unfold other,P.scale in *.
   destruct H as [[[H|H]|[H Q]]|[H Q]].
   + apply IZR_le in H. rewrite !mult_IZR in H. left;lra.
   + apply IZR_le in H. rewrite !mult_IZR in H. right;left;lra.
   + apply IZR_le in H,Q. rewrite !mult_IZR in H,Q. right;right;left;split;lra.
   + apply IZR_le in H,Q. rewrite !mult_IZR in H,Q. right;right;right;split;lra.
 - right. unfold exceptional in H. apply andb_true_iff in H.
   destruct H as [I1 I2]. split;apply ChargeLimit.bits_eq;assumption.
Qed.

(** On 894 the right edge is X=1456. On 1050 the near edge
    projects to Z=-2810. We use these as explicit necessary
    conditions, without assuming success at any other wall. *)
Definition pair p q v a c :=
 let x:=P.move p v a in let z:=P.move q v c in
 let u:=P.move (P.afterX x z) v a in let w:=P.move (P.afterZ x z) v c in
 P.window x z /\ P.window u w /\
 -50<=real32 (P.head z)<=50 /\ -50<=real32 (P.side x z)<=50 /\
 -24<=real32 (P.head w)<=24 /\ -24<=real32 (P.side u w)<=24 /\
 real32 u<=1456 /\ real32 w<= -2810.
Definition box p q :=
 finite32 p /\ finite32 q /\
 14796/10<=real32 p<=148005/100 /\ -27867/10<=real32 q<= -278595/100.
Definition capture table p q v :=
 finite32 v /\ 0<=real32 v /\ box p q /\
 exists y a c, K.lookup table y a c /\ pair p q v a c.

Definition space dx dz :=
 (dx < -491/10 /\ dz < -49) /\
 (dx < -49795/1000 \/ dz < -50625/1000) /\
 (dx < -50625/1000 \/ dz < -49491/1000) /\
 (dx < -49863/1000 \/ dz < -49558/1000).
Lemma pinch p q x z u w h j d dx dz :
 14796/10<=p<=148005/100 -> -27867/10<=q<= -278595/100 ->
 1350<=x<=14561/10 -> -2950<=z<= -28099/10 ->
 -7/10000<=x-p-dx<=7/10000 -> -7/10000<=z-q-dz<=7/10000 ->
 -7/10000<=u-h-dx<=7/10000 -> -7/10000<=w-j-dz<=7/10000 ->
 -50<=d<=50 ->
 -4/10000<=d-(P.ax*(x-1456)+P.az*(z+2810))<=4/10000 ->
 -11/10000<=h-x-P.ax*(50-d)<=11/10000 ->
 -4/1000<=j+2760-P.az*(50-d)<=4/1000 ->
 u<=1456 -> w<= -2810 -> space dx dz.
Proof.
 unfold space,P.ax,P.az. intros.
 split; [split; lra|]. split; [lra|]. split; [lra|lra].
Qed.
Lemma dimensions p q v a c :
 box p q -> finite32 v -> 0<=real32 v<=512 ->
 finite32 a -> -1<=real32 a<=1 -> finite32 c -> -1<=real32 c<=1 ->
 pair p q v a c -> space (P.grade*real32 v*real32 a/4) (P.grade*real32 v*real32 c/4).
Proof.
 intros (P0&Q&A&C) V S Fa Ra Fc Rc.
 intro R0. unfold pair in R0.
 set (x:=P.move p v a) in R0. set (z:=P.move q v c) in R0.
 destruct R0 as (B&_&E&I&_&_&U0&W0).
 destruct (P.step _ _ _ P0 ltac:(lra) V S Fa Ra) as [X X1].
 destruct (P.step _ _ _ Q ltac:(lra) V S Fc Rc) as [Z0 Z1].
 destruct (P.correction x z X Z0 B E I) as [H [G0 [R [Y [U W]]]]].
 destruct (P.step _ _ _ H R V S Fa Ra) as [X2 X3].
 destruct (P.step _ _ _ G0 Y V S Fc Rc) as [Z2 Z3].
 destruct (P.offsets _ _ X Z0 B) as [_ [_ [I0 _]]].
 exact (pinch _ _ _ _ _ _ _ _ _ _ _ A C (proj1 B) (proj2 B)
   X1 Z1 X3 Z3 I I0 U W U0 W0).
Qed.

Lemma room v a c : 0<=v<=282643/1000 ->
 space (P.grade*v*a/4) (P.grade*v*c/4) -> ~ other a c.
Proof.
 unfold space,P.grade,other. intros S [[A B] [C [D0 _]]] [L|[L|[[L M]|[L M]]]].
 - nra.
 - nra.
 - destruct C; nra.
 - destruct D0; nra.
Qed.
Lemma only table : K.tables table -> survey table ->
 forall p q v, capture table p q v -> real32 v<=282643/1000 ->
 2826/10<real32 v /\ pair p q v a0 c0.
Proof.
 intros T H p q v (V&S&B&y&a&c&L&R) M.
 destruct (T _ _ _ L) as [Fa [Ra [Fc [Rc _]]]].
 pose proof (dimensions _ _ _ _ _ B V ltac:(lra) Fa Ra Fc Rc R) as X.
 destruct (classify _ _ _ _ H L) as [A|[A C]].
 - exfalso. exact (room _ _ _ ltac:(split;[exact S|exact M]) X A).
 - subst a c. split; [|exact R].
   destruct X as [_ [_ [_ X]]].
   assert (E:real32 a0= -11899623/16777216) by reflexivity.
   assert (I:real32 c0= -11826831/16777216) by reflexivity.
   unfold P.grade in X. rewrite E,I in X. destruct X; lra.
Qed.
(** The last 1,408 candidate speeds in the one remaining direction.
    Walk by binary32 successors so that no decimal grid or monotonicity
    assumption about the wall test is involved. *)
Definition lastZ v :=
 let x:=P.move px v a0 in let z:=P.move pz v c0 in
 P.move (P.afterZ x z) v c0.
Definition miss v :=
 is_finite 24 128 (lastZ v) &&
 Float32.cmp Clt (single_int (-2810)) (lastZ v).
Fixpoint scan (n:nat) (v:float32) :=
 is_finite 24 128 v &&
 match n with
 | O=>FrontData.same v first
 | S k=>Float32.cmp Clt (single_int 0) v && miss v &&
         scan k (PSSGround.following v)
 end.
Lemma scan_finite n v : scan n v=true -> finite32 v.
Proof. destruct n; cbn [scan];intro H;apply andb_true_iff in H; exact (proj1 H). Qed.
Lemma exclude n u : scan n u=true ->
 forall v, finite32 v -> real32 u<=real32 v -> pair px pz v a0 c0 ->
 real32 first<=real32 v.
Proof.
 revert u. induction n as [|n IH]; intros u E v V H R.
 - cbn [scan] in E. apply andb_true_iff in E.
   destruct E as [_ B]. apply ChargeLimit.bits_eq in B. subst u. exact H.
 - cbn [scan] in E. rewrite !andb_true_iff in E.
   destruct E as [U [[N M] S]]. change (finite32 u) in U.
   destruct (Rle_lt_or_eq_dec _ _ H) as [L|Q].
   + exact (IH _ S _ V (PSSGround.successor _ _ U (scan_finite _ _ S) L) R).
   + destruct (exact_int 0 ltac:(lia)) as [Z0 F0].
     apply (lt_float _ _ F0 U) in N.
     assert (u=v) by (apply T11Floor.same_real;auto;lra). subst v.
     destruct R as (_&_&_&_&_&_&_&R).
     change (real32 (lastZ u)<= -2810) in R.
     unfold miss in M. apply andb_true_iff in M. destruct M as [J B].
     destruct (exact_int (-2810) ltac:(lia)) as [Z1 F1].
     apply (lt_float _ _ F1 J) in B. lra.
Qed.
Lemma small_scan : scan 1408 base=true.
Proof. vm_compute. reflexivity. Qed.
Lemma gate table : K.tables table -> survey table ->
 forall v, capture table px pz v -> real32 first<=real32 v.
Proof.
 intros T H v R.
 assert (E:real32 first=9261644/32768) by reflexivity.
 destruct (Rle_dec (real32 first) (real32 v)) as [A|A];[exact A|].
 destruct (only _ T H _ _ _ R ltac:(lra)) as [M L].
 assert (J:real32 base=9260236/32768) by reflexivity.
 exact (exclude _ _ small_scan _ (proj1 R) ltac:(lra) L).
Qed.
Lemma point : box px pz.
Proof.
 split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
 change (14796/10<=12124150 * /8192<=148005/100 /\
         -27867/10<= -11412024 * /4096<= -278595/100).
 split; lra.
Qed.
Lemma attained : pair px pz first a0 c0.
Proof.
 unfold pair. cbv zeta.
 split; [apply P.box_ok;[P.test_range 1350%Z 1456%Z|P.test_range (-2950)%Z (-2810)%Z]|].
 split; [apply P.box_ok;[P.test_range 1350%Z 1456%Z|P.test_range (-2950)%Z (-2810)%Z]|].
 split; [P.test_range (-50)%Z 50%Z|]. split; [P.test_range (-50)%Z 50%Z|].
 split; [P.test_range (-24)%Z 24%Z|]. split; [P.test_range (-24)%Z 24%Z|].
 split.
 - change (11927392 * /8192 <= 1456). lra.
 - change (-11509760 * /4096<= -2810). lra.
Qed.

Module B := BrakePeaks.
Definition road := word 1133297901.
Definition contact := word 1133302036.
Definition prior v := Float32.neg (PSSGround.following (Float32.neg v)).
Definition run v n := B.speed B.post v n.

(** The two rounded operations of the positive downhill brake are
    monotone. The wall test itself is not assumed monotone. *)
Lemma tick s : finite32 s -> 0<=real32 s<=512 ->
 finite32 (B.tick B.post s) /\
 real32 (B.tick B.post s)=rn (rn (real32 s-real32 B.drag)+real32 B.post) /\
 real32 s<real32 (B.tick B.post s)<real32 s+1.
Proof.
 intros S H. pose proof B.drag_ok as D0.
 assert (A:finite32 B.post) by (vm_compute;reflexivity).
 assert (C:real32 B.drag=13421773 * /33554432) by reflexivity.
 assert (G:real32 B.post=8828080 * /16777216) by reflexivity.
 pose proof (T11Ground.round13 (real32 s-real32 B.drag) ltac:(lra)) as Q.
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
   mode_NE s B.drag S D0) as M.
 assert (Z0:Rabs (rn (real32 s-real32 B.drag))<huge)
   by (apply Rabs_lt;pose proof huge_size;lra).
 fold rn in M. rewrite Rlt_bool_true in M by exact Z0.
 destruct M as [J [K0 _]].
 change (real32 (Float32.sub s B.drag)=rn (real32 s-real32 B.drag)) in J.
 change (finite32 (Float32.sub s B.drag)) in K0.
 destruct (T11Ground.plus13 _ _ K0 A ltac:(rewrite J;lra)) as [L [V W]].
 unfold B.tick. split;[exact L|]. split;[rewrite V,J;reflexivity|split;lra].
Qed.
Lemma ordered u v n : (n<=9)%nat ->
 finite32 u -> finite32 v -> 0<=real32 u<=real32 v -> real32 v<=282 ->
 finite32 (run u n) /\ finite32 (run v n) /\
 0<=real32 (run u n)<=real32 (run v n) /\
 real32 (run v n)<=282+IZR (Z.of_nat n).
Proof.
 intros N U V H M. induction n as [|n IH].
 - split; [exact U|]. split; [exact V|]. split; [exact H|].
   change (real32 v<=282+0). lra.
 - destruct (IH ltac:(lia)) as [F0 [F1 [L R]]].
   assert (I:IZR (Z.of_nat n)<=9) by (apply IZR_le;lia).
   destruct (tick _ F0 ltac:(lra)) as [A [X P0]].
   destruct (tick _ F1 ltac:(lra)) as [C [Y Q]].
   assert (O:real32 (B.tick B.post (run u n))<=real32 (B.tick B.post (run v n))).
   { rewrite X,Y. apply rn_le,Rplus_le_compat_r,rn_le. lra. }
   unfold run in *. rewrite !B.after, Nat2Z.inj_succ, succ_IZR.
   split; [exact A|]. split; [exact C|]. split; lra.
Qed.

Definition timing table s n :=
 run s n=first /\ capture table px pz (run s n) /\
 forall v, finite32 v -> 0<=real32 v ->
 capture table px pz (run v n) -> real32 s<=real32 v.
Lemma reverse_gate table s n :
 K.tables table -> survey table -> capture table px pz first ->
 (n<=9)%nat -> finite32 s -> finite32 (PSSGround.following (Float32.neg s)) ->
 finite32 (prior s) -> real32 (prior s)<=282 ->
 run s n=first -> Float32.cmp Clt (run (prior s) n) first=true ->
 timing table s n.
Proof.
 intros T S C N A J U H L E. split;[exact L|]. split;[now rewrite L|].
 intros v V D0 M. destruct (Rle_lt_dec (real32 s) (real32 v)) as [X|X];[exact X|].
 assert (Z0:finite32 (Float32.neg s)).
 { exact (neg_finite _ A). }
 pose proof (PSSGround.successor _ (Float32.neg v) Z0 J ltac:(rewrite !neg_value;lra)) as Y.
 assert (Y0:real32 v<=real32 (prior s)) by (unfold prior;rewrite neg_value;rewrite neg_value in Y;lra).
 destruct (ordered _ _ _ N V U ltac:(lra) H) as [_ [F0 [[_ R] _]]].
 apply (lt_float _ _ F0 (proj1 C)) in E.
 pose proof (gate _ T S _ M). lra.
Qed.
Definition local_minima table :=
 (forall p q v, capture table p q v -> 2826/10<real32 v) /\
 (forall v, capture table px pz v -> real32 first<=real32 v) /\
 K.lookup table (-24544) a0 c0 /\ pair px pz first a0 c0 /\
 timing table road 9 /\ timing table contact 8.

Lemma result table : K.tables table -> survey table ->
 K.lookup table (-24544) a0 c0 -> local_minima table.
Proof.
 intros T H L.
 assert (A:capture table px pz first).
 { split;[vm_compute;reflexivity|]. split.
   - change (0<=9261644/32768). lra.
   - split;[exact point|]. exists (-24544)%Z,a0,c0. exact (conj L attained). }
 split.
 - intros p q v R. destruct (Rle_dec (real32 v) (282643/1000)) as [B0|B0];[|lra].
   exact (proj1 (only _ T H _ _ _ R B0)).
 - split;[exact (gate _ T H)|]. split;[exact L|]. split;[exact attained|].
   split.
   + apply (reverse_gate _ road 9 T H A); [lia| | | | | |].
     all: try solve [apply ChargeLimit.bits_eq;vm_compute;reflexivity|vm_compute;reflexivity].
     change (9224428/32768 <= 282). lra.
   + apply (reverse_gate _ contact 8 T H A); [lia| | | | | |].
     all: try solve [apply ChargeLimit.bits_eq;vm_compute;reflexivity|vm_compute;reflexivity].
     change (9228563/32768 <= 282). lra.
Qed.

Definition boundary :=
 P.source=true /\ B.code=true /\ RoryThird.faces EarlyGround.jp /\
 RoryThird.faces EarlyGround.us /\ local_minima F.jp /\ local_minima F.us /\
 B.peak B.post road 267 (word 1134401946) /\ B.tick B.post road=contact.
Theorem checked : boundary.
Proof.
 split;[exact P.source_ok|]. split;[exact B.syntax|].
 split;[exact RoryThird.jp_faces|]. split;[exact RoryThird.us_faces|].
 split; [apply (result _ (proj1 (proj1 K.checked)) scan_jp);vm_compute;reflexivity|].
 split; [apply (result _ (proj1 (proj2 K.checked)) scan_us);vm_compute;reflexivity|].
 split;[apply B.sound|apply ChargeLimit.bits_eq];vm_compute;reflexivity.
Qed.
End PinEntry.
Theorem pin_entry_checked : PinEntry.boundary.
Proof. exact PinEntry.checked. Qed.
