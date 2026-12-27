(** Can a fast right-post launch turn back to the slide?  Use the
    generated mesh, the direction tables, and the airborne turn rule.
    All offsets from the projected motion stay explicit. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Facing EarlyGround Rail1177 Brake868 RoryCosine RorySteering.
Import ListNotations PSSMesh.
Module RightArch.
Module K := RorySteering.
Module B := Brake868.
Module F := T11Facing.
Module E := EarlyGround.

Local Open Scope Z_scope.
Definition far p := B.px p - B.z p.
Definition row t :=
  (B.high B.y t <=? -8191) || (-1400 <? B.low B.y t) ||
  ((B.high B.px t <=? 2378) && (B.high far t <=? 8095)).
Definition scan d := forallb (fun n => match B.decode d (Z.of_nat n) with
 | Some t => row t | None => false end) (seq 0 1126).
Lemma jp : scan E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan E.us = true. Proof. vm_compute. reflexivity. Qed.

(** Intervals for the two coordinates. For tiny components just use
    the certified quarter bound. The last fallback uses the unit range. *)
Definition size := 67108864.
Definition lo a :=
 match Rail1177.scaled a with Some x => x
 | None => if K.small a then -16777216 else -67108864 end.
Definition hi a :=
 match Rail1177.scaled a with Some x => x
 | None => if K.small a then 16777216 else 67108864 end.
Definition band k n := (24000 - 513*n <=? 16*k+15) && (16*k <=? 25100 + 513*n).
Definition angle k p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
    let x := 100*lo a in let d := x - 100*hi c in
    (negb (band k 1) || (62*size <=? x)) &&
    (negb (band k 8) || ((32*size <=? x) && (126*size <=? d))) &&
    (negb (band k 12) || ((0 <=? x) && (112*size <=? d))) &&
    (negb (band k 19) || ((-25*size <=? x) && (72*size <=? d))) &&
    (negb (band k 30) || (0 <=? d))
 | _ => false end.
Fixpoint survey k (tab:list (init_data*init_data)) :=
 match tab with
 | [] => true
 | p::r => angle k p && survey (k+1) r end.
Lemma jp_tab : survey 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_tab : survey 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick tab i k p : survey k tab = true -> nth_error tab i = Some p ->
 angle (k + Z.of_nat i) p = true.
Proof.
 revert i k. induction tab as [|q r IH]; intros [|i] k T W; try discriminate.
 - inversion W; subst q. rewrite Z.add_0_r. apply andb_true_iff in T. tauto.
 - apply andb_true_iff in T as [_ T].
   replace (k + Z.of_nat (S i)) with (k+1 + Z.of_nat i) by lia. exact (IH _ _ T W).
Qed.
Local Open Scope R_scope.
Definition surface d x y z := exists i t, (0<=i<1126)%Z /\ B.decode d i = Some t /\
 E.projected t x y z /\ -8191 < y <= -1400.
Definition limits d := forall x y z, surface d x y z -> x <= 2378 /\ x-z <= 8095.
Lemma limits_ok d : scan d = true -> limits d.
Proof.
 intros H x y z (i&t&I&D&(a&b&c&A&M&C&S&U&V&W)&Y).
 unfold scan in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, D in H by lia.
 unfold row in H. rewrite !orb_true_iff, andb_true_iff, !Z.leb_le, Z.ltb_lt in H.
 pose proof (B.linear_bounds B.y t _ _ _ A M C S) as BY.
 pose proof (B.linear_bounds B.px t _ _ _ A M C S) as BX.
 pose proof (B.linear_bounds far t _ _ _ A M C S) as BD.
 change (B.value B.px t a b c = x) in U.
 change (B.value B.y t a b c = y) in V.
 change (B.value B.z t a b c = z) in W.
 assert (F0:B.value far t a b c = x-z).
 { rewrite <- U, <- W. destruct t as [[p q] r]. unfold B.value,E.mix,far.
   rewrite !minus_IZR. ring. }
 rewrite V in BY. rewrite U in BX. rewrite F0 in BD.
 destruct H as [[H|H]|[G L]].
 - apply IZR_le in H. lra.
 - apply IZR_lt in H. lra.
 - apply IZR_le in G,L. lra.
Qed.
Lemma accuracy a : finite32 a -> -1 <= real32 a <= 1 ->
 IZR (lo a) <= 67108864*real32 a <= IZR (hi a).
Proof.
 intros F0 U. unfold lo, hi. destruct (Rail1177.scaled a) as [i|] eqn:H.
 - rewrite (Rail1177.scaled_exact _ _ H). lra.
 - destruct (K.small a) eqn:T; [pose proof (K.tiny _ F0 T)|]; lra.
Qed.
(** An ordinary airborne butt slide never loses three whole units in
    one steering update in this speed range. *)
Lemma drag table y v w u : K.tables table -> K.tick table y v w u ->
 real32 v - 3 <= real32 u.
Proof.
 intros H (ang&a&c&m&D&V&L&M&N&W&->).
 destruct (H _ _ _ D) as [_ [_ [C [P _]]]].
 destruct K.constants as [G [Q [J T]]].
 destruct (exact_int 1 ltac:(lia)) as [O F0].
 pose proof (neg_value K.drag) as A1.
 pose proof (neg_value (single_int 1)) as A2.
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [V1 [_ U1]].
 destruct (T11Ground.mul13 _ _ J C ltac:(nra)) as [V2 [_ U2]].
 rewrite T in U2.
 assert (B2:-2 <= real32 (Float32.mul K.boost c) <= 2) by lra.
 assert (B3:-2 <= real32 (Float32.mul K.boost c)*real32 m <= 2) by (split;nra).
 destruct (T11Ground.mul13 _ _ V2 M ltac:(lra)) as [V3 [_ U3]].
 destruct (T11Ground.plus13 _ _ V1 V3 ltac:(lra)) as [V4 [_ U4]].
 destruct (T11Ground.plus13 _ _ V4 (neg_finite _ F0) ltac:(lra)) as [V5 [_ U5]].
 unfold K.airspeed. nra.
Qed.

Local Open Scope Z_scope.
Definition east n := if n <=? 1 then 150 else if n <=? 8 then 73 else
 if n <=? 12 then 0 else if n <=? 19 then -70 else -280.
Definition gain n := if n <=? 8 then 290 else if n <=? 12 then 245 else
 if n <=? 19 then 142 else 0.
Lemma angles n y : 1<=n<=30 -> 24000-513*n <= y <= 25100+513*n ->
 forall j, n <= j -> band (0+Z.of_nat (RoryCosine.bin y)) j = true.
Proof.
 intros N Y j J. unfold band,RoryCosine.bin. rewrite andb_true_iff,!Z.leb_le.
 rewrite (Z.mod_small y 65536) by lia. rewrite Z2Nat.id by (apply Z.div_pos;lia).
 pose proof (Z.div_mod y 16 ltac:(lia)). pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia.
Qed.
Local Open Scope R_scope.
Definition rates table := forall n y a c v,
 (1<=n<=30)%Z -> (24000-513*n <= y <= 25100+513*n)%Z ->
 K.lookup table y a c -> 255-3*IZR n<=v<=280 ->
 IZR (east n) <= v*real32 a /\ IZR (gain n) <= v*(real32 a-real32 c).
Lemma rates_ok table : K.tables table -> survey 0 (F.dirs table) = true -> rates table.
Proof.
 intros T H n y a c v N Y U V.
 destruct (T _ _ _ U) as [A [X [C [Z0 _]]]].
 pose proof (accuracy _ A X) as L. pose proof (accuracy _ C Z0) as G.
 pose proof (pick _ _ _ _ H U) as R. unfold angle in R.
 rewrite !andb_true_iff in R. destruct R as [[[[P Q] D] J] F0].
 pose proof (angles n y N Y) as M.
 assert (V0:0<=v).
 { pose proof (IZR_le _ _ (proj2 N)). lra. }
 unfold east,gain. unfold size in *.
 Ltac range_ok n j M K P :=
   rewrite (M j K) in P; cbn [negb orb] in P;
   rewrite ?andb_true_iff, !Z.leb_le in P;
   repeat match type of P with _ /\ _ => destruct P as [P ?] end.
 Ltac convert :=
   repeat match goal with H : (_ <= _)%Z |- _ => apply IZR_le in H; rewrite ?minus_IZR, ?mult_IZR in H end.
 destruct (n <=? 8)%Z eqn:E8.
 - apply Z.leb_le in E8. range_ok n 8%Z M E8 Q.
   destruct (n <=? 1)%Z eqn:E1.
   + apply Z.leb_le in E1. range_ok n 1%Z M E1 P. convert.
     assert (62/100 <= real32 a) by lra.
     assert (126/100 <= real32 a-real32 c) by lra. split;nra.
   + convert. assert (32/100 <= real32 a) by lra.
     assert (126/100 <= real32 a-real32 c) by lra. split;nra.
 - destruct (n <=? 1)%Z eqn:E1; [apply Z.leb_gt in E8;apply Z.leb_le in E1;lia|].
   destruct (n <=? 12)%Z eqn:E12.
   + apply Z.leb_le in E12. range_ok n 12%Z M E12 D. convert.
     assert (0 <= real32 a) by lra.
     assert (112/100 <= real32 a-real32 c) by lra. split;nra.
   + destruct (n <=? 19)%Z eqn:E19.
     * apply Z.leb_le in E19. range_ok n 19%Z M E19 J. convert.
       assert (-25/100 <= real32 a) by lra.
       assert (72/100 <= real32 a-real32 c) by lra. split;nra.
     * range_ok n 30%Z M (proj2 N) F0. convert.
       assert (0 <= real32 a-real32 c) by lra. split;nra.
Qed.
Local Open Scope Z_scope.
Definition ex n :=
 if n <=? 0 then 0 else if n <=? 8 then 150 + (n-1)*73 else
 if n <=? 12 then 661 else if n <=? 19 then 661 - (n-12)*70 else 171 - (n-19)*280.
Definition dg n :=
 if n <=? 8 then 290*n else if n <=? 12 then 2320+(n-8)*245 else
 if n <=? 19 then 3300+(n-12)*142 else 4294.
Lemma sum n : 0<=n<=29 ->
 ex (n+1)=ex n+east (n+1) /\ dg (n+1)=dg n+gain (n+1).
Proof.
 intro N. split; [unfold ex,east|unfold dg,gain];
 repeat match goal with |- context [if ?j <=? ?k then _ else _] =>
   let H := fresh in destruct (j <=? k) eqn:H; [apply Z.leb_le in H|apply Z.leb_gt in H]; try lia
 end;lia.
Qed.
Lemma sep_x n : 1<=n<=19 -> 150 <= ex n.
Proof.
 intro N. unfold ex. rewrite (proj2 (Z.leb_gt n 0) ltac:(lia)).
 destruct (n <=? 8) eqn:A; [apply Z.leb_le in A;lia|].
 destruct (n <=? 12) eqn:C; [lia|].
 rewrite (proj2 (Z.leb_le n 19) ltac:(lia)). lia.
Qed.
Lemma sep_dg n : 19<=n<=30 -> 4294 <= dg n.
Proof.
 intro N. unfold dg. rewrite (proj2 (Z.leb_gt n 8) ltac:(lia)),
    (proj2 (Z.leb_gt n 12) ltac:(lia)).
 destruct (n <=? 19) eqn:C; [apply Z.leb_le in C|];lia.
Qed.
Local Open Scope R_scope.

(** Unwrapped yaw. Projected motion excludes all rounding of positions,
    wall pushes and other extra movement, which the separation test budgets. *)
Inductive flight table : Z -> Z -> float32 -> R -> R -> Prop :=
| launch : forall y v x z, (24000<=y<=25100)%Z ->
  255<=real32 v<=274 -> 2298<=x -> z<= -1618 -> flight table 0 y v x z
| move : forall n y v x z w u a c, flight table n y v x z ->
 K.tick table y v w u -> K.lookup table w a c ->
 flight table (n+1)%Z w u (x+real32 u*real32 a) (z+real32 u*real32 c).

Lemma track table n y v x z : K.tables table -> K.costs table -> rates table ->
 flight table n y v x z -> (n<=30)%Z ->
 (0<=n /\ 24000-513*n<=y<=25100+513*n)%Z /\
 255-3*IZR n <= real32 v <= 274+4/25*IZR n /\
 2298+IZR (ex n) <= x /\ 3916+IZR (dg n) <= x-z.
Proof.
 intros T C R P. induction P as [y v x z Y V X Z0|n y v x z w u a c P IH H U];intro N.
 - change (ex 0) with 0%Z. change (dg 0) with 0%Z. repeat split; first [lia|lra].
 - destruct (IH ltac:(lia)) as [[I Y] [V [X Z0]]].
   destruct (C _ _ _ _ H) as [_ [_ [A [G _]]]].
   pose proof (drag _ _ _ _ _ T H) as L.
   assert (J:(24000-513*(n+1)<=w<=25100+513*(n+1))%Z) by lia.
   assert (K:255-3*IZR (n+1)<=real32 u<=274+4/25*IZR (n+1)) by (rewrite plus_IZR;lra).
   pose proof (IZR_le _ _ N) as E0.
   destruct (R (n+1)%Z w a c (real32 u) ltac:(lia) J U ltac:(lra)) as [X1 D1].
   destruct (sum n ltac:(lia)) as [S1 S2]. rewrite S1,S2,!plus_IZR. rewrite plus_IZR in K.
   repeat split; first [lia|lra|nra].
Qed.
(** Cover every fraction between the first and thirtieth endpoints,
    including all intermediate quarter steps. The two endpoints may
    even come from different paths in the cone. *)
Definition clear d table := forall n y v x z m y' v' x' z' u h w r,
 flight table n y v x z -> flight table m y' v' x' z' ->
 (1<=n /\ n<=m<=n+1 /\ m<=30)%Z -> surface d u h w -> 0<=r<=1 ->
 let X := (1-r)*x+r*x' in let Z0 := (1-r)*z+r*z' in
 70 <= X-u \/ 115 <= (X-Z0)-(u-w).
Definition result d table := limits d /\ clear d table.
Lemma result_ok d table : scan d = true -> K.result table ->
 survey 0 (F.dirs table) = true -> result d table.
Proof.
 intros S [T [C _]] G. pose proof (limits_ok _ S) as M. split; [exact M|].
 intros n y v x z m y' v' x' z' u h w r P Q N D R.
 destruct (M _ _ _ D) as [L J].
 destruct (track _ _ _ _ _ _ T C (rates_ok _ T G) P ltac:(lia)) as [_ [_ [X Z0]]].
 destruct (track _ _ _ _ _ _ T C (rates_ok _ T G) Q ltac:(lia)) as [_ [_ [X' Z1]]].
 cbv zeta. destruct (Z_le_gt_dec m 19).
 - pose proof (sep_x n ltac:(lia)) as A. pose proof (sep_x m ltac:(lia)) as A'.
   apply IZR_le in A,A'. left. assert (0<=(1-r)*(x-2448)) by nra. assert (0<=r*(x'-2448)) by nra. nra.
 - pose proof (sep_dg n ltac:(lia)) as A. pose proof (sep_dg m ltac:(lia)) as A'.
   apply IZR_le in A,A'. right.
   assert (0<=(1-r)*(x-z-8210)) by nra.
   assert (0<=r*(x'-z'-8210)) by nra. nra.
Qed.
Definition boundary := result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. split.
 - exact (result_ok _ _ jp J jp_tab).
 - exact (result_ok _ _ us U us_tab).
Qed.
End RightArch.
Theorem right_arch_checked : RightArch.boundary.
Proof. exact RightArch.checked. Qed.
