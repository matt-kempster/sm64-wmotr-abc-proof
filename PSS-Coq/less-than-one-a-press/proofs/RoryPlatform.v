(** Steering after the rebound on the little high platform. A fast
    crossing leaves the last floor that could allow another steering
    update. The conclusion concerns the gap test at an update boundary. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
 T11Ground T11Facing EarlyGround Rail1177 Brake868 RoryCosine RorySteering.
Import ListNotations PSSMesh.

Module RoryPlatform.
Module K := RorySteering.
Module F := T11Facing.
Module E := EarlyGround.
Module B := Brake868.
Local Open Scope Z_scope.
Definition ledge k := In k [1391;1393;1394;1395].
Definition faces d :=
 face d 1391 = Some ((-4895,-3057,-3251),(-4434,-3057,-2985),(-4588,-3057,-3251)) /\
 face d 1393 = Some ((-4895,-3057,-3251),(-4895,-3057,-2719),(-4588,-3057,-2719)) /\
 face d 1394 = Some ((-4895,-3057,-3251),(-5048,-3057,-2985),(-4895,-3057,-2719)) /\
 face d 1395 = Some ((-4895,-3057,-3251),(-4588,-3057,-2719),(-4434,-3057,-2985)).
Lemma faces_jp : faces E.jp. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma faces_us : faces E.us. Proof. vm_compute. repeat split; reflexivity. Qed.

Definition slope p := B.z p + 5*B.y p.
Definition out t :=
 (B.y (normal t) <=? 0) || (B.high B.px t <? -6171) || (-4810 <? B.low B.px t) ||
 (B.high B.z t <? -4151) || (-1595 <? B.low B.z t) ||
 (B.high B.y t <? -3506) || (-2849 <? B.low B.y t) ||
 (B.high slope t <? -21681).
Definition floors d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | None => false
 | Some t => out t || existsb (Z.eqb (Z.of_nat n)) [708;710;711;712]
 end) (seq 0 1126).

Lemma jp_floors : floors E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_floors : floors E.us = true. Proof. vm_compute. reflexivity. Qed.

Definition links d := B.decode d 708 = face d 1391 /\ B.decode d 710 = face d 1393 /\
 B.decode d 711 = face d 1394 /\ B.decode d 712 = face d 1395.
Lemma jp_links : links E.jp. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma us_links : links E.us. Proof. vm_compute. repeat split; reflexivity. Qed.
Local Open Scope R_scope.
Definition footprint x z :=
 -5048<=x<= -4434 /\ -3251<=z<= -2719 /\
 -13081<=2*x+z<= -11853 /\ -7111<=2*x-z<= -5883.
Lemma platform d k t x y z : faces d -> ledge k -> face d k = Some t ->
 E.projected t x y z -> footprint x z.
Proof.
 intros [J [U [V W]]] [<- | [<- | [<- | [<- | []]]]] L (a&b&c&A&C&D&S&X&Y&Z0);
 [rewrite J in L|rewrite U in L|rewrite V in L|rewrite W in L];
 inversion L; subst t; cbv beta iota zeta delta [E.mix E.pz fst snd] in X,Z0;
 unfold footprint; repeat split; lra.
Qed.

Definition only d := forall i t x y z, (0<=i<1126)%Z -> B.decode d i = Some t ->
 (0<B.y (normal t))%Z -> E.projected t x y z -> -6171<=x<= -4810 ->
 -4151<=z<= -1595 -> -3506<=y<= -2849 -> footprint x z.
Lemma only_ok d : faces d -> links d -> floors d = true -> only d.
Proof.
 intros F0 [G [H [J W]]] Q i t x y z I T N P R V U.
 unfold floors in Q. rewrite forallb_forall in Q.
 specialize (Q (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, T, orb_true_iff in Q by lia. destruct Q as [Q|Q].
 - destruct P as (a&b&c&L&M&D&S&X&Y&Z0).
   change (B.value B.px t a b c = x) in X. change (B.value B.y t a b c = y) in Y.
   change (B.value B.z t a b c = z) in Z0.
   pose proof (B.linear_bounds B.px t _ _ _ L M D S) as PX.
   pose proof (B.linear_bounds B.y t _ _ _ L M D S) as PY.
   pose proof (B.linear_bounds B.z t _ _ _ L M D S) as PZ.
   pose proof (B.linear_bounds slope t _ _ _ L M D S) as A.
   assert (O:B.value slope t a b c = z+5*y).
   { rewrite <- Z0, <- Y. destruct t as [[p q] r]. unfold B.value,E.mix,slope.
     rewrite !plus_IZR,!mult_IZR. ring. }
   rewrite X in PX. rewrite Y in PY. rewrite Z0 in PZ. rewrite O in A.
   unfold out in Q. rewrite !orb_true_iff,!Z.ltb_lt in Q.
   destruct Q as [[[[[[[Q|Q]|Q]|Q]|Q]|Q]|Q]|Q]; [apply Z.leb_le in Q; lia| | | | | | |];
     apply IZR_lt in Q; exfalso; lra.
 - apply existsb_exists in Q. destruct Q as (k&K&Q). apply Z.eqb_eq in Q. subst i.
   destruct K as [<- | [<- | [<- | [<- | []]]]];
     [rewrite G in T|rewrite H in T|rewrite J in T|rewrite W in T];
     refine (platform _ _ _ _ _ _ F0 _ T P); unfold ledge; simpl; tauto.
Qed.

Local Open Scope Z_scope.
Definition slot k := 16*k-65536.
Definition coord k a c :=
 match Rail1177.scaled a with
 | None => false
 | Some s =>
  (1000*s <=? -598*67108864) &&
  ((slot k <? -19472) || (-13306 <? slot k) || (100*s <=? -95*67108864)) &&
  match Rail1177.scaled c with
  | None => K.small c && (100*s <=? -95*67108864) &&
    ((-16384 <? slot k) || negb (Float32.cmp Clt (single_int 0) c)) &&
    ((slot k <? -16384) || negb (Float32.cmp Clt c (single_int 0)))
  | Some t =>
    (-801*67108864 <=? 1000*t) &&
    ((-16384 <? slot k) || (10*(2*s+t) <=? -19*67108864)) &&
    ((slot k <? -16384) || (10*(2*s-t) <=? -19*67108864))
  end
 end.
Fixpoint scan k (l:list (init_data*init_data)) :=
 match l with
 | [] => true
 | p::r => ((slot k <? -26064) || (-8192 <? slot k) ||
       match p with (Init_float32 a,Init_float32 c) => coord k a c | _ => false end)
       && scan (k+1) r
 end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick k l j a c :
 scan k l = true -> nth_error l j = Some (Init_float32 a, Init_float32 c) ->
 -26064 <= slot (k+Z.of_nat j) <= -8192 -> coord (k+Z.of_nat j) a c = true.
Proof.
 revert k j. induction l as [|p r IH]; intros k [|j] S H G; try discriminate.
 - inversion H; subst p. simpl in S. apply andb_true_iff in S as [S _].
   rewrite Z.add_0_r in G |- *. rewrite !orb_true_iff, !Z.ltb_lt in S. intuition lia.
 - apply andb_true_iff in S as [_ S].
   replace (k+Z.of_nat (Datatypes.S j)) with (k+1+Z.of_nat j) in * by lia.
   exact (IH _ _ S H G).
Qed.

Local Open Scope R_scope.
(** Three projections of the displacement relative to the heading of
    the first post-bounce update. Every projection has platform width
    at most 1228 in double units. *)
Definition progress (o:Z) v x z :=
 -v <= x <= -598/1000*v /\ -801/1000*v <= z <= v /\
 ((o <= -17923)%Z -> 2*x+z <= -19/10*v) /\
 ((-17923<=o<= -14845)%Z -> 2*x <= -19/10*v) /\
 ((-14845<=o)%Z -> 2*x-z <= -19/10*v).

Lemma unit_progress table o y a c : K.tables table -> scan 0 (F.dirs table) = true ->
 K.lookup table y a c -> (-26052 <= y <= -8193)%Z -> (Z.abs (y-o) <= 1539)%Z ->
 progress o 1 (real32 a) (real32 c).
Proof.
 intros T S L Y O. destruct (T _ _ _ L) as [_ [X [C [V _]]]].
 set (k:=slot (0+Z.of_nat (RoryCosine.bin y))).
 assert (A:(-26064 <= k <= y /\ y-15<=k)%Z).
 { unfold k,slot,RoryCosine.bin. replace (y mod 65536)%Z with (y+65536)%Z
     by (pose proof (Z.div_mod y 65536 ltac:(lia)); pose proof (Z.mod_pos_bound y 65536 ltac:(lia)); lia).
   rewrite Z2Nat.id by (apply Z.div_pos;lia).
   pose proof (Z.div_mod (y+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (y+65536) 16 ltac:(lia)). lia. }
 assert (W:(y>= -16384 -> k>= -16384)%Z) by (unfold k,slot in *;lia).
 assert (B0:(y>= -19462 -> k>= -19472)%Z) by (unfold k,slot in *;lia).
 pose proof (pick _ _ _ _ _ S L ltac:(fold k;lia)) as D.
 unfold coord in D. fold k in D. destruct (Rail1177.scaled a) as [s|] eqn:M; [|discriminate].
 apply andb_true_iff in D as [D H].
 rewrite andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.ltb_lt in D.
 destruct D as [D P]. apply IZR_le in D. rewrite !mult_IZR in D.
 pose proof (Rail1177.scaled_exact _ _ M) as SA.
 assert (Mid:(-17923<=o<= -14845)%Z -> 2*real32 a <= -19/10*1).
 { intro I. destruct P as [[P|P]|P]; [lia|lia|].
   apply IZR_le in P. rewrite !mult_IZR in P. lra. }
 unfold progress. destruct (Rail1177.scaled c) as [v|] eqn:U.
 - rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le,!Z.ltb_lt in H.
   destruct H as [[J G] R]. apply IZR_le in J. rewrite !mult_IZR in J.
   pose proof (Rail1177.scaled_exact _ _ U).
   split; [lra|]. split; [lra|]. split.
   + intro I. destruct G as [G|G]; [lia|]. apply IZR_le in G.
     rewrite !mult_IZR,plus_IZR,!mult_IZR in G. lra.
   + split; [exact Mid|]. intro I. destruct R as [R|R]; [lia|].
     apply IZR_le in R. rewrite !mult_IZR,minus_IZR,!mult_IZR in R. lra.
 - rewrite !andb_true_iff,!orb_true_iff,!negb_true_iff,Z.leb_le,!Z.ltb_lt in H.
   destruct H as [[[J G] R] H]. apply IZR_le in G. rewrite !mult_IZR in G.
   pose proof (K.tiny _ C J). destruct (exact_int 0 ltac:(lia)) as [Z0 F0].
   split; [lra|]. split; [lra|]. split.
   + intro I. destruct R as [R|R]; [lia|]. pose proof (F.no_lt _ _ F0 C R). lra.
   + split; [exact Mid|]. intro I. destruct H as [H|H]; [lia|].
     pose proof (F.no_lt _ _ C F0 H). lra.
Qed.

Lemma add o s x z v a c :
 progress o s x z -> progress o 1 a c -> 0 <= v ->
 progress o (s+v) (x+v*a) (z+v*c).
Proof.
 intros [X [Z0 [J [U W]]]] [A [C0 [P [Q R]]]] V.
 unfold progress. split; [split;nra|]. split; [split;nra|].
 split; [intro H;specialize (J H);specialize (P H);nra|].
 split; [intro H;specialize (U H);specialize (Q H);nra|].
 intro H. specialize (W H). specialize (R H). nra.
Qed.

(** Count from the bounce. The projection depends only on the first yaw.
    Later changes are bounded via the same tick as the road proof. *)
Inductive flight (table:list init_data) (o:Z) : Z -> Z -> float32 -> R -> R -> R -> Prop :=
| first_step : forall b v u a c,
 (-24000 <= b <= -10245)%Z -> K.tick table b v o u -> K.lookup table o a c ->
 flight table o 1%Z o u (real32 u) (real32 u*real32 a) (real32 u*real32 c)
| more : forall n y v s x z w u a c,
 flight table o n y v s x z -> K.tick table y v w u -> K.lookup table w a c ->
 flight table o (n+1)%Z w u (s+real32 u) (x+real32 u*real32 a) (z+real32 u*real32 c).

Lemma path table o n y v s x z :
 K.result table -> scan 0 (F.dirs table) = true -> flight table o n y v s x z ->
 (n<=4)%Z -> (1<=n /\ -24000-513*n<=y<= -10245+513*n /\ Z.abs (y-o)<=513*(n-1))%Z /\
 progress o s x z.
Proof.
 intros [T [C L]] D H. induction H as [b v u a c B0 G Q|n y v s x z w u a c H IH G Q]; intro N.
 - destruct (C _ _ _ _ G) as [_ [V [J _]]]. split; [lia|].
   pose proof (unit_progress _ o _ _ _ T D Q ltac:(lia) ltac:(lia)) as P.
   assert (A:progress o 0 0 0) by (unfold progress;repeat split;intros;lra).
   pose proof (add _ _ _ _ _ _ _ A P V) as U. rewrite !Rplus_0_l in U. exact U.
 - destruct (IH ltac:(lia)) as [[I [Y O]] P].
   destruct (C _ _ _ _ G) as [_ [V [J _]]]. split; [lia|].
   exact (add _ _ _ _ _ _ _ P (unit_progress _ o _ _ _ T D Q ltac:(lia) ltac:(lia)) V).
Qed.

Lemma outside o s x z dx dz X Z0 :
 footprint x z -> progress o s dx dz -> 655<=s<=1116 ->
 -4<=X-x-dx<=4 -> -4<=Z0-z-dz<=4 -> ~footprint X Z0.
Proof.
 intros [A [B0 [C D]]] [E [F0 [L [M U]]]] V G H [J [Q [R T]]].
 destruct (Z_le_gt_dec o (-17923)).
 - specialize (L ltac:(lia)). lra.
 - destruct (Z_le_gt_dec o (-14845)).
   + specialize (M ltac:(lia)). lra.
   + specialize (U ltac:(lia)). lra.
Qed.

Definition result d table :=
 forall k t x y z o n w v s dx dz, ledge k -> face d k = Some t ->
 E.projected t x y z -> flight table o n w v s dx dz -> (n<=4)%Z ->
 (w < -8192)%Z /\
 (forall i u X Y Z0 h,
    655 <= s <= 1116 -> -4<=X-x-dx<=4 -> -4<=Z0-z-dz<=4 ->
    (0<=i<1126)%Z -> B.decode d i = Some u -> (0<B.y (normal u))%Z ->
    E.projected u X Y Z0 -> -3005<=h<= -2930 -> Y<=h+81 -> h-Y>501).

Lemma result_ok d table : faces d -> only d -> K.result table ->
 scan 0 (F.dirs table) = true -> result d table.
Proof.
 intros M O T S k t x y z o n w v s dx dz K0 G P L N.
 destruct (path _ _ _ _ _ _ _ _ T S L N) as [[J [A0 A1]] R].
 split; [lia|]. intros i u X Y Z0 h V H D I Q U E0 B0 C0.
 pose proof (platform _ _ _ _ _ _ M K0 G P) as B1.
 pose proof (outside _ _ _ _ _ _ _ _ B1 R V H D) as Out.
 destruct B1 as [W [Z1 _]]. destruct R as [X0 [Z2 _]].
 destruct (Rle_dec (h-Y) 501) as [A|A]; [|lra].
 exfalso. apply Out. exact (O _ _ _ _ _ I Q U E0 ltac:(lra) ltac:(lra) ltac:(lra)).
Qed.

Definition boundary := result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. split.
 - exact (result_ok _ _ faces_jp (only_ok _ faces_jp jp_links jp_floors) J jp_scan).
 - exact (result_ok _ _ faces_us (only_ok _ faces_us us_links us_floors) U us_scan).
Qed.
End RoryPlatform.
