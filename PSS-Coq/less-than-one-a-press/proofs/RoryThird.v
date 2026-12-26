(** Which third turn can follow the westward, positive-Z exit from 1188?
    Check the local supporting floors and the two signed direction-table
    ranges in both editions. The hypotheses concern points at particular
    wall queries. They do not assume a controller can reach the endpoints. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed T11Ground T11Facing EarlyGround Rail1177 Brake868 EastTurn SecondTurn.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
Import PSSMesh ListNotations.

Module RoryThird.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Local Open Scope Z_scope.

Definition rail : triangle :=
 ((1449,-2098,-4029),(1456,-1842,-2810),(1456,-1945,-2810)).
Definition endface : triangle :=
 ((1456,-1966,-2810),(1456,-1842,-2810),(1354,-1842,-2810)).
Definition post : triangle :=
 ((1456,-2343,-1719),(1405,-1421,-1719),(1456,-1443,-1719)).
Definition bend : triangle :=
 ((2251,-2190,-4813),(2085,-2129,-5586),(2085,-2231,-5586)).

Definition faces d :=
  face d 894 = Some endface /\ face d 1050 = Some rail /\
  face d 1188 = Some bend /\ face d 1690 = Some post.
Lemma jp_faces : faces E.jp. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma us_faces : faces E.us. Proof. vm_compute. repeat split; reflexivity. Qed.

Definition row d j :=
 match B.decode d (Z.of_nat j) with
 | None => false
 | Some t =>
   (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
   (B.high B.px t <=? 0) || (1456 <=? B.low B.px t) ||
   (B.high B.z t <=? -2810) || (-1719 <=? B.low B.z t)
 end.
Definition floors d := forallb (row d) (seq 0 1126).
Lemma jp_floors : floors E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_floors : floors E.us = true. Proof. vm_compute. reflexivity. Qed.

(** The calculator reports effective headings -5216 to -3264 inclusive.
    For backward travel, use the opposite table slot and negate BOTH
    components. No trigonometric symmetry assumption is needed. *)
(** The incidence guard also limits 1188 without a preceding 1193.
    Inputs use signed facings. Positive speed in the +X,-Z quadrant
    gives the first interval below, negative speed the second. *)
Definition angles d tab :=
 EastTurn.yaw d tab 1193 = Some (-1297) /\
 EastTurn.yaw d tab 1188 = Some (-14177).
Lemma guards n a b : SecondTurn.turns n a b ->
 -32768 <= b <= 32767 /\ (exists i, b = 2*n-a+65536*i) /\
 (forall k, ~ (10922 <= Z.abs (n-b+65536*k) <= 21845)).
Proof.
 intros [G B]. unfold SecondTurn.passes in G.
 unfold SecondTurn.bounce, EastTurn.turn in B.
 destruct (SecondTurn.short_spec (n-(a-n))) as [D [i I]].
 destruct (SecondTurn.short_spec (n-a)) as [R0 [j J]].
 split; [lia|]. split; [exists i; lia|].
 intros k A. apply G.
 assert (H : SecondTurn.short (n-a) + (n-b+65536*k) = 65536*(j-i+k)) by lia.
 lia.
Qed.
Definition pair_angles :=
 forall a m b, SecondTurn.turns (-1297) a m -> SecondTurn.turns (-14177) m b ->
 (16384 <= a <= 32767 -> -5211 <= b <= -3256) /\
 (-16384 <= a < 0 -> 27558 <= b <= 29513).
Lemma pair_ok : pair_angles.
Proof.
 intros a m b A B0. destruct (guards _ _ _ A) as [H [ [i I] U]].
 destruct (guards _ _ _ B0) as [K [[j J] V]].
 destruct A as [F0 _]. unfold SecondTurn.passes in F0.
 destruct (SecondTurn.short_spec (-1297-a)) as [R0 [l L]].
 pose proof (V 0). pose proof (V 1).
 assert (D : b = a-25760+65536*(j-i)) by lia.
 split; intro Q; lia.
Qed.
Definition bend_angles :=
 forall a b, SecondTurn.turns (-14177) a b ->
 (-16384 <= b < 0 -> b <= -3256) /\
 (16384 <= b <= 32767 -> b <= 29513).
Lemma bend_ok : bend_angles.
Proof.
 intros a b T. destruct (guards _ _ _ T) as [_ [_ G]].
 pose proof (G 0). pose proof (G 1). split; intro B0; lia.
Qed.

Definition window k :=
 ((1722 <=? k) && (k <=? 1844)) || ((3770 <=? k) && (k <=? 3892)).
Definition orient k a := if k <? 2048 then -a else a.
Definition check k (p : init_data * init_data) :=
 match p with
 | (Init_float32 a, Init_float32 c) =>
   match Rail1177.scaled a, Rail1177.scaled c with
   | Some x, Some z =>
     let u := orient k x in let v := orient k z in
     (-12*67108864 <=? 25*u) && (7*67108864 <=? 8*v) &&
     (v <=? 67108864) && (25*u + 8*v <=? 0)
   | _,_ => false
   end
 | _ => false
 end.
Fixpoint scan k (table:list (init_data * init_data)) :=
 match table with
 | [] => true
 | p::r => (negb (window k) || check k p) && scan (k+1) r
 end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma scanned d i k p :
 scan k d = true -> nth_error d i = Some p ->
 window (k + Z.of_nat i) = true -> check (k + Z.of_nat i) p = true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T W; try discriminate.
 - simpl in T. inversion T; subst q. rewrite Z.add_0_r in W |- *.
   apply andb_true_iff in H as [H _]. rewrite W in H. exact H.
 - apply andb_true_iff in H as [_ H].
   replace (k + Z.of_nat (S i)) with (k+1+Z.of_nat i) in W |- * by lia.
   exact (IH _ _ H T W).
Qed.

Local Open Scope R_scope.
Definition signed k a := if (k <? 2048)%Z then -real32 a else real32 a.
Definition direction table x z :=
 exists i a c, window (Z.of_nat i) = true /\
 nth_error (F.dirs table) i = Some (Init_float32 a, Init_float32 c) /\
 x = signed (Z.of_nat i) a /\ z = signed (Z.of_nat i) c.

Lemma component k a n : Rail1177.scaled a = Some n ->
 signed k a = IZR (orient k n) / 67108864.
Proof.
 intro H. unfold signed, orient. rewrite (Rail1177.scaled_exact _ _ H).
 destruct (k <? 2048)%Z; [rewrite opp_IZR; lra|reflexivity].
Qed.
Definition limits table := forall x z, direction table x z ->
 -12/25 <= x /\ 7/8 <= z <= 1 /\ 25*x + 8*z <= 0.
Lemma limits_ok table : scan 0 (F.dirs table) = true -> limits table.
Proof.
 intros H x z (i&a&c&W&T&X&Z0). subst x z.
 pose proof (scanned _ _ _ _ H T W) as L. rewrite Z.add_0_l in L.
 unfold check in L. destruct (Rail1177.scaled a) as [u|] eqn:U; [|discriminate].
 destruct (Rail1177.scaled c) as [v|] eqn:V; [|discriminate].
 rewrite !andb_true_iff, !Z.leb_le in L. destruct L as [[[A B0] C] D].
 apply IZR_le in A,B0,C,D. rewrite plus_IZR in D.
 rewrite !mult_IZR in A,B0,D.
 rewrite (component _ _ _ U), (component _ _ _ V). repeat split; lra.
Qed.

Definition live d x y z :=
 exists i t, (0 <= i < 1126)%Z /\ B.decode d i = Some t /\
 (0 < B.y (normal t))%Z /\ E.projected t x y z /\ -8191 < y.
Lemma support d : floors d = true -> forall x y z, live d x y z ->
 0 < x -> -2810 < z < -1719 -> 1456 <= x.
Proof.
 intros F0 x y z (i&t&I&T&U&(a&b&c&A&B0&C&S&X&Y&Z0)&L) P Q.
 unfold floors in F0. rewrite forallb_forall in F0.
 specialize (F0 (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold row in F0. rewrite Z2Nat.id in F0 by lia. rewrite T in F0.
 rewrite !orb_true_iff, !Z.leb_le in F0.
 pose proof (B.linear_bounds B.px t _ _ _ A B0 C S) as HX.
 pose proof (B.linear_bounds B.y t _ _ _ A B0 C S) as HY.
 pose proof (B.linear_bounds B.z t _ _ _ A B0 C S) as HZ.
 change (B.value B.px t a b c = x) in X.
 change (B.value B.y t a b c = y) in Y.
 change (B.value B.z t a b c = z) in Z0.
 rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 destruct F0 as [[[[[D|D]|D]|D]|D]|D]; [lia|..]; apply IZR_le in D; lra.
Qed.

(** A wall test projects onto the wall along Z. This is a bound on the X
    of that probe. Its Z can still be up to a wall radius from the face. *)
Definition horizontal d k x :=
 exists t, face d k = Some t /\
   IZR (B.low B.px t) <= x <= IZR (B.high B.px t).
Definition edge d := forall k x ix iy iz,
  (k = 894 \/ k = 1690)%Z -> horizontal d k x ->
  ix <= x < ix+1 -> -2810 < iz < -1719 ->
  live d ix iy iz -> x = 1456.
Lemma edge_ok d : faces d -> floors d = true -> edge d.
Proof.
 intros [A [_ [_ P]]] F0 k x ix iy iz K (t&T&R) I Z0 L.
 assert (H : 1354 <= x <= 1456).
 { destruct K as [K|K]; subst k.
   - rewrite A in T. inversion T; subst t. exact R.
   - rewrite P in T. inversion T; subst t.
     change (1405 <= x <= 1456) in R. lra. }
 pose proof (support _ F0 _ _ _ L ltac:(lra) Z0). lra.
Qed.

(** For an ordinary quarter, scale is speed magnitude times the floor's
    vertical normal divided by four. Allow up to half a unit of adverse
    X error and half a unit either way on Z before the upper probe.
    At 240..400 and normal Y >= .97 the scale is within [58,100].
    A probe in 894's band requires the PREVIOUS point to be less than
    49.5 X units from the plane of 1050, in its Z span. *)
Definition near_plane (t:triangle) (x z:R) :=
 let nx := IZR (B.px (normal t)) in
 let nz := IZR (B.z (normal t)) in
 let a := fst (fst t) in
 let e := nx*(x-IZR (B.px a)) + nz*(z-IZR (B.z a)) in
 -(99/2)*nx < e < (99/2)*nx.
Definition front d table := forall x z u v a b scale t,
 direction table a b -> 58 <= scale <= 100 ->
 x + scale*a - 1/2 <= u ->
 z + scale*b - 1/2 <= v <= z + scale*b + 1/2 ->
 horizontal d 894 u -> -286001/100 <= v <= -275999/100 ->
 1455 <= x -> face d 1050 = Some t ->
 x < 1505 /\ -2961 < z < -2810 /\ near_plane t x z.

Lemma front_ok d table : faces d -> limits table -> front d table.
Proof.
 intros [A [R _]] L x z u v a b s t D S X Z0 (f&F0&U) V P T.
 rewrite R in T. inversion T; subst t. rewrite A in F0. inversion F0; subst f.
 change (1354 <= u <= 1456) in U.
 destruct (L _ _ D) as [H [[K M] _]].
 assert (Hx : -48 <= s*a) by nra.
 assert (Hz : 203/4 <= s*b <= 100) by nra.
 assert (I : x <= 1504+1/2) by lra.
 assert (J : -2961 < z < -2810) by lra.
 split; [lra|]. split; [exact J|].
 change (-(99/2)*125557 < 125557*(x-1449)+(-721)*(z-(-4029)) <
          (99/2)*125557).
 lra.
Qed.

(** For the POST alone, the same obstruction extends to all the
    steeper westward exits of 1188, even when the previous turn differs.
    Here a bound on sine alone suffices. *)
Local Open Scope Z_scope.
Definition steep k :=
 ((1024 <=? k) && (k <=? 1721)) || ((3072 <=? k) && (k <=? 3769)).
Definition west k (p:init_data * init_data) :=
 match fst p with
 | Init_float32 a =>
   match Rail1177.scaled a with
   | Some x => 25*orient k x <=? -8*67108864
   | None => false end
 | _ => false end.
Fixpoint steep_scan k (t:list (init_data*init_data)) :=
 match t with
 | [] => true
 | p::r => (negb (steep k) || west k p) && steep_scan (k+1) r
 end.
Lemma steep_jp : steep_scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma steep_us : steep_scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma west_ok d i k p :
 steep_scan k d = true -> nth_error d i = Some p ->
 steep (k + Z.of_nat i) = true -> west (k + Z.of_nat i) p = true.
Proof.
 revert k i. induction d as [|q r IH]; intros k [|i] H T W; try discriminate.
 - simpl in T. inversion T; subst q. rewrite Z.add_0_r in W |- *.
   apply andb_true_iff in H as [H _]. rewrite W in H. exact H.
 - apply andb_true_iff in H as [_ H].
   replace (k + Z.of_nat (S i)) with (k+1+Z.of_nat i) in W |- * by lia.
   exact (IH _ _ H T W).
Qed.

Definition slot b := (if b <? 0 then 65536+b else b)/16.
Definition bins :=
 (forall a m b, SecondTurn.turns (-1297) a m -> SecondTurn.turns (-14177) m b ->
   (16384 <= a <= 32767 \/ -16384 <= a < 0) -> window (slot b) = true) /\
 (forall a b, SecondTurn.turns (-14177) a b ->
   (-16384 <= b < 0 \/ 16384 <= b <= 32767) ->
   window (slot b) = true \/ steep (slot b) = true).
Lemma bins_ok : bins.
Proof.
 split.
 - intros a m b A B0 H. destruct (pair_ok _ _ _ A B0) as [J K].
   unfold window, slot. rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le.
   pose proof (Z.div_mod (65536+b) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (65536+b) 16 ltac:(lia)).
   pose proof (Z.div_mod b 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound b 16 ltac:(lia)).
   destruct (b <? 0) eqn:C; [apply Z.ltb_lt in C|apply Z.ltb_ge in C]; lia.
 - intros a b A H. destruct (bend_ok _ _ A) as [J K].
   unfold window, steep, slot. rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le.
   pose proof (Z.div_mod (65536+b) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (65536+b) 16 ltac:(lia)).
   pose proof (Z.div_mod b 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound b 16 ltac:(lia)).
   destruct (b <? 0) eqn:C; [apply Z.ltb_lt in C|apply Z.ltb_ge in C]; lia.
Qed.

Local Open Scope R_scope.
Definition wider table x z := direction table x z \/
 exists i a c, steep (Z.of_nat i) = true /\
 nth_error (F.dirs table) i = Some (Init_float32 a, Init_float32 c) /\
 x = signed (Z.of_nat i) a /\ z = signed (Z.of_nat i) c.
Definition west_ratio table := forall a b, wider table a b -> 25*a+8*b <= 0.
Lemma west_ratio_ok table : limits table -> F.complete table = true ->
 steep_scan 0 (F.dirs table) = true -> west_ratio table.
Proof.
 intros L C S x z [D|(i&a&c&W&T&X&Z0)].
 - exact (proj2 (proj2 (L _ _ D))).
 - subst x z.
   destruct (F.entry_data F.road_boxes _ _ _ C (nth_error_In _ _ T)
    (or_introl eq_refl)) as [_ [B0 _]].
   apply F.unit in B0 as [_ Y].
   pose proof (west_ok _ _ _ _ S T W) as U. rewrite Z.add_0_l in U.
   change (match Rail1177.scaled a with
    | Some t => (25*orient (Z.of_nat i) t <=? -8*67108864)%Z
    | None => false end = true) in U.
   destruct (Rail1177.scaled a) as [t|] eqn:Q; [|discriminate].
   apply Z.leb_le in U. apply IZR_le in U. rewrite !mult_IZR in U.
   rewrite (component _ _ _ Q).
   assert (K : signed (Z.of_nat i) c <= 1).
   { unfold signed. destruct (Z.of_nat i <? 2048)%Z; lra. }
   lra.
Qed.

(** Net uncorrected travel. Different permitted direction bins and
    nonnegative lengths may be chosen for each term. *)
Inductive travel table : R -> R -> Prop :=
| still : travel table 0 0
| more : forall dx dz a b s, travel table dx dz ->
    wider table a b -> 0 <= s -> travel table (dx+s*a) (dz+s*b).
Lemma ratio table : west_ratio table -> forall dx dz, travel table dx dz ->
 25*dx+8*dz <= 0.
Proof.
 intros L dx dz T. induction T as [|x z a b s T IH D S]; [lra|].
 pose proof (L _ _ D). nra.
Qed.

(** Two allowances for the remainder of a run. Ex and Ez count ALL
    motion outside the projected terms, including rounding and pushes.
    The first box includes the bend's vertex extrema with one unit to
    spare. The second is a generous restart east of the end of the rail.
    Either budget leaves the probe west of the post even at Z -1770. *)
Definition misses_post d table := forall x z dx dz ex0 ez0 u v,
 travel table dx dz ->
 u = x+dx+ex0 -> v = z+dz+ez0 ->
 ((x <= 2252 /\ z <= -4812 /\ ex0+8/25*ez0 <= 125) \/
  (x <= 1607 /\ z <= -2659 /\ ex0+8/25*ez0 <= 80)) ->
 -1770 <= v -> ~ horizontal d 1690 u.
Lemma post_ok d table : faces d -> west_ratio table -> misses_post d table.
Proof.
 intros [_ [_ [_ P]]] L x z dx dz ex0 ez0 u v T X Z0 B0 H (t&M&K).
 rewrite P in M. inversion M; subst t.
 change (1405 <= u <= 1456) in K.
 pose proof (ratio _ L _ _ T). destruct B0 as [B0|B0]; lra.
Qed.

Definition result d table :=
 faces d /\ limits table /\ west_ratio table /\ edge d /\ front d table /\ misses_post d table /\
 (forall x y z, 0 < x < 1456 -> -2810 < z < -1719 -> ~live d x y z).
Lemma result_ok d table : faces d -> floors d = true ->
 scan 0 (F.dirs table) = true -> F.complete table = true ->
 steep_scan 0 (F.dirs table) = true -> result d table.
Proof.
 intros A B0 C D S. pose proof (limits_ok _ C) as L.
 pose proof (west_ratio_ok _ L D S) as R0.
 split; [exact A|]. split; [exact L|]. split; [exact R0|].
 split; [exact (edge_ok _ A B0)|].
 split; [exact (front_ok _ _ A L)|]. split; [exact (post_ok _ _ A R0)|].
 intros x y z [H K] Z0 P. pose proof (support _ B0 _ _ _ P H Z0). lra.
Qed.
Definition boundary :=
 angles E.jp (gvar_init jp_math_util.v_gArctanTable) /\
 angles E.us (gvar_init us_math_util.v_gArctanTable) /\
 pair_angles /\ bend_angles /\ bins /\ result E.jp F.jp /\ result E.us F.us.
Theorem checked : boundary.
Proof.
 split; [split; vm_compute; reflexivity|]. split; [split; vm_compute; reflexivity|].
 split; [exact pair_ok|]. split; [exact bend_ok|]. split; [exact bins_ok|].
 exact (conj (result_ok _ _ jp_faces jp_floors jp_scan F.jp_ok steep_jp)
   (result_ok _ _ us_faces us_floors us_scan F.us_ok steep_us)).
Qed.
End RoryThird.
