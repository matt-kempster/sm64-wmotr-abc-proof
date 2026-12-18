(** The complete footprint of floor 1510 and both inner triangles.
    All minima concern a single direct quarter, not pickup reachability. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Core Binary.
From compcert Require Import AST Clight Cop Ctypes Floats Integers.
From LessThanOneAPress.Generated Require us_surface_collision jp_surface_collision.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Source RailGate Mesh FloorWindow GroundSource
  GroundSpeed AxisSpeed FrontData SlideSpeed ChargeLimit T11Ground T11Pair
  T11Post T11Facing.

Module T11Floor.
Import T11Ground T11Facing.
Local Open Scope Z_scope.
Definition road : PSSMesh.triangle :=
  ((1375,-2280,-5309),(1142,-2369,-5755),(993,-2369,-5614)).
Definition geometry d :=
  PSSMesh.face d 1510 = Some road /\
  PSSMesh.face d 1037 = Some ((993,-2369,-5614),(993,-2267,-5614),(1280,-2177,-5272)) /\
  PSSMesh.face d 1038 = Some ((656,-2459,-5798),(993,-2267,-5614),(993,-2369,-5614)) /\
  FrontData.coefficients d 1037 (word 1061427576) (word 3206844450) (word 3314060221) = true /\
  FrontData.coefficients d 1038 T11Pair.ix T11Pair.iz T11Pair.inner_origin = true.

Definition short_cast (dst src : ident) (s : statement) :=
  match s with
  | Sset d (Ecast (Ecast (Etempvar p (Tfloat F32 _))
                (Tint I16 Signed _)) (Tint I16 Signed _)) =>
      Pos.eqb d dst && Pos.eqb p src
  | _ => false
  end.
Definition height_code (height x z nx ny nz oo : ident) (s : statement) :=
  match s with
  | Sset h (Ebinop Odiv
      (Eunop Oneg (Ebinop Oadd
        (Ebinop Oadd (Ebinop Omul (Etempvar a _) (Etempvar b _) _)
                     (Ebinop Omul (Etempvar c _) (Etempvar d _) _) _)
        (Etempvar e _) _) _) (Etempvar f _) _) =>
    Pos.eqb h height && Pos.eqb a x && Pos.eqb b nx && Pos.eqb c nz &&
    Pos.eqb d z && Pos.eqb e oo && Pos.eqb f ny
  | _ => false
  end.
Module US.
Import us_surface_collision.
Definition code :=
  occurs (short_cast _x _xPos) (fn_body f_find_floor) &&
  occurs (short_cast _z _zPos) (fn_body f_find_floor) &&
  occurs (height_code _height _x _z _nx _ny _nz _oo) (fn_body f_find_floor_from_list).
End US.
Module JP.
Import jp_surface_collision.
Definition code :=
  occurs (short_cast _x _xPos) (fn_body f_find_floor) &&
  occurs (short_cast _z _zPos) (fn_body f_find_floor) &&
  occurs (height_code _height _x _z _nx _ny _nz _oo) (fn_body f_find_floor_from_list).
End JP.

Definition height (x z : Z) :=
  let '(a,b,c) := PSSMesh.normal road in
  let fac := FrontData.fac road in
  let i := FrontData.mul_i fac a in
  let j := FrontData.mul_i fac b in
  let k := FrontData.mul_i fac c in
  let origin := Float32.neg (Float32.add
    (Float32.add (FrontData.mul_i i 1375) (FrontData.mul_i j (-2280)))
    (FrontData.mul_i k (-5309))) in
  Float32.div (Float32.neg (Float32.add (Float32.add
    (Float32.mul (single_int x) i) (FrontData.mul_i k z)) origin)) j.

Lemma corners :
  US.code = true /\ JP.code = true /\
  FrontData.same (height 993 (-5614)) (word 3306426369) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.


Local Open Scope R_scope.
Definition index (x:float32) := Ztrunc (real32 x).
Definition on_floor p q := PSSWindow.passes (index p) (index q) road.

Lemma index_bounds p : finite_position p -> (-7000 <= index p <= 7000)%Z.
Proof.
  intros [F [A B]]. unfold index.
  change (IZR (-7000) <= real32 p) in A.
  change (real32 p <= IZR 7000) in B.
  apply Ztrunc_le in A. apply Ztrunc_le in B.
  rewrite Ztrunc_IZR in A,B. lia.
Qed.

Local Transparent Float32.to_int.
Lemma conversion p : finite_position p ->
  Float32.to_int p = Some (Int.repr (index p)) /\
  (-32768 <= index p <= 32767)%Z.
Proof.
  intros P. pose proof (index_bounds _ P) as B.
  split; [|lia]. destruct P as [F _].
  unfold Float32.to_int. rewrite IEEE754_extra.ZofB_range_correct.
  cbv zeta. fold (real32 p). fold (index p).
  assert (L : (Int.min_signed <=? index p)%Z = true).
  { apply Z.leb_le. change (-2147483648 <= index p)%Z. lia. }
  assert (R : (index p <=? Int.max_signed)%Z = true).
  { apply Z.leb_le. change (index p <= 2147483647)%Z. lia. }
  unfold finite32 in F. rewrite F, L, R. reflexivity.
Qed.

Lemma fits x z : (-7000 <= x <= 7000)%Z -> (-7000 <= z <= 7000)%Z ->
  PSSWindow.fits x z road.
Proof. intros. cbv [PSSWindow.fits road PSSWindow.det]. lia. Qed.

Lemma lattice x z : PSSWindow.passes x z road ->
  (993 <= x /\ (x < 995 -> -5615 <= z <= -5614))%Z.
Proof.
  cbv [PSSWindow.passes road PSSWindow.det]. intros. split; [lia|]. intro. lia.
Qed.

Lemma slot p q : on_floor p q -> real32 p < 995 ->
  993 <= real32 p /\ real32 q <= -5614 /\
  (993 <= index p <= 994)%Z /\ (-5615 <= index q <= -5614)%Z.
Proof.
  intros H U. destruct (lattice _ _ H) as [L R].
  assert (X : 0 <= real32 p).
  { apply Rnot_lt_le. intro T.
    pose proof (Ztrunc_le _ (IZR 0) (Rlt_le _ _ T)) as D.
    rewrite Ztrunc_IZR in D. unfold index in L. lia. }
  assert (E : IZR (index p) <= real32 p).
  { unfold index. rewrite Ztrunc_floor by exact X. apply Zfloor_lb. }
  assert (J : (index p < 995)%Z) by (apply lt_IZR; lra).
  specialize (R J).
  assert (Zs : real32 q <= 0).
  { apply Rnot_lt_le. intro T.
    pose proof (Ztrunc_le (IZR 0) _ (Rlt_le _ _ T)) as D.
    rewrite Ztrunc_IZR in D. unfold index in R. lia. }
  assert (W : real32 q <= IZR (index q)).
  { unfold index. rewrite Ztrunc_ceil by exact Zs. apply Zceil_ub. }
  pose proof (IZR_le _ _ L). pose proof (IZR_le _ _ (proj2 R)).
  split; [lra|]. split; [lra|]. split; lia.
Qed.

Lemma near p vx : finite_position p -> small_speed vx -> -307 <= real32 vx ->
  Float32.cmp Clt (single_int 919) (coord p vx) = false -> real32 p < 995.
Proof.
  intros P V L C.
  destruct (coordinate _ _ P V) as [F A].
  destruct (exact_int 919 ltac:(lia)) as [R9 F9].
  apply (no_lt _ _ F9 F) in C.
  unfold expected, err, rate in A. lra.
Qed.

(** Guard the starting point itself against the two upper wall
    projections at the mouth. Margin is measured at the current floor
    height. A previous wall query need not have used this height. *)
Definition side_x := word 1061427576.
Definition side_z := word 3206844450.
Definition side_o := word 3314060221.
Definition side_distance x z :=
  Float32.add (Float32.add (Float32.mul side_x x) (Float32.mul side_z z)) side_o.

Definition in_radius d :=
  negb (Float32.cmp Clt d (single_int (-50)) || Float32.cmp Clt (single_int 50) d).
Definition inner_test p q h :=
  let y := Float32.add h (single_int 60) in
  in_radius (T11Pair.inner_distance p q) &&
  T11Pair.band y (-2459) (-2267) &&
  T11Pair.edge false p y 656 (-2459) 993 (-2267) &&
  T11Pair.edge false p y 993 (-2267) 993 (-2369) &&
  T11Pair.edge false p y 993 (-2369) 656 (-2459).
Definition side_test p q h :=
  let y := Float32.add h (single_int 60) in
  let u := Float32.neg q in
  in_radius (side_distance p q) &&
  T11Pair.band y (-2369) (-2177) &&
  T11Pair.edge true u y 5614 (-2369) 5614 (-2267) &&
  T11Pair.edge true u y 5614 (-2267) 5272 (-2177) &&
  T11Pair.edge true u y 5272 (-2177) 5614 (-2369).
Definition clear p q h := inner_test p q h = false /\ side_test p q h = false.
Definition start (clean:bool) p q h :=
  on_floor p q /\ h = height (index p) (index q) /\
  (clean = true -> clear p q h).

Lemma same_real p q : finite32 p -> finite32 q ->
  real32 p <> 0 -> real32 p = real32 q -> p = q.
Proof.
  intros P Q N E. apply B2R_inj; [| |exact E].
  - destruct p; try reflexivity; try discriminate; exfalso; apply N; reflexivity.
  - rewrite E in N. destruct q; try reflexivity; try discriminate; exfalso; apply N; reflexivity.
Qed.

Lemma band50 t : finite32 t -> -50 <= real32 t <= 50 ->
    in_radius t = true.
Proof.
  intros F B. destruct (exact_int (-50) ltac:(lia)) as [R1 F1].
  destruct (exact_int 50 ltac:(lia)) as [R2 F2].
  unfold in_radius. rewrite negb_true_iff, orb_false_iff.
  split; apply not_true_is_false; intro H.
  - apply (proj1 (lt_float _ _ F F1)) in H. lra.
  - change (Float32.cmp Clt (single_int 50) t = true) in H.
    apply (proj1 (lt_float _ _ F2 F)) in H. lra.
Qed.

Lemma strip a b o p q :
  finite32 a -> finite32 b -> finite32 o -> finite32 p -> finite32 q ->
  -1000 <= real32 a * real32 p <= 1000 ->
  -6000 <= real32 b * real32 q <= 6000 ->
  -49 <= real32 a * real32 p + real32 b * real32 q + real32 o <= 49 ->
  in_radius (Float32.add (Float32.add (Float32.mul a p) (Float32.mul b q)) o) = true.
Proof.
  intros A B O P Q X Zs R.
  destruct (mul13 a p A P ltac:(lra)) as [F [_ M]].
  destruct (mul13 b q B Q ltac:(lra)) as [G [_ N]].
  destruct (plus13 _ _ F G ltac:(lra)) as [T [_ L]].
  destruct (plus13 _ _ T O ltac:(lra)) as [U [_ K]].
  apply band50; auto; lra.
Qed.
Lemma strips p q : finite32 p -> finite32 q ->
  993 <= real32 p < 995 -> -5616 < real32 q <= -5614 ->
  in_radius (T11Pair.inner_distance p q) = true /\
  in_radius (side_distance p q) = true.
Proof.
  intros P Q X Zs.
  assert (I : real32 T11Pair.ix = 16079855/33554432) by reflexivity.
  assert (J : real32 T11Pair.iz = -14725302/16777216) by reflexivity.
  assert (K : real32 T11Pair.inner_origin = -11065856/2048) by reflexivity.
  assert (A : real32 side_x = 12851576/16777216) by reflexivity.
  assert (B : real32 side_z = -10784802/16777216) by reflexivity.
  assert (C : real32 side_o = -8948669/2048) by reflexivity.
  split; apply strip; try assumption; try solve [vm_compute; reflexivity];
    rewrite ?I,?J,?K,?A,?B,?C; lra.
Qed.

Definition px (c:bool) := if c then word 1148731393 else single_int 993.
Definition pz (c:bool) := if c then word 3316609025 else single_int (-5614).

Lemma strict p q h : finite_position p -> finite_position q ->
  start true p q h -> real32 p < 995 -> 993 < real32 p /\ real32 q < -5614.
Proof.
  intros [P _] [Q _] [H [E C]] U.
  destruct (slot _ _ H U) as [L [R [X Zs]]].
  destruct (C eq_refl) as [I S].
  assert (W : -5616 < real32 q).
  { pose proof (IZR_le _ _ (proj1 Zs)) as T.
    unfold index in T. rewrite Ztrunc_ceil in T by lra.
    pose proof (Zceil_lb (real32 q)). lra. }
  destruct (strips _ _ P Q ltac:(lra) ltac:(lra)) as [B D].
  unfold inner_test in I. unfold side_test in S. cbv zeta in I,S.
  rewrite B, E in I. rewrite D, E in S.
  split.
  - apply Rnot_le_lt. intro A.
    destruct (exact_int 993 ltac:(lia)) as [Y F].
    assert (J : index p = 993%Z).
    { unfold index. rewrite (same_real _ _ P F ltac:(lra) ltac:(lra)),Y.
      apply Ztrunc_IZR. }
    rewrite J,(same_real _ _ P F ltac:(lra) ltac:(lra)) in I.
    assert (K : index q = (-5615)%Z \/ index q = (-5614)%Z) by lia.
    destruct K as [K|K]; rewrite K in I; vm_compute in I; discriminate.
  - apply Rnot_le_lt. intro A.
    destruct (exact_int (-5614) ltac:(lia)) as [Y F].
    assert (J : index q = (-5614)%Z).
    { unfold index. rewrite (same_real _ _ Q F ltac:(lra) ltac:(lra)),Y.
      apply Ztrunc_IZR. }
    rewrite J,(same_real _ _ Q F ltac:(lra) ltac:(lra)) in S.
    assert (K : index p = 993%Z \/ index p = 994%Z) by lia.
    destruct K as [K|K]; rewrite K in S; vm_compute in S; discriminate.
Qed.

Lemma reduce c p q h : finite_position p -> finite_position q ->
  start c p q h -> real32 p < 995 ->
  real32 (px c) <= real32 p /\ real32 q <= real32 (pz c).
Proof.
  intros P Q H U.
  destruct (exact_int 993 ltac:(lia)) as [A B].
  destruct (exact_int (-5614) ltac:(lia)) as [C D].
  destruct c; cbn [px pz].
  - destruct (strict _ _ _ P Q H U) as [X Zs].
    pose proof (PSSGround.successor _ p B ltac:(vm_compute; reflexivity) ltac:(lra)) as M.
    assert (K : real32 (PSSGround.following (single_int 993)) = real32 (word 1148731393))
      by reflexivity.
    destruct (exact_int 5614 ltac:(lia)) as [J F].
    assert (L : real32 (PSSGround.following (single_int 5614)) = 11497473 / 2048)
      by reflexivity.
    assert (N : real32 (word 3316609025) = -11497473 / 2048) by reflexivity.
    pose proof (PSSGround.successor _ (Float32.neg q) F ltac:(vm_compute; reflexivity)
      ltac:(rewrite neg_value; lra)) as R.
    rewrite neg_value in R. lra.
  - destruct (slot _ _ (proj1 H) U) as [X [Zs _]]. lra.
Qed.

Lemma index_check p n : finite32 p ->
  IEEE754_extra.ZofB 24 128 p = Some n -> index p = n.
Proof.
  unfold finite32. intros F B. rewrite IEEE754_extra.ZofB_correct, F in B.
  injection B. auto.
Qed.

Definition home := height 993 (-5614).
Lemma base c : finite_position (px c) /\ finite_position (pz c) /\
  finite_position home /\ start c (px c) (pz c) home.
Proof.
  assert (X : index (px c) = 993%Z) by
    (apply index_check; destruct c; vm_compute; reflexivity).
  assert (Zs : index (pz c) = (-5614)%Z) by
    (apply index_check; destruct c; vm_compute; reflexivity).
  unfold start,on_floor. rewrite X,Zs.
  split; [apply fpos; destruct c; vm_compute; reflexivity|].
  split; [apply fpos; destruct c; vm_compute; reflexivity|].
  split; [apply fpos; vm_compute; reflexivity|].
  split; [cbv [PSSWindow.passes PSSWindow.det road]; lia|].
  split; [reflexivity|]. intro H. subst. split; vm_compute; reflexivity.
Qed.

(** No input quadrant or prior heading appears in this bound. *)
Definition floor_bound clean exit d v :=
  forall p q h a b s, In (Init_float32 a,Init_float32 b) (dirs d) ->
    finite_position p -> finite_position q -> start clean p q h ->
    finite32 s ->
    target exit p q (Float32.mul a s) (Float32.mul b s) h ->
    real32 v <= Rabs (real32 s).

Lemma extend c exit d v : complete d = true -> real32 v <= 307 ->
  bound exit d (px c) (pz c) v -> floor_bound c exit d v.
Proof.
  intros D L B p q h a b s I P Q H S T.
  apply Rnot_lt_le. intro M.
  assert (R : -307 <= real32 s <= 307).
  { apply Rabs_le_inv. lra. }
  assert (A : small_speed s) by (split; [exact S|lra]).
  destruct (entry_data road_boxes _ _ _ D I (or_introl eq_refl)) as [Y _].
  destruct (unit _ Y) as [F Yb].
  destruct (product _ _ F Yb A) as [V E].
  assert (K : -307 <= real32 (Float32.mul a s)).
  { destruct (exact_int (-307) ltac:(lia)) as [G _].
    rewrite E, <- G, <- (rn_repr (single_int (-307))).
    apply rn_le. destruct (Rle_dec 0 (real32 s)); nra. }
  pose proof (proj1 T) as G. unfold T11Pair.pair in G. cbv zeta in G.
  do 10 (apply andb_true_iff in G as [G _]).
  unfold gate in G. rewrite negb_true_iff,orb_false_iff in G.
  destruct (reduce _ _ _ _ P Q H (near _ _ P V K (proj1 G))) as [U W].
  exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ M (B _ _ _ _ _ _ I P Q A U W T))).
Qed.

Definition facing d :=
  floor_bound false false d (word 1134099148) /\
  floor_bound true false d (word 1134099156) /\
  floor_bound false true d (word 1134101976) /\
  floor_bound true true d (word 1134101984).
Lemma all_facings d : complete d = true -> cases d -> facing d.
Proof.
  intros D [A [B [_ [C [_ E]]]]].
  unfold minimum_speed in A,B,C,E.
  unfold facing. repeat split; apply extend; try exact D;
    try solve [apply (below _ 307 ltac:(lia)); vm_compute; reflexivity].
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A))))))).
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 B))))))).
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 C))))))).
  - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 E))))))).
Qed.

Definition boundary :=
  US.code = true /\ JP.code = true /\
  geometry (gvar_init us_pss_collision.v_pss_seg7_collision) /\
  geometry (gvar_init jp_pss_collision.v_pss_seg7_collision) /\
  (forall p, finite_position p ->
    Float32.to_int p = Some (Int.repr (index p)) /\ (-32768 <= index p <= 32767)%Z) /\
  (forall p q, finite_position p -> finite_position q ->
    PSSWindow.fits (index p) (index q) road) /\
  (forall c, start c (px c) (pz c) home) /\
  facing us /\ facing jp.

Theorem checked : boundary.
Proof.
  destruct corners as [U [J _]].
  destruct T11Facing.checked as [_ [A [B [C D]]]].
  refine (conj U (conj J (conj _ (conj _ (conj conversion (conj _ (conj _
    (conj (all_facings _ A C) (all_facings _ B D))))))))).
  - unfold geometry. repeat split; vm_compute; reflexivity.
  - unfold geometry. repeat split; vm_compute; reflexivity.
  - intros p q P Q. exact (fits _ _ (index_bounds _ P) (index_bounds _ Q)).
  - intro c. exact (proj2 (proj2 (proj2 (base c)))).
Qed.
End T11Floor.
