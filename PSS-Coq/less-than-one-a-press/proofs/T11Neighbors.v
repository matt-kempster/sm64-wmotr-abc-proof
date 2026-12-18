(** Adjacent road triangles 1511 and 1515. The horizontal start guard
    excludes a pre-existing overlap in projection, without testing Y.
    No clearance premise is imposed at the destination. *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.
From compcert Require Import AST Floats Integers.
From PSS.Generated Require us_pss_collision jp_pss_collision.
From PSS.Proofs Require Import Source RailGate Mesh FloorWindow AxisSpeed GroundSource
  GroundSpeed SlideSpeed FrontData T11Ground T11Pair T11Post T11Facing T11Floor T11Sharp.

Module T11Neighbors.
Import T11Ground T11Pair T11Floor.
Local Open Scope Z_scope.
Definition road2 : PSSMesh.triangle :=
  ((993,-2369,-5614),(1142,-2369,-5755),(656,-2459,-5798)).
Definition road3 : PSSMesh.triangle :=
  ((1280,-2280,-5272),(1375,-2280,-5309),(993,-2369,-5614)).
Definition g2 := word 1064866045.
Definition g3 := word 1064993491.
Definition geometry d :=
  PSSMesh.face d 1511 = Some road2 /\ PSSMesh.face d 1515 = Some road3 /\
  FrontData.same (normal_y (PSSMesh.normal road2)) g2 = true /\
  FrontData.same (normal_y (PSSMesh.normal road3)) g3 = true.

Definition neighbor x z g :=
  (PSSWindow.passes x z road2 /\ g = g2) \/
  (PSSWindow.passes x z road3 /\ g = g3).

Lemma footprint x z g : neighbor x z g ->
  656 <= x <= 1375 /\ -5798 <= z <= -5272 /\
  (x < 995 -> z <= -5613) /\
  (x <= 993 -> 337*(z+5614) <= 184*(x-993)).
Proof.
  cbv [neighbor PSSWindow.passes road2 road3 PSSWindow.det]. intros. lia.
Qed.
Lemma fit x z : -7000 <= x <= 7000 -> -7000 <= z <= 7000 ->
  PSSWindow.fits x z road2 /\ PSSWindow.fits x z road3.
Proof. cbv [PSSWindow.fits road2 road3 PSSWindow.det]. intros. lia. Qed.

Local Open Scope R_scope.
Definition move g p a := Float32.add p (Float32.mul g (Float32.div a (single_int 4))).
Definition clear_xz p q :=
  (real32 p <= 993 -> in_radius (inner_distance p q) = false) /\
  (-5614 <= real32 q -> in_radius (side_distance p q) = false).
Definition exit x z :=
  real32 x <= 919 /\ -50 <= real32 (distance x z) /\
  919 <= real32 (T11Sharp.mixed x x z).

Lemma where_start p q g : neighbor (index p) (index q) g ->
  656 <= real32 p <= 1376 /\ -5799 <= real32 q <= -5272 /\
  (real32 p < 995 -> real32 q <= -5613) /\
  (real32 p <= 993 -> 337*(real32 q+5614) <= 184*(real32 p-993)).
Proof.
  intro H. destruct (footprint _ _ _ H) as [X [Zs [U V]]].
  assert (P : 0 <= real32 p).
  { apply Rnot_lt_le. intro T.
    pose proof (Ztrunc_le _ (IZR 0) (Rlt_le _ _ T)) as D.
    rewrite Ztrunc_IZR in D. unfold index in X. lia. }
  assert (Q : real32 q <= 0).
  { apply Rnot_lt_le. intro T.
    pose proof (Ztrunc_le (IZR 0) _ (Rlt_le _ _ T)) as D.
    rewrite Ztrunc_IZR in D. unfold index in Zs. lia. }
  assert (A : IZR (index p) <= real32 p < IZR (index p) + 1).
  { unfold index. rewrite Ztrunc_floor by exact P. split; [apply Zfloor_lb|apply Zfloor_ub]. }
  assert (B : IZR (index q) - 1 < real32 q <= IZR (index q)).
  { unfold index. rewrite Ztrunc_ceil by exact Q. split; [pose proof (Zceil_lb (real32 q)); lra|apply Zceil_ub]. }
  pose proof (IZR_le _ _ (proj1 X)). pose proof (IZR_le _ _ (proj2 X)).
  pose proof (IZR_le _ _ (proj1 Zs)). pose proof (IZR_le _ _ (proj2 Zs)).
  split; [lra|]. split; [lra|]. split; intro T.
  - specialize (U ltac:(apply lt_IZR; lra)). apply IZR_le in U. lra.
  - specialize (V ltac:(apply le_IZR; lra)). apply IZR_le in V.
    rewrite !mult_IZR,plus_IZR,minus_IZR in V. lra.
Qed.

Lemma step g p a : g = g2 \/ g = g3 -> finite_position p -> small_speed a ->
  finite32 (move g p a) /\
  real32 p + real32 g/4 * real32 a - err <= real32 (move g p a) <=
    real32 p + real32 g/4 * real32 a + err.
Proof.
  intros D [Fp P] [Fa A].
  assert (G : 0 < real32 g < 1).
  { assert (U : real32 g2 = 16290045/16777216) by reflexivity.
    assert (V : real32 g3 = 16417491/16777216) by reflexivity.
    destruct D; subst; lra. }
  pose proof huge_size as H.
  assert (Fg : finite32 g) by (destruct D; subst; vm_compute; reflexivity).
  destruct (quarter _ Fa) as [Fq [Q B]].
  destruct (PSSGround.product _ _ Fg G Fq B) as [Fm [M Bm]].
  destruct (add_small _ _ 2 Fp Fm ltac:(lia) ltac:(lra)) as [Ft [T _]].
  split; [exact Ft|]. rewrite Q in M.
  unfold move, err. rewrite T, M.
  clear - A P D. pose proof (round8 (real32 a / 4) ltac:(lra)).
  assert (Y : real32 g = 16290045/16777216 \/ real32 g = 16417491/16777216)
    by (destruct D; subst; [left|right]; reflexivity).
  destruct Y as [Y|Y]; rewrite Y;
    match goal with |- context [rn (?k * rn (real32 a / 4))] =>
      pose proof (round8 (k * rn (real32 a / 4)) ltac:(lra));
      pose proof (round13 (real32 p + rn (k * rn (real32 a / 4))) ltac:(lra))
    end; lra.
Qed.

Lemma projected p q x z :
  finite32 p -> finite32 q -> finite32 x -> finite32 z ->
  656 <= real32 p <= 993 -> -5799 <= real32 q <= -5272 ->
  337*(real32 q+5614) <= 184*(real32 p-993) ->
  570 <= real32 x <= 919 -> -5900 <= real32 z <= -5100 ->
  -50 <= real32 (distance x z) ->
  2*(real32 z-real32 q) - (real32 x-real32 p) <= 170 ->
  in_radius (inner_distance p q) = true.
Proof.
  intros P Q Fx Fz A B E X Zs D W.
  assert (N : real32 nx = -15676908 / 33554432) by reflexivity.
  assert (O : real32 origin = 10918045 / 2048) by reflexivity.
  assert (L : real32 nz = 14833530 / 16777216) by reflexivity.
  assert (I : real32 ix = 16079855/33554432) by reflexivity.
  assert (J : real32 iz = -14725302/16777216) by reflexivity.
  assert (K : real32 inner_origin = -11065856/2048) by reflexivity.
  destruct (T11Post.offset13 nx nz origin x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite N; lra) ltac:(rewrite L; lra) ltac:(rewrite N,L,O; lra)) as [_ H].
  fold (distance x z) in H. rewrite N,L,O in H.
  apply strip; try assumption; try solve [vm_compute; reflexivity];
    rewrite ?I,?J,?K; lra.
Qed.

Lemma side p q : finite32 p -> finite32 q ->
  993 <= real32 p < 995 -> -5614 <= real32 q <= -5613 ->
  in_radius (side_distance p q) = true.
Proof.
  intros P Q X Zs.
  assert (A : real32 side_x = 12851576/16777216) by reflexivity.
  assert (B : real32 side_z = -10784802/16777216) by reflexivity.
  assert (C : real32 side_o = -8948669/2048) by reflexivity.
  apply strip; try assumption; try solve [vm_compute; reflexivity];
    rewrite ?A,?B,?C; lra.
Qed.

Lemma obstruct p q g a b :
  finite_position p -> finite_position q -> neighbor (index p) (index q) g ->
  finite32 a -> finite32 b ->
  exit (move g p a) (move g q b) -> cost a b <= 307*307 ->
  (real32 p <= 993 /\ in_radius (inner_distance p q) = true) \/
  (-5614 <= real32 q /\ in_radius (side_distance p q) = true).
Proof.
  intros P Q H A B [C [D E]] M.
  unfold cost in M.
  assert (Va : -307 <= real32 a <= 307) by nra.
  assert (Vb : -307 <= real32 b <= 307) by nra.
  assert (W : 2*real32 b-real32 a <= 690).
  { pose proof (Rle_0_sqr (2*real32 a+real32 b)) as R. unfold Rsqr in R. nra. }
  destruct (where_start _ _ _ H) as [X [Zs [U V]]].
  assert (G : g = g2 \/ g = g3) by (destruct H as [[_ H]|[_ H]]; auto).
  destruct (step g p a G P ltac:(split; [assumption|lra])) as [Fx R].
  destruct (step g q b G Q ltac:(split; [assumption|lra])) as [Fz S].
  unfold err in R,S.
  assert (T : real32 p < 995 /\
              570 <= real32 (move g p a) /\
              -5900 <= real32 (move g q b) <= -5100 /\
              2*(real32 (move g q b)-real32 q) - (real32 (move g p a)-real32 p) <= 170 /\
              (993 < real32 p -> real32 a <= -1209/4) /\
              (real32 q < -5614 -> -11469661/2048 < real32 (move g q b) -> 55 <= real32 b)).
  { assert (Y : real32 g = 16290045/16777216 \/ real32 g = 16417491/16777216)
      by (destruct G; subst; [left|right]; reflexivity).
    destruct Y as [Y|Y]; rewrite Y in R,S; repeat split; intros; lra. }
  destruct T as [N [L [K [J [I O]]]]].
  destruct (Rle_dec (real32 p) 993) as [F|F].
  - left. split; [exact F|].
    exact (projected _ _ _ _ (proj1 P) (proj1 Q) Fx Fz ltac:(lra) Zs (V F)
      (conj L C) K D J).
  - destruct (Rle_dec (-5614) (real32 q)) as [Z0|Z0].
    + right. split; [exact Z0|]. specialize (U N).
      apply side; try apply P; try apply Q; lra.
    + exfalso. specialize (I ltac:(lra)).
      assert (Lx : 800 <= real32 (move g p a) <= 919).
      { assert (Y : real32 g = 16290045/16777216 \/ real32 g = 16417491/16777216)
          by (destruct G; subst; [left|right]; reflexivity).
        destruct Y as [Y|Y]; rewrite Y in R; lra. }
      pose proof (T11Sharp.z_needed _ _ Fx Fz Lx ltac:(lra) E) as Lz.
      assert (Y : real32 T11Sharp.cut = -11469661/2048) by reflexivity.
      specialize (O ltac:(lra) ltac:(lra)). clear - O I M. nra.
Qed.

Lemma wide x : -1048576 <= x <= 1048576 -> x - 1 <= rn x <= x + 1.
Proof.
  intro B. pose proof (round_bound x 20 B) as H.
  change (Rabs (rn x - x) <= /2 * /8) in H.
  apply Rabs_le_inv in H. lra.
Qed.

Lemma display a b : small_speed a -> small_speed b ->
  307*307 < cost a b -> 306 <= real32 (speed32 a b).
Proof.
  intros A B L. unfold cost in L. rewrite (speed_formula _ _ A B).
  destruct A as [_ V]. destruct B as [_ W].
  pose proof (wide (real32 a * real32 a) ltac:(nra)) as X.
  pose proof (wide (real32 b * real32 b) ltac:(nra)) as Zs.
  pose proof (wide (rn (real32 a * real32 a) + rn (real32 b * real32 b))
    ltac:(nra)) as R.
  destruct (exact_int 306 ltac:(lia)) as [T F].
  rewrite <- T, <- (rn_repr (single_int 306)).
  apply rn_le. rewrite T. replace 306 with (sqrt (306*306)) at 1
    by (rewrite sqrt_square; lra).
  apply sqrt_le_1_alt. lra.
Qed.

(** Separate the two neighbors even if the start is inside a wall.
    At X >= 993 the first two integer floor columns require different
    lower bounds on the Z component. *)
Lemma west_start p q g a b :
  finite_position p -> finite_position q -> neighbor (index p) (index q) g ->
  finite32 a -> finite32 b -> exit (move g p a) (move g q b) ->
  cost a b <= (30753/100)*(30753/100) -> real32 p < 993.
Proof.
  intros P Q H A B [C [_ E]] M.
  apply Rnot_le_lt. intro X.
  unfold cost in M.
  assert (Va : -308 <= real32 a <= 308) by nra.
  assert (Vb : -308 <= real32 b <= 308) by nra.
  destruct (where_start _ _ _ H) as [_ [Zs [U _]]].
  assert (G : g = g2 \/ g = g3) by (destruct H as [[_ H]|[_ H]]; auto).
  destruct (step g p a G P ltac:(split; [assumption|lra])) as [Fx R].
  destruct (step g q b G Q ltac:(split; [assumption|lra])) as [Fz S].
  unfold err in R,S.
  assert (Y : real32 g = 16290045/16777216 \/ real32 g = 16417491/16777216)
    by (destruct G; subst; [left|right]; reflexivity).
  assert (T : real32 p < 995 /\ 800 <= real32 (move g p a) /\ -7200 <= real32 (move g q b)).
  { destruct Y as [D|D]; rewrite D in R,S; repeat split; lra. }
  destruct T as [I [L N]]. specialize (U I).
  pose proof (T11Sharp.z_needed _ _ Fx Fz (conj L C) N E) as Lz.
  assert (D : real32 T11Sharp.cut = -11469661/2048) by reflexivity.
  destruct (Rle_dec 994 (real32 p)) as [W|W].
  - assert (K : real32 a <= -306 /\ 51 <= real32 b)
      by (destruct Y as [J|J]; rewrite J in R,S; split; lra).
    clear - K M. nra.
  - assert (J : (index p <= 993)%Z).
    { assert (F : IZR (index p) <= real32 p).
      { unfold index. rewrite Ztrunc_floor by lra. apply Zfloor_lb. }
      assert (F' : (index p < 994)%Z) by (apply lt_IZR; lra). lia. }
    destruct (footprint _ _ _ H) as [_ [_ [_ V]]]. specialize (V J).
    assert (Z0 : real32 q <= -5614).
    { assert (K : (index q <= -5614)%Z) by lia.
      apply IZR_le in K. unfold index in K. rewrite Ztrunc_ceil in K by lra.
      pose proof (Zceil_ub (real32 q)). lra. }
    assert (K : real32 a <= -302483/1000 /\ 55506/1000 <= real32 b)
      by (destruct Y as [F|F]; rewrite F in R,S; split; lra).
    clear - K M. nra.
Qed.

Lemma display1515 a b : small_speed a -> small_speed b ->
  (30753/100)*(30753/100) < cost a b -> 615/2 <= real32 (speed32 a b).
Proof.
  intros A B L. unfold cost in L. rewrite (speed_formula _ _ A B).
  destruct A as [_ V]. destruct B as [_ W].
  pose proof (wide (real32 a * real32 a) ltac:(nra)) as X.
  pose proof (wide (real32 b * real32 b) ltac:(nra)) as Zs.
  pose proof (wide (rn (real32 a * real32 a) + rn (real32 b * real32 b))
    ltac:(nra)) as R.
  apply Rle_trans with (rn (sqrt ((30753/100)*(30753/100) - 3))).
  - pose proof (round13 (sqrt ((30753/100)*(30753/100) - 3))) as H.
    pose proof (sqrt_pos ((30753/100)*(30753/100) - 3)).
    pose proof (Rsqr_sqrt ((30753/100)*(30753/100) - 3) ltac:(lra)) as E.
    unfold Rsqr in E. specialize (H ltac:(nra)). nra.
  - apply rn_le, sqrt_le_1_alt. lra.
Qed.

Definition by_floor :=
  (forall p q a b, finite_position p -> finite_position q ->
    PSSWindow.passes (index p) (index q) road3 -> finite32 a -> finite32 b ->
    exit (move g3 p a) (move g3 q b) ->
    (30753/100)*(30753/100) < cost a b /\
    (small_speed a -> small_speed b -> 615/2 <= real32 (speed32 a b))) /\
  (forall p q a b, finite_position p -> finite_position q ->
    PSSWindow.passes (index p) (index q) road2 -> finite32 a -> finite32 b ->
    exit (move g2 p a) (move g2 q b) -> cost a b <= 307*307 ->
    real32 p < 993 /\ in_radius (inner_distance p q) = true).

Lemma floor_checked : by_floor.
Proof.
  split; intros p q a b P Q H A B E.
  - assert (L : (30753/100)*(30753/100) < cost a b).
    { apply Rnot_le_lt. intro M.
      pose proof (west_start _ _ _ _ _ P Q (or_intror (conj H eq_refl)) A B E M) as X.
      assert (J : (993 <= index p)%Z)
        by (cbv [PSSWindow.passes road3 PSSWindow.det] in H; lia).
      assert (D : (index p <= 993)%Z).
      { pose proof (Ztrunc_le _ (IZR 993) (Rlt_le _ _ X)) as F.
        rewrite Ztrunc_IZR in F. exact F. }
      assert (U : index p = 993%Z) by lia. unfold index in U.
      assert (0 <= real32 p).
      { apply Rnot_lt_le. intro T.
        pose proof (Ztrunc_le _ (IZR 0) (Rlt_le _ _ T)) as F.
        rewrite Ztrunc_IZR in F. lia. }
      rewrite Ztrunc_floor in U by assumption.
      pose proof (Zfloor_lb (real32 p)) as T. rewrite U in T. lra. }
    split; [exact L|]. intros V W. exact (display1515 _ _ V W L).
  - intro M.
    assert (D : neighbor (index p) (index q) g2) by (left; auto).
    pose proof (west_start _ _ _ _ _ P Q D A B E ltac:(lra)) as X.
    split; [exact X|]. destruct (obstruct _ _ _ _ _ P Q D A B E M) as [[_ F]|[L _]].
    + exact F.
    + destruct (where_start _ _ _ D) as [_ [_ [_ V]]]. specialize (V ltac:(lra)). lra.
Qed.

Definition boundary :=
  by_floor /\
  geometry (gvar_init jp_pss_collision.v_pss_seg7_collision) /\
  geometry (gvar_init us_pss_collision.v_pss_seg7_collision) /\
  (forall p q, finite_position p -> finite_position q ->
    PSSWindow.fits (index p) (index q) road2 /\ PSSWindow.fits (index p) (index q) road3) /\
  (forall p q g a b, finite_position p -> finite_position q -> neighbor (index p) (index q) g ->
    finite32 a -> finite32 b -> exit (move g p a) (move g q b) -> cost a b <= 307*307 ->
    (real32 p <= 993 /\ in_radius (inner_distance p q) = true) \/
    (-5614 <= real32 q /\ in_radius (side_distance p q) = true)) /\
  (forall p q g a b, finite_position p -> finite_position q -> neighbor (index p) (index q) g ->
    finite32 a -> finite32 b -> exit (move g p a) (move g q b) -> clear_xz p q ->
    307*307 < cost a b /\ (small_speed a -> small_speed b -> 306 <= real32 (speed32 a b))).

Theorem checked : boundary.
Proof.
  split; [exact floor_checked|].
  split; [unfold geometry; repeat split; vm_compute; reflexivity|].
  split; [unfold geometry; repeat split; vm_compute; reflexivity|].
  split; [intros p q P Q; exact (fit _ _ (index_bounds _ P) (index_bounds _ Q))|].
  split; [exact obstruct|].
  intros p q g a b P Q H A B E [I S].
  assert (L : 307*307 < cost a b).
  { apply Rnot_le_lt. intro C.
    destruct (obstruct _ _ _ _ _ P Q H A B E C) as [[U V]|[U V]].
    - rewrite (I U) in V. discriminate.
    - rewrite (S U) in V. discriminate. }
  split; [exact L|]. intros V W. exact (display _ _ V W L).
Qed.
End T11Neighbors.
