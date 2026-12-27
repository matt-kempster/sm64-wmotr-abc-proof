(* ======================================================================= *)
(* LidPlat.v -- the point of clause H: gMarioPlatform does not name the slot *)
(* of a cannon lid that is freed.  update_mario_platform (after the unload)  *)
(* stores NULL or the object of the floor find_floor reports under Mario's   *)
(* object (MplatRun.mplat_run).                                              *)
(*   dyn_hit       a floor hit is on a dynamic surface only within its       *)
(*                 vertices' box                                             *)
(*   strip_static  a floor hit beside the buddy is a static surface          *)
(*   lid_floor     under H, no floor hit at Mario's object names a lid that  *)
(*                 leaves the pool in this frame                             *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorBound TerrainBound SquishGap SquishStart.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Float32.cmp Float32.compare Float32.of_int.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. the find_floor cast of a position in a box ---- *)
Lemma le_R : forall a b, F32 a = true -> F32 b = true -> Float32.cmp Cle a b = true -> (R2 a <= R2 b)%R.
Proof.
  intros a b Fa Fb H. unfold Float32.cmp, Float32.compare in H.
  rewrite Binary.Bcompare_correct in H by assumption.
  destruct (Raux.Rcompare_spec (R2 a) (R2 b)) as [L | L | L]; cbn in H; try discriminate; lra.
Qed.

Lemma btw_fin : forall lo hi f, F32 (fi lo) = true -> F32 (fi hi) = true -> btw lo hi f = true -> F32 f = true.
Proof.
  intros lo hi f A B H. unfold btw in H. apply andb_prop in H as [H1 H2].
  destruct f as [s | s | s pl Hp | s mm e He]; try reflexivity; exfalso.
  - destruct s; [ destruct (fi lo) | destruct (fi hi) ]; try discriminate A; try discriminate B;
      try (cbn in H1; discriminate H1); try (cbn in H2; discriminate H2).
  - destruct (fi lo); cbn in H1; discriminate H1.
Qed.

Lemma btw_cast : forall lo hi f, Z.abs lo <= 20000 -> Z.abs hi <= 20000 -> btw lo hi f = true ->
  exists i, ycast (Vsingle f) = Vint i /\ lo - 1 < Int.signed i < hi + 1.
Proof.
  intros lo hi f Al Ah H.
  assert (V : forall z, Z.abs z <= 20000 -> F32 (fi z) = true /\ R2 (fi z) = IZR z).
  { intros z Hz. assert (E : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; unfold Int.min_signed, Int.max_signed; cbn; lia).
    destruct (of_int_val (Int.repr z)) as (R & F).
    - rewrite E. rewrite <- abs_IZR. apply IZR_le. lia.
    - rewrite E in R. split; assumption. }
  destruct (V lo Al) as (Fl & Rl). destruct (V hi Ah) as (Fh & Rh).
  pose proof (btw_fin _ _ _ Fl Fh H) as Ff. unfold btw in H. apply andb_prop in H as [H1 H2].
  apply (le_R _ _ Fl Ff) in H1. apply (le_R _ _ Ff Fh) in H2. rewrite Rl in H1. rewrite Rh in H2.
  assert (Bl : (-20000 <= IZR lo)%R) by (apply IZR_le; lia).
  assert (Bh : (IZR hi <= 20000)%R) by (apply IZR_le; lia).
  destruct (ycast_val f Ff) as (i & E & R); [ apply Rabs_le; lra | ].
  exists i. split; [ exact E | ].
  split; apply lt_IZR; rewrite ?minus_IZR, ?plus_IZR; lra.
Qed.

(* ---- 2. a hit beside the buddy ---- *)
Lemma s16_val : forall m b o d i, Mem.loadv Mint16signed m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some (Vint i) ->
  s16 m b o d = Some (Int.signed i).
Proof. intros m b o d i H. unfold s16. rewrite H. reflexivity. Qed.

Lemma s16v_rng : forall X, s16v (Vint X) -> Z.abs (Int.signed X) <= 32768.
Proof.
  intros X (i & E & H). injection E as <-. pose proof (Int.sign_ext_range 16 X ltac:(cbn; lia)) as R.
  rewrite H in R. change (two_p (16 - 1)) with 32768 in R. lia.
Qed.

Lemma dyn_hit : forall ge m hd s xv zv h X Z, ds ge m -> floor_head ge m hd -> on_list m hd s ->
  ffl_hit16 m s xv zv h -> xv = Vint X -> zv = Vint Z ->
  sobj m s <> Some (Vint Int.zero) ->
  exists x1 z1 x2 z2 x3 z3,
    (forall P, ds_at m P s -> P x1 z1 x2 z2 x3 z3 = true) /\ aside x1 z1 x2 z2 x3 z3 = true
    /\ min3 x1 x2 x3 <= Int.signed X <= max3 x1 x2 x3 /\ min3 z1 z2 z3 <= Int.signed Z <= max3 z1 z2 z3.
Proof.
  intros ge m hd s xv zv h X Z (Dp & Df) FH OL (HH & Sx & Sz) -> -> N.
  apply s16v_rng in Sx, Sz.
  destruct HH as (bs & os & X' & Z' & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo &
                  Es & Ex & Ez & L1 & L2 & L3 & L4 & L5 & L6 & _ & L8 & _ & _ & E1 & E2 & E3 & Ny & _).
  injection Ex as <-. injection Ez as <-.
  apply s16_val in L1, L2, L3, L4, L5, L6.
  destruct (Dp s (ex_intro _ hd (conj (floor_head_part _ _ _ FH) OL)) bs os Es N)
    as (a1 & c1 & a2 & c2 & a3 & c3 & K1 & K2 & K3 & K4 & K5 & K6 & A).
  destruct (Df s (ex_intro _ hd (conj (floor_head_part _ _ _ FH) OL)) bs os Es N)
    as (a1' & c1' & a2' & c2' & a3' & c3' & ny' & K1' & K2' & K3' & K4' & K5' & K6' & K8' & F).
  rewrite L8 in K8'. injection K8' as <-. destruct F as [F | F]; [ | congruence ].
  rewrite L1 in K1, K1'. rewrite L2 in K2, K2'. rewrite L3 in K3, K3'. rewrite L4 in K4, K4'.
  rewrite L5 in K5, K5'. rewrite L6 in K6, K6'.
  injection K1 as <-. injection K2 as <-. injection K3 as <-. injection K4 as <-. injection K5 as <-. injection K6 as <-.
  injection K1' as <-. injection K2' as <-. injection K3' as <-. injection K4' as <-. injection K5' as <-. injection K6' as <-.
  pose proof A as A0. unfold aside in A. cbv zeta beta in A. apply andb_prop in A as [_ B].
  repeat (apply andb_prop in B as [B ?]).
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  assert (G1 := edge_ok_z X Z x1 z1 x2 z2 8192 16384 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E1).
  assert (G2 := edge_ok_z X Z x2 z2 x3 z3 8192 16384 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E2).
  assert (G3 := edge_ok_z X Z x3 z3 x1 z1 8192 16384 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E3).
  assert (GD : 0 < cross_z (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2) (Int.signed x3) (Int.signed z3)).
  { pose proof (edge_sum (Int.signed X) (Int.signed Z) (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2)
                  (Int.signed x3) (Int.signed z3)) as S.
    unfold fat in F. apply negb_true_iff in F. apply Z.eqb_neq in F.
    assert (Ec : cross_z (Int.signed x1) (Int.signed z1) (Int.signed x2) (Int.signed z2) (Int.signed x3) (Int.signed z3)
                 = - ((Int.signed z1 - Int.signed z2) * (Int.signed x3 - Int.signed x2)
                      - (Int.signed x1 - Int.signed x2) * (Int.signed z3 - Int.signed z2))) by (unfold cross_z; ring).
    lia. }
  destruct (tri_box _ _ _ _ _ _ _ _ G1 G2 G3 GD) as (Bx & Bz).
  exists (Int.signed x1), (Int.signed z1), (Int.signed x2), (Int.signed z2), (Int.signed x3), (Int.signed z3).
  split; [ | split; [ exact A0 | split; [ exact Bx | exact Bz ] ] ].
  intros P DP. destruct (DP bs os Es N) as (a1 & c1 & a2 & c2 & a3 & c3 & K1 & K2 & K3 & K4 & K5 & K6 & HP).
  rewrite L1 in K1. rewrite L2 in K2. rewrite L3 in K3. rewrite L4 in K4. rewrite L5 in K5. rewrite L6 in K6.
  injection K1 as <-. injection K2 as <-. injection K3 as <-. injection K4 as <-. injection K5 as <-. injection K6 as <-.
  exact HP.
Qed.

Lemma strip_static : forall ge m hd s xv zv h X Z, ds ge m -> floor_head ge m hd -> on_list m hd s ->
  ffl_hit16 m s xv zv h -> xv = Vint X -> zv = Vint Z ->
  3000 < Int.signed X <= 8192 -> 4400 < Int.signed Z < 4970 -> sobj m s = Some (Vint Int.zero).
Proof.
  intros ge m hd s xv zv h X Z D FH OL HH Ex Ez HX HZ.
  assert (Dec : {sobj m s = Some (Vint Int.zero)} + {sobj m s <> Some (Vint Int.zero)}).
  { destruct (sobj m s) as [v|]; [ | right; discriminate ].
    destruct (Val.eq v (Vint Int.zero)); [ left; congruence | right; congruence ]. }
  destruct Dec as [E | N]; [ exact E | exfalso ].
  destruct (dyn_hit ge m hd s xv zv h X Z D FH OL HH Ex Ez N)
    as (x1 & z1 & x2 & z2 & x3 & z3 & _ & A & Bx & Bz).
  unfold aside in A. cbv zeta beta in A. apply andb_prop in A as [A _]. unfold min3, max3 in Bx, Bz.
  apply orb_prop in A as [A | A]; [ apply orb_prop in A as [A | A] | ];
    apply andb_prop in A as [A A3]; apply andb_prop in A as [A1 A2]; apply Z.leb_le in A1, A2, A3; lia.
Qed.

(* ---- 3. H ---- *)
Lemma near_hit : forall ge m hd s x z h, ds ge m -> floor_head ge m hd -> on_list m hd s -> near x z = true ->
  ffl_hit16 m s (ycast (Vsingle x)) (ycast (Vsingle z)) h -> sobj m s = Some (Vint Int.zero).
Proof.
  intros ge m hd s x z h D FH OL N HH. unfold near in N. apply andb_prop in N as [Nx Nz].
  destruct (btw_cast 3500 3870 x ltac:(lia) ltac:(lia) Nx) as (X & Ex & Rx).
  destruct (btw_cast 4480 4840 z ltac:(lia) ltac:(lia) Nz) as (Z & Ez & Rz).
  exact (strip_static ge m hd s _ _ h X Z D FH OL HH Ex Ez ltac:(lia) ltac:(lia)).
Qed.

Theorem lid_floor : forall ge m v pool l, hold ge m -> rd_view ge m = Some v ->
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  In l (v_lids v) -> live l = false ->
  forall hd s h, floor_head ge m hd -> on_list m hd s ->
    ffl_hit16 m s (ycast (Vsingle (v_ox v))) (ycast (Vsingle (v_oz v))) h -> sobj m s <> Some (OW.slot_v pool (l_k l)).
Proof.
  intros ge m v pool l H R P Hin D hd s h FH OL HH.
  pose proof (proj1 H) as Ds. destruct H as (_ & v' & pool' & R' & P' & Hv & U).
  rewrite R in R'. injection R' as <-. rewrite P in P'. injection P' as <-.
  destruct (dead_gone v l Hv Hin D) as (Un & G). destruct (held v) eqn:Hh.
  - assert (N : near (v_ox v) (v_oz v) = true).
    { unfold held in Hh. repeat (apply andb_prop in Hh as [Hh ?]). assumption. }
    rewrite (near_hit ge m hd s _ _ h Ds FH OL N HH). discriminate.
  - pose proof (lid_box v l Hv Hin Un Hh) as B. unfold box in B. apply andb_prop in B as [_ B].
    destruct (btw_cast (-2000) 2000 _ ltac:(lia) ltac:(lia) B) as (X & Ex & Rx). intros E.
    destruct (proj2 (proj2 HH)) as (Z & Ez & _).
    assert (N : sobj m s <> Some (Vint Int.zero)) by (rewrite E; discriminate).
    destruct (dyn_hit ge m hd s _ _ h X Z Ds FH OL HH Ex Ez N)
      as (x1 & z1 & x2 & z2 & x3 & z3 & Q & _ & Bx & _).
    pose proof (Q _ (U l Hin Un eq_refl s (ex_intro _ hd (conj (floor_head_part _ _ _ FH) OL)) E)) as O.
    unfold outb in O. unfold min3, max3 in Bx.
    apply orb_prop in O as [O | O]; apply andb_prop in O as [O O3]; apply andb_prop in O as [O1 O2];
      apply Z.leb_le in O1, O2, O3; lia.
Qed.
