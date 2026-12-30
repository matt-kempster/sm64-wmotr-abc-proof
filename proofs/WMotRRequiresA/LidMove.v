(* ======================================================================= *)
(* LidMove.v -- where one real bhv_cannon_closed_loop run leaves the lid.    *)
(*   loop_xy    action 2: half a unit down while the timer is under 30, then *)
(*              4 in x; any other action: not moved.  (At timer 80 the lid   *)
(*              is removed instead: LidStep.act2.)                           *)
(*   prog_next  so LidPlace.prog goes from clock t to the clock after the    *)
(*              tail (LidStep.tailc)                                         *)
(*   prog_pos   a clock of at most 80 and z at home: the place is in lidW    *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
Definition HALF : float32 := Float32.neg (Float32.of_bits (Int.repr 1056964608)).  (* -0.5 *)
Definition FOUR : float32 := Float32.of_bits (Int.repr 1082130432).
Definition nx (a t : Z) (f : float32) : float32 := if a =? 2 then if t <? 30 then f else Float32.add f FOUR else f.
Definition ny (a t : Z) (f : float32) : float32 := if a =? 2 then if t <? 30 then Float32.add f HALF else f else f.

Definition at_xy (Ob : block) (oo : Z) (m : mem) (f0 f1 : float32) : Prop :=
  Mem.load Mfloat32 m Ob (oo + 160) = Some (Vsingle f0) /\ Mem.load Mfloat32 m Ob (oo + 164) = Some (Vsingle f1).
(* go, with the floats kept *)
Ltac gof := repeat (first [ stp | gl | ldk | ldu | fop | (split; [ reflexivity | ]) | stf | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
Ltac fin2 := unfold at_xy, nx, ny; cbn [Z.eqb Pos.eqb]; repeat match goal with E : (_ <? _) = _ |- _ => rewrite E end; cbv iota; split; match goal with
  | L : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v' => replace z' with z by num; exact L end.

Section M.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Variable u : bool.
Variable Q : reg.
Hypothesis HQ : forall b z, Q b z -> b <> Ob /\ b <> bco.
Hypothesis Hsnd : forall va m v m', Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> calls ge OB._cur_obj_play_sound_2 va m v m' -> fr Q m m'.
Hypothesis Fact : is_fn ge OB._cannon_door_act_opening OB.f_cannon_door_act_opening.
Notation at_lid := (at_lid Ob bco oo).

Notation at_xy := (at_xy Ob oo).

Theorem act2_xy : forall m t0 t m' vr f0 f1, at_lid m 2 t -> 0 <= t < 80 -> at_xy m f0 f1 ->
  eval_funcall function_entry2 ge m (Internal OB.f_cannon_door_act_opening) [] t0 m' vr -> at_xy m' (nx 2 t f0) (ny 2 t f1).
Proof.
  intros m t0 t m' vr f0 f1 (Lc & La & Lt) Ht (L0 & L1) H.
  fstart OB.f_cannon_door_act_opening.
  apply wp_mid with (R := fun o _ mm => o = Out_normal /\ fr Q m mm).
  { go. rewrite eq_repr by lia. destruct (t =? 0) eqn:E0; evs.
    - go. eapply Hsnd; eassumption.
    - stp. split; [ reflexivity | apply fr_refl ]. }
  intros o L ms (-> & Fq).
  assert (K : forall ch b z v, b = Ob \/ b = bco -> Mem.load ch m b z = Some v -> Mem.load ch ms b z = Some v).
  { intros ch b z v B Lz. apply (fr_keep _ _ _ _ _ _ _ Fq Lz). intros i _ X. destruct (HQ _ _ X) as (X1 & X2). destruct B; contradiction. }
  apply K in Lc; [ | right; reflexivity ]. apply K in La, Lt, L0, L1; try (left; reflexivity). clear K Fq.
  pose proof (fr_refl (Rl Ob oo) ms) as F. forget. gof. rewrite lt_repr by lia. destruct (t <? 30) eqn:E30; gof.
  { unfold Post; evs. fin2. }
  rewrite eq_repr by lia. replace (t =? 80) with false by (symmetry; apply Z.eqb_neq; lia). gof. unfold Post; evs. fin2.
Qed.

Theorem loop_xy : forall m t0 a t m' vr f0 f1, at_lid m a t -> 0 <= a <= 2 -> (a = 1 -> 0 <= t <= 60) -> (a = 2 -> 0 <= t < 80) ->
  (forall mm, fr (Rl Ob oo) m mm -> unl_ok ge u mm) -> at_xy m f0 f1 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr -> at_xy m' (nx a t f0) (ny a t f1).
Proof.
  intros m t0 a t m' vr f0 f1 A Ha H1 H2 Hu XY H. pose proof (fr_refl (Rl Ob oo) m) as F.
  assert (C : a = 0 \/ a = 1 \/ a = 2) by lia. destruct C as [-> | [-> | ->]].
  - destruct A as (Lc & La & Lt). destruct XY as (L0 & L1).
    fstart OB.f_bhv_cannon_closed_loop. gof. swi. change (Int.unsigned (Int.repr 0)) with 0. rewrite sel_hit. cbn [seq_of_labeled_statement].
    gof. intros vu mu Cu. match goal with F1 : fr (Rl Ob oo) m ?mm |- _ => apply (Hu mm F1) in Cu as (-> & ->) end.
    evs. stp. rewrite b2i_one. destruct u; gof; unfold Post; evs; fin2.
  - specialize (H1 eq_refl). destruct A as (Lc & La & Lt). destruct XY as (L0 & L1).
    fstart OB.f_bhv_cannon_closed_loop. gof. swi. change (Int.unsigned (Int.repr 1)) with 1. rewrite sel_1 by lia. cbn [seq_of_labeled_statement].
    gof. rewrite eq_repr by lia. destruct (t =? 60) eqn:E; gof; unfold Post; evs; fin2.
  - specialize (H2 eq_refl). pose proof A as (Lc & La & Lt). fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 2)) with 2.
    rewrite sel_2 by lia. cbn [seq_of_labeled_statement]. go. callee Fact m2 EV.
    pose proof (act2_xy m _ t m2 _ f0 f1 A H2 XY EV) as R. go. unfold Post; evs. exact R.
Qed.
End M.

(* half a unit down is exact *)
#[local] Transparent Float32.add.
Lemma half_R : F32 HALF = true /\ R2 HALF = (- / 2)%R.
Proof.
  split; [ vm_compute; reflexivity | ]. rewrite <- Binary.FF2R_B2FF.
  assert (E : Binary.B2FF 24 128 HALF = Binary.F754_finite true 8388608 (-24)) by (vm_compute; reflexivity). rewrite E.
  unfold Binary.FF2R, Defs.F2R. cbn [Defs.Fnum Defs.Fexp SpecFloat.cond_Zopp Z.opp].
  replace (Raux.bpow Zaux.radix2 (-24)) with (/ IZR 16777216)%R by reflexivity. lra.
Qed.
Lemma add_half : forall m f, Z.abs m <= 1000000 -> F32 f = true -> R2 f = (IZR m / 2)%R -> F32 (Float32.add f HALF) = true /\ R2 (Float32.add f HALF) = (IZR (m - 1) / 2)%R.
Proof.
  intros m f Hm Ff Ef. destruct half_R as (Fh & Eh). unfold Float32.add.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE f HALF Ff Fh) as C.
  assert (E : (R2 f + R2 HALF)%R = Defs.F2R (Defs.Float Zaux.radix2 (m - 1) (-1))).
  { rewrite Ef, Eh. unfold Defs.F2R. cbn [Defs.Fnum Defs.Fexp]. replace (Raux.bpow Zaux.radix2 (-1)) with (/ 2)%R by reflexivity. rewrite minus_IZR. lra. }
  assert (E2 : Defs.F2R (Defs.Float Zaux.radix2 (m - 1) (-1)) = (IZR (m - 1) / 2)%R) by (unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; replace (Raux.bpow Zaux.radix2 (-1)) with (/ 2)%R by reflexivity; lra).
  rewrite E in C. rewrite Generic_fmt.round_generic in C; [ | apply BinarySingleNaN.valid_rnd_round_mode | ].
  2: { apply FLT.generic_format_FLT. eapply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 (m - 1) (-1)); [ reflexivity | cbn [Defs.Fnum]; change (Zaux.radix_val Zaux.radix2 ^ 24) with 16777216; lia | cbn; lia ]. }
  rewrite E2 in C. rewrite Raux.Rlt_bool_true in C.
  2: { apply Rle_lt_trans with (IZR 1000000); [ | change (Raux.bpow Zaux.radix2 128) with (IZR (2 ^ 128)); apply IZR_lt; reflexivity ].
    assert (IZR (- 1000001) <= IZR (m - 1) <= IZR 1000000)%R by (split; apply IZR_le; lia). apply Rabs_le. change (IZR (- 1000001)) with (- 1000001)%R in *. lra. }
  destruct C as (C1 & C2 & _). exact (conj C2 C1).
Qed.
Lemma four_fin : fin 4 4 FOUR. Proof. apply finb_ok. vm_compute. reflexivity. Qed.

(* the clock after the update; t < 80 while the lid stays *)
Theorem prog_next : forall m m' Ob oo x y u a p t a' f0 f1, -20000 <= x <= 20000 -> -20000 <= y <= 20000 ->
  (a = 1 -> p = 1) -> (a = 2 -> p = 2 /\ 0 <= t < 80) -> 0 <= a <= 2 -> lid_next u a t = Some a' ->
  at_xy Ob oo m f0 f1 -> at_xy Ob oo m' (nx a t f0) (ny a t f1) -> prog m Ob oo x y (lt_of a t) ->
  let '(a2, p2, t2) := tailc a' p t in prog m' Ob oo x y (lt_of a2 t2).
Proof.
  intros m m' Ob oo x y u a p t a' f0 f1 Hx Hy H1 H2 Ha N (L0 & L1) (M0 & M1) ((g0 & G0 & B0) & (g1 & G1 & B1)).
  replace (oo + 160 + 4 * 0) with (oo + 160) in G0 by lia. replace (oo + 160 + 4 * 1) with (oo + 164) in G1 by lia.
  rewrite L0 in G0. injection G0 as <-. rewrite L1 in G1. injection G1 as <-.
  assert (P : forall n h0 h1, h0 = nx a t f0 -> h1 = ny a t f1 -> fin (x + 4 * Z.max 0 (n - 30)) (x + 4 * Z.max 0 (n - 30)) h0 -> F32 h1 = true /\ R2 h1 = (IZR y - IZR (Z.min 30 n) / 2)%R -> prog m' Ob oo x y n).
  { intros n h0 h1 -> -> P0 P1. split; [ exists (nx a t f0) | exists (ny a t f1) ]; (split; [ | assumption ]);
      [ replace (oo + 160 + 4 * 0) with (oo + 160) by lia; exact M0 | replace (oo + 160 + 4 * 1) with (oo + 164) by lia; exact M1 ]. }
  assert (C : a = 0 \/ a = 1 \/ a = 2) by lia. destruct C as [-> | [-> | ->]].
  - assert (E : a' = 0 \/ a' = 1) by (unfold lid_next in N; cbn in N; destruct u; injection N as <-; auto).
    unfold tailc. destruct (a' =? p); (replace (lt_of a' _) with 0 by (destruct E as [-> | ->]; reflexivity); exact (P 0 _ _ eq_refl eq_refl B0 B1)).
  - rewrite (H1 eq_refl). unfold lid_next in N. cbn in N. unfold tailc.
    destruct (t =? 60); injection N as <-; exact (P 0 _ _ eq_refl eq_refl B0 B1).
  - destruct (H2 eq_refl) as (-> & Ht). unfold lid_next in N. replace (t =? 80) with false in N by (symmetry; apply Z.eqb_neq; lia). cbn in N. injection N as <-.
    unfold tailc. change (2 =? 2) with true. replace (t <? 1073741823) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
    change (lt_of 2 (t + 1)) with (t + 1). change (lt_of 2 t) with t in B0, B1.
    apply (P (t + 1) _ _ eq_refl eq_refl); unfold nx, ny; change (2 =? 2) with true; cbv iota; destruct (t <? 30) eqn:E; [ apply Z.ltb_lt in E | apply Z.ltb_ge in E | apply Z.ltb_lt in E | apply Z.ltb_ge in E ].
    + replace (Z.max 0 (t + 1 - 30)) with (Z.max 0 (t - 30)) by lia. exact B0.
    + replace (x + 4 * Z.max 0 (t + 1 - 30)) with (x + 4 * Z.max 0 (t - 30) + 4) by lia. apply add_fin; [ lia | lia | exact B0 | exact four_fin ].
    + replace (Z.min 30 (t + 1)) with (t + 1) by lia. replace (Z.min 30 t) with t in B1 by lia. destruct B1 as (F1 & V1).
      destruct (add_half (2 * y - t) f1 ltac:(lia) F1 ltac:(rewrite V1, minus_IZR, mult_IZR; lra)) as (F2 & V2). split; [ exact F2 | ].
      rewrite V2, !minus_IZR, mult_IZR, plus_IZR. lra.
    + replace (Z.min 30 (t + 1)) with (Z.min 30 t) by lia. exact B1.
Qed.

(* ---- from the clock back to the place ---- *)
Lemma fin_floor : forall lo hi f, fin lo hi f -> exists c, lo <= c <= hi /\ fin c (c + 1) f.
Proof.
  intros lo hi f (F & L & H). set (r := Binary.B2R 24 128 f) in *. destruct (archimed r) as (A1 & A2).
  exists (Rdefinitions.up r - 1). assert (B1 : (IZR (Rdefinitions.up r - 1) <= r)%R) by (rewrite minus_IZR; lra).
  assert (B2 : (r <= IZR (Rdefinitions.up r - 1 + 1))%R) by (replace (Rdefinitions.up r - 1 + 1) with (Rdefinitions.up r) by lia; lra).
  split; [ split | exact (conj F (conj B1 B2)) ].
  - assert (lo < Rdefinitions.up r) by (apply lt_IZR; lra). lia.
  - apply le_IZR. lra.
Qed.
Lemma lid_rng : forall x y z, In (x, y, z) OW.cannon_lid_xyz -> -19000 <= x <= 19000 /\ -19000 <= y <= 19000 /\ -19000 <= z <= 19000.
Proof.
  assert (A : forallb (fun p => let '(x, y, z) := p in (-19000 <=? x) && (x <=? 19000) && ((-19000 <=? y) && (y <=? 19000)) && ((-19000 <=? z) && (z <=? 19000))) OW.cannon_lid_xyz = true) by (vm_compute; reflexivity).
  intros x y z I. pose proof (proj1 (forallb_forall _ _) A _ I) as Q. cbv beta iota in Q. rewrite !andb_true_iff, !Z.leb_le in Q. lia.
Qed.
Lemma prog_pos : forall m Ob oo x y z n, 0 <= n <= 80 -> prog m Ob oo x y n -> posf m Ob oo 2 z (z + 1) ->
  (forall i, i = 0 \/ i = 2 -> Mem.load Mint32 m Ob (oo + 208 + 4 * i) = Some (Vint Int.zero)) ->
  exists c, lidW x y z c /\ pos_ok Ob oo m c /\ ang_ok Ob oo m c.
Proof.
  intros m Ob oo x y z n Hn ((f0 & L0 & B0) & (f1 & L1 & F1 & V1)) (f2 & L2 & B2) A.
  assert (B1 : fin (y - 15) y f1).
  { split; [ exact F1 | ]. rewrite V1, minus_IZR. assert (IZR 0 <= IZR (Z.min 30 n) <= IZR 30)%R by (split; apply IZR_le; lia). lra. }
  destruct (fin_floor _ _ _ B1) as (c1 & R1 & C1). destruct (fin_floor _ _ _ B0) as (c0 & R0 & C0).
  exists (cofe c0 c1 z 1 (y - 15) y). split; [ | split ].
  - unfold lidW, cofe. cbn [Z.eqb Pos.eqb]. lia.
  - unfold pos_ok. apply cases3; [ exists f0 | exists f1 | exists f2 ]; (split; [ assumption | ]); (split; [ assumption | intros J; first [ discriminate J | exact B1 ] ]).
  - right. split; [ reflexivity | exact A ].
Qed.
