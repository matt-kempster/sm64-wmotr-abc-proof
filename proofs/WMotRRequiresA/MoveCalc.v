(* MoveCalc.v -- calc_new_obj_vel_and_pos_y over a floor, at any finite height and speed: the height ends finite and at the *)
(* floor or above, the speed finite.  J is what the caller keeps at every store (CutDW.DN).                                *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From Flocq Require Import Core Binary.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision obj_behaviors mario math_util memory.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet MoveFoot.
From SM64.Proofs.WMotRRequiresA Require OrientFoot WallMiss BuddyCalls BuddyObj BuddyFloat.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

(* ---- 1. floats ---- *)
Section FLT.
Local Open Scope R_scope.
Local Transparent Float32.add Float32.sub Float32.div Float32.neg.
Lemma sub_nn : forall v g, F32 v = true -> F32 g = true -> F32 (Float32.sub v g) = true \/ exists s, Float32.sub v g = Binary.B754_infinity 24 128 s.
Proof.
  intros v g Fv Fg. unfold Float32.sub.
  match goal with |- context [Binary.Bminus ?p ?e ?g1 ?g2 ?nan ?md v g] => pose proof (Binary.Bminus_correct p e g1 g2 nan md v g Fv Fg) as HB; set (w := Binary.Bminus p e g1 g2 nan md v g) in * end.
  destruct (Rlt_bool _ _) in HB; [ left; exact (proj1 (proj2 HB)) | right ]. destruct HB as (V & _). exists (Binary.Bsign 24 128 v).
  destruct w; cbn in V; try discriminate V. injection V as ->. reflexivity.
Qed.
Lemma add_near : forall y v, F32 y = true -> F32 v = true -> Rabs (R2 v) <= 75 -> F32 (Float32.add y v) = true.
Proof.
  intros y v Fy Fv Hv. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md y v] => pose proof (Binary.Bplus_correct p e g1 g2 nan md y v Fy Fv) as HB end.
  rewrite Rlt_bool_true in HB; [ exact (proj1 (proj2 HB)) | ].
  pose proof (Binary.abs_B2R_le_emax_minus_prec 24 128 ltac:(reflexivity) y) as Hy.
  assert (N : Rabs (rnd (R2 y + R2 v) - (R2 y + R2 v)) <= Rabs (R2 y - (R2 y + R2 v))).
  { change fexp32 with (FLT_exp (-149) 24). assert (VE : Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; reflexivity).
    exact (proj2 (round_N_pt radix2 (FLT_exp (-149) 24) (fun x => negb (Z.even x)) (R2 y + R2 v)) (R2 y) (Binary.generic_format_B2R 24 128 y)). }
  assert (E : bpow radix2 (128 - 24) = 20282409603651670423947251286016) by (cbn; lra).
  assert (E2 : Rabs (R2 y - (R2 y + R2 v)) = Rabs (R2 v)) by (replace (R2 y - (R2 y + R2 v)) with (- R2 v) by ring; apply Rabs_Ropp).
  change (Rabs (rnd (R2 y + R2 v)) < bpow radix2 128). rewrite E in Hy. rewrite E2 in N.
  pose proof (Rabs_triang (rnd (R2 y + R2 v) - (R2 y + R2 v)) (R2 y + R2 v)) as T1. replace (rnd (R2 y + R2 v) - (R2 y + R2 v) + (R2 y + R2 v)) with (rnd (R2 y + R2 v)) in T1 by ring.
  pose proof (Rabs_triang (R2 y) (R2 v)) as T2. lra.
Qed.
Lemma half_fin : forall v, F32 v = true -> F32 (Float32.neg (Float32.div v (Float32.of_int (Int.repr 2)))) = true.
Proof.
  intros v Fv. assert (V2 : R2 (Float32.of_int (Int.repr 2)) = 2) by exact (proj1 (BuddyFloat.fi_val 2 ltac:(lia))).
  assert (F : F32 (Float32.div v (Float32.of_int (Int.repr 2))) = true).
  { unfold Float32.div. match goal with |- context [Binary.Bdiv ?p ?e ?g1 ?g2 ?nan ?md v ?w] => pose proof (Binary.Bdiv_correct p e g1 g2 nan md v w ltac:(rewrite V2; lra)) as HB end.
    rewrite V2 in HB. rewrite Rlt_bool_true in HB; [ rewrite (proj1 (proj2 HB)); exact Fv | ].
    apply Rle_lt_trans with (Rabs (R2 v)); [ | apply Binary.abs_B2R_lt_emax ].
    change fexp32 with (FLT_exp (-149) 24). apply abs_round_le_generic; [ apply FLT_exp_valid; reflexivity | apply valid_rnd_N | | ].
    - apply generic_format_abs. apply (Binary.generic_format_B2R 24 128 v).
    - unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ 2)) by lra. pose proof (Rabs_pos (R2 v)). lra. }
  unfold Float32.neg. rewrite Binary.is_finite_Bopp. exact F.
Qed.
End FLT.
Definition c1 (w : float32) : float32 := if Float.cmp Cgt (Float.of_single w) d75 then Float.to_single d75 else w.
Definition c2 (w : float32) : float32 := if Float.cmp Clt (Float.of_single w) (Float.neg d75) then Float.to_single (Float.neg d75) else w.
Lemma sp75 : Float.to_single d75 = f_75. Proof. apply bits_inj. vm_compute. reflexivity. Qed.
Lemma cap_ok : forall v g, F32 v = true -> F32 g = true -> F32 (c2 (c1 (Float32.sub v g))) = true /\ (Rabs (R2 (c2 (c1 (Float32.sub v g)))) <= 75)%R.
Proof.
  intros v g Fv Fg. destruct p75_val as (P1 & P2). destruct m75_val as (M1 & M2).
  assert (K : forall w, F32 w = true -> (R2 w <= 75)%R -> F32 (c2 w) = true /\ (Rabs (R2 (c2 w)) <= 75)%R).
  { intros w Fw Hw. unfold c2. rewrite sm75, dm75_s, dcmp by assumption. destruct (Float32.cmp Clt w f_m75) eqn:C.
    - split; [ exact M1 | rewrite M2, Rabs_left; lra ].
    - split; [ exact Fw | ]. assert (~ (R2 w < R2 f_m75)%R) by (intros X; apply (proj2 (cmp_R Clt w f_m75 Fw M1)) in X; congruence). rewrite M2 in H. apply Rabs_le. lra. }
  destruct (sub_nn v g Fv Fg) as [F | (s & E)].
  - unfold c1. rewrite d75_s, dcmp by assumption. rewrite <- d75_s, sp75. destruct (Float32.cmp Cgt (Float32.sub v g) f_75) eqn:C; [ apply K; [ exact P1 | lra ] | ].
    apply K; [ exact F | ]. assert (~ (R2 (Float32.sub v g) > R2 f_75)%R) by (intros X; apply (proj2 (cmp_R Cgt _ f_75 F P1)) in X; congruence). lra.
  - rewrite E. destruct s.
    + assert (X : c2 (c1 (Binary.B754_infinity 24 128 true)) = f_m75) by (apply bits_inj; vm_compute; reflexivity). rewrite X, M2. split; [ exact M1 | rewrite Rabs_left; lra ].
    + assert (X : c2 (c1 (Binary.B754_infinity 24 128 false)) = f_75) by (apply bits_inj; vm_compute; reflexivity). rewrite X, P2. split; [ exact P1 | rewrite Rabs_pos_eq; lra ].
Qed.

(* ---- 2. the walk ---- *)
Section CALC.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco bpe bg : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hbpe : Genv.find_symbol ge memory._gGfxPoolEnd = Some bpe.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Hypothesis Ngp : bg <> bpe.
Hypothesis Npp : pool <> bpe.
Hypothesis Ngo : pool <> bg.
Hypothesis Ncp : bco <> pool.
Hypothesis Ncg : bco <> bg.
Hypothesis Nce : bco <> bpe.
Hypothesis Ral : resolves_to ge OrientFoot.GM._alloc_display_list OrientFoot.GM.f_alloc_display_list.
Hypothesis Rag : resolves_to ge math_util._mtxf_align_terrain_normal math_util.f_mtxf_align_terrain_normal.
Hypothesis Ror : resolves_to ge OB._obj_orient_graph OB.f_obj_orient_graph.
Hypothesis Rfr : resolves_to ge OB._calc_obj_friction OB.f_calc_obj_friction.
Hypothesis AP : OrientFoot.a_pins ge.
Hypothesis Hsq : forall va m v m', calls ge OB._sqrtf va m v m' -> m' = m.
Hypothesis Hat : forall va m v m', calls ge OB._atan2s va m v m' -> m' = m /\ exists n, v = Vint n.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
Variable N : block.
Variable J : mem -> Prop.
Hypothesis Jcu : forall m, J m -> cur m.
Hypothesis Jgp : forall m, J m -> exists o, Mem.load Mint32 m bpe 0 = Some (Vptr bg o).
Hypothesis Jnb : forall m, J m -> Ple N (Mem.nextblock m) /\ Plt bg N /\ Plt pool N.
Hypothesis Jnew : forall m m', J m -> fr (fun b _ => ~ Plt b N) m m' -> J m'.
Hypothesis Jst : forall m a v m', J m -> a = 164 \/ a = 176 \/ a = 184 -> Mem.store Mfloat32 m pool (oo + a) v = Some m' -> J m'.
Hypothesis Jyw : forall m n m', J m -> Mem.store Mint32 m pool (oo + 200) (Vint n) = Some m' -> J m'.
Hypothesis Jth : forall m o m', J m -> Mem.store Mint32 m pool (oo + 80) (Vptr bg o) = Some m' -> J m'.
Hypothesis Jal : forall m va t m' vr, J m -> evf m (Internal OrientFoot.GM.f_alloc_display_list) [va] t m' vr -> J m'.
Hypothesis Jag : forall m o bu ou a b t m' vr, J m -> ~ Plt bu N -> Mem.valid_block m bu -> evf m (Internal math_util.f_mtxf_align_terrain_normal) [Vptr bg o; Vptr bu ou; a; b] t m' vr -> J m'.
Lemma old_n : forall m b, J m -> ~ Mem.valid_block m b -> ~ Plt b N.
Proof. intros m b H V P. exact (V (Plt_Ple_trans _ _ _ P (proj1 (Jnb m H)))). Qed.

Theorem orient_J : forall m nx ny nz t m' vr, J m -> evf m (Internal OB.f_obj_orient_graph) [Vptr pool (Ptrofs.repr oo); nx; ny; nz] t m' vr -> J m'.
Proof.
  intros m nx ny nz t m' vr Hj H. fstartv OB.f_obj_orient_graph.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
    rename b1 into x1; rename b2 into x2; rename A1 into Al1; rename A2 into Al2; rename M2 into mA; rename M1 into ma1 end.
  assert (N1 : ~ Plt x1 N) by exact (old_n m _ Hj (Mem.fresh_block_alloc _ _ _ _ _ Al1)).
  assert (J1 : J ma1) by (apply (Jnew m _ Hj); eapply fr_alloc; exact Al1).
  assert (N2 : ~ Plt x2 N) by exact (old_n ma1 _ J1 (Mem.fresh_block_alloc _ _ _ _ _ Al2)).
  assert (J0 : J mA) by (apply (Jnew ma1 _ J1); eapply fr_alloc; exact Al2).
  assert (V2 : Mem.valid_block mA x2) by exact (Mem.valid_new_block _ _ _ _ _ Al2).
  clear Al1 Al2 J1 Hj m. rename mA into m.
  Ltac jfin := match goal with P := retQ _ _ |- _ => unfold P end; evs; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf; apply fr_frees in Hf;
    match goal with J0 : J ?m |- _ => apply (Jnew m _ J0); eapply fr_impl; [ | exact Hf ]; let I := fresh "I" in intros ? ? _ I; vm_compute in I; inb I; subst; assumption end.
  Ltac jns := OrientFoot.asb; let mk := fresh "mk" in let K := fresh "K" in intros mk K;
    match goal with J0 : J ?m |- _ => let Z := fresh "Z" in assert (Z : J mk) by (apply (Jnew m _ J0); eapply fr_impl; [ | exact K ]; intros ? ? _ ->; assumption);
      match goal with V2 : Mem.valid_block m _ |- _ => let Y := fresh "Y" in pose proof (fr_valid _ _ _ _ K V2) as Y; clear V2; rename Y into V2 end; clear K J0; rename Z into J0 end; evs.
  Ltac og := repeat lazymatch goal with
    | |- wp _ _ (Ssequence _ _) _ _ _ => stp
    | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
    | |- wp _ _ Sskip _ _ _ => stp
    | |- wp _ _ (Sassign (Ederef _ _) _) _ _ _ => jns
    | |- wp _ _ _ _ _ _ => fail
    | |- _ => progress evs end.
  og. apply OrientFoot.if_any; [ stp; jfin | ]. og. apply OrientFoot.if_any; [ stp; jfin | ]. og.
  apply wp_call_ev; [ reflexivity | ]. intros le va _ Ev w m1 (bf & fd & t1 & F1 & F2 & C).
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end. rewrite (OrientFoot.res_f _ _ _ Ral _ _ F1 F2) in C. clear F1 F2.
  destruct (Jgp _ J0) as (oA & LA). destruct (OrientFoot.alloc_run _ Hcenv _ _ _ _ _ _ _ _ Hbpe LA C) as (K & _ & W). apply (Jal _ _ _ _ _ J0) in C.
  pose proof (fr_valid _ _ _ _ K V2) as V3. clear K V2 LA J0. rename C into J0. rename V3 into V2.
  evs. stp. evs. destruct W as [-> | (ow & ->)].
  { stp. apply OrientFoot.null_if; [ clo; reflexivity | ]. stp. jfin. }
  stp. apply OrientFoot.if_any; [ stp; jfin | ]. stp. og.
  apply wp_call_ev; [ reflexivity | ]. intros lx va A Ev vx my C.
  match type of Ev with eval_exprlist ?g0 ?e0 ?l0 ?mm0 (?a1 :: ?a2 :: _) _ _ =>
    assert (PA : OrientFoot.PB g0 e0 l0 mm0 a1 bg) by OrientFoot.pbk; assert (PC : OrientFoot.PB g0 e0 l0 mm0 a2 x2) by OrientFoot.pbk end.
  pose proof (OrientFoot.arg1 _ _ _ _ _ _ _ _ _ _ PA eq_refl Ev) as (o1 & vs & Eq1).
  inversion Ev as [| ? ? ? ? ? ? ? _ _ Ev2]; subst. match goal with Y : _ :: _ = Vptr bg o1 :: vs |- _ => injection Y as -> ->  | _ => idtac end.
  pose proof (OrientFoot.arg1 _ _ _ _ _ _ _ _ _ _ PC eq_refl Ev2) as (o2 & vs2 & Eq2). subst.
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end.
  destruct C as (bf' & fd' & t2 & F1 & F2 & C). rewrite (OrientFoot.res_f _ _ _ Rag _ _ F1 F2) in C. clear F1 F2 PA PC.
  match goal with J0 : J ?mz |- _ => match type of C with eval_funcall _ _ mz _ _ _ _ _ => apply (Jag mz _ _ _ _ _ _ _ _ J0 N2 V2) in C; clear J0 V2; rename C into J0 end end. evs.
  stp. split; [ reflexivity | ]. evs. intros mz S. rewrite !padd_repr in S. rewrite Ptrofs.unsigned_repr in S by num. replace (oo + 0 + 0 + 80) with (oo + 80) in S by lia.
  apply (Jth _ _ _ J0) in S. clear J0. rename S into J0. evs. jfin.
Qed.

(* the friction out-cell *)
Theorem fric_fr : forall m bF o a t m' vr, evf m (Internal OB.f_calc_obj_friction) [Vptr bF o; a] t m' vr -> fr (fun b _ => b = bF) m m'.
Proof.
  intros m bF o a t m' vr H. fstart OB.f_calc_obj_friction.
  Ltac fg := repeat lazymatch goal with
    | |- wp _ _ (Ssequence _ _) _ _ _ => stp
    | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
    | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply OrientFoot.if_any
    | |- wp _ _ Sskip _ _ _ => stp
    | |- wp _ _ (Sassign _ _) _ _ _ => OrientFoot.asb; let mk := fresh "mk" in let K := fresh "K" in intros mk K; evs
    | |- wp _ _ _ _ _ _ => fail
    | |- _ => progress evs end.
  fg. all: match goal with P := retQ _ _ |- _ => unfold P end; evs; exact K.
Qed.

Definition low (y : float32) : Prop := F32 y = true /\ (IZR (-8192) <= R2 y)%R.
Definition rgc (d : Z) : Prop := 80 <= d < 84 \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 200 <= d < 204.
Definition Cr : reg := fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ exists d, rgc d /\ i = oo + d).
Definition KC (m : mem) (y v : float32) (mk : mem) : Prop := J mk /\ fr (fun b i => Cr b i \/ ~ Mem.valid_block m b) m mk
  /\ Mem.load Mfloat32 mk pool (oo + 164) = Some (Vsingle y) /\ Mem.load Mfloat32 mk pool (oo + 176) = Some (Vsingle v).
Ltac grd := match goal with A : KC _ _ _ _ |- _ => let L := fresh "L" in pose proof (Jcu _ (proj1 A)) as L; stp; vk; gl; evs; ldk; clear L; evs end.
(* a store at oo + a of a known float, off y and v *)
Lemma kc_oth : forall m y v mk ch a w m1, KC m y v mk -> 80 <= a -> a + size_chunk ch <= 164 \/ 184 <= a -> (forall i, a <= i < a + size_chunk ch -> rgc i) ->
  Mem.store ch mk pool (oo + a) w = Some m1 -> J m1 -> KC m y v m1.
Proof.
  intros m y v mk ch a w m1 (_ & F & A & B) Ha Hb R S J1. pose proof (size_chunk_pos ch) as Sz. split; [ exact J1 | split; [ | split ] ].
  - eapply fr_trans; [ exact F | ]. apply (fr_store _ _ _ _ _ _ _ S). intros i Hi. left. right. split; [ reflexivity | ]. exists (i - oo). split; [ apply R; lia | lia ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact A | right; cbn [size_chunk]; lia ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact B | right; cbn [size_chunk]; lia ].
Qed.
Lemma kc_y : forall m y v mk w m1, KC m y v mk -> Mem.store Mfloat32 mk pool (oo + 164) (Vsingle w) = Some m1 -> KC m w v m1.
Proof.
  intros m y v mk w m1 (J1 & F & A & B) S. split; [ exact (Jst _ _ _ _ J1 (or_introl eq_refl) S) | split; [ | split ] ].
  - eapply fr_trans; [ exact F | ]. apply (fr_store _ _ _ _ _ _ _ S). cbn [size_chunk]. intros i Hi. left. right. split; [ reflexivity | ]. exists (i - oo). unfold rgc. lia.
  - exact (Mem.load_store_same _ _ _ _ _ _ S).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact B | right; cbn [size_chunk]; lia ].
Qed.
Lemma kc_v : forall m y v mk w m1, KC m y v mk -> Mem.store Mfloat32 mk pool (oo + 176) (Vsingle w) = Some m1 -> KC m y w m1.
Proof.
  intros m y v mk w m1 (J1 & F & A & B) S. split; [ exact (Jst _ _ _ _ J1 (or_intror (or_introl eq_refl)) S) | split; [ | split ] ].
  - eapply fr_trans; [ exact F | ]. apply (fr_store _ _ _ _ _ _ _ S). cbn [size_chunk]. intros i Hi. left. right. split; [ reflexivity | ]. exists (i - oo). unfold rgc. lia.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact A | right; cbn [size_chunk]; lia ].
  - exact (Mem.load_store_same _ _ _ _ _ _ S).
Qed.
Lemma kc_new : forall m y v mk b m1, KC m y v mk -> ~ Plt b N -> ~ Mem.valid_block m b -> fr (fun b' _ => b' = b) mk m1 -> KC m y v m1.
Proof.
  intros m y v mk b m1 (J1 & F & A & B) Nb Nv K. assert (Np : pool <> b) by (intros ->; exact (Nb (proj2 (proj2 (Jnb _ J1))))). split; [ | split; [ | split ] ].
  - apply (Jnew mk m1 J1). eapply fr_impl; [ | exact K ]. intros ? ? _ ->. exact Nb.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact K ]. intros ? ? _ ->. right. exact Nv.
  - exact (fr_keep _ _ _ _ _ _ _ K A (fun _ _ E => Np E)).
  - exact (fr_keep _ _ _ _ _ _ _ K B (fun _ _ E => Np E)).
Qed.
Lemma kc_orient : forall m y v mk nx ny nz t m1 vr, KC m y v mk -> evf mk (Internal OB.f_obj_orient_graph) [Vptr pool (Ptrofs.repr oo); nx; ny; nz] t m1 vr -> KC m y v m1.
Proof.
  intros m y v mk nx ny nz t m1 vr (J1 & F & A & B) H. pose proof (orient_J _ _ _ _ _ _ _ J1 H) as J2. destruct (Jgp _ J1) as (o & Lp). destruct (Jnb _ J1) as (N1 & N2 & N3).
  assert (Vg : Mem.valid_block mk bg) by exact (Plt_Ple_trans _ _ _ N2 N1). assert (Vp : Mem.valid_block mk pool) by exact (Plt_Ple_trans _ _ _ N3 N1).
  assert (K : fr (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) mk m1) by (eapply OrientFoot.orient_run; try exact H; eassumption).
  split; [ exact J2 | split; [ | split ] ].
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact K ]. intros b i _ [E | (E & R)]; left; [ left; exact E | right; split; [ exact E | exists (i - oo); unfold rgc; lia ] ].
  - apply (fr_keep _ _ _ _ _ _ _ K A). cbn [size_chunk]. intros i Hi [[E | E] | (_ & R)]; [ exact (Ngo E) | exact (Npp E) | lia ].
  - apply (fr_keep _ _ _ _ _ _ _ K B). cbn [size_chunk]. intros i Hi [[E | E] | (_ & R)]; [ exact (Ngo E) | exact (Npp E) | lia ].
Qed.
Lemma bop_any : forall m op t1 t2 v1 v2 (K : val -> Prop), (forall v, K v) -> bop ge m op t1 t2 v1 v2 K.
Proof. intros m op t1 t2 v1 v2 K H. unfold bop. repeat first [ apply H | (intros; apply H) | match goal with |- context [match ?x with _ => _ end] => destruct x end ]. Qed.
Lemma cst_any : forall m v t1 t2 (K : val -> Prop), (forall v, K v) -> cst m v t1 t2 K.
Proof. intros m v t1 t2 K H. unfold cst. repeat first [ apply H | (intros; apply H) | match goal with |- context [match ?x with _ => _ end] => destruct x end ]. Qed.
Theorem calc_J : forall m fl h vx vz y v g t m' vr, J m -> Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 m pool (oo + 176) = Some (Vsingle v) ->
  Mem.load Mfloat32 m pool (oo + 228) = Some (Vsingle g) -> F32 y = true -> F32 v = true -> F32 g = true -> low h ->
  evf m (Internal OB.f_calc_new_obj_vel_and_pos_y) [fl; Vsingle h; vx; vz] t m' vr ->
  J m' /\ fr Cr m m' /\ exists y' v', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v') /\ low y' /\ F32 v' = true.
Proof.
  intros m fl h vx vz y v g t m' vr Hj Ly Lv Lg Fy Fv Fg Hh H. destruct (cap_ok v g Fv Fg) as (Fc & Hc).
  pose proof (add_near y _ Fy Fc Hc) as Fs. fstartv OB.f_calc_new_obj_vel_and_pos_y.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF; rename A1 into Al; rename M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al).
  assert (NP : ~ Plt bF N) by exact (old_n m _ Hj NF).
  assert (F0 : fr none m mA) by (eapply fr_alloc; exact Al). assert (Al' := tt). clear Al Al'.
  assert (Vp : Mem.valid_block m pool) by exact (load_valid _ _ _ _ _ Ly).
  assert (LgA : Mem.load Mfloat32 mA pool (oo + 228) = Some (Vsingle g)) by (rewrite (none_ld _ _ _ _ _ F0 Vp); exact Lg).
  assert (I0 : KC m y v mA).
  { split; [ apply (Jnew m mA Hj); eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | split; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | ] ].
    split; rewrite (none_ld _ _ _ _ _ F0 Vp); assumption. }
  assert (LgM := Lg). clear F0 LgA Hj Ly Lv Lg.
  set (LN := [(OB._objFloorY, Vsingle h)] : lenv).
  assert (KG : forall mk yy vv, KC m yy vv mk -> Mem.load Mfloat32 mk pool (oo + 228) = Some (Vsingle g)).
  { intros mk yy vv (_ & F & _). apply (fr_keep _ _ _ _ _ _ _ F LgM). cbn [size_chunk]. intros i Hi [[[E | E] | (_ & d & R & E)] | E]; [ exact (Ngo E) | exact (Npp E) | unfold rgc in R; lia | exact (E Vp) ]. }
  Ltac un := match goal with I : KC ?m ?yy ?vv ?mk, KG : forall mk yy vv, KC _ yy vv mk -> _ |- _ =>
    let a := fresh "Lc" in let b := fresh "Ly" in let c := fresh "Lv" in let d := fresh "Lg" in
    pose proof (Jcu _ (proj1 I)) as a; pose proof (proj1 (proj2 (proj2 I))) as b; pose proof (proj2 (proj2 (proj2 I))) as c; pose proof (KG _ _ _ I) as d end.
  Ltac ks := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S;
    match type of S with Mem.store _ ?mk pool ?z _ = _ => first [ replace z with (oo + 164) in S by lia | replace z with (oo + 176) in S by lia ];
      match goal with I : KC _ _ _ mk |- _ => first [ apply (kc_y _ _ _ _ _ _ I) in S | apply (kc_v _ _ _ _ _ _ I) in S ];
        repeat match goal with K : Mem.load _ mk _ _ = _ |- _ => clear K end; clear I end end; un; evs.
  Ltac n3 := lazymatch goal with |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ => ks | _ => nx1 end.
  Ltac nrml := lazymatch goal with |- lsub _ _ /\ _ => idtac | _ => split; [ reflexivity | ] end.
  Ltac kend := nrml; split; [ known | ].
  do 3 (stp; apply wp_seta; intros ?; evs).
  Ltac yb := apply WallMiss.cond_b; let C := fresh "C" in intros C.
  apply (wp_join _ _ _ _ _ LN (KC m y (Float32.sub v g))).
  { un. repeat n3. unfold LN. kend. assumption. }
  clear mA I0. intros m1 I0.
  apply (wp_join _ _ _ _ _ LN (KC m y (c1 (Float32.sub v g)))).
  { unfold LN. un. repeat n3. yb; repeat n3; kend; unfold c1; dv; rewrite C; assumption. }
  clear m1 I0. intros m1 I0.
  apply (wp_join _ _ _ _ _ LN (KC m y (c2 (c1 (Float32.sub v g))))).
  { unfold LN. un. repeat n3. yb; repeat n3; kend; unfold c2 at 1; dv; rewrite C; assumption. }
  clear m1 I0. intros m1 I0. set (vq := c2 (c1 (Float32.sub v g))) in *. clearbody vq.
  apply (wp_join _ _ _ _ _ LN (KC m (Float32.add y vq) vq)).
  { unfold LN. un. repeat n3. kend. assumption. }
  clear m1 I0. intros m1 I0. set (yq := Float32.add y vq) in *. clearbody yq.
  apply (wp_join _ _ _ _ _ LN (fun mk => exists y' v', low y' /\ F32 v' = true /\ KC m y' v' mk)).
  { unfold LN. un. repeat n3. yb.
    - repeat n3. yb; repeat n3; kend; (do 2 eexists; split; [ exact Hh | split; [ | eassumption ] ]); [ exact (half_fin vq Fc) | vm_compute; reflexivity ].
    - repeat n3. kend. exists yq, vq. split; [ | split; [ exact Fc | assumption ] ]. split; [ exact Fs | ].
      assert (~ (R2 yq < R2 h)%R) by (intros X; apply (proj2 (cmp_R Clt yq h Fs (proj1 Hh))) in X; congruence). pose proof (proj2 Hh). lra. }
  clear m1 I0. intros m1 (y' & v' & Hy & Fv' & I0).
  assert (Fin : forall mk, KC m y' v' mk -> forall mf, Mem.free_list mk [(bF, 0, 4)] = Some mf ->
    J mf /\ fr Cr m mf /\ exists y' v', Mem.load Mfloat32 mf pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 mf pool (oo + 176) = Some (Vsingle v') /\ low y' /\ F32 v' = true).
  { intros mk I mf Hf. apply fr_frees in Hf. cbn [map fst In] in Hf. assert (K : fr (fun b' _ => b' = bF) mk mf) by (eapply fr_impl; [ | exact Hf ]; intros ? ? _ [E | []]; congruence).
    destruct (kc_new _ _ _ _ _ _ I NP NF K) as (J1 & F1 & A1 & B1). split; [ exact J1 | split; [ exact (fr_new _ _ _ F1) | ] ]. exists y', v'. auto. }
  Ltac fin1 Fin := match goal with P := retQ _ _ |- _ => unfold P end; evs; eapply Fin; eassumption.
  Ltac cu := stp; vk; gl; un; evs; ldk; evs.
  Ltac gw := repeat lazymatch goal with
    | |- wp _ _ (Ssequence _ _) _ _ _ => stp
    | |- wp _ _ (Sset _ (Evar OB._gCurrentObject _)) _ _ _ => cu
    | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
    | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply OrientFoot.if_any
    | |- wp _ _ Sskip _ _ _ => stp
    | |- wp _ _ _ _ _ _ => fail
    | |- _ => progress evs end.
  unfold LN. clear LN.
  Ltac jdone := split; [ reflexivity | split; [ let X := fresh in intros ? ? X; cbn [fnd] in X; discriminate X | assumption ] ].
  Ltac jn T G := apply (wp_join _ _ _ _ _ (@nil (ident * val)) T); [ G | ];
    match goal with I : KC _ _ _ ?mk |- _ => clear dependent mk end; let m1 := fresh "m1" in let I := fresh "I0" in intros m1 I; evs.
  jn (KC m y' v') ltac:(gw; jdone). apply OrientFoot.if_any; [ | stp; fin1 Fin ].
  apply (wp_join _ _ _ _ _ (@nil (ident * val)) (KC m y' v')).
  { stp. cu. apply wp_call_ev; [ reflexivity | ]. intros le va A Ev w m2 (bf & fd & t1 & F1 & F2 & C). rewrite (Ror _ _ F1 F2) in C.
    repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end.
    match goal with Y : eval_expr _ _ _ _ (Etempvar OB._t'14 _) ?v |- _ => pose proof (A OB._t'14 _ eq_refl) as Q; inv Y;
      [ | match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Z end ]; match goal with Z : le ! _ = Some v |- _ => rewrite Q in Z; injection Z as <- end;
      match goal with Z : sem_cast (Vptr pool _) _ _ _ = Some ?w |- _ => change (Some (Vptr pool (Ptrofs.repr oo)) = Some w) in Z; injection Z as <- end end.
    split; [ reflexivity | split; [ intros ? ? X; discriminate X | ] ]. exact (kc_orient _ _ _ _ _ _ _ _ _ _ I0 C). }
  clear m1 I0. intros m1 I0.
  jn (KC m y' v') ltac:(gw; jdone). jn (KC m y' v') ltac:(gw; jdone). jn (KC m y' v') ltac:(gw; jdone). jn (KC m y' v') ltac:(gw; jdone).
  apply (wp_join _ _ _ _ _ (@nil (ident * val)) (KC m y' v')).
  { apply wp_seq. assert (JD : forall o L' mk, o = Out_normal /\ KC m y' v' mk -> o = Out_normal /\ lsub (@nil (ident * val)) L' /\ KC m y' v' mk) by (intros o L' mk (E & K); split; [ exact E | split; [ intros ? ? X; discriminate X | exact K ] ]).
    apply OrientFoot.if_any; apply wp_seta; intros ?; evs.
    all: apply OrientFoot.if_any; [ | stp; apply JD; auto ].
    all: stp; apply wp_call_ev; [ reflexivity | ]; intros le va A Ev w m2 C; destruct (Hat _ _ _ _ C) as (-> & n & ->); clear C Ev A.
    all: stp; cu; stp; repeat (try progress cpos; first [ stp | gl ]).
    all: split; [ reflexivity | ]; repeat cpos; intros m2 S; ofs S; match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + 200) in S by lia end; apply JD; split; [ reflexivity | ].
    all: refine (kc_oth _ _ _ _ _ 200 _ _ I0 ltac:(lia) (or_intror _) _ S (Jyw _ _ _ (proj1 I0) S)); [ lia | cbn [size_chunk]; unfold rgc; intros; lia ]. }
  clear m1 I0. intros m1 I0.
  stp. apply wp_call_ev; [ reflexivity | ]. intros le va A Ev w m2 (bf & fd & t1 & F1 & F2 & C). rewrite (Rfr _ _ F1 F2) in C.
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end.
  match goal with Y : eval_expr _ _ _ _ (Eaddrof _ _) ?v |- _ => inv Y; [ | match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Z end ] end.
  match goal with Y : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Y; match goal with Z : _ ! OB._objFriction = _ |- _ => cbn in Z; first [ discriminate Z | injection Z as <- ] end end.
  match goal with Z : sem_cast (Vptr bF _) _ _ _ = Some ?w |- _ => change (Some (Vptr bF Ptrofs.zero) = Some w) in Z; injection Z as <- end.
  apply fric_fr in C. pose proof (kc_new _ _ _ _ _ _ I0 NP NF C) as I2. clear dependent m1. rename I2 into I0. clear A.
  evs. stp. apply wp_call_ev; [ reflexivity | ]. intros lx vx1 A Ev w2 m3 C. rewrite (Hsq _ _ _ _ C) in *. clear C A Ev m3. evs.
  stp. cu. stp. apply wp_seta. intros v8. evs. stp. repeat (try progress cpos; first [ stp | gl ]).
  split; [ reflexivity | ]. apply bop_any. intros vp. apply cst_any. intros vc. repeat cpos. intros m3 S. ofs S.
  match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + 184) in S by lia end.
  assert (I3 : KC m y' v' m3) by (refine (kc_oth _ _ _ _ _ 184 _ _ I0 ltac:(lia) (or_intror _) _ S (Jst _ _ _ _ (proj1 I0) (or_intror (or_intror eq_refl)) S)); [ lia | cbn [size_chunk]; unfold rgc; intros; lia ]).
  fin1 Fin.
Qed.
End CALC.
