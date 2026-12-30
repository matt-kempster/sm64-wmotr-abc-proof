(* SplashRun.v -- bhvWaterSplash's one native where the level has no water: the first call puts the splash at y = -11000, and no call spawns a droplet *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require behavior_actions behavior_script surface_collision.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require BhvStep RenderAnim GeoVals StepCalls ObjPhase ObjWorld CollWalk LandSim ObjLoop WMotRWorld.
Import ListNotations.
Local Open Scope Z_scope.
Module RA := RenderAnim.
Module BX := BhvStep.
Definition Y11 : val := WMotRWorld.f32z (-11000).
Definition SPR : function := behavior_actions.f_bhv_water_splash_spawn_droplets.
Lemma dm_fwl : (prog_defmap surface_collision.prog) ! surface_collision._find_water_level = Some (Gfun (Internal surface_collision.f_find_water_level)).
Proof. vm_compute. reflexivity. Qed.

Section R.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bco pool : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
Notation xs := (exec_stmt function_entry2 G empty_env).
Lemma Hoc : 0 <= oo <= 145312. Proof. unfold ObjWorld.NSLOT, ObjWorld.OSZ in *. lia. Qed.
Lemma np : pool <> bco.
Proof. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp Hco) as E. discriminate E. Qed.

(* o->rawData.asF32[6 + j] *)
Lemma rdf : forall le m p j v, 0 <= j < 3 -> le ! p = Some (Vptr pool (Ptrofs.repr oo)) ->
  eval_expr G empty_env le m (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar p (tptr (Tstruct behavior_script._Object noattr))) (Tstruct behavior_script._Object noattr))
     behavior_script._rawData (Tunion behavior_script.__764 noattr)) behavior_script._asF32 (tarray tfloat 80))
     (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr j) tint) tint) (tptr tfloat)) tfloat) v ->
  Mem.load Mfloat32 m pool (oo + 160 + 4 * j) = Some v.
Proof.
  intros le m p j v Hj Lp H. apply (BX.ev_deref _ _ _ _ _ tfloat Mfloat32 _ eq_refl) in H as (b & o & Ea & Hl).
  destruct (BX.lv_rawf_any lp H12 _ _ _ _ _ _ _ (eval_Ederef _ _ _ _ _ tfloat _ _ Ea)) as (b0 & o0 & vi & Hpr & _ & Ei & Ex).
  rewrite Lp in Hpr. injection Hpr as <- <-. apply RA.ev_binop in Ei as (i1 & i2 & E1 & E2 & Es). apply RA.ev_const in E1. apply RA.ev_const in E2. subst i1 i2.
  change (Some (Vint (Int.add (Int.repr 6) (Int.repr j))) = Some vi) in Es. injection Es as <-.
  apply (BX.raw_cidx lp _ _ _ (6 + j) _ _ _ Hoc ltac:(lia)) in Ex as (<- & Eo); [ | rewrite Int.add_unsigned, !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity ].
  cbn [Mem.loadv] in Hl. rewrite Eo in Hl. replace (oo + 160 + 4 * j) with (oo + 136 + 4 * (6 + j)) by lia. exact Hl.
Qed.
Lemma set_cur : forall le m x t le' m' out, xs le m (Sset x (Evar behavior_script._gCurrentObject (tptr (Tstruct behavior_script._Object noattr)))) t le' m' out ->
  cur m -> le' = PTree.set x (Vptr pool (Ptrofs.repr oo)) le /\ m' = m /\ out = Out_normal.
Proof. intros. eapply BX.ld_cur; eassumption. Qed.

Definition s1 : statement := match fn_body SPR with Ssequence a _ => a | s => s end.
Definition s2 : statement := match fn_body SPR with Ssequence _ b => b | s => s end.
Ltac kil Xk Xnk := exfalso; exact (Xnk (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Xk eq_refl)).
Ltac sq X Y Z := apply RA.seq_inv in X as [(? & ? & ? & ? & Y & Z) | (Y & Z)]; [ | kil Y Z ].
Lemma s1_run : forall le m t le' m' out, xs le m s1 t le' m' out -> cur m -> GeoVals.env_null G m ->
  Mem.load Mfloat32 m pool (oo + 164) = Some Y11 \/ Mem.load Mint32 m pool (oo + 340) = Some (Vint Int.zero) ->
  (m' = m \/ Mem.store Mfloat32 m pool (oo + 164) Y11 = Some m') /\ Mem.load Mfloat32 m' pool (oo + 164) = Some Y11.
Proof.
  intros le m t le' m' out X Lc En Hy. cbn [s1 SPR behavior_actions.f_bhv_water_splash_spawn_droplets fn_body] in X.
  sq X X1 X2. apply set_cur in X1 as (-> & -> & _); [ | exact Lc ]. sq X2 X3 X4.
  apply RA.set_inv in X3 as (v6 & E6 & -> & -> & _).
  apply (BX.ev_deref _ _ _ _ _ tint Mint32 _ eq_refl) in E6 as (b & o & Ea & Hl).
  destruct (CollWalk.lv_rawk lp H12 _ _ _ _ _ _ _ _ _ (BX.ufo_s32 lp H12) (eval_Ederef G empty_env _ m _ tint _ _ Ea)) as (b0 & o0 & Hpr & _ & Ex).
  rewrite PTree.gss in Hpr. injection Hpr as <- <-.
  cbn in Ex. injection Ex as <- <-. cbn [Mem.loadv] in Hl. unfold Ptrofs.of_ints in Hl. rewrite Int.signed_repr in Hl by (cbn; lia).
  rewrite BX.raw_addr in Hl by (pose proof Hoc; lia).
  replace (oo + 136 + 4 * 51) with (oo + 340) in Hl by lia.
  apply RA.if_inv in X4 as (vc & c & Ec & Bc & X4). destruct c.
  2: { apply RA.skip_inv in X4 as (-> & _ & _). split; [ left; reflexivity | ]. destruct Hy as [Y | T]; [ exact Y | exfalso ].
    rewrite Hl in T. injection T as ->. apply RA.ev_binop in Ec as (a1 & a2 & A1 & A2 & Es). apply RA.ev_temp in A1. rewrite PTree.gss in A1. injection A1 as <-.
    apply RA.ev_const in A2. subst a2. cbn in Es. injection Es as <-. cbn in Bc. discriminate Bc. }
  clear Hy Ec Bc Hl. sq X4 Y1 Y2. sq Y1 Y3 Y4. apply set_cur in Y3 as (-> & -> & _); [ | exact Lc ]. sq Y4 Y5 Y6. apply RA.set_inv in Y5 as (v9 & _ & -> & -> & _).
  sq Y6 Y7 Y8. apply set_cur in Y7 as (-> & -> & _); [ | exact Lc ]. sq Y8 Y9 Y10. apply RA.set_inv in Y9 as (v11 & _ & -> & -> & _).
  apply RA.call_inv in Y10 as (ta & tr & cc & vf & va & fd & vr & Cf & Ef & _ & Ff & _ & Ev & -> & _). apply LandSim.evar_fn in Ef as (bf & Sf & ->).
  rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_surf lp H12) dm_fwl _ _ Sf Ff) in Ev.
  pose proof (StepCalls.wat_same G _ _ _ _ _ Ev) as Em. pose proof (GeoVals.wat_val _ _ _ _ _ _ En Ev) as Er. subst vr.
  match type of Em with ?a = _ => subst a end. cbn [set_opttemp] in Y2.
  sq Y2 Z1 Z2. apply set_cur in Z1 as (-> & -> & _); [ | exact Lc ].
  apply RA.assign_inv in Z2 as (b2 & o2 & bf2 & w2 & w3 & Lv & Ew & Ca & As & _ & _).
  destruct (BX.lv_rawf_any lp H12 _ _ _ _ _ _ _ Lv) as (b3 & o3 & vi & Hpr & -> & Ei & Ex).
  rewrite PTree.gss in Hpr. injection Hpr as <- <-. apply RA.ev_binop in Ei as (i1 & i2 & E1 & E2 & Es). apply RA.ev_const in E1. apply RA.ev_const in E2. subst i1 i2.
  change (Some (Vint (Int.add (Int.repr 6) (Int.repr 1))) = Some vi) in Es. injection Es as <-. apply (BX.raw_cidx lp _ _ _ 7 _ _ _ Hoc ltac:(lia)) in Ex as (<- & Eo2); [ | reflexivity ].
  apply RA.ev_temp in Ew. rewrite PTree.gso in Ew by discriminate. rewrite PTree.gss in Ew. injection Ew as <-. cbn in Ca. injection Ca as <-.
  pose proof (RA.store_by_value _ tfloat _ _ _ _ _ _ Mfloat32 eq_refl eq_refl As) as S. rewrite Eo2 in S. replace (oo + 136 + 4 * 7) with (oo + 164) in S by lia.
  split; [ right; exact S | exact (Mem.load_store_same _ _ _ _ _ _ S) ].
Qed.
Lemma s2_run : forall le m t le' m' out, xs le m s2 t le' m' out -> cur m -> Mem.load Mfloat32 m pool (oo + 164) = Some Y11 -> m' = m.
Proof.
  intros le m t le' m' out X Lc Hy. cbn [s2 SPR behavior_actions.f_bhv_water_splash_spawn_droplets fn_body] in X.
  apply RA.seq_inv in X as [(? & ? & ? & ? & X1 & X2) | (X1 & Xn)]; [ | kil X1 Xn ]. apply set_cur in X1 as (-> & -> & _); [ | exact Lc ].
  apply RA.seq_inv in X2 as [(? & ? & ? & ? & X3 & X4) | (X3 & Xn)]; [ | kil X3 Xn ].
  apply RA.set_inv in X3 as (v & Ev & -> & -> & _). apply (rdf _ _ _ 1) in Ev; [ | lia | apply PTree.gss ].
  replace (oo + 160 + 4 * 1) with (oo + 164) in Ev by lia. rewrite Hy in Ev. injection Ev as <-.
  apply RA.if_inv in X4 as (vc & c & Ec & Bc & X4). destruct c; [ exfalso | exact (proj1 (RA.skip_inv _ _ _ _ _ _ _ _ X4)) ].
  apply RA.ev_binop in Ec as (a1 & a2 & A1 & A2 & Es). apply RA.ev_temp in A1. rewrite PTree.gss in A1. injection A1 as <-.
  apply RA.ev_binop in A2 as (d1 & d2 & D1 & D2 & Ed). apply RA.ev_const in D2. subst d2. inv D1; [ | match goal with K : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply RA.ev_const in K; subst end.
  match goal with K : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in K; injection K as <- end.
  cbn in Ed. injection Ed as <-. unfold Y11, WMotRWorld.f32z in Es. vm_compute in Es. injection Es as <-. vm_compute in Bc. discriminate Bc.
Qed.

Theorem sd_run : forall m t m' vr, eval_funcall function_entry2 G m (Internal SPR) [] t m' vr -> cur m -> GeoVals.env_null G m ->
  Mem.load Mfloat32 m pool (oo + 164) = Some Y11 \/ Mem.load Mint32 m pool (oo + 340) = Some (Vint Int.zero) ->
  (m' = m \/ Mem.store Mfloat32 m pool (oo + 164) Y11 = Some m') /\ Mem.load Mfloat32 m' pool (oo + 164) = Some Y11.
Proof.
  intros m t m' vr H Lc En Hy. apply BX.fcall_inv in H as (le1 & le2 & out & _ & X & _); [ | reflexivity ].
  change (fn_body SPR) with (Ssequence s1 s2) in X. apply RA.seq_inv in X as [(t1 & lm & mm & t2 & X1 & X2) | (X1 & Xn)].
  - destruct (s1_run _ _ _ _ _ _ X1 Lc En Hy) as (A & B). assert (Lc2 : cur mm).
    { destruct A as [-> | S]; [ exact Lc | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (not_eq_sym np)); exact Lc ]. }
    rewrite (s2_run _ _ _ _ _ _ X2 Lc2 B). exact (conj A B).
  - exact (s1_run _ _ _ _ _ _ X1 Lc En Hy).
Qed.
End R.
