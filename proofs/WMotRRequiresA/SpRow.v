(* ====================================================================== *)
(* SpRow (GOAL 2): the case ACT_SPAWN_NO_SPIN_AIRBORNE (Mario's fall into *)
(* the level) of the cutscene dispatcher.                                 *)
(* SpWk walks launch_mario_until_land (an air step, then maybe the spawn  *)
(* landing).  After it the water test is false: the row of that walk      *)
(* keeps waterLevel = -11000 and pos[1] >= -11000 (ProRows.plunge_skip),  *)
(* so set_water_plunge_action is not called and the handler returns 0.    *)
(* ====================================================================== *)

From Coq Require Import List ZArith Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep Linking.
From SM64.Generated Require mario_actions_cutscene level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld.
From SM64.Proofs Require Import RealFrameLinked AirborneSurface NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor FloorHeight FloorExec AirXc AirRun AirWr AirMatch AirMove
  AirSum FfClass AirStart ExtInert FfWorld FrameSplit FfKeepCheck WithGe BoxCheck FfRun KbRun KbRow RetOk MvRun MvKeep StatSplit SpWk.
From SM64.Proofs.WMotRRequiresA Require AirSplit MvClass SfRow ProRows.
Import ListNotations.

Module CUT := mario_actions_cutscene.

Lemma dm_sp : (prog_defmap CUT.prog) ! CUT._act_spawn_no_spin_airborne
  = Some (Gfun (Internal CUT.f_act_spawn_no_spin_airborne)).
Proof. vm_compute. reflexivity. Qed.

Section SP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.

(* KbRun.kb_final at this action: it is no air_entry, but a pas_entry *)
Lemma sp_kfinal : kfinal lp 6450 spA.
Proof.
  intros m0 gp GPO MC FD.
  intros E t m' vres c0 EO PC EV RC Hb FRO.
  destruct (kbcheck_lp lp H12 6450 spA spcheck12) as (cs & RUN & W).
  assert (MM0 : MMg G NBF (R0F G) gtabF (kvK 6450 G) m0 (ufF G m0 gp) gp E m0 (g0F G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0F G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0F g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  destruct (sx_call_sound G NBF (R0F G) gtabF (kvK 6450 G) (xcK 6450 G) jkeys mergeK true m0 (ufF G m0 gp) gp
              GPO MC (xcK_sound lp H12 Hdma Hsq Hsqf 6450 m0 gp GPO MC FD) 3000 (g0F G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV) as (c & Hin & CMc).
  destruct c as [gs r]. destruct CMc as (E' & X & MM & DR & _).
  pose proof (W _ Hin) as OK. unfold kbk_ok in OK. cbn [fst] in OK.
  apply andb_true_iff in OK as [OK BX].
  apply andb_true_iff in OK as [OK RT]. apply andb_true_iff in OK as [OK FK].
  exists E', gs. split; [exact X | split; [exact MM | split; [exact FK |]]].
  split; [exact (box_sound _ _ _ _ _ _ _ _ GPO E' m' gs kX _ MM (ufF_kX_out G m0 gp) _ BX) |].
  destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  destruct (X RO ltac:(vm_compute; reflexivity)) as (BO & BaO & _).
  assert (HO0 : Mem.load Mint32 m0 (e_blk E' RM) oMO = Some (Vptr (e_blk E' RO) (e_base E' RO))).
  { destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [cbn [kvK]; left; reflexivity |].
    rewrite BM, BaO, BO. rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    cbn [SymExec2.den] in L. rewrite Ptrofs.add_zero in L. exact L. }
  assert (Hact0 : c_action c0 = Int.repr 6450).
  { destruct (KV RM 12%Z Mint32 (Sconst (Vint (Int.repr 6450)))) as (_ & _ & L);
      [cbn [kvK]; right; left; reflexivity |].
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    destruct RC as (HA & _). change OFS_ACTION with 12%Z in HA. rewrite HA in L. cbn [den] in L.
    injection L as ->. reflexivity. }
  assert (Hact : pas_entry (c_action c0) (state_of c0) = true) by (rewrite Hact0; reflexivity).
  split; [rewrite <- BM; exact (ret_sound G NBF (R0F G) gtabF (kvK 6450 G) m0 (ufF G m0 gp) gp GPO RM E' m' gs MM
                                 ltac:(rewrite BaM; exact HbM) r vres DR RT) |].
  rewrite <- BM in RC |- *.
  exact (ff_sound G NBF (R0F G) gtabF (kvK 6450 G) m0 (ufF G m0 gp) gp GPO RM RO kM (uf_kM_k_out lp m0 gp) E' m' gs MM
           ltac:(rewrite BaM; exact HbM) HO0 c0 RC Hact Hb FRO OK).
Qed.
(* the launch: the frame world, a MoveChain, and waterLevel kept *)
Lemma sp_launch : forall m t m' vres c0,
  Plt bm (Mem.nextblock m) -> fworld lp bm m ->
  read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)) -> fresh bm m ->
  eval_funcall function_entry2 G m (Internal spA) [Vptr bm Ptrofs.zero] t m' vres ->
  (MarioFoot.MF G bm m m' /\ fworld lp bm m' /\ exists c2, read_cells bm m' c2 /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c0 c2)
  /\ Mem.load Mint16signed m' bm WL_OFF = Mem.load Mint16signed m bm WL_OFF.
Proof.
  intros m t m' vres c0 Vm W RC Hb Ha Hf EV.
  pose proof (kfinal_T lp _ _ sp_kfinal) as Hfin.
  set (Run := fun (v : val) (m0 m1 : mem) (r : val) =>
    exists t0, eval_funcall function_entry2 G m0 (Internal spA) [v] t0 m1 r).
  assert (HR : kfinalR lp 6450 (kvK 6450 G) [] True Run (fun _ _ _ _ => True)).
  { intros m0 gp GPO MC FD Hgn E m1 r c1 EO EOT PC PX1 EZ (t0 & EV0) RC1 Hb1 FRO.
    assert (EV1 : eval_funcall function_entry2 G m0 (Internal spA)
              [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t0 m1 r)
      by (rewrite EZ, Ptrofs.add_zero; exact EV0).
    destruct (Hfin m0 gp GPO MC FD Hgn E t0 m1 r c1 EOT PC PX1 EV1 RC1 Hb1 FRO)
      as (E' & gs & X & MM & FK & BX1 & _ & c2 & RC2 & MV & _).
    exists E', gs. split; [exact X |]. split; [exact MM |]. split; [exact FK |]. split; [exact BX1 |].
    split; [exact I | exists c2; exact (conj RC2 MV)]. }
  assert (HCL : forall m0 m1 r gp, Run (Vptr bm Ptrofs.zero) m0 m1 r ->
    closed_by gp m0 -> syms_mapped G gp -> gp bm <> None ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1 /\ syms_mapped G gp').
  { intros m0 m1 r gp (t0 & EV0) HC HS HM.
    assert (Hvok : Forall (vok gp) [Vptr bm Ptrofs.zero]).
    { constructor; [| constructor]. apply vok_mk_ptr. exact (closed_mapped_flat _ _ _ HC HM). }
    destruct (funcall_closed G m0 _ _ t0 m1 r gp EV0 HC HS Hvok) as (gp' & J & HC' & HS' & _).
    exists gp'. split; [| exact (conj HC' HS')]. intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence].
    rewrite (J _ _ _ E0). discriminate. }
  destruct (kb_rowR lp H12 bm Hbm 6450 (kvK 6450 G) (incl_appl _ (incl_refl _)) [] (fun _ => True)
              (fun _ _ _ _ _ _ _ _ _ _ _ f H => False_ind _ H) True Run (fun _ _ _ _ => True) HR HCL
              m m' vres c0 Vm W RC Hb Ha Hf I (ex_intro _ t EV)) as (FW & (_ & K1 & _) & _).
  destruct FW as (KT & FW).
  exact (conj (conj (MarioFoot.mf_of_no _ _ _ _ KT (MarioFoot.stopa_ns bm m 6450 Ha eq_refl)) FW) K1).
Qed.

Theorem sp_row : forall q, grp_case_row lp bm MWF q 6450 CUT._act_spawn_no_spin_airborne.
Proof.
  intros q fd v Hr. pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_cut lp H12) dm_sp Hr) as ->.
  intros m t m' vr c Hok Hw (-> & Hact & Hfr & _) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  inversion Hev as [? ? ? ? e1 le1 le2 m1 m2 out ? ? He Hx Ho Hfl |]; subst.
  inversion He as [R1 R2 R3 HA HB]; subst. inversion HA; subst.
  cbn [fn_body CUT.f_act_spawn_no_spin_airborne] in Hx.
  apply AirSplit.seq_inv in Hx as [(t1 & le3 & m3 & t2 & X1 & X2) | (t1 & X1 & N1)].
  2: { destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X1) as (? & ? & ? & ? & _ & _ & _ & _ & _ & E).
       destruct (N1 E). }
  (* the same first call, then return 0: a run of spA *)
  assert (EV1 : eval_funcall function_entry2 G m1 (Internal spA) [Vptr bm Ptrofs.zero] (Eapp t1 Events.E0) m3 (Vint Int.zero)).
  { eapply eval_funcall_internal with (e := empty_env) (le1 := le1) (m1 := m1) (m2 := m3)
      (out := Out_return (Some (Vint Int.zero, Ctypesdefs.tint))).
    - apply function_entry2_intro; [exact R1 | exact R2 | exact R3 | constructor | exact HB].
    - eapply exec_Sseq_1; [exact X1 | apply exec_Sreturn_some; constructor].
    - split; [discriminate | reflexivity].
    - reflexivity. }
  destruct (sp_launch m1 _ m3 _ c Vm Hw Hc Hb Hact Hfr EV1) as ((K3 & W3 & c2 & RC2 & MV) & WL).
  rewrite (proj1 (proj1 (proj2 Hfr))) in WL.
  assert (Hle : le3 ! CUT._m = Some (Vptr bm Ptrofs.zero)).
  { destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X1) as (? & ? & ? & ? & _ & _ & _ & _ & -> & _).
    cbn [set_opttemp]. cbn in HB. injection HB as <-. reflexivity. }
  assert (Hm : ActionValueFrame.marg_ok bm [Vptr bm Ptrofs.zero]) by (split; reflexivity).
  assert (Q : m2 = m3 /\ out = Out_return (Some (Vint Int.zero, Ctypesdefs.tint))).
  { apply AirSplit.seq_inv in X2 as [(t3 & le4 & m4 & t4 & Y1 & Y2) | (t3 & Y1 & N1)];
      destruct (ProRows.plunge_skip lp H12 bm _ _ _ _ _ _ _ _ _ _ _ c2 Hle Hm WL RC2 (MvClass.mc_budget _ _ Hb MV)
                  Y1 eq_refl eq_refl eq_refl) as (-> & Eo & _); [| destruct (N1 Eo)].
    inversion Y2; subst. split; [reflexivity |].
    match goal with E : eval_expr _ _ _ _ _ _ |- _ => inversion E; subst; [reflexivity |] end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion E end. }
  destruct Q as (-> & ->). cbn in Hfl. injection Hfl as <-.
  destruct Ho as (_ & Ec). cbn in Ec. injection Ec as <-.
  split; [exact K3 |]. split; [exact W3 |]. split; [exists c2; exact (conj RC2 MV) | left; reflexivity].
Qed.
End SP.
