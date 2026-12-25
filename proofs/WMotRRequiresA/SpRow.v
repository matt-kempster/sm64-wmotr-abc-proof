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
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor FloorExec AirRun AirStart ExtInert FfWorld FrameSplit
  FfRun KbRun KbRow RetOk MvRun MvKeep StatSplit SpWk.
From SM64.Proofs.WMotRRequiresA Require MvClass SfRow ProRows.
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

(* the launch: the frame world, a MoveChain, and waterLevel kept *)
Lemma sp_launch : forall m t m' vres c0,
  Plt bm (Mem.nextblock m) -> fworld lp bm m ->
  read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)) -> fresh bm m ->
  eval_funcall function_entry2 G m (Internal spA) [Vptr bm Ptrofs.zero] t m' vres ->
  (fworld lp bm m' /\ exists c2, read_cells bm m' c2 /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c0 c2)
  /\ Mem.load Mint16signed m' bm WL_OFF = Mem.load Mint16signed m bm WL_OFF.
Proof.
  intros m t m' vres c0 Vm W RC Hb Ha Hf EV.
  pose proof (kfinal_T lp _ _ (kb_kfinal lp H12 Hdma Hsq Hsqf 6450 spA spcheck12 eq_refl)) as Hfin.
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
  exact (conj FW K1).
Qed.

Theorem sp_row : forall q, grp_case_row lp bm MWF q 6450 CUT._act_spawn_no_spin_airborne.
Proof.
  intros q fd v Hr. pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_cut lp H12) dm_sp Hr) as ->.
  intros m t m' vr c Hok Hw (-> & Hact & Hfr & _) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  inversion Hev as [? ? ? ? e1 le1 le2 m1 m2 out ? ? He Hx Ho Hfl |]; subst.
  inversion He as [_ _ _ HA HB]; subst. inversion HA; subst.
  cbn [fn_body CUT.f_act_spawn_no_spin_airborne] in Hx.
  inversion Hx as [ | | | | ? ? ? ? ? t1 le3 m3 t2 ? ? ? X1 X2 | ? ? ? ? ? ? ? ? ? X1 N1 | | | | | | | |]; subst.
  2: { destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X1) as (? & ? & ? & ? & _ & _ & _ & _ & _ & E).
       destruct (N1 E). }
  (* the same first call, then return 0: a run of spA *)
  assert (EV1 : eval_funcall function_entry2 G m1 (Internal spA) [Vptr bm Ptrofs.zero] (t1 ** E0) m3 (Vint Int.zero)).
  { eapply eval_funcall_internal with (e := empty_env) (le1 := le1) (m1 := m1) (m2 := m3)
      (out := Out_return (Some (Vint Int.zero, tint))).
    - exact He.
    - eapply exec_Sseq_1; [exact X1 | apply exec_Sreturn_some; constructor].
    - split; [discriminate | reflexivity].
    - reflexivity. }
  destruct (sp_launch m1 _ m3 _ c Vm Hw Hc Hb Hact Hfr EV1) as ((W3 & c2 & RC2 & MV) & WL).
  rewrite (proj1 (proj1 (proj2 Hfr))) in WL.
  assert (Hle : le3 ! CUT._m = Some (Vptr bm Ptrofs.zero)).
  { destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X1) as (? & ? & ? & ? & _ & _ & _ & _ & -> & _).
    cbn [set_opttemp]. cbn in HB. injection HB as <-. reflexivity. }
  assert (Hm : marg_ok bm [Vptr bm Ptrofs.zero]) by (split; reflexivity).
  assert (Q : m2 = m3 /\ out = Out_return (Some (Vint Int.zero, tint))).
  { inversion X2 as [ | | | | ? ? ? ? ? t3 le4 m4 t4 ? ? ? Y1 Y2 | ? ? ? ? ? ? ? ? ? Y1 N1 | | | | | | | |]; subst;
      destruct (ProRows.plunge_skip lp H12 bm _ _ _ _ _ _ _ _ _ _ _ c2 Hle Hm WL RC2 (MvClass.mc_budget _ _ Hb MV)
                  Y1 eq_refl eq_refl eq_refl) as (-> & Eo & _); [| destruct (N1 Eo)].
    inversion Y2; subst. split; [reflexivity |].
    match goal with E : eval_expr _ _ _ _ _ _ |- _ => inversion E; subst; [reflexivity |] end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion E end. }
  destruct Q as (-> & ->). cbn in Hfl. injection Hfl as <-.
  destruct Ho as (_ & Ec). cbn in Ec. injection Ec as <-.
  split; [exact W3 |]. split; [exists c2; exact (conj RC2 MV) | left; reflexivity].
Qed.
End SP.
