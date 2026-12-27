(* ======================================================================= *)
(* MarioTalk9.v -- the last frame of a dialog: act_reading_npc_dialog at     *)
(* actionState 23 leaves Mario in neither WAIT nor READ (bye_run), from      *)
(* MarioTalkWk9's walk.  The same proof as MarioTalk.tk_run, for the action  *)
(* alone.  Not used by a capstone yet.                                      *)
(* ======================================================================= *)
From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep.
From SM64.Generated Require mario level_update mario_actions_cutscene object_list_processor.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld RealFrameLinked FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FloorExec FfWorld AirRun AirXc WallExec AirMatch AirMove SmaXc AirSum FfClass FfKeepCheck WithGe BoxCheck RetOk FfRun KbRun KbRow
  MvKeep MvRun MvJoin MvRow StWk StRow.
Import ListNotations.
Local Open Scope Z_scope.

From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioTalkWk MarioTalkWk9 MarioTalk.

Section BYE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Notation RD := 536875782.
Notation fR := CUT.f_act_reading_npc_dialog.

Lemma bye_in : bye1 G = true.
Proof. pose proof e9_check12 as W. unfold with_ge in W. rewrite (ge12_ok lp H12) in W. apply andb_prop in W as (_ & W). exact W. Qed.
Lemma bye_walk : mv_walkX (Some stH) pcx23 false mergeS RD fR = true.
Proof.
  pose proof bye_in as W. unfold bye1 in W. unfold mv_walkX, with_ge. rewrite (ge12_ok lp H12).
  destruct (mv_run (Some stH) pcx23 mergeS RD G fR) as [cs |]; [ | discriminate W ].
  apply forallb_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) W c Hc) as K. cbv beta in K.
  apply andb_prop in K as (K & _). exact K.
Qed.
Lemma pcx23_nlt : forall f, In f pcx23 -> fact_nlt NBF f.
Proof.
  intros g Hg. unfold pcx23 in Hg. apply in_app_or in Hg as [Hg | Hg]; [ exact (tm_nlt g Hg) | ].
  cbn [In] in Hg. destruct Hg as [<- | [<- | [<- | [<- | []]]]]; unfold c17; cbn [cmp24 s24 fact_nlt nlt];
    repeat split; unfold Plt, NBF, RM; reflexivity.
Qed.
Definition BYE (b : block) (m' : mem) : Prop := exists i, Mem.load Mint32 m' b 12 = Some (Vint i) /\ ~ In (Int.unsigned i) dlg_acts.

Theorem bye_final : forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall E t m' vres,
  env_ok G NBF (R0F G) gtabM (kvM RD G) m0 gp E ->
  (forall f, In f (pc0F G) -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  (forall f, In f pcx23 -> fact_holds G (R0F G) m0 (ufF G m0 gp) E f) ->
  eval_funcall function_entry2 G m0 (Internal fR) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t m' vres ->
  BYE (e_blk E RM) m'.
Proof.
  intros m0 gp GPO MC FD HGN E t m' vres EO PC PX EV.
  pose proof bye_in as W. unfold bye1 in W.
  destruct (mv_run (Some stH) pcx23 mergeS RD G fR) as [cs |] eqn:RUN; [ | discriminate W ].
  assert (MM0 : MMg G NBF (R0F G) gtabM (kvM RD G) m0 (ufF G m0 gp) gp E m0 (g0M pcx23 G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. apply in_app_or in Hf as [Hf | Hf];
      [split; [exact (pcx23_nlt f Hf) | exact (PX f Hf)] | split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0M pcx23 G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  destruct (jx_call_sound G NBF (R0F G) gtabM (kvM RD G) (xcJ stH mergeS RD G) (jkI G) mergeS true 3000 (jkJ RD G) None
               m0 (ufF G m0 gp) gp GPO MC (xcJ_sound lp H12 Hdma Hsq Hsqf mergeS RD stH stH_ok m0 gp GPO MC FD HGN)
               (g0M pcx23 G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV) as ([gs r] & Hin & CMc).
  destruct CMc as (E' & X & MM & _).
  pose proof (proj1 (forallb_forall _ _) W _ Hin) as K. cbv beta in K. cbn [fst] in K. apply andb_prop in K as (_ & K).
  destruct EO as (_ & _ & _ & GT & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  assert (AD : forall o, addr E' RM o = o) by (intros o; unfold addr; rewrite BaM, HbM, Ptrofs.unsigned_zero; lia).
  unfold bye_ok in K. destruct (sload NBF (R0F G) (kvM RD G) gs RM 12 Mint32) as [a |] eqn:L; [ | discriminate K ].
  pose proof (proj1 (sload_sound G NBF (R0F G) gtabM (kvM RD G) (fun _ => None) (fun _ => false) m0 (ufF G m0 gp) gp GPO
                E' m' gs RM 12 Mint32 a MM L)) as H. rewrite BM, AD in H.
  destruct a as [w | | | | | | | | |]; try discriminate K. destruct w as [| i | | | |]; try discriminate K. exists i. split; [ exact H | ].
  intros J. unfold ndlg in K. apply negb_true_iff in K.
  assert (Q : existsb (Z.eqb (Int.unsigned i)) dlg_acts = true) by (apply existsb_exists; eexists; split; [ exact J | apply Z.eqb_refl ]). congruence.
Qed.

Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Definition at23 (m : mem) : Prop := Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr 23)).
Lemma st_start23 : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> at23 m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero -> (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f pcx23 -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros m gp E c0 RC Hb Hfr Ls EB EZ Hi. refine (st_gen lp bm _ 23 m gp E c0 RC Hb Hfr Ls _ EB EZ Hi).
  intros D f I. cbn [In] in I. unfold cmp24, c17 in I. destruct I as [<- | [<- | [<- | [<- | []]]]]; unfold s24 in *; cbn [fact_holds den]; cbn [den] in D;
    rewrite D; eexists; split; reflexivity.
Qed.

Theorem bye_run : forall m t m' vres c0, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c0 -> budget_ok c0 ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr RD)) -> fresh bm m -> at23 m ->
  eval_funcall function_entry2 G m (Internal fR) [Vptr bm Ptrofs.zero] t m' vres -> BYE bm m'.
Proof.
  intros m t m' vres c0 Vm FW RC Hb Ha Hf HP EV.
  set (Run := fun (v : val) (m0 m1 : mem) (r : val) => exists t0, eval_funcall function_entry2 G m0 (Internal fR) [v] t0 m1 r).
  set (Post := fun (b : block) (m0 m1 : mem) (_ : val) => BYE b m1).
  assert (Hj : forall js0, Some stH = Some js0 -> jhelp_ok js0) by (intros js0 E; injection E as <-; exact stH_ok).
  assert (HR : kfinalR lp RD (kvM RD G) pcx23 False Run Post).
  { intros m0 gp GPO MC FD Hgn E m1 r c1 EO EOT PC PX1 EZ (t0 & EV0) RC1 Hb1 FRO.
    assert (EV1 : eval_funcall function_entry2 G m0 (Internal fR) [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t0 m1 r)
      by (rewrite EZ, Ptrofs.add_zero; exact EV0).
    destruct (mv_kfinal lp H12 Hdma Hsq Hsqf (Some stH) mergeS RD fR pcx23 false pcx23_nlt Hj bye_walk
                ltac:(intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity) ltac:(vm_compute; discriminate)
                m0 gp GPO MC FD Hgn E t0 m1 r c1 EOT PC PX1 EV1 RC1 Hb1 FRO)
      as (E' & gs & X & MM & FK & BX1 & _ & c2 & RC2 & MV & _).
    exists E', gs. split; [exact X |]. split; [exact MM |]. split; [exact FK |]. split; [exact BX1 |].
    split; [ | exists c2; exact (conj RC2 MV)].
    exact (bye_final m0 gp GPO MC FD Hgn E t0 m1 r EOT PC PX1 EV1). }
  assert (HCL : forall m0 m1 r gp, Run (Vptr bm Ptrofs.zero) m0 m1 r ->
    closed_by gp m0 -> syms_mapped G gp -> gp bm <> None ->
    exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1 /\ syms_mapped G gp').
  { intros m0 m1 r gp (t0 & EV0) HC HS HM.
    assert (Hvok : Forall (vok gp) [Vptr bm Ptrofs.zero])
      by (constructor; [apply vok_mk_ptr; exact (closed_mapped_flat _ _ _ HC HM) | constructor]).
    destruct (funcall_closed G m0 _ _ t0 m1 r gp EV0 HC HS Hvok) as (gp' & J & HC' & HS' & _).
    exists gp'. split; [| exact (conj HC' HS')]. intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence].
    rewrite (J _ _ _ E0). discriminate. }
  destruct (kb_rowR lp H12 bm Hbm RD (kvM RD G) (incl_refl _) pcx23 at23 st_start23 False Run Post HR HCL m m' vres c0 Vm FW RC Hb Ha Hf HP
              (ex_intro _ t EV)) as (_ & (_ & _ & _ & _ & P) & _).
  exact P.
Qed.
End BYE.
