(* ======================================================================= *)
(* MarioCopyOw.v -- stages 2 and 3 of Mario's turn at the real calls        *)
(* (docs/mario-turn-plan.md): execute_mario_action, the raw word            *)
(* (MarioTurn.RAW) and copy_mario_state_to_object, from MarioEnd.CALL.      *)
(*   ema_x     after execute_mario_action, obj_w at the ghost               *)
(*   turn_x    after the copy, the same                                     *)
(* The ghost is the memory the code leaves but for the cells of his script  *)
(* (@460 .. @501), which it has from the frame's last coherent state: see   *)
(* the FOUND note in MarioOwn.v, section EMA.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require Import FrameCalls FrameSplit.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent ObjWorld ObjRing ObjLoop ObjStep SurfXf BhvVM BhvStep ClearKeep CollSlots MarioFoot FfKeepCheck RenderKeep MvClass FrameRun.
From SM64.Proofs.WMotRRequiresA Require ListRel NonTerTurn NonTerWalk MarioRaw MarioCopy MarioTurn MarioEnd CopyHold SlotUpd LidReal FfWorld SqrtIeee NvTab EmaKeep EmaTurn EmaCall.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioSplice.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioRest MarioSurf MarioOwn.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MR := MarioRaw.
Module MN := MarioEnd.
Module MF := MarioFoot.
Set Default Timeout 120.
Ltac inl := solve [ repeat (first [ left; reflexivity | right ]) ].

(* ---- 1. the calls ---- *)
Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
(* HeightFrame's floors, by its names *)
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.

Definition Xt (m : mem) : Prop := EmaTurn.part_bd G m.

Lemma scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.

Section SYMS.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Notation CALL := (MN.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt).

Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 m m' : mem) (vs : list val) (t : trace) (vr : val).
Hypothesis C : CALL PB no so k0 rs m0 m.
Hypothesis Ev : eval_funcall function_entry2 G m (Internal mario.f_execute_mario_action) vs t m' vr.
Notation oo := (k0 * OW.OSZ).

Lemma rk0 : 0 <= k0 < OW.NSLOT.
Proof using C.
  destruct C as (_ & _ & _ & Q & _). exact (ObjLoop.ring_k _ _ _ _ 0%nat _ (NonTerTurn.kb_r _ _ _ _ _ _ (MR.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) ltac:(unfold OW.NLIST; lia) (MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)).
Qed.
(* the frame theorem at the call: as in EmaRow.ema_call *)
Lemma act_frame : MF.MFw G bm m m' /\ FfWorld.ffw G bm m' /\ CollSlots.used_slot bm m /\ exists y, Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Yok y.
Proof using All.
  destruct C as (HA & H50 & Gl & Q & E & Pt). destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  assert (C0 : mem_ok_lp bm MWF m /\ RenderKeep.phiw lp bm m /\ a_down_real bm m = false /\ CollSlots.coll_slots bm m)
    by exact (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc scr pool bcc k0 Hp Hcc st0 m0 Es0 m Gh).
  destruct C0 as (Ok & Ph & Ad & Cs). pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  assert (S1 : FS lp bm MWF (MF.Frame_start c m) m') by exact (FrameRun.frame_FS lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf (MF.Frame_start c m) m m' I Bc S0 Cs vs t vr Ev).
  destruct S1 as (_ & (_ & _ & _ & _ & W & _) & c' & Rc' & Mc & F).
  split; [ exact F | split; [ exact W | split; [ exact (proj2 Cs) | ] ] ].
  destruct Rc' as (_ & _ & _ & Py & _). exists (c_posy c'). split; [ exact Py | exact (y_ok c' (MvClass.mc_budget c c' Bc Mc)) ].
Qed.

(* m2: m' but his raw words; x: m2 with his script's cells from the ghost *)
Definition HOLE : SurfXf.reg := fun b z => b = pool /\ 460 <= z - oo < 502.
Definition RAWS : SurfXf.reg := fun b z => b = pool /\ 160 <= z - oo < 288.
Theorem ghost_x : forall m2, SurfXf.fr RAWS m' m2 -> (exists y, Mem.load Mfloat32 m2 pool (oo + 164) = Some (Vsingle y) /\ Yok y) ->
  exists x, SurfXf.fr HOLE m2 x /\ OW.obj_w G bm x.
Proof using All.
  intros m2 R2 (y & Ly & Yy). destruct act_frame as (F & W & U & _). pose proof rk0 as Rk0. pose proof C as (HA & H50 & Gl & Q & E & Pt).
  destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & (g & Rg & Hg)).
  pose proof (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA) as N0. pose proof (EmaTurn.N0 lp bm bc oc0 SafeB g (proj1 Hg)) as Ng.
  assert (N1 : Ple (Genv.genv_next G) (Mem.nextblock m')) by exact (Ple_trans _ _ _ N0 (Ple_trans _ _ _ (proj1 (proj1 (proj2 (proj2 (proj2 E))))) (MF.mf_nb _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F))))).
  pose proof (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N1) as Vp. pose proof (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) Ng) as Vg.
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr oo))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  pose (x := splice m2 g pool (oo + 460) 42).
  assert (Rh : SurfXf.fr HOLE m2 x) by (refine (SurfXf.fr_impl _ _ _ _ _ (spl_fr m2 g pool (oo + 460) 42)); intros b q _ (Eb & D); split; [ exact Eb | change (Z.of_nat 42) with 42 in D; lia ]).
  exists x. split; [ exact Rh | ].
  assert (Rx : SurfXf.fr (MarioOwn.TL pool k0) m' x).
  { apply (SurfXf.fr_trans _ _ m2); [ refine (SurfXf.fr_impl _ _ _ _ _ R2) | refine (SurfXf.fr_impl _ _ _ _ _ Rh) ]; intros b q _ (Eb & D); (split; [ exact Eb | lia ]). }
  assert (V2 : Mem.valid_block m2 pool) by exact (SurfXf.fr_valid _ _ _ _ R2 Vp).
  refine (MarioOwn.ema_ow lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m m' HA Q Rk0 E F U g x st0 Es0 Rg Hg Rx _ Gl Snp W (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H50))))))) _).
  - intros d v Id L. assert (Rd : 460 <= d <= 496) by (unfold MN.VMC in Id; cbn [In] in Id; lia).
    apply (spl_ld m2 g pool (oo + 460) 42 Mint32); [ lia | cbn [size_chunk]; lia | exact L | ].
    refine (of_words m m2 pool (oo + d) _ g _ v L).
    + rewrite (SurfXf.fr_load _ _ _ _ _ _ R2 Vp) by (intros i Hi (_ & D); cbn [size_chunk] in Hi; lia).
      apply (EmaKeep.own G bm pool k0 m m' F Rk0 Lo d Mint32). unfold MN.VMC in Id. cbn [In] in Id. unfold FfKeepCheck.own_cells.
      repeat (destruct Id as [<- | Id]; [ inl | ]). destruct Id.
    + intros k p i _. exact (proj1 (proj2 (proj2 Rg)) pool i k p Vg).
  - exists y. split; [ | exact Yy ]. rewrite <- Ly. apply (SurfXf.fr_load _ _ _ _ _ _ Rh V2). intros i Hi (_ & D). cbn [size_chunk] in Hi. change O_POSY with 164 in Hi. lia.
Qed.

(* stage 2 *)
Theorem ema_x : exists x, SurfXf.fr HOLE m' x /\ OW.obj_w G bm x.
Proof using All.
  apply ghost_x; [ apply SurfXf.fr_refl | ]. destruct act_frame as (F & _). pose proof rk0 as Rk0. pose proof C as (HA & _ & _ & Q & E & _).
  assert (Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr oo))) by exact (EmaTurn.lo_en lp bm bc oc0 SafeB Hbm pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hcc PB no so k0 rs m0 m HA Q E).
  pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB m0 HA) as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as V1.
  rewrite (NonTerTurn.kb_r _ _ _ _ _ _ (MR.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) in V1. injection V1 as <-.
  destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 (ObjRing.nth_in_concat _ _ _ (MR.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))) as (_ & _ & _ & _ & T).
  destruct (proj1 (MarioRest.runs_true G pool m0 k0 _) (MR.gs_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) as (b & o & Sb & Lc). destruct (OW.mario_y_at G pool m0 k0 b o T Sb Lc) as (f & Lf & Yf).
  exists f. split; [ | exact Yf ]. rewrite (EmaKeep.own G bm pool k0 m m' F Rk0 Lo 164 Mfloat32 ltac:(unfold FfKeepCheck.own_cells; inl)). rewrite <- Lf. change O_POSY with 164.
  apply (SurfXf.fr_load _ _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 E)))) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (EmaTurn.N0 lp bm bc oc0 SafeB m0 HA))).
  intros i Hi [X | (_ & X)]; [ pose proof (Genv.genv_vars_inj G _ _ Hp ltac:(rewrite X; exact Hcc)) as Y; discriminate Y | ].
  cbv beta in X. cbn [size_chunk] in Hi. change ObjWorld.OSZ with OW.OSZ in X. lia.
Qed.

(* stage 3: MID at m' is MarioEnd.ema_p1's *)
Theorem turn_x : forall le t1 le' m2 out t2 m3 vr3, MR.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m' ->
  exec_stmt function_entry2 G empty_env le m' MarioTurn.RAW t1 le' m2 out ->
  eval_funcall function_entry2 G m2 (Internal OLP.f_copy_mario_state_to_object) [] t2 m3 vr3 ->
  exists x, SurfXf.fr HOLE m3 x /\ OW.obj_w G bm x.
Proof using All.
  intros le t1 le' m2 out t2 m3 vr3 Mi X1 X2. pose proof rk0 as Rk0. pose proof C as (HA & _ & Gl & _).
  pose proof (MN.Hcm lp H12) as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0.
  destruct act_frame as (_ & _ & _ & (y & Ly & Yy)). pose proof Mi as ((rs1 & Q1) & _).
  assert (R1 : SurfXf.fr (MR.RW pool k0) m' m2) by (eapply MR.raw_fr; eassumption).
  assert (Mi2 : MR.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m2) by (eapply MR.mid_raw; eassumption).
  destruct Mi2 as ((rs2 & Q2) & _). pose proof Q2 as [Qh _ _ Qm _ Qw _ _ _ _ Qb _ _]. pose proof Q1 as [_ _ _ _ _ Qw1 _ _ _ _ _ _ _].
  pose proof Qh as ((_ & (v & V & _) & _) & _). destruct (MarioCopy.st_xz lp pool la Hp Hl m2 v V) as (b & Sb & Lx & Lz).
  change OLP._gMarioStates with level_update._gMarioStates in Sb. rewrite Hbm in Sb. injection Sb as <-.
  assert (Ne : forall i j a c, Pos.eqb i j = false -> Genv.find_symbol G i = Some a -> Genv.find_symbol G j = Some c -> a <> c).
  { intros i j a c Nij A B Ec. subst c. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in Nij. discriminate Nij. }
  assert (NN : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ refine (Ne _ _ _ _ _ Hbm Hco); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hmo); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hp); reflexivity |
      split; [ refine (Ne _ _ _ _ _ Hco Hp); reflexivity | refine (Ne _ _ _ _ _ Hmo Hp); reflexivity ] ] ] ]. }
  pose proof (SlotUpd.bw_o _ _ _ _ _ Qb) as Cur.
  assert (Ly2 : Mem.load Mfloat32 m2 bm 64 = Some (Vsingle y)).
  { rewrite <- Ly. apply (SurfXf.fr_load _ _ _ _ _ _ R1 (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) (proj1 Qw1))). intros i _ (Eb & _). exact (proj1 (proj2 (proj2 NN)) Eb). }
  destruct (CopyHold.copy_run G (ClearKeep.cenv_G lp H12) Hcm0 bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m2 t2 m3 vr3 _ _ Cur Qm Lx Lz X2) as (F & _).
  apply (ghost_x m3).
  - apply (SurfXf.fr_trans _ _ m2); [ refine (SurfXf.fr_impl _ _ _ _ _ R1) | refine (SurfXf.fr_impl _ _ _ _ _ F) ]; intros b1 z _ (E1 & D); (split; [ exact E1 | lia ]).
  - exists y. split; [ | exact Yy ]. exact (CopyHold.copy_run_y G (ClearKeep.cenv_G lp H12) Hcm0 bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m2 t2 m3 vr3 _ _ _ Cur Qm Lx Ly2 Lz X2).
Qed.
End SYMS.
End ROW.
