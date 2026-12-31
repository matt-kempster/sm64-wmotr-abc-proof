(* MarioLoopJ.v -- bhv_mario_update from the script machine's state at the call (stages 2 to 4): *)
(* after it NativeSpawn.JS holds, so a ghost has all of Pobjc.  MarioDryRow.PFB is a hypothesis here (MarioTurnW supplies it from DryRow.mario_dry_ok): *)
(* execute_mario_action's result is a number with none of the bits of the three water rows (ObjWorld.water_cut). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent ObjWorld ObjRing ObjPhase ObjRows ObjStep StepFree SpawnRow NativeSpawn BhvVM BhvStep ClearKeep SqrtIeee SurfXf RenderKeep FfWorld PollKeep.
From SM64.Proofs.WMotRRequiresA Require EmaRow HoldFrame MarioRaw MarioTurn MarioEnd CopyHold MarioCopy MarioRow EmaCall LidReal ParticleBits NonTerTurn.
From SM64.Proofs.WMotRRequiresA Require MarioCopyOw MarioGhost MarioSpawn MarioCall MarioUpd MarioDryRow.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
(* a row of the table with none of these bits is a script obj_w's list has *)
Notation WAT := MarioDryRow.WAT.
Lemma wat_rows : forallb (fun r => NativeSpawn.kidc (snd r) || (Z.land (fst r) WAT =? fst r)) ParticleBits.TAB = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wat_kid : forall p f s, In (f, s) ParticleBits.TAB -> Int.and p (Int.repr WAT) = Int.zero -> Int.and p (Int.repr f) <> Int.zero -> NativeSpawn.kidc s = true.
Proof.
  intros p f s I W N. pose proof (proj1 (forallb_forall _ _) wat_rows _ I) as Q. cbn [fst snd] in Q. apply orb_prop in Q as [Q | Q]; [ exact Q | exfalso; apply N ].
  apply Z.eqb_eq in Q. assert (E : Int.repr f = Int.and (Int.repr WAT) (Int.repr f)).
  { apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and, !Int.testbit_repr by exact Hi. rewrite <- Q at 1. rewrite Z.land_spec. apply andb_comm. }
  rewrite E, <- Int.and_assoc, W. apply Int.and_zero_l.
Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G object_list_processor._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Notation Xt := (MarioCopyOw.Xt lp).
Notation CALL := (MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt).
Notation NmU := (MarioEnd.NmU bm pool gmo bco).
Lemma ema_fd : forall bf fd, Genv.find_symbol G object_list_processor._execute_mario_action = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> fd = Internal mario.f_execute_mario_action.
Proof using H12. intros bf fd S F. eapply EmaRow.ema_fd; eassumption. Qed.
Lemma Hema : forall PB no so k0 rs m0, MarioEnd.OP.call_rel G (CALL PB no so k0 rs m0) (fun m' => NmU k0 m' -> LidPlace.holdp G m' /\ HoldMore.more G m') object_list_processor._execute_mario_action.
Proof using All.
  intros PB no so k0 rs m0 bf fd m vs t m' vr S F C Ev Nu. rewrite (ema_fd bf fd S F) in Ev. refine (proj1 (_ : _ /\ MarioEnd.EMB lp pool la fl gol gmo bco bcc bnp PB no so k0 rs m0 m m')). eapply EmaRow.ema_call; eassumption.
Qed.
Lemma Hemb : forall PB no so k0 rs m0 m, CALL PB no so k0 rs m0 m -> MarioEnd.OP.call_rel G (fun x => x = m) (fun m' => NmU k0 m' -> exists rs',
  MarioEnd.EMB lp pool la fl gol gmo bco bcc bnp PB no so k0 rs' m0 m m') object_list_processor._execute_mario_action.
Proof using All.
  intros PB no so k0 rs m0 m C bf fd x vs t m' vr S F -> Ev Nu. rewrite (ema_fd bf fd S F) in Ev. exists rs. refine (proj2 (_ : (LidPlace.holdp G m' /\ HoldMore.more G m') /\ _)). eapply EmaRow.ema_call; eassumption.
Qed.
Hypothesis Hpf : MarioDryRow.PFB lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp.

Variables (PB : block) (no so : ptrofs) (k0 : Z) (rs : list (list Z)) (m0 mU : mem) (st : BhvVM.vst).
Hypothesis C : CALL PB no so k0 rs m0 mU.
Hypothesis Ist' : exists s, s = st /\ In s BhvVM.vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Est : BhvVM.v_s st = ObjWorld.MARIOS.
Hypothesis Vst : BhvStep.vmc G bcc pool (k0 * ObjWorld.OSZ) mU st.
Notation oo := (k0 * ObjWorld.OSZ).
Hypothesis RV : MarioCopyOw.RVK lp bm bc oc0 SafeB pool bcc k0 m0 mU.
Notation GS := (MarioRaw.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Notation MP1 := (MarioEnd.P1 lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp PB no so k0 m0 mU).
Notation MP3 := (MarioEnd.P3 lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp PB no so k0 m0 mU).
Notation XM := (MarioSpawn.XM lp pool k0).
Notation JS st0 nb := (NativeSpawn.JS lp bm bc oc0 SafeB bco pool bcc k0 st0 nb XM st).
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Notation KST st0 := (In st0 BhvVM.vm_tab /\ BhvVM.v_s st0 = ObjWorld.MARIOS).

Lemma Ist : In st BhvVM.vm_tab.
Proof. destruct Ist' as (s & <- & H). exact H. Qed.
Lemma rk0 : 0 <= k0 < ObjWorld.NSLOT.
Proof. eapply MarioCopyOw.rk0. exact C. Qed.
(* the ghost's side facts from the real memory's *)
Lemma js_0 : forall m3 rs3 x st0, GS rs3 m3 -> BhvStep.vmc G bcc pool oo m3 st -> Pobjc x -> Mem.nextblock x = Mem.nextblock m3 -> Mem.unchanged_on (BhvStep.Pfr pool oo bcc) x m3 ->
  BhvStep.nvB (BhvStep.scr_b lp) x m3 -> KST st0 -> BhvStep.Vo lp pool oo x st0 -> JS st0 (Mem.nextblock m3) m3.
Proof.
  intros m3 rs3 x st0 Q V HP Nx U NV (I0 & E0) Vx. pose proof rk0 as Rk0.
  assert (Rx : forall la1, Genv.find_symbol G object_list_processor._gObjectListArray = Some la1 -> ObjWorld.rings m3 pool la1 = ObjWorld.rings x pool la1).
  { intros la1 S1. apply (SpawnRow.t_rings lp pool bcc la1 k0 Hp Hcc S1 x m3 U). intros id b S. exact (ObjInv.sym_valid lp bm bc oc0 SafeB x id b HP S). }
  pose proof (NonTerTurn.kb_r _ _ _ _ _ _ (MarioRaw.gs_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)) as R3.
  assert (XK : EmaCall.XK lp Vundef pool k0 x).
  { intros la1 rs1 S1 R1. rewrite <- (Rx la1 S1) in R1. rewrite Hl in S1. injection S1 as <-. rewrite R3 in R1. injection R1 as <-.
    exact (ObjRing.nth_in_concat _ _ _ (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)). }
  assert (Ph : RenderKeep.phiw lp bm m3).
  { refine (proj1 (proj2 (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc (MarioGhost.scrs lp SafeB Hsyms) pool bcc k0 Hp Hcc st0 m3 E0 m3 _))).
    exists x. split; [ split; [ rewrite Nx; apply Ple_refl | exact (conj U NV) ] | exact (conj HP (conj Vx XK)) ]. }
  assert (N9 : StepFree.nr9 G x).
  { apply (StepFree.nr9_sfr G m3 x).
    - apply (StepFree.sfr_ld lp bm m3 x Ph). intros b z Vb K. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ unfold Mem.valid_block in *; rewrite Nx; exact Vb | ].
      intros i _. split; [ exact (StepFree.kb_ne G _ bcc Hcc eq_refl b K) | intros (E & _); exact (StepFree.kb_ne G _ pool Hp eq_refl b K E) ].
    - apply (ObjStep.r9_same lp pool m3 x Hp). intros la1 S1. symmetry. exact (Rx la1 S1).
    - exact (HoldFrame.s1_nr9 lp pool la Hp Hl m3 (proj2 (proj2 (proj1 (MarioRaw.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))))). }
  split; [ apply Ple_refl | split; [ | split; [ exact V | ] ] ].
  - exact (SlotUpd.bw_o _ _ _ _ _ (MarioRaw.gs_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q)).
  - exists x. split; [ exact (conj HP (conj Vx (conj XK N9))) | split; [ rewrite Nx; apply Ple_refl | exact (conj U NV) ] ].
Qed.

Definition Q1 (p : int) (m : mem) : Prop := Int.and p (Int.repr WAT) = Int.zero /\ (exists vs t vr, eval_funcall function_entry2 G mU (Internal mario.f_execute_mario_action) vs t m vr) /\ (NmU k0 m -> MP1 m).
Definition Q3 (p : int) (m : mem) : Prop := Int.and p (Int.repr WAT) = Int.zero /\ MP3 m /\ exists st0 nb, KST st0 /\ JS st0 nb m.
Lemma cm : forall id co, (prog_comp_env object_list_processor.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. exact (MarioEnd.Hcm lp H12). Qed.
Lemma hema_q : forall bf fd m vs t m' vr, Genv.find_symbol G object_list_processor._execute_mario_action = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  m = mU -> eval_funcall function_entry2 G m fd vs t m' vr -> exists p, vr = Vint p /\ Q1 p m'.
Proof using All.
  intros bf fd m vs t m' vr S F -> Ev. pose proof C as (HA0 & H50 & Gl & GQ & QU & X0).
  pose proof (ema_fd bf fd S F) as ->.
  destruct (Hpf _ _ _ _ _ _ _ _ _ _ _ C Ev) as (p & -> & W). exists p. split; [ reflexivity | split; [ exact W | split; [ exists vs, t, (Vint p); exact Ev | ] ] ].
  exact (MarioEnd.ema_p1 lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Hp Hmo Xt Hema Hemb PB no so k0 rs m0 Gl rk0 HA0 H50 GQ X0 mU QU bf _ mU vs t m' _ S F eq_refl Ev).
Qed.
Lemma hcopy_q : forall p le m t le' m2 out bf fd vs t2 m3 vr, Q1 p m -> le ! object_list_processor._particleFlags = Some (Vint p) -> exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m2 out ->
  Genv.find_symbol G object_list_processor._copy_mario_state_to_object = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m2 fd vs t2 m3 vr -> Q3 p m3.
Proof using All.
  intros p le m t le' m2 out bf fd vs t2 m3 vr (W & (ve & te & re & Ee) & H1) Lp X S F Ev. pose proof C as (HA0 & H50 & Gl & GQ & QU & X0). pose proof rk0 as Rk0.
  assert (H3 : MP3 m3) by (refine (MarioEnd.copy_p3n lp H12 bm bc oc0 SafeB Hbm pool la fl bpg gol gmo bco bcc bnp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp PB no so k0 m0 Gl Rk0 mU bf fd m2 vs t2 m3 vr S F _ Ev);
    eapply MarioEnd.raw_p1n; first [ exact H1 | exact X | eassumption ]).
  split; [ exact W | split; [ exact H3 | ] ].
  pose proof (MarioCopy.fd_olp lp H12 object_list_processor._copy_mario_state_to_object object_list_processor.f_copy_mario_state_to_object bf fd ltac:(vm_compute; reflexivity) S F) as ->.
  pose proof (MarioCopy.no_args lp object_list_processor.f_copy_mario_state_to_object m2 vs t2 m3 vr eq_refl Ev) as ->.
  assert (Nu : NmU k0 m).
  { intros Lc Lm. pose proof cm as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0. destruct (MarioEnd.copy_ne lp bm Hbm pool gmo bco Hp Hmo Hco) as (N0 & N1 & N3 & N4 & N5).
    assert (Sw : exists w, Mem.store Mint32 m pool (oo + 244) w = Some m2) by (eapply MarioRaw.raw_run; try eassumption; unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia).
    destruct Sw as (w & Sw). assert (K : forall ch b z, b <> pool -> Mem.load ch m2 b z = Mem.load ch m b z) by (intros ch b z N; apply (Mem.load_store_other _ _ _ _ _ _ Sw); left; exact N).
    pose proof (CopyHold.copy_num G (ClearKeep.cenv_G lp H12) Hcm0 bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia) (conj N0 (conj N1 (conj N3 (conj N4 N5)))) m2 t2 m3 vr Ev) as Nu.
    unfold CopyHold.Nm in Nu. rewrite !K in Nu by assumption. exact (Nu Lc Lm). }
  (* before `In _ vm_tab' is in the context: eassumption would unfold it *)
  assert (Q : exists rs3, GS rs3 m3).
  { destruct (H1 Nu) as (Mi & _). assert (Mi2 : MarioRaw.MID lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 m2) by (pose proof cm as Hcm0; pose proof (LidReal.Hcs lp H12) as Hcs0; eapply MarioRaw.mid_raw; eassumption).
    destruct Mi2 as ((r & Q) & E). exists r. pose proof cm as Hcm0. pose proof (LidReal.Hcs lp H12) as Hcs0. eapply MarioCopy.copy_gs; eassumption. }
  destruct (MarioGhost.turn_ghost lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf SV pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp
    PB no so k0 rs m0 mU m ve te re C Ee RV le t le' m2 out t2 m3 vr p (proj1 (H1 Nu)) Lp X Ev) as (x & HP & Nx & U & NV & st0 & I0 & E0 & Vx).
  destruct Q as (rs3 & Q). exists st0, (Mem.nextblock m3). split; [ exact (conj I0 E0) | ].
  refine (js_0 m3 rs3 x st0 Q _ HP Nx U NV (conj I0 E0) Vx). destruct H3 as (_ & _ & _ & _ & _ & _ & _ & Vk). exact (MarioEnd.vm_32 lp pool bcc k0 mU m3 st Ist Vk Vst).
Qed.
Lemma hpart_q : forall p bf fd m vs t m' vr, Genv.find_symbol G object_list_processor._spawn_particle = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  Q3 p m -> MarioUpd.ROWp G p m vs -> eval_funcall function_entry2 G m fd vs t m' vr -> Q3 p m'.
Proof using All.
  intros p bf fd m vs t m' vr S F (W & H & Hj) R Ev. pose proof C as (HA0 & H50 & Gl & GQ & QU & X0). pose proof rk0 as Rk0.
  assert (T : TabDef.TABS G m) by (eapply MarioEnd.tabs_p3; exact H).
  split; [ exact W | split; [ pose proof (MarioUpd.rowp_row _ _ _ _ R); eapply MarioEnd.part_p3; eassumption | ] ]. destruct Hj as (st0 & nb & (I0 & E0) & HJ).
  destruct (MarioUpd.row_p G cm p m vs T R) as (a & mdl & f & s & bs & -> & Is & Ss & N). exists st0, nb. split; [ exact (conj I0 E0) | ].
  pose proof (MarioCopy.fd_olp lp H12 object_list_processor._spawn_particle object_list_processor.f_spawn_particle bf fd ltac:(vm_compute; reflexivity) S F) as ->.
  exact (MarioSpawn.part_js lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc bco pool bcc k0 Hco Hp Hcc Rk0 st0 nb st (ex_intro _ st0 (conj eq_refl I0)) (ex_intro _ st (conj eq_refl Ist)) E0 Est
    m a mdl s bs t m' vr HJ Ss (wat_kid p f s Is W N) Ev).
Qed.
Theorem upd_js : forall t m' vr, eval_funcall function_entry2 G mU (Internal object_list_processor.f_bhv_mario_update) [] t m' vr -> exists st0 nb, KST st0 /\ JS st0 nb m'.
Proof using All.
  intros t m' vr Ev. destruct (MarioUpd.upd_p G (fun x => x = mU) Q1 Q3 hema_q hcopy_q
    (fun p le m i v Q Hi I Fl => MarioRow.flag_lt G cm le m i v (MarioEnd.tabs_p3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m (proj1 (proj2 Q))) Hi I Fl) hpart_q mU t m' vr eq_refl Ev) as (p & _ & _ & Q).
  exact Q.
Qed.
End S.
