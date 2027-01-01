(* Copy of DryRow.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryRow.v's own mask has the bit. *)
(* FireRow.v -- MarioDryRow.mario_dry from one statement per call of execute_mario_action, by DryTop.ema_dry. *)
(* dry (FirePf): particleFlags (bm, 8) has no bit of WAT and terrainSoundAddend (bm, 20) is not the water sound. *)
(* Until the dispatch (nd) the sound cell counts only if he has a floor: update_mario_inputs stores it only then. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant FrameCalls FrameSplit.
From SM64.Proofs Require OsDmaFloor ActionValueFrame.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuFloor ExtInert FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import HeightMoveCatalog WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent MarioFoot MarioEnd EmaCall EmaTurn EmaRow FrameRun MarioDryRow ProRows CollSlots RenderKeep.
From SM64.Proofs.WMotRRequiresA Require DryTop DryRestIn.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf FireSound FireInt FireRestPost FireActIn FireActOne FireActDisp FireActRed.
Import ListNotations.
Local Open Scope Z_scope.
Module T := DryTop.
Set Default Timeout 120.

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
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).
Notation dry := (FirePf.dry bm).
Definition nd (m : mem) : Prop := (exists p, Mem.load Mint32 m bm 8 = Some (Vint p) /\ Int.and p (Int.repr FirePf.WAT) = Int.zero) /\
  (floor_null bm m \/ exists i, Mem.load Mint32 m bm 20 = Some (Vint i) /\ i <> FirePf.WSND).
Notation kcall := (T.kcall lp bm MWF).

Lemma r_in : kcall (fun _ => True) nd mario._update_mario_inputs.
Proof using H12 Hbm.
  intros fd v m t m' vr c R Ok Hw Pre Ok' Hw' _ Rc Bc Ev _. destruct Pre as (Pre & _).
  destruct (DryRestIn.in_row lp H12 bm Hbm MWF ltac:(intros m0 (_ & _ & _ & _ & _ & R5 & _); exact R5) fd v m t m' vr c R Ok Hw Pre Hw' Rc Bc Ev) as (L & K).
  split; [ exists Int.zero; split; [ exact L | reflexivity ] | exact K ].
Qed.
Lemma nd_in : forall m, nd m -> FireSound.dry8 bm m /\ FireInt.K0 bm m.
Proof using. intros m ((p & L & Z0) & K0). split; [ exists (Vint p); split; [ exact L | exists p; split; [ reflexivity | exact Z0 ] ] | exact K0 ]. Qed.
Lemma nd_out : forall m, FireSound.dry8 bm m /\ FireInt.K0 bm m -> nd m.
Proof using. intros m ((w & L & p & -> & Z0) & K0). split; [ exists p; split; [ exact L | exact Z0 ] | exact K0 ]. Qed.
Lemma r_int : kcall nd nd mario._mario_process_interactions.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros fd v m t m' vr c R (_ & _ & HM) _ ((Gv & _) & _) _ _ _ _ _ Ev D. destruct (nd_in m D) as (D0 & K0).
  exact (nd_out m' (FireInt.mpi_dry lp H12 bm bc oc0 SafeB Hsyms Hls Hsq fd v m t m' vr (FireRestPost.gms_v lp bm bc oc0 SafeB v m HM Gv) Hbm R HM Ev D0 K0)).
Qed.
Lemma r_fl : kcall nd nd mario._mario_handle_special_floors.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros fd v m t m' vr c R (_ & _ & HM) _ ((Gv & _) & _) _ _ _ _ _ Ev D. destruct (nd_in m D) as (D0 & K0).
  exact (nd_out m' (FireRestPost.fl_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq fd v m t m' vr R HM Gv Ev D0 K0)).
Qed.
Lemma r_post : forall f, In (OCall f) (obls_ofw (p_suf EP)) -> kcall dry dry f.
Proof using H12 Hsyms Hbm Hls Hsq.
  intros f If fd v m t m' vr c R Ok Hw ((Gv & _) & _) _ _ _ _ _ Ev D. exact (FireRestPost.post_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq f If fd v m t m' vr R Ok Hw Gv Ev D).
Qed.

(* the pointer cells and the floor height, at every stage of the frame *)
Definition XF (m : mem) : Prop := FireActIn.st2 lp bm m /\ FireActOne.Good bm m.
Lemma fs_x : forall c m0, budget_ok c -> FireActIn.st2 lp bm m0 -> (exists pool mo, Mem.load Mint32 m0 bm 136 = Some (Vptr pool mo) /\ Genv.find_symbol G object_list_processor._gObjectPool = Some pool) ->
  forall m, FS lp bm MWF (MarioFoot.Frame_start c m0) m -> XF m.
Proof.
  intros c m0 Bc ST (pool & mo & Lm & Sp) m (_ & _ & c1 & Rc & Hmc & K). split.
  - intros z b o Hz L. destruct (MarioFoot.mf_st _ _ _ _ (MarioFoot.mf_b _ _ _ _ (MarioFoot.mf_z _ _ _ _ K)) pool mo z Lm (match Hz with or_introl E1 => or_introl (eq_sym E1) | or_intror E1 => or_intror (or_intror (or_introl (eq_sym E1))) end)) as [E | (k & _ & L1)].
    + refine (ST z b o Hz _). rewrite <- E. exact L.
    + rewrite L in L1. injection L1 as -> _. exact Sp.
  - destruct (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved wmotr_cannon wmotr_cannons_proved _ c1 Bc Hmc) as ((_ & _ & _ & _ & _ & (Fi & Lo) & _) & _).
    destruct Rc as (_ & _ & _ & _ & _ & L & _). exists (c_floorh c1). split; [ exact L | split; [ exact Fi | exact (FLB_low _ Lo) ] ].
Qed.
Lemma r_act : forall f, In f disps -> kcall (fun m => XF m /\ dry m) (fun m' => XF m' -> dry m') f.
Proof using H12 Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq Hsqf.
  intros f If fd v m t m' vr c R Ok Hw ((Gv & Xp) & _) _ _ _ Rc Bc Ev ((ST & _) & D) (_ & Gm).
  pose proof Ok as (_ & _ & HM). pose proof (FireRestPost.gms_v lp bm bc oc0 SafeB v m HM Gv) as Ve.
  assert (Vm : ActionValueFrame.marg_ok bm [v]) by (destruct v; try exact Logic.I; exact (Ve _ _ eq_refl)).
  assert (Fg : fresh bm m /\ grp_ok bm f m) by (unfold disps in If; cbn [In] in If; repeat (destruct If as [<- | If]; [ exact Xp | ]); destruct If).
  destruct Fg as (Fr & Gr).
  assert (Hd : In f FireActRed.DISP5 \/ f = mario._mario_execute_submerged_action) by (unfold disps in If; cbn [In] in If; repeat (destruct If as [<- | If]; [ first [ right; reflexivity | left; unfold FireActRed.DISP5; cbn [In]; repeat (first [ left; reflexivity | right ]); fail ] | ]); destruct If).
  destruct Hd as [Hd | ->]; [ | destruct (FireActDisp.sub_no lp bm m Hw Gr) ].
  exact (FireActDisp.disp_keeps lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq Hsqf v Vm f Hd fd m t m' vr c R Ev Ok Hw Fr Gr Rc Bc ST Gm D).
Qed.

Lemma nd_dry : forall m, nd m -> fresh bm m -> dry m.
Proof. intros m (P & [ N | D ]) F; [ | exact (conj P D) ]. destruct (fresh_floor_nn bm m F) as (b & o & L). unfold floor_null in N. rewrite L in N. discriminate N. Qed.

(* MarioDryRow.mario_dry with the bit of PARTICLE_FIRE in the mask *)
Definition mario_dry_fire : Prop := forall pool la fl gol gmo bco bcc bnp,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl ->
  Genv.find_symbol G object_list_processor._gObjectLists = Some gol -> Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_list_processor._gCurrentObject = Some bco ->
  Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp ->
  forall PB no so k0 rs m0 m vs t m' vr, MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp (EmaTurn.part_bd G) PB no so k0 rs m0 m ->
  evf m (Internal mario.f_execute_mario_action) vs t m' vr -> exists p, vr = Vint p /\ Int.and p (Int.repr FirePf.WAT) = Int.zero.
Theorem mario_dry_fire_ok : mario_dry_fire.
Proof.
  intros pool la fl gol gmo bco bcc bnp Hp Hl Hf Hgl Hmo Hco Hcc Snp PB no so k0 rs m0 m vs t m' vr (HA & H50 & Gl & Q & E & Pt) Ev.
  destruct (proj2 (proj2 (proj2 (proj2 E)))) as (st0 & I0 & Es0 & Gh).
  destruct (EmaCall.gh_call lp bm bc oc0 SafeB Hbm Hbc (EmaRow.scr lp SafeB Hsyms) pool bcc k0 Hp Hcc st0 m0 Es0 m Gh) as (Ok & Ph & Ad & Cs).
  pose proof Ph as ((_ & c & Rc & Bc) & _).
  pose proof (FrameRun.start lp bm bc oc0 SafeB m c Ok Ph Ad Rc) as S0.
  assert (Sx : FireActIn.st2 lp bm m /\ exists pool mo, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) /\ Genv.find_symbol G object_list_processor._gObjectPool = Some pool).
  { destruct Gh as (g & (_ & U & _) & (H & _)). pose proof (ObjStep.pc_of_P lp bm bc oc0 SafeB g H) as HP. destruct HP as (_ & _ & _ & _ & OW0).
    destruct OW0 as (pool' & la' & fl' & gol' & gmo' & sdp & gdi & rs' & fs & S1 & _ & _ & _ & _ & _ & _ & W). rewrite Hp in S1. injection S1 as <-.
    assert (Nb : bm <> bcc /\ bm <> pool) by (split; intros Z; [ rewrite Z in Hbm; pose proof (Genv.genv_vars_inj G _ _ Hbm Hcc) as Y | rewrite Z in Hbm; pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as Y ]; discriminate Y).
    assert (Lb : forall z, Mem.load Mint32 m bm z = Mem.load Mint32 g bm z).
    { intros z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ H Hbm) | ].
      intros i _. split; [ exact (proj1 Nb) | intros (Z & _); exact (proj2 Nb Z) ]. }
    split.
    - intros z b o Hz L. rewrite Lb in L. destruct (ObjWorld.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ W z (match Hz with or_introl E1 => or_introl (eq_sym E1) | or_intror E1 => or_intror (or_intror (or_introl (eq_sym E1))) end)) as (v1 & L1 & Sl). rewrite L in L1. injection L1 as <-.
      destruct Sl as [Sl | (k & _ & Sl)]; [ discriminate Sl | injection Sl as -> _; exact Hp ].
    - destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & _ & _ & Lm & _). exists pool. eexists. split; [ rewrite Lb; exact Lm | exact Hp ]. }
  destruct (FrameRun.call_facts lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) as (_ & Hcall & Hgms & Hchase & Hstore).
  refine (T.ema_dry lp H12 bm SafeB MWF Hcall Hgms (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) Hchase Hstore
    (FrameRun.ns_bm lp bm SafeB Hsyms Hbm) (FrameRun.ns_ab lp SafeB Hsyms) (FrameRun.ns_bc lp bm bc oc0 SafeB Hsyms Hbc)
    (FrameRun.Hseg_call lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf)
    (FrameRun.Hslot_rows lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hsq) (ProRows.seg_any_rows_proved lp H12 bm MWF)
    nd dry (Int.repr FirePf.WAT) r_in r_fl r_int nd_dry XF r_act r_post
    (FireRestPost.any_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq) (FireRestPost.blk_row lp H12 bm bc oc0 SafeB Hsyms Hbm Hls Hsq) (fun m0 D => proj1 D)
    (MarioFoot.Frame_start c m) Bc Logic.I (fs_x c m Bc (proj1 Sx) (proj2 Sx)) m vs t m' vr S0 Cs Ev).
Qed.
End S.
