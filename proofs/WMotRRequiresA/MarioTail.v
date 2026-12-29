(* MarioTail.v -- stage 5 of Mario's turn (docs/mario-turn-plan.md): JW is NativeSpawn.JS without the script machine's state (a ghost with Pobjc). *)
(*   jw_pfr / jw_new   kept by the script engine and by a new block                                                                     *)
(*   jw_pre            holds after cur_obj_update's prologue                                                                            *)
(*   jw_tail           after the tail the REAL memory has Pobjc: the engine has given his script cells a state again                    *)
(*   pobj_free         and the freed local, which nothing names, changes nothing                                                        *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjStep ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk PollKeep BhvStep ClearKeep StepFree SlotHole SlotMore FpuFloor NvTab SurfXf EnvSwap BlindKeep EmaCall.
From SM64.Proofs.WMotRRequiresA Require MarioSpawn.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.
Notation MAR := ObjWorld.MARIOS.

(* a frame that leaves only a new block free is one of the engine's *)
Lemma fr_new : forall lp pool oc bcc m m' b, ~ Mem.valid_block m b -> SurfXf.fr (fun b' _ => b' = b) m m' -> BhvStep.PfrN lp pool oc bcc m m'.
Proof.
  intros lp pool oc bcc m m' b N (L & U). split.
  - constructor; [ exact L | | ].
    + intros b1 z k p _ V. apply (Mem.unchanged_on_perm _ _ _ U); [ | exact V ]. split; [ exact V | intros ->; exact (N V) ].
    + intros b1 z _ P. pose proof (Mem.perm_valid_block _ _ _ _ _ P) as V. apply (Mem.unchanged_on_contents _ _ _ U); [ | exact P ]. split; [ exact V | intros ->; exact (N V) ].
  - split.
    + intros b1 z k p V. symmetry. apply (Mem.unchanged_on_perm _ _ _ U); [ | exact V ]. split; [ exact V | intros ->; exact (N V) ].
    + intros b1 z V P D. exfalso. apply D. assert (K : Mem.valid_block m b1 /\ b1 <> b) by (split; [ exact V | intros ->; exact (N V) ]).
      apply (Mem.unchanged_on_contents _ _ _ U); [ exact K | ]. apply (Mem.unchanged_on_perm _ _ _ U); [ exact K | exact V | exact P ].
Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation XM := (MarioSpawn.XM lp pool k0).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
Notation GG st0 := (fun g => Pobjc g /\ Vo g st0 /\ XM g).
Notation GR nb g m := (Ple (Mem.nextblock g) nb /\ Mem.unchanged_on (BhvStep.Pfr pool oo bcc) g m /\ BhvStep.nvB (BhvStep.scr_b lp) g m).
Definition JW (m : mem) : Prop := exists st0 nb, In st0 vm_tab /\ v_s st0 = MAR /\ Ple nb (Mem.nextblock m) /\ cur m /\ exists g, GG st0 g /\ GR nb g m.
Lemma scr : forall b, BhvStep.scr_b lp b -> SafeB b.
Proof using Hsyms. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)). Qed.
Lemma ne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using. intros i j x y A B N ->. rewrite (Genv.genv_vars_inj _ _ _ A B), Pos.eqb_refl in N. discriminate N. Qed.

Lemma jw_pfr : forall m m', BhvStep.PfrN lp pool oo bcc m m' -> JW m -> JW m'.
Proof using Hco Hp Hcc.
  intros m m' (U & NV) (st0 & nb & I0 & E0 & L & C & g & HG & Lg & Ug & Ng). exists st0, nb. split; [ exact I0 | split; [ exact E0 | ] ].
  pose proof (Mem.unchanged_on_nextblock _ _ _ U) as N. split; [ exact (Ple_trans _ _ _ L N) | split ].
  - unfold BhvStep.cur in *. rewrite <- C. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    + pose proof (Mem.load_valid_access _ _ _ _ _ C) as (P & _). exact (Mem.perm_valid_block _ _ _ _ _ (P 0 ltac:(cbn [size_chunk]; lia))).
    + intros i _. split; [ exact (ne _ _ _ _ Hco Hcc eq_refl) | intros (E & _); exact (ne _ _ _ _ Hco Hp eq_refl E) ].
  - exists g. split; [ exact HG | split; [ exact Lg | split ] ].
    + exact (Mem.unchanged_on_trans _ _ _ _ Ug U).
    + exact (BhvStep.nvB_trans _ _ _ _ Ng NV (Mem.unchanged_on_nextblock _ _ _ Ug)).
Qed.
Lemma jw_new : forall m m' b, ~ Mem.valid_block m b -> SurfXf.fr (fun b' _ => b' = b) m m' -> JW m -> JW m'.
Proof using Hco Hp Hcc. intros m m' b N R. exact (jw_pfr m m' (fr_new _ _ _ _ _ _ _ N R)). Qed.

Lemma jw_pre : forall m0 m st0, In st0 vm_tab -> v_s st0 = MAR -> Pobjc m0 -> Vo m0 st0 -> XM m0 -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> cur m ->
  SlotMore.PRE lp pool bcc k0 m0 m -> JW m.
Proof using All.
  intros m0 m st0 I0 E0 H V X L Cu (g1 & W & C). exists st0, (Mem.nextblock m0). split; [ exact I0 | split; [ exact E0 | split; [ exact L | split; [ exact Cu | ] ] ] ].
  exists g1. split; [ | exact W ].
  assert (Rn : ObjWorld.runs G pool m0 k0 MAR = true) by exact (proj2 (ObjStep.runs_Vo lp pool k0 m0 st0 MAR V) E0).
  assert (KT : ObjWorld.can_traj G pool m0 k0 -> ObjWorld.can_traj G pool g1 k0).
  { intros _ b o Sb Lc. exfalso. rewrite (PreKeep.h_cmd pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C k0) in Lc.
    unfold ObjWorld.runs in Rn. rewrite Lc in Rn. unfold ObjWorld.sym_is in Rn. destruct (Genv.find_symbol G MAR) as [bM|] eqn:SM; [ | discriminate Rn ].
    apply Pos.eqb_eq in Rn. subst b. pose proof (Genv.genv_vars_inj G _ _ SM Sb) as E. vm_compute in E. discriminate E. }
  assert (KF : SlotHole.fb0 g1 pool oo = SlotHole.fb0 m0 pool oo).
  { unfold SlotHole.fb0. rewrite (PreKeep.h_ld pool k0 PH NoP m0 g1 C); [ reflexivity | ].
    intros _ i Hi. unfold PreKeep.PreHole, ObjWorld.O_FLAGS in *. cbn [size_chunk] in Hi. lia. }
  assert (HF : ObjWorld.flg_at G pool m0 k0 -> ObjWorld.flg_at G pool g1 k0).
  { apply (PreKeep.h_flg lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C). unfold PreKeep.PreHole; intros; lia. }
  assert (HTm : ObjWorld.runs G pool m0 k0 ObjWorld.WSPL = true ->
    Mem.load Mint32 g1 pool (oo + ObjWorld.O_TIMER) = Mem.load Mint32 m0 pool (oo + ObjWorld.O_TIMER)).
  { intros R. exfalso. pose proof (proj1 (ObjStep.runs_Vo lp pool k0 m0 st0 ObjWorld.WSPL V) R) as E. rewrite E0 in E. vm_compute in E. discriminate E. }
  assert (P1 : Pobjc g1).
  { apply (PreKeep.hole_pc lp H12 bm Hbm bc oc0 SafeB Hbc pool k0 Hp Hk0 PH NoP PreKeep.ph_B PreKeep.ph_R PreKeep.ph_S m0 g1 C H (fun la rs => proj1 X la rs) KT HF HTm KF).
    - intros gmo _ _ i Hi. unfold PreKeep.PreHole. lia.
    - intros b F. destruct F.
    - intros gp _ _ b F. destruct F. }
  split; [ exact P1 | split ].
  - exact (PreKeep.h_vo lp pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C st0 (PollKeep.vm_depth st0 I0) V).
  - apply (MarioSpawn.xm_t lp bm bc oc0 SafeB pool k0 Hp m0 g1 H P1).
    + exact (PreKeep.h_rings lp pool k0 Hp PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C).
    + exact (PreKeep.h_cmd pool k0 PH NoP PreKeep.ph_B PreKeep.ph_S m0 g1 C).
    + exact (PreKeep.h_tsa lp pool k0 Hp PH NoP m0 g1 C).
    + exact (PreKeep.h_sfr lp bm pool k0 Hp PH NoP m0 g1 C (proj1 (proj2 H))).
    + exact X.
Qed.

Theorem jw_tail : forall m st' le t le' m' out, JW m -> In st' vm_tab -> v_s st' = MAR -> Vo m st' -> BhvStep.ext st' ->
  exec_stmt function_entry2 G empty_env le m BhvStep.COU_POST t le' m' out -> Pobjc m'.
Proof using All.
  intros m st' le t le' m' out (st0 & nb & I0 & E0 & L & C & g & HG & HR) I' E' V' Xt X.
  assert (Nc : v_s st0 <> ObjWorld.CANS) by (rewrite E0; discriminate). assert (Nl : v_s st0 <> ObjWorld.LIDS) by (rewrite E0; discriminate).
  assert (Np : ObjInv.inP st' -> ObjInv.inP st0) by (intros (E & _); rewrite E' in E; discriminate E).
  assert (Fm : ObjFamily.Qfam (v_s st0) st') by exact (EmaCall.fam k0 Hk0 st0 E0 st' I' E').
  assert (HX : ObjInv.INVxk lp bm bc oc0 SafeB bco pool oo bcc st0 nb XM st' m).
  { split; [ intros E; destruct (Nc E) | intros _ ]. split; [ exact L | split; [ exact C | split; [ exact Np | split; [ exact (ObjInv.hl_vac st0 pool oo st' m Nl) | ] ] ] ].
    exists g. split; [ left; split; [ intros E; destruct (Nc E) | exact HG ] | exact HR ]. }
  apply (EnvSwap.exec_swap behavior_script._filler G (BhvStep.cou_env bcc)) with (3 := PostWalk.post_nofv) in X; [ | intros y N; symmetry; exact (BhvStep.cou_ag bcc y N) ].
  assert (Nsk : ~ In (v_s st0) ObjWorld.sink_ids) by (rewrite E0; apply ObjFamily.nsink_b; vm_compute; reflexivity).
  destruct (PostKeep.post_keep_flg lp H12 Hsq bm Hbm bc oc0 SafeB Hbc Hoc0 scr (NvTab.gsv_safe lp SafeB Hsyms) bco pool bcc k0 Hco Hp Hcc Hk0 st0 nb XM I0 Nsk
    (MarioSpawn.xm_r lp pool k0) (MarioSpawn.xm_t lp bm bc oc0 SafeB pool k0 Hp) bcc le m t le' m' out st' HX V' I' Fm Xt X) as (HO & VO).
  refine (ObjExit.inv_exit lp bm bc oc0 SafeB bco pool bcc k0 st0 nb XM m' st' Hbm Hbc Hp Hcc scr I0 I' Fm HO (EmaCall.nwp st' E') VO Xt _).
  assert (Z : forall s mesh, s <> MAR -> ObjWorld.coll_set1 G pool m' k0 s mesh).
  { intros s mesh N b o Hs Lc _. exfalso. apply N. rewrite <- E'. symmetry. apply (ObjStep.runs_Vo lp pool k0 m' st' s VO).
    unfold ObjWorld.runs, ObjWorld.ld32. rewrite Interp.CMem.load_eq, Lc. unfold ObjWorld.sym_is. rewrite Hs. apply Pos.eqb_refl. }
  split; apply Z; discriminate.
Qed.

Lemma pobj_free : forall m m' b, Pobjc m -> ObjPhase.noref G b m -> ~ SafeB b -> SurfXf.fr (fun b' _ => b' = b) m m' -> Pobjc m'.
Proof using Hbm Hbc.
  intros m m' b (Ok & Ph & Ad & Ps & _ & W) (g & Hc & Hs & Hgb) Ns (L & U).
  assert (U1 : Mem.unchanged_on (fun b' _ => b' <> b) m m').
  { constructor; [ exact L | | ].
    - intros b1 z k p N V. exact (Mem.unchanged_on_perm _ _ _ U _ _ _ _ (conj V N) V).
    - intros b1 z N P. exact (Mem.unchanged_on_contents _ _ _ U _ _ (conj (Mem.perm_valid_block _ _ _ _ _ P) N) P). }
  destruct (BlindKeep.blind_pcS lp bm Hbm bc oc0 SafeB Hbc g m m' b Hc Hs Hgb U1 Ns _ _ (ClearKeep.ps_map lp m m') (conj Ok (conj Ph (conj Ad (conj Ps W))))) as (Ok' & Ph' & Ad' & Ps' & W').
  exact (conj Ok' (conj Ph' (conj Ad' (conj Ps' (conj (surf_apart_ffw lp bm _ m' (proj1 (proj2 (proj2 (proj2 Ph'))))) W'))))).
Qed.
End S.
