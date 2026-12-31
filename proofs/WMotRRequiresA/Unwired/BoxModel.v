(* BoxModel.v -- BoxRows.model_row: cur_obj_set_model writes the box's gfx sharedChild (cell 20) alone; no keeper reads that cell.    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require CoinInit NativeVals SpawnNv ObjWorld ObjInv LidReal ObjStep ObjLoop ClearKeep BhvStep FpuFloor FpuValue RedRoom NvTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxTurn BoxKeep BoxHole BoxOwn BoxRows TurnWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import BoxMdl.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module OH := object_helpers.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation BX := (BoxRows.BX lp bm bc oc0 SafeB pool la).
Notation J_ := (BoxRows.J_ lp bm bc oc0 SafeB pool la).
Lemma mdl_nv : forall bco bcc k0 m0 st0 m v t m1 vr, Genv.find_symbol G behavior_script._gCurrentObject = Some bco -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc ->
  0 <= k0 < OW.NSLOT -> v_s st0 = OW.BOXS -> BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0) m ->
  eval_funcall function_entry2 G m (Internal OH.f_cur_obj_set_model) [v] t m1 vr -> BhvStep.nvB (NvTab.PVr lp m) m m1.
Proof using All.
  intros bco bcc k0 m0 st0 m v t m1 vr Hco Hcc Hk0 E0 (L & C & g & HG & U & N) Hev.
  destruct (SymbolicLinking.linkorder_resolves_funct lp OH.prog OH._cur_obj_set_model OH.f_cur_obj_set_model (linked12_LO_object_helpers lp H12) ltac:(vm_compute; reflexivity)) as (bf & Sf & Ff).
  set (sg := {| v_s := behavior_data._bhvSparkle; v_i := v_i st0; v_k := nil |}).
  assert (Gn : existsb (Pos.eqb (v_s sg)) BhvStep.sp_scripts = false) by (vm_compute; reflexivity).
  assert (HI : ObjInv.INVk lp bm bc oc0 SafeB bco pool (k0 * OW.OSZ) bcc st0 (Mem.nextblock g) (XK k0 m0) sg m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ | split ] ] ].
    - intros (E & _). vm_compute in E. discriminate E.
    - intros _. split; [ exact (fun H => H) | intros Q1 Q2; exfalso; exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ Q1 Q2)) ].
    - exists g. split; [ left; split; [ intros E; rewrite E0 in E; discriminate E | exact HG ] | exact (conj (Ple_refl _) (conj U N)) ]. }
  pose proof (NativeVals.inv_lc lp bm bc oc0 SafeB (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) bco pool (k0 * OW.OSZ) bcc st0 _ (XK k0 m0) Hco Hp Hcc m sg HI Gn) as LC.
  destruct (CoinInit.vh_in OH._cur_obj_set_model false ltac:(vm_compute; reflexivity)) as (r & Hin).
  apply (NvTab.nvB_all lp m m1 SafeB (proj1 LC)). intros S HS.
  pose proof (NvTab.tab_sound lp H12 S NvTab.gsv (proj1 HS) NativeVals.nat_tab NvTab.vt0 (NvTab.vt0_good lp H12 Hsq S) NativeVals.nat_tab_ok) as T0.
  pose proof (NvTab.tab_sound lp H12 S NvTab.gsv (proj1 HS) CoinInit.v_ext CoinInit.vtn T0 CoinInit.v_ext_ok) as T.
  apply SpawnNv.NI_nvB. refine (proj1 (T _ r false Hin bf _ Sf Ff m m _ t m1 vr Hev _ (proj2 LC S HS) (SpawnNv.NI_refl S m))).
  (* the argument is an int in every run: a pointer index has no sum *)
  all: intros _.
Abort.
Theorem model_ok : BoxRows.model_row lp bm bc oc0 SafeB pool la.
Proof using All.
  intros bco bcc k0 m0 st0 rs B m va t m' vr (v & ->) JJ (ac & La & Ra) Ev. set (oo := k0 * OW.OSZ) in *.
  pose proof JJ as (J & st & I & V). pose proof J as (_ & C & _). unfold BhvStep.cur in C.
  pose proof (BoxRows.b_co B) as Hco. pose proof (BoxRows.b_cc B) as Hcc. pose proof (BoxRows.b_k B) as Hk0. pose proof (BoxRows.b_E B) as E0.
  assert (Vb : Mem.valid_block m pool) by exact (BoxRows.sy_v _ _ _ _ _ _ _ _ _ _ _ _ m _ _ J Hp).
  assert (N : bco <> pool) by exact (BoxRows.sy_ne lp _ _ _ _ Hco Hp eq_refl).
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold oo, OW.OSZ, OW.NSLOT in *; lia).
  pose proof (mdl_run G (LidReal.Hcs lp H12) pool bco oo Hco Hoo N m v t m' vr C Ev) as F.
  pose proof (mdl_nv bco bcc k0 m0 st0 m v t m' vr Hco Hcc Hk0 E0 J Ev) as NV.
  assert (K : forall ch d, 24 <= d -> Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)).
  { intros ch d Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) Vb). intros i Hi. split; [ exact Vb | ]. intros (_ & D). unfold Pmd in D. lia. }
  assert (C' : Mem.load Mint32 m' bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by exact (cur_fr pool bco oo N _ _ _ F C).
  destruct (BoxRows.b_I B) as (s0 & Es0 & Is0). rewrite Es0 in Is0.
  split; [ split | split ].
  - refine (BoxOwn.own_w lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs Hco Hcc Hk0 (BoxRows.b_r B) (BoxRows.b_i B) Is0 E0 m m' J _ NV C' _ _).
    + refine (fr_impl _ _ _ _ _ F). intros x q _ (E & D). split; [ exact E | unfold Pmd, BoxHole.Hole in *; lia ].
    + exists ac. split; [ | exact Ra ]. fold oo. rewrite (K Mint32 332) by lia. exact La.
    + split; left; apply K; vm_compute; discriminate.
  - exists st. split; [ exact I | ].
    refine (BoxRows.vmc_fr lp bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs B Pmd m m' st Vb F _ I V). unfold Pmd. intros. lia.
  - intros _. exact C'.
  - intros ch d v0 Hd L. rewrite (K ch d) by lia. exact L.
Qed.
End S.
