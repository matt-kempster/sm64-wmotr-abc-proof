(* BoxOwn.v -- BoxKeep.own_row, by LidLoop.stay's method.                                                                          *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ObjPhase ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfObj BoxLoad BoxHold BoxNat BoxEntry SpawnHold CollWalk.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidUpd LidPlace TabDef TabsSine HoldTer HoldRow HoldWalk NonTerWalk TurnRow.
From SM64.Proofs.WMotRRequiresA Require TurnWalk LidLoop LidNat GhostSwap.
From SM64.Proofs.WMotRRequiresA Require BoxTurn BoxPi BoxRow BoxSplit BoxKeep BoxHole.
From SM64.Generated Require save_file.
From SM64.Proofs.WMotRRequiresA Require WpKit SurfLeaves LidStep LidUpd BoxUpd BoxAct2 BoxLoop RedRoom NvTab ObjRows NativeVals SpawnNv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module GS := GhostSwap.
Lemma tyk_same : forall m m' g g' pool o, (forall z, z = O_INTERACT_TYPE \/ z = OW.O_OFLAGS ->
    Mem.load Mint32 g' pool (o + z) = Mem.load Mint32 m' pool (o + z) /\ Mem.load Mint32 g pool (o + z) = Mem.load Mint32 m pool (o + z)) ->
  BoxHole.tyk m m' pool o -> BoxHole.tyk g g' pool o.
Proof.
  intros m m' g g' pool o H. unfold BoxHole.tyk. destruct (H _ (or_introl eq_refl)) as (-> & ->). destruct (H _ (or_intror eq_refl)) as (-> & ->). exact (fun T => T).
Qed.
Lemma ty_off : forall z, z = O_INTERACT_TYPE \/ z = OW.O_OFLAGS -> z = 304 \/ z = 140.
Proof. intros z [-> | ->]; [ left | right ]; reflexivity. Qed.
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
Notation JT bco bcc k0 m0 st0 := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).
Notation PO oo := (BoxUpd.Rg pool oo BoxHole.Hole).
Lemma ro_pool : forall oo z, PO oo pool z -> oo + 2 <= z < oo + 4 \/ oo + 20 <= z < oo + 24 \/ oo + 44 <= z < oo + 412 \/ oo + 504 <= z < oo + 524.
Proof using Type. intros oo z (_ & Q). unfold BoxHole.Hole in Q. lia. Qed.
(* any store of the box into BoxHole.Hole *)
Theorem own_w : forall bco bcc k0 m0 st0 rs, Genv.find_symbol G behavior_script._gCurrentObject = Some bco -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc ->
  0 <= k0 < OW.NSLOT -> OW.rings m0 pool la = Some rs -> In k0 (nth 9 rs []) -> In st0 vm_tab -> v_s st0 = OW.BOXS ->
  forall m m1, JT bco bcc k0 m0 st0 m -> SurfXf.fr (PO (k0 * OW.OSZ)) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 -> BhvStep.cur bco pool (k0 * OW.OSZ) m1 ->
  BoxKeep.act5 pool m1 (k0 * OW.OSZ) -> BoxHole.tyk m m1 pool (k0 * OW.OSZ) -> JT bco bcc k0 m0 st0 m1.
Proof using All.
  intros bco bcc k0 m0 st0 rs0 Hco Hcc Hk0 Hr0 Hi0 Is E0 m m1 J F NB C Ac Ty.
  pose proof (PollKeep.vm_depth st0 Is) as Hst. clear Is. set (oo := k0 * OW.OSZ) in *. destruct NB as (B & N).
  pose proof J as (L0 & _ & g0 & (Pg0 & _ & _) & U0 & _).
  assert (VS : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b)
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g0 id b Pg0 S) (Mem.unchanged_on_nextblock _ _ _ U0))).
  pose proof (LidNat.ncp lp pool bcc Hp Hcc) as Ncp.
  assert (ro_np : forall b z, b <> pool -> ~ PO oo b z) by (intros b z Q (E & _); exact (Q E)).
  assert (Uc : Mem.unchanged_on (GS.cur pool bcc oo) m m1).
  { apply (Mem.unchanged_on_implies _ _ _ _ (proj2 F)). intros b z K V. split; [ exact V | ].
    destruct K as [-> | (-> & K)]; [ exact (ro_np bcc z Ncp) | ]. intros Q. apply ro_pool in Q. unfold OW.O_CMD in K. lia. }
  refine (LidNat.jt_nat lp bm bc oc0 SafeB bco pool bcc Hp Hcc k0 m0 st0 (XK k0 m0) Hst m m1 J Uc B C _).
  intros g (Pg & Vg & Xg) U NV U2 U1.
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b) by (intros id b S; exact (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S)).
  destruct (LidLoop.sw_fr pool bcc oo Ncp (BoxUpd.Rg pool oo BoxHole.Hole) _ g m m1 U NV Uc B (Vs _ _ Hp) (Vs _ _ Hcc) F) as (F1 & B1).
  assert (N' : BhvStep.nvC (NvTab.PVr lp g) m m1).
  { apply (NvTab.nvB_mono _ _ m m1) with (2 := conj B N). intros b H S HS. exact (H S (NvTab.lc_step lp g m S (Mem.unchanged_on_nextblock _ _ _ U) NV HS)). }
  assert (P1 : A (GS.swap pool bcc oo g m1)).
  { refine (BoxHole.box_own lp H12 bm bc oc0 SafeB Hbm Hbc (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) pool bcc k0 st0 Hp Hcc Hk0 E0 _ _ g _ Pg Vg _ F1 B1 (LidLoop.sw_nv pool bcc oo Ncp _ _ g m m1 U NV B N') _ _).
    - intros b z (-> & Q). left. split; [ reflexivity | exact Q ].
    - intros la' rs1 S R. exact (BoxKeep.x_ring lp bm pool la Hp Hl k0 m0 g la' rs1 Hk0 Xg S R).
    - destruct Ac as (a & La & Ra). exists (Int.repr a). split; [ | rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia ].
      rewrite <- La. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (Plt_Ple_trans _ _ _ (Vs _ _ Hp) (proj1 F1))).
      intros i D. apply (GS.pfr_cur pool bcc oo Ncp). intros [E | (_ & D1)]; [ exact (Ncp (eq_sym E)) | unfold OW.O_CMD, OW.O_ACTION, WMotRWorld.RAW_OFF in *; cbn [size_chunk] in D; lia ].
    - refine (tyk_same m m1 _ _ _ _ _ Ty). intros z Z0. apply ty_off in Z0.
      assert (Nc : forall i, oo + z <= i < oo + z + size_chunk Mint32 -> BhvStep.Pfr pool oo bcc pool i).
      { intros i D. apply (GS.pfr_cur pool bcc oo Ncp). intros [E | (_ & D1)]; [ exact (Ncp (eq_sym E)) | unfold OW.O_CMD in D1; cbn [size_chunk] in D; lia ]. }
      split; symmetry; [ exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1 (Plt_Ple_trans _ _ _ (Vs _ _ Hp) (proj1 F1)) Nc) | exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vs _ _ Hp) Nc) ]. }
  split; [ exact P1 | ].
  assert (KP : forall z, (forall i, z <= i < z + 4 -> ~ (oo + 2 <= i < oo + 4 \/ oo + 20 <= i < oo + 24 \/ oo + 44 <= i < oo + 412 \/ oo + 504 <= i < oo + 524)) -> Mem.load Mint32 (GS.swap pool bcc oo g m1) pool z = Mem.load Mint32 g pool z).
  { intros z D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) (Vs _ _ Hp)). intros i Hi. split; [ exact (Vs _ _ Hp) | intros Q; exact (D i Hi (ro_pool _ i Q)) ]. }
  assert (KS : forall id b z, Genv.find_symbol G id = Some b -> b <> pool -> existsb (Pos.eqb id) SndXc.ps_globals = false -> Mem.load Mint32 (GS.swap pool bcc oo g m1) b z = Mem.load Mint32 g b z).
  { intros id b z S N1 E. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) (Vs _ _ S)). intros i _. split; [ exact (Vs _ _ S) | exact (ro_np b i N1) ]. }
  refine (ObjStep.xn_st lp bm bc oc0 SafeB _ (ObjStep.xt_st lp bm bc oc0 SafeB ObjLoop.ter_ls m0) pool _ k0 g _ Hp Pg P1 _ _ _ _ Xg).
  + intros la' Sl. rewrite Hl in Sl. injection Sl as <-. destruct (TurnRow.ow_ring lp bm pool la Hp Hl g (proj1 (HoldTer.a_ow lp bm bc oc0 SafeB g Pg))) as (rs & R). rewrite R.
    destruct Xg as ((_ & (_ & Y)) & _). destruct (proj1 (Y pool la rs0 rs Hp Hl Hr0 R) 9%nat ltac:(cbn; auto)) as (ext & E9 & _).
    assert (Nl : la <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Hl) as Q; vm_compute in Q; discriminate Q).
    refine (LidView.rings_fr lp pool la Hp Hl (BoxUpd.Rg pool oo BoxHole.Hole) g _ rs k0 _ F1 _ _ R).
    * rewrite E9. apply in_or_app. left. exact Hi0.
    * intros j i Hj Hi (_ & Q). unfold oo, BoxHole.Hole, ObjWorld.NSLOT, ObjWorld.OSZ in *. lia.
    * intros i. exact (ro_np la i Nl).
  + intros j. unfold OW.ld32. rewrite !Interp.CMem.load_eq. apply KP. intros i Hi. unfold OW.OSZ, OW.O_CMD in *. lia.
  + apply ObjStep.tsa_ld. intros b S. apply (KS _ _ _ S); [ | reflexivity ]. intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp S) as Q. vm_compute in Q. discriminate Q.
  + apply (StepFree.sfr_ld lp bm g _ (proj1 (proj2 Pg))). intros b z V K. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F1) V). intros i _. split; [ exact V | ].
    intros (Q & _). exact (StepFree.kb_ne G _ pool Hp eq_refl b K Q).
Qed.
Theorem own_row : BoxKeep.own_row lp bm bc oc0 SafeB pool la.
Proof using All.
  intros bco bcc k0 m0 st0 rs Hco Hcc Hk0 Hr Hi Is E0 m m1 J F NB C Ac.
  assert (Vm : Mem.valid_block m pool).
  { destruct J as (_ & _ & g0 & (Pg0 & _ & _) & U0 & _). exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g0 _ _ Pg0 Hp) (Mem.unchanged_on_nextblock _ _ _ U0)). }
  refine (own_w bco bcc k0 m0 st0 rs Hco Hcc Hk0 Hr Hi Is E0 m m1 J _ NB C Ac _).
  - refine (SurfXf.fr_impl _ _ _ _ _ F). intros b q _ (E & Q). split; [ exact E | unfold BoxKeep.Po in Q; unfold BoxHole.Hole; lia ].
  - assert (K : forall z, z = O_INTERACT_TYPE \/ z = OW.O_OFLAGS -> Mem.load Mint32 m1 pool (k0 * OW.OSZ + z) = Mem.load Mint32 m pool (k0 * OW.OSZ + z)).
    { intros z Z0. apply ty_off in Z0. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) Vm). intros i D. split; [ exact Vm | ]. intros (_ & Q). unfold BoxKeep.Po in Q. cbn [size_chunk] in D. lia. }
    exact (conj (or_introl (K _ (or_introl eq_refl))) (or_introl (K _ (or_intror eq_refl)))).
Qed.
Theorem nat_row_of : BoxKeep.act_row lp bm bc oc0 SafeB pool la 1 -> BoxKeep.act_rowF lp bm bc oc0 SafeB pool la 2 -> BoxKeep.act_row lp bm bc oc0 SafeB pool la 4 -> BoxRow.nat_row lp bm bc oc0 SafeB pool la.
Proof using All. exact (BoxKeep.nat_row_of lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl own_row). Qed.
End S.
