(* BoxAct2Row.v -- BoxKeep.act_rowF 2: scale, hit and gate stores (BoxOwn), then the load (BoxLoadRow.load_jt).                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require SpawnBodies CensusV2.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfTov SurfObj SurfRel BoxLoad BoxHold BoxNat HoldTer TurnRow.
From SM64.Proofs.WMotRRequiresA Require WpKit SurfLeaves LidHold LidStep LidUpd LidPlace NativeVals SpawnNv BoxUpd BoxAct2 BoxLoop RedRoom NvTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk BoxTurn BoxPi BoxSplit BoxKeep BoxHole BoxOwn BoxHit BoxLoadRow LidLoad LoadKeep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module LU := LidUpd.
Module SL := surface_load.
Module BA := behavior_actions.
Import SurfXf.

Lemma ty512 : In (Int.unsigned (Int.repr 512)) wmotr_interact_types /\ Int.unsigned (Int.repr 512) <> INTERACT_POLE /\ Int.unsigned (Int.repr 512) <> INTERACT_CANNON_BASE /\ Int.unsigned (Int.repr 512) <> INTERACT_TEXT.
Proof. split; [ vm_compute; tauto | repeat split; vm_compute; discriminate ]. Qed.
Lemma fl_msk : forall f, Int.and f (Int.repr 2582) = Int.zero -> Int.and f (OW.msk OW.BOXS) = Int.zero.
Proof.
  intros f H. assert (E : OW.msk OW.BOXS = Int.and (Int.repr 2582) (OW.msk OW.BOXS)) by (vm_compute; reflexivity).
  rewrite E, <- Int.and_assoc, H. apply Int.and_zero_l.
Qed.
Lemma tkb_tyk : forall pool oo m mm, BoxHit.tkb pool oo (Int.repr 512) m mm -> BoxHole.tyk m mm pool oo.
Proof.
  intros pool oo m mm (T & f & F1 & F2). split.
  - destruct T as [T | T]; [ left; exact T | right; exists (Int.repr 512); exact (conj T ty512) ].
  - right. exists f. exact (conj F1 (fl_msk f F2)).
Qed.

Definition PD : list ident := NvTab.dirt 6 NvTab.gsv [] (NvTab.vt_of NvTab.vt0 NativeVals.nat_tab) BoxHit.pr [BA._t'16].
Lemma pre_chk : SpawnBodies.sw_chk (NvTab.y_set NvTab.gsv [] PD) (NvTab.y_store NvTab.gsv [] PD) (NvTab.y_call NvTab.gsv [] PD (NvTab.vt_of NvTab.vt0 NativeVals.nat_tab))
  (fun _ => true) BoxHit.pr && CensusV2.mem_id BA._t'16 PD = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dirt_walk : forall lp (H12 : linked12 lp) (S : block -> Prop) (HS : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol (lp_ge lp) x = Some b -> S b)
  vt dt s m0 m le t le' m' out,
  NvTab.vt_good lp S vt -> NvTab.RC3 lp S m0 -> SpawnNv.NI S m0 m -> NvTab.TPd S dt le ->
  SpawnBodies.sw_chk (NvTab.y_set NvTab.gsv [] dt) (NvTab.y_store NvTab.gsv [] dt) (NvTab.y_call NvTab.gsv [] dt vt) (fun _ => true) s = true ->
  exec_stmt function_entry2 (lp_ge lp) empty_env le m s t le' m' out -> SpawnNv.NI S m0 m'.
Proof.
  intros lp H12 S HS vt dt s m0 m le t le' m' out Hvt R0 N HP Hchk Hb.
  assert (HL : SpawnNv.LV [] (Mem.nextblock m0) empty_env).
  { split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ] ]. }
  refine (proj1 (SpawnBodies.sw_walk (lp_ge lp) empty_env (SpawnNv.NI S m0) (NvTab.TPd S dt) (fun _ => True)
    (NvTab.y_set NvTab.gsv [] dt) (NvTab.y_store NvTab.gsv [] dt) (NvTab.y_call NvTab.gsv [] dt vt) (fun _ => true)
    _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hchk HP N)).
  - intros id a leA mA v Y1 Y2 Y3 Y4. apply NvTab.tpd_set; [ exact Y2 | ]. intros Hi.
    unfold NvTab.y_set in Y1. rewrite Hi in Y1. cbn [orb] in Y1. eapply NvTab.nyv; eassumption.
  - intros l rr leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply NvTab.y_store_ok; eassumption.
  - intros optid a al leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply NvTab.y_call_ok; eassumption.
  - intros. exact I.
Qed.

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
Hypothesis HM : LoadKeep.holeM.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT bco bcc k0 m0 st0 := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

(* BoxKeep.nat_nv for the part of action 2 before the load *)
Lemma pre_nv : forall bco bcc k0 m0 st0, Genv.find_symbol G behavior_script._gCurrentObject = Some bco -> Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> v_s st0 = OW.BOXS ->
  forall m m1, JT bco bcc k0 m0 st0 m -> BoxHit.PRE G m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1.
Proof using All.
  intros bco bcc k0 m0 st0 Hco Hcc E0 m m1 (L & C & g & HG & U & N) (v & t2 & mh & le2 & o & vr & ((NH & CH) & LH) & X & _).
  set (sg := {| v_s := behavior_data._bhvSparkle; v_i := v_i st0; v_k := nil |}).
  assert (Gn : existsb (Pos.eqb (v_s sg)) BhvStep.sp_scripts = false) by (vm_compute; reflexivity).
  assert (HI : ObjInv.INVk lp bm bc oc0 SafeB bco pool (k0 * OW.OSZ) bcc st0 (Mem.nextblock g) (XK k0 m0) sg m).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | split; [ exact C | split; [ | split ] ] ].
    - intros (E & _). vm_compute in E. discriminate E.
    - intros _. split; [ exact (fun H => H) | intros A B; exfalso; exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ A B)) ].
    - exists g. split; [ left; split; [ intros E; rewrite E0 in E; discriminate E | exact HG ] | exact (conj (Ple_refl _) (conj U N)) ]. }
  pose proof (NativeVals.inv_lc lp bm bc oc0 SafeB (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms) bco pool (k0 * OW.OSZ) bcc st0 _ (XK k0 m0) Hco Hp Hcc m sg HI Gn) as (Q1 & Q2).
  apply (NvTab.nvB_all lp m m1 SafeB Q1). intros S HS.
  pose proof (NvTab.tab_sound lp H12 S NvTab.gsv (proj1 HS) NativeVals.nat_tab NvTab.vt0 (NvTab.vt0_good lp H12 Hsq S) NativeVals.nat_tab_ok) as T.
  apply SpawnNv.NI_nvB. destruct (andb_prop _ _ pre_chk) as (K1 & K2).
  assert (NI1 : SpawnNv.NI S m mh) by (destruct (NvTab.nvB_mono (fun _ => False) S _ _ (fun _ F => False_ind _ F) (conj NH CH)) as (A1 & A2); exact (conj (conj LH A2) A1)).
  refine (dirt_walk lp H12 S (proj1 HS) _ PD BoxHit.pr m mh _ t2 le2 m1 o T (Q2 S HS) NI1 _ K1 X).
  intros t v0 Hg Ht. destruct (peq t BA._t'16) as [-> | Hne]; [ rewrite K2 in Ht; discriminate Ht | ].
  rewrite PTree.gso in Hg by exact Hne. exact (NvTab.tpd_undef S _ _ t v0 Hg Ht).
Qed.

Section C.
Variables (bco bcc PB BB fl bpg gol : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block) (k0 : Z) (rs : list (list Z)) (x y z : Z) (m0 : mem) (t0 : Z).
Hypothesis CT : BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0.
Notation oo := (k0 * OW.OSZ).
Notation LSx := (BoxLoadRow.LS lp pool bco bcc PB BB no so bnp bsp bna bsa bdp k0 x y z m0).
Notation RG := (BoxUpd.Rg pool oo).

(* act_2 up to its load: the store half's facts, at a state LS *)
Lemma act2_ls : forall m t1 m1 vr1 ms, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0 8 m -> fr (BoxHold.Ow pool bcc k0) m0 m ->
  fr (RG BoxAct2.Psc) m ms -> SurfTov.scales pool oo ms 2 -> eval_funcall function_entry2 G ms (Internal BA.f_exclamation_box_act_2) [] t1 m1 vr1 ->
  exists mm a', BoxHit.PRE G ms mm /\ BoxAct2.ldrun G mm m1 /\ fr (RG BoxAct2.P2) ms mm /\ BoxHit.tkb pool oo (Int.repr 512) ms mm /\ LSx mm
    /\ Mem.load Mint32 mm pool (oo + 332) = Some (Vint (Int.repr a')) /\ 0 <= a' <= 5.
Proof using All.
  intros m t1 m1 vr1 ms HPI Fr0 R SC Ev. pose proof CT as CT'. destruct CT' as [c_p c_l c_co c_cc c_f c_b c_gl c_bb c_Gl c_np c_sp c_na c_sa c_dp c_ly c_k c_r c_i c_v c_pv c_xyz (_ & c_t)].
  destruct HPI as (P & Ms). destruct P as [Q1 Q2 Q3 Q4 (BL & Mm & TB & Sn & _) [A1 A2 A3 _ _] [C1 C2 C3 C4 C5 C6 C7 C8]].
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Nbp : bco <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp c_co) as Q; vm_compute in Q; discriminate Q).
  assert (Oh : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> SurfLeaves.is_fn G id f) by (intros id f; eapply BoxNat.Oh; eassumption).
  assert (GV : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) by (intros g b S; exact (Plt_Ple_trans _ _ _ (c_v g b S) Q1)).
  assert (K : LU.KDg pool k0 (fun d => ~ BoxAct2.Psc d) m ms).
  { apply (LU.kd_fr _ _ _ _ R). intros d N (_ & Q). apply N. replace d with (oo + d - oo) by lia. exact Q. }
  pose proof (SlotUpd.bw_o _ _ _ _ _ Q4) as Lc.
  assert (HB : BoxHit.hb5 G pool ms).
  { destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog BA._sExclamationBoxHitbox (Gvar BA.v_sExclamationBoxHitbox) (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (bh & Sb).
    assert (I : exists l, In (BA._sExclamationBoxHitbox, Init_int32 (Int.repr 512) :: l) TabDef.tini_tab)
      by (eexists; unfold TabDef.tini_tab; cbn [In gvar_init BA.v_sExclamationBoxHitbox]; tauto).
    destruct I as (l & I). destruct (Tabs.tini_in _ _ I) as (It & E). destruct (TB _ bh It Sb) as (LI & _). rewrite E in LI. destruct LI as (Lh & _).
    assert (Nh : bh <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sb) as Q; vm_compute in Q; discriminate Q).
    exists bh. split; [ exact Sb | split; [ exact Nh | ] ]. apply (fr_keep _ _ _ _ _ _ _ R Lh). intros i _ (Q & _). exact (Nh Q). }
  assert (J : exists lo hi, BoxAct2.bcs pool bco oo ms 2 t0 y lo hi /\ (t0 <> 0 -> lo = y /\ hi = y)).
  { eexists. eexists. split.
    - constructor; [ exact (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) | | | exact (LU.bst_kd _ m ms K ltac:(unfold BoxAct2.Psc; intros; lia) C3)
        | apply (LU.cl_kd _ m ms 164 _ _ K); [ unfold BoxAct2.Psc; intros; lia | exact C5 ] | apply (LU.cl_kd _ m ms 360 y y K); [ unfold BoxAct2.Psc; intros; lia | exact (C6 I) ]
        | exact (LU.nd_kd _ m ms K ltac:(unfold BoxAct2.Psc; intros; lia) C8) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; unfold BoxAct2.Psc; intros; lia | eassumption ]).
    - intros N. unfold LidPlace.by_n. cbn [Z.eqb Z.leb Z.compare Pos.eqb Pos.compare Pos.compare_cont].
      destruct (Z.eqb_spec t0 0) as [E | _]; [ destruct (N E) | ]. cbn [negb andb orb]. lia. }
  destruct J as (lo & hi & J & Ey).
  destruct (BoxHit.act2_ty G (LidReal.Hcs lp H12) pool bco oo c_co Hoo Nbp ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) (fun id co Hc => SymbolicLinking.linkorder_comp_env_extends lp object_helpers.prog id co (linked12_LO_object_helpers lp H12) Hc) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    ms t1 m1 vr1 t0 y lo hi c_t J HB Ev) as (mm & a' & E1 & LR & F & Jm & T & _ & Ha).
  assert (Jm' : BoxAct2.bcs pool bco oo mm a' t0 y y y).
  { destruct (Z.eqb_spec t0 0) as [E | N0]; [ exact Jm | destruct (Ey N0) as (-> & ->); exact Jm ]. }
  clear Jm Ey J. exists mm, a'. split; [ exact E1 | split; [ exact LR | split; [ exact F | split; [ exact T | split; [ | split; [ exact (BoxAct2.j_a _ _ _ _ _ _ _ _ _ Jm') | lia ] ] ] ] ] ].
  assert (F2 : fr (RG (fun d => BoxAct2.Psc d \/ BoxAct2.P2 d)) m mm).
  { eapply fr_trans; [ refine (fr_impl _ _ _ _ _ R) | refine (fr_impl _ _ _ _ _ F) ]; intros b i _ (E & D); split; auto. }
  destruct (BoxLoad.bld_rg lp pool PB Hp c_Gl no so bnp bsp bna bsa bdp c_np c_sp c_na c_sa c_dp k0 _ m mm GV F2 BL) as (LDm & _).
  assert (K2 : LU.KDg pool k0 (fun d => 0 <= d < 608 /\ ~ BoxAct2.Psc d /\ ~ BoxAct2.P2 d) m mm).
  { apply (LU.kd_fr _ _ _ _ F2). intros d (_ & N1 & N2) (_ & Q). replace (oo + d - oo) with d in Q by lia. tauto. }
  destruct (BoxLoad.box_rng _ _ _ c_xyz) as (_ & Ry & _).
  constructor.
  - eapply fr_trans; [ refine (fr_impl _ _ _ _ _ Fr0) | refine (fr_impl _ _ _ _ _ F2) ].
    + intros b q _ [E | (E & D)]; [ left; exact E | right; split; [ exact E | lia ] ].
    + intros b q _ (E & D). right. split; [ exact E | ]. unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs in D. lia.
  - exact LDm.
  - destruct Mm as (b0 & S0 & L0). exists b0. split; [ exact S0 | ]. intros j v Hj. apply (fr_keep _ _ _ _ _ _ _ F2 (L0 j v Hj)). intros i _ (E & _). revert E.
    intros ->. pose proof (Genv.genv_vars_inj G _ _ Hp S0) as Q. vm_compute in Q. discriminate Q.
  - exact (BoxAct2.j_cur _ _ _ _ _ _ _ _ _ Jm').
  - apply (K2 Mint32 536 _); [ cbn [size_chunk]; unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia | exact Ms ].
  - destruct C1 as [(c0 & (W0 & W1 & W2 & W3) & PO & AN) TH].
    assert (ANc : SurfVerts.ang_ok pool oo mm (LidPlace.cofe x y z 1 y y)) by (pose proof (LU.ang_kd _ m mm _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) AN) as [Q | (_ & Q)]; [ lia | right; split; [ reflexivity | exact Q ] ]).
    destruct (BoxAct2.j_y _ _ _ _ _ _ _ _ _ Jm') as (fy & Ly & By). constructor.
    + exists (LidPlace.cofe x y z 1 y y). split; [ unfold LidPlace.boxT, LidPlace.cofe; cbn; lia | split; [ | exact ANc ] ]. unfold SurfVerts.pos_ok. apply SurfXf.cases3.
      * pose proof (LU.psf_kd _ m mm 0 _ _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) (LU.pos_f _ _ 0 PO ltac:(lia))) as Q. rewrite W0 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
      * exists fy. split; [ replace (oo + 160 + 4 * 1) with (oo + 164) by lia; exact Ly | ]. change (LidPlace.cofe x y z 1 y y 1) with y. split; [ apply (BoxUpd.fin_le y y); [ lia | lia | exact By ] | intros _; exact By ].
      * pose proof (LU.psf_kd _ m mm 2 _ _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) (LU.pos_f _ _ 2 PO ltac:(lia))) as Q. rewrite W2 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
    + exact (LU.thr_kd _ m mm _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) TH).
  - refine (LU.scl_kd _ ms mm 2 (LU.kd_fr (fun d => ~ BoxAct2.P2 d) _ _ _ F _) _ SC).
    + intros d N1 (_ & Q). apply N1. replace d with (oo + d - oo) by lia. exact Q.
    + unfold BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs. intros. lia.
Qed.
End C.

(* act_rowF 2, with SEP and buf_pool asked of the update's own start *)
Theorem act_2 : forall bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0,
  BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0 ->
  SurfRel.SEP G m0 -> LidLoad.buf_pool G m0 ->
  A m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 12 <= OW.NS + OW.DS -> In st0 vm_tab -> v_s st0 = OW.BOXS ->
  forall m t m1 vr, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0 8 m -> fr (BoxHold.Ow pool bcc k0) m0 m -> JT bco bcc k0 m0 st0 m ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_exclamation_box_loop) [] t m1 vr -> JT bco bcc k0 m0 st0 m1.
Proof using All.
  intros bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0 CT Sep Bf P0 T0 Bd I0 E0 m t m1 vr HPI Fr0 J Ev.
  set (oo := k0 * OW.OSZ). pose proof CT as CT'. destruct CT' as [c_p c_l c_co c_cc c_f c_b c_gl c_bb c_Gl c_np c_sp c_na c_sa c_dp c_ly c_k c_r c_i c_v c_pv c_xyz (_ & c_t)].
  pose proof HPI as (P & _). destruct P as [Q1 _ _ Q4 (_ & _ & TB & _ & _) [A1 _ _ _ _] _].
  pose proof (SlotUpd.bw_o _ _ _ _ _ Q4) as Lc.
  assert (Hoo : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold oo, OW.OSZ, OW.NSLOT in *; lia).
  assert (Nbp : bco <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp c_co) as Q; vm_compute in Q; discriminate Q).
  assert (Hcs : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv G) ! id = Some co) by exact (LidReal.Hcs lp H12).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog _ (Gvar BA.v_sExclamationBoxActions) (linked12_LO_beh lp H12) BoxNat.dm_acts) as (bt & Sbt).
  assert (Nbt : bt <> pool) by (intros ->; pose proof (Genv.genv_vars_inj G _ _ Hp Sbt) as Q; vm_compute in Q; discriminate Q).
  assert (Vbt : Mem.valid_block m bt) by exact (Plt_Ple_trans _ _ _ (c_v _ _ Sbt) Q1).
  assert (Fa : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error BoxLoop.acts n = Some fn -> SurfLeaves.is_fn G f fn) by (intros n f fn; eapply BoxNat.act_fn; eassumption).
  assert (Oh : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> SurfLeaves.is_fn G id f) by (intros id f; eapply BoxNat.Oh; eassumption).
  destruct (BoxSplit.split_ev G Hcs pool bco bt oo c_co Sbt Hoo Nbp Nbt Fa ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m 2 t m1 vr Lc A1 ltac:(lia) TB Vbt Ev) as (ms & fn & t2 & vr2 & t1 & vr1 & Es & R & SC & An & Er).
  cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add BoxLoop.acts nth_error] in An. injection An as <-.
  assert (Vp : Mem.valid_block m pool) by exact (Plt_Ple_trans _ _ _ (c_v _ _ Hp) Q1).
  assert (Js : JT bco bcc k0 m0 st0 ms).
  { destruct (SymbolicLinking.linkorder_resolves_funct lp object_helpers.prog object_helpers._cur_obj_scale object_helpers.f_cur_obj_scale (linked12_LO_object_helpers lp H12) ltac:(vm_compute; reflexivity)) as (bn & Sn & Fn).
    pose proof (BoxKeep.nat_nv lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 c_co c_cc c_k E0 m object_helpers._cur_obj_scale bn _ _ t2 ms vr2 J ltac:(vm_compute; reflexivity) Sn Fn Es) as NV.
    refine (BoxOwn.own_row lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs c_co c_cc c_k c_r c_i I0 E0 m ms J _ NV (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) _).
    - refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). split; [ exact E | unfold BoxAct2.Psc, BoxKeep.Po in *; lia ].
    - exists 2. split; [ | lia ]. refine (BoxUpd.ld_fr pool oo _ _ _ _ _ _ R _ A1). cbn [size_chunk]. unfold BoxAct2.Psc. intros. lia. }
  destruct (act2_ls bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 CT m t1 m1 vr1 ms HPI Fr0 R SC Er) as (mm & a' & Ep & (bf & fd & t3 & vr3 & Sf & Ff & Ev3) & F & T & HL & La & Ha).
  assert (Jm : JT bco bcc k0 m0 st0 mm).
  { refine (BoxOwn.own_w lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 pool la Hp Hl bco bcc k0 m0 st0 rs c_co c_cc c_k c_r c_i I0 E0 ms mm Js _ (pre_nv bco bcc k0 m0 st0 c_co c_cc E0 ms mm Js Ep)
      (BoxLoadRow.s_co _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL) (ex_intro _ a' (conj La Ha)) (tkb_tyk _ _ _ _ T)).
    refine (fr_impl _ _ _ _ _ F). intros b q _ (E & D). split; [ exact E | unfold BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs, BoxHole.Hole in *; lia ]. }
  exact (BoxLoadRow.load_jt lp H12 Hsq Hsv bm bc oc0 SafeB Hsyms Hbm Hbc pool la Hp Hl HM bco bcc PB BB no so bnp bsp bna bsa bdp k0 rs x y z m0 c_co c_cc c_bb c_Gl c_np c_sp c_na c_sa c_dp c_k c_r c_i c_v c_pv c_xyz c_ly
    st0 I0 E0 Sep Bf P0 T0 Bd bf fd mm t3 m1 vr3 Sf Ff HL Jm Ev3).
Qed.
(* the core batch gives the two premises, as for LidLoadTie.nat_row_10; neither holds of today's PW and Pobjc *)
Theorem act_rowF_2 : (forall m, HoldTer.PW lp pool la m -> OW.tsa G m = false -> SurfRel.SEP G m) -> (forall m, A m -> LidLoad.buf_pool G m) ->
  BoxKeep.act_rowF lp bm bc oc0 SafeB pool la 2.
Proof using All.
  intros HS HB bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0 CT P0 HP T0 Bd I0 E0 _ _ m t m1 vr HPI Fr0 J _ Ev.
  exact (act_2 bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 t0 st0 CT (HS m0 HP T0) (HB m0 P0) P0 T0 Bd I0 E0 m t m1 vr HPI Fr0 J Ev).
Qed.
End S.
