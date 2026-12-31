(* BoxAct2Row.v -- BoxKeep.act_rowF 2: scale, hit and gate stores (BoxOwn), then the load (BoxLoadRow.load_jt).                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing LidReal ObjStep ObjLoop ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfTov SurfObj SurfRel BoxLoad BoxHold BoxNat HoldTer TurnRow.
From SM64.Proofs.WMotRRequiresA Require WpKit SurfLeaves LidHold LidStep LidUpd LidPlace BoxUpd BoxAct2 BoxLoop RedRoom NvTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxTurn BoxPi BoxSplit BoxKeep BoxHole BoxOwn BoxHit BoxLoadRow LidLoad LoadKeep LoadNv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module LU := LidUpd.
Module SL := surface_load.
Module BA := behavior_actions.
Import SurfXf.

(* new values of the store half, from the whole action's *)
Lemma nv_pre : forall P pool oo R ms mm m', BhvStep.nvB P ms m' -> BhvStep.pback mm m' -> Mem.valid_block ms pool -> fr (BoxUpd.Rg pool oo BoxAct2.P2) ms mm -> fr R mm m' ->
  (forall i, BoxAct2.P2 (i - oo) -> R pool i -> oo + 2 <= i < oo + 4) -> BoxHit.NF pool oo ms mm -> BhvStep.nvB P ms mm.
Proof.
  intros P pool oo R ms mm m' (B & N) B1 Vp (L1 & U1) (L2 & U2) HR HN.
  assert (PM : BhvStep.pback ms mm).
  { intros b i k p V. rewrite <- (B b i k p V). symmetry. apply B1. exact (Plt_Ple_trans _ _ _ V L1). }
  split; [ exact PM | ]. intros b i V Rd D. pose proof (proj1 (PM b i Cur Readable V) Rd) as Rs. assert (Vm : Mem.valid_block mm b) by exact (Plt_Ple_trans _ _ _ V L1).
  assert (Q : b = pool /\ BoxAct2.P2 (i - oo)).
  { destruct (peq b pool) as [E | E].
    - split; [ exact E | ]. assert (C : BoxAct2.P2 (i - oo) \/ ~ BoxAct2.P2 (i - oo)) by (unfold BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; lia).
      destruct C as [K | K]; [ exact K | ]. exfalso. apply D. apply (Mem.unchanged_on_contents _ _ _ U1); [ | exact Rs ]. split; [ exact V | intros (_ & K'); exact (K K') ].
    - exfalso. apply D. apply (Mem.unchanged_on_contents _ _ _ U1); [ | exact Rs ]. split; [ exact V | intros (K' & _); exact (E K') ]. }
  destruct Q as (-> & Q). assert (C : oo + 2 <= i < oo + 4 \/ ~ oo + 2 <= i < oo + 4) by lia. destruct C as [C | C].
  - destruct (HN i C Rs) as (_ & [K | K]); [ destruct (D K) | ]. destruct (ZMap.get i (Mem.mem_contents mm) !! pool); [ exact I | exact I | destruct K ].
  - assert (E : ZMap.get i (Mem.mem_contents m') !! pool = ZMap.get i (Mem.mem_contents mm) !! pool).
    { apply (Mem.unchanged_on_contents _ _ _ U2); [ split; [ exact Vm | intros K; exact (C (HR i Q K)) ] | exact Rd ]. }
    rewrite <- E in D |- *. apply N; [ exact V | exact (proj2 (B pool i Cur Readable V) Rs) | exact D ].
Qed.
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

Section C.
Variables (bco bcc PB BB fl bpg gol : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block) (k0 : Z) (rs : list (list Z)) (x y z : Z) (m0 : mem) (t0 : Z) (st0 : vst).
Hypothesis CT : BoxPi.CTX lp pool la bco bcc PB BB fl bpg gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0.
Notation oo := (k0 * OW.OSZ).
Notation LSx := (BoxLoadRow.LS lp pool bco bcc PB BB no so bnp bsp bna bsa bdp k0 x y z m0).
Notation RG := (BoxUpd.Rg pool oo).

(* act_2 up to its load: the store half's facts, at a state LS *)
Lemma act2_ls : forall m t1 m1 vr1 ms, BoxPi.PI lp pool la bco PB BB fl gol no so bnp bsp bna bsa bdp k0 rs x y z m0 2 t0 8 m -> fr (BoxHold.Ow pool bcc k0) m0 m ->
  fr (RG BoxAct2.Psc) m ms -> SurfTov.scales pool oo ms 2 -> eval_funcall function_entry2 G ms (Internal BA.f_exclamation_box_act_2) [] t1 m1 vr1 ->
  exists mm a', BoxAct2.ldrun G mm m1 /\ fr (RG BoxAct2.P2) ms mm /\ BoxHit.tkb pool oo (Int.repr 512) ms mm /\ BoxHit.NF pool oo ms mm /\ LSx mm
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
    - constructor; [ exact (BoxUpd.cur_fr pool bco oo Nbp _ _ _ R Lc) | | | exact (LU.bst_kd _ _ m ms K ltac:(unfold BoxAct2.Psc; intros; lia) C3)
        | apply (LU.cl_kd _ _ m ms 164 _ _ K); [ unfold BoxAct2.Psc; intros; lia | exact C5 ] | apply (LU.cl_kd _ _ m ms 360 y y K); [ unfold BoxAct2.Psc; intros; lia | exact (C6 I) ]
        | exact (LU.nd_kd _ _ m ms K ltac:(unfold BoxAct2.Psc; intros; lia) C8) ]; (refine (K _ _ _ _ _); [ cbn [size_chunk]; unfold BoxAct2.Psc; intros; lia | eassumption ]).
    - intros N. unfold LidPlace.by_n. cbn [Z.eqb Z.leb Z.compare Pos.eqb Pos.compare Pos.compare_cont].
      destruct (Z.eqb_spec t0 0) as [E | _]; [ destruct (N E) | ]. cbn [negb andb orb]. lia. }
  destruct J as (lo & hi & J & Ey).
  destruct (BoxHit.act2_ty G (LidReal.Hcs lp H12) pool bco oo c_co Hoo Nbp ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) (fun id co Hc => SymbolicLinking.linkorder_comp_env_extends lp object_helpers.prog id co (linked12_LO_object_helpers lp H12) Hc) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    ms t1 m1 vr1 t0 y lo hi c_t J HB Ev) as (mm & a' & LR & F & Jm & T & N & Ha).
  assert (Jm' : BoxAct2.bcs pool bco oo mm a' t0 y y y).
  { destruct (Z.eqb_spec t0 0) as [E | N0]; [ exact Jm | destruct (Ey N0) as (-> & ->); exact Jm ]. }
  clear Jm Ey J. exists mm, a'. split; [ exact LR | split; [ exact F | split; [ exact T | split; [ exact N | split; [ | split; [ exact (BoxAct2.j_a _ _ _ _ _ _ _ _ _ Jm') | lia ] ] ] ] ] ].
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
    assert (ANc : SurfObj.ang_ok pool oo mm (LidPlace.cofe x y z 1 y y)) by (pose proof (LU.ang_kd _ _ m mm _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) AN) as [Q | (_ & Q)]; [ lia | right; split; [ reflexivity | exact Q ] ]).
    destruct (BoxAct2.j_y _ _ _ _ _ _ _ _ _ Jm') as (fy & Ly & By). constructor.
    + exists (LidPlace.cofe x y z 1 y y). split; [ unfold LidPlace.boxT, LidPlace.cofe; cbn; lia | split; [ | exact ANc ] ]. unfold SurfObj.pos_ok. apply SurfXf.cases3.
      * pose proof (LU.psf_kd _ _ m mm 0 _ _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) (LU.pos_f _ _ 0 PO ltac:(lia))) as Q. rewrite W0 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
      * exists fy. split; [ replace (oo + 160 + 4 * 1) with (oo + 164) by lia; exact Ly | ]. change (LidPlace.cofe x y z 1 y y 1) with y. split; [ apply (BoxUpd.fin_le y y); [ lia | lia | exact By ] | intros _; exact By ].
      * pose proof (LU.psf_kd _ _ m mm 2 _ _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) (LU.pos_f _ _ 2 PO ltac:(lia))) as Q. rewrite W2 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
    + exact (LU.thr_kd _ _ m mm _ K2 ltac:(unfold BoxAct2.Psc, BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs; intros; lia) TH).
  - refine (LU.scl_kd _ _ ms mm 2 (LU.kd_fr _ _ (fun d => ~ BoxAct2.P2 d) _ _ _ F _) _ SC).
    + intros d N1 (_ & Q). apply N1. replace d with (oo + d - oo) by lia. exact Q.
    + unfold BoxAct2.P2, BoxAct2.Ph, BoxAct2.Pvs. intros. lia.
Qed.
End C.
End S.
