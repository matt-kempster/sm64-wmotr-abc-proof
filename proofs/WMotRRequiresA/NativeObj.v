(* ======================================================================= *)
(* NativeObj.v: the natives walked one at a time, put together:            *)
(*   obj_keep   native_res_on at NativeSweep.obj_sites                     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  Clightdefs Maps Memory Globalenvs Smallstep Events ClightBigstep Memdata.
From SM64.Generated Require object_list_processor level_update mario behavior_script audio_external behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2.
From SM64.Proofs Require SpawnInit SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ClearKeep BhvStep ObjFamily ObjInv NvTab NativeSweep SpawnRow StepFree.
From SM64.Proofs.WMotRRequiresA Require BubbleNat CanKeep RedRoom RedNat CoinKeep StarInit StarKeep CoinYellow CoinForm TrigNat FormNat UpNat PoleSlot.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := behavior_script.
Module SR := SpawnRow.

Section OBJ.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_syms : SpawnInit.SafeB_syms_ok lp SafeB.
  Lemma HSafeB_snd : forall b, Genv.find_symbol G SM64.Generated.audio_external._sSoundRequests = Some b -> ~ SafeB b.
  Proof using HSafeB_syms. intros b Hs Hb. pose proof (proj1 HSafeB_syms _ b Hs Hb) as E. vm_compute in E. discriminate E. Qed.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Notation keep := (BhvStep.native_res_on lp pool (k * OW.OSZ) bcc
    (ObjInv.INVk lp bm bc0 oc0 SafeB go pool (k * OW.OSZ) bcc st0 nb0 X) (ObjFamily.Qfam (v_s st0))).

  Lemma keep_app : forall l1 l2, keep l1 -> keep l2 -> keep (l1 ++ l2).
  Proof using Type.
    intros l1 l2. apply BhvStep.native_res_on_split. intros s i f H. rewrite NativeSweep.nsite_in_app in H. exact (orb_prop _ _ H).
  Qed.

  (* a red coin's parent (ObjWorld.star_par, P20) *)
  Lemma red_par : forall m, Pobjc m -> forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    forall i j, In i (concat rs) -> OW.runs G pool m i OW.REDS = true -> 0 <= j < OW.NSLOT ->
    Mem.load Mint32 m pool (i * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs G pool m j OW.MARIOS = false /\ (OW.runs G pool m j OW.HSTARS = true -> In j (concat rs)).
  Proof using Hp.
    intros m (_ & _ & _ & _ & _ & How) la rs S2 R.
    destruct How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2' & _ & _ & _ & _ & _ & C).
    rewrite Hp in S1. injection S1 as <-. rewrite S2 in S2'. injection S2' as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R'. rewrite R in R'. injection R' as <-.
    exact (proj2 (proj2 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C))).
  Qed.

  Lemma fix_of : forall g la rs i, Pobjc g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In i (concat rs) ->
    OW.fix_at G pool g i.
  Proof using Hp.
    intros m la rs i (_ & _ & _ & _ & _ & How) S2 R Hin.
    destruct How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs' & fs & S1 & S2' & _ & _ & _ & _ & _ & C).
    rewrite Hp in S1. injection S1 as <-. rewrite S2 in S2'. injection S2' as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R'. rewrite R in R'. injection R' as <-.
    exact (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) i Hin).
  Qed.
  Lemma form_par : forall g la rs i j, Pobjc g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In i (concat rs) ->
    OW.runs G pool g i OW.COINFS = true -> 0 <= j < OW.NSLOT -> Mem.load Mint32 g pool (i * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs G pool g j OW.MARIOS = false.
  Proof using Hp. intros g la rs i j HP S2 R Hin Ri Hj L. exact (proj2 (proj1 (proj2 (proj2 (fix_of g la rs i HP S2 R Hin))) Ri j Hj L)). Qed.
  Lemma mario_bhv : forall g la rs j, Pobjc g -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs) ->
    OW.runs G pool g j OW.MARIOS = true -> OW.is_bhv G pool g j OW.MARIOS.
  Proof using Hp. intros g la rs j HP S2 R Hin Rj. exact (proj1 (proj2 (fix_of g la rs j HP S2 R Hin)) OW.MARIOS (or_intror (or_intror eq_refl)) Rj). Qed.

  Theorem obj_keep : keep NativeSweep.obj_sites.
  Proof using All.
    assert (E : NativeSweep.obj_sites = BubbleNat.bub_sites ++ CanKeep.can_sites ++ RedRoom.room_sites
      ++ [(OW.REDS, 7%nat, SM64.Generated.obj_behaviors._bhv_red_coin_init)] ++ CoinKeep.coin_sites ++ StarInit.init_sites ++ StarKeep.loop_sites ++ CoinYellow.yel_sites ++ CoinForm.form_sites ++ TrigNat.trig_sites ++ FormNat.f5_sites ++ UpNat.up_sites ++ PoleSlot.pole_sites)
      by reflexivity.
    rewrite E. pose proof red_par as HP20. pose proof HSafeB_snd as HSnd. pose proof form_par as HPM. pose proof mario_bhv as HMB.
    repeat apply keep_app.
    - eapply BubbleNat.bub_keep; eassumption.
    - eapply CanKeep.can_keep; eassumption.
    - eapply RedRoom.room_keep; eassumption.
    - eapply RedNat.red_init_keep; eassumption.
    - eapply CoinKeep.coin_keep; eassumption.
    - eapply StarInit.init_keep; eassumption.
    - eapply StarKeep.loop_keep; eassumption.
    - eapply CoinYellow.yellow_keep; eassumption.
    - eapply CoinForm.form_keep; eassumption.
    - eapply TrigNat.trig_keep; eassumption.
    - eapply FormNat.f5_keep; eassumption.
    - eapply UpNat.up_keep; eassumption.
    - eapply PoleSlot.pole_keep5; eassumption.
  Qed.
End OBJ.
