(* bhvRedCoin@7, bhv_red_coin_init: hit_pc = RedRoom.hg_pc for HitHole's larger hole *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows ObjExit SpawnPc SpawnRow UnloadRows StepFree GsfrKeep PreKeep SlotHole PostKeep NativeSweep TurnTab.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA Require HitHole RedRoom.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SCO := SM64.Generated.surface_collision.

Module HH := HitHole.
Module RR := RedRoom.

Section SLOT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable Hole : Z -> Prop.
  Hypothesis HB : forall i, Hole i -> 0 <= i < OW.OSZ.
  Hypothesis HK : forall a b i, HH.SPW a b -> a <= i < b -> ~ Hole i.
  Hypothesis HF : forall i, 116 <= i < 118 -> ~ Hole i.
  Variables g g1 : mem.
  Hypothesis U : Mem.unchanged_on (RR.KH lp pool k0 Hole g) g g1.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Variable bcc : block.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis HP : Pobjc g.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis HRD : OW.runs G pool g k0 OW.REDS = true.
  Hypothesis HTy : Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr 16)).
  Hypothesis HDn : Mem.load Mfloat32 g1 pool (k0 * OW.OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).
  Hypothesis HPa : Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_PARENT) = Some (Vint Int.zero)
    \/ OW.slot_node pool (Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_PARENT)).
  Hypothesis HPn : forall la rs j, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
    0 <= j < OW.NSLOT -> Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs G pool g j OW.MARIOS = false /\ (OW.runs G pool g j OW.HSTARS = true -> In j (concat rs)).
  Hypothesis HFl : OW.flg_at G pool g k0 -> OW.flg_at G pool g1 k0.

  Notation gh := (RR.gh pool k0 g g1 bcc).

  Theorem hit_pc : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof.
    pose proof (RR.gh_ch lp pool k0 Hpool Hole HB g g1 U NB bcc Hbcc) as C1.
    pose proof (RR.gh_gl lp pool k0 Hpool Hole HB g g1 U PB NB bcc Hbcc) as C2.
    pose proof (PreKeep.h_ld pool k0 Hole _ g gh C1) as Lh.
    assert (LP : forall ch z, Mem.load ch g1 pool z = Mem.load ch gh pool z) by exact (C2 pool (RR.rg_ne lp _ _ Hpool ltac:(vm_compute; reflexivity))).
    assert (Kh : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ HH.SPW off (off + size_chunk ch)) ->
       Mem.load ch gh pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off)).
    { intros ch k off A B C. apply Lh. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
      - destruct C as [C | C]; [ exact (C eq_refl) | ]. exact (HK _ _ (i - k0 * OW.OSZ) C ltac:(lia) Hh).
      - pose proof (HB _ Hh). unfold OW.OSZ in *. nia. }
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (Hring la rs S2 Hr) as Hin.
    assert (TyH : Mem.load Mint32 gh pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)
      \/ Mem.load Mint32 gh pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr 16))) by (rewrite <- LP; exact HTy).
    assert (Kfb : SlotHole.fb0 gh pool (k0 * OW.OSZ) = SlotHole.fb0 g pool (k0 * OW.OSZ)).
    { unfold SlotHole.fb0. rewrite Lh; [ reflexivity | ]. intros _ i Hi. apply HF. unfold OW.O_FLAGS in Hi. cbn [size_chunk] in Hi. lia. }
    assert (KTh : OW.can_traj G pool g k0 -> OW.can_traj G pool gh k0).
    { intros _ b o Hs L. exfalso.
      assert (R : OW.runs G pool gh k0 OW.CANS = true) by (unfold OW.runs; rewrite L; unfold OW.sym_is; rewrite Hs; apply Pos.eqb_refl).
      rewrite (HH.runs_d g gh G pool k0 Kh k0 OW.CANS), (HH.nred g G pool k0 HRD OW.CANS ltac:(vm_compute; reflexivity)) in R. discriminate R. }
    pose proof (PreKeep.h_sym lp pool k0 Hpool Hole _ g gh C1) as Ls.
    pose proof (PreKeep.h_dyn lp pool k0 Hpool Hole _ g gh C1) as Ld.
    assert (Owh : OW.obj_w G bm gh).
    { refine (HH.obj_w_hole g gh G pool k0 Kh KTh Kfb HRD TyH _ _ _ Hpool bm _ _ _ _ _ _ Hring _ _ How).
      - rewrite <- LP. exact HDn.
      - rewrite <- LP. exact HPa.
      - intros la' rs' j Sl R Hj L. rewrite <- LP in L. exact (HPn la' rs' j Sl R Hj L).
      - intros id b _ Hn Hs. apply (Ls id b Hs). intros ->. vm_compute in Hn. discriminate Hn.
      - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g gh); [ | exact Ld | | exact Cls | exact Cso ].
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros k j _ _ Hj.
          assert (Hj' : 35 <= j <= 37)
            by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply Kh; unfold HH.SPW, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g gh mv).
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros P ? ? HPd _ _ ch z _. exact (Ld P HPd ch z).
      - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
        apply (PK.gcell_K g gh); [ | exact Hgc ].
        intros b Hs ch z. apply (Ls _ b Hs). intros E. vm_compute in E. discriminate E.
      - intros z _. apply (Ls _ bm Hbm_sym). intros E. vm_compute in E. discriminate E.
      - intros s b Hid Hs. destruct (ObjExit.scr_ids_ne3 s Hid) as (_ & N2). exact (Ls s b Hs N2).
      - intros F. apply (OW.flg_at_ext G pool g1 gh k0); [ | rewrite LP; reflexivity | intros sv _ _; split; rewrite LP; reflexivity | exact (HFl F) ].
        intros s _ R. rewrite <- R. unfold OW.runs. rewrite (RR.gl_cmd lp pool Hpool gh g1 C2 k0). reflexivity.
      - intros R. rewrite (HH.nred g G pool k0 HRD OW.WSPL ltac:(vm_compute; reflexivity)) in R. discriminate R. }
    pose proof (RR.gl_ow lp bm Hbm_sym gh g1 C2 Owh) as How1.
    assert (Rx0 : forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false).
    { intros s Hs. apply (HH.nred g G pool k0 HRD). destruct (Pos.eqb s OW.REDS) eqn:E; [ exfalso | reflexivity ]. apply Pos.eqb_eq in E. subst s.
      assert (A : existsb (Pos.eqb OW.REDS) OW.sp_scripts = true) by (apply existsb_exists; exists OW.REDS; exact (conj Hs (Pos.eqb_refl _))).
      vm_compute in A. discriminate A. }
    split; [ | split; [ | split; [ | split ] ] ].
    - refine (RR.slot_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool k0 Hpool Hk0 g g1 HP Hring Rx0 _ NV NB _ _ How1).
      + refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (Hkp & Nr) _. unfold RR.KH. destruct (peq b pool) as [-> | Np]; [ left | right; exact (conj Np Nr) ].
        split; [ reflexivity | ]. intros Hh. pose proof (HB _ Hh) as B. unfold ObjCreate.KP in Hkp. unfold OW.OSZ in *.
        destruct Hkp as [H | [H | [H | [H | [H | H]]]]]; [ exact (H eq_refl) | lia | lia | | | ].
        * refine (HK 4 20 (z - k0 * 608) _ _ Hh); [ unfold HH.SPW; clear; lia | lia ].
        * refine (HK 96 104 (z - k0 * 608) _ _ Hh); [ unfold HH.SPW; clear; lia | lia ].
        * refine (HK 0 2 (z - k0 * 608) _ _ Hh); [ unfold HH.SPW; clear; lia | lia ].
      + assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k0)).
        { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
          pose proof (Rx0 OW.MARIOS ltac:(apply GsfrKeep.ex_in; vm_compute; reflexivity)) as R.
          unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
          rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
        destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        destruct (Kd0 k0 Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t & Lt & It & _).
        assert (L : exists t', Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t') /\ In (Int.unsigned t') wmotr_interact_types).
        { destruct HTy as [E | E]; [ exists t; rewrite E; exact (conj Lt It) | exists (Int.repr 16); split; [ exact E | vm_compute; tauto ] ]. }
        destruct L as (t' & L' & I'). exists t'. split; [ exact L' | split; [ exact I' | ] ].
        destruct (HH.old_ty g g1 G pool k0 HRD HTy (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin) t' L') as (N1 & N2 & _). exact (conj N1 N2).
      + intros _ a Ha.
        assert (Ha' : 35 <= a <= 37)
          by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        rewrite LP. apply Kh; unfold HH.SPW, OW.OSZ; cbn [size_chunk]; lia.
    - intros la' Sl. rewrite (RR.gl_rings lp pool Hpool gh g1 C2 la' Sl). apply (HH.rings_d g gh pool k0 Kh).
      apply PK.ld32_eq. apply (Ls _ la' Sl). intros E. vm_compute in E. discriminate E.
    - intros i. rewrite (RR.gl_cmd lp pool Hpool gh g1 C2 i). apply (HH.ld32_d g gh pool k0 Kh); unfold HH.SPW, OW.O_CMD, OW.OSZ; lia.
    - rewrite (RR.gl_tsa lp gh g1 C2). exact (PreKeep.h_tsa lp pool k0 Hpool Hole _ g gh C1).
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
      assert (Np : b <> pool) by exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
      assert (Nr : ~ rg b).
      { intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
        assert (A : forallb (fun x => negb (existsb (Pos.eqb x) StepFree.sfr_ids)) ObjFrame.allow_n = true) by (vm_compute; reflexivity).
        exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)). }
      rewrite (C2 b Nr). exact (PreKeep.h_off pool k0 Hole _ g gh C1 Mint32 b z Np).
  Qed.
End SLOT.

(* ---- the exit ---- *)
Section EXIT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).
  Hypothesis Hred : v_s st0 = OW.REDS.



  Section RUN.
  Variable Hole : Z -> Prop.
  Hypothesis HB : forall i, Hole i -> 0 <= i < OW.OSZ.
  Hypothesis HK : forall a b i, HH.SPW a b -> a <= i < b -> ~ Hole i.
  Hypothesis HF : forall i, 116 <= i < 118 -> ~ Hole i.
  Notation KHm := (RR.KH lp pool k Hole).
  Lemma Hoc' : 0 <= oc <= 145312. Proof using Hk. clear Hred. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
  Lemma Npb : pool <> bcc. Proof using Hbcc Hp. exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hp ltac:(vm_compute; reflexivity)). Qed.
  Lemma Npg : pool <> go. Proof using Hgo Hp. exact (ClearKeep.symne_b _ _ _ _ _ Hgo Hp ltac:(vm_compute; reflexivity)). Qed.
  Lemma Nbg : bcc <> go. Proof using Hbcc Hgo. exact (ClearKeep.symne_b _ _ _ _ _ Hgo Hbcc ltac:(vm_compute; reflexivity)). Qed.

  Lemma kh_ld : forall m m1 ch b z v, Mem.unchanged_on (KHm m) m m1 ->
    (forall i, z <= i < z + size_chunk ch -> KHm m b i) -> Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v.
  Proof using Type. intros m m1 ch b z v U H L. exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U H L). Qed.
  Lemma kh_win : forall m i, oc + 460 <= i < oc + 504 -> KHm m pool i.
  Proof using HK.
    clear Hred. intros m i Hi. left. split; [ reflexivity | ]. apply (HK 460 504); [ unfold HH.SPW; clear; lia | lia ].
  Qed.

  Lemma fld : forall g m m1 ch off, GR g m -> Mem.unchanged_on (KHm m) m m1 -> BhvStep.pback m m1 -> Mem.valid_block g pool ->
    off + size_chunk ch <= 460 \/ 502 <= off ->
    Mem.load ch (ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42) pool (oc + off) = Mem.load ch m1 pool (oc + off).
  Proof using Hbcc Hp.
    clear Hred Hk. intros g m m1 ch off (_ & U & PB & _) U1 PB1 Vp D. assert (E42 : Z.of_nat 42 = 42) by reflexivity.
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L0. pose proof (Mem.unchanged_on_nextblock _ _ _ U1) as L1.
    symmetry. apply (Mem.load_unchanged_on_1 (fun b z => b = pool /\ ~ (oc + 460 <= z < oc + 502))).
    - constructor.
      + rewrite ObjRows.fol_nb. exact (Ple_trans _ _ _ L0 L1).
      + intros b o w p _ Hv. unfold Mem.valid_block in Hv. rewrite ObjRows.fol_nb in Hv. rewrite ObjRows.fol_perm. tauto.
      + intros b o (-> & H) _. symmetry. apply ObjRows.fol_pool_out. rewrite E42. unfold OW.O_CMD. lia.
    - unfold Mem.valid_block. rewrite ObjRows.fol_nb. exact Vp.
    - intros i Hi. split; [ reflexivity | lia ].
  Qed.
  Lemma gld : forall g m ch off, GR g m -> Mem.valid_block g pool -> off + size_chunk ch <= 460 \/ 502 <= off ->
    Mem.load ch m pool (oc + off) = Mem.load ch g pool (oc + off).
  Proof using Hbcc Hp.
    clear Hred Hk. intros g m ch off (_ & U & _ & _) Vp D. apply (Mem.load_unchanged_on_1 _ g m ch pool (oc + off) U Vp).
    intros i Hi. split; [ exact Npb | ]. intros (_ & H). unfold OW.O_CMD, OW.O_STK in H. lia.
  Qed.

  Theorem hit_exit : forall st m m1, v_s st = OW.REDS -> In st vm_tab -> INV st m -> BhvStep.vmc G bcc pool oc m st ->
    Mem.unchanged_on (KHm m) m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
    Mem.load Mint32 m1 pool (oc + 304) = Mem.load Mint32 m pool (oc + 304) \/ Mem.load Mint32 m1 pool (oc + 304) = Some (Vint (Int.repr 16)) ->
    Mem.load Mfloat32 m1 pool (oc + 520) = Some (Vsingle Float32.zero) ->
    Mem.load Mint32 m1 pool (oc + 104) = Some (Vint Int.zero) \/ OW.slot_node pool (Mem.load Mint32 m1 pool (oc + 104)) ->
    (forall g la rs j, GPo g -> GR g m -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs ->
       0 <= j < OW.NSLOT -> Mem.load Mint32 m1 pool (oc + 104) = Some (OW.slot_v pool j) ->
       OW.runs G pool g j OW.MARIOS = false /\ (OW.runs G pool g j OW.HSTARS = true -> In j (concat rs))) ->
    (forall f, Mem.load Mint32 m pool (oc + 140) = Some (Vint f) -> Int.and f OW.MOVES = Int.zero ->
       exists f', Mem.load Mint32 m1 pool (oc + 140) = Some (Vint f') /\ Int.and f' OW.MOVES = Int.zero) ->
    (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ BhvStep.vmc G bcc pool oc m1 st.
  Proof using All.
    intros st m m1 Es Hst HI HV U1 NV1 HTy HDn HPa HPn HFl.
    destruct (RR.red_open lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X Hred st m Es HI) as (Hn & Hc & g & (HP & HVg & HX) & Hgr).
    pose proof (Mem.unchanged_on_nextblock _ _ _ U1) as L1.
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
    assert (HV1 : BhvStep.vmc G bcc pool oc m1 st).
    { destruct (BhvStep.st_facts st Hst) as (_ & _ & Hd & _). destruct HV as ((b & Hsb & Hcm) & Hsi & Hks). split; [ | split ].
      - exists b. split; [ exact Hsb | ]. apply (kh_ld m m1 _ _ _ _ U1); [ | exact Hcm ].
        intros i _. right. exact (conj (not_eq_sym Npb) (RR.rg_ne lp _ _ Hbcc BhvStep.bc_not_allow)).
      - apply (kh_ld m m1 _ _ _ _ U1); [ | exact Hsi ]. intros i Hi. apply kh_win. unfold OW.O_SIDX in Hi. cbn [size_chunk] in Hi. lia.
      - intros n f Hf. pose proof (Hks n f Hf) as F.
        assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hf; discriminate).
        assert (W : forall i, oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n) <= i
                      < oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n) + size_chunk Mint32 -> KHm m pool i)
          by (intros i Hi; apply kh_win; unfold OW.O_STK in Hi; cbn [size_chunk] in Hi; lia).
        destruct f as [s0 i0 | ].
        + destruct F as (b0 & Hb0 & L0). exists b0. split; [ exact Hb0 | exact (kh_ld m m1 _ _ _ _ U1 W L0) ].
        + destruct F as (c & L0). exists c. exact (kh_ld m m1 _ _ _ _ U1 W L0). }
    split; [ | exact HV1 ].
    set (g1 := ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42).
    pose proof (RR.fol_kh lp pool bcc k Hp Hbcc nb0 Hole g m m1 Hgr U1 (proj1 NV1)) as Ug.
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1)
      by exact (RR.fol_nv lp bm SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 g m m1 Hgr NV1).
    assert (NBg : Mem.nextblock g1 = Mem.nextblock g) by exact (ObjRows.fol_nb _ _ _ _ _ _).
    assert (F1 : forall ch off, off + size_chunk ch <= 460 \/ 502 <= off -> Mem.load ch g1 pool (oc + off) = Mem.load ch m1 pool (oc + off))
      by (intros ch off D; exact (fld g m m1 ch off Hgr U1 (proj1 NV1) Vp D)).
    assert (F0 : forall ch off, off + size_chunk ch <= 460 \/ 502 <= off -> Mem.load ch m pool (oc + off) = Mem.load ch g pool (oc + off))
      by (intros ch off D; exact (gld g m ch off Hgr Vp D)).
    assert (HRD : OW.runs G pool g k OW.REDS = true).
    { destruct HVg as ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. rewrite Hred in Hb. rewrite Hb. apply Pos.eqb_refl. }
    destruct (hit_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool k Hp Hk Hole HB HK HF g g1 Ug (proj1 NVg) NBg bcc Hbcc HP NVg
                (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) HRD) as (HP1 & Rng & Cmd & Tsa & Sfr).
    { change O_INTERACT_TYPE with 304.
      rewrite (F1 Mint32 304), <- (F0 Mint32 304) by (cbn [size_chunk]; lia). exact HTy. }
    { change HITBOX_DOWN_OFF with 520. rewrite F1 by lia. exact HDn. }
    { change OW.O_PARENT with 104. rewrite F1 by (cbn [size_chunk]; lia). exact HPa. }
    { intros la rs j Sl R Hj L. change OW.O_PARENT with 104 in L. rewrite F1 in L by (cbn [size_chunk]; lia).
      exact (HPn g la rs j (conj HP (conj HVg HX)) Hgr Sl R Hj L). }
    { intros Fg s Hs R. pose proof (HH.runs_d g g1 G pool k) as Rd.
      assert (R0 : OW.runs G pool g k s = true).
      { unfold OW.runs, OW.ld32 in R |- *. rewrite CM.load_eq in R |- *. rewrite <- R. f_equal.
        destruct (Mem.load Mint32 g pool (oc + OW.O_CMD)) as [v |] eqn:L.
        - rewrite (kh_ld g g1 Mint32 pool _ v Ug); [ reflexivity | | exact L ].
          intros i Hi. apply kh_win. unfold OW.O_CMD in Hi. cbn [size_chunk] in Hi. lia.
        - destruct HVg as ((b & _ & L') & _). congruence. }
      assert (Em : OW.msk s = OW.MOVES).
      { pose proof (HH.only_red g G pool k HRD s) as O. destruct (Genv.find_symbol G s) as [b |] eqn:Hb.
        - rewrite (O b eq_refl R0). vm_compute. reflexivity.
        - unfold OW.runs in R0. destruct (OW.ld32 g pool (oc + OW.O_CMD)) as [[| | | | | ? ?] |]; try discriminate R0. unfold OW.sym_is in R0. rewrite Hb in R0. discriminate R0. }
      destruct (Fg s Hs R0) as ((f & Lf & E) & _). split;
        [ | intros Iv; exfalso; destruct Iv as [<- | [<- | [<- | []]]]; rewrite (HH.nred g G pool k HRD _ ltac:(vm_compute; reflexivity)) in R0; discriminate R0 ].
      rewrite Em in E |- *. change OW.O_OFLAGS with 140 in *.
      destruct (HFl f) as (f' & L' & E'); [ rewrite F0 by (cbn [size_chunk]; lia); exact Lf | exact E | ].
      exists f'. split; [ rewrite F1 by (cbn [size_chunk]; lia); exact L' | exact E' ]. }
    assert (HG1 : GPo g1).
    { split; [ exact HP1 | split ].
      - apply (PostKeep.vo_un lp pool oc g g1 st0 (RR.Dst0 st0 Hst0)); [ | exact HVg ]. refine (Mem.unchanged_on_implies _ _ _ _ Ug _).
        intros b o (-> & Ho) _. apply kh_win. unfold OW.O_CMD in Ho. lia.
      - exact (HXt g g1 HP HP1 Rng Cmd Tsa Sfr HX). }
    assert (Hgr1 : GR g1 m1).
    { apply (ObjRows.fol_gr_n lp bm SafeB go pool oc bcc bcc Npg (not_eq_sym Npb) nb0 X Nbg 42 g m m1 ltac:(cbn; lia) Hgr L1).
      intros b o Hb Hr.
      assert (Vm : Mem.valid_block m b)
        by (destruct Hgr as (_ & Ugm & _); destruct Hb as [-> | (-> & _)]; eapply Mem.valid_block_unchanged_on; [ exact Ugm | exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hbcc) | exact Ugm | exact Vp ]).
      assert (Hs : KHm m b o).
      { destruct Hb as [-> | (-> & Ho)]; [ right; exact (conj (not_eq_sym Npb) (RR.rg_ne lp _ _ Hbcc BhvStep.bc_not_allow)) | ].
        assert (E42 : Z.of_nat 42 = 42) by reflexivity. rewrite E42 in Ho. apply kh_win. unfold OW.O_CMD in Ho. lia. }
      pose proof (proj2 (Mem.unchanged_on_perm _ _ _ U1 b o Cur Readable Hs Vm) Hr) as Hr0.
      exact (conj Hr0 (Mem.unchanged_on_contents _ _ _ U1 b o Hs Hr0)). }
    assert (Hc1 : BhvStep.cur go pool oc m1).
    { unfold BhvStep.cur in *. apply (kh_ld m m1 _ _ _ _ U1); [ | exact Hc ]. intros i _. right.
      exact (conj (not_eq_sym Npg) (RR.rg_ne lp _ _ Hgo ltac:(vm_compute; reflexivity))). }
    intros l st' Hl Hin. apply (RR.red_close lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X Hred st' m1 g1);
      [ | exact (Ple_trans _ _ _ Hn L1) | exact Hc1 | exact HG1 | exact Hgr1 ].
    intros Ip. destruct (ObjInv.P_back st l st' Hst Hl Hin Ip) as (E & _). rewrite Es in E. vm_compute in E. discriminate E.
  Qed.
  End RUN.
End EXIT.
