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
From SM64.Proofs.WMotRRequiresA.Unwired Require HitHole RedRoom.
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
    { refine (HH.obj_w_hole g gh G pool k0 Kh KTh Kfb HRD TyH _ _ Hpool bm _ _ _ _ _ _ Hring _ _ How).
      - rewrite <- LP. exact HDn.
      - rewrite <- LP. exact HPa.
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
      - intros F. apply (OW.flg_at_ext G pool g1 gh k0); [ | rewrite LP; reflexivity | exact (HFl F) ].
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
