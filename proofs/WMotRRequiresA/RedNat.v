(* RedNat.v -- native_res_on at bhvRedCoin@7, bhv_red_coin_init *)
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
From SM64.Proofs.WMotRRequiresA Require HitHole RedRoom RedInit RedRun RedCall.
From SM64.Proofs.WMotRRequiresA Require FfWorld TabDef Tabs LidReal ObjLoop NearAny SurfXf.
From SM64.Generated Require obj_behaviors.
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

Module RR := RedRoom.
Module RC := RedCall.

Lemma dm_red : (prog_defmap obj_behaviors.prog) ! obj_behaviors._bhv_red_coin_init = Some (Gfun (Internal obj_behaviors.f_bhv_red_coin_init)).
Proof. vm_compute. reflexivity. Qed.
Section RED7.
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
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).

  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).

  Definition NPg (g : mem) (la : block) (j : Z) : Prop :=
    OW.runs G pool g j OW.MARIOS = false /\ (forall rs, OW.rings g pool la = Some rs -> In j (concat rs)).

  (* the ghost's facts, at the memory itself *)
  Lemma en_of : v_s st0 = OW.REDS -> forall g m la, GPo g -> GR g m -> BhvStep.cur go pool oc m -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    exists f t, RC.EN lp pool go la k f t (NPg g la) m /\ (forall s, In s OW.sp_scripts -> True)
      /\ Mem.load Mint32 g pool (oc + 140) = Some (Vint f).
  Proof using All.
    intros Hred g m la (HP & HVg & HX) Hgr Hc Sla.
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la' & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hp in S1. injection S1 as <-. rewrite Sla in S2. injection S2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (proj1 (HXr g la rs HX Sla Hr)) as Hin.
    assert (HRD : OW.runs G pool g k OW.REDS = true).
    { destruct HVg as ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. rewrite Hred in Hb. rewrite Hb. apply Pos.eqb_refl. }
    assert (Rx0 : forall s, In s OW.sp_scripts -> OW.runs G pool g k s = false) by exact (RR.red_rx lp pool k st0 Hred g HVg).
    assert (Tp : exists t, Mem.load Mint32 g pool (oc + 304) = Some (Vint t)).
    { assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k)).
      { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
        pose proof (Rx0 OW.MARIOS ltac:(apply GsfrKeep.ex_in; vm_compute; reflexivity)) as R.
        unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
        rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
      destruct (Kd0 k Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t & Lt & _). exists t. exact Lt. }
    destruct Tp as (t & Lt).
    destruct (OW.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ C k Hin OW.REDS (or_introl eq_refl) HRD) as ((f & Lf & _) & _).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) k Hin)))) HRD) as Lsc.
    exists f, t. split; [ | split; [ intros; exact I | exact Lf ] ].
    destruct Hgr as (_ & Ug & _).
    assert (Vv : forall ch b z v, Mem.load ch g b z = Some v -> Mem.valid_block g b) by (intros ch; exact (SurfXf.load_valid ch g)).
    split; [ exact Hc | ]. refine (RC.ef_keep lp pool go la k Hp (ClearKeep.symne_b _ _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)) Sla f t (NPg g la) g m _ _ _).
    - intros ch id b z v S N L. unfold RC.okid in N. apply andb_prop in N as (N & N3). apply andb_prop in N as (_ & N2). apply negb_true_iff in N2, N3.
      apply Pos.eqb_neq in N2, N3. rewrite (Mem.load_unchanged_on_1 _ g m ch b z Ug (Vv _ _ _ _ L)); [ exact L | ].
      intros i _. split; [ exact (Genv.global_addresses_distinct G N3 S Hbcc) | intros (E & _); exact (Genv.global_addresses_distinct G N2 S Hp E) ].
    - intros ch z v N L. rewrite (Mem.load_unchanged_on_1 _ g m ch pool z Ug (Vv _ _ _ _ L)); [ exact L | ].
      intros i Hi. split; [ intros E; exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hp ltac:(vm_compute; reflexivity) E) | ].
      intros (_ & H). apply (N i Hi). right. unfold OW.O_CMD, OW.O_STK in H. lia.
    - constructor.
      + exists gol. split; [ exact S4 | exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C) ].
      + exists (nth 6 rs []). split; [ exact (ObjLoop.rings_nth _ _ _ _ Hr 6%nat ltac:(unfold OW.NLIST; lia)) | ].
        intros j Ij Hj. pose proof (ObjRing.nth_in_concat rs 6%nat j Ij) as Ic.
        destruct (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) as (Bh & _). destruct (Bh j Ic) as (id & _ & (bi & _ & Lb)).
        exists (Vptr bi Ptrofs.zero). split; [ exact Lb | ]. intros s b Hs S E. injection E as ->. split.
        * destruct (OW.runs G pool g j OW.MARIOS) eqn:Rm; [ exfalso | reflexivity ].
          destruct (proj1 (proj2 (proj1 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C) j Ic)) OW.MARIOS (or_intror (or_intror eq_refl)) Rm) as (bM & Sm & Lm).
          assert (bM = b) as -> by congruence. assert (Es : s = OW.MARIOS) by (eapply Genv.genv_vars_inj; [ exact S | exact Sm ]).
          destruct Hs as [-> | ->]; vm_compute in Es; discriminate Es.
        * intros rs' R'. assert (rs' = rs) as -> by congruence. exact Ic.
      + intros s b [-> | ->] S; [ | exact (OW.bh3_rcs G g b (proj2 (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C)) S) ].
        destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C OW.HSTARS b 0%nat (Init_int32 (Int.repr 393216)) S) as (v & L & E); [ apply GsfrKeep.ex_in; vm_compute; reflexivity | vm_compute; reflexivity | ].
        cbn in E. subst v. exact L.
      + exact Lf.
      + exact Lt.
      + exact Lsc.
      + destruct Hphi as (_ & _ & _ & _ & _ & _ & Lv). pose proof (FfWorld.lvl_w_tabs _ _ Lv) as TB.
        destruct (SymbolicLinking.linkorder_resolves_symbol lp obj_behaviors.prog obj_behaviors._sRedCoinHitbox (Gvar obj_behaviors.v_sRedCoinHitbox) (linked12_LO_obj_behaviors lp H12) ltac:(vm_compute; reflexivity)) as (bh & Sb).
        assert (I : In (obj_behaviors._sRedCoinHitbox, gvar_init obj_behaviors.v_sRedCoinHitbox) TabDef.tini_tab)
          by (unfold TabDef.tini_tab; cbn [In]; tauto).
        destruct (Tabs.tini_in _ _ I) as (It & E). destruct (TB _ bh It Sb) as (LI & _). rewrite E in LI. clear I E It.
        cbn in LI. destruct LI as (L0 & L4 & L5 & L6 & L7 & _).
        exists bh. do 3 eexists. split; [ exact Sb | split; [ exact L0 | split; [ exact L4 | ] ] ].
        rewrite !Mem.load_int8_signed_unsigned, L5, L6, L7. split; [ reflexivity | split; reflexivity ].
  Qed.

  Lemma pool_pvr : forall m, BhvStep.cur go pool oc m -> NvTab.PVr lp m pool.
  Proof using Hgo.
    intros m Hc S (H & _ & _ & Cl). exact (Cl go Ptrofs.zero pool _ (H BS._gCurrentObject go ltac:(vm_compute; reflexivity) Hgo) Hc).
  Qed.

  Theorem red_init_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) [(OW.REDS, 7%nat, obj_behaviors._bhv_red_coin_init)].
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (Hred : v_s st0 = OW.REDS).
    { exact (proj1 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(do 3 right; left; reflexivity) HQ) Es). }
    destruct (RR.red_open lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X Hred st m Es HI) as (_ & Hc & g & HG & Hgr).
    assert (Sla : exists la, Genv.find_symbol G OLP._gObjectListArray = Some la).
    { destruct HG as (HP & _). destruct HP as (_ & _ & _ & _ & _ & How). destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & S2 & _). exists la. exact S2. }
    destruct Sla as (la & Sla).
    destruct (en_of Hred g m la HG Hgr Hc Sla) as (f & t0 & E & _).
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_red _ _ Hs Hff) in Hev.
    destruct (RC.red_init_run lp H12 Hsq pool go la k Hp Hgo Hk (ClearKeep.symne_b _ _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)) Sla f t0 (NPg g la) m t m1 vres E Hev)
      as ((Fr & NV) & Ty & Dn & (v & Nv & Lv) & Fl).
    refine (RedInit.hit_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt Hred
              RC.Hol _ _ _ st m m1 Es Hst HI HV _ _ _ Dn _ _ _).
    - unfold RC.Hol, RedRun.Pr, OW.OSZ. intros; lia.
    - unfold RC.Hol, RedRun.Pr, HitHole.SPW. intros a b i H1 H2 H3. lia.
    - unfold RC.Hol, RedRun.Pr. intros; lia.
    - refine (Mem.unchanged_on_implies _ _ _ _ (proj2 Fr) _). intros b z H V. split; [ exact V | ].
      intros [(-> & Hh) | R]; destruct H as [(Ep & H) | (Np & Nr)]; [ exact (H Hh) | exact (Np eq_refl) | | exact (Nr R) ].
      subst b. exact (RR.rg_ne lp _ _ Hp ltac:(vm_compute; reflexivity) R).
    - refine (BhvStep.nvB_mono _ _ _ _ _ NV). intros b ->. exact (pool_pvr m Hc).
    - rewrite (RC.e_ty _ _ _ _ _ _ _ _ (RC.e_f _ _ _ _ _ _ _ _ _ E)). exact Ty.
    - rewrite Lv. destruct Nv as [-> | (j & Hj & -> & _)]; [ left; reflexivity | right; exists j; exact (conj Hj eq_refl) ].
    - intros g' la' rs j HG' Hgr' Sl R Hj L. assert (la' = la) as -> by congruence.
      destruct (en_of Hred g' m la HG' Hgr' Hc Sla) as (f' & t' & E' & _).
      destruct (RC.red_init_run lp H12 Hsq pool go la k Hp Hgo Hk (ClearKeep.symne_b _ _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)) Sla f' t' (NPg g' la) m t m1 vres E' Hev)
        as (_ & _ & _ & (v' & Nv' & Lv') & _).
      rewrite L in Lv'. injection Lv' as <-. destruct Nv' as [E0 | (j' & Hj' & E0 & Nm & Lj)]; [ discriminate E0 | ].
      assert (j' = j) as -> by exact (eq_sym (OW.slot_v_inj pool j j' Hj Hj' E0)). split; [ exact Nm | intros _; exact (Lj rs R) ].
    - intros f1 L1 A1. rewrite (RC.e_fl _ _ _ _ _ _ _ _ (RC.e_f _ _ _ _ _ _ _ _ _ E)) in L1. injection L1 as <-.
      destruct Fl as [L | L]; eexists; (split; [ exact L | ]); [ exact A1 | ].
      rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f), A1. vm_compute. reflexivity.
  Qed.
End RED7.
