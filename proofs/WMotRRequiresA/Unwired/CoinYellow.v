(* CoinYellow.v -- bhvYellowCoin@3 (bhv_yellow_coin_init): native_res_on *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows StepFree GsfrKeep NativeSweep TurnTab FfWorld Tabs TabDef LidReal SpawnNv.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs.WMotRRequiresA.Unwired Require StarKeep FreeHole CoinInit.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module BA := SM64.Generated.behavior_actions.
Module SK := StarKeep.
Module FR := FreeHole.
Module CI := CoinInit.
Lemma dm_yel : (prog_defmap BA.prog) ! BA._bhv_yellow_coin_init = Some (Gfun (Internal BA.f_bhv_yellow_coin_init)).
Proof. vm_compute. reflexivity. Qed.
Lemma yc_live : v_i {| v_s := FR.YC; v_i := 3%nat; v_k := [] |} = 3%nat. Proof. reflexivity. Qed.

Lemma ty16 : FR.ty_new (Int.repr 16).
Proof.
  change (Int.repr 16) with (Int.repr INTERACT_COIN). split; [ vm_compute; tauto | ]. split; [ | split ]; vm_compute; discriminate.
Qed.
Section COIN.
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

  Lemma npg : go <> pool. Proof using Hgo Hp. exact (not_eq_sym (SK.Npg lp go pool Hgo Hp)). Qed.
  Lemma gr_glob : forall g m, GR g m -> forall id b ch z v, Genv.find_symbol G id = Some b -> Pos.eqb id OLP._gObjectPool = false ->
    Pos.eqb id BS._gCurBhvCommand = false -> Mem.load ch g b z = Some v -> Mem.load ch m b z = Some v.
  Proof using Hp Hbcc.
    intros g m (_ & Ug & _) id b ch z v S N2 N3 L. apply Pos.eqb_neq in N2, N3.
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ].
    intros i _. split; [ exact (Genv.global_addresses_distinct G N3 S Hbcc) | intros (E & _); exact (Genv.global_addresses_distinct G N2 S Hp E) ].
  Qed.
  (* what the ghost says of the coin and its hitbox table, at the memory itself *)
  Lemma coin_cells : FR.free_s (v_s st0) = true -> forall g m, GPo g -> GR g m ->
    Mem.valid_block g pool /\ (exists t, Mem.load Mint32 m pool (oc + 304) = Some (Vint t))
    /\ exists bh d0 h0 l0, Genv.find_symbol G BA._sYellowCoinHitbox = Some bh /\ Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 16))
         /\ Mem.load Mint8signed m bh 5 = Some (Vint d0) /\ Mem.load Mint8signed m bh 6 = Some (Vint h0) /\ Mem.load Mint8signed m bh 7 = Some (Vint l0).
  Proof using All.
    intros Fs g m (HP & HVg & HX) Hgr.
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
    split; [ exact Vp | split ].
    - pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
      rewrite Hp in S1. injection S1 as <-.
      pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (proj1 (HXr g la rs HX S2 Hr)) as Hin.
      destruct (FR.s_rx lp pool k st0 (v_s st0) eq_refl Fs g HVg) as (_ & R2 & _).
      assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k)).
      { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
        pose proof (R2 OW.MARIOS (FR.mpc_bad _ (or_introl eq_refl))) as R.
        unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
        rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
      destruct (Kd0 k Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t & Lt & _). exists t.
      rewrite (FR.gr_ld lp pool bcc k Hp Hbcc nb0 g m Mint32 304 Hgr Vp); [ exact Lt | left; vm_compute; discriminate ].
    - destruct HP as (_ & Hphi & _). destruct Hphi as (_ & _ & _ & _ & _ & _ & Lv). pose proof (FfWorld.lvl_w_tabs _ _ Lv) as TB.
      destruct (SymbolicLinking.linkorder_resolves_symbol lp BA.prog BA._sYellowCoinHitbox (Gvar BA.v_sYellowCoinHitbox) (linked12_LO_beh lp H12) ltac:(vm_compute; reflexivity)) as (bh & Sb).
      assert (I : In (BA._sYellowCoinHitbox, gvar_init BA.v_sYellowCoinHitbox) TabDef.tini_tab) by (unfold TabDef.tini_tab; cbn [In]; tauto).
      destruct (Tabs.tini_in _ _ I) as (It & E). destruct (TB _ bh It Sb) as (LI & _). rewrite E in LI. clear I E It.
      cbn in LI. destruct LI as (L0 & L4 & L5 & L6 & L7 & _).
      pose proof (fun ch z v => gr_glob g m Hgr _ bh ch z v Sb ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as K.
      exists bh. do 3 eexists. split; [ exact Sb | split; [ exact (K _ _ _ L0) | ] ].
      rewrite !Mem.load_int8_signed_unsigned, (K _ _ _ L5), (K _ _ _ L6), (K _ _ _ L7). split; [ reflexivity | split; reflexivity ].
  Qed.

  Definition yel_sites : list NativeSweep.site := [(FR.YC, 3%nat, BA._bhv_yellow_coin_init)].
  Theorem yellow_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) yel_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (Pl : SK.plain (v_s st) = true) by (rewrite Es; vm_compute; reflexivity).
    assert (Fs : FR.free_s (v_s st0) = true) by (apply (FR.free_fam _ _ HQ); rewrite Es; vm_compute; reflexivity).
    assert (Gn : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false) by (rewrite Es; vm_compute; reflexivity).
    destruct (SK.s_open_p lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st m Pl HI) as (_ & Hc & g & HG & Hgr).
    destruct (coin_cells Fs g m HG Hgr) as (_ & (ty0 & Lt) & bh & d0 & h0 & l0 & Sb & Lb).
    destruct (NativeVals.inv_lc lp bm bc0 oc0 SafeB HSafeB_scr HSafeB_gsv go pool oc bcc st0 nb0 X Hgo Hp Hbcc m st HI Gn) as (LCS & HRC).
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_yel _ _ Hs Hff) in Hev.
    pose proof HV as (_ & Hsi & _).
    destruct (CI.yellow_run lp H12 Hsq pool go k Hp Hgo Hk npg m Hc (BhvStep.valid_of_load _ _ _ _ _ Hsi) HRC bh Sb d0 h0 l0 ty0 Lb Lt t m1 vres Hev) as [Ka Nv Ty Bh].
    refine (FR.free_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv ObjFrame.allow_n FR.aw_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt
              (v_s st0) eq_refl Fs st m m1 Pl Hst HI HV Ka _ _ Bh).
    - apply (NvTab.nvB_all lp m m1 SafeB LCS). intros S HS. exact (SpawnNv.NI_nvB _ _ _ (Nv S HS)).
    - destruct Ty as [E | E]; [ left; exact (eq_trans E (eq_sym Lt)) | right; exists (Int.repr 16); split; [ exact E | exact ty16 ] ].
  Qed.
End COIN.
Lemma yel_open : forallb (fun x => existsb (NativeSweep.site_eqb x) TurnTab.row_sites) yel_sites = true.
Proof. vm_compute. reflexivity. Qed.
