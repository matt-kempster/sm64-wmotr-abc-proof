(* ======================================================================= *)
(* PreKeep.v -- BhvStep.pre_keep, PROVED: the code of cur_obj_update       *)
(* before the script loop (COU_PRE) keeps the objects phase's invariant    *)
(* (GOAL 2 objects, 2026-12-25).                                           *)
(*                                                                         *)
(*   hole_pc   Pobjc across a change of ONE slot's bytes in a hole that    *)
(*             avoids what PhiW (SlotHole.RD) and obj_w (SlotHole.SPW)     *)
(*             read, whatever script the slot runs, no pointer stored.     *)
(*             Asked: the cannon's trajectory at that slot (KT).           *)
(*   walk      COU_PRE stores fields 53, 54 (distance / angle to Mario;    *)
(*             the two callees store nothing), and, when oAction <>        *)
(*             oPrevAction, 51 := 0, 50 := 0, 65 := oAction.               *)
(*   traj_reset  a trajectory state with a <> p is (2, 1); the reset gives *)
(*             (2, 2, 0), which traj_b admits.                             *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario
  area platform_displacement behavior_script math_util object_helpers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs Require MarioModel.MathGeomGated MarioModel.MathBodies MarioModel.MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require FpuFloor FloorList ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit ObjVmSwap ObjFamily ObjAlloc ObjCreate BhvKeep SpawnPc UnloadRows
  GsfrKeep SlotHole ObjInv ObjRows ObjLoop ObjPhase EnvSwap RenderAnim StepFree.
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
Module RA := RenderAnim.

(* ---------------------------------------------------------------------- *)
(* 1. The invariant across one slot's hole.                                *)
(* ---------------------------------------------------------------------- *)
Section HOLE.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Notation u := Ptrofs.unsigned.

  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  (* the hole: byte offsets within slot k0 *)
  Variable Hole : Z -> Prop.
  (* the blocks a stored pointer may name *)
  Variable PV : block -> Prop.
  Hypothesis HB : forall i, Hole i -> 0 <= i < OW.OSZ.
  Hypothesis HR : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ Hole i.
  Hypothesis HS : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ Hole i.

  Definition CH (g g1 : mem) : Prop :=
    Mem.unchanged_on (fun b o => ~ (b = pool /\ Hole (o - k0 * OW.OSZ))) g g1
    /\ BhvStep.nvB PV g g1 /\ Mem.nextblock g1 = Mem.nextblock g.

  Lemma ch_refl : forall g, CH g g.
  Proof using Type. intros g. split; [ apply Mem.unchanged_on_refl | split; [ apply BhvStep.nvB_refl | reflexivity ] ]. Qed.
  Lemma ch_trans : forall a b c, CH a b -> CH b c -> CH a c.
  Proof using Type.
    intros a b c (U1 & N1 & E1) (U2 & N2 & E2). split; [ exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) | split; [ | congruence ] ].
    apply (BhvStep.nvB_trans _ _ _ _ N1 N2). rewrite E1. apply Ple_refl.
  Qed.
  Lemma ch_store : forall ch g off v g1, Mem.store ch g pool (k0 * OW.OSZ + off) v = Some g1 ->
    (forall i, off <= i < off + size_chunk ch -> Hole i) -> BhvStep.cvok PV ch v -> CH g g1.
  Proof using Type.
    intros ch g off v g1 S Hh Hv.
    split; [ | split; [ exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S Hv) | exact (Mem.nextblock_store _ _ _ _ _ _ S) ] ].
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi Hn. apply Hn. split; [ reflexivity | ].
    apply Hh. lia.
  Qed.

  Section ONE.
  Variables g g1 : mem.
  Hypothesis HC : CH g g1.

  Lemma h_ld : forall ch b z, (b = pool -> forall i, z <= i < z + size_chunk ch -> ~ Hole (i - k0 * OW.OSZ)) ->
    Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using HC.
    intros ch b z Hz. destruct HC as (U & _ & NB). destruct (plt b (Mem.nextblock g)) as [V | V].
    - apply (Mem.load_unchanged_on_1 _ g g1 ch b z U V). intros i Hi (E & Hh). exact (Hz E i Hi Hh).
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 NB), (A g eq_refl). reflexivity.
  Qed.
  Lemma h_off : forall ch b z, b <> pool -> Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using HC. intros ch b z N. apply h_ld. intros E. contradiction. Qed.
  Lemma h_sym : forall id b, Genv.find_symbol G id = Some b -> id <> OLP._gObjectPool ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using HC Hpool.
    intros id b Hs N ch z. apply h_off. intros ->. apply N. eapply Genv.genv_vars_inj; eassumption.
  Qed.
  Lemma h_dyn : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using HC Hpool.
    intros b Hbd ch z. apply h_off. intros ->. pose proof (Genv.genv_symb_range _ _ Hpool) as R0. unfold Plt, Ple in R0, Hbd. lia.
  Qed.
  Lemma h_k : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SlotHole.SPW off (off + size_chunk ch)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof using HC HB HS.
    intros ch k off A B C. apply h_ld. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
    - destruct C as [C | C]; [ exact (C eq_refl) | ]. exact (HS _ _ (i - k0 * OW.OSZ) C ltac:(lia) Hh).
    - pose proof (HB _ Hh). unfold OW.OSZ in *. nia.
  Qed.

  (* FLG across a hole off oFlags *)
  Lemma h_flg : (forall i, 140 <= i < 144 \/ 176 <= i < 180 \/ 228 <= i < 232 -> ~ Hole i) -> forall k, OW.flg_at G pool g k -> OW.flg_at G pool g1 k.
  Proof using HC HB HS.
    intros N k. apply OW.flg_at_ext.
    - intros s _ R. unfold OW.runs, OW.ld32 in *. rewrite !CM.load_eq in *.
      rewrite (h_k Mint32 k OW.O_CMD) in R; [ exact R | unfold OW.O_CMD; lia | unfold OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia | ].
      right. unfold SlotHole.SPW, OW.O_CMD. cbn [size_chunk]. lia.
    - apply h_ld. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
      + apply (N (i - k0 * OW.OSZ)); [ unfold OW.O_OFLAGS in Hi; cbn [size_chunk] in Hi; lia | exact Hh ].
      + pose proof (HB _ Hh). unfold OW.O_OFLAGS, OW.OSZ in *. cbn [size_chunk] in Hi. nia.
    - intros s _ _. split; apply h_ld; intros _ i Hi Hh; cbn [size_chunk] in Hi; (destruct (Z.eq_dec k k0) as [-> | Nk];
        [ apply (N (i - k0 * OW.OSZ)); [ lia | exact Hh ] | pose proof (HB _ Hh); unfold OW.OSZ in *; nia ]).
  Qed.

  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis KT : OW.can_traj G pool g k0 -> OW.can_traj G pool g1 k0.
  (* FLG (2026-12-25): SPW does not name oFlags *)
  Hypothesis HFl : OW.flg_at G pool g k0 -> OW.flg_at G pool g1 k0.
  (* 2026-12-28 (P14): nor oTimer, read of a water splash *)
  Hypothesis HTm : OW.runs G pool g k0 OW.WSPL = true ->
    Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 g pool (k0 * OW.OSZ + OW.O_TIMER).
  (* bit 0 of the slot's activeFlags kept; the gfx height off the hole at
     Mario's slot *)
  Hypothesis KF : SlotHole.fb0 g1 pool (k0 * OW.OSZ) = SlotHole.fb0 g pool (k0 * OW.OSZ).
  Hypothesis HG : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
    Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k0) -> forall i, 36 <= i < 40 -> ~ Hole i.

  Lemma h_ow : OW.obj_w G bm g1.
  Proof using HB HC HP HR HS Hbm_sym Hpool Hring KT KF HFl HTm.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    refine (SlotHole.obj_w_hole g g1 G pool k0 h_k KT KF Hpool bm _ _ _ _ _ _ Hring HFl HTm How).
    - intros id b _ Hn Hs. apply (h_sym id b Hs). intros ->. vm_compute in Hn. discriminate Hn.
    - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g g1); [ | exact h_dyn | | exact Cls | exact Cso ].
      + intros id b Hin Hs. apply (h_sym id b Hs).
        intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
        destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
      + intros k j _ _ Hj.
        assert (Hj' : 35 <= j <= 37)
          by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
        rewrite <- Z.add_assoc. apply h_k; unfold SlotHole.SPW, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    - intros mv. apply (OW.cls_surf_ext G pool g g1 mv).
      + intros id b Hin Hs. apply (h_sym id b Hs).
        intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
        destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
      + intros P ? ? HPd _ _ ch z _. exact (h_dyn P HPd ch z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch z. apply (h_sym _ b Hs). intros E. vm_compute in E. discriminate E.
    - intros z _. apply (h_sym _ bm Hbm_sym). intros E. vm_compute in E. discriminate E.
    - intros s b Hin Hs. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). exact (h_sym s b Hs N2).
  Qed.

  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof using Type.
    intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Lemma slot_ptr_S : forall v co, OW.slot_ptr pool v -> v = Vptr pool co -> SlotHole.Slot co.
  Proof using Type.
    intros v co [-> | (j & Hj & ->)] E; [ discriminate E | ]. unfold OW.slot_v in E. injection E as <-.
    exists j. split; [ exact Hj | exact (Uj j Hj) ].
  Qed.

  Lemma h_rd : forall ch o z, SlotHole.Slot o -> SlotHole.RDn (z - u o) (z - u o + size_chunk ch) ->
    Mem.load ch g1 pool z = Mem.load ch g pool z.
  Proof using HB HC HR.
    intros ch o z (j & Hj & Eo) R. apply h_ld. intros _ i Hi Hh. rewrite Eo in R.
    destruct (Z.eq_dec j k0) as [-> | Nj]; [ exact (HR _ _ (i - k0 * OW.OSZ) R ltac:(lia) Hh) | ].
    pose proof (HB _ Hh) as B.
    assert (R' : 0 <= z - j * OW.OSZ /\ z - j * OW.OSZ + size_chunk ch <= OW.OSZ)
      by (unfold SlotHole.RDn, OW.OSZ in *; lia).
    unfold OW.OSZ in *. nia.
  Qed.

  (* the stored pointers: SafeB, and in every closed set holding the symbols *)
  Hypothesis PVs : forall b, PV b -> SafeB b.
  Hypothesis PVc : forall gp, closed_by gp g -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
    forall b, PV b -> gp b <> None.

  Lemma h_cl : forall gp, closed_by gp g -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) -> closed_by gp g1.
  Proof using HC PVc.
    intros gp Hcl Hsy. destruct HC as (_ & NV & NB).
    exact (ObjExit.nvB_closed PV gp g g1 Hcl NV NB (PVc gp Hcl Hsy)).
  Qed.

  Lemma h_phi : phiw lp bm g1.
  Proof using All.
    pose proof HP as (_ & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & _).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    assert (Hpl : pool <> la) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool S2) as E; vm_compute in E; discriminate E).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { apply (BhvKeep.ring_rng g pool la rs km Hpl Hr). apply in_concat. exists (nth 0%nat rs []). split; [ | exact Hkm ].
      destruct rs; [ destruct Hkm | left; reflexivity ]. }
    assert (Smo : SlotHole.Slot (Ptrofs.repr (km * OW.OSZ))) by (exists km; split; [ exact Rkm | exact (Uj km Rkm) ]).
    assert (Bpl : bm <> pool)
      by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool Hbm_sym) as E; vm_compute in E; discriminate E).
    pose proof HC as (_ & NV & NB).
    assert (LG : forall ch z, 36 <= z - u (Ptrofs.repr (km * OW.OSZ)) -> z - u (Ptrofs.repr (km * OW.OSZ)) + size_chunk ch <= 40 ->
              Mem.load ch g1 pool z = Mem.load ch g pool z).
    { intros ch z A B. rewrite (Uj km Rkm) in A, B. apply h_ld. intros _ i Hi Hh. pose proof (HB _ Hh) as B0.
      destruct (Z.eq_dec km k0) as [E | N].
      - subst km. exact (HG gmo S5 Lg (i - k0 * OW.OSZ) ltac:(lia) Hh).
      - unfold OW.OSZ in *. nia. }
    assert (HH : ffw_hh g1 pool (Ptrofs.repr (km * OW.OSZ))).
    { pose proof Hphi as (_ & _ & _ & (_ & EX & _) & _). destruct EX as (dw & FWF).
      pose proof (ff_Lo _ _ _ _ FWF) as Lo. pose proof (ff_HH _ _ _ _ FWF) as (h & Lh & Hh).
      assert (E : Mem.load Mint32 g bm FFW_OBJ = Some (Vptr pool (Ptrofs.repr (km * OW.OSZ)))) by exact Lb.
      rewrite E in Lo. injection Lo as Eb Eo. rewrite <- Eb, <- Eo in Lh.
      exists h. split; [ | exact Hh ]. rewrite <- Lh.
      first [ apply LG; unfold FFW_HH; cbn [size_chunk]; lia
            | apply (h_rd _ _ _ Smo); unfold SlotHole.RDn, FFW_HH; cbn [size_chunk]; lia ]. }
    refine (SlotHole.m_all lp bm g g1 pool (Ptrofs.repr (km * OW.OSZ)) Lb Bpl _ _ Smo _ LG h_rd _ _ _ HH Hphi).
    - rewrite NB. apply Ple_refl.
    - intros b o k p Hb Hp. exact (proj2 (proj1 NV b o k p Hb) Hp).
    - intros ch b z N. exact (h_off ch b z N).
    - intros i co Hi L. rewrite (Uj km Rkm) in L.
      destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg i Hi) as (v & Lv & Sv).
      apply (slot_ptr_S v co Sv).
      assert (E : Mem.load Mint32 g pool (km * OW.OSZ + COLL_OFF + 4 * i) = Some v) by exact Lv.
      rewrite E in L. injection L as ->. reflexivity.
    - intros uo L. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v & Lv & Sv).
      apply (slot_ptr_S v uo Sv). assert (E : Mem.load Mint32 g bm USED_OFF = Some v) by exact Lv.
      rewrite E in L. injection L as ->. reflexivity.
    - intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | exact (h_cl gp Hcl Hsy) ].
  Qed.

  Theorem hole_pc : Pobjc g1.
  Proof using All.
    pose proof h_ow as How1. pose proof h_phi as P1.
    pose proof HP as (Ok & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _)).
    rewrite Hpool in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof HC as (U & NV & NB).
    assert (W : SpawnPc.ws_ok1 [] = true) by reflexivity.
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rgb lp [] b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & _) _ (-> & Hh).
      pose proof (HB _ Hh) as B. unfold ObjCreate.KP in HK. unfold OW.OSZ in *.
      destruct HK as [HK | [HK | [HK | [HK | [HK | HK]]]]]; [ exact (HK eq_refl) | lia | lia | | | ].
      - refine (HS 4 20 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | unfold OW.OSZ; lia ].
      - refine (HS 96 108 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | unfold OW.OSZ; lia ].
      - refine (HS 0 2 (z - k0 * OW.OSZ) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | unfold OW.OSZ; lia ]. }
    assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { pose proof Ok as (_ & _ & HM).
      apply (BhvStep.closed_nvB SafeB SafeB g g1 (BhvStep.nvB_mono _ _ _ _ PVs NV) (fun b H => H)).
      - exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HM).
      - intros b ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HM Hb0 L). }
    assert (Av : forall a, In a OW.ANGV ->
              Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
    { intros a Ha.
      assert (Ha' : 35 <= a <= 37)
        by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
      apply h_k; unfold SlotHole.SPW, OW.OSZ; cbn [size_chunk]; lia. }
    pose proof P1 as (_ & _ & _ & _ & _ & _ & Hlvl1). pose proof (lvl_w_aud _ g1 Hlvl1) as Hau1.
    split; [ eapply SpawnPc.ok1; eassumption | split; [ exact P1 | split; [ eapply SpawnPc.ad1; eassumption | split ] ] ].
    - eapply SpawnPc.ps1; try eassumption. intros _. right. right. exact Av.
    - split; [ exact (phiw_surf_apart lp bm _ g1 P1) | exact How1 ].
  Qed.

  (* what the ghost fact reads *)
  Lemma h_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof using HB HC HS Hpool.
    intros la Hl. apply (SlotHole.rings_d g g1 pool k0 h_k). apply PK.ld32_eq.
    apply (h_sym _ la Hl). intros E. vm_compute in E. discriminate E.
  Qed.
  Lemma h_cmd : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD).
  Proof using HB HC HS.
    intros j. unfold OW.ld32. rewrite !CM.load_eq.
    apply h_k; unfold SlotHole.SPW, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
  Lemma h_tsa : OW.tsa G g1 = OW.tsa G g.
  Proof using HC Hpool.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
    rewrite (h_sym _ b Hs) by (intros E; vm_compute in E; discriminate E). reflexivity.
  Qed.
  Lemma h_sfr : RenderKeep.phiw lp bm g -> StepFree.sfr G g g1.
  Proof using HC Hpool.
    intros Hphi. apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
    exact (h_off Mint32 b z (StepFree.kb_ne G _ pool Hpool eq_refl b K)).
  Qed.
  Lemma h_vo : forall st, (List.length (v_k st) <= 8)%nat ->
    BhvStep.Vo lp pool (k0 * OW.OSZ) g st -> BhvStep.Vo lp pool (k0 * OW.OSZ) g1 st.
  Proof using HB HC HS.
    intros st Hd ((b & Hb & Hl) & Hsi & Hk).
    split; [ exists b; split; [ exact Hb | ] | split ].
    - rewrite h_k; [ exact Hl | .. ]; unfold SlotHole.SPW, OW.O_CMD, OW.OSZ; cbn [size_chunk]; lia.
    - rewrite h_k; [ exact Hsi | .. ]; unfold SlotHole.SPW, OW.O_SIDX, OW.OSZ; cbn [size_chunk]; lia.
    - intros n f Hn. pose proof (Hk n f Hn) as Hf.
      assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      rewrite <- !Z.add_assoc in Hf |- *.
      rewrite h_k; [ exact Hf | .. ]; unfold SlotHole.SPW, OW.O_STK, OW.OSZ; cbn [size_chunk]; lia.
  Qed.
  End ONE.
End HOLE.

(* ---------------------------------------------------------------------- *)
(* 2. The action reset and the cannon's trajectory.                        *)
(* ---------------------------------------------------------------------- *)
Lemma traj_reset : forall a p t d k, OW.traj_b a p t d k = true -> a <> p -> OW.traj_b a a 0 d k = true.
Proof.
  intros a p t d k H N. unfold OW.traj_b in H. apply andb_prop in H as [_ H].
  repeat (apply orb_prop in H as [H | H]).
  6: { apply andb_prop in H as [H Hk]. apply andb_prop in H as [H Hd]. apply andb_prop in H as [Ha _].
       apply Z.eqb_eq in Ha, Hk, Hd. subst. vm_compute. reflexivity. }
  all: exfalso; repeat (apply andb_prop in H as [H ?]); rewrite ?Z.eqb_eq in *; congruence.
Qed.

(* the (action, prevAction, timer) cells: the same, or reset *)
Definition TR (pool : block) (o : Z) (g g1 : mem) : Prop :=
  (forall off, In off [OW.O_ACTION; OW.O_PREVACT; OW.O_TIMER] ->
     Mem.load Mint32 g1 pool (o + off) = Mem.load Mint32 g pool (o + off))
  \/ (exists a p, a <> p /\ Mem.load Mint32 g pool (o + OW.O_ACTION) = Some (Vint a)
        /\ Mem.load Mint32 g pool (o + OW.O_PREVACT) = Some (Vint p) /\ OW.can_apt g1 pool o a a Int.zero).

Lemma traj_tr : forall ge pool g g1 k,
  (forall ch off, In off [O_POSX; O_POSY; O_POSZ; OW.O_HOMEX; OW.O_HOMEY; OW.O_HOMEZ] -> ch = Mint32 \/ ch = Mfloat32 ->
     Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off)) ->
  OW.ld32 g1 pool (k * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (k * OW.OSZ + OW.O_CMD) ->
  TR pool (k * OW.OSZ) g g1 -> OW.can_traj ge pool g k -> OW.can_traj ge pool g1 k.
Proof.
  intros ge pool g g1 k L C T H b o Hb Lc. rewrite C in Lc. specialize (H b o Hb Lc).
  assert (Pos : forall x y z, OW.can_pos g pool (k * OW.OSZ) x y z -> OW.can_pos g1 pool (k * OW.OSZ) x y z)
    by (intros x y z (A1 & A2 & A3); unfold OW.can_pos; rewrite !L by (cbn [In]; tauto); auto).
  assert (Hom : forall x y z, OW.can_home g pool (k * OW.OSZ) x y z -> OW.can_home g1 pool (k * OW.OSZ) x y z)
    by (intros x y z (A1 & A2 & A3); unfold OW.can_home; rewrite !L by (cbn [In]; tauto); auto).
  assert (Apt : forall a p t, OW.can_apt g pool (k * OW.OSZ) a p t ->
            OW.can_apt g1 pool (k * OW.OSZ) a p t \/ (a <> p /\ OW.can_apt g1 pool (k * OW.OSZ) a a Int.zero)).
  { intros a p t (A1 & A2 & A3). destruct T as [T | (a' & p' & N & B1 & B2 & B3)].
    - left. unfold OW.can_apt. rewrite !T by (cbn [In]; tauto). auto.
    - right. rewrite A1 in B1. injection B1 as <-. rewrite A2 in B2. injection B2 as <-. auto. }
  unfold OW.can_cl in *. destruct (OW.ccls (Ptrofs.unsigned o) =? 0).
  { destruct H as (x & y & z & H1 & H2 & H3). exists x, y, z. split; [ exact H1 | split; [ exact (Pos _ _ _ H2) | ] ].
    destruct (Apt _ _ _ H3) as [H4 | (N & _)]; [ exact H4 | exfalso; exact (N eq_refl) ]. }
  destruct (OW.ccls (Ptrofs.unsigned o) =? 1).
  { destruct H as (x & y & z & H1 & H2 & H3). exists x, y, z. split; [ exact H1 | split; [ exact (Pos _ _ _ H2) | ] ].
    destruct (Apt _ _ _ H3) as [H4 | (N & _)]; [ exact H4 | exfalso; exact (N eq_refl) ]. }
  destruct (OW.ccls (Ptrofs.unsigned o) =? 2); [ | exact H ].
  destruct H as (x & y & z & d & kk & a & p & t & H1 & H2 & H3 & H4 & H5).
  destruct (Apt _ _ _ H4) as [H6 | (N & H6)].
  - exists x, y, z, d, kk, a, p, t. auto 8.
  - exists x, y, z, d, kk, a, a, Int.zero. split; [ exact H1 | split; [ exact (Hom _ _ _ H2) | split; [ exact (Pos _ _ _ H3) | split; [ exact H6 | ] ] ] ].
    apply (traj_reset _ _ _ _ _ H5). intros E. apply N. rewrite <- (Int.repr_signed a), <- (Int.repr_signed p), E. reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. COU_PRE, its shape and its callees.                                  *)
(* ---------------------------------------------------------------------- *)
(* no store; calls only to named functions *)
Fixpoint mp_chk (l : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ => true
  | Scall _ (Evar f (Tfunction _ _ _)) _ => existsb (Pos.eqb f) l
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => mp_chk l a && mp_chk l b
  | _ => false
  end.

Section MP.
  Variable ge : genv.
  Variable l : list ident.
  Hypothesis Hl : forall f b fd m vargs t m' vres, In f l -> Genv.find_symbol ge f = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m fd vargs t m' vres -> m' = m.

  Lemma mp_walk : forall s le m t le' m' out,
    exec_stmt function_entry2 ge empty_env le m s t le' m' out -> mp_chk l s = true -> m' = m.
  Proof.
    intros s le m t le' m' out H. remember empty_env as e0 eqn:E0.
    induction H; intros Hc; cbn [mp_chk] in Hc; try discriminate Hc; try reflexivity; subst e;
      repeat match goal with Hx : _ && _ = true |- _ => apply andb_prop in Hx as [? ?] end.
    - destruct a; try discriminate Hc. destruct t0; try discriminate Hc.
      apply existsb_exists in Hc as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
        apply RA.ev_fun in Hv as (b0 & Hb0 & ->); [ | apply PTree.gempty | reflexivity ] end.
      eapply Hl; eassumption.
    - rewrite IHexec_stmt2, IHexec_stmt1 by auto. reflexivity.
    - rewrite IHexec_stmt by auto. reflexivity.
    - apply IHexec_stmt; [ reflexivity | destruct b; assumption ].
    - rewrite IHexec_stmt by auto. reflexivity.
    - rewrite IHexec_stmt2, IHexec_stmt1 by auto. reflexivity.
    - assert (E3 : m3 = m2) by (apply IHexec_stmt3; [ reflexivity | cbn [mp_chk]; apply andb_true_intro; split; assumption ]).
      rewrite E3, IHexec_stmt2, IHexec_stmt1 by auto. reflexivity.
  Qed.

  Lemma mp_fun : forall f, fn_vars f = [] -> mp_chk l (fn_body f) = true ->
    forall m vargs t m' vres, eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> m' = m.
  Proof.
    intros f Hv Hc m vargs t m' vres H. inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hv in Ha; inv Ha end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (mp_walk _ _ _ _ _ _ _ Hx Hc) as -> end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end. reflexivity.
  Qed.
End MP.

Lemma cast_s16 : forall v ty m r, sem_cast v ty tshort m = Some r -> exists i, r = Vint i.
Proof.
  intros v ty m r H. unfold sem_cast in H.
  assert (C : forall ty, match classify_cast ty tshort with
            | cast_case_i2i _ _ | cast_case_f2i _ _ | cast_case_s2i _ _ | cast_case_l2i _ _ | cast_case_default => True
            | _ => False end) by (intros [ | [] [] ? | [] ? | [] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ]; exact I).
  specialize (C ty). destruct (classify_cast ty tshort); try contradiction; destruct v; try discriminate H;
    repeat match type of H with match ?x with _ => _ end = _ => destruct x; try discriminate H end;
    injection H as <-; eexists; reflexivity.
Qed.
Lemma s16_ret : forall ge f, fn_return f = tshort -> forall m vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> exists i, vres = Vint i.
Proof.
  intros ge f Hr m vargs t m' vres H. inv H.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ => rewrite Hr in Ho; rename Ho into O end.
  destruct out as [ | | | [[v ty] |] ]; cbn in O; try contradiction; try discriminate O.
  destruct O as (_ & O). exact (cast_s16 _ _ _ _ O).
Qed.

Notation tOBJ := (Tstruct BS._Object noattr).
Notation pOBJ := (tptr tOBJ).
Notation CURe := (Evar BS._gCurrentObject pOBJ).
Definition RW (fid : ident) (ty : type) (p : ident) (k : Z) : expr :=
  Ederef (Ebinop Oadd
    (Efield (Efield (Ederef (Etempvar p pOBJ) tOBJ) BS._rawData (Tunion BS.__764 noattr)) fid (tarray ty 80))
    (Econst_int (Int.repr k) tint) (tptr ty)) ty.
Definition STO (fid : ident) (ty : type) (p : ident) (k : Z) (rhs : expr) : statement :=
  Ssequence (Sset p CURe) (Sassign (RW fid ty p k) rhs).
Definition RST : statement :=
  Ssequence (Ssequence (STO BS._asS32 tint BS._t'62 51 (Econst_int (Int.repr 0) tint))
                       (STO BS._asS32 tint BS._t'61 50 (Econst_int (Int.repr 0) tint)))
    (Ssequence (Sset BS._t'58 CURe) (Ssequence (Sset BS._t'59 CURe)
      (Ssequence (Sset BS._t'60 (RW BS._asS32 tint BS._t'59 49))
        (Sassign (RW BS._asS32 tint BS._t'58 65) (Etempvar BS._t'60 tint))))).
Definition ACT : statement :=
  Ssequence (Sset BS._t'54 CURe) (Ssequence (Sset BS._t'55 (RW BS._asS32 tint BS._t'54 49))
    (Ssequence (Sset BS._t'56 CURe) (Ssequence (Sset BS._t'57 (RW BS._asS32 tint BS._t'56 65))
      (Sifthenelse (Ebinop One (Etempvar BS._t'55 tint) (Etempvar BS._t'57 tint) tint) RST Sskip)))).

(* the shape: the pure parts named by projections, the stores spelled out *)
Definition is_dist (s : statement) : Prop :=
  exists c P B C, s = Sifthenelse c (Ssequence (Ssequence P (STO BS._asF32 tfloat BS._t'67 53 (Etempvar BS._t'1 tfloat))) B) C
    /\ mp_chk [BS._dist_between_objects] P = true /\ ObjLoop.plain P = true
    /\ mp_chk [] B = true /\ ObjLoop.plain B = true /\ mp_chk [] C = true.
Definition is_ang (s : statement) : Prop :=
  exists c A1 A2 al ty, s = Sifthenelse c (Ssequence (Ssequence A1 (Ssequence A2
       (Scall (Some BS._t'2) (Evar BS._obj_angle_to_object ty) al))) (STO BS._asS32 tint BS._t'63 54 (Etempvar BS._t'2 tshort))) Sskip
    /\ access_mode ty = By_reference
    /\ mp_chk [] A1 = true /\ ObjLoop.plain A1 = true /\ mp_chk [] A2 = true /\ ObjLoop.plain A2 = true.

Lemma pre_shape : exists S1 SD SA, ObjLoop.app_seq BhvStep.COU_PRE Sskip = Ssequence S1 (Ssequence SD (Ssequence SA (Ssequence ACT Sskip)))
  /\ mp_chk [] S1 = true /\ ObjLoop.plain S1 = true /\ is_dist SD /\ ObjLoop.plain SD = true /\ is_ang SA /\ ObjLoop.plain SA = true.
Proof.
  exists (nth 0 BhvStep.COU_PRE Sskip), (nth 1 BhvStep.COU_PRE Sskip), (nth 2 BhvStep.COU_PRE Sskip).
  split; [ vm_compute; reflexivity | split; [ vm_compute; reflexivity | split; [ vm_compute; reflexivity | ] ] ].
  split; [ | split; [ vm_compute; reflexivity | split; [ | vm_compute; reflexivity ] ] ].
  - vm_compute. do 4 eexists. split; [ reflexivity | repeat split ].
  - vm_compute. do 5 eexists. split; [ reflexivity | repeat split ].
Qed.
Lemma pre_nofv : EnvSwap.s_nofv BS._filler (ObjLoop.app_seq BhvStep.COU_PRE Sskip) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dm_dist : (prog_defmap OH.prog) ! BS._dist_between_objects = Some (Gfun (Internal OH.f_dist_between_objects)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ang : (prog_defmap OH.prog) ! BS._obj_angle_to_object = Some (Gfun (Internal OH.f_obj_angle_to_object)).
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 4. The walk.                                                            *)
(* ---------------------------------------------------------------------- *)
Module MU := SM64.Generated.math_util.
Lemma dm_a2s : (prog_defmap MU.prog) ! MU._atan2s = Some (Gfun (Internal MU.f_atan2s)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_a2l : (prog_defmap MU.prog) ! MU._atan2_lookup = Some (Gfun (Internal MU.f_atan2_lookup)).
Proof. vm_compute. reflexivity. Qed.

(* no pointer is stored *)
Notation NoP := (fun _ : block => False).
Definition PreHole (i : Z) : Prop := 336 <= i < 344 \/ 348 <= i < 356 \/ 396 <= i < 400.
Lemma ph_B : forall i, PreHole i -> 0 <= i < OW.OSZ. Proof. unfold PreHole, OW.OSZ. intros; lia. Qed.
Lemma ph_R : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ PreHole i.
Proof. unfold PreHole, SlotHole.RDn. intros; lia. Qed.
Lemma ph_S : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ PreHole i.
Proof. unfold PreHole, SlotHole.SPW. intros; lia. Qed.

Section WALK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Notation xs := (exec_stmt function_entry2 G empty_env).

  Lemma dist_mem : forall f b fd m vargs t m' vres, In f [BS._dist_between_objects] -> Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd vargs t m' vres -> m' = m.
  Proof.
    intros f b fd m vargs t m' vres [<- | []] Hs Hf Hev.
    rewrite (BhvStep.fun_oh lp H12 _ _ dm_dist b fd Hs Hf) in Hev.
    refine (mp_fun G [MU._sqrtf] _ OH.f_dist_between_objects eq_refl _ _ _ _ _ _ Hev); [ | vm_compute; reflexivity ].
    intros f' b' fd' m0 va t0 m1 vr [<- | []] Hs' Hf' Hev'.
    exact (MtxfBody.sqrtf_memid lp H12 Hsq b' fd' m0 va t0 m1 vr Hs' Hf' Hev').
  Qed.
  Lemma ang_mem : forall b fd m vargs t m' vres, Genv.find_symbol G BS._obj_angle_to_object = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd vargs t m' vres ->
    m' = m /\ exists i, vres = Vint i.
  Proof.
    intros b fd m vargs t m' vres Hs Hf Hev.
    rewrite (BhvStep.fun_oh lp H12 _ _ dm_ang b fd Hs Hf) in Hev.
    split; [ | exact (s16_ret G OH.f_obj_angle_to_object eq_refl _ _ _ _ _ Hev) ].
    refine (mp_fun G [MU._atan2s] _ OH.f_obj_angle_to_object eq_refl _ _ _ _ _ _ Hev); [ | vm_compute; reflexivity ].
    intros f' b' fd' m0 va t0 m1 vr [<- | []] Hs' Hf' Hev'.
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) dm_a2s b' fd' Hs' Hf') in Hev'.
    refine (mp_fun G [MU._atan2_lookup] _ MU.f_atan2s eq_refl _ _ _ _ _ _ Hev'); [ | vm_compute; reflexivity ].
    intros f2 b2 fd2 m2 va2 t2 m3 vr2 [<- | []] Hs2 Hf2 Hev2.
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) dm_a2l b2 fd2 Hs2 Hf2) in Hev2.
    refine (mp_fun G [] _ MU.f_atan2_lookup eq_refl _ _ _ _ _ _ Hev2); [ | vm_compute; reflexivity ].
    intros ? ? ? ? ? ? ? ? [].
  Qed.
  Lemma pure0 : forall s le m t le' m' out, xs le m s t le' m' out -> mp_chk [] s = true -> m' = m.
  Proof. intros s le m t le' m' out H C. refine (mp_walk G [] _ s _ _ _ _ _ _ H C). intros ? ? ? ? ? ? ? ? []. Qed.

  (* a sequence whose head ends normally *)
  Lemma sq : forall a b le m t le' m' out, xs le m (Ssequence a b) t le' m' out -> ObjLoop.plain a = true ->
    exists t1 le1 m1 t2, xs le m a t1 le1 m1 Out_normal /\ xs le1 m1 b t2 le' m' out.
  Proof.
    intros a b le m t le' m' out H P. apply RA.seq_inv in H as [H | (H & N)]; [ exact H | ].
    exfalso. exact (N (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ H P)).
  Qed.

  Variables (go pool : block) (k0 : Z) (bcc nb0 : block).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Notation cur := (BhvStep.cur go pool oc).
  Notation CURv := (Vptr pool (Ptrofs.repr oc)).
  Notation CHh := (CH pool k0 PreHole NoP).

  Lemma Hoc : 0 <= oc <= 145312. Proof using All. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.

  Local Ltac kill_r :=
    try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end);
    try (match goal with Ht : typeof _ = _ |- _ => cbn in Ht; discriminate Ht end);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end).

  Lemma lv_rw : forall fid ty p k le m b o bf, (fid, ty) = (BS._asS32, tint) \/ (fid, ty) = (BS._asF32, tfloat) ->
    0 <= k < 80 -> le ! p = Some CURv -> eval_lvalue G empty_env le m (RW fid ty p k) b o bf ->
    b = pool /\ Ptrofs.unsigned o = oc + (136 + 4 * k) /\ bf = Full.
  Proof using All.
    intros fid ty p k le m b o bf Hft Hk Hp HL. pose proof Hoc as Ho.
    assert (Hu : forall co, (genv_cenv G) ! BS.__764 = Some co -> union_field_offset G fid (co_members co) = OK (0, Full)).
    { destruct Hft as [E | E]; injection E as -> _; [ exact (BhvStep.ufo_s32 lp H12) | exact (BhvStep.ufo_f32 lp H12) ]. }
    unfold RW in HL. inv HL.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      apply RA.ev_binop in Hb; destruct Hb as (v1 & v2 & E1 & E2 & E3) end.
    apply RA.ev_const in E2. subst v2.
    inv E1. cbn [typeof] in E3.
    match goal with H0 : deref_loc _ _ _ _ _ _ |- _ => inv H0 end; kill_r.
    all: match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end; kill_r.
    all: match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : union_field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (Hu _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Efield _ _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; kill_r.
    all: match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn in Ht; injection Ht as <- <- end.
    all: match goal with Hf : field_offset _ _ (co_members ?co) = OK _, Hc : _ ! _ = Some ?co |- _ =>
           rewrite (BhvStep.fo_raw lp H12 _ Hc) in Hf; injection Hf; intros; subst end.
    all: match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    all: match goal with Hd2 : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ =>
           cbn [typeof] in Hd2; inv Hd2 end; kill_r.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    all: match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RA.ev_temp in Ht; rewrite Hp in Ht; injection Ht as <- <- end.
    all: destruct Hft as [E | E]; injection E as -> ->; cbn in E3; injection E3 as <- <-.
    all: split; [ reflexivity | split; [ | reflexivity ] ].
    all: unfold Ptrofs.of_ints; rewrite Int.signed_repr by (cbn; lia); rewrite BhvStep.raw_addr by lia; lia.
  Qed.

  Lemma st_rw : forall fid ty ch p k rhs le m t le' m' out,
    (fid, ty) = (BS._asS32, tint) /\ ch = Mint32 \/ (fid, ty) = (BS._asF32, tfloat) /\ ch = Mfloat32 ->
    0 <= k < 80 -> le ! p = Some CURv -> xs le m (Sassign (RW fid ty p k) rhs) t le' m' out ->
    exists v0 v, eval_expr G empty_env le m rhs v0 /\ sem_cast v0 (typeof rhs) ty m = Some v
      /\ Mem.store ch m pool (oc + (136 + 4 * k)) v = Some m' /\ le' = le /\ out = Out_normal.
  Proof using All.
    intros fid ty ch p k rhs le m t le' m' out Hf Hk Hp H.
    apply RA.assign_inv in H as (b & o & bf & v0 & v & HL & He & Hc & Ha & -> & ->).
    assert (Hf' : (fid, ty) = (BS._asS32, tint) \/ (fid, ty) = (BS._asF32, tfloat)) by tauto.
    destruct (lv_rw _ _ _ _ _ _ _ _ _ Hf' Hk Hp HL) as (-> & Eo & ->).
    exists v0, v. split; [ exact He | split; [ exact Hc | split; [ | auto ] ] ].
    rewrite <- Eo. refine (RA.store_by_value _ _ _ _ _ _ _ _ ch _ eq_refl Ha).
    unfold RW. cbn [typeof]. destruct Hf as [(E & ->) | (E & ->)]; injection E as _ ->; reflexivity.
  Qed.

  Lemma ld_rw : forall x p k le m t le' m' out, 0 <= k < 80 -> le ! p = Some CURv ->
    xs le m (Sset x (RW BS._asS32 tint p k)) t le' m' out ->
    exists v, Mem.load Mint32 m pool (oc + (136 + 4 * k)) = Some v /\ le' = PTree.set x v le /\ m' = m.
  Proof using All.
    intros x p k le m t le' m' out Hk Hp H. apply RA.set_inv in H as (v & He & -> & -> & _).
    exists v. split; [ | auto ]. unfold RW in He. inv He.
    match goal with HL : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (lv_rw BS._asS32 tint _ _ _ _ _ _ _ (or_introl eq_refl) Hk Hp HL) as (-> & Eo & ->) end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd end; kill_r.
    match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; injection Ha as <- end.
    rewrite <- Eo. assumption.
  Qed.

  (* ---- the ghost follows ---- *)
  Definition GRw (g m : mem) : Prop :=
    Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on (BhvStep.Pfr pool oc bcc) g m /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Definition WW (g m g1 m1 : mem) : Prop :=
    GRw g1 m1 /\ Mem.valid_block g1 pool /\ cur m1 /\ CHh g g1 /\ CHh m m1.
  Definition W0 (g m : mem) : Prop := GRw g m /\ Mem.valid_block g pool /\ cur m.

  Lemma ww0 : forall g m, W0 g m -> WW g m g m.
  Proof using All. intros g m (A & B & C). exact (conj A (conj B (conj C (conj (ch_refl _ _ _ _ g) (ch_refl _ _ _ _ m))))). Qed.
  Lemma ww_0 : forall g m g1 m1, WW g m g1 m1 -> W0 g1 m1.
  Proof using All. intros g m g1 m1 (A & B & C & _). exact (conj A (conj B C)). Qed.
  Lemma ww_t : forall g m g1 m1 g2 m2, WW g m g1 m1 -> WW g1 m1 g2 m2 -> WW g m g2 m2.
  Proof using All.
    intros g m g1 m1 g2 m2 (_ & _ & _ & C1 & D1) (A & B & C & C2 & D2).
    exact (conj A (conj B (conj C (conj (ch_trans _ _ _ _ _ _ _ C1 C2) (ch_trans _ _ _ _ _ _ _ D1 D2))))).
  Qed.

  Lemma ww_st : forall ch off v g m m1, W0 g m -> Mem.store ch m pool (oc + off) v = Some m1 ->
    (forall i, off <= i < off + size_chunk ch -> PreHole i) -> BhvStep.cvok (fun _ => False) ch v ->
    exists g1, Mem.store ch g pool (oc + off) v = Some g1 /\ WW g m g1 m1.
  Proof using All.
    intros ch off v g m m1 ((N & U & NV) & Hv & Hc) S Hh Hcv.
    destruct (ObjRows.gr_store _ _ g m ch pool _ v m1 U NV Hv S) as (g1 & Sg & U1 & NV1).
    exists g1. split; [ exact Sg | split; [ split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact N | exact (conj U1 NV1) ] | ] ].
    split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ Sg _ Hv) | ].
    split; [ unfold BhvStep.cur in *; rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hc | left; exact (fun E => Hpg (eq_sym E)) ] | ].
    split; [ exact (ch_store pool k0 PreHole NoP ch g off v g1 Sg Hh Hcv) | exact (ch_store pool k0 PreHole NoP ch m off v m1 S Hh Hcv) ].
  Qed.

  Lemma gr_ld : forall g m ch off, W0 g m -> off + size_chunk ch <= OW.O_CMD -> Mem.load ch m pool (oc + off) = Mem.load ch g pool (oc + off).
  Proof using All.
    intros g m ch off ((_ & U & _) & Hv & _) H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Hv).
    intros i Hi. unfold BhvStep.Pfr. split; [ exact (fun E => Hbp (eq_sym E)) | intros (_ & Hi'); lia ].
  Qed.

  Definition same (g g1 : mem) : Prop := forall off, In off [OW.O_ACTION; OW.O_PREVACT; OW.O_TIMER] ->
     Mem.load Mint32 g1 pool (oc + off) = Mem.load Mint32 g pool (oc + off).
  Lemma same_st : forall ch g off v g1, Mem.store ch g pool (oc + off) v = Some g1 -> 336 <= off -> off + size_chunk ch <= 340 \/ (348 <= off /\ off + size_chunk ch <= 396) ->
    same g g1.
  Proof using All.
    intros ch g off v g1 S A B z Hz. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
    unfold OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in Hz. cbn [In] in Hz. cbn [size_chunk].
    destruct Hz as [<- | [<- | [<- | []]]]; lia.
  Qed.

  (* a one-store statement *)
  Lemma w_sto : forall fid ty ch p k rhs le g m t le' m' out,
    (fid, ty) = (BS._asS32, tint) /\ ch = Mint32 \/ (fid, ty) = (BS._asF32, tfloat) /\ ch = Mfloat32 ->
    0 <= k < 80 -> (forall i, 136 + 4 * k <= i < 136 + 4 * k + 4 -> PreHole i) ->
    (ch = Mint32 -> forall v, eval_expr G empty_env (PTree.set p CURv le) m rhs v -> typeof rhs = tint \/ typeof rhs = tshort -> exists i, v = Vint i) ->
    (ch = Mint32 -> typeof rhs = tint \/ typeof rhs = tshort) ->
    W0 g m -> xs le m (STO fid ty p k rhs) t le' m' out ->
    exists g1 v v0, Mem.store ch g pool (oc + (136 + 4 * k)) v = Some g1 /\ Mem.store ch m pool (oc + (136 + 4 * k)) v = Some m'
      /\ eval_expr G empty_env (PTree.set p CURv le) m rhs v0 /\ sem_cast v0 (typeof rhs) ty m = Some v
      /\ WW g m g1 m' /\ le' = PTree.set p CURv le.
  Proof using All.
    intros fid ty ch p k rhs le g m t le' m' out Hf Hk Hh Hv Ht HW H.
    apply sq in H as (t1 & le1 & m1 & t2 & X1 & X2); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (-> & -> & _); [ | exact (proj2 (proj2 HW)) ].
    apply (st_rw fid ty ch) in X2 as (v0 & v & He & Hc & S & -> & _); [ | exact Hf | exact Hk | apply PTree.gss ].
    assert (Sz : size_chunk ch = 4) by (destruct Hf as [(_ & ->) | (_ & ->)]; reflexivity).
    destruct (ww_st ch _ v g m m' HW S) as (g1 & Sg & HW1).
    - rewrite Sz. exact Hh.
    - destruct Hf as [(E & ->) | (E & ->)]; [ | exact I ]. injection E as _ ->.
      destruct (Hv eq_refl v0 He (Ht eq_refl)) as (i & ->).
      destruct (Ht eq_refl) as [T | T]; rewrite T in Hc; cbn in Hc; injection Hc as <-; exact I.
    - exists g1, v, v0. auto 10.
  Qed.

  Ltac tne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.

  Lemma w_dist : forall s, is_dist s -> forall g le m t le' m' out, W0 g m -> xs le m s t le' m' out ->
    exists g1, WW g m g1 m' /\ same g g1.
  Proof using All.
    intros s (c & P & B & C & -> & P1 & P2 & B1 & B2 & C1) g le m t le' m' out HW H.
    apply RA.if_inv in H as (v & [|] & _ & _ & H).
    2: { rewrite (pure0 _ _ _ _ _ _ _ H C1). exists g. split; [ exact (ww0 _ _ HW) | intros z _; reflexivity ]. }
    apply sq in H as (t1 & le1 & m1 & t2 & X1 & X2); [ | cbn [ObjLoop.plain]; rewrite P2; reflexivity ].
    rewrite (pure0 _ _ _ _ _ _ _ X2 B1). clear X2.
    apply sq in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [ | exact P2 ].
    rewrite (mp_walk G _ dist_mem _ _ _ _ _ _ _ X3 P1) in X4.
    destruct (w_sto BS._asF32 tfloat Mfloat32 _ 53 _ _ g _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) ltac:(lia)
                ltac:(unfold PreHole; intros; lia) ltac:(discriminate) ltac:(discriminate) HW X4) as (g1 & v1 & v0 & Sg & _ & _ & _ & HW1 & _).
    exists g1. split; [ exact HW1 | ]. apply (same_st _ _ _ _ _ Sg); cbn [size_chunk]; lia.
  Qed.

  Lemma w_ang : forall s, is_ang s -> forall g le m t le' m' out, W0 g m -> xs le m s t le' m' out ->
    exists g1, WW g m g1 m' /\ same g g1.
  Proof using All.
    intros s (c & A1 & A2 & al & ty & -> & T & P1 & P2 & Q1 & Q2) g le m t le' m' out HW H.
    apply RA.if_inv in H as (v & [|] & _ & _ & H).
    2: { apply RA.skip_inv in H as (-> & _). exists g. split; [ exact (ww0 _ _ HW) | intros z _; reflexivity ]. }
    apply sq in H as (t1 & le1 & m1 & t2 & X1 & X2); [ | cbn [ObjLoop.plain]; rewrite P2, Q2; reflexivity ].
    apply sq in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [ | exact P2 ].
    rewrite (pure0 _ _ _ _ _ _ _ X3 P1) in X4.
    apply sq in X4 as (t5 & le5 & m5 & t6 & X5 & X6); [ | exact Q2 ].
    rewrite (pure0 _ _ _ _ _ _ _ X5 Q1) in X6.
    apply RA.call_inv in X6 as (tyargs & tyres & cconv & vf & vargs & fd & vres & _ & Hvf & _ & Hff & _ & Hev & -> & _).
    apply RA.ev_fun in Hvf as (b & Hb & ->); [ | apply PTree.gempty | exact T ].
    destruct (ang_mem _ _ _ _ _ _ _ Hb Hff Hev) as (-> & i & ->).
    eapply (w_sto BS._asS32 tint Mint32) in X2; cycle 1;
      [ left; split; reflexivity | lia | unfold PreHole; intros; lia
      | intros _ v2 He _; apply RA.ev_temp in He; cbn [set_opttemp] in He; rewrite PTree.gso in He by tne;
        rewrite PTree.gss in He; injection He as <-; eexists; reflexivity
      | intros _; right; reflexivity | exact HW | ].
    destruct X2 as (g1 & v1 & v0 & Sg & _ & _ & _ & HW1 & _).
    exists g1. split; [ exact HW1 | ]. apply (same_st _ _ _ _ _ Sg); cbn [size_chunk]; lia.
  Qed.

  Lemma one_int : forall v1 v2 m v, sem_binary_operation G One v1 tint v2 tint m = Some v -> bool_val v tint m = Some true ->
    exists a p, v1 = Vint a /\ v2 = Vint p /\ a <> p.
  Proof using All.
    intros v1 v2 m v H B. unfold sem_binary_operation, sem_cmp in H.
    change (classify_cmp tint tint) with cmp_default in H. cbv iota beta in H.
    unfold sem_binarith in H. change (classify_binarith tint tint) with (bin_case_i Signed) in H. cbn [binarith_type] in H.
    destruct v1; cbn in H; try discriminate H; destruct v2; cbn in H; try discriminate H.
    exists i, i0. split; [ reflexivity | split; [ reflexivity | ] ]. intros ->.
    injection H as <-. rewrite Int.eq_true in B. cbn in B. discriminate B.
  Qed.

  Lemma w_act : forall g le m t le' m' out, W0 g m -> xs le m ACT t le' m' out ->
    exists g1, WW g m g1 m' /\ TR pool oc g g1.
  Proof using All.
    intros g le m t le' m' out HW H. unfold ACT in H. pose proof (proj2 (proj2 HW)) as Hc.
    apply sq in H as (t1 & le1 & m1 & t2 & X1 & H); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (-> & -> & _); [ | exact Hc ].
    apply sq in H as (t3 & le3 & m3 & t4 & X1 & H); [ | reflexivity ].
    apply ld_rw in X1 as (va & La & -> & ->); [ | lia | apply PTree.gss ].
    apply sq in H as (t5 & le5 & m5 & t6 & X1 & H); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (-> & -> & _); [ | exact Hc ].
    apply sq in H as (t7 & le7 & m7 & t8 & X1 & H); [ | reflexivity ].
    apply ld_rw in X1 as (vp & Lp & -> & ->); [ | lia | apply PTree.gss ].
    apply RA.if_inv in H as (v & [|] & Hv & Bv & H).
    2: { apply RA.skip_inv in H as (-> & _). exists g. split; [ exact (ww0 _ _ HW) | left; intros z _; reflexivity ]. }
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    apply RA.ev_temp in E1. rewrite !PTree.gso, PTree.gss in E1 by tne. injection E1 as <-.
    apply RA.ev_temp in E2. rewrite PTree.gss in E2. injection E2 as <-.
    destruct (one_int _ _ _ _ E3 Bv) as (a & p & -> & -> & Nap). clear E3 Bv.
    match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ => generalize dependent L end. intros le0 H.
    unfold RST in H.
    apply sq in H as (s1 & e1 & n1 & s2 & Y1 & H); [ | reflexivity ].
    apply sq in Y1 as (s3 & e3 & n3 & s4 & Y1 & Y2); [ | reflexivity ].
    eapply (w_sto BS._asS32 tint Mint32) in Y1; cycle 1;
      [ left; split; reflexivity | lia | unfold PreHole; intros; lia
      | intros _ vz He _; apply RA.ev_const in He; eexists; exact He
      | intros _; left; reflexivity | exact HW | ].
    destruct Y1 as (g1 & v1 & w1 & Sg1 & Sm1 & He1 & Hc1 & HW1 & _).
    apply RA.ev_const in He1. subst w1. cbn in Hc1. injection Hc1 as <-.
    eapply (w_sto BS._asS32 tint Mint32) in Y2; cycle 1;
      [ left; split; reflexivity | lia | unfold PreHole; intros; lia
      | intros _ vz He _; apply RA.ev_const in He; eexists; exact He
      | intros _; left; reflexivity | exact (ww_0 _ _ _ _ HW1) | ].
    destruct Y2 as (g2 & v2 & w2 & Sg2 & Sm2 & He2 & Hc2 & HW2 & _).
    pose proof (ww_0 _ _ _ _ HW2) as HW20. pose proof (proj2 (proj2 HW20)) as Hc'.
    apply sq in H as (r1 & f1 & q1 & r2 & Z1 & H); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in Z1 as (-> & -> & _); [ | exact Hc' ].
    apply sq in H as (r3 & f3 & q3 & r4 & Z1 & H); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in Z1 as (-> & -> & _); [ | exact Hc' ].
    apply sq in H as (r5 & f5 & q5 & r6 & Z1 & H); [ | reflexivity ].
    apply ld_rw in Z1 as (va' & La' & -> & ->); [ | lia | apply PTree.gss ].
    assert (Ea : va' = Vint a).
    { rewrite (Mem.load_store_other _ _ _ _ _ _ Sm2), (Mem.load_store_other _ _ _ _ _ _ Sm1), La in La'
        by (right; cbn [size_chunk]; lia). injection La' as <-. reflexivity. }
    subst va'.
    apply (st_rw BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | lia | rewrite !PTree.gso, PTree.gss by tne; reflexivity ].
    apply RA.ev_temp in He. rewrite PTree.gss in He. injection He as <-. cbn in Hcw. injection Hcw as <-.
    destruct (ww_st Mint32 _ _ g2 _ m' HW20 S ltac:(unfold PreHole; cbn [size_chunk]; intros; lia) I) as (g3 & Sg3 & HW3).
    exists g3. split; [ exact (ww_t _ _ _ _ _ _ (ww_t _ _ _ _ _ _ HW1 HW2) HW3) | ].
    rewrite (gr_ld g _ Mint32 _ HW) in La by (unfold OW.O_CMD; cbn [size_chunk]; lia).
    rewrite (gr_ld g _ Mint32 _ HW) in Lp by (unfold OW.O_CMD; cbn [size_chunk]; lia).
    right. exists a, p. split; [ exact Nap | split; [ exact La | split; [ exact Lp | ] ] ].
    change (oc + OW.O_ACTION) with (oc + (136 + 4 * 49)) in *.
    assert (Z3 : forall z v, z + 4 <= oc + 396 -> Mem.load Mint32 g2 pool z = Some v -> Mem.load Mint32 g3 pool z = Some v).
    { intros z v0 Hz L. rewrite (Mem.load_store_other _ _ _ _ _ _ Sg3); [ exact L | right; cbn [size_chunk]; lia ]. }
    split; [ | split ].
    - unfold OW.O_ACTION, RAW_OFF. apply Z3; [ lia | ].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Sg2), (Mem.load_store_other _ _ _ _ _ _ Sg1) by (right; cbn [size_chunk]; lia). exact La.
    - exact (Mem.load_store_same _ _ _ _ _ _ Sg3).
    - unfold OW.O_TIMER, RAW_OFF. apply Z3; [ lia | ].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Sg2) by (right; cbn [size_chunk]; lia).
      exact (Mem.load_store_same _ _ _ _ _ _ Sg1).
  Qed.

  Theorem pre_walk : forall g le m t le' m' out, W0 g m ->
    xs le m (ObjLoop.app_seq BhvStep.COU_PRE Sskip) t le' m' out ->
    exists g1, WW g m g1 m' /\ TR pool oc g g1.
  Proof using All.
    intros g le m t le' m' out HW H.
    destruct pre_shape as (S1 & SD & SA & Esh & P1 & P2 & D1 & D2 & A1 & A2). rewrite Esh in H.
    apply sq in H as (t1 & le1 & m1 & t2 & X1 & H); [ | exact P2 ]. rewrite (pure0 _ _ _ _ _ _ _ X1 P1) in H.
    apply sq in H as (t3 & le3 & m3 & t4 & X3 & H); [ | exact D2 ].
    destruct (w_dist _ D1 g _ _ _ _ _ _ HW X3) as (g1 & W1 & E1).
    apply sq in H as (t5 & le5 & m5 & t6 & X5 & H); [ | exact A2 ].
    destruct (w_ang _ A1 g1 _ _ _ _ _ _ (ww_0 _ _ _ _ W1) X5) as (g2 & W2 & E2).
    apply sq in H as (t7 & le7 & m7 & t8 & X7 & H); [ | reflexivity ].
    destruct (w_act g2 _ _ _ _ _ _ (ww_0 _ _ _ _ W2) X7) as (g3 & W3 & E3).
    apply RA.skip_inv in H as (-> & _).
    exists g3. split; [ exact (ww_t _ _ _ _ _ _ (ww_t _ _ _ _ _ _ W1 W2) W3) | ].
    destruct E3 as [E3 | (a & p & N & L1 & L2 & L3)].
    - left. intros z Hz. rewrite (E3 z Hz), (E2 z Hz). exact (E1 z Hz).
    - right. exists a, p. split; [ exact N | ]. rewrite <- L1, <- L2.
      split; [ | split; [ | exact L3 ] ]; symmetry; (rewrite E2 by (cbn [In]; tauto); apply E1; cbn [In]; tauto).
  Qed.
End WALK.

(* ---------------------------------------------------------------------- *)
(* 5. pre_keep.                                                            *)
(* ---------------------------------------------------------------------- *)
Section PRE.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (go pool bcc : block) (k0 : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : In st0 vm_tab.
  Hypothesis Hnsk : ~ In (v_s st0) OW.sink_ids.
  (* the ghost fact puts the slot in a ring and carries across the hole *)
  Hypothesis Xr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Xs : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.

  Theorem pre_keep_pf : BhvStep.pre_keep lp pool (k0 * OW.OSZ)
    (ObjInv.INVk lp bm bc oc0 SafeB go pool (k0 * OW.OSZ) bcc st0 nb0 X)
    (ObjInv.INVe lp bm bc oc0 SafeB go pool (k0 * OW.OSZ) bcc st0 nb0 X).
  Proof using All.
    intros b le m t le' m' out st HE HV Hst H.
    pose proof (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ H (BhvStep.cou_ag b) pre_nofv) as H1. clear H.
    pose proof HE as (Est & H14 & Hn & Hc & g & (HP & HVg & HX) & Hgr).
    assert (Hv : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc oc0 SafeB g _ _ HP Hpool).
    destruct (pre_walk lp H12 Hsq go pool k0 bcc nb0 Hgo Hk0 Hpg Hbp g _ _ _ _ _ _ (conj Hgr (conj Hv Hc)) H1)
      as (g1 & (Hgr1 & _ & Hc1 & CHg & CHm) & HT).
    split; [ | exact (h_vo lp pool k0 PreHole NoP ph_B ph_S m m' CHm st (PK.vm_depth st Hst) HV) ].
    assert (KT : OW.can_traj G pool g k0 -> OW.can_traj G pool g1 k0).
    { apply (traj_tr G pool g g1 k0); [ | exact (h_cmd pool k0 PreHole NoP ph_B ph_S g g1 CHg k0) | exact HT ].
      intros ch off Hin Hch. assert (Sz : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
      unfold O_POSX, O_POSY, O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in Hin. cbn [In] in Hin.
      apply (h_k pool k0 PreHole NoP ph_B ph_S g g1 CHg); rewrite ?Sz; unfold SlotHole.SPW, OW.OSZ;
        destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; lia. }
    assert (KF0 : SlotHole.fb0 g1 pool (k0 * OW.OSZ) = SlotHole.fb0 g pool (k0 * OW.OSZ)).
    { unfold SlotHole.fb0. rewrite (h_ld pool k0 PreHole NoP g g1 CHg); [ reflexivity | ].
      intros _ i Hi. unfold PreHole, OW.O_FLAGS in *. cbn [size_chunk] in Hi. lia. }
    assert (HF0 : OW.flg_at G pool g k0 -> OW.flg_at G pool g1 k0).
    { apply (h_flg lp pool k0 PreHole NoP ph_B ph_S g g1 CHg). unfold PreHole; intros; lia. }
    assert (HTm0 : OW.runs G pool g k0 OW.WSPL = true ->
      Mem.load Mint32 g1 pool (k0 * OW.OSZ + OW.O_TIMER) = Mem.load Mint32 g pool (k0 * OW.OSZ + OW.O_TIMER)).
    { intros R. exfalso. apply Hnsk. destruct HVg as ((b0 & Hb0 & L0) & _). unfold OW.runs, OW.ld32 in R.
      rewrite CM.load_eq, L0 in R. unfold OW.sym_is in R. destruct (Genv.find_symbol G OW.WSPL) as [b1 |] eqn:E1; [ | discriminate R ].
      apply Pos.eqb_eq in R. subst b1. rewrite (Genv.genv_vars_inj _ _ _ Hb0 E1). exact OW.wspl_sink. }
    assert (HG0 : forall gmo, Genv.find_symbol G OLP._gMarioObject = Some gmo ->
      Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k0) -> forall i, 36 <= i < 40 -> ~ PreHole i)
      by (intros ? _ _ i Hi; unfold PreHole; lia).
    assert (HP1 : Pobjc g1) by exact (hole_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym pool k0 Hpool Hk0 PreHole NoP ph_B ph_R ph_S
      g g1 CHg HP (fun la rs => Xr g la rs HX) KT HF0 HTm0 KF0 HG0
      (fun b F => False_ind _ F) (fun _ _ _ b F => False_ind _ F)).
    apply ObjInv.inve_inv. split; [ exact Est | split; [ exact H14 | split; [ | split; [ exact Hc1 | ] ] ] ].
    - rewrite (proj2 (proj2 CHm)). exact Hn.
    - exists g1. split; [ | exact Hgr1 ].
      split; [ exact HP1 | split; [ exact (h_vo lp pool k0 PreHole NoP ph_B ph_S g g1 CHg st0 (PK.vm_depth st0 Hst0) HVg) | ] ].
      refine (Xs g g1 HP HP1 _ (h_cmd pool k0 PreHole NoP ph_B ph_S g g1 CHg) _ _ HX).
      + exact (h_rings lp pool k0 Hpool PreHole NoP ph_B ph_S g g1 CHg).
      + exact (h_tsa lp pool k0 Hpool PreHole NoP g g1 CHg).
      + exact (h_sfr lp bm pool k0 Hpool PreHole NoP g g1 CHg (proj1 (proj2 HP))).
  Qed.
End PRE.
