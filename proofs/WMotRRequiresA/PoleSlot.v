(* PoleSlot.v -- bhvPoleGrabbing@5 (bhv_pole_init): native_res_on.  The pole's slot gets its interact type and hitbox in one step of the
   ghost: what the pin on its position and parameters says makes the new height that of a level pole (SlotHole's pole case) *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area platform_displacement behavior_script behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel FloorList ObjWorld PollKeep PlatformKeep ClearKeep BhvStep ObjExit ObjAlloc ObjCreate BhvKeep SpawnPc
  UnloadRows GsfrKeep SlotHole ObjFamily ObjInv ObjRows StepFree PreKeep PostKeep NativeSweep LidReal PoleNat.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module BA := SM64.Generated.behavior_actions.
Module SH := SlotHole.

Definition Hl (i : Z) : Prop := 304 <= i < 308 \/ 504 <= i < 512.
Lemma hl_b : forall i, Hl i -> 0 <= i < OW.OSZ. Proof. unfold Hl, OW.OSZ. lia. Qed.
Definition ten (p : int) : val := f32z (Z.land (Z.shiftr (Int.unsigned p) 16) 255 * 10).
Lemma low_base : forall y, y = f32z (-2739) -> forall b, In b [3564; 3359; 3154; 4048; 3636] -> y <> f32z b.
Proof.
  intros y -> b I E. unfold f32z in E. injection E as E. apply (f_equal (Float32.cmp Ceq (Float32.of_int (Int.repr (-2739))))) in E.
  cbn [In] in I. repeat (destruct I as [<- | I]; [ vm_compute in E; discriminate E | ]). destruct I.
Qed.

Section POLE.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Notation u := Ptrofs.unsigned.
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Notation CH := (PreKeep.CH pool k0 Hl (fun _ => False)).

  Section ONE.
  Variables g g1 : mem.
  Hypothesis HC : CH g g1.
  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis HR : OW.runs G pool g k0 OW.POLES = true.
  Hypothesis HTy : Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Mem.load Mint32 g pool (k0 * OW.OSZ + O_INTERACT_TYPE)
    \/ Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint (Int.repr INTERACT_POLE)).
  Hypothesis HHt : forall p, Mem.load Mint32 g pool (k0 * OW.OSZ + OW.O_BPARAMS) = Some (Vint p) ->
    Mem.load Mfloat32 g1 pool (k0 * OW.OSZ + HITBOX_H_OFF) = Some (ten p).

  Let Ls := PreKeep.h_sym lp pool k0 Hpool Hl _ g g1 HC.
  Let Ld := PreKeep.h_dyn lp pool k0 Hpool Hl _ g g1 HC.
  Let Lo := PreKeep.h_off pool k0 Hl _ g g1 HC.
  Lemma Uj : forall j, 0 <= j < OW.NSLOT -> u (Ptrofs.repr (j * OW.OSZ)) = j * OW.OSZ.
  Proof using Type. intros j Hj. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
  Lemma l_other : forall ch j off, j <> k0 -> 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    Mem.load ch g1 pool (j * OW.OSZ + off) = Mem.load ch g pool (j * OW.OSZ + off).
  Proof using HC.
    intros ch j off N A B. apply (PreKeep.h_ld pool k0 Hl _ g g1 HC). intros _ i Hi H. pose proof (hl_b _ H). unfold OW.OSZ in *. nia.
  Qed.
  Lemma l_own : forall ch off, off + size_chunk ch <= 304 \/ (308 <= off /\ off + size_chunk ch <= 504) \/ 512 <= off ->
    Mem.load ch g1 pool (k0 * OW.OSZ + off) = Mem.load ch g pool (k0 * OW.OSZ + off).
  Proof using HC. intros ch off D. apply (PreKeep.h_ld pool k0 Hl _ g g1 HC). intros _ i Hi H. unfold Hl in H. lia. Qed.
  Lemma l_spw : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SH.SPW0 off (off + size_chunk ch)) ->
    Mem.load ch g1 pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off).
  Proof using HC.
    intros ch k off A B C. destruct (Z.eq_dec k k0) as [-> | N]; [ | exact (l_other ch k off N A B) ].
    destruct C as [C | C]; [ destruct (C eq_refl) | ]. apply l_own. unfold SH.SPW0 in C. lia.
  Qed.
  Lemma nr : forall id, Pos.eqb id OW.POLES = false -> OW.runs G pool g k0 id = true -> False.
  Proof using HR. intros id N R. rewrite (SH.one_run g G pool k0 id OW.POLES R HR), Pos.eqb_refl in N. discriminate N. Qed.

  Lemma p_ow : OW.obj_w G bm g1.
  Proof using HC HP Hpool Hring HR HTy HHt Hbm_sym.
    pose proof HP as (_ & _ & _ & _ & _ & How).
    refine (SH.obj_w_holeP g g1 G pool k0 l_spw (or_intror (conj HR (conj HTy HHt))) _ _ Hpool bm _ _ _ _ _ _ Hring _ _ How).
    - intros _ b o Hs L. exfalso.
      assert (R : OW.runs G pool g1 k0 OW.CANS = true) by (unfold OW.runs; rewrite L; unfold OW.sym_is; rewrite Hs; apply Pos.eqb_refl).
      rewrite (SH.runs_d g g1 G pool k0 l_spw k0 OW.CANS) in R. exact (nr OW.CANS ltac:(vm_compute; reflexivity) R).
    - unfold SH.fb0. rewrite l_own by (unfold OW.O_FLAGS; cbn [size_chunk]; lia). reflexivity.
    - intros id b _ Hn Hs. apply (Ls id b Hs). intros ->. vm_compute in Hn. discriminate Hn.
    - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g g1); [ | exact Ld | | exact Cls | exact Cso ].
      + intros id b Hin Hs. apply (Ls id b Hs).
        intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
        destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
      + intros k j _ _ Hj.
        assert (Hj' : 35 <= j <= 37) by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
        rewrite <- Z.add_assoc. apply l_spw; unfold SH.SPW0, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    - intros mv. apply (OW.cls_surf_ext G pool g g1 mv).
      + intros id b Hin Hs. apply (Ls id b Hs).
        intros ->. unfold OW.surf_gids, FloorList.part_ids in Hin; cbn [In] in Hin.
        destruct Hin as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
      + intros P ? ? HPd _ _ ch z _. exact (Ld P HPd ch z).
    - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
      apply (PK.gcell_K g g1); [ | exact Hgc ].
      intros b Hs ch z. apply (Ls _ b Hs). intros E. vm_compute in E. discriminate E.
    - intros z _. apply (Ls _ bm Hbm_sym). intros E. vm_compute in E. discriminate E.
    - intros s b Hin Hs. destruct (ObjExit.scr_ids_ne3 s Hin) as (_ & N2). exact (Ls s b Hs N2).
    - apply OW.flg_at_ext; [ intros s _ R; rewrite (SH.runs_d g g1 G pool k0 l_spw k0 s) in R; exact R | apply l_own; unfold OW.O_OFLAGS; cbn [size_chunk]; lia ].
    - intros R. destruct (nr OW.WSPL ltac:(vm_compute; reflexivity) R).
  Qed.

  (* the slot, as a low pole: the only level pole with that base *)
  Lemma low_new : OW.pole_pin g pool (k0 * OW.OSZ) ->
    (forall b, In b [3564; 3359; 3154; 4048; 3636] -> Mem.load Mfloat32 g pool (k0 * OW.OSZ + O_POSY) <> Some (f32z b)) ->
    coll_pole_ok g1 pool (k0 * OW.OSZ).
  Proof using HC HHt.
    intros (x & z & base & top & p & I & _ & Ly & _ & Ld0 & Lp & E) N. pose proof (HHt p Lp) as Lh. unfold ten in Lh. rewrite E in Lh.
    exists base, top. split; [ | split; [ | split; [ | exact Lh ] ] ].
    - apply WMotRLevel.pole_xz_in_list in I. rewrite WMotRLevel.pole_list_value in I. cbn [In] in I.
      destruct I as [E1 | [E1 | [E1 | [E1 | [E1 | [E1 | []]]]]]]; injection E1 as <- <-;
        [ vm_compute; left; reflexivity | exfalso; refine (N _ _ Ly); cbn [In]; tauto .. ].
    - rewrite l_own by (unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia). exact Ly.
    - rewrite l_own by (unfold HITBOX_DOWN_OFF; cbn [size_chunk]; lia). exact Ld0.
  Qed.

  Lemma p_phi : phiw lp bm g1.
  Proof using HC HP Hpool Hring HR HTy HHt Hbm_sym.
    pose proof HP as (_ & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & Lb & _).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (Hring la rs S2 Hr) as Hin0.
    pose proof (proj1 (proj2 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin0)) HR) as Pin.
    assert (Hpl : pool <> la) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool S2) as E; vm_compute in E; discriminate E).
    assert (Rkm : 0 <= km < OW.NSLOT).
    { apply (BhvKeep.ring_rng g pool la rs km Hpl Hr). apply in_concat. exists (nth 0%nat rs []). split; [ | exact Hkm ].
      destruct rs; [ destruct Hkm | left; reflexivity ]. }
    assert (Nm : km <> k0).
    { intros ->. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Rkm Lg) as (sm & _ & Es & ((b & Sb & Lc) & _)).
      apply (nr OW.MARIOS ltac:(vm_compute; reflexivity)). unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS.
      rewrite <- Es, Sb. apply Pos.eqb_refl. }
    pose (Sl := fun o : ptrofs => exists j, 0 <= j < OW.NSLOT /\ u o = j * OW.OSZ /\ j <> k0).
    assert (Smo : Sl (Ptrofs.repr (km * OW.OSZ))) by (exists km; exact (conj Rkm (conj (Uj km Rkm) Nm))).
    assert (Bpl : bm <> pool) by (intros ->; pose proof (Genv.genv_vars_inj _ _ _ Hpool Hbm_sym) as E; vm_compute in E; discriminate E).
    pose proof HC as (_ & NV & NB).
    assert (Rd : forall ch o z, Sl o -> 0 <= z - u o -> z - u o + size_chunk ch <= OW.OSZ -> Mem.load ch g1 pool z = Mem.load ch g pool z).
    { intros ch o z (j & Hj & Eo & Nj) A B. rewrite Eo in A, B. replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia. exact (l_other ch j _ Nj A B). }
    assert (HH : ffw_hh g1 pool (Ptrofs.repr (km * OW.OSZ))).
    { pose proof Hphi as (_ & _ & _ & (_ & EX & _) & _). destruct EX as (dw & FWF).
      pose proof (ff_Lo _ _ _ _ FWF) as L1. pose proof (ff_HH _ _ _ _ FWF) as (h & Lh & Hh).
      assert (E : Mem.load Mint32 g bm FFW_OBJ = Some (Vptr pool (Ptrofs.repr (km * OW.OSZ)))) by exact Lb.
      rewrite E in L1. injection L1 as Eb Eo. rewrite <- Eb, <- Eo in Lh. exists h. split; [ | exact Hh ]. rewrite <- Lh.
      apply (Rd _ _ _ Smo); unfold FFW_HH, OW.OSZ; cbn [size_chunk]; lia. }
    assert (Slot_of : forall v co, OW.slot_ptr pool v -> v = Vptr pool co -> exists j, 0 <= j < OW.NSLOT /\ u co = j * OW.OSZ /\ v = OW.slot_v pool j).
    { intros v co [-> | (j & Hj & ->)] E; [ discriminate E | ]. unfold OW.slot_v in E. injection E as <-. exists j. exact (conj Hj (conj (Uj j Hj) eq_refl)). }
    refine (SH.m_allS lp bm g g1 pool (Ptrofs.repr (km * OW.OSZ)) Lb Bpl _ _ Sl Smo _ _ _ _ _ _ HH Hphi).
    - rewrite NB. apply Ple_refl.
    - intros b o k p Hb Hp. exact (proj2 (proj1 NV b o k p Hb) Hp).
    - intros ch b z N. exact (Lo ch b z N).
    - intros ch z A B. apply (Rd _ _ _ Smo); unfold OW.OSZ; lia.
    - intros ch o z S R. apply (Rd _ _ _ S); unfold SH.RDn, OW.OSZ in *; lia.
    - intros i co Hi L. rewrite (Uj km Rkm) in L.
      destruct (OW.ow_mcoll _ _ _ _ _ _ _ _ _ _ _ _ C km Rkm Lg i Hi) as (v & Lv & Sv).
      assert (E : Mem.load Mint32 g pool (km * OW.OSZ + COLL_OFF + 4 * i) = Some v) by exact Lv. rewrite E in L. injection L as ->.
      destruct (Slot_of _ co Sv eq_refl) as (j & Hj & Eo & Ev). destruct (Z.eq_dec j k0) as [-> | Nj]; [ right | left; exists j; exact (conj Hj (conj Eo Nj)) ].
      rewrite Ev in Lv. destruct (OW.ow_mc2 _ _ _ _ _ _ _ _ _ _ _ _ C km i k0 Rkm Lg Hi Hj Lv) as (_ & _ & Nh).
      assert (Lw : coll_pole_ok g1 pool (k0 * OW.OSZ)).
      { apply (low_new Pin). intros b Hb. apply (Nh HR). cbn [In] in Hb. lia. }
      intros (b & o & t & E1 & Lt & It & _ & Hc). injection E1 as <- <-. rewrite Eo in Lt, Hc.
      assert (Can : Int.unsigned t = INTERACT_CANNON_BASE -> cannon_obj_ok g1 pool (k0 * OW.OSZ)).
      { intros Et. destruct (Hc Et) as (y & Hy & L). exists y. split; [ exact Hy | ]. rewrite l_own by (unfold O_POSY, RAW_OFF; cbn [size_chunk]; lia). exact L. }
      destruct HTy as [T | T].
      + exists pool, co, t. rewrite Eo, T. exact (conj eq_refl (conj Lt (conj It (conj (fun _ => Lw) Can)))).
      + exists pool, co, (Int.repr INTERACT_POLE). rewrite Eo. split; [ reflexivity | split; [ exact T | split; [ vm_compute; tauto | split; [ exact (fun _ => Lw) | ] ] ] ].
        intros Et. vm_compute in Et. discriminate Et.
    - intros uo L. destruct (OW.ow_stale _ _ _ _ _ _ _ _ _ _ _ _ C 128 ltac:(right; right; left; reflexivity)) as (v & Lv & Sv).
      assert (E : Mem.load Mint32 g bm USED_OFF = Some v) by exact Lv. rewrite E in L. injection L as ->.
      destruct (Slot_of _ uo Sv eq_refl) as (j & Hj & Eo & _). rewrite Eo. split.
      + intros Lw. destruct (Z.eq_dec j k0) as [-> | Nj].
        * apply coll_pole_iff. apply (low_new Pin). destruct Lw as (base & top & I & Ht & P1 & _). rewrite P1. intros b Hb E1. injection E1 as E1.
          rewrite WMotRLevel.pole_list_value in I. cbn [In] in I.
          destruct I as [E2 | [E2 | [E2 | [E2 | [E2 | [E2 | []]]]]]]; injection E2 as <- <-; try lia.
          refine (low_base _ eq_refl b Hb _). unfold f32z. rewrite E1. reflexivity.
        * destruct Lw as (base & top & I & Ht & P1 & P2 & P3). exists base, top.
          rewrite !(l_other Mfloat32 j) by (first [ exact Nj | unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia ]).
          exact (conj I (conj Ht (conj P1 (conj P2 P3)))).
      + intros (y & Hy & P1). exists y. split; [ exact Hy | ]. rewrite l_spw; [ exact P1 | .. ]; unfold SH.SPW0, O_POSY, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
    - intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ]. exact (ObjExit.nvB_closed (fun _ => False) gp g g1 Hcl NV NB (fun b H => False_ind _ H)).
  Qed.

  Theorem pole_pc : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof using All.
    pose proof p_ow as How1. pose proof p_phi as P1.
    pose proof HP as (Ok & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _)).
    rewrite Hpool in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof HC as (U & NV & NB).
    assert (W : SpawnPc.ws_ok1 [] = true) by reflexivity.
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rgb lp [] b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & _) _ (-> & Hh). pose proof (hl_b _ Hh) as B. unfold Hl in Hh.
      unfold ObjCreate.KP in HK. unfold OW.OSZ in *. destruct HK as [HK | [HK | [HK | [HK | [HK | HK]]]]]; [ exact (HK eq_refl) | lia .. ]. }
    assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { pose proof Ok as (_ & _ & HM).
      apply (BhvStep.closed_nvB SafeB SafeB g g1 (BhvStep.nvB_mono _ _ _ _ (fun b (H : False) => False_ind _ H) NV) (fun b H => H)).
      - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
      - intros b ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb0 L). }
    assert (Av : forall a, In a OW.ANGV ->
              Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
    { intros a Ha. assert (Ha' : 35 <= a <= 37) by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
      apply l_own. cbn [size_chunk]. lia. }
    pose proof P1 as (_ & _ & _ & _ & _ & _ & Hlvl1). pose proof (lvl_w_aud _ g1 Hlvl1) as Hau1.
    split; [ split; [ eapply SpawnPc.ok1; eassumption | split; [ exact P1 | split; [ eapply SpawnPc.ad1; eassumption | split ] ] ] | split; [ | split; [ | split ] ] ].
    - eapply SpawnPc.ps1; try eassumption. intros _. right. right. exact Av.
    - split; [ exact (phiw_surf_apart lp bm _ g1 P1) | exact How1 ].
    - intros la' Sl'. apply (SH.rings_dP g g1 pool k0 l_spw). apply PK.ld32_eq. apply (Ls _ la' Sl'). intros E. vm_compute in E. discriminate E.
    - intros i. apply (SH.ld32_d g g1 pool k0 l_spw); unfold SH.SPW0, OW.O_CMD, OW.OSZ; lia.
    - exact (PreKeep.h_tsa lp pool k0 Hpool Hl _ g g1 HC).
    - exact (PreKeep.h_sfr lp bm pool k0 Hpool Hl _ g g1 HC Hphi).
  Qed.
  End ONE.
End POLE.
