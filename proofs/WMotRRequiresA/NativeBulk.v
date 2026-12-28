(* ======================================================================= *)
(* NativeBulk.v -- spawn-free natives of the calm scripts keep the objects  *)
(* step's invariant ObjInv.INVk (GOAL 2 objects): sites that leave          *)
(* NativeSweep.open_sites.                                                  *)
(*   W          one allowed store: into the running slot off ObjFrame.XBn,  *)
(*              the angle velocities and the delay timer, or into raw word  *)
(*              22 (oActiveParticleFlags, bytes 224..228) of listed slot k2 *)
(*              (Mario's); a 4-byte int store stores no pointer             *)
(*   own_store / flag_store   the ghost takes the SAME store: Pobjc by      *)
(*              GsfrKeep.gsfr_pc / PreKeep.hole_pc                          *)
(*   chain_ghost   so a run whose stores are all W (WpKit.chain) keeps the  *)
(*              ghost, store by store.  No footprint of the whole run, no   *)
(*              value table and no intermediate memory is needed            *)
(*   idle_run   bhv_idle_water_wave_loop is such a run (WpKit's wp)         *)
(*   bulk_keep  native_res_on at bhvIdleWaterWave words 8, 12, 15           *)
(* The hypotheses are PostKeep.post_keep_flg's (ObjStep has them all).      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab GsfrKeep
  SlotHole ObjInv ObjRows PreKeep StepFree TailRun ObjPhase NativeSweep PostKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves.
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
Module BA := SM64.Generated.behavior_actions.
Module PR := PreKeep.

Definition IWAVE : ident := behavior_data._bhvIdleWaterWave.
Definition bulk_sites : list NativeSweep.site :=
  map (fun i => (IWAVE, i, BA._bhv_idle_water_wave_loop)) [8; 12; 15]%nat.

(* where a W store may land in the running slot *)
Definition OwnR (a b : Z) : Prop :=
  0 <= a /\ b <= OW.OSZ /\ (forall r, In r ObjFrame.XBn -> b <= fst r \/ snd r <= a) /\ (b <= 276 \/ 288 <= a) /\ (b <= 460 \/ 504 <= a).
Definition FlagR (i : Z) : Prop := 224 <= i < 228.
Definition nptr (ch : memory_chunk) (v : val) : Prop := forall P, BhvStep.cvok P ch v.

Section BULK.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  (* (stated through an equation: `Hypothesis _ : In st0 vm_tab' costs 2 minutes) *)
  Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
  Lemma Hst0 : In st0 vm_tab.
  Proof using Hst0'. destruct Hst0' as (s & <- & H). exact H. Qed.
  Hypothesis Xr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k0 (nth i rs [])).
  Hypothesis Xs : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation INV := (ObjInv.INVk lp bm bc oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).
  Notation V := (BhvStep.vmc G bcc pool oc).
  Notation cur := (BhvStep.cur go pool oc).

  Lemma ne_sym : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.
  Lemma pg : pool <> go. Proof. exact (ne_sym _ _ _ _ Hpool Hgo ltac:(vm_compute; reflexivity)). Qed.
  Lemma bp : bcc <> pool. Proof. exact (ne_sym _ _ _ _ Hbcc Hpool ltac:(vm_compute; reflexivity)). Qed.

  Variable k2 : Z.
  Hypothesis Hk2 : 0 <= k2 < OW.NSLOT.
  Definition W (ch : memory_chunk) (b : block) (z : Z) (v : val) : Prop :=
    b = pool /\ nptr ch v
    /\ (OwnR (z - oc) (z - oc + size_chunk ch) \/ (ch = Mint32 /\ z = k2 * OW.OSZ + 224)).

  Variable st : vst.
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Lemma Hst : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Hypothesis HQ : Qk st.
  Hypothesis Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.

  Definition In2 (g : mem) : Prop := forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k2 (concat rs).
  Definition GH (g : mem) : Prop := Pobjc g /\ Vo g st0 /\ X g /\ In2 g.

  Lemma st_unch : forall (P : block -> Z -> Prop) ch m z v m1, Mem.store ch m pool z v = Some m1 ->
    (forall i, z <= i < z + size_chunk ch -> ~ P pool i) -> Mem.unchanged_on P m m1.
  Proof using Type. intros P ch m z v m1 S H. exact (Mem.store_unchanged_on _ _ _ _ _ _ _ S H). Qed.

  Lemma own_store : forall g ch z v g1, GH g -> nptr ch v -> OwnR (z - oc) (z - oc + size_chunk ch) ->
    Mem.store ch g pool z v = Some g1 -> GH g1.
  Proof.
    intros g ch z v g1 (HP & HV & HX & H2) Nv (R1 & R2 & R3 & R4 & R5) S.
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ S).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool oc g) g g1).
    { apply (st_unch _ _ _ _ _ _ S). intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
      rewrite (PR.Uj k0 Hk0) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
      - apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
      - destruct (R3 r Hr); lia.
      - exact (pg E).
      - exact (E eq_refl). }
    assert (UA : Mem.unchanged_on (BhvStep.AVP pool oc) g g1).
    { apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). lia. }
    assert (NV : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv _)).
    assert (HP1 : Pobjc g1) by exact (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
      go pool k0 st0 st Hpool Hk0 g g1 HP HV (fun la rs Sl R => Xr g la rs HX Sl R) HQ Hgen U NV (fun _ => UA) NB).
    pose proof (GsfrKeep.rings1 lp go pool k0 st Hpool Hk0 g g1 U (fun _ => UA) NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool k0 st Hk0 g g1 U (fun _ => UA) NB) as Cmd.
    split; [ exact HP1 | split; [ | split ] ].
    - apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HV ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). unfold OW.O_CMD in H. lia.
    - exact (Xs g g1 HP HP1 Rng Cmd (GsfrKeep.tsa1 lp go pool k0 Hpool g g1 U NB)
             (GsfrKeep.sfr1 lp go pool k0 Hpool g g1 U NB bm (proj1 (proj2 HP))) HX).
    - intros la rs Sl R. rewrite (Rng la Sl) in R. exact (H2 la rs Sl R).
  Qed.

  Lemma flag_store : forall g v g1, GH g -> nptr Mint32 v ->
    Mem.store Mint32 g pool (k2 * OW.OSZ + 224) v = Some g1 -> GH g1.
  Proof.
    intros g v g1 (HP & HV & HX & H2) Nv S.
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ S).
    assert (B1 : forall i, FlagR i -> 0 <= i < OW.OSZ) by (unfold FlagR, OW.OSZ; intros; lia).
    assert (B2 : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ FlagR i) by (unfold FlagR, SlotHole.RDn; intros; lia).
    assert (B3 : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ FlagR i) by (unfold FlagR, SlotHole.SPW; intros; lia).
    assert (C : PR.CH pool k2 FlagR (fun _ => False) g g1).
    { split; [ | split; [ exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ S (Nv _)) | exact NB ] ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi H. apply H. unfold FlagR. cbn [size_chunk] in Hi. split; [ reflexivity | lia ]. }
    pose proof (PR.h_cmd pool k2 FlagR _ B1 B3 g g1 C) as Cmd.
    pose proof (PR.h_rings lp pool k2 Hpool FlagR _ B1 B3 g g1 C) as Rng.
    assert (Ld : forall ch off, off + size_chunk ch <= 224 \/ 228 <= off ->
              Mem.load ch g1 pool (k2 * OW.OSZ + off) = Mem.load ch g pool (k2 * OW.OSZ + off)).
    { intros ch off H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia. }
    assert (KT : OW.can_traj G pool g k2 -> OW.can_traj G pool g1 k2).
    { apply (PR.traj_tr G pool g g1 k2); [ | exact (Cmd k2) | left ].
      - intros ch off Hin Hch. apply Ld. assert (Sz : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity). rewrite Sz.
        unfold O_POSX, O_POSY, O_POSZ, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, RAW_OFF in Hin. cbn [In] in Hin. lia.
      - intros off Hin. apply Ld. cbn [size_chunk]. unfold OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in Hin. cbn [In] in Hin. lia. }
    assert (HF : OW.flg_at G pool g k2 -> OW.flg_at G pool g1 k2).
    { apply (PR.h_flg lp pool k2 FlagR _ B1 B3 g g1 C). unfold FlagR. intros; lia. }
    assert (KF : SlotHole.fb0 g1 pool (k2 * OW.OSZ) = SlotHole.fb0 g pool (k2 * OW.OSZ)).
    { unfold SlotHole.fb0. rewrite Ld; [ reflexivity | unfold OW.O_FLAGS; cbn [size_chunk]; lia ]. }
    assert (HP1 : Pobjc g1).
    { refine (PR.hole_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym pool k2 Hpool Hk2 FlagR (fun _ => False) B1 B2 B3 g g1 C HP
        H2 KT HF KF _ (fun b (Hb : False) => False_ind _ Hb) (fun _ _ _ b (Hb : False) => False_ind _ Hb)).
      unfold FlagR. intros; lia. }
    split; [ exact HP1 | split; [ | split ] ].
    - apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HV ].
      apply (st_unch _ _ _ _ _ _ S). intros i Hi (_ & H). cbn [size_chunk] in Hi. unfold OW.O_CMD, OW.OSZ in *. lia.
    - exact (Xs g g1 HP HP1 Rng Cmd (PR.h_tsa lp pool k2 Hpool FlagR _ g g1 C)
             (PR.h_sfr lp bm pool k2 Hpool FlagR _ g g1 C (proj1 (proj2 HP))) HX).
    - intros la rs Sl R. rewrite (Rng la Sl) in R. exact (H2 la rs Sl R).
  Qed.

  (* the real memory's side *)
  Definition RM (g m : mem) : Prop := GH g /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on (BhvStep.Pfr pool oc bcc) g m
    /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Definition JM (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ cur m /\ V m st /\ exists g, RM g m.

  Lemma w_off : forall ch b z v, W ch b z v -> forall i, z <= i < z + size_chunk ch -> ~ oc + 460 <= i < oc + 504.
  Proof using Hk0 Hk2.
    intros ch b z v (_ & _ & [(_ & _ & _ & _ & R) | (-> & ->)]) i Hi; [ lia | ]. cbn [size_chunk] in Hi. unfold OW.OSZ in *. lia.
  Qed.

  Lemma one_store : forall m ch b z v m1, W ch b z v -> JM m -> Mem.store ch m b z v = Some m1 -> JM m1.
  Proof.
    intros m ch b z v m1 HW (Hn & Hc & HV & g & (HG & Hgn & U & NV)) S.
    pose proof (w_off _ _ _ _ HW) as Off. pose proof HW as (-> & Nv & HR).
    assert (Hv : Mem.valid_block g pool).
    { destruct HG as (_ & ((b & _ & L) & _) & _). exact (BhvStep.valid_of_load _ _ _ _ _ L). }
    destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 U NV Hv S) as (g1 & Sg & U1 & NV1).
    assert (LP : forall z', oc + 460 <= z' /\ z' + 4 <= oc + 504 -> Mem.load Mint32 m1 pool z' = Mem.load Mint32 m pool z').
    { intros z' H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk].
      destruct (Z_le_gt_dec (z' + 4) z) as [A | A]; [ left; exact A | right ].
      destruct (Z_le_gt_dec (z + size_chunk ch) z') as [B | B]; [ exact B | exfalso ].
      pose proof (size_chunk_pos ch). apply (Off (Z.max z z')); lia. }
    split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hc | left; exact (fun E => pg (eq_sym E)) ].
    - destruct HV as ((b & Hb & L) & L2 & K). split; [ | split ].
      + exists b. split; [ exact Hb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; exact bp ].
      + rewrite LP; [ exact L2 | unfold OW.O_SIDX; lia ].
      + intros n f Hf. rewrite LP; [ exact (K n f Hf) | ].
        pose proof (PK.vm_depth st Hst) as D. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
        unfold OW.O_STK. lia.
    - exists g1. split; [ | split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ Sg); exact Hgn | exact (conj U1 NV1) ] ].
      destruct HR as [R | (-> & ->)]; [ exact (own_store g ch z v g1 HG Nv R Sg) | exact (flag_store g v g1 HG Nv Sg) ].
  Qed.

  Theorem chain_ghost : forall m m1, chain W m m1 -> JM m -> JM m1.
  Proof. intros m m1 C. exact (chain_keep W JM m m1 (fun m0 ch b z v m2 HW HJ S => one_store m0 ch b z v m2 HW HJ S) C). Qed.
End BULK.
