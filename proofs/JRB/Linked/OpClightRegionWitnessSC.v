(* Shared Genv.init_mem SC-partition & RWR helpers for per-constructor non-vacuity witnesses *)
From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Raux IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_step mario_actions_airborne mario_actions_moving
  mario_actions_submerged math_util surface_collision surface_load
  object_list_processor behavior_actions object_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Geometry Require JRBSeamProof.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpSurfaceCollision OpPerformStepLoops
  OpFindFloorCeilFull OpDischargeActionPhysics OpRegionPartition
  OpWallCollisionPushout OpMultiWallCornerSeal
  OpUnified0xAInvariant OpGSineTable OpSaveChainAndFraming OpSaveFileRestA
  OpGSineTableReadOnly
  OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightAirStepLoop
  OpClightAirQStepBody OpClightRwrCore OpClightTunnelSeal
  OpClightOutdoorsSeal OpClightKinematicSteps OpClightRegionBridge.

Local Open Scope Z_scope.

Module M    := SM64.Generated.mario.
Module MS   := SM64.Generated.mario_step.
Module MAS  := SM64.Generated.mario_actions_submerged.
Module MU   := SM64.Generated.math_util.
Module SC   := SM64.Generated.surface_collision.
Module OUI  := OpUnified0xAInvariant.
Module OSCF := OpSaveChainAndFraming.
Module GSR  := OpGSineTableReadOnly.
Module WCP  := OpWallCollisionPushout.
Module MWC  := OpMultiWallCornerSeal.
Module CSH  := OpClightStepHelpers.
Module CSL  := OpClightStepLoops.
Module CWS  := OpClightWriteSets.
Module AQB  := OpClightAirQStepBody.
Module CRC  := OpClightRwrCore.
Module CTS  := OpClightTunnelSeal.
Module COS  := OpClightOutdoorsSeal.
Module CKS  := OpClightKinematicSteps.
Module CRB  := OpClightRegionBridge.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Lemma init_mem_globvar_writable :
  forall (lp tu : Clight.program) id v sz m_init,
    linkorder tu lp ->
    (prog_defmap tu) ! id = Some (Gvar v) ->
    gvar_init v = [Init_space sz] ->
    gvar_readonly v = false ->
    gvar_volatile v = false ->
    0 < sz ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    exists b,
      Genv.find_symbol (globalenv lp) id = Some b /\
      Mem.valid_block m_init b /\
      Mem.range_perm m_init b 0 sz Cur Writable.
Proof.
  intros lp tu id v sz m_init [Hlo _] Hdm Hvi_eq Hro Hvol Hsz Hinit.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd).
  apply (proj1 (Genv.find_def_symbol (Ctypes.program_of_program lp) id gd')) in Hgd'
    as (b & Hsym & Hfd).
  inversion Hlo_gd as [| ? v2 Hlv]; subst gd'.
  destruct v as [vi vin vro vvol]; cbn in Hvi_eq, Hro, Hvol; subst vin vro vvol.
  inversion Hlv as [? info2 ? i2 ? ? _ Hinit_lo]; subst v2.
  assert (Hsz_eq : init_data_list_size i2 = sz)
    by (inversion Hinit_lo; [cbn; lia | assumption]).
  assert (Hvi : Genv.find_var_info (Genv.globalenv (Ctypes.program_of_program lp)) b =
                Some {| gvar_info := info2; gvar_init := i2; gvar_readonly := false; gvar_volatile := false |})
    by (unfold Genv.find_var_info; rewrite Hfd; reflexivity).
  destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (Hrp & _).
  cbn [gvar_init gvar_readonly gvar_volatile Genv.perm_globvar] in Hrp.
  rewrite Hsz_eq in Hrp.
  exists b; split; [exact Hsym | split; [eapply Mem.perm_valid_block; exact (Hrp 0 ltac:(lia)) | exact Hrp]].
Qed.
Local Opaque Linker_def Linker_vardef Linker_varinit.

Lemma mem_zero_words :
  forall (n : Z) m b sz,
    0 <= n ->
    4 * n <= sz ->
    Mem.range_perm m b 0 sz Cur Writable ->
    exists m',
      Mem.unchanged_on (fun b0 _ => b0 <> b) m m' /\
      Mem.range_perm m' b 0 sz Cur Writable /\
      (forall k, 0 <= k < n -> Mem.load Mint32 m' b (4 * k) = Some Vnullptr) /\
      (forall bsin, OSCF.mem_no_blk_ptr bsin m -> OSCF.mem_no_blk_ptr bsin m').
Proof.
  intros n m b sz Hnn Hle Hrp.
  remember (Z.to_nat n) as k_nat eqn:Ek_nat.
  assert (Hk_eq : Z.of_nat k_nat = n) by lia.
  rewrite <- Hk_eq in Hle |- *; clear Hnn Hk_eq Ek_nat n.
  revert m Hle Hrp; induction k_nat as [| n IH]; intros m Hle Hrp.
  - exists m; split; [apply Mem.unchanged_on_refl | split; [exact Hrp | split; [intros k Hk; lia | intros ? H; exact H]]].
  - destruct (IH m ltac:(lia) Hrp) as (m1 & Hu1 & Hrp1 & Hld1 & Hnb1).
    assert (Hva : Mem.valid_access m1 Mint32 b (4 * Z.of_nat n) Writable)
      by (split; [intros o Ho; cbn [size_chunk] in Ho; apply Hrp1; lia | cbn [align_chunk]; exists (Z.of_nat n); lia]).
    destruct (Mem.valid_access_store m1 Mint32 b (4 * Z.of_nat n) Vnullptr Hva) as [m2 Hs2].
    exists m2; split; [| split; [| split]].
    + eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.store_unchanged_on; [exact Hs2 | intros _ _ Hne; exact (Hne eq_refl)]].
    + intros o Ho; eapply Mem.perm_store_1; [exact Hs2 | exact (Hrp1 o Ho)].
    + intros k Hk.
      destruct (Z.eq_dec k (Z.of_nat n)) as [-> | Hne].
      * rewrite (Mem.load_store_same _ _ _ _ _ _ Hs2); reflexivity.
      * rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2) by (right; left; cbn [size_chunk]; lia).
        apply Hld1; lia.
    + intros bsin Hm; eapply OpSaveFileRestA.osr_mem_store_no_blk; [exact (Hnb1 bsin Hm) | | exact Hs2]; cbv [Vnullptr Archi.ptr64]; exact I.
Qed.

Lemma init_mem_sc_globals_zero :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    let ge := globalenv lp in
    exists m_sc b_dyn b_stat b_nc b_cam,
      Ple (Genv.genv_next ge) (Mem.nextblock m_sc) /\
      OpFindFloorCeilFull.globals_valid ge m_sc /\
      Mem.valid_block m_sc bsin /\
      OSCF.mem_no_blk_ptr bsin m_sc /\
      OpGSineTable.gSineTable_intact m_sc bsin /\
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn /\
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat /\
      Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam /\
      b_dyn <> b_stat /\ b_dyn <> bsin /\ b_stat <> bsin /\ b_cam <> bsin /\
      ~ CRC.is_sc_counter_sym ge b_dyn /\
      ~ CRC.is_sc_counter_sym ge b_stat /\
      ~ CRC.is_sc_counter_sym ge b_cam /\
      Mem.range_perm m_sc b_stat 0 6144 Cur Writable /\
      (forall cz cx slot, 0 <= cz < 16 -> 0 <= cx < 16 -> 0 <= slot < 3 ->
         Mem.loadv Mint32 m_sc (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx slot))) = Some Vnullptr /\
         Mem.loadv Mint32 m_sc (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx slot))) = Some Vnullptr) /\
      Mem.loadv Mint16signed m_sc (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero).
Proof.
  intros lp bsin m_init Hcore Hsym_sin Hinit ge.
  destruct (GSR.op_init_mem_gsine_intact_and_sep lp bsin m_init Hcore Hsym_sin Hinit) as (Hv_sin0 & Hnb_sin0 & Hsin0).
  assert (Hge_nb : Ple (Genv.genv_next ge) (Mem.nextblock m_init)).
  { pose proof (Genv.init_mem_genv_next (Ctypes.program_of_program lp) Hinit) as Hgn.
    unfold ge, globalenv; cbn [genv_genv]; rewrite <- Hgn; apply Ple_refl. }
  destruct (init_mem_globvar_writable lp surface_load.prog SC._gDynamicSurfacePartition
              surface_load.v_gDynamicSurfacePartition 6144 m_init
              (JRBLinkCore.jrb_core_LO_surface_load lp Hcore) ltac:(vm_compute; reflexivity)
              eq_refl eq_refl eq_refl ltac:(lia) Hinit) as (b_dyn & Hsdyn & _ & Hrp_dyn).
  destruct (init_mem_globvar_writable lp surface_load.prog SC._gStaticSurfacePartition
              surface_load.v_gStaticSurfacePartition 6144 m_init
              (JRBLinkCore.jrb_core_LO_surface_load lp Hcore) ltac:(vm_compute; reflexivity)
              eq_refl eq_refl eq_refl ltac:(lia) Hinit) as (b_stat & Hsstat & _ & Hrp_stat).
  destruct (init_mem_globvar_writable lp object_list_processor.prog SC._gCheckingSurfaceCollisionsForCamera
              object_list_processor.v_gCheckingSurfaceCollisionsForCamera 2 m_init
              (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) ltac:(vm_compute; reflexivity)
              eq_refl eq_refl eq_refl ltac:(lia) Hinit) as (b_cam & Hscam & _ & Hrp_cam).
  destruct (JRBLinkCore.jrb_core_LO_surface_collision lp Hcore) as [Hlo_sc _].
  destruct (prog_defmap_linkorder _ _ _ _ Hlo_sc
              (ltac:(vm_compute; reflexivity) : (prog_defmap SC.prog) ! SC._gNumCalls = Some (Gvar SC.v_gNumCalls)))
    as (gd_nc & Hgd_nc & _).
  apply (proj1 (Genv.find_def_symbol (Ctypes.program_of_program lp) SC._gNumCalls gd_nc)) in Hgd_nc as (b_nc & Hsnc & _).
  fold ge in Hsdyn, Hsstat, Hscam, Hsnc, Hsym_sin.
  assert (Hdyn_stat : b_dyn <> b_stat) by (eapply Genv.global_addresses_distinct; [| exact Hsdyn | exact Hsstat]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hdyn_cam : b_dyn <> b_cam) by (eapply Genv.global_addresses_distinct; [| exact Hsdyn | exact Hscam]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hstat_cam : b_stat <> b_cam) by (eapply Genv.global_addresses_distinct; [| exact Hsstat | exact Hscam]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hdyn_sin : b_dyn <> bsin) by (eapply Genv.global_addresses_distinct; [| exact Hsdyn | exact Hsym_sin]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hstat_sin : b_stat <> bsin) by (eapply Genv.global_addresses_distinct; [| exact Hsstat | exact Hsym_sin]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hcam_sin : b_cam <> bsin) by (eapply Genv.global_addresses_distinct; [| exact Hscam | exact Hsym_sin]; apply Pos.eqb_neq; vm_compute; reflexivity).
  destruct (mem_zero_words 1536 m_init b_dyn 6144 ltac:(lia) ltac:(lia) Hrp_dyn) as (m1 & Hu1 & _ & Hld_dyn1 & Hnb1).
  assert (Hrp_stat1 : Mem.range_perm m1 b_stat 0 6144 Cur Writable).
  { intros o Ho; eapply Mem.perm_unchanged_on; [exact Hu1 | exact (not_eq_sym Hdyn_stat) | exact (Hrp_stat o Ho)]. }
  destruct (mem_zero_words 1536 m1 b_stat 6144 ltac:(lia) ltac:(lia) Hrp_stat1) as (m2 & Hu2 & Hrp_stat2 & Hld_stat2 & Hnb2).
  assert (Hva_cam2 : Mem.valid_access m2 Mint16signed b_cam 0 Writable).
  { split; [intros o Ho; cbn [size_chunk] in Ho;
            eapply Mem.perm_unchanged_on; [exact Hu2 | exact (not_eq_sym Hstat_cam) |
            eapply Mem.perm_unchanged_on; [exact Hu1 | exact (not_eq_sym Hdyn_cam) | exact (Hrp_cam o ltac:(lia))]]
           | cbn [align_chunk]; exists 0; lia]. }
  destruct (Mem.valid_access_store m2 Mint16signed b_cam 0 (Vint Int.zero) Hva_cam2) as [m_sc Hs_cam].
  assert (Hu_all : Mem.unchanged_on (fun b _ => b <> b_dyn /\ b <> b_stat /\ b <> b_cam) m_init m_sc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros ? ? [H1 _] _; exact H1] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu2 | intros ? ? [_ [H2 _]] _; exact H2] |].
    eapply Mem.store_unchanged_on; [exact Hs_cam | intros _ _ [_ [_ H3]]; exact (H3 eq_refl)]. }
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_init m_sc)
    by (eapply Mem.unchanged_on_implies; [exact Hu_all | intros ? ? -> _; repeat split; auto]).
  assert (Hnb_sc : Ple (Genv.genv_next ge) (Mem.nextblock m_sc))
    by (eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_sin)]).
  exists m_sc, b_dyn, b_stat, b_nc, b_cam.
  repeat split; try assumption.
  - intros id b Hs; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_sc].
  - eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0].
  - eapply OpSaveFileRestA.osr_mem_store_no_blk; [exact (Hnb2 bsin (Hnb1 bsin Hnb_sin0)) | | exact Hs_cam]; exact I.
  - exact (OpGSineTable.gSineTable_intact_unchanged m_init m_sc bsin Hu_sin Hsin0).
  - intros (sym & Hsym & [-> | [-> | ->]]);
      (eapply Genv.global_addresses_distinct; [| exact Hsdyn | exact Hsym | reflexivity]); apply Pos.eqb_neq; vm_compute; reflexivity.
  - intros (sym & Hsym & [-> | [-> | ->]]);
      (eapply Genv.global_addresses_distinct; [| exact Hsstat | exact Hsym | reflexivity]); apply Pos.eqb_neq; vm_compute; reflexivity.
  - intros (sym & Hsym & [-> | [-> | ->]]);
      (eapply Genv.global_addresses_distinct; [| exact Hscam | exact Hsym | reflexivity]); apply Pos.eqb_neq; vm_compute; reflexivity.
  - intros o Ho; eapply Mem.perm_store_1; [exact Hs_cam | exact (Hrp_stat2 o Ho)].
  - unfold OpFindFloorCeilFull.part_slot_ofs; cbn [Mem.loadv].
    rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
    replace ((cz * 16 + cx) * 24 + slot * 8) with (4 * ((cz * 16 + cx) * 6 + slot * 2)) by lia.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs_cam) by (left; exact Hdyn_cam).
    eapply Mem.load_unchanged_on; [exact Hu2 | intros; exact Hdyn_stat | apply Hld_dyn1; lia].
  - unfold OpFindFloorCeilFull.part_slot_ofs; cbn [Mem.loadv].
    rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
    replace ((cz * 16 + cx) * 24 + slot * 8) with (4 * ((cz * 16 + cx) * 6 + slot * 2)) by lia.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs_cam) by (left; exact Hstat_cam).
    apply Hld_stat2; lia.
  - cbn [Mem.loadv]; rewrite Ptrofs.unsigned_zero, (Mem.load_store_same _ _ _ _ _ _ Hs_cam); reflexivity.
Qed.

(** On ANY memory agreeing with `m0` (whose dynamic & static floor partition
    slots are all `Vnullptr`) on non-`bm`, non-SC-counter blocks, EVERY
    `ClightBigstep.eval_funcall` of `SC.f_find_floor` with a fresh `b_pf`
    returns `-11000.0f` AND writes `Vnullptr` to `*pfloor`! *)
Ltac cnv_id_neq :=
  apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac cnv_kill_am :=
  match goal with
  | H : access_mode _ = _ |- _ =>
      cbn [typeof tfloat tshort tint tptr access_mode Mptr Archi.ptr64] in H;
      try discriminate H
  end.

Ltac cnv_eexpr :=
  repeat (match goal with
  | Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl
  | Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl
  | He : eval_expr _ _ _ _ _ _ |- _ => inv He
  end).

Lemma free_list_unchanged_block :
  forall blks b_t m1 m2,
    (forall b0 lo hi, In (b0, lo, hi) blks -> b0 <> b_t) ->
    Mem.free_list m1 blks = Some m2 ->
    Mem.unchanged_on (fun b _ => b = b_t) m1 m2.
Proof.
  induction blks as [| [[b0 lo] hi] tl IH]; intros b_t m1 m2 Hall Hfl; cbn in Hfl.
  - inv Hfl; apply Mem.unchanged_on_refl.
  - destruct (Mem.free m1 b0 lo hi) as [m1'|] eqn:Hf; [| discriminate].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.free_unchanged_on; [exact Hf | intros _ _ Heq; exact (Hall b0 lo hi (or_introl eq_refl) Heq)].
    + eapply IH; [intros b1 lo1 hi1 Hin; exact (Hall b1 lo1 hi1 (or_intror Hin)) | exact Hfl].
Qed.


Ltac zlia :=
  repeat match goal with
  | H : block <> block |- _ => clear H
  | H : positive <> positive |- _ => clear H
  | H : Mem.valid_block _ _ |- _ => clear H
  | H : ~ Mem.valid_block _ _ |- _ => clear H
  | H : Ple _ _ |- _ => clear H
  end; lia.

Ltac cnv_load :=
  repeat (match goal with
  | H : Mem.store _ _ ?b ?o _ = Some ?m |- Mem.load _ ?m ?b ?o = _ =>
      rewrite (Mem.load_store_same _ _ _ _ _ _ H); reflexivity
  | H : Mem.store _ _ _ _ _ = Some ?m |- Mem.load _ ?m _ _ = _ =>
      rewrite (Mem.load_store_other _ _ _ _ _ _ H) by
        (first [left; congruence | right; left; clear; cbv [size_chunk Mptr Archi.ptr64]; lia | right; right; clear; cbv [size_chunk Mptr Archi.ptr64]; lia])
  end).

(** **PER-CONSTRUCTOR CONSTRUCTIVE NON-VACUITY WITNESS `#5` (`crs_cave_ground_step`)**:
    From `Genv.init_mem (program_of_program lp) = Some m_init`, allocates real
    CompCert blocks `bm`, `b_o`, `bfl0` with `pos = (-1800, -2966, -1700)`,
    `vel = (0,0,0,0)`, `act = 0`, `m->marioObj = b_o`, `m->floor = bfl0`
    (`ny = 1.0f`), and jointly satisfies `jrb_clight_region_inv` (`OceanCave`)
    AND EVERY precondition of `crs_cave_ground_step` (including `Hff_cap`,
    discharged directly by `op_find_floor_empty_partitions`)! *)

Lemma wall_surface_in_mem_unch :
  forall (P : block -> Z -> Prop) m1 m2 b ws,
    Mem.unchanged_on P m1 m2 ->
    (forall o, P b o) ->
    WCP.wall_surface_in_mem m1 b ws ->
    WCP.wall_surface_in_mem m2 b ws.
Proof.
  intros P m1 m2 b ws Hu HP Hws.
  unfold WCP.wall_surface_in_mem in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat (match goal with |- _ /\ _ => split end); try assumption;
    (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu | intros; apply HP | eassumption]).
Qed.

Lemma op_rwr_no_hit_preserves_pos :
  forall lp m b_pos o_pos b_dyn b_stat b_nc dx0 dy0 dz0 offY rad sx sz v_stat t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos ->
    Mem.valid_block m b_dyn -> Mem.valid_block m b_stat -> Mem.valid_block m b_nc ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 -> -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (v_stat = Vnullptr \/
     exists b_sn b_s ws,
       v_stat = Vptr b_sn Ptrofs.zero /\
       Mem.valid_block m b_sn /\ Mem.valid_block m b_s /\
       Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr /\
       Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) /\
       WCP.wall_surface_in_mem m b_s ws /\
       let rad_eff := if Float32.cmp Cgt rad WCP.WCP_F32_200 then WCP.WCP_F32_200 else rad in
       let off := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                    (WCP.ws_nx ws) (WCP.ws_ny ws) (WCP.ws_nz ws) (WCP.ws_oo ws)
                    dx0 (Float32.add dy0 offY) dz0 in
       Float32.cmp Cgt off rad_eff = true) ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0).
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc dx0 dy0 dz0 offY rad sx sz v_stat t m' vres
    Hcore ge Ho Hnc_pos Hvb_d Hvb_s Hvb_nc Hsdyn Hsstat Hsnc Lp0 Lp1 Lp2 Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hcase Hfc.
  pose proof (OpRegionPartition.linked_core_cenv_has_sc lp Hcore) as HC.
  destruct (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as (b_fwc & Hsfwc & Hffwc).
  rewrite Genv.find_funct_find_funct_ptr in Hffwc; fold ge in Hsfwc, Hffwc.
  destruct (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as (b_fl & Hsfl & Hffl).
  rewrite Genv.find_funct_find_funct_ptr in Hffl; fold ge in Hsfl, Hffl.
  assert (Hres : t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists dx' dz',
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      (dx' = dx0 /\ dz' = dz0)).
  { eapply CRC.exec_rwr_with_fwc_spec_any_nh with (Spec := fun dx' dz' => dx' = dx0 /\ dz' = dz0);
      [exact HC | exact Ho | exact Hnc_pos | exact (ex_intro _ b_fwc (conj Hsfwc Hffwc)) | exact Lp0 | exact Lp1 | exact Lp2 | | exact Hfc].
    intros b_cd m_pre t_c m_post v_c Hfr_cd _ Hu_pre L0 L1 L2 L3 L4 Hfc_fwc.
    assert (Hdyn_cd : b_dyn <> b_cd) by (intros ->; exact (Hfr_cd Hvb_d)).
    assert (Hstat_cd : b_stat <> b_cd) by (intros ->; exact (Hfr_cd Hvb_s)).
    assert (Hnc_cd : b_nc <> b_cd) by (intros ->; exact (Hfr_cd Hvb_nc)).
    assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
      by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_pre | intros; exact Hdyn_cd | exact Ldyn]).
    assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat)
      by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_pre | intros; exact Hstat_cd | exact Lstat]).
    destruct (WCP.exec_fwc_inbounds_to_static_call ge m_pre b_cd Ptrofs.zero b_dyn b_stat b_nc dx0 dy0 dz0 offY rad sx sz v_stat
                t_c m_post v_c HC ltac:(rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia)
                Hdyn_cd Hstat_cd Hnc_cd Hsdyn Hsstat Hsnc (ex_intro _ b_fl (conj Hsfl Hffl))
                L0 L1 L2 L3 L4 Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Hfc_fwc)
      as (m1 & m3 & v_sr & _ & Hu1 & L10 & L11 & L12 & L13 & L14 & L1nw & Hfc_fl & _ & Hu3).
    assert (Hm3_eq : t_c = E0 /\ m3 = m1).
    { destruct Hcase as [-> | (b_sn & b_s & ws & -> & Hvb_sn & Hvb_s' & Lnx & Lsf & Hws & Hgt)].
      - destruct (OpSurfaceCollision.op_find_wall_collisions_from_list_nil ge m1 (Vptr b_cd Ptrofs.zero) t_c m3 (Vint v_sr) Hfc_fl)
          as (-> & -> & _); split; reflexivity.
      - assert (Hsn_cd : b_sn <> b_cd) by (intros ->; exact (Hfr_cd Hvb_sn)).
        assert (Hs_cd : b_s <> b_cd) by (intros ->; exact (Hfr_cd Hvb_s')).
        assert (Hu_m_m1 : Mem.unchanged_on (fun b _ => b <> b_cd) m m1)
          by (eapply Mem.unchanged_on_trans; [exact Hu_pre | exact Hu1]).
        assert (Lnx1 : Mem.loadv Mptr m1 (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr)
          by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m_m1 | intros; exact Hsn_cd | exact Lnx]).
        assert (Lsf1 : Mem.loadv Mptr m1 (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero))
          by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m_m1 | intros; exact Hsn_cd | exact Lsf]).
        assert (Hws1 : WCP.wall_surface_in_mem m1 b_s ws)
          by (eapply wall_surface_in_mem_unch; [exact Hu_m_m1 | intros; exact Hs_cd | exact Hws]).
        destruct (WCP.exec_fwcfl_prelude ge m1 (Vptr b_sn Ptrofs.zero) b_cd Ptrofs.zero dx0 dy0 dz0 offY rad t_c m3 (Vint v_sr)
                    HC ltac:(rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia)
                    L10 L11 L12 L13 L14 Hfc_fl)
          as (le0 & le1 & out_w & Hsn0 & Hdat0 & Hx0 & Hy0 & Hz0 & Hrad0 & Hnc0 & Hwh & _).
        destruct (WCP.exec_fwcfl_while_step_ptr ge le0 m1 b_sn t_c le1 m3 out_w Hsn0 Hwh)
          as (t1 & t2 & le_a & m_a & out_a & -> & Hbody & Hcont).
        destruct (WCP.exec_fwcfl_body_step ge le0 m1 b_cd Ptrofs.zero b_sn b_s ws Vnullptr dx0 (Float32.add dy0 offY) dz0 _
                    dx0 dy0 dz0 0 Int.zero t1 le_a m_a out_a
                    HC ltac:(rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia)
                    Hsn_cd Hs_cd Hsn0 Hdat0 Hx0 Hy0 Hz0 Hrad0 Hnc0 Lnx1 Lsf1 Hws1 L10 L11 L12 ltac:(lia) L1nw Hbody)
          as (-> & Hsn_a & _ & _ & _ & _ & _ & _ & Hout_a & _).
        destruct Hout_a as [(-> & -> & _) | (_ & _ & Hcgt_f & _)]; [| rewrite Hgt in Hcgt_f; discriminate Hcgt_f].
        destruct Hcont as [[_ Hwh2] | (_ & Hne & _)]; [| exfalso; exact (Hne eq_refl)].
        destruct (WCP.exec_fwcfl_while_nil ge le_a m1 t2 le1 m3 out_w Hsn_a Hwh2) as (-> & _ & -> & _).
        split; reflexivity. }
    destruct Hm3_eq as [-> ->].
    split; [reflexivity |].
    split.
    - eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu1 | intros ? ? [H1 _] _; exact H1]
        | eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [_ H2] _; exact H2]].
    - exists dx0, dz0; repeat (match goal with |- _ /\ _ => split end).
      + eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu3 | intros; exact (not_eq_sym Hnc_cd) | exact L10].
      + eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu3 | intros; exact (not_eq_sym Hnc_cd) | exact L11].
      + eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu3 | intros; exact (not_eq_sym Hnc_cd) | exact L12].
      + reflexivity.
      + reflexivity. }
  destruct Hres as (-> & Hu & dx' & dz' & L0' & L1' & L2' & [-> ->]).
  repeat (match goal with |- _ /\ _ => split end); try reflexivity; assumption.
Qed.

Ltac cnv_clean_cast :=
  repeat match goal with
  | Hcs : Cop.sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
      cbn [typeof Cop.sem_cast Cop.classify_cast] in Hcs;
      try (change Archi.ptr64 with false in Hcs); cbn in Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ =>
      cbn [typeof Cop.sem_cast Cop.classify_cast] in Hcs; inv Hcs
  end.

Ltac cnv_eval_nextpos :=
  match goal with He : eval_expr _ _ _ _ (Evar MS._nextPos _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._nextPos _) _ _ _ |- _ =>
      inv Hl;
      [ repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
        match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
      | repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd;
      try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end end.

(** Helper: on `m_w` with `bfl@0 = Vnullptr` (guaranteed by `op_find_floor_empty_partitions`),
    `AQB.air_qstep_after_wall_null` takes `if (floor == NULL)` immediately and writes ONLY
    `bm@64` with `y1` or `m->floorHeight` — leaving `px, py, pz, vx, vy, vz, act, floorHeight`
    AND all non-`bm` blocks intact when `y1 = py = floorHeight`! *)
