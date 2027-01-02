(* spine-root: JRB Star 3 0xA top-level linked assembly (residualized, 0 Admitted) *)
(* ========================================================================= *)
(* JRBTopAssembly.v -- Top-Down Assembly Skeleton for `JRB_STAR3_0xA_SPEC`   *)
(*                                                                           *)
(* Proves `jrb_star3_0xA_never_marked_done : JRBTopSpec.JRB_STAR3_0xA_SPEC`  *)
(* directly against the frozen 70-TU `JRBTopSpec.v` (Gate 6a clean!),        *)
(* isolating ALL remaining genuinely missing sub-lemmas as the exact finite  *)
(* checklist `Remaining_1` .. `Remaining_10` (see `REMAINING_CHECKLIST.md`). *)
(* NOTE: Not added to `_CoqProject` until `Remaining_1..10` reach 0 Admitted.*)
(* ========================================================================= *)

From Coq Require Import ZArith List Bool String Lia FunctionalExtensionality Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memdata Memory
  Globalenvs Ctypes Events Clight ClightBigstep.

From SM64.Generated Require
  mario level_update level_script object_list_processor save_file
  math_util interaction area surface_collision level_main_scripts game_init.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpEepromHardwareTrace OpInteractStar3Guard OpMarioGetCollidedObj
  OpUnified0xAInvariant OpJRBEntryAndWarps OpMarioHitboxSync OpInteractions
  OpTopInit70 OpTopMarioInputsPure OpTopLvlInitFull70A
  OpTopMarioGeoInputsA OpTopMarioGeoInputsF OpTopMarioGeoInputsG
  OpTopMarioGeoInputsK OpTopMarioGeoInputsL
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFile40OnFull70
  OpTopSaveCollapse70 OpTopSaveCollapse70C OpTopSaveCollapse70D
  OpTopROTables70 OpTopUpdObjWire8 OpTopActionClosureRawA.

Local Open Scope Z_scope.
Local Ltac ident_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

(* ========================================================================= *)
(* 1. Proved Pure-Byte Power-On & Controller DMA Hygiene Bridges             *)
(* ========================================================================= *)

Lemma top_spec_mem_no_blk_from_1byte :
  forall b0 m',
    (forall b o mv, Mem.loadbytes m' b o 1 = Some [mv] ->
       match mv with Fragment (Vptr bp _) _ _ => bp <> b0 | _ => True end) ->
    spec_mem_no_blk b0 m'.
Proof.
  intros b0 m' H1 b ofs n bytes mv Hlb Hin; destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m' b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bytes)
    by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & Ecat).
  assert (Hb2' : Mem.loadbytes m' b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2)
    by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia)) as (bm & b3 & Hbm & _ & Ecat2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
  destruct bm as [| m0 [|]]; cbn in Lm; try lia.
  assert (Em0 : nth k bytes Undef = m0)
    by (rewrite Ecat, Ecat2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity).
  rewrite Em0; eapply H1; exact Hbm.
Qed.

Lemma top_loadbytes_1_unchanged_rev :
  forall P m m' b o mv,
    Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> P b o ->
    Mem.loadbytes m' b o 1 = Some [mv] -> Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'.
  assert (Hrp' : Mem.range_perm m' b o (o + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hlb').
  assert (Hvb : Mem.valid_block m b)
    by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hrp : Mem.range_perm m b o (o + 1) Cur Readable)
    by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia)))).
  destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb].
  assert (Hlb2 : Mem.loadbytes m' b o 1 = Some bs)
    by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
  rewrite Hlb' in Hlb2; inv Hlb2; exact Hlb.
Qed.

Lemma top_load_unchanged_rev :
  forall P ch m m' b o v,
    Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> (forall x, P b x) ->
    Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v.
Proof.
  intros P ch m m' b o v Hu Enb HP Hl'.
  pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hrp' Hal].
  assert (Hpos : size_chunk ch > 0) by apply size_chunk_pos.
  assert (Hvb : Mem.valid_block m b)
    by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hva : Mem.valid_access m ch b o Readable)
    by (split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (HP x) Hvb) (Hrp' x Hx)) | exact Hal]).
  destruct (Mem.valid_access_load _ _ _ _ Hva) as [v0 Hl].
  assert (Hl2 : Mem.load ch m' b o = Some v0)
    by (eapply Mem.load_unchanged_on; [exact Hu | intros x _; exact (HP x) | exact Hl]).
  rewrite Hl' in Hl2; inv Hl2; exact Hl.
Qed.

Lemma jrb_top_base_ram_star3_and_noblk :
  forall b_save m_init m0 eep0,
    spec_eeprom_jrb_star3_bit0 eep0 ->
    Mem.unchanged_on (fun b ofs => b <> b_save \/ ofs < 0 \/ 512 <= ofs) m_init m0 ->
    Mem.nextblock m0 = Mem.nextblock m_init ->
    (forall ofs, 0 <= ofs < 512 -> Mem.loadbytes m0 b_save ofs 1 = Some [Byte (eep0 ofs)]) ->
    spec_all4_jrb_star3_bit0 b_save m0 /\
    (forall b0, Mem.valid_block m_init b0 -> Mem.valid_block m0 b0) /\
    (forall b0, spec_mem_no_blk b0 m_init -> spec_mem_no_blk b0 m0).
Proof.
  intros b_save m_init m0 eep0 Heep Hunch Enb Hram.
  split; [exact (eep_power_on_ram_implies_ram_star3_bit0 b_save m0 eep0 Heep Hram) |].
  split; [intros b0 Hvb; unfold Mem.valid_block in *; rewrite Enb; exact Hvb |].
  intros b0 Hnb; apply top_spec_mem_no_blk_from_1byte; intros b o mv Hlb'.
  destruct (peq b b_save) as [-> | Hne].
  - destruct (Z_le_gt_dec 0 o) as [Hlo | Hlo]; [destruct (Z_lt_ge_dec o 512) as [Hhi | Hhi] |].
    + rewrite (Hram o (conj Hlo Hhi)) in Hlb'; inv Hlb'; exact I.
    + eapply Hnb; [exact (top_loadbytes_1_unchanged_rev _ _ _ _ o _ Hunch Enb (or_intror (or_intror (Z.ge_le _ _ Hhi))) Hlb') | left; reflexivity].
    + eapply Hnb; [exact (top_loadbytes_1_unchanged_rev _ _ _ _ o _ Hunch Enb (or_intror (or_introl (Z.gt_lt _ _ Hlo))) Hlb') | left; reflexivity].
  - eapply Hnb; [exact (top_loadbytes_1_unchanged_rev _ _ _ _ o _ Hunch Enb (or_introl Hne) Hlb') | left; reflexivity].
Qed.

Lemma jrb_top_ctrl_dma_preserves_hygiene :
  forall b_save b_ctrl m m_in,
    b_ctrl <> b_save -> Mem.unchanged_on (fun b _ => b <> b_ctrl) m m_in ->
    Mem.nextblock m_in = Mem.nextblock m ->
    (forall ofs bs, Mem.loadbytes m_in b_ctrl ofs 1 = Some bs ->
       Mem.loadbytes m b_ctrl ofs 1 <> Some bs -> exists b : byte, bs = [Byte b]) ->
    (forall b0, Mem.valid_block m b0 -> Mem.valid_block m_in b0) /\
    (forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m_in) /\
    (spec_all4_jrb_star3_bit0 b_save m -> spec_all4_jrb_star3_bit0 b_save m_in).
Proof.
  intros b_save b_ctrl m m_in Hne Hunch Enb Hdiff.
  split; [intros b0 Hvb; unfold Mem.valid_block in *; rewrite Enb; exact Hvb |].
  split.
  - intros b0 Hnb; apply top_spec_mem_no_blk_from_1byte; intros b o mv Hlb'.
    destruct (peq b b_ctrl) as [-> | Hneb].
    + destruct (classic (Mem.loadbytes m b_ctrl o 1 = Some [mv])) as [Eeq | Eneq];
        [eapply Hnb; [exact Eeq | left; reflexivity] | destruct (Hdiff o [mv] Hlb' Eneq) as [by0 Eby]; inv Eby; exact I].
    + eapply Hnb; [exact (top_loadbytes_1_unchanged_rev _ _ _ _ o _ Hunch Enb Hneb Hlb') | left; reflexivity].
  - intros Hall fi cp Hfi Hcp; destruct (Hall fi cp Hfi Hcp) as (sb & Hld & Hz).
    exists sb; split; [eapply Mem.load_unchanged_on; [exact Hunch | intros i _; exact (not_eq_sym Hne) | exact Hld] | exact Hz].
Qed.

(* ========================================================================= *)
(* 2. Global Frame Invariant `JRBTopFrameInv` & Proved Unchanged-On Lifting  *)
(* ========================================================================= *)

Record JRBGlobalBlocks : Type := mkJRBGlobalBlocks {
  gb_gm : block; gb_bm : block; gb_cur : block; gb_mobj : block; gb_pool : block;
  gb_save : block; gb_ctrl : block; gb_main : block;
  gb_collect : block; gb_set_sf : block; gb_ew : block; gb_sin : block;
  gb_sfn : block; gb_crs : block; gb_lvl : block; gb_area : block; gb_camcoll : block;
  gb_dbg : block;
  gb_tbl_crs : block; gb_tbl_int : block; gb_tbl_ls : block
}.

Definition JRBGlobalBlocksMatch (ge : genv) (g : JRBGlobalBlocks) : Prop :=
  Genv.find_symbol ge mario._gMarioState = Some (gb_gm g) /\
  Genv.find_symbol ge object_list_processor._gMarioStates = Some (gb_bm g) /\
  Genv.find_symbol ge object_list_processor._gCurrentObject = Some (gb_cur g) /\
  Genv.find_symbol ge object_list_processor._gMarioObject = Some (gb_mobj g) /\
  Genv.find_symbol ge object_list_processor._gObjectPool = Some (gb_pool g) /\
  Genv.find_symbol ge save_file._gSaveBuffer = Some (gb_save g) /\
  Genv.find_symbol ge mario._gControllers = Some (gb_ctrl g) /\
  Genv.find_symbol ge level_main_scripts._level_main_scripts_entry = Some (gb_main g) /\
  Genv.find_symbol ge save_file._save_file_collect_star_or_key = Some (gb_collect g) /\
  Genv.find_symbol ge save_file._save_file_set_star_flags = Some (gb_set_sf g) /\
  Genv.find_symbol ge save_file._osEepromLongWrite = Some (gb_ew g) /\
  Genv.find_symbol ge math_util._gSineTable = Some (gb_sin g) /\
  Genv.find_symbol ge area._gCurrSaveFileNum = Some (gb_sfn g) /\
  Genv.find_symbol ge area._gCurrCourseNum = Some (gb_crs g) /\
  Genv.find_symbol ge area._gCurrLevelNum = Some (gb_lvl g) /\
  Genv.find_symbol ge area._gCurrAreaIndex = Some (gb_area g) /\
  Genv.find_symbol ge surface_collision._gCheckingSurfaceCollisionsForCamera = Some (gb_camcoll g) /\
  Genv.find_symbol ge game_init._gShowDebugText = Some (gb_dbg g) /\
  Genv.find_symbol ge save_file._gLevelToCourseNumTable = Some (gb_tbl_crs g) /\
  Genv.find_symbol ge interaction._sInteractionHandlers = Some (gb_tbl_int g) /\
  Genv.find_symbol ge level_script._LevelScriptJumpTable = Some (gb_tbl_ls g).

Definition JRBGlobalBoundsInv (g : JRBGlobalBlocks) (m : mem) : Prop :=
  (exists sfn, Mem.load Mint16signed m (gb_sfn g) 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) /\
  (exists crs lvl,
     Mem.load Mint16signed m (gb_crs g) 0 = Some (Vint crs) /\
     Mem.load Mint16signed m (gb_lvl g) 0 = Some (Vint lvl) /\
     0 <= Int.signed crs <= 25 /\ (Int.signed crs = 3 <-> Int.signed lvl = 12)) /\
  Mem.load Mint8signed m (gb_camcoll g) 0 = Some (Vint Int.zero) /\
  Mem.load Mint8signed m (gb_dbg g) 0 = Some (Vint Int.zero) /\
  (forall area_idx,
     Mem.load Mint16signed m (gb_area g) 0 = Some (Vint area_idx) ->
     Mem.load Mint16signed m (gb_crs g) 0 = Some (Vint (Int.repr 3)) ->
     Mem.load Mptr m (gb_bm g) 156 = Some (Vptr (gb_ctrl g) Ptrofs.zero)).

Definition JRBScriptAddrInv (ge : genv) (g : JRBGlobalBlocks) (addr : val) : Prop :=
  spec_val_no_blk (gb_save g) addr /\ spec_val_no_blk (gb_collect g) addr /\
  spec_val_no_blk (gb_set_sf g) addr /\ spec_val_no_blk (gb_ew g) addr /\
  spec_val_no_blk (gb_sin g) addr /\ exists b o, addr = Vptr b o /\ Genv.find_funct_ptr ge b = None.

Definition JRBA1ActiveInv (g : JRBGlobalBlocks) (m : mem) : Prop :=
  Mem.load Mint16signed m (gb_crs g) 0 = Some (Vint (Int.repr 3)) ->
  Mem.load Mint16signed m (gb_area g) 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m (gb_bm g) 12 = Some (Vint act) /\ R_noA_JRB_ext act) /\
  (exists py, Mem.load Mfloat32 m (gb_bm g) 64 = Some (Vsingle py) /\
     Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) /\
  (exists bmobj_p omobj istat,
     Mem.load Mptr m (gb_bm g) 136 = Some (Vptr bmobj_p omobj) /\
     bmobj_p = gb_pool g /\ bmobj_p <> gb_bm g /\ bmobj_p <> gb_ctrl g /\ bmobj_p <> gb_save g /\
     Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus /\
     (exists py_gfx, Mem.load Mfloat32 m bmobj_p (Ptrofs.unsigned omobj + 36) = Some (Vsingle py_gfx) /\
        Float32.cmp Clt py_gfx (Float32.of_int (Int.repr (-11100))) = false) /\
     Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\
     Int.and istat (Int.repr 19) = Int.zero) /\
  (exists s : OpUnified0xAInvariant.JRBUnifiedState,
     OpUnified0xAInvariant.us_mem s = m /\
     (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 ->
        OpUnified0xAInvariant.jrb_unified_invariant (gb_bm g) (gb_save g) (112 * fi + 56 * cp + 14) s)).

(** Exact JRB Star-3 (`starIndex = 2`) object-pool inventory invariant:
    - When `crs = 3 /\ area = 2` (or `crs = 3 /\ area <> 1`), ZERO active
      `INTERACT_STAR_OR_KEY (0x1000)` objects in `gObjectPool[0..240)` carry
      `starIndex = 2`.
    - When `crs = 3 /\ area = 1`, EVERY active `INTERACT_STAR_OR_KEY` object
      in `gObjectPool[0..240)` with `starIndex = 2` sits at the sole JRB Area 1
      Star-3 location `bhvTreasureChestsJRB`: `(-1800, -2500, -1700), r = 80, h = 50`. *)
Definition JRBPoolStar3Inv (g : JRBGlobalBlocks) (m : mem) : Prop :=
  Mem.load Mint16signed m (gb_crs g) 0 = Some (Vint (Int.repr 3)) ->
  forall (i : Z), 0 <= i < 240 ->
    let ofs := 608 * i in
    forall (af : int) (it bp : int),
      Mem.load Mint16signed m (gb_pool g) (ofs + 116) = Some (Vint af) ->
      af <> Int.zero ->
      Mem.load Mint32 m (gb_pool g) (ofs + 304) = Some (Vint it) ->
      Int.and it (Int.repr 4096) <> Int.zero ->
      Mem.load Mint32 m (gb_pool g) (ofs + 392) = Some (Vint bp) ->
      Int.signed (star_index_of bp) = 2 ->
      Mem.load Mint16signed m (gb_area g) 0 = Some (Vint (Int.repr 1)) /\
      Mem.load Mfloat32 m (gb_pool g) (ofs + 160) = Some (Vsingle (Float32.of_int (Int.repr (-1800)))) /\
      Mem.load Mfloat32 m (gb_pool g) (ofs + 164) = Some (Vsingle (Float32.of_int (Int.repr (-2500)))) /\
      Mem.load Mfloat32 m (gb_pool g) (ofs + 168) = Some (Vsingle (Float32.of_int (Int.repr (-1700)))) /\
      Mem.load Mfloat32 m (gb_pool g) (ofs + 412) = Some (Vsingle (Float32.of_int (Int.repr 80))) /\
      Mem.load Mfloat32 m (gb_pool g) (ofs + 416) = Some (Vsingle (Float32.of_int (Int.repr 50))).

Record JRBTopFrameInv (ge : genv) (g : JRBGlobalBlocks) (m_init m : mem) (eep : Z -> byte) (addr : val) : Prop := {
  tfi_vb_save   : Mem.valid_block m (gb_save g);
  tfi_nb_save   : spec_mem_no_blk (gb_save g) m;
  tfi_ram_star3 : spec_all4_jrb_star3_bit0 (gb_save g) m;
  tfi_eep_star3 : spec_eeprom_jrb_star3_bit0 eep;
  tfi_vb_col    : Mem.valid_block m (gb_collect g);
  tfi_nb_col    : spec_mem_no_blk (gb_collect g) m;
  tfi_vb_ssf    : Mem.valid_block m (gb_set_sf g);
  tfi_nb_ssf    : spec_mem_no_blk (gb_set_sf g) m;
  tfi_vb_ew     : Mem.valid_block m (gb_ew g);
  tfi_nb_ew     : spec_mem_no_blk (gb_ew g) m;
  tfi_vb_sin    : Mem.valid_block m (gb_sin g);
  tfi_nb_sin    : spec_mem_no_blk (gb_sin g) m;
  tfi_ro_tables :
    Mem.unchanged_on (fun b _ => b = gb_gm g \/ b = gb_sin g \/ b = gb_tbl_crs g \/ b = gb_tbl_int g \/ b = gb_tbl_ls g) m_init m;
  tfi_ro4_hyg   :
    forall b, In b [gb_gm g; gb_tbl_crs g; gb_tbl_int g; gb_tbl_ls g] ->
      Mem.valid_block m b /\ spec_mem_no_blk b m;
  tfi_bounds    : JRBGlobalBoundsInv g m;
  tfi_addr      : JRBScriptAddrInv ge g addr;
  tfi_a1_active : JRBA1ActiveInv g m;
  tfi_pool_s3   : JRBPoolStar3Inv g m
}.

Lemma jrb_top_unchanged_preserves_bounds_and_a1 :
  forall (P : block -> Z -> Prop) (b_excl : block) g m m',
    (b_excl = gb_save g \/ b_excl = gb_ctrl g) ->
    (forall b o, b <> b_excl -> P b o) ->
    Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m ->
    (forall o, P (gb_sfn g) o /\ P (gb_crs g) o /\ P (gb_lvl g) o /\
               P (gb_area g) o /\ P (gb_camcoll g) o /\ P (gb_dbg g) o /\ P (gb_bm g) o) ->
    spec_all4_jrb_star3_bit0 (gb_save g) m' ->
    JRBGlobalBoundsInv g m -> JRBA1ActiveInv g m ->
    JRBGlobalBoundsInv g m' /\ JRBA1ActiveInv g m'.
Proof.
  intros P b_excl g m m' Hexcl Hother Hu Enb HP Hst3 Hb Ha.
  assert (Hfwd : forall ch b o v, (forall x, P b x) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hp Hl; eapply Mem.load_unchanged_on; [exact Hu | intros x _; exact (Hp x) | exact Hl]).
  assert (Hrev : forall ch b o v, (forall x, P b x) -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v)
    by (intros ch b o v Hp Hl; exact (top_load_unchanged_rev P ch m m' b o v Hu Enb Hp Hl)).
  split.
  - destruct Hb as ((sfn & Lsfn & Hsfn) & (crs & lvl & Lcrs & Llvl & Hcrs & Hiff) & Lcam & Ldbg & Hmc); repeat split.
    + exists sfn; split; [apply Hfwd; [intro x; exact (proj1 (HP x)) | exact Lsfn] | exact Hsfn].
    + exists crs, lvl; repeat split;
        [ apply Hfwd; [intro x; exact (proj1 (proj2 (HP x))) | exact Lcrs]
        | apply Hfwd; [intro x; exact (proj1 (proj2 (proj2 (HP x)))) | exact Llvl]
        | lia | lia | exact (proj1 Hiff) | exact (proj2 Hiff) ].
    + apply Hfwd; [intro x; exact (proj1 (proj2 (proj2 (proj2 (proj2 (HP x)))))) | exact Lcam].
    + apply Hfwd; [intro x; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (HP x))))))) | exact Ldbg].
    + intros aidx La Lc; apply Hfwd; [intro x; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HP x))))))) |].
      apply (Hmc aidx); [apply Hrev; [intro x; exact (proj1 (proj2 (proj2 (proj2 (HP x))))) | exact La]
                        | apply Hrev; [intro x; exact (proj1 (proj2 (HP x))) | exact Lc]].
  - intros Lc La.
    assert (Lc0 : Mem.load Mint16signed m (gb_crs g) 0 = Some (Vint (Int.repr 3)))
      by (apply Hrev; [intro x; exact (proj1 (proj2 (HP x))) | exact Lc]).
    assert (La0 : Mem.load Mint16signed m (gb_area g) 0 = Some (Vint (Int.repr 1)))
      by (apply Hrev; [intro x; exact (proj1 (proj2 (proj2 (proj2 (HP x))))) | exact La]).
    destruct (Ha Lc0 La0) as ((act & Lact & HR) & (py & Lpy & Hpy) &
                              (bmobj_p & omobj & istat & Lmobj & Hpool_eq & Hnbm & Hnct & Hnsv & Hom_mod & (py_gfx & Lpyg & Hpyg) & List & Hist) &
                              (s & Hsm & Hinv_s)).
    assert (Pbm : forall x, P (gb_bm g) x) by (intro x; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HP x)))))))).
    assert (Pmobj : forall x, P bmobj_p x) by (intro x; apply Hother; destruct Hexcl as [-> | ->]; assumption).
    split; [exists act; split; [apply Hfwd; [exact Pbm | exact Lact] | exact HR] |].
    split; [exists py; split; [apply Hfwd; [exact Pbm | exact Lpy] | exact Hpy] |].
    split; [exists bmobj_p, omobj, istat; repeat split; try assumption;
            [apply Hfwd; [exact Pbm | exact Lmobj]
            | exists py_gfx; split; [apply Hfwd; [exact Pmobj | exact Lpyg] | exact Hpyg]
            | apply Hfwd; [exact Pmobj | exact List]] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s;
              us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s;
              us_region := us_region s; us_geff := us_geff s |}.
    split; [reflexivity |]; intros fi cp Hfi Hcp; destruct (Hinv_s fi cp Hfi Hcp) as (Hm & HR' & Hreg).
    destruct Hm as (L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _); rewrite Hsm in *.
    repeat split; try assumption; cbn in *; try (apply Hfwd; [exact Pbm | assumption]); exact (Hst3 fi cp Hfi Hcp).
Qed.

Lemma jrb_top_ctrl_dma_preserves_frame_inv :
  forall ge g m_init m m_in eep addr,
    JRBGlobalBlocksMatch ge g -> Mem.unchanged_on (fun b _ => b <> gb_ctrl g) m m_in ->
    Mem.nextblock m_in = Mem.nextblock m ->
    (forall ofs bs, Mem.loadbytes m_in (gb_ctrl g) ofs 1 = Some bs ->
       Mem.loadbytes m (gb_ctrl g) ofs 1 <> Some bs -> exists b : byte, bs = [Byte b]) ->
    JRBTopFrameInv ge g m_init m eep addr -> JRBTopFrameInv ge g m_init m_in eep addr.
Proof.
  intros ge g m_init m m_in eep addr Hgm Hunch Enb Hdiff Hinv.
  destruct Hgm as (Sgm & Sbm & _ & _ & Spool & Ssv & Sctrl & _ & _ & _ & _ & Ssin & Ssfn & Scrs & Slvl & Sarea & Scam & Sdbg & Stcrs & Stint & Stls).
  assert (Hne : forall id b, Genv.find_symbol ge id = Some b -> id <> mario._gControllers -> b <> gb_ctrl g)
    by (intros id b Hs Hid; eapply Genv.global_addresses_distinct; [exact Hid | exact Hs | exact Sctrl]).
  assert (Hctrl_sv : gb_ctrl g <> gb_save g) by (apply not_eq_sym; eapply Hne; [exact Ssv | ident_neq]).
  destruct (jrb_top_ctrl_dma_preserves_hygiene (gb_save g) (gb_ctrl g) m m_in Hctrl_sv Hunch Enb Hdiff) as (Hvb & Hnb & Hst3).
  destruct Hinv as [I1 I2 I3 I4 I5 I6 I7 I8 Iew1 Iew2 I9 I10 I11 Iro4 I12 I13 I14 I15]; pose proof (Hst3 I3) as Hst3'.
  destruct (jrb_top_unchanged_preserves_bounds_and_a1 _ (gb_ctrl g) g m m_in (or_intror eq_refl) (fun _ _ H => H) Hunch Enb
              (fun _ => conj (Hne _ _ Ssfn ltac:(ident_neq)) (conj (Hne _ _ Scrs ltac:(ident_neq))
                        (conj (Hne _ _ Slvl ltac:(ident_neq)) (conj (Hne _ _ Sarea ltac:(ident_neq))
                        (conj (Hne _ _ Scam ltac:(ident_neq)) (conj (Hne _ _ Sdbg ltac:(ident_neq))
                        (Hne _ _ Sbm ltac:(ident_neq))))))))
              Hst3' I12 I14) as [Hb' Ha'].
  assert (Hpool_nc : gb_pool g <> gb_ctrl g) by (eapply Genv.global_addresses_distinct; [| exact Spool | exact Sctrl]; ident_neq).
  constructor; try (apply Hvb; assumption); try (apply Hnb; assumption); try assumption.
  - eapply Mem.unchanged_on_trans; [exact I11 |].
    eapply Mem.unchanged_on_implies; [exact Hunch | intros b _ [-> | [-> | [-> | [-> | ->]]]] _];
      eapply Hne; try eassumption; ident_neq.
  - intros b Hin; destruct (Iro4 b Hin) as [Hv0 Hn0]; exact (conj (Hvb b Hv0) (Hnb b Hn0)).
  - intros Lc i Hi ofs af it bp Haf Lit Hit Lbp Hbp Hs3.
    pose proof (top_load_unchanged_rev (fun b _ => b <> gb_ctrl g) Mint16signed m m_in (gb_crs g) 0 _ Hunch Enb (fun _ => Hne _ _ Scrs ltac:(ident_neq)) Lc) as Lc0.
    pose proof (top_load_unchanged_rev (fun b _ => b <> gb_ctrl g) Mint16signed m m_in (gb_pool g) _ _ Hunch Enb (fun _ => Hpool_nc) Haf) as Haf0.
    pose proof (top_load_unchanged_rev (fun b _ => b <> gb_ctrl g) Mint32 m m_in (gb_pool g) _ _ Hunch Enb (fun _ => Hpool_nc) Hit) as Hit0.
    pose proof (top_load_unchanged_rev (fun b _ => b <> gb_ctrl g) Mint32 m m_in (gb_pool g) _ _ Hunch Enb (fun _ => Hpool_nc) Hbp) as Hbp0.
    destruct (I15 Lc0 i Hi af it bp Haf0 Lit Hit0 Lbp Hbp0 Hs3) as (La & Lx & Ly & Lz & Lr & Lh).
    exact (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hne _ _ Sarea ltac:(ident_neq)) La)
          (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hpool_nc) Lx)
          (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hpool_nc) Ly)
          (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hpool_nc) Lz)
          (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hpool_nc) Lr)
                (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunch (fun _ _ => Hpool_nc) Lh)))))).
Qed.

(* ========================================================================= *)
(* 3. DISCHARGED STUB `#1` (`Qed`) & REMAINING CHECKLIST (`Remaining_2..10`) *)
(* ========================================================================= *)

Lemma Remaining_1_InitMem_70TU_Invariants :
  forall lp b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main m_init,
    JRBLinkFull.jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) mario._gControllers = Some b_ctrl ->
    Genv.find_symbol (globalenv lp) level_main_scripts._level_main_scripts_entry = Some b_main ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    exists g : JRBGlobalBlocks,
      gb_gm g = b_gm /\ gb_bm g = bm /\ gb_cur g = b_cur /\ gb_mobj g = b_mobj /\
      gb_pool g = b_pool /\ gb_save g = b_save /\ gb_ctrl g = b_ctrl /\ gb_main g = b_main /\
      JRBGlobalBlocksMatch (globalenv lp) g /\
      Mem.valid_block m_init b_save /\ spec_mem_no_blk b_save m_init /\
      Mem.valid_block m_init (gb_collect g) /\ spec_mem_no_blk (gb_collect g) m_init /\
      Mem.valid_block m_init (gb_set_sf g) /\ spec_mem_no_blk (gb_set_sf g) m_init /\
      Mem.valid_block m_init (gb_ew g) /\ spec_mem_no_blk (gb_ew g) m_init /\
      Mem.valid_block m_init (gb_sin g) /\ spec_mem_no_blk (gb_sin g) m_init /\
      (forall b, In b [gb_gm g; gb_tbl_crs g; gb_tbl_int g; gb_tbl_ls g] ->
         Mem.valid_block m_init b /\ spec_mem_no_blk b m_init) /\
      JRBGlobalBoundsInv g m_init /\ JRBScriptAddrInv (globalenv lp) g (Vptr b_main Ptrofs.zero) /\
      JRBA1ActiveInv g m_init /\ JRBPoolStar3Inv g m_init.
Proof.
  intros lp b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main m_init
         H70 Sgm Sbm Scur Smobj Spool Ssv Sctrl Smain Hinit.
  destruct (OpTopInit70.op_top_init_70 lp b_save b_main m_init H70 Ssv Smain Hinit)
    as (b_collect & b_set_sf & b_sin & b_sfn & b_crs & b_lvl & b_area & b_camcoll &
        b_tbl_crs & b_tbl_int & b_tbl_ls &
        Scol & Sssf & Ssin & Ssfn & Scrs & Slvl & Sarea & Scam & Stcrs & Stint & Stls &
        Vsv & Nsv & Vcol & Ncol & Vssf & Nssf & Vsin & Nsin &
        Lsfn & Lcrs & Llvl & Lcam & Vmsv & Vmcol & Vmssf & Hff_none).
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & _ & (b_ew & Sew & _)).
  destruct (OpTopInit70.full70_init_mem_isolated_block lp m_init save_file._osEepromLongWrite b_ew
              H70 (or_intror (or_intror (or_intror (or_introl eq_refl)))) Sew Hinit) as [Vew New].
  destruct (OpTopLvlInitFull70A.full70_init_mem_ext_inv lp b_save b_ctrl m_init H70 Hinit) as (lg & Hlgm & Hlgi).
  destruct Hlgm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sdbg & _).
  pose proof (OpTopLvlInitFull70A.lui_dbgtxt_zero _ _ _ _ Hlgi) as Ldbg.
  assert (Vmew : spec_val_no_blk b_ew (Vptr b_main Ptrofs.zero))
    by (cbn; eapply Genv.global_addresses_distinct; [| exact Smain | exact Sew]; ident_neq).
  assert (Vmsin : spec_val_no_blk b_sin (Vptr b_main Ptrofs.zero))
    by (cbn; eapply Genv.global_addresses_distinct; [| exact Smain | exact Ssin]; ident_neq).
  pose proof full70_ro4_and_z4_no_init_addrof as Hni_ro4; rewrite forallb_forall in Hni_ro4.
  assert (Hro4_init : forall b, In b [b_gm; b_tbl_crs; b_tbl_int; b_tbl_ls] ->
            Mem.valid_block m_init b /\ spec_mem_no_blk b m_init).
  { intros b [<- | [<- | [<- | [<- | []]]]];
      [ exact (full70_init_mem_no_blk_of_no_init_addrof lp m_init mario._gMarioState b_gm H70 (Hni_ro4 _ ltac:(simpl; tauto)) Sgm Hinit)
      | exact (full70_init_mem_no_blk_of_no_init_addrof lp m_init save_file._gLevelToCourseNumTable b_tbl_crs H70 (Hni_ro4 _ ltac:(simpl; tauto)) Stcrs Hinit)
      | exact (full70_init_mem_no_blk_of_no_init_addrof lp m_init interaction._sInteractionHandlers b_tbl_int H70 (Hni_ro4 _ ltac:(simpl; tauto)) Stint Hinit)
      | exact (full70_init_mem_no_blk_of_no_init_addrof lp m_init level_script._LevelScriptJumpTable b_tbl_ls H70 (Hni_ro4 _ ltac:(simpl; tauto)) Stls Hinit) ]. }
  exists (mkJRBGlobalBlocks b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main
            b_collect b_set_sf b_ew b_sin b_sfn b_crs b_lvl b_area b_camcoll (lb_dbgtxt lg)
            b_tbl_crs b_tbl_int b_tbl_ls).
  unfold JRBGlobalBlocksMatch, JRBGlobalBoundsInv, JRBScriptAddrInv, JRBA1ActiveInv;
    cbn [gb_gm gb_bm gb_cur gb_mobj gb_pool gb_save gb_ctrl gb_main
         gb_collect gb_set_sf gb_ew gb_sin gb_sfn gb_crs gb_lvl gb_area gb_camcoll gb_dbg
         gb_tbl_crs gb_tbl_int gb_tbl_ls].
  repeat split; try reflexivity; try assumption.
  - lazymatch goal with Hin : In ?bx _ |- _ => exact (proj1 (Hro4_init bx Hin)) end.
  - lazymatch goal with Hin : In ?bx _ |- _ => exact (proj2 (Hro4_init bx Hin)) end.
  - exists (Int.repr 1); split; [exact Lsfn | change (Int.signed (Int.repr 1)) with 1; lia].
  - exists Int.zero, (Int.repr 1); repeat split; try assumption;
      change (Int.signed Int.zero) with 0; change (Int.signed (Int.repr 1)) with 1; lia.
  - intros _ _ Lc; rewrite Lcrs in Lc; discriminate Lc.
  - exists b_main, Ptrofs.zero; split; [reflexivity | exact Hff_none].
  - rewrite Lcrs in *; discriminate.
  - rewrite Lcrs in *; discriminate.
  - rewrite Lcrs in *; discriminate.
  - rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
  - cbn [gb_crs] in *; rewrite Lcrs in *; discriminate.
Qed.

Lemma Remaining_2_SaveFile40_OnFull70_And_EraseCopy :
  forall lp g m_init m_in m' eep eep' addr t vres,
    JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    JRBTopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    ((exists fi : int, 0 <= Int.signed fi < 4 /\
        eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_erase) [Vint fi] t m' vres) \/
     (exists src dst : int, 0 <= Int.signed src < 4 /\ 0 <= Int.signed dst < 4 /\
        eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_copy) [Vint src; Vint dst] t m' vres)) ->
    JRBTopFrameInv (globalenv lp) g m_init m' eep' addr.
Proof.
  intros lp g m_init m_in m' eep eep' addr t vres H70 Hmatch Habi Hinit Hinv Htr Hcase.
  destruct (jrb_full70_find_save_globals lp H70) as ((b_sv0 & Ssv0) & (b_sfm & Ssfm) & (b_mmm & Smmm) & _).
  destruct Hmatch as (Sgm & Sbm & _ & _ & Spool & Ssv & Sctrl & _ & _ & _ & _ & Ssin & Ssfn & Scrs & Slvl & Sarea & Scam & Sdbg & Stcrs & Stint & Stls).
  assert (Hne : forall id1 b1 id2 b2,
            Genv.find_symbol (globalenv lp) id1 = Some b1 ->
            Genv.find_symbol (globalenv lp) id2 = Some b2 -> id1 <> id2 -> b1 <> b2)
    by (intros id1 b1 id2 b2 H1 H2 Hneq; eapply Genv.global_addresses_distinct; [exact Hneq | exact H1 | exact H2]).
  assert (Hsfm_sv : b_sfm <> gb_save g) by (eapply Hne; [exact Ssfm | exact Ssv | ident_neq]).
  assert (Hmmm_sv : b_mmm <> gb_save g) by (eapply Hne; [exact Smmm | exact Ssv | ident_neq]).
  destruct Hinv as [I1 I2 I3 I4 I5 I6 I7 I8 Iew1 Iew2 I9 I10 I11 Iro4 I12 I13 I14 I15].
  pose proof (op_full70_erase_copy_preserves_sf70 lp (gb_save g) b_sfm b_mmm (gb_bm g) (gb_pool g)
                m_in m' eep eep' t vres H70 Habi Hsfm_sv Hmmm_sv I1 Ssv Ssfm Smmm I3 I4 Htr Hcase) as Hsf70.
  assert (Hvb_up : forall b, Mem.valid_block m_in b -> Mem.valid_block m' b)
    by (intros b Hvb; exact (Plt_Ple_trans _ _ _ Hvb (sfi_ple _ _ _ _ _ _ Hsf70))).
  assert (Hvb_sym : forall id b, Genv.find_symbol (globalenv lp) id = Some b -> Mem.valid_block m_in b).
  { intros id b Hs.
    assert (Hvb0 : Mem.valid_block m_init b)
      by (unfold Mem.valid_block; rewrite <- (Genv.init_mem_genv_next _ Hinit);
          exact (Genv.genv_symb_range (globalenv lp) id Hs)).
    exact (Plt_Ple_trans _ _ _ Hvb0 (Mem.unchanged_on_nextblock _ _ _ I11)). }
  assert (Hld_sym : forall id b ch ofs,
            Genv.find_symbol (globalenv lp) id = Some b ->
            id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> id <> save_file._gMainMenuDataModified ->
            Mem.load ch m' b ofs = Mem.load ch m_in b ofs)
    by (intros id b ch ofs Hs H1 H2 H3; eapply sf70_load_unchanged_both;
        [exact Hsf70 | eapply Hne; [exact Hs | exact Ssv | exact H1]
                     | eapply Hne; [exact Hs | exact Ssfm | exact H2]
                     | eapply Hne; [exact Hs | exact Smmm | exact H3]
                     | eapply Hvb_sym; exact Hs]).
  constructor.
  - exact (Hvb_up _ I1).
  - exact (sfi_noblk _ _ _ _ _ _ Hsf70 _ I2).
  - exact (sfi_st _ _ _ _ _ _ Hsf70).
  - exact (sfi_ep _ _ _ _ _ _ Hsf70).
  - exact (Hvb_up _ I5).
  - exact (sfi_noblk _ _ _ _ _ _ Hsf70 _ I6).
  - exact (Hvb_up _ I7).
  - exact (sfi_noblk _ _ _ _ _ _ Hsf70 _ I8).
  - exact (Hvb_up _ Iew1).
  - exact (sfi_noblk _ _ _ _ _ _ Hsf70 _ Iew2).
  - exact (Hvb_up _ I9).
  - exact (sfi_noblk _ _ _ _ _ _ Hsf70 _ I10).
  - eapply Mem.unchanged_on_trans; [exact I11 |].
    eapply Mem.unchanged_on_implies; [exact (sfi_u _ _ _ _ _ _ Hsf70) |].
    intros b o [-> | [-> | [-> | [-> | ->]]]] _; right; repeat split;
      eapply Hne; first [exact Sgm | exact Ssin | exact Stcrs | exact Stint | exact Stls | exact Ssv | exact Ssfm | exact Smmm | ident_neq].
  - intros b Hin; destruct (Iro4 b Hin) as [Hv0 Hn0]; exact (conj (Hvb_up b Hv0) (sfi_noblk _ _ _ _ _ _ Hsf70 b Hn0)).
  - destruct I12 as ((sfn & Lsfn & Hsfn) & (crs & lvl & Lcrs & Llvl & Hcrs & Hiff) & Lcam & Ldbg & Hmc); repeat split.
    + exists sfn; split; [rewrite (Hld_sym _ _ _ _ Ssfn ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Lsfn | exact Hsfn].
    + exists crs, lvl; repeat split;
        [ rewrite (Hld_sym _ _ _ _ Scrs ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Lcrs
        | rewrite (Hld_sym _ _ _ _ Slvl ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Llvl
        | lia | lia | exact (proj1 Hiff) | exact (proj2 Hiff) ].
    + rewrite (Hld_sym _ _ _ _ Scam ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Lcam.
    + rewrite (Hld_sym _ _ _ _ Sdbg ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Ldbg.
    + intros aidx La Lc; rewrite (Hld_sym _ _ _ _ Sbm ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)).
      rewrite (Hld_sym _ _ _ _ Sarea ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)) in La.
      rewrite (Hld_sym _ _ _ _ Scrs ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)) in Lc.
      exact (Hmc aidx La Lc).
  - exact I13.
  - intros Lc La.
    rewrite (Hld_sym _ _ _ _ Scrs ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)) in Lc.
    rewrite (Hld_sym _ _ _ _ Sarea ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)) in La.
    destruct (I14 Lc La) as ((act & Lact & HR) & (py & Lpy & Hpy) &
                             (bmobj_p & omobj & istat & Lmobj & Hpeq & Hnbm & Hnct & Hnsv & Hom_mod & (py_gfx & Lpyg & Hpyg) & List & Hist) &
                             (s & Hsm & Hinv_s)).
    assert (Lbm : forall ch o, Mem.load ch m' (gb_bm g) o = Mem.load ch m_in (gb_bm g) o)
      by (intros ch o; exact (Hld_sym _ _ ch o Sbm ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq))).
    split; [exists act; split; [rewrite Lbm; exact Lact | exact HR] |].
    split; [exists py; split; [rewrite Lbm; exact Lpy | exact Hpy] |].
    split; [exists bmobj_p, omobj, istat; repeat split; try assumption;
            [rewrite Lbm; exact Lmobj
            | exists py_gfx; split; [subst bmobj_p; rewrite (Hld_sym _ _ _ _ Spool ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact Lpyg | exact Hpyg]
            | subst bmobj_p; rewrite (Hld_sym _ _ _ _ Spool ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact List] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s;
              us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s;
              us_region := us_region s; us_geff := us_geff s |}.
    split; [reflexivity |]; intros fi cp Hfi Hcp; destruct (Hinv_s fi cp Hfi Hcp) as (Hm & HR' & Hreg).
    destruct Hm as (L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _); rewrite Hsm in *.
    repeat split; try assumption; cbn in *; try (rewrite Lbm; assumption); exact (sfi_st _ _ _ _ _ _ Hsf70 fi cp Hfi Hcp).
  - intros Lc i Hi ofs af it bp Laf Haf Lit Hit Lbp Hbp.
    assert (Lpool : forall ch o, Mem.load ch m' (gb_pool g) o = Mem.load ch m_in (gb_pool g) o)
      by (intros ch o; exact (Hld_sym _ _ ch o Spool ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq))).
    rewrite (Hld_sym _ _ _ _ Scrs ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)) in Lc.
    rewrite !Lpool in Laf, Lit, Lbp.
    destruct (I15 Lc i Hi af it bp Laf Haf Lit Hit Lbp Hbp) as (La & Lx & Ly & Lz & Lr & Lh).
    repeat split;
      [ rewrite (Hld_sym _ _ _ _ Sarea ltac:(ident_neq) ltac:(ident_neq) ltac:(ident_neq)); exact La
      | rewrite Lpool; exact Lx | rewrite Lpool; exact Ly
      | rewrite Lpool; exact Lz | rewrite Lpool; exact Lr | rewrite Lpool; exact Lh ].
Qed.

Definition Full70SaveCollapseHyp (lp : Clight.program) (g : JRBGlobalBlocks) (m_init : mem) : Prop :=
  forall bf fd vargs m_in m' eep eep' addr t vres,
    Genv.find_funct_ptr (globalenv lp) bf = Some fd -> bf <> gb_ew g ->
    JRBTopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    Forall (spec_val_no_blk (gb_save g)) vargs -> Forall (spec_val_no_blk (gb_collect g)) vargs ->
    Forall (spec_val_no_blk (gb_set_sf g)) vargs -> Forall (spec_val_no_blk (gb_ew g)) vargs ->
    eval_funcall_save_safe_70 lp (gb_save g) m_in fd vargs t m' vres ->
    Mem.valid_block m' (gb_save g) /\ spec_mem_no_blk (gb_save g) m' /\ spec_val_no_blk (gb_save g) vres /\
    Mem.valid_block m' (gb_collect g) /\ spec_mem_no_blk (gb_collect g) m' /\ spec_val_no_blk (gb_collect g) vres /\
    Mem.valid_block m' (gb_set_sf g) /\ spec_mem_no_blk (gb_set_sf g) m' /\ spec_val_no_blk (gb_set_sf g) vres /\
    Mem.valid_block m' (gb_ew g) /\ spec_mem_no_blk (gb_ew g) m' /\ spec_val_no_blk (gb_ew g) vres /\
    spec_all4_jrb_star3_bit0 (gb_save g) m' /\ spec_eeprom_jrb_star3_bit0 eep'.

Lemma Remaining_3_Full70_CallGraph_And_Eeprom_SaveCollapse :
  forall lp g m_init, JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) -> Full70SaveCollapseHyp lp g m_init.
Proof.
  intros lp g m_init H70 Hmatch Habi bf fd vargs m_in m' eep eep' addr t vres Hff Hne Hinv Htr Hs Hc Hsf Hew Hfss.
  destruct Hmatch as (_ & _ & _ & _ & _ & Ssv & _ & _ & Scol & Sssf & Sew & _).
  destruct Hinv as [I1 I2 I3 I4 I5 I6 I7 I8 Iew1 Iew2 _ _ _ _ _ _ _ _].
  exact (op_full70_eval_funcall_save_collapse_guarded lp (gb_save g) (gb_bm g) (gb_pool g)
           (gb_collect g) (gb_set_sf g) (gb_ew g) H70 Habi Ssv Scol Sssf Sew
           bf fd vargs m_in m' eep eep' t vres Hff Hne Hfss
           I1 I2 Hs I5 I6 Hc I7 I8 Hsf Iew1 Iew2 Hew I3 I4 Htr).
Qed.

Definition UpdateMarioInputs0xAHyp (lp : Clight.program) (g : JRBGlobalBlocks) : Prop :=
  forall m_in m' t vres bd bp,
    Mem.load Mint16unsigned m_in (gb_ctrl g) 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in (gb_ctrl g) 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Mem.load Mint16signed m_in (gb_crs g) 0 = Some (Vint (Int.repr 3)) ->
    Mem.load Mint16signed m_in (gb_area g) 0 = Some (Vint (Int.repr 1)) ->
    (exists b_env,
       Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env /\
       OpTopMarioInputsPure.env_regions_no_poison_gas m_in b_env /\
       (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> gb_bm g) /\
       (forall id b_w b_er o_er,
          In id (tmi_geo_write_globals ++ tmi_audio_write_globals) ->
          Genv.find_symbol (globalenv lp) id = Some b_w ->
          Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_w <> b_er)) ->
    Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m_in) ->
    JRBGlobalBoundsInv g m_in -> JRBA1ActiveInv g m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal mario.f_update_mario_inputs) [Vptr (gb_bm g) Ptrofs.zero] t m' vres ->
    exists inp, Mem.load Mint16unsigned m' (gb_bm g) 2 = Some (Vint inp) /\
      Int.and inp (Int.repr 130) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.

Lemma Remaining_4_UpdateMarioInputs_Hardware0xA_And_Hazards :
  forall lp g, JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) -> UpdateMarioInputs0xAHyp lp g.
Proof.
  intros lp g H70 Hmatch _ m_in m' t vres bd bp Hbd Hbp Hbd0 Hbp0 Lcrs Larea
    (b_env & Senv & Hgas & Henv_disj & Her_disj) Hple Hbnd Ha1 Hcall.
  destruct Hmatch as (_ & Sbm & _ & _ & Spool & _ & Sctrl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sdbg & _ & _ & _).
  destruct Hbnd as (_ & _ & _ & Ldbg & Hmc).
  pose proof (Hmc _ Larea Lcrs) as Hctrl.
  destruct (Ha1 Lcrs Larea) as (_ & Hpy & (bmobj_p & omobj & istat & Hmo & -> & Hmo_ne & _ & _ & Hom_mod & Hpy_gfx & Histat & Histat0) & _).
  assert (Hbc_ne : gb_ctrl g <> gb_bm g)
    by (eapply Genv.global_addresses_distinct; [| exact Sctrl | exact Sbm]; ident_neq).
  assert (Henv_ne : b_env <> gb_bm g)
    by (eapply Genv.global_addresses_distinct; [| exact Senv | exact Sbm]; ident_neq).
  assert (Hdbg_ne : gb_dbg g <> gb_bm g)
    by (eapply Genv.global_addresses_distinct; [| exact Sdbg | exact Sbm]; ident_neq).
  assert (Hcam_disj : forall b_cam, Genv.find_symbol (globalenv lp) mario._gCameraMovementFlags = Some b_cam ->
            b_cam <> gb_bm g /\ b_cam <> gb_pool g)
    by (intros b_cam Scam; split; [eapply Genv.global_addresses_distinct; [| exact Scam | exact Sbm]; ident_neq
                                 | eapply Genv.global_addresses_distinct; [| exact Scam | exact Spool]; ident_neq]).
  pose proof (tmi_geo_all_globals_disj_from_syms (globalenv lp) m_in (gb_bm g) (gb_dbg g) (gb_pool g) b_env
                Sbm Sdbg Spool Senv Her_disj) as Hall_gd.
  exact (tmi_update_mario_inputs_0xA_and_hazards_exact
           lp (gb_bm g) (gb_ctrl g) b_env (gb_dbg g) (gb_pool g) omobj bd bp istat m_in m' t vres
           H70 Hbc_ne Henv_ne Hdbg_ne Hmo_ne Hcam_disj Hctrl Hbd Hbp Hbd0 Hbp0
           Senv Hgas Henv_disj Sdbg Ldbg Hpy Hmo Hom_mod Histat Histat0 Hpy_gfx Hall_gd Hple Hcall).
Qed.

Definition ExecMarioAction0xAClosureHyp (lp : Clight.program) (g : JRBGlobalBlocks) : Prop :=
  forall m_in m' t vres bmobj_p omobj, UpdateMarioInputs0xAHyp lp g -> JRBGlobalBoundsInv g m_in -> JRBA1ActiveInv g m_in ->
    Mem.load Mptr m_in (gb_bm g) 136 = Some (Vptr bmobj_p omobj) ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr bmobj_p omobj] t m' vres ->
    exists act', Mem.load Mint32 m' (gb_bm g) 12 = Some (Vint act') /\ R_noA_JRB_ext act'.

Definition Residual_5_ExecuteMarioAction_Raw_0xA_Closure : Prop :=
  forall lp g, JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) -> ExecMarioAction0xAClosureHyp lp g.

Definition ExecMarioActionRegionHyp (lp : Clight.program) (g : JRBGlobalBlocks) : Prop :=
  forall m_in m' t vres bmobj_p omobj, ExecMarioAction0xAClosureHyp lp g -> JRBGlobalBoundsInv g m_in -> JRBA1ActiveInv g m_in ->
    Mem.load Mptr m_in (gb_bm g) 136 = Some (Vptr bmobj_p omobj) ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr bmobj_p omobj] t m' vres ->
    JRBA1ActiveInv g m'.

Definition Residual_6_ExecuteMarioAction_To_ClightRegionStep : Prop :=
  forall lp g, JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) -> ExecMarioActionRegionHyp lp g.

Definition UpdateObjectsPartitionAndFrameHyp (lp : Clight.program) (g : JRBGlobalBlocks) : Prop :=
  forall m_in m' t vres, ExecMarioActionRegionHyp lp g -> JRBGlobalBoundsInv g m_in -> JRBA1ActiveInv g m_in ->
    JRBPoolStar3Inv g m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    JRBA1ActiveInv g m' /\ JRBGlobalBoundsInv g m' /\ JRBPoolStar3Inv g m'.

Definition Residual_7_JRBA1_SurfacePartition_And_DynamicObjects : Prop :=
  forall lp g, JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) -> UpdateObjectsPartitionAndFrameHyp lp g.

Definition UpdateObjectsStepHyp (lp : Clight.program) (g : JRBGlobalBlocks) (m_init : mem) : Prop :=
  forall m_in m' eep eep' addr t vres bd bp,
    Mem.load Mint16unsigned m_in (gb_ctrl g) 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in (gb_ctrl g) 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    JRBTopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    JRBTopFrameInv (globalenv lp) g m_init m' eep' addr.

Definition Residual_8_JRBA1_Star3_Collision_And_UpdateObjects_Step : Prop :=
  forall lp g m_init,
    JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Full70SaveCollapseHyp lp g m_init -> UpdateMarioInputs0xAHyp lp g ->
    ExecMarioAction0xAClosureHyp lp g -> ExecMarioActionRegionHyp lp g ->
    UpdateObjectsPartitionAndFrameHyp lp g -> UpdateObjectsStepHyp lp g m_init.

Definition LvlInitOrUpdateStepHyp (lp : Clight.program) (g : JRBGlobalBlocks) (m_init : mem) : Prop :=
  forall io_arg unused m_in m' eep eep' addr t vres bd bp,
    Mem.load Mint16unsigned m_in (gb_ctrl g) 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in (gb_ctrl g) 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    JRBTopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_lvl_init_or_update) [Vint io_arg; unused] t m' vres ->
    JRBTopFrameInv (globalenv lp) g m_init m' eep' addr.

Definition Residual_9_LvlInitOrUpdate_Step : Prop :=
  forall lp g m_init,
    JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Full70SaveCollapseHyp lp g m_init -> UpdateObjectsStepHyp lp g m_init -> LvlInitOrUpdateStepHyp lp g m_init.

Definition Residual_10_LevelScriptExecute_Step : Prop :=
  forall lp g m_init m_in m' eep eep' addr addr' t bd bp,
    JRBLinkFull.jrb_linked_full_70 lp -> JRBGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g) ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Full70SaveCollapseHyp lp g m_init -> LvlInitOrUpdateStepHyp lp g m_init ->
    Mem.load Mint16unsigned m_in (gb_ctrl g) 16 = Some (Vint bd) ->
    Mem.load Mint16unsigned m_in (gb_ctrl g) 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    JRBTopFrameInv (globalenv lp) g m_init m_in eep addr -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal level_script.f_level_script_execute) [addr] t m' addr' ->
    JRBTopFrameInv (globalenv lp) g m_init m' eep' addr'.

(* ========================================================================= *)
(* 4. TOP-LEVEL ASSEMBLY THEOREM (`Qed`, 0 Admitted, Explicit Residuals)     *)
(* ========================================================================= *)

Theorem jrb_star3_0xA_never_marked_done_residual :
  Residual_5_ExecuteMarioAction_Raw_0xA_Closure ->
  Residual_6_ExecuteMarioAction_To_ClightRegionStep ->
  Residual_7_JRBA1_SurfacePartition_And_DynamicObjects ->
  Residual_8_JRBA1_Star3_Collision_And_UpdateObjects_Step ->
  Residual_9_LvlInitOrUpdate_Step ->
  Residual_10_LevelScriptExecute_Step ->
  JRBTopSpec.JRB_STAR3_0xA_SPEC.
Proof.
  intros Hres5 Hres6 Hres7 Hres8 Hres9 Hres10.
  unfold JRBTopSpec.JRB_STAR3_0xA_SPEC.
  intros lp b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main m_init mems eeps addrs n
         Hlink Hgm Hbm Hcur Hmobj Hpool Hsv Hctrl Hmain Habi
         Hinit Heep0 Hunch0 Enb0 Hram0 Haddr0 Hsteps.
  destruct (Remaining_1_InitMem_70TU_Invariants
              lp b_gm bm b_cur b_mobj b_pool b_save b_ctrl b_main m_init
              Hlink Hgm Hbm Hcur Hmobj Hpool Hsv Hctrl Hmain Hinit)
    as (g & Egm & Ebm & Ecur & Emobj & Epool & Esv & Ectrl & Emain & Hmatch &
        Hvbs & Hnbs & Hvbc & Hnbc & Hvbssf & Hnbssf & Hvbew & Hnbew & Hvbsin & Hnbsin & Hro40 & Hbnd0 & Hadr0 & Ha10 & Hps30).
  assert (Habi_g : spec_extcall_abi_ok (globalenv lp) (gb_save g) (gb_bm g) (gb_pool g))
    by (rewrite Esv, Ebm, Epool; exact Habi).
  pose proof (Remaining_3_Full70_CallGraph_And_Eeprom_SaveCollapse lp g m_init Hlink Hmatch Habi_g) as Hcol3.
  pose proof (Remaining_4_UpdateMarioInputs_Hardware0xA_And_Hazards lp g Hlink Hmatch Habi_g) as Hin4.
  pose proof (Hres5 lp g Hlink Hmatch Habi_g) as Hact5.
  pose proof (Hres6 lp g Hlink Hmatch Habi_g) as Hreg6.
  pose proof (Hres7 lp g Hlink Hmatch Habi_g) as Hpart7.
  pose proof (Hres8 lp g m_init Hlink Hmatch Habi_g Hinit Hcol3 Hin4 Hact5 Hreg6 Hpart7) as Hupd8.
  pose proof (Hres9 lp g m_init Hlink Hmatch Habi_g Hinit Hcol3 Hupd8) as Hlvl9.
  destruct (jrb_top_base_ram_star3_and_noblk b_save m_init (mems 0%nat) (eeps 0%nat)
              Heep0 Hunch0 Enb0 Hram0) as (Hram0_st3 & Hvb0 & Hnb0).
  assert (Hinv0 : JRBTopFrameInv (globalenv lp) g m_init (mems 0%nat) (eeps 0%nat) (addrs 0%nat)).
  { destruct Hmatch as (Sgm & Sbm & _ & _ & _ & Ssv & _ & _ & _ & _ & _ & Ssin & Ssfn & Scrs & Slvl & Sarea & Scam & Sdbg & Stcrs & Stint & Stls).
    assert (Hne_sv : forall id b, Genv.find_symbol (globalenv lp) id = Some b ->
              id <> save_file._gSaveBuffer -> b <> b_save)
      by (intros id b Hs Hid; rewrite <- Esv; eapply Genv.global_addresses_distinct; [exact Hid | exact Hs | exact Ssv]).
    assert (Hst3_g : spec_all4_jrb_star3_bit0 (gb_save g) (mems 0%nat)) by (rewrite Esv; exact Hram0_st3).
    assert (Hother0 : forall b o, b <> gb_save g -> b <> b_save \/ o < 0 \/ 512 <= o)
      by (intros b o H; left; rewrite <- Esv; exact H).
    destruct (jrb_top_unchanged_preserves_bounds_and_a1 _ (gb_save g) g m_init (mems 0%nat)
                (or_introl eq_refl) Hother0 Hunch0 Enb0
                (fun _ => conj (or_introl (Hne_sv _ _ Ssfn ltac:(ident_neq)))
                          (conj (or_introl (Hne_sv _ _ Scrs ltac:(ident_neq)))
                          (conj (or_introl (Hne_sv _ _ Slvl ltac:(ident_neq)))
                          (conj (or_introl (Hne_sv _ _ Sarea ltac:(ident_neq)))
                          (conj (or_introl (Hne_sv _ _ Scam ltac:(ident_neq)))
                          (conj (or_introl (Hne_sv _ _ Sdbg ltac:(ident_neq)))
                                (or_introl (Hne_sv _ _ Sbm ltac:(ident_neq)))))))))
                Hst3_g Hbnd0 Ha10) as [Hb0' Ha0'].
    constructor; try (rewrite Esv; apply Hvb0; assumption); try (rewrite Esv; apply Hnb0; assumption);
      try (apply Hvb0; assumption); try (apply Hnb0; assumption); try assumption.
    - eapply Mem.unchanged_on_implies; [exact Hunch0 | intros b ofs [-> | [-> | [-> | [-> | ->]]]] _];
        left; eapply Hne_sv; try eassumption; ident_neq.
    - intros b Hin; destruct (Hro40 b Hin) as [Hv0 Hn0]; exact (conj (Hvb0 b Hv0) (Hnb0 b Hn0)).
    - rewrite Haddr0; exact Hadr0.
    - intros Lc i Hi af it bp Laf Haf Lit Hit Lbp Hbp.
      assert (Hcrs0 : Mem.load Mint16signed m_init (gb_crs g) 0 = Some (Vint (Int.repr 3)))
        by (exact (top_load_unchanged_rev _ _ m_init (mems 0%nat) (gb_crs g) 0 _ Hunch0 Enb0
                     (fun _ => or_introl (Hne_sv _ _ Scrs ltac:(ident_neq))) Lc)).
      destruct (OpTopInit70.op_top_init_70 lp b_save b_main m_init Hlink Hsv Hmain Hinit)
        as (_ & _ & _ & _ & b_crs0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Scrs0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lcrs0 & _);
        rewrite Scrs in Scrs0; injection Scrs0 as E0; rewrite <- E0 in Lcrs0; rewrite Lcrs0 in Hcrs0; discriminate Hcrs0. }
  assert (Hinv_n : JRBTopFrameInv (globalenv lp) g m_init (mems n) (eeps n) (addrs n)).
  { induction n as [| k IH]; [exact Hinv0 |].
    pose proof (IH (fun j Hj => Hsteps j (Nat.lt_lt_succ_r _ _ Hj))) as Hinv_k.
    destruct (Hsteps k (Nat.lt_succ_diag_r k))
      as (m_in & t & vres & Hunch_c & Enb_c & Hdiff_c & (bd & bp & Lbd & Lbp & Hbd & Hbp) & Heep_tr & Hstep).
    rewrite <- Ectrl in Hunch_c, Hdiff_c, Lbd, Lbp.
    pose proof (jrb_top_ctrl_dma_preserves_frame_inv
                  (globalenv lp) g m_init (mems k) m_in (eeps k) (addrs k)
                  Hmatch Hunch_c Enb_c Hdiff_c Hinv_k) as Hinv_in.
    destruct Hstep as [Hls | [Eaddr [Hlio | [Huo | [Her | Hcp]]]]].
    - exact (Hres10
               lp g m_init m_in (mems (S k)) (eeps k) (eeps (S k)) (addrs k) (addrs (S k)) t bd bp
               Hlink Hmatch Habi_g Hinit Hcol3 Hlvl9 Lbd Lbp Hbd Hbp Hinv_in Heep_tr Hls).
    - rewrite Eaddr; destruct Hlio as [io_arg Hfc].
      exact (Hlvl9 io_arg (Vint Int.zero) m_in (mems (S k)) (eeps k) (eeps (S k)) (addrs k) t vres bd bp
               Lbd Lbp Hbd Hbp Hinv_in Heep_tr Hfc).
    - rewrite Eaddr; exact (Hupd8 m_in (mems (S k)) (eeps k) (eeps (S k)) (addrs k) t vres bd bp
                              Lbd Lbp Hbd Hbp Hinv_in Heep_tr Huo).
    - rewrite Eaddr; exact (Remaining_2_SaveFile40_OnFull70_And_EraseCopy
                              lp g m_init m_in (mems (S k)) (eeps k) (eeps (S k)) (addrs k) t vres
                              Hlink Hmatch Habi_g Hinit Hinv_in Heep_tr (or_introl Her)).
    - rewrite Eaddr; exact (Remaining_2_SaveFile40_OnFull70_And_EraseCopy
                              lp g m_init m_in (mems (S k)) (eeps k) (eeps (S k)) (addrs k) t vres
                              Hlink Hmatch Habi_g Hinit Hinv_in Heep_tr (or_intror Hcp)). }
  rewrite <- Esv; exact (conj (tfi_ram_star3 _ _ _ _ _ _ Hinv_n) (tfi_eep_star3 _ _ _ _ _ _ Hinv_n)).
Qed.
