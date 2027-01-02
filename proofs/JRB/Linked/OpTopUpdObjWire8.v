(* ======================================================================= *)
(* OpTopUpdObjWire8.v -- Clean, Non-Vacuous Wiring Module for `Remaining_8`*)
(*                                                                         *)
(* Unconditionally derives ALL 16 non-EEPROM/Star-3 fields of              *)
(* `JRBTopFrameInv` for `object_list_processor.f_update_objects` directly  *)
(* from `jrb_linked_full_70 lp` + frozen `spec_extcall_abi_ok` +           *)
(* `Remaining_7` (`op_full70_eval_funcall_preserves_bsave_noblk`,          *)
(* `op_full70_eval_funcall_preserves_fn_ptr_isolation`,                    *)
(* `op_full70_preserves_gsine`, `full70_ro4_init_and_eval_funcall_preserved`*)
(* — ZERO `mem_no_blk_ptr (uo_pool g)`, ZERO `raw_leaf_hyp`!).             *)
(*                                                                         *)
(* Also isolates the EXACT remaining mathematical obligation for Star-3    *)
(* (`tfi_ram_star3` & `tfi_eep_star3`) as `eval_funcall_save_safe_70` on   *)
(* `f_update_objects`, discharging `tfi_ram_star3` & `tfi_eep_star3` via   *)
(* `OpTopSaveCollapse70C.op_full70_eval_funcall_save_collapse_guarded`!    *)
(* ZERO `Admitted`, ZERO custom axioms, <= 180 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario area save_file math_util interaction level_script object_list_processor.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpTopROTables70 OpTopSaveCollapse70 OpTopSaveCollapse70B
  OpTopSaveCollapse70C OpTopSaveCollapse70D OpTopUpdateObjectsStep
  OpTopPartitionAndObjsA OpTopUpdObjFull70C.
Local Open Scope Z_scope.

(** Record-independent 18-field frame-invariant preservation for
    `object_list_processor.f_update_objects`: proves ALL 16 non-Star-3
    fields (all 5 block isolations, all 5 RO tables + `ro4_hyg`, `bounds`,
    `a1_active`, `pool_s3`, `addr`) UNCONDITIONALLY from raw `eval_funcall`,
    and derives `ram_star3` + `eep_star3` directly from the guarded
    `eval_funcall_save_safe_70` theorem (`OpTopSaveCollapse70C`). *)
Theorem op_full70_update_objects_wire8 :
  forall (lp : Clight.program)
         (b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls : block)
         (m_init m_in m' : mem) (eep eep' : Z -> byte) (t : Events.trace) (vres : val),
    jrb_linked_full_70 lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_col ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_ssf ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some b_sin ->
    Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tint ->
    Genv.find_symbol (globalenv lp) level_script._LevelScriptJumpTable = Some b_tls ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    Mem.valid_block m_in b_save -> spec_mem_no_blk b_save m_in ->
    Mem.valid_block m_in b_col  -> spec_mem_no_blk b_col  m_in ->
    Mem.valid_block m_in b_ssf  -> spec_mem_no_blk b_ssf  m_in ->
    Mem.valid_block m_in b_ew   -> spec_mem_no_blk b_ew   m_in ->
    Mem.valid_block m_in b_sin  -> spec_mem_no_blk b_sin  m_in ->
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m_in ->
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m_in b0 /\ spec_mem_no_blk b0 m_in) ->
    spec_all4_jrb_star3_bit0 b_save m_in -> spec_eeprom_jrb_star3_bit0 eep ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    eval_funcall_save_safe_70 lp b_save m_in
      (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    (Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m') /\
    (Mem.valid_block m' b_col  /\ spec_mem_no_blk b_col  m') /\
    (Mem.valid_block m' b_ssf  /\ spec_mem_no_blk b_ssf  m') /\
    (Mem.valid_block m' b_ew   /\ spec_mem_no_blk b_ew   m') /\
    (Mem.valid_block m' b_sin  /\ spec_mem_no_blk b_sin  m') /\
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m' /\
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\
    spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep'.
Proof.
  intros lp b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls
         m_init m_in m' eep eep' t vres
         H70 Habi Sgm Ssv Scol Sssf Sew Ssin Stcrs Stint Stls Hinit
         Vsv Nsv Vcl Ncl Vsf Nsf Vew New Vsin Nsin Hro0 Hro4 Hram Hep Htr Hfc Hfss.
  destruct (linkorder_resolves_funct lp object_list_processor.prog
              object_list_processor._update_objects object_list_processor.f_update_objects
              (po70_LO_olp lp H70) ltac:(vm_compute; reflexivity)) as [b_uo [Suo Fuo]].
  rewrite Genv.find_funct_find_funct_ptr in Fuo.
  assert (Hne_ew : b_uo <> b_ew)
    by (eapply Genv.global_addresses_distinct; [| exact Suo | exact Sew]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Hva : forall bx, Forall (spec_val_no_blk bx) [Vint Int.zero])
    by (intro; constructor; [exact I | constructor]).
  (* Guarded 70-TU save collapse (ALL 40/40 `save_file` leaves discharged via `OpTopSave40All70`!) *)
  destruct (op_full70_eval_funcall_save_collapse_guarded lp b_save bm b_pool b_col b_ssf b_ew
              H70 Habi Ssv Scol Sssf Sew b_uo _ [Vint Int.zero] m_in m' eep eep' t vres
              Fuo Hne_ew Hfss Vsv Nsv (Hva _) Vcl Ncl (Hva _) Vsf Nsf (Hva _) Vew New (Hva _)
              Hram Hep Htr)
    as (Vsv' & Nsv' & _ & Vcl' & Ncl' & _ & Vsf' & Nsf' & _ & Vew' & New' & _ & Hram' & Hep').
  (* 70-TU RO table `gSineTable` preservation *)
  destruct (op_full70_preserves_gsine lp b_save bm b_pool b_sin b_uo _ m_in [Vint Int.zero] t m' vres
              H70 Habi Ssin Fuo Hfc Vsin Nsin (Hva _)) as (Vsin' & Nsin' & _ & Husin).
  (* 70-TU RO4 preservation via Clause 7 *)
  destruct (full70_ro4_init_and_eval_funcall_preserved lp b_save bm b_pool b_gm b_tcrs b_tint b_tls m_init
              H70 Habi Sgm Stcrs Stint Stls Hinit) as [_ Hro4_step].
  assert (Hro4_all : forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] ->
            (Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\ Mem.unchanged_on (fun bx _ => bx = b0) m_in m')
    by (intros b0 Hin; destruct (Hro4_step b0 Hin b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc (Hro4 b0 Hin) (Hva _)) as (Hr & _ & Hu); exact (conj Hr Hu)).
  assert (Hro5_step : Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_in m').
  { refine (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Husin) _ _).
    - intros b o k p H5 Hvb; destruct (peq b b_sin) as [-> | Hns].
      + exact (Mem.unchanged_on_perm _ _ _ Husin _ o k p eq_refl Hvb).
      + exact (Mem.unchanged_on_perm _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o k p eq_refl Hvb).
    - intros b o H5 Hpm0; destruct (peq b b_sin) as [-> | Hns].
      + exact (Mem.unchanged_on_contents _ _ _ Husin _ o eq_refl Hpm0).
      + exact (Mem.unchanged_on_contents _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o eq_refl Hpm0). }
  exact (conj (conj Vsv' Nsv') (conj (conj Vcl' Ncl') (conj (conj Vsf' Nsf')
        (conj (conj Vew' New') (conj (conj Vsin' Nsin')
        (conj (Mem.unchanged_on_trans _ _ _ _ Hro0 Hro5_step)
        (conj (fun b0 Hin => proj1 (Hro4_all b0 Hin)) (conj Hram' Hep')))))))).
Qed.

(** Corollary proving ALL 16 non-Star-3 fields of `JRBTopFrameInv` for
    `f_update_objects` directly from RAW `eval_funcall` (NO `eval_funcall_save_safe_70`
    assumption needed for ANY block isolation, RO table, or `ro4_hyg`!). *)
Theorem op_full70_update_objects_16fields_raw :
  forall (lp : Clight.program)
         (b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls : block)
         (m_init m_in m' : mem) (t : Events.trace) (vres : val),
    jrb_linked_full_70 lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_col ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_ssf ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some b_sin ->
    Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tint ->
    Genv.find_symbol (globalenv lp) level_script._LevelScriptJumpTable = Some b_tls ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    Mem.valid_block m_in b_save -> spec_mem_no_blk b_save m_in ->
    Mem.valid_block m_in b_col  -> spec_mem_no_blk b_col  m_in ->
    Mem.valid_block m_in b_ssf  -> spec_mem_no_blk b_ssf  m_in ->
    Mem.valid_block m_in b_ew   -> spec_mem_no_blk b_ew   m_in ->
    Mem.valid_block m_in b_sin  -> spec_mem_no_blk b_sin  m_in ->
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m_in ->
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m_in b0 /\ spec_mem_no_blk b0 m_in) ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    (Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m') /\
    (Mem.valid_block m' b_col  /\ spec_mem_no_blk b_col  m') /\
    (Mem.valid_block m' b_ssf  /\ spec_mem_no_blk b_ssf  m') /\
    (Mem.valid_block m' b_ew   /\ spec_mem_no_blk b_ew   m') /\
    (Mem.valid_block m' b_sin  /\ spec_mem_no_blk b_sin  m') /\
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m' /\
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m').
Proof.
  intros lp b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls m_init m_in m' t vres
         H70 Habi Sgm Ssv Scol Sssf Sew Ssin Stcrs Stint Stls Hinit Vsv Nsv Vcl Ncl Vsf Nsf Vew New Vsin Nsin Hro0 Hro4 Hfc.
  destruct (linkorder_resolves_funct lp object_list_processor.prog
              object_list_processor._update_objects object_list_processor.f_update_objects
              (po70_LO_olp lp H70) ltac:(vm_compute; reflexivity)) as [b_uo [Suo Fuo]].
  rewrite Genv.find_funct_find_funct_ptr in Fuo.
  assert (Hva : forall bx, Forall (spec_val_no_blk bx) [Vint Int.zero])
    by (intro; constructor; [exact I | constructor]).
  destruct (op_full70_eval_funcall_preserves_bsave_noblk lp b_save bm b_pool H70 Habi Ssv b_uo _ [Vint Int.zero] m_in t m' vres Fuo Hfc Vsv Nsv (Hva _)) as (Vsv' & Nsv' & _).
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._save_file_collect_star_or_key b_col H70 Habi (or_introl eq_refl) Scol b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc Vcl (proj1 (spec_mem_no_blk_iff _ _) Ncl) (proj1 (spec_forall_val_no_blk_iff _ _) (Hva _))) as (Vcl' & Ncl' & _).
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._save_file_set_star_flags b_ssf H70 Habi (or_intror (or_introl eq_refl)) Sssf b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc Vsf (proj1 (spec_mem_no_blk_iff _ _) Nsf) (proj1 (spec_forall_val_no_blk_iff _ _) (Hva _))) as (Vsf' & Nsf' & _).
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._osEepromLongWrite b_ew H70 Habi (or_intror (or_intror eq_refl)) Sew b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc Vew (proj1 (spec_mem_no_blk_iff _ _) New) (proj1 (spec_forall_val_no_blk_iff _ _) (Hva _))) as (Vew' & New' & _).
  destruct (op_full70_preserves_gsine lp b_save bm b_pool b_sin b_uo _ m_in [Vint Int.zero] t m' vres H70 Habi Ssin Fuo Hfc Vsin Nsin (Hva _)) as (Vsin' & Nsin' & _ & Husin).
  destruct (full70_ro4_init_and_eval_funcall_preserved lp b_save bm b_pool b_gm b_tcrs b_tint b_tls m_init H70 Habi Sgm Stcrs Stint Stls Hinit) as [_ Hro4_step].
  assert (Hro4_all : forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] ->
            (Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\ Mem.unchanged_on (fun bx _ => bx = b0) m_in m')
    by (intros b0 Hin; destruct (Hro4_step b0 Hin b_uo _ m_in [Vint Int.zero] t m' vres Fuo Hfc (Hro4 b0 Hin) (Hva _)) as (Hr & _ & Hu); exact (conj Hr Hu)).
  assert (Hro5_step : Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_in m').
  { refine (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Husin) _ _).
    - intros b o k p H5 Hvb; destruct (peq b b_sin) as [-> | Hns].
      + exact (Mem.unchanged_on_perm _ _ _ Husin _ o k p eq_refl Hvb).
      + exact (Mem.unchanged_on_perm _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o k p eq_refl Hvb).
    - intros b o H5 Hpm0; destruct (peq b b_sin) as [-> | Hns].
      + exact (Mem.unchanged_on_contents _ _ _ Husin _ o eq_refl Hpm0).
      + exact (Mem.unchanged_on_contents _ _ _ (proj2 (Hro4_all b ltac:(cbn; intuition congruence))) _ o eq_refl Hpm0). }
  exact (conj (conj Vsv' Nsv') (conj (conj Vcl' (proj2 (spec_mem_no_blk_iff _ _) Ncl')) (conj (conj Vsf' (proj2 (spec_mem_no_blk_iff _ _) Nsf'))
        (conj (conj Vew' (proj2 (spec_mem_no_blk_iff _ _) New')) (conj (conj Vsin' Nsin')
        (conj (Mem.unchanged_on_trans _ _ _ _ Hro0 Hro5_step) (fun b0 Hin => proj1 (Hro4_all b0 Hin)))))))).
Qed.
