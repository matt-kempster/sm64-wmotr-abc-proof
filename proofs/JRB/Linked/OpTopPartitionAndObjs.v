(* ======================================================================= *)
(* OpTopPartitionAndObjs.v -- Stub #7 (`Remaining_7_JRBA1_SurfacePartition *)
(* _And_DynamicObjects`), record-independent (NO `JRBTopAssembly` import). *)
(* Wires:                                                                  *)
(*   - `OpTopPartitionAndObjsA` (70-TU 7-phase `update_objects` Clight     *)
(*     decomp + `_gCurrAreaIndex` 70-TU writer/addrof audit),              *)
(*   - `OpTopPartitionAndObjsB` (70-TU 16x16 dynamic partition envelope +  *)
(*     5-stage unconditional closed-set block framing),                    *)
(*   - `OpTopPartitionAndObjsC` (predicates + framing combinators + 70-TU  *)
(*     `bhv_mario_update` -> `execute_mario_action` + `copy_mario_state`)  *)
(* into `op_full70_update_objects_partition_and_frame` + master bundle.    *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith Reals List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util interaction level_script level_main_scripts
  object_list_processor surface_load surface_collision platform_displacement
  object_collision debug object_helpers.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpUnified0xAInvariant OpPartitionSoundness OpJRBArea1ObjectInventory
  OpGlobalCourseAndFileBounds OpCaveObjectsBounds OpMarioHitboxSync.
From SM64.Proofs.Linked Require Export
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC.
Local Open Scope Z_scope.

(* 1. Minimal Explicit Runtime Obligations for Dynamic Object/Debug Seams *)

Record PO70UpdateObjectsRuntimeSeam (lp : Clight.program) (g : POGlobalBlocks)
    (b_ts b_r1 b_r2 b_ol b_prev : block) : Prop := {
  rs_blocks_disj :
    forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
      b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> b_ol /\ b <> b_prev;
  rs_camcoll_disj :
    forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g] -> b <> po_camcoll g;
  rs_closed_istat :
    forall m1 m2, POGlobalHygiene g m1 ->
      (exists t v,
         eval_funcall function_entry2 (globalenv lp) m1 (Internal debug.f_reset_debug_objectinfo) nil t m2 v \/
         eval_funcall function_entry2 (globalenv lp) m1 (Internal surface_load.f_clear_dynamic_surfaces) nil t m2 v \/
         eval_funcall function_entry2 (globalenv lp) m1 (Internal object_collision.f_detect_object_collisions) nil t m2 v \/
         eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_unload_deactivated_objects) nil t m2 v \/
         eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_update_mario_platform) nil t m2 v) ->
      (forall bo oo ist, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) ->
         Mem.load Mint32 m1 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist) ->
         Mem.load Mint32 m2 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist)) /\
      Mem.unchanged_on (fun b _ => b = po_camcoll g) m1 m2 /\ mem_no_blk_ptr (po_camcoll g) m2;
  rs_uto_ampd_unto_dbg :
    forall m1 m2 t v,
      POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
      (eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_terrain_objects) nil t m2 v \/
       eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m2 v \/
       eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_non_terrain_objects) nil t m2 v \/
       eval_funcall function_entry2 (globalenv lp) m1 (Internal debug.f_try_print_debug_mario_object_info) nil t m2 v) ->
      POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2
}.

Local Lemma po_unch_nonblk_preserves_all : forall g m1 m2 b_excl,
  (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> b <> b_excl) ->
  (forall bo oo ist, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) ->
     Mem.load Mint32 m1 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist) ->
     Mem.load Mint32 m2 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist)) ->
  Mem.unchanged_on (fun b _ => b <> b_excl) m1 m2 ->
  (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> mem_no_blk_ptr b m2) ->
  POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
  POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2.
Proof.
  intros g m1 m2 b_excl Hne Hist Hu Hnb2 Hhy Hb Ha.
  destruct (po_unch_nonblk_preserves_hyg g m1 m2 (fun b _ => b <> b_excl) (fun b Hin _ => Hne b Hin) Hu Hhy) as [Hu7 Hvb2].
  exact (conj (fun b Hin => conj (Hvb2 b Hin) (Hnb2 b Hin)) (conj (po_unch7_preserves_bounds g m1 m2 Hhy Hu7 Hb) (po_unch7_preserves_a1 g m1 m2 Hhy Hu7 Hist Ha))).
Qed.

(* 2. Stub #7 Main Theorem: `op_full70_update_objects_partition_and_frame` *)

Theorem op_full70_update_objects_partition_and_frame :
  forall lp g m_in m' t vres,
    jrb_linked_full_70 lp -> POGlobalBlocksMatch (globalenv lp) g ->
    spec_extcall_abi_ok (globalenv lp) (po_save g) (po_bm g) (po_pool g) ->
    POExecMarioActionRegionHyp lp g ->
    POGlobalHygiene g m_in -> POGlobalBoundsInv g m_in -> POA1ActiveInv g m_in ->
    (forall b_ts b_r1 b_r2 b_ol b_prev,
       Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
       Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsInMarioRoom = Some b_r1 ->
       Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b_r2 ->
       Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
       Genv.find_symbol (globalenv lp) object_list_processor._gPrevFrameObjectCount = Some b_prev ->
       PO70UpdateObjectsRuntimeSeam lp g b_ts b_r1 b_r2 b_ol b_prev) ->
    (forall b_cc m1 m2, Mem.unchanged_on (fun b _ => b <> b_cc) m1 m2 ->
       (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> b <> b_cc) ->
       POGlobalHygiene g m1 ->
       (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> mem_no_blk_ptr b m2) /\
       (forall bo oo ist, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) ->
          Mem.load Mint32 m1 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist) ->
          Mem.load Mint32 m2 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist))) ->
    (forall m1 m2 b_cc b_ts b_r1 b_r2 b_ol b_prev,
       (Mem.unchanged_on (fun b _ => b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> po_camcoll g) m1 m2 \/
        Mem.unchanged_on (fun b _ => b <> b_cc /\ b <> b_ol) m1 m2 \/ Mem.unchanged_on (fun b _ => b <> b_ts /\ b <> b_prev) m1 m2) ->
       POGlobalHygiene g m1 ->
       (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> mem_no_blk_ptr b m2) /\
       (forall bo oo ist, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) ->
          Mem.load Mint32 m1 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist) ->
          Mem.load Mint32 m2 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist))) ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    POA1ActiveInv g m' /\ POGlobalBoundsInv g m'.
Proof.
  intros lp g m_in m' t vres H70 Hmatch Habi _ Hhy0 Hb0 Ha0 Hseam Hcc_nb Hg_nb Hfc.
  destruct (op_full70_update_objects_7phases lp m_in t m' vres H70 Hfc)
    as (b_cc & b_ts & b_r1 & b_r2 & b_cam & b_ol & b_cnt & b_prev & Sts & Sr1 & Sr2 & Scam & Sol & Scnt & Sprev & [tr]).
  pose proof (Hseam b_ts b_r1 b_r2 b_ol b_prev Sts Sr1 Sr2 Sol Sprev) as [Hdisj Hcamd Hcl_i Hdyn].
  destruct Hmatch as (_ & Sbm & _ & _ & _ & Ssv & _ & _ & _ & _ & _ & Ssfn & Scrs & Slvl & Sarea & Scam2 & _ & _ & _).
  change object_list_processor._gCheckingSurfaceCollisionsForCamera with surface_collision._gCheckingSurfaceCollisionsForCamera in Scam;
  rewrite Scam in Scam2; let E := fresh in injection Scam2 as E; subst b_cam; destruct tr.
  assert (Hne_cc : forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] -> b <> b_cc)
    by (intros b Hin E; subst b; exact (uo_cc_fresh (proj1 (Hhy0 b_cc Hin)))).
  assert (Hstep_cc : forall m1 m2, Mem.unchanged_on (fun b _ => b <> b_cc) m1 m2 ->
    POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
    POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2)
    by (intros m1 m2 Hu Hh1 Hb1 Ha1; destruct (Hcc_nb b_cc m1 m2 Hu Hne_cc Hh1) as [Hnb2 Hist2]; exact (po_unch_nonblk_preserves_all g m1 m2 b_cc Hne_cc Hist2 Hu Hnb2 Hh1 Hb1 Ha1)).
  assert (Hsym_of : forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
    exists id0, In id0 po_protected_7 /\ Genv.find_symbol (globalenv lp) id0 = Some b /\
      (b <> po_camcoll g -> In id0 po_protected_6)).
  { intros b [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]];
    [ exists object_list_processor._gMarioStates | exists save_file._gSaveBuffer | exists area._gCurrSaveFileNum
    | exists area._gCurrCourseNum | exists area._gCurrLevelNum | exists area._gCurrAreaIndex | exists surface_collision._gCheckingSurfaceCollisionsForCamera ];
    repeat split; try assumption; try (cbn; tauto); intro Hn; exfalso; exact (Hn eq_refl). }
  assert (Hstep_cl : forall m1 m2 t0 v0,
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal debug.f_reset_debug_objectinfo) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal surface_load.f_clear_dynamic_surfaces) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_collision.f_detect_object_collisions) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_unload_deactivated_objects) nil t0 m2 v0 \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_update_mario_platform) nil t0 m2 v0) ->
    POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
    POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2).
  { intros m1 m2 t0 v0 Hcall Hh1 Hb1 Ha1; destruct (Hcl_i m1 m2 Hh1 (ex_intro _ t0 (ex_intro _ v0 Hcall))) as (Hist2 & Hucam2 & Hnbcam2).
    assert (Hall : forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
      Mem.valid_block m2 b /\ mem_no_blk_ptr b m2 /\ Mem.unchanged_on (fun bx _ => bx = b) m1 m2).
    { intros b Hin; destruct (Hsym_of b Hin) as (id0 & Hid7 & Hs0 & Hid6); destruct (Hh1 b Hin) as [Hv1 Hn1].
      destruct Hcall as [Hc | [Hc | [Hc | [Hc | Hc]]]].
      - exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_introl (conj Hid7 Hc))).
      - exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_introl (conj Hid7 Hc)))).
      - exact (op_full70_doc_preserves_blocks lp (po_save g) (po_bm g) (po_pool g) id0 b m1 t0 m2 v0 H70 Habi Hs0 Hid7 Hv1 Hn1 Hc).
      - exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_intror (or_introl (conj Hid7 Hc))))).
      - destruct (peq b (po_camcoll g)) as [-> | Hnc].
        + exact (conj (Mem.valid_block_unchanged_on _ _ _ _ Hucam2 Hv1) (conj Hnbcam2 Hucam2)).
        + exact (op_full70_rdo_cds_udo_ump_preserve_blocks lp id0 b m1 t0 m2 v0 H70 Hs0 Hv1 Hn1 (or_intror (or_intror (or_intror (conj (Hid6 Hnc) Hc))))). }
    split; [intros b Hin; exact (conj (proj1 (Hall b Hin)) (proj1 (proj2 (Hall b Hin)))) |].
    assert (Hu7 : POUnch7 g m1 m2) by (intros b Hin; exact (proj2 (proj2 (Hall b Hin)))).
    exact (conj (po_unch7_preserves_bounds g m1 m2 Hh1 Hu7 Hb1) (po_unch7_preserves_a1 g m1 m2 Hh1 Hu7 Hist2 Ha1)). }
  assert (Hcam : POGlobalHygiene g uo_m_cam /\ POGlobalBoundsInv g uo_m_cam /\ POA1ActiveInv g uo_m_cam).
  { assert (Hup : Mem.unchanged_on (fun b _ => b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> po_camcoll g) m_in uo_m_cam)
      by (eapply Mem.unchanged_on_implies; [exact uo_pre_unch | intros b _ (A & B & C & D) Hv; repeat split; try assumption; intro E; subst b; exact (uo_cc_fresh Hv)]).
    destruct (Hg_nb m_in uo_m_cam b_cc b_ts b_r1 b_r2 b_ol b_prev (or_introl Hup) Hhy0) as [Hnb1 Hist1].
    assert (Hu6 : forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g] -> Mem.unchanged_on (fun bx _ => bx = b) m_in uo_m_cam)
      by (intros b Hin; destruct (Hdisj b (ltac:(cbn in Hin |- *; tauto))) as (N1 & N2 & N3 & _); eapply Mem.unchanged_on_implies; [exact Hup | intros bx _ -> _; repeat split; try assumption; exact (Hcamd b Hin)]).
    assert (Hld6 : forall ch b o, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g] -> Mem.load ch uo_m_cam b o = Mem.load ch m_in b o)
      by (intros ch b o Hin; exact (po_unch_load_eq ch b o m_in uo_m_cam (proj1 (Hhy0 b ltac:(cbn in Hin |- *; tauto))) (Hu6 b Hin))).
    split; [intros b Hin; split; [eapply Mem.valid_block_unchanged_on; [exact uo_pre_unch | exact (proj1 (Hhy0 b Hin))] | exact (Hnb1 b Hin)] |].
    split.
    - destruct Hb0 as ((sfn & Ls & Hs) & (crs & lvl & Lc & Ll & Hc & Hiff) & _ & Hmc); repeat split;
      [ exists sfn; rewrite Hld6 by (cbn; tauto); exact (conj Ls Hs)
      | exists crs, lvl; rewrite !Hld6 by (cbn; tauto); exact (conj Lc (conj Ll (conj Hc Hiff)))
      | exact uo_cam_s8
      | intros aidx La Lcr; rewrite Hld6 in La, Lcr by (cbn; tauto); rewrite Hld6 by (cbn; tauto); exact (Hmc aidx La Lcr) ].
    - intros Lc2 La2; rewrite Hld6 in Lc2, La2 by (cbn; tauto);
      destruct (Ha0 Lc2 La2) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bo & oo & ist & Lmobj & N1 & N2 & N3 & List & Hist0) & (s & Hsm & Hinv)); repeat split;
      [ exists act; rewrite Hld6 by (cbn; tauto); exact (conj Lact HR)
      | exists py; rewrite Hld6 by (cbn; tauto); exact (conj Lpy Hpy)
      | exists bo, oo, ist; rewrite Hld6 by (cbn; tauto); repeat split; try assumption; exact (Hist1 bo oo ist Lmobj List)
      | exact (po_unch_bm_save_preserves_unified g m_in uo_m_cam s Hsm (Hu6 (po_bm g) (ltac:(cbn; tauto))) (Hu6 (po_save g) (ltac:(cbn; tauto))) Hinv) ]. }
  destruct Hcam as (Hh_c & Hb_c & Ha_c).
  destruct (Hstep_cl _ _ _ _ (or_introl uo_rdo) Hh_c Hb_c Ha_c) as (Hh_r & Hb_r & Ha_r).
  assert (Hpre : POGlobalHygiene g uo_m_pre /\ POGlobalBoundsInv g uo_m_pre /\ POA1ActiveInv g uo_m_pre).
  { destruct (Hg_nb _ _ b_cc b_ts b_r1 b_r2 b_ol b_prev (or_intror (or_introl uo_ol_unch)) Hh_r) as [Hnb1 Hist1].
    destruct (po_unch_nonblk_preserves_hyg g _ _ _ (fun b Hin _ => conj (Hne_cc b Hin) (proj1 (proj2 (proj2 (proj2 (Hdisj b Hin)))))) uo_ol_unch Hh_r) as [Hu7 Hvb2].
    exact (conj (fun b Hin => conj (Hvb2 b Hin) (Hnb1 b Hin)) (conj (po_unch7_preserves_bounds g _ _ Hh_r Hu7 Hb_r) (po_unch7_preserves_a1 g _ _ Hh_r Hu7 Hist1 Ha_r))). }
  destruct Hpre as (Hh_p & Hb_p & Ha_p).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_introl uo_p1_cds)) Hh_p Hb_p Ha_p) as (Hh1 & Hb1 & Ha1).
  destruct (Hstep_cc _ _ uo_c1_unch Hh1 Hb1 Ha1) as (Hh1c & Hb1c & Ha1c).
  destruct (Hdyn _ _ _ _ Hh1c Hb1c Ha1c (or_introl uo_p2_uto)) as (Hh2 & Hb2 & Ha2).
  destruct (Hdyn _ _ _ _ Hh2 Hb2 Ha2 (or_intror (or_introl uo_p3_ampd))) as (Hh3 & Hb3 & Ha3).
  destruct (Hstep_cc _ _ uo_c3_unch Hh3 Hb3 Ha3) as (Hh3c & Hb3c & Ha3c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_introl uo_p4_doc))) Hh3c Hb3c Ha3c) as (Hh4 & Hb4 & Ha4).
  destruct (Hstep_cc _ _ uo_c4_unch Hh4 Hb4 Ha4) as (Hh4c & Hb4c & Ha4c).
  destruct (Hdyn _ _ _ _ Hh4c Hb4c Ha4c (or_intror (or_intror (or_introl uo_p5_unto)))) as (Hh5 & Hb5 & Ha5).
  destruct (Hstep_cc _ _ uo_c5_unch Hh5 Hb5 Ha5) as (Hh5c & Hb5c & Ha5c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_intror (or_introl uo_p6_udo)))) Hh5c Hb5c Ha5c) as (Hh6 & Hb6 & Ha6).
  destruct (Hstep_cc _ _ uo_c6_unch Hh6 Hb6 Ha6) as (Hh6c & Hb6c & Ha6c).
  destruct (Hstep_cl _ _ _ _ (or_intror (or_intror (or_intror (or_intror uo_p7_ump)))) Hh6c Hb6c Ha6c) as (Hh7 & Hb7 & Ha7).
  destruct (Hstep_cc _ _ uo_c7_unch Hh7 Hb7 Ha7) as (Hh7c & Hb7c & Ha7c).
  destruct (Hdyn _ _ _ _ Hh7c Hb7c Ha7c (or_intror (or_intror (or_intror uo_dbg)))) as (Hhd & Hbd & Had).
  assert (Hend : POGlobalHygiene g uo_m_end /\ POGlobalBoundsInv g uo_m_end /\ POA1ActiveInv g uo_m_end).
  { destruct (Hg_nb _ _ b_cc b_ts b_r1 b_r2 b_ol b_prev (or_intror (or_intror uo_end_unch)) Hhd) as [Hnb1 Hist1].
    destruct (po_unch_nonblk_preserves_hyg g _ _ _ (fun b Hin _ => conj (proj1 (Hdisj b Hin)) (proj2 (proj2 (proj2 (proj2 (Hdisj b Hin)))))) uo_end_unch Hhd) as [Hu7 Hvb2].
    exact (conj (fun b Hin => conj (Hvb2 b Hin) (Hnb1 b Hin)) (conj (po_unch7_preserves_bounds g _ _ Hhd Hu7 Hbd) (po_unch7_preserves_a1 g _ _ Hhd Hu7 Hist1 Had))). }
  destruct Hend as (Hhe & Hbe & Hae); destruct (Hstep_cc _ _ uo_fr_unch Hhe Hbe Hae) as (_ & Hbf & Haf); exact (conj Haf Hbf).
Qed.

(* 3. Master Non-Vacuity & Audit Bundle *)

Theorem op_top_partition_and_objs_audit_bundle :
  (var_writers_70 area._gCurrAreaIndex = [("area"%string, area._load_area); ("level_script"%string, level_script._level_cmd_get_or_set_var)]) /\
  OpJRBArea1ObjectInventoryCertificate /\ OpGlobalCourseAndFileBoundsCertificate /\
  OpCaveObjectsBoundsCertificate /\ OpPartitionSoundnessCertificate.
Proof.
  exact (conj (proj1 po70_gCurrAreaIndex_writers_and_addrof_exact)
    (conj op_jrb_area1_object_inventory_certified (conj op_global_course_and_file_bounds_certified
      (conj op_cave_objects_bounds_certified op_partition_soundness_certified)))).
Qed.
