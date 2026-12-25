(* ===================================================================== *)
(* TabsKeep (GOAL 2, design, 2026-12-25; no row changed): TABS (Tabs.v)      *)
(* through the footprints the PROVED keeps already have.                    *)
(*                                                                       *)
(* Those keeps carry FfWorld.lvl_w by one argument: the step changes only   *)
(* the globals of a list Xs, Mario's state block, the object pool and       *)
(* blocks that are no global's, and Xs avoids lvl_rd_ids (vm).  tab_ids is  *)
(* disjoint from every such list (feet_free), so TABS follows from the same *)
(* footprint (tabs_foot).  If TABS becomes a conjunct of lvl_w, tab_ids     *)
(* joins lvl_rd_ids and those side conditions still compute to true.        *)
(*                                                                       *)
(* THE OPEN ROWS that would have to keep TABS too (each already keeps the   *)
(* other lvl_w globals; tab_census says the code they name stores to no     *)
(* table): native_res_on (48 sites), pre_keep / post_keep, na_open_rows     *)
(* (update_mario_inputs, act_freefall_land, sta_cancel_row,                 *)
(* act_reading_sign, act_first_person), Hcam_phi, the render walk           *)
(* (seg_rest_spec).  More than three: the coordinator decides.              *)
(*                                                                       *)
(* NOT FOR FREE:                                                            *)
(*   - ObjWalk.FR (the frame of the walked object code) allows any SafeB    *)
(*     block, and the tables may be SafeB; it says nothing of them;         *)
(*   - MWF (R9 / R10 style) covers non_safeb_syms only: of tab_ids just     *)
(*     sFreefallLandAction (safeb_tabs).                                   *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Clight.
From SM64.Generated Require level_update object_list_processor behavior_script mario_actions_moving.
From SM64.Proofs Require Import LinkedTwelve CensusV2 SpawnInit.
From SM64.Proofs.WMotRRequiresA Require FloorList FfWorld AnimWorld ProRows CapAudio LtwFrame LevelGvars
  RenderAnim PollFlank PollKeep MidKeep MplatKeep PlatformKeep CamFootSave SpawnPc UnloadOw ObjFrame.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.Tabs.
Import ListNotations.
Local Open Scope Z_scope.

(* the footprints' global lists: Mario's walks and holes; the level phase   *)
(* and its warps; render; polls; the frame's small calls; the platform; the *)
(* object lists' surgery and script cursor / seed; the audio blocks; the    *)
(* partitions and ffw's regions; the bulk natives' globals (BhvStep.SFPn,   *)
(* so the open row gsfr_w would keep TABS for free too)                     *)
Definition feet : list ident :=
  ProRows.XIDS ++ CapAudio.cap_ids ++ LtwFrame.ltw_ws
  ++ LevelGvars.level_gvars ++ AnimWorld.flank_gvars ++ CamFootSave.sds_gvars
  ++ RenderAnim.render_gvars ++ PollFlank.rci_gvars ++ PollKeep.srd_gvars
  ++ MidKeep.agt_gvars ++ MidKeep.sgp_gvars ++ MplatKeep.mp_gvars ++ PlatformKeep.plat_gvars
  ++ SpawnPc.links3 ++ UnloadOw.unl_gids ++ [behavior_script._gCurBhvCommand; behavior_script._gRandomSeed16]
  ++ FfWorld.aud_all_ids ++ FloorList.part_ids ++ FfWorld.ffw_reg_ids
  ++ ObjFrame.allow_n ++ [level_update._gMarioStates; object_list_processor._gObjectPool].

Definition apart (l : list ident) : bool := forallb (fun t => negb (existsb (Pos.eqb t) l)) tab_ids.

Theorem feet_free : apart feet = true.
Proof. vm_compute. reflexivity. Qed.

(* no table is a cell lvl_w already reads *)
Lemma lvl_free : apart FfWorld.lvl_rd_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the tables MWF keeps non-SafeB (its transfer's Hktab_blk covers them) *)
Lemma safeb_tabs : filter (fun t => mem_id t non_safeb_syms) tab_ids = [mario_actions_moving._sFreefallLandAction].
Proof. vm_compute. reflexivity. Qed.

(* THE KEEP: a step that changes no global's block outside Xs *)
Theorem tabs_foot : forall (ge : genv) (Xs : list ident) m m', apart Xs = true ->
  (forall ch b z, (exists id, Genv.find_symbol ge id = Some b) ->
     (forall id, In id Xs -> Genv.find_symbol ge id <> Some b) -> Mem.load ch m' b z = Mem.load ch m b z) ->
  TABS ge m -> TABS ge m'.
Proof.
  intros ge Xs m m' A U. apply tabs_keep. intros b ch z (t & Ht & Hs).
  apply U; [ exists t; exact Hs | ]. intros id Hin Hs'.
  assert (E : id = t) by exact (Genv.genv_vars_inj _ _ _ Hs' Hs). subst id.
  pose proof (proj1 (forallb_forall _ _) A t Ht) as N. cbv beta in N. apply negb_true_iff in N.
  assert (Y : existsb (Pos.eqb t) Xs = true) by (apply existsb_exists; exists t; split; [ exact Hin | apply Pos.eqb_refl ]).
  congruence.
Qed.
