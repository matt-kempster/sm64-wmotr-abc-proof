(* ====================================================================== *)
(* ScmCall (GOAL 2, 2026-12-25): set_camera_mode(m->area->camera, md, fr) *)
(* from the frame world.  FfWorld.cam_w and PoolData.pool_w give every    *)
(* premise of ScmFoot.scm_foot, and the result in the shape a hole needs  *)
(* (HoleX's LD): every load off scm_FP's globals and off the Camera's     *)
(* first 48 bytes is unchanged; m->floor and every listed surface and     *)
(* node are off those bytes.                                              *)
(* NEXT: HoleX's keepers with this LD (the Camera's range as one more     *)
(* region after xgl), which gives fworld after the call.                  *)
(* ====================================================================== *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Clight ClightBigstep.
From SM64.Generated Require camera level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange FfWorld.
From SM64.Proofs.WMotRRequiresA Require CamFootSound.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.PoolData Unwired.PoolFrame Unwired.ScmFoot.
From SM64.Proofs Require FpuFloor.
Import ListNotations.
Local Open Scope Z_scope.

Theorem scm_call : forall lp, linked12 lp -> FpuFloor.sqrtf_spec ->
  forall bm m bad o, Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock m) ->
  cam_w (lp_ge lp) m -> pool_w (lp_ge lp) bm m ->
  Genv.find_symbol (lp_ge lp) level_update._gCurrentArea <> None ->
  Mem.load Mint32 m bm FFW_AREA = Some (Vptr bad o) ->
  exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
    /\ Ple (Genv.genv_next (lp_ge lp)) cb
    (* the world's surfaces are off the Camera *)
    /\ (forall sb s, Mem.load Mint32 m bm FFW_FLOOR = Some (Vptr sb s) -> roff (cam_rg cb co) sb (Ptrofs.unsigned s) 48)
    /\ (forall hd, part_head (lp_ge lp) m hd ->
          (forall b os, on_list m hd (Vptr b os) -> roff (cam_rg cb co) b (Ptrofs.unsigned os) 48)
          /\ (hd <> Vint Int.zero -> wf_off m (cam_rg cb co) hd))
    (* the call *)
    /\ forall b fd md fr t m' vr,
         Genv.find_symbol (lp_ge lp) camera._set_camera_mode = Some b ->
         Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
         eval_funcall function_entry2 (lp_ge lp) m fd [Vptr cb co; Vint md; Vint fr] t m' vr ->
         PK m m' /\ mcs_ok lp m'
         /\ forall ch b0 z, ~ CamFootSound.FB0 (lp_ge lp) scm_FP b0 ->
              (b0 <> cb \/ z + size_chunk ch <= Ptrofs.unsigned co \/ Ptrofs.unsigned co + scm_SZ <= z) ->
              Mem.load ch m' b0 z = Mem.load ch m b0 z.
Proof.
  intros lp H12 Hsq bm m bad o Hnb Cw Pw Sn La.
  destruct (floor_off_cam _ bm m Cw Pw bad o La Sn) as (cb & co & Lc & Fl).
  destruct (Genv.find_symbol (lp_ge lp) level_update._gCurrentArea) as [ga |] eqn:Sg; [| congruence]. clear Sn.
  pose proof (proj2 (proj2 Pw) ga Sg) as AC. change PD_AREA with FFW_AREA in AC. rewrite La in AC. symmetry in AC.
  destruct (pool_off_cam _ m Cw (proj1 Pw) ga bad o Sg AC) as (cb1 & co1 & Lc1 & Ls).
  rewrite Lc in Lc1. injection Lc1 as <- <-.
  destruct (cam_w_cb _ m Cw ga bad o Sg AC) as (cb1 & co1 & Lc1 & Pcb & _ & (n & Lcut & _) & Mx & _).
  rewrite Lc in Lc1. injection Lc1 as <- <-.
  exists cb, co. split; [exact Lc | split; [exact Pcb | split; [exact Fl | split; [exact Ls |]]]].
  intros b fd md fr t m' vr Hs Hff Hev.
  assert (Vc : Mem.valid_block m cb).
  { destruct (Mem.load_valid_access _ _ _ _ _ Lcut) as (RP & _).
    refine (Mem.perm_valid_block _ _ _ _ _ (RP _ (conj (Z.le_refl _) _))). cbn [size_chunk]. lia. }
  assert (HZ : 0 <= Ptrofs.unsigned co /\ Ptrofs.unsigned co + scm_SZ <= Ptrofs.max_unsigned)
    by (pose proof (Ptrofs.unsigned_range co); unfold scm_SZ, CAM_SZ in *; lia).
  assert (Hg : forall g b0, Genv.find_symbol (lp_ge lp) g = Some b0 -> b0 <> cb).
  { intros g b0 S ->. pose proof (Genv.genv_symb_range _ _ S) as R. exact (Plt_strict _ (Plt_Ple_trans _ _ _ R Pcb)). }
  assert (Hmc : mcs_ok lp m).
  { intros b0 S bb oo L. exact (proj1 (proj2 (cam_w_pins _ _ Cw)) _ b0 (or_introl eq_refl) S bb oo L). }
  destruct (scm_foot lp H12 Hsq cb (Ptrofs.unsigned co) HZ Hg b fd m (Vptr cb co) (Vint md) (Vint fr) t m' vr
              Hs Hff Hev) as (PKm & U & Hmc').
  { intros bb oo E. injection E as <- <-. split; reflexivity. }
  { intros bb oo E. discriminate E. }
  { intros bb oo E. discriminate E. }
  { exact Vc. }
  { intros g bg S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Hnb). }
  { exact Hmc. }
  split; [exact PKm | split; [exact Hmc' |]].
  intros ch b0 z Ng Hr. destruct (plt b0 (Mem.nextblock m)) as [V | V].
  - apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i Hi [G | (E & R)]; [exact (Ng G) |].
    destruct Hr as [N | N]; [exact (N E) | lia].
  - pose proof (size_chunk_pos ch) as Sz.
    destruct (Mem.load ch m' b0 z) as [v |] eqn:L1.
    + exfalso. destruct (Mem.load_valid_access _ _ _ _ _ L1) as (RP & _).
      exact (proj2 (proj2 PKm) b0 z _ _ V (RP z ltac:(lia))).
    + destruct (Mem.load ch m b0 z) as [v |] eqn:L2; [| reflexivity].
      exfalso. destruct (Mem.load_valid_access _ _ _ _ _ L2) as (RP & _).
      exact (V (Mem.perm_valid_block _ _ _ _ _ (RP z ltac:(lia)))).
Qed.
