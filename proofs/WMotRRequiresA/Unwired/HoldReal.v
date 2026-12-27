(* ======================================================================= *)
(* HoldReal.v -- ONE REAL FRAME KEEPS CLAUSE H (with EX), from the holes     *)
(* that are left.  The poll, the level's two slices, the camera, the draw   *)
(* and update_objects with its counter are the real calls; every part of    *)
(* them that is proved is used here, so a Hypothesis below IS what is open. *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop StepFree RenderKeep RenderFlank ClearKeep LevelFlank LevelKeep PollFlank MidKeep AudioInv.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldSteps HoldRend CamEnd NonTerWalk HoldTerX HoldAll HoldExF.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HF := HoldFrame.

Section REAL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
(* the FPU and OS floors, and the names of a memory's fixed blocks: as the capstone has them *)
Hypothesis SV0 : sqrtf_value.
Hypothesis SS0 : FpuFloor.sqrtf_spec.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation EX := (NW.EX lp).
Notation X5 := (HF.X5 lp bm bc oc0 SafeB pool la EX).
Notation HBX := (HF.HBX lp bm bc oc0 SafeB pool la EX).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation fblk := (HF.fblk lp SafeB).
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).

(* ---- the holes ---- *)
(* the spine: HeightFrame's terrain rows *)
Hypothesis Hterow : StepFree.ter_row_f G bm (StepFree.Qt G) A OLP.f_update_objects_starting_at /\ StepFree.ter_row_f G bm (StepFree.Qt G) A OLP.f_update_objects_during_time_stop.
(* the spine: HeightFrame's object row, objects running *)
Hypothesis Hsp_sa : StepFree.step_row_f G (StepFree.nr9 G) An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_starting_at.
(* the spine: the same in time stop *)
Hypothesis Hsp_ts : StepFree.step_row_f G (StepFree.nr9 G) An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_during_time_stop.
(* the spine: its own facts at the 27 cuts of update_objects (ObjPhase.uo_keeps) *)
Hypothesis Hspine : forall b j, fblk b -> (j < 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => AA (HF.fro j) m /\ OP.nrv G b m) (fun m => AA (nth j HF.ends Se) m /\ OP.nrv G b m) (nth j HF.cps Sskip).
(* the spine: update_camera keeps GOAL 1's invariant (update_camera_ok_linked12, proved) *)
Hypothesis Huc : LevelKeep.uc_keeps lp bm MWF SafeB.
(* the spine: the camera statement keeps phiw (HeightFrame's row Hcam_phi) *)
Hypothesis Hphi_row : LevelKeep.cam_phi_row lp bm MWF.
(* the spine: the camera statement keeps the object world (HeightFrame.Hcam_ow, proved) *)
Hypothesis Hcow : forall m m', LevelFlank.cam_step lp m m' -> mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> ObjWorld.obj_w G bm m -> ObjWorld.obj_w G bm m'.
(* Mario's own update: MarioTurn.mario_upd, once its four holes and cur_obj_update around it are done *)
Hypothesis Hmario_turn : forall k m m', NW.FS lp bm bc oc0 SafeB pool la Sn0 m -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' ->
  NW.H5 lp bm bc oc0 SafeB pool la Sn1 m'.
(* a box's load: its walls and floors miss the entry, the strip and the buddy (WallOut, SurfFull, SurfWhich) *)
Hypothesis Hbox_x : HoldTerX.turn_w lp bm bc oc0 SafeB pool la OW.BOXS.
(* a lid's update: the same for its load, and its lists and script word *)
Hypothesis Hlid_x : HoldTerX.turn_x lp bm bc oc0 SafeB pool la OW.LIDS.
(* the frame's rest (the draw's other nodes, audio, the display list): waits for Matt.
   HeightFrame.seg_rest_spec does not give it *)
Variable RST : mem -> mem -> Prop.
Hypothesis Hrest : forall m m', Fw m -> HBX m -> RST m m' -> HBX m'.

(* the frame: HeightFrame's play and idle frame, with what the spine knows at each cut (Fw, A) *)
Definition real_frame (m m' : mem) : Prop := exists i0 i m0, Forall Fw [m; i0; i; m0]
  /\ (i0 = m \/ PollFlank.srd_call lp m i0) /\ MidKeep.mid_call lp i0 i /\ PollFlank.pif_a_real G i = false /\ PollFlank.rci_call lp i m0
  /\ (m' = m0 \/ exists ma m3 m4 m5 m6, Forall Fw [m3; m4; m5; m6] /\ A ma
      /\ LevelFlank.level_pre_call lp m0 ma /\ OP.objects_call lp ma m3 /\ LevelFlank.level_post_call lp m3 m4
      /\ RST m4 m5 /\ (m6 = m5 \/ RenderFlank.render_call lp bm m5 m6) /\ RST m6 m').

(* ONE REAL FRAME KEEPS H *)
Theorem frame_real : forall m m', real_frame m m' -> HBX m -> HBX m'.
Proof.
  intros m m' (i0 & i & m0 & F & S & M & Na & R & T) H.
  pose proof (proj1 (Forall_forall _ _) F) as Q. assert (Fm : Fw m) by (apply Q; cbn; tauto). assert (Fi0 : Fw i0) by (apply Q; cbn; tauto). assert (Fi : Fw i) by (apply Q; cbn; tauto). assert (F0 : Fw m0) by (apply Q; cbn; tauto). clear Q F.
  (* the poll *)
  assert (H1 : HBX i0).
  { destruct S as [-> | S]; [ exact H | ]. destruct H as [H | H]; [ | right; exact (HoldExF.end_srd lp H12 bm Hbm_sym pool Hp Hfloor m i0 H S) ].
    pose proof (HoldExF.ex_srd lp H12 bm Hbm_sym bc oc0 SafeB pool la Hp Hl Hfloor m i0 Fm (proj2 H) S) as E.
    destruct (HoldSteps.h_srd lp H12 bm Hbm_sym bc oc0 SafeB pool la Hp Hl Hfloor m i0 Fm (or_introl (proj1 H)) S) as [B | B]; [ left; exact (conj B E) | right; exact B ]. }
  assert (H2 : HBX i).
  { destruct H1 as [H1 | H1]; [ | right; eapply HoldExF.end_mid with (m := i0); eassumption ]. pose proof (proj2 H1) as E0.
    assert (E : EX i) by (eapply HoldExF.ex_mid with (m := i0); eassumption). pose proof (or_introl (proj1 H1) : HF.HB lp bm bc oc0 SafeB pool la i0) as B0.
    assert (B : HF.HB lp bm bc oc0 SafeB pool la i) by (eapply HoldSteps.h_mid with (m := i0); eassumption). destruct B as [B | B]; [ left; exact (conj B E) | right; exact B ]. }
  assert (H3 : HBX m0).
  { destruct H2 as [H2 | H2]; [ | right; eapply HoldExF.end_rci with (m := i); eassumption ]. pose proof (proj2 H2) as E0.
    assert (E : EX m0) by (eapply HoldExF.ex_rci with (m := i); eassumption). pose proof (or_introl (proj1 H2) : HF.HB lp bm bc oc0 SafeB pool la i) as B0.
    assert (B : HF.HB lp bm bc oc0 SafeB pool la m0) by (eapply HoldSteps.h_rci with (m := i); eassumption). destruct B as [B | B]; [ left; exact (conj B E) | right; exact B ]. }
  destruct T as [-> | (ma & m3 & m4 & m5 & m6 & F & HA & Pr & O & Po & R1 & Rn & R2)]; [ exact H3 | ].
  pose proof (proj1 (Forall_forall _ _) F) as Q. assert (Fm3 : Fw m3) by (apply Q; cbn; tauto). assert (Fm4 : Fw m4) by (apply Q; cbn; tauto). assert (Fm5 : Fw m5) by (apply Q; cbn; tauto). assert (Fm6 : Fw m6) by (apply Q; cbn; tauto). clear Q F.
  (* a level that plays is not ending *)
  assert (B0 : HF.HB lp bm bc oc0 SafeB pool la m0) by (destruct H3 as [H3 | H3]; [ left; exact (proj1 H3) | right; exact H3 ]).
  pose proof (HF.pre_live lp bm bc oc0 SafeB pool la m0 ma B0 Pr) as Hb0.
  assert (E0 : EX m0).
  { destruct H3 as [H3 | (b & Sy & L)]; [ exact (proj2 H3) | exfalso ]. destruct Pr as (N & _). pose proof (N b Sy) as L0. cbn [Mem.loadv] in L0.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in L0. rewrite L in L0. vm_compute in L0. discriminate L0. }
  assert (Ha : X5 Sb ma) by (split; [ eapply HoldSteps.h_pre with (m := m0); eassumption | eapply HoldExF.ex_pre with (m := m0); eassumption ]).
  (* the objects *)
  assert (H4 : X5 Se m3) by (eapply HoldAll.objects_all with (m := ma); eassumption).
  (* the camera's slice *)
  destruct H4 as (Hh3 & E3).
  assert (H5 : HBX m4).
  { assert (E : EX m4 \/ HF.endg lp m4) by (eapply HoldExF.ex_post with (m := m3); eassumption). destruct E as [E | E]; [ | right; exact E ].
    assert (B : HF.HB lp bm bc oc0 SafeB pool la m4) by (eapply CamEnd.post_HB with (m := m3); eassumption). destruct B as [B | B]; [ left; exact (conj B E) | right; exact B ]. }
  pose proof (Hrest m4 m5 Fm4 H5 R1) as H6.
  assert (H7 : HBX m6).
  { destruct Rn as [-> | Rn]; [ exact H6 | ]. destruct H6 as [H6 | H6]; [ | right; eapply HoldExF.end_rnd with (m := m5); eassumption ]. pose proof (proj2 H6) as E5.
    assert (E : EX m6) by (eapply HoldExF.ex_rnd with (m := m5); eassumption). pose proof (or_introl (proj1 H6) : HF.HB lp bm bc oc0 SafeB pool la m5) as B5.
    assert (B : HF.HB lp bm bc oc0 SafeB pool la m6) by (eapply HoldRend.h_render with (m := m5); eassumption). destruct B as [B | B]; [ left; exact (conj B E) | right; exact B ]. }
  exact (Hrest m6 m' Fm6 H7 R2).
Qed.
End REAL.
