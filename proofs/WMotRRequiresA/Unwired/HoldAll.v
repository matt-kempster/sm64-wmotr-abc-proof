(* ======================================================================= *)
(* HoldAll.v -- HoldFrame's skeleton with every step that is proved filled  *)
(* in.  What is left are this Section's hypotheses, by name:                *)
(*   Hterow, Hsp_sa, Hsp_ts, Hspine   the SPINE'S OWN rows, word for word    *)
(*     (HeightFrame.Hobj_step_terrain, Hobj_step_nonterrain; the pieces of   *)
(*     ObjPhase.uo_keeps).  They rest on HeightFrame's Section premises       *)
(*     (Hobj_cou_t, Hobj_cou_nt, mario_hole): filled when this is wired in.  *)
(*   Hmario_turn   Mario's own turn (bhvMario's update and copy): H5 goes in *)
(*     at Sn0 and comes out at Sn1.  At Sn0 it has CollBud.coll_bud: what    *)
(*     detect_object_collisions left, carried over list 10 (the poles)       *)
(*   Hgfx          gGfxPoolEnd stays in gGfxPools over a coin's, box's, lid's update *)
(*   Hex, Hexc     EX = the four facts the non-terrain walk needs beside HH  *)
(*     (NonTerWalk.EX: more, bplace, buddy_env, lists_ok) through the other   *)
(*     26 pieces of update_objects and the counter.  EnvStage has env3 for    *)
(*     most; the box's and lid's loads for `more`, the unload's rings for     *)
(*     lists_ok are open                                                    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario behavior_data behavior_script.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop ClearKeep CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldSame HoldBody HoldClear HoldSteps HoldUnl HoldWalk NonTerWalk NonTerTurn BuddyEnv SpawnWalk CollBud.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HF := HoldFrame.

Section ALL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV0 : sqrtf_value.
Hypothesis SS0 : FpuFloor.sqrtf_spec.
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
Notation EX := (NW.EX lp).
Notation X5 := (HF.X5 lp bm bc oc0 SafeB pool la EX).
Notation AA := (HF.AA lp bm bc oc0 SafeB).
Notation fblk := (HF.fblk lp SafeB).

(* ---- the spine's rows ---- *)
Hypothesis Hterow : ObjLoop.ter_row G bm A OLP.f_update_objects_starting_at /\ ObjLoop.ter_row G bm A OLP.f_update_objects_during_time_stop.
Hypothesis Hsp_sa : ObjLoop.step_row G An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_starting_at.
Hypothesis Hsp_ts : ObjLoop.step_row G An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_during_time_stop.
Hypothesis Hspine : forall b, fblk b -> HF.chain G (OP.uo_env b) (fun m => AA Sb m /\ OP.nrv G b m) (HF.tab (fun i m => AA i m /\ OP.nrv G b m)).
(* ---- the terrain walk: gGfxPoolEnd after a coin formation, a box or a lid (HoldRow.v says why) ---- *)
Hypothesis Hgfx : forall id k go m t m' vr, A m -> SpawnWalk.PIN lp m -> In id [ObjWorld.COINF; ObjWorld.BOXS; ObjWorld.LIDS] -> ObjWorld.runs G pool m k id = true ->
  Genv.find_symbol G behavior_script._gCurrentObject = Some go -> Mem.load Mint32 m go 0 = Some (ObjWorld.slot_v pool k) ->
  eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> SpawnWalk.GFP lp m'.
(* ---- Mario ---- *)
Hypothesis Hmario_turn : forall k m m', NW.FS lp bm bc oc0 SafeB pool la Sn0 m -> An m' -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' ->
  NW.H5 lp bm bc oc0 SafeB pool la Sn1 m'.
(* ---- EX ---- *)
Hypothesis Hex : forall b j, fblk b -> (j < 27)%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (HF.fro j) m /\ OP.nrv G b m) /\ X5 (HF.fro j) m) EX (nth j HF.cps Sskip).
Hypothesis Hexb : forall b m m', fblk b -> A m -> EX m -> OP.noref G b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> EX m'.

(* the walk, all 57 other turns done, in HoldFrame's shape *)
Notation CB := (CollBud.coll_bud G bm).
Theorem h_nonterrain : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (X5 Sn1) OLP._update_non_terrain_objects.
Proof.
  assert (R : OP.call_rel G (NW.FS lp bm bc oc0 SafeB pool la Sn0) (NW.FS lp bm bc oc0 SafeB pool la Sn1) OLP._update_non_terrain_objects)
    by (eapply NonTerTurn.nonter_all; eassumption).
  intros bf fd m vargs t m' vr S F (Ha & (Hh & (P1 & P2 & P3 & P4 & P5)) & Cb) E.
  destruct (R bf fd m vargs t m' vr S F (conj Ha (conj Hh (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 Cb))))))) E) as (_ & Hh' & Q1 & Q2 & Q3 & Q4 & Q5 & _).
  exact (conj Hh' (conj Q1 (conj Q2 (conj Q3 (conj Q4 Q5))))).
Qed.
(* what the detection leaves, to the walk *)
Theorem h_cb14 : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m) CB OLP._detect_object_collisions.
Proof.
  intros bf fd m vargs t m' vr S F (Ha & _) E. apply CollBud.touch_bud.
  exact (CollWalk.detect_touch lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 SS0 bf fd m vargs t m' vr S F (HoldBody.pj_pc lp bm bc oc0 SafeB _ m Ha) E).
Qed.
Lemma c15 : HoldBody.ccs (nth 15 HF.cps Sskip) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem h_cb15 : forall b, fblk b -> OP.srel G (OP.uo_env b) (fun m => (AA Sn0 m /\ OP.nrv G b m) /\ X5 Sn0 m /\ CB m) CB (nth 15 HF.cps Sskip).
Proof.
  intros b Fb le m t le' m' out ((Ha & (_ & Hn)) & (Hh & (P1 & P2 & P3 & P4 & P5)) & Cb) X.
  assert (Q : NW.FS lp bm bc oc0 SafeB pool la Sn0 m').
  { refine (proj1 (HoldBody.ccs_safe lp H12 b (NW.FS lp bm bc oc0 SafeB pool la Sn0) _ _ c15 _ _ _ _ _ _ (conj (conj Ha (conj Hh (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 Cb))))))) Hn) X)).
    intros m0 m2 (A0 & H0) N0 U. split; [ eapply HoldBody.pc_blind; eassumption | ].
    eapply NW.blind_h5; try eassumption. left; reflexivity. }
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Q))))))).
Qed.
(* CLAUSE H (WITH EX) THROUGH THE REAL update_objects *)
Theorem uo_all : forall m vargs t m' vr, A m -> X5 Sb m ->
  eval_funcall function_entry2 G m (Internal OLP.f_update_objects) vargs t m' vr -> X5 Se m'.
Proof.
  eapply HF.uo_hold; try eassumption.
  - eapply HoldClear.h_clear; eassumption.
  - eapply HoldWalk.terrain_hold; try eassumption. intros m (_ & _ & E & _). exact (BuddyEnv.be_pin G m E).
  - eapply HoldSteps.h_platform; eassumption.
  - eapply HoldSteps.h_coll; eassumption.
  - exact h_cb14.
  - exact h_cb15.
  - exact h_nonterrain.
  - eapply HoldUnl.h_unload; eassumption.
  - eapply HoldUnl.h_mplat; eassumption.
  - split; [ eapply HoldSteps.h_reset; eassumption | eapply HoldClear.h_debug2; eassumption ].
  - eapply HoldBody.h_stores; eassumption.
  - eapply HoldBody.h_tsend; eassumption.
  - eapply HoldBody.h_blind; eassumption.
  - eapply HoldBody.h_fresh; eassumption.
Qed.
End ALL.
