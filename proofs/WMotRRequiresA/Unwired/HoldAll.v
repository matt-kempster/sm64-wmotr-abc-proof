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
(*   Hbox_x, Hlid_x   what EX (more, bplace, buddy_env, lists_ok)            *)
(*     asks of one real update of a box, a lid (HoldTerX).                    *)
(*     EX through every other piece is proved: HoldEx.ex_pieces, ex_counter,  *)
(*     HoldTerX.ter_ex (update_terrain_objects)                              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario behavior_data behavior_script.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop StepFree ClearKeep CollWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldEx HoldTer HoldTerX OtherKeep ListRel.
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
Hypothesis Hterow : StepFree.ter_row_f G bm (StepFree.Qt G) A OLP.f_update_objects_starting_at /\ StepFree.ter_row_f G bm (StepFree.Qt G) A OLP.f_update_objects_during_time_stop.
Hypothesis Hsp_sa : StepFree.step_row_f G (StepFree.nr9 G) An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_starting_at.
Hypothesis Hsp_ts : StepFree.step_row_f G (StepFree.nr9 G) An (ObjLoop.in_ring_l G bm ObjLoop.nt_ls) OLP.f_update_objects_during_time_stop.
Hypothesis Hspine : forall b j, fblk b -> (j < 27)%nat -> j <> 11%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => AA (HF.fro j) m /\ OP.nrv G b m) (fun m => AA (nth j HF.ends Se) m /\ OP.nrv G b m) (nth j HF.cps Sskip).
(* ---- Mario ---- *)
Hypothesis Hmario_turn : forall k m m', NW.FS lp bm bc oc0 SafeB pool la Sn0 m -> NW.at_turn lp pool la m 0 k behavior_data._bhvMario -> NW.cou lp m m' ->
  NW.H5 lp bm bc oc0 SafeB pool la Sn1 m'.
(* ---- EX ---- *)
(* the one piece left: piece 11, the terrain walk (the poles, the boxes' and
   lids' loads, for `more`) *)
Hypothesis Hbox_x : HoldTerX.turn_w lp bm bc oc0 SafeB pool la OW.BOXS.
Hypothesis Hlid_x : HoldTerX.turn_x lp bm bc oc0 SafeB pool la OW.LIDS.
Lemma Hex_ter : OP.call_rel G (fun m => AA Sc m /\ X5 Sc m) EX OLP._update_terrain_objects.
Proof. exact (HoldTerX.ter_ex lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 SS0 SV0 pool la Hp Hl Hbox_x Hlid_x Hterow). Qed.
Lemma h_ex : forall b j, fblk b -> (j < 27)%nat -> j <> 16%nat ->
  OP.srel G (OP.uo_env b) (fun m => (AA (HF.fro j) m /\ OP.nrv G b m) /\ X5 (HF.fro j) m) EX (nth j HF.cps Sskip).
Proof.
  intros b j Fb Hj N16. destruct (Nat.eq_dec j 11) as [-> | N11]; [ | eapply HoldEx.ex_pieces; eassumption ].
  rewrite (HF.cnth 3%nat 11%nat OLP._update_terrain_objects eq_refl eq_refl). apply OP.srel_call; [ reflexivity | | ].
  - unfold OP.uo_env. rewrite PTree.gso; [ apply PTree.gempty | ]. intros E.
    pose proof (proj1 (forallb_forall _ _) OP.uo_env_callees OLP._update_terrain_objects (OP.existsb_in OLP._update_terrain_objects OP.uo_callees ltac:(vm_compute; reflexivity))) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. discriminate Q.
  - intros bf fd m vargs t m' vr S F ((Ha & _) & Hh) E. exact (Hex_ter bf fd m vargs t m' vr S F (conj Ha Hh) E).
Qed.

(* the walk, all 57 other turns done, in HoldFrame's shape *)
Notation CB := (CollBud.coll_bud G bm).
Theorem h_nonterrain2 : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (fun m => AA Sn1 m /\ X5 Sn1 m) OLP._update_non_terrain_objects.
Proof.
  assert (R : OP.call_rel G (NW.FS lp bm bc oc0 SafeB pool la Sn0) (NW.FS lp bm bc oc0 SafeB pool la Sn1) OLP._update_non_terrain_objects)
    by (eapply NonTerTurn.nonter_all; eassumption).
  intros bf fd m vargs t m' vr S F (Ha & (Hh & (P1 & P2 & P3 & P4)) & Cb) E.
  destruct (R bf fd m vargs t m' vr S F (conj Ha (conj Hh (conj P1 (conj P2 (conj P3 (conj P4 Cb)))))) E) as (Ha' & Hh' & Q1 & Q2 & Q3 & Q4 & _).
  exact (conj Ha' (conj Hh' (conj Q1 (conj Q2 (conj Q3 Q4))))).
Qed.
Theorem h_nonterrain : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (X5 Sn1) OLP._update_non_terrain_objects.
Proof. intros bf fd m vargs t m' vr S F H E. exact (proj2 (h_nonterrain2 bf fd m vargs t m' vr S F H E)). Qed.
(* the spine's half of the two walks, from the same inductions *)
Theorem sp_nt : OP.call_rel G (fun m => AA Sn0 m /\ X5 Sn0 m /\ CB m) (AA Sn1) OLP._update_non_terrain_objects.
Proof. intros bf fd m vargs t m' vr S F H E. exact (proj1 (h_nonterrain2 bf fd m vargs t m' vr S F H E)). Qed.
Theorem sp_ter : OP.call_rel G (fun m => AA Sc m /\ X5 Sc m) (AA St) OLP._update_terrain_objects.
Proof.
  assert (R : OP.call_rel G (fun m => AA Sc m /\ X5 Sc m) (fun m => AA St m /\ HF.HH lp bm bc oc0 SafeB pool la St m) OLP._update_terrain_objects)
    by (eapply HoldWalk.terrain_both; try eassumption; intros m (_ & _ & E & _); exact (BuddyEnv.be_pin G m E)).
  intros bf fd m vargs t m' vr S F H E. exact (proj1 (R bf fd m vargs t m' vr S F H E)).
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
  intros b Fb le m t le' m' out ((Ha & (_ & Hn)) & (Hh & (P1 & P2 & P3 & P4)) & Cb) X.
  assert (Q : NW.FS lp bm bc oc0 SafeB pool la Sn0 m').
  { refine (proj1 (HoldBody.ccs_safe lp H12 b (NW.FS lp bm bc oc0 SafeB pool la Sn0) _ _ c15 _ _ _ _ _ _ (conj (conj Ha (conj Hh (conj P1 (conj P2 (conj P3 (conj P4 Cb)))))) Hn) X)).
    intros m0 m2 (A0 & H0) N0 U. split; [ eapply HoldBody.pc_blind; eassumption | ].
    eapply NW.blind_h5; try eassumption. left; reflexivity. }
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Q)))))).
Qed.
(* CLAUSE H (WITH EX) THROUGH THE REAL update_objects *)
Theorem uo_all : forall m vargs t m' vr, A m -> X5 Sb m ->
  eval_funcall function_entry2 G m (Internal OLP.f_update_objects) vargs t m' vr -> A m' /\ X5 Se m'.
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
  - exact h_ex.
  - intros b m0 m1 _ Ha He N U. eapply HoldEx.ex_blind; eassumption.
  - eapply HoldBody.h_blind; eassumption.
  - intros b m0 m1 Fb Ha N U. eapply HoldBody.pc_blind with (m := m0); eassumption.
  - exact sp_ter.
  - exact sp_nt.
  - eapply HoldBody.h_fresh; eassumption.
Qed.
(* and with the counter: f_area_update_objects *)
Theorem objects_all : forall m m', A m -> X5 Sb m -> OP.objects_call lp m m' -> A m' /\ X5 Se m'.
Proof.
  eapply HF.objects_hold; try eassumption.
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
  - exact h_ex.
  - intros b m0 m1 _ Ha He N U. eapply HoldEx.ex_blind; eassumption.
  - eapply HoldBody.h_blind; eassumption.
  - intros b m0 m1 Fb Ha N U. eapply HoldBody.pc_blind with (m := m0); eassumption.
  - exact sp_ter.
  - exact sp_nt.
  - eapply HoldBody.h_fresh; eassumption.
  - eapply HoldBody.h_counter; eassumption.
  - intros le m t le' m' out Ha _ He X. eapply HoldEx.ex_counter; eassumption.
Qed.
End ALL.
