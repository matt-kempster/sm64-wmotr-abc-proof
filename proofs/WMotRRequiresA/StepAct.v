(* ====================================================================== *)
(* StepAct (GOAL 2): no object's update makes Mario fly.                   *)
(*                                                                        *)
(* The step rows of HeightFrame used to assume it on its own              *)
(* (ObjStepSplit.step_act_row: Mario's action stays outside T).  It       *)
(* follows from the keeps the proved step already reads (cou_keeps):      *)
(* ObjStep.rest_saX / rest_tsX give Pobjl at the step's end without the   *)
(* action claim, and Pobjl holds the height invariant, so the action is   *)
(* in R_noA, which has no flying action (NoAActions.R_noA_not_tainted).   *)
(* ====================================================================== *)

From Coq Require Import ZArith List.
From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require object_list_processor level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve NoAImpliesNoFlyLinked.
From SM64.Proofs Require CensusV2 ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require ClearKeep BhvStep ObjWorld ObjLoop ObjStepSplit ObjStep FpuFloor NvTab NoAActions.

Module OLP := object_list_processor.

Section ACT.
  (* gMarioPlatform's fact on or off (ClearKeep.PFlag) *)
  Context {pf : ClearKeep.PFlag}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjl := (ClearKeep.Pobjc lp bm bc oc0 SafeB).

  Lemma pobj_act : forall m, Pobjl m -> ActionValueFrame.action_sat Taint.not_tainted m bm.
  Proof.
    intros m (_ & Hphi & _) v L. destruct Hphi as ((Ha & _) & _).
    exact (NoAActions.R_noA_not_tainted _ (Ha v L)).
  Qed.

  (* the lists under Mario's hole *)
  Theorem act_nt : forall ls, (ClearKeep.pflag = true -> ls = ObjLoop.ter_ls) -> ObjStep.cou_keeps lp bm bc oc0 SafeB ls ->
    ObjStepSplit.step_act_row G bm Pobjl (ObjLoop.in_ring_l G bm ls) OLP.f_update_objects_starting_at
    /\ ObjStepSplit.step_act_row G bm Pobjl (ObjLoop.in_ring_l G bm ls) OLP.f_update_objects_during_time_stop.
  Proof.
    intros ls T K. split; intros hd v le m t le' m' out HP Hin Hv _ Hx;
      pose proof Hin as Hs; eapply ObjStep.ring_slot in Hs; destruct Hs as (pool & k & Hp & Hk & ->); apply pobj_act.
    - refine (proj1 (ObjStep.rest_saX lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq HSafeB_scr HSafeB_gsv
        _ _ _ _ _ _ _ K ls hd pool k le m t le' m' out Hp Hk HP Hin Hin Hv Hx));
      [ eapply ObjStep.xr_cou | eapply ObjStep.xr_st | eapply ObjStep.xr_ring | eapply ObjStep.xr_ter; exact T | eapply ObjStep.xr_mix
      | eapply ObjStep.xr_spawn ]; eassumption.
    - refine (proj1 (ObjStep.rest_tsX lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq HSafeB_scr HSafeB_gsv
        _ _ _ _ _ _ _ K ls hd pool k le m t le' m' out Hp Hk HP Hin Hin Hv Hx));
      [ eapply ObjStep.xr_cou | eapply ObjStep.xr_st | eapply ObjStep.xr_ring | eapply ObjStep.xr_ter; exact T | eapply ObjStep.xr_mix
      | eapply ObjStep.xr_spawn ]; eassumption.
  Qed.

  (* the terrain lists: no hole *)
  Theorem act_ter : ObjStep.cou_keeps_t lp bm bc oc0 SafeB ObjLoop.ter_ls ->
    ObjStepSplit.step_act_row G bm Pobjl (ObjLoop.in_ring_l G bm ObjLoop.ter_ls) OLP.f_update_objects_starting_at
    /\ ObjStepSplit.step_act_row G bm Pobjl (ObjLoop.in_ring_l G bm ObjLoop.ter_ls) OLP.f_update_objects_during_time_stop.
  Proof.
    intros K. split; intros hd v le m t le' m' out HP Hin Hv _ Hx;
      pose proof Hin as Hs; eapply ObjStep.ring_slot in Hs; destruct Hs as (pool & k & Hp & Hk & ->); apply pobj_act.
    - refine (proj1 (ObjStep.rest_saX lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq HSafeB_scr HSafeB_gsv
        _ _ _ _ _ _ _ (K m) ObjLoop.ter_ls hd pool k le m t le' m' out Hp Hk HP Hin
        (conj Hin (ObjStep.ter_abd_refl G m)) Hv Hx));
      [ eapply ObjStep.xt_cou | eapply ObjStep.xt_st | eapply ObjStep.xt_ring | eapply ObjStep.xt_ter; exact (fun _ => eq_refl) | eapply ObjStep.xt_mix
      | eapply ObjStep.xt_spawn ]; eassumption.
    - refine (proj1 (ObjStep.rest_tsX lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq HSafeB_scr HSafeB_gsv
        _ _ _ _ _ _ _ (K m) ObjLoop.ter_ls hd pool k le m t le' m' out Hp Hk HP Hin
        (conj Hin (ObjStep.ter_abd_refl G m)) Hv Hx));
      [ eapply ObjStep.xt_cou | eapply ObjStep.xt_st | eapply ObjStep.xt_ring | eapply ObjStep.xt_ter; exact (fun _ => eq_refl) | eapply ObjStep.xt_mix
      | eapply ObjStep.xt_spawn ]; eassumption.
  Qed.
End ACT.
