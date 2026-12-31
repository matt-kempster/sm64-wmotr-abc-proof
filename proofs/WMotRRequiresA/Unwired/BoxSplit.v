(* BoxSplit.v -- BoxLoop.loop_split with the run of cur_obj_scale kept.                                                             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Tabs TabDef.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
Import ListNotations.
Local Open Scope Z_scope.

From SM64.Proofs.WMotRRequiresA Require Import BoxLoop.
Local Open Scope Z_scope.
Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco bt : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Sbt : Genv.find_symbol ge BA._sExclamationBoxActions = Some bt.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Nbt : bt <> Ob.
Hypothesis Fact : forall n f fn, nth_error Tabs.box_acts n = Some f -> nth_error acts n = Some fn -> is_fn ge f fn.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Hypothesis Fscl : is_fn ge OH._cur_obj_scale OH.f_cur_obj_scale.
Hypothesis Fcaf : is_fn ge OH._cur_obj_call_action_function OH.f_cur_obj_call_action_function.
Theorem split_ev : forall m a t m' vr, cur m -> Mem.load Mint32 m Ob (oo + 332) = Some (Vint (Int.repr a)) -> 0 <= a <= 5 -> TabDef.TABS ge m -> Mem.valid_block m bt ->
  eval_funcall function_entry2 ge m (Internal BA.f_bhv_exclamation_box_loop) [] t m' vr ->
  exists mm fn t0 vr0 t1 vr1, eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_scale) [Vsingle (Float32.of_bits (Int.repr 1073741824))] t0 mm vr0 /\ fr (RG Psc) m mm /\ scales Ob oo mm 2 /\ nth_error acts (Z.to_nat a) = Some fn
    /\ eval_funcall function_entry2 ge mm (Internal fn) [] t1 m' vr1.
Proof.
  intros m a t m' vr Lc La Ha TB Vb H. fstart BA.f_bhv_exclamation_box_loop.
  g3. callee Fscl m1 EV1. pose proof EV1 as EV0. eapply scl_run in EV1; [ | exact Hcenv | exact Sco | exact Hoo | exact Nco | exact Lc ]. destruct EV1 as (F1 & S1). evs.
  g3. intros p Ep. change (Some (Vptr bt Ptrofs.zero) = Some p) in Ep. injection Ep as <-. callee Fcaf m2 EV2. unfold Post; evs.
  assert (La1 : Mem.load Mint32 m1 Ob (oo + 332) = Some (Vint (Int.repr a))).
  { apply (ld_fr Ob oo Psc _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Psc; intros; lia | exact La ]. }
  assert (Lc1 : cur m1) by exact (cur_fr _ _ _ Nco _ _ _ F1 Lc).
  assert (Rt : forall z v, Mem.load Mint32 m1 bt z = Some v -> Mem.load Mint32 m bt z = Some v).
  { intros z v L. rewrite <- L. symmetry. apply (fr_load _ _ _ _ _ _ F1 Vb). intros i _ (E & _). exact (Nbt E). }
  edestruct caf_run with (m := m1) (a := a) as (fn & t3 & vr3 & Hn & Ev); [ .. | eexists m1, fn, _, _, t3, vr3; split; [ exact EV0 | exact (conj F1 (conj S1 (conj Hn Ev))) ] ]; try eassumption.
  intros z v L. exact (Tabs.read_box ge m TB bt z v Sbt (Rt z v L)).
Qed.
End B.
