(* LidOpen.v -- the closed-cannon lid's loop at action 2, timer 80 is one run of its init: the unlocked lid's removal is one function *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead LidHold LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Section LS.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Fini : is_fn ge OB._bhv_cannon_closed_init OB.f_bhv_cannon_closed_init.
Hypothesis Fact : is_fn ge OB._cannon_door_act_opening OB.f_cannon_door_act_opening.
Definition ini (m m' : mem) : Prop := exists t vr, eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_init) [] t m' vr.
Theorem act_ini : forall m t0 m' vr, at_lid Ob bco oo m 2 80 ->
  eval_funcall function_entry2 ge m (Internal OB.f_cannon_door_act_opening) [] t0 m' vr -> ini m m'.
Proof using All.
  intros m t0 m' vr (Lc & La & Lt) H.
  fstart OB.f_cannon_door_act_opening. pose proof (fr_refl (Rl Ob oo) m) as F.
  go. rewrite eq_repr by lia. change (80 =? 0) with false. evs. go.
  rewrite lt_repr by lia. change (80 <? 30) with false. evs. go.
  rewrite eq_repr by lia. change (80 =? 80) with true. evs. go.
  callee Fini m2 EV. stp. unfold Post; evs. eexists. eexists. exact EV.
Qed.
Theorem loop_ini : forall m t0 m' vr, at_lid Ob bco oo m 2 80 ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_loop) [] t0 m' vr -> ini m m'.
Proof using All.
  intros m t0 m' vr (Lc & La & Lt) H. pose proof (fr_refl (Rl Ob oo) m) as F.
  fstart OB.f_bhv_cannon_closed_loop. go. swi. change (Int.unsigned (Int.repr 2)) with 2.
  rewrite sel_2 by lia. cbn [seq_of_labeled_statement]. go. callee Fact m2 EV.
  pose proof (act_ini m _ m2 _ (conj Lc (conj La Lt)) EV) as R. go. unfold Post; evs. exact R.
Qed.
End LS.
