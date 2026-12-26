(* ====================================================================== *)
(* StCutWk (GOAL 2): the StCut walks of the eight standing / cutscene     *)
(* handlers that make a call the walk has no region for: sleeping,        *)
(* waking up, the three deaths, the spawn landing, putting on a cap and   *)
(* reading a sign.                                                        *)
(* vm_cast_no_check: the kernel computes them once, at Qed.               *)
(* ====================================================================== *)

From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps AST Integers Globalenvs Ctypes Clight Linking.
From SM64.Generated Require mario_actions_stationary mario_actions_cutscene.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.SymExec2 Interp.LinkGenv HeightInvariant HeightMoveCatalog.
From SM64.Proofs.WMotRRequiresA Require Import AirXc AirRun FfRun WithGe MvRun MvJoin StWk StCut.
From SM64.Proofs.WMotRRequiresA Require FfWorld.
Import ListNotations.
Local Open Scope Z_scope.

(* walked in place, for its level_trigger_warp *)
Definition cutH : jhelp := [(CUT._common_death_handler, CUT.f_common_death_handler)].
Lemma dmh_common_death_handler : (prog_defmap CUT.prog) ! CUT._common_death_handler = Some (Gfun (Internal CUT.f_common_death_handler)).
Proof. vm_compute. reflexivity. Qed.
Lemma cutH_ok : jhelp_ok cutH.
Proof.
  intros id f [E | []] lp H12 fd Hl. injection E as <- <-.
  exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_cut lp H12) dmh_common_death_handler) Hl).
Qed.

(* the handlers' own actions, and ACT_IDLE, which two of them set before
   their last calls *)
Definition cut_acts : list Z :=
  [205521409; 201327107; 201327108; 135953; 135957; 135958; 4915; 4925; 4872].
Lemma cut_acts_ok : forall a, In a cut_acts ->
  (forall st, mode_of_action (Int.repr a) st = M_Ground)
  /\ Int.repr a <> ACT_LEDGE_GRAB /\ Int.eq (Int.repr a) (Int.repr FfWorld.SB_ACT) = false.
Proof.
  intros a I. unfold cut_acts in I. cbn [In] in I.
  repeat (destruct I as [<- | I];
    [split; [intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
            | split; [vm_compute; discriminate | vm_compute; reflexivity]] |]).
  destruct I.
Qed.

Definition cutwk : Type := (list fact * Z * function)%type.
Definition cut_walk (g : genv) (w : cutwk) : bool :=
  let '(pcx, acn, fK) := w in cut_ok stH mergeS pcx cut_acts cutH acn g fK.
Definition cut_list : list cutwk :=
  [(dpcx, 201327107, STA.f_act_sleeping);
   (dpcx, 201327108, STA.f_act_waking_up);
   (tmpcx, 135953, CUT.f_act_standing_death);
   (tmpcx, 135957, CUT.f_act_death_on_stomach);
   (tmpcx, 135958, CUT.f_act_death_on_back);
   (tmpcx, 4915, CUT.f_act_spawn_no_spin_landing);
   (tmpcx, 4925, CUT.f_act_putting_on_cap);
   (tmpcx, 4872, CUT.f_act_reading_sign)].
Definition cut_walks : bool := with_ge ge12 false (fun g => forallb (cut_walk g) cut_list).
Lemma cut_check12 : cut_walks = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cut_walks_in : forall lp, linked12 lp -> forall pcx acn fK, In (pcx, acn, fK) cut_list ->
  cut_ok stH mergeS pcx cut_acts cutH acn (globalenv lp) fK = true.
Proof.
  intros lp H12 pcx acn fK I. pose proof cut_check12 as W. unfold cut_walks, with_ge in W.
  rewrite (ge12_ok lp H12) in W. exact (proj1 (forallb_forall _ _) W _ I).
Qed.
