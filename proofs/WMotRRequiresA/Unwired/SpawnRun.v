(* ======================================================================= *)
(* SpawnRun.v -- act_spawn_no_spin_airborne (6450), run for real from the    *)
(* entry point: Mario's x and z are what they were.                         *)
(*   sma_run    set_mario_action(m, 4915, 0): bytes 4..8 and 12..32 of his   *)
(*              state only                                                  *)
(*   hk_world, hk_quiet   the wall searches' world through HoldKeep.HK       *)
(*   spawn_run  the handler                                                 *)
(* Section hypotheses left: FWC (WallMiss, buddy branch); SMA, about          *)
(* set_mario_animation: HK and Mario's state kept (from SmaFoot.sma_foot by   *)
(* off_hk).  The rest are facts of the memory at the call: vel y in          *)
(* [-100, 100], waterLevel -11000, his object and body state off his state.  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario mario_step mario_actions_cutscene level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts LidHold LidPlat WallOff HoldMore HoldKeep CopyHold WallStay SpawnStay StepCalls QStep GravStep AirStay.
Import ListNotations.
Module MS := mario_step.
Module SC := surface_collision.
Module CUT := mario_actions_cutscene.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation x := (fi (-67)).
Local Notation z := (fi (-16)).

(* ---- 1. the world through HK ---- *)
Section HKW.
Variables (ge : genv) (bm : block) (m m' : mem).
Hypothesis K : HK ge m m'.
Hypothesis N : Ple (Mem.nextblock m) (Mem.nextblock m').
Hypothesis WO : world ge bm m.
Lemma vb_up : forall b, Mem.valid_block m b -> Mem.valid_block m' b.
Proof using N. intros b V. unfold Mem.valid_block in *. eapply Plt_Ple_trans; eassumption. Qed.
Lemma hk_wh : forall c hd, wall_hd ge m' c hd -> wall_hd ge m c hd.
Proof using K. exact (whd_eq ge m m' K). Qed.
Lemma hk_wf : forall hd, part_head ge m hd -> wf_list m (W ge bm) hd -> wf_list m' (W ge bm) hd.
Proof using All.
  intros hd P H. pose proof (fun b o d => hk_node _ _ _ K hd b o d P) as C. clear P.
  induction H as [ | bn on nx V Nw L _ IH ]; [ constructor | ].
  apply wf_cons with nx; [ exact (vb_up _ V) | exact Nw | | ].
  - cbn [Mem.loadv] in *. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
  - apply IH. intros b o d Nd D. exact (C b o d (nd_next _ _ _ _ _ _ L Nd) D).
Qed.
Theorem hk_world : world ge bm m'.
Proof using All.
  split.
  - intros b S. exact (vb_up _ (w_st _ _ _ WO _ S)).
  - intros id bp I S. destruct (w_pt _ _ _ WO _ _ I S) as (V & Nw). exact (conj (vb_up _ V) Nw).
  - intros c hd H. exact (w_rg _ _ _ WO _ _ (hk_wh _ _ H)).
  - intros hd P. apply (part_iff ge m m' K) in P. exact (hk_wf hd P (w_ls _ _ _ WO _ P)).
  - intros hd b o P O. apply (part_iff ge m m' K) in P. apply (on_iff ge m m' K _ _ P) in O.
    destruct (w_sf _ _ _ WO _ _ _ P O) as (V & Nw). exact (conj (vb_up _ V) Nw).
Qed.
Theorem hk_quiet : forall X Z, quiet ge m X Z -> quiet ge m' X Z.
Proof using All.
  intros X Z (c & Ec & Q). exists c. split; [ exact Ec | ]. intros hd s y r H O Fy Fr Hr.
  pose proof (hk_wh _ _ H) as H0. pose proof (wh_ph ge _ _ _ H0 (w_rg _ _ _ WO _ _ H0)) as P. apply (on_iff ge m m' K _ _ P) in O.
  intros b o ->. destruct (Q hd _ y r H0 O Fy Fr Hr b o eq_refl) as (R & w & Wf & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  assert (E : forall ch d, 0 <= d -> d + size_chunk ch <= 48 -> CM.load ch m' b (u o + d) = CM.load ch m b (u o + d)).
  { intros ch d D1 D2. rewrite !CM.load_eq. pose proof (hk_surf _ _ _ K hd b o ch d P O D1 D2) as S. unfold samev, same, Ptrofs.add in S.
    pose proof (Ptrofs.unsigned_range o). pose proof (size_chunk_pos ch).
    rewrite (Ptrofs.unsigned_repr d) in S by num. rewrite Ptrofs.unsigned_repr in S by num. exact S. }
  unfold rd_wf in *. rewrite !E by (cbn [size_chunk]; lia). exact Wf.
Qed.
End HKW.

Section R.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis FWC : forall m bd x y0 z oy r t m' vr,
  Mem.load Mfloat32 m bd 0 = Some (Vsingle x) -> Mem.load Mfloat32 m bd 4 = Some (Vsingle y0) ->
  Mem.load Mfloat32 m bd 8 = Some (Vsingle z) -> Mem.load Mfloat32 m bd 12 = Some (Vsingle oy) ->
  Mem.load Mfloat32 m bd 16 = Some (Vsingle r) -> Float32.cmp Cle r f50 = true -> clean ge m x (Float32.add y0 oy) z r ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr bd (Ptrofs.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ fr (fun b i => b = bd /\ 22 <= i < 24 \/ numcalls ge b i) m m'.
Notation evf := (eval_funcall function_entry2 ge).
Variables (bm : block).

(* ---- 2. set_mario_action(m, 4915, 0) ---- *)
Hypothesis Rcu : resolves_to ge mario._set_mario_action_cutscene mario.f_set_mario_action_cutscene.
Ltac pt d := fpt ge Hcenv Hcm bm mario._m d.
Ltac sw := let n := fresh "n" in let E := fresh "E" in intros n E;
  match type of E with sem_switch_arg (Vint ?i) _ = _ => change (Some (Int.unsigned i) = Some n) in E;
    let r := eval vm_compute in (Int.unsigned i) in change (Int.unsigned i) with r in E end; injection E as <-;
  cbn [select_switch select_switch_case select_switch_default seq_of_labeled_statement zeq Z.eq_dec]; 
  match goal with |- wp _ _ ?s _ _ _ => let s' := eval vm_compute in s in idtac end.
Theorem cut_same : forall m va t m' vr, evf m (Internal mario.f_set_mario_action_cutscene) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 4915); va] t m' vr ->
  m' = m /\ vr = Vint (Int.repr 4915).
Proof using All.
  intros m va t m' vr H. fstart mario.f_set_mario_action_cutscene.
  stp. apply wp_switch; [ exact Hcenv | ]. evs. sw. 
  match goal with |- ?G => idtac "=====GG" G end.
Abort.
End R.
