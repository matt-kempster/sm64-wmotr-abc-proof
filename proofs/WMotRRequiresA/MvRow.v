(* ====================================================================== *)
(* MvRow (GOAL 2): the moving cases proved by a walk (MvRun), taken out   *)
(* of MovSplit.mov_case_rows.  KbRow.kb_rowT turns the walk's kfinalT      *)
(* into the case's row; what is left is mov_rest_rows: one assumed row per *)
(* case not on mov_done.                                                  *)
(* ====================================================================== *)

From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight Linking.
From SM64.Generated Require mario_actions_moving level_update.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog.
From SM64.Proofs Require Import RealFrameLinked AirborneSurface.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit KbRun KbRow MovSplit MvRun MvSk.
Import ListNotations.

Module MOV := mario_actions_moving.

(* the cases proved *)
Definition mov_done : list ident := [MOV._act_slide_kick_slide].

Lemma sks_label_b : forallb (fun x => if Pos.eqb (snd x) MOV._act_slide_kick_slide then Z.eqb (fst x) SKSN else true)
  mov_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sks_label : forall n, In (n, MOV._act_slide_kick_slide) mov_case_list -> n = SKSN.
Proof.
  intros n H. pose proof (proj1 (forallb_forall _ _) sks_label_b _ H) as X.
  cbn [fst snd] in X. rewrite Pos.eqb_refl in X. apply Z.eqb_eq in X. exact X.
Qed.
Lemma dm_sks : (prog_defmap MOV.prog) ! MOV._act_slide_kick_slide
  = Some (Gfun (Internal MOV.f_act_slide_kick_slide)).
Proof. vm_compute. reflexivity. Qed.

Section MVCASES.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.

(* a walked case's row *)
Lemma mv_case_row : forall mg acn f fK,
  (prog_defmap MOV.prog) ! f = Some (Gfun (Internal fK)) ->
  mv_walk mg acn fK = true ->
  (forall st, mode_of_action (Int.repr acn) st = M_Ground) -> Int.repr acn <> ACT_LEDGE_GRAB ->
  Int.eq (Int.repr acn) (Int.repr SB_ACT) = false ->
  mov_case_row lp bm MWF acn f.
Proof.
  intros mg acn f fK Hd Hw Hg Hnl Hsb fd v Hr.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_mov lp H12) Hd Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  exact (kb_reshape _ _ _ _ (kb_rowT lp H12 bm Hbm _ _ (mv_kfinal_all lp H12 Hdma Hsq Hsqf _ _ _ Hw Hg Hnl)
           (or_introl Hsb) m t m' vr c Vm Hfw Hc Hb Hact Hfr Hev)).
Qed.

(* what stays assumed *)
Definition mov_rest_rows : Prop :=
  forall n f, In (n, f) mov_case_list -> ~ In f mov_done -> mov_case_row lp bm MWF n f.

Theorem mov_case_rows_rest : mov_rest_rows -> mov_case_rows lp bm MWF.
Proof.
  intros Hrest n f Hin.
  destruct (Pos.eq_dec f MOV._act_slide_kick_slide) as [-> | N1].
  { pose proof (sks_label n Hin) as ->.
    apply (mv_case_row _ _ _ _ dm_sks skscheck12);
      [ intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
      | vm_compute; discriminate | vm_compute; reflexivity ]. }
  apply (Hrest n f Hin). unfold mov_done. intros [E | []]. exact (N1 (eq_sym E)).
Qed.
End MVCASES.
