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
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit KbRun KbRow MovSplit MvRun MvSk MvDs MvBr MvTa.
Import ListNotations.

Module MOV := mario_actions_moving.

(* the cases proved *)
Definition mov_done : list ident :=
  [MOV._act_slide_kick_slide; MOV._act_dive_slide; MOV._act_braking; MOV._act_turning_around].

(* f is listed under the label k only, and is the body fK *)
Definition lab (k : Z) (f : ident) : bool :=
  forallb (fun x => if Pos.eqb (snd x) f then Z.eqb (fst x) k else true) mov_case_list.
Lemma lab_ok : forall k f, lab k f = true -> forall n, In (n, f) mov_case_list -> n = k.
Proof.
  intros k f L n H. pose proof (proj1 (forallb_forall _ _) L _ H) as X.
  cbn [fst snd] in X. rewrite Pos.eqb_refl in X. apply Z.eqb_eq in X. exact X.
Qed.
Lemma lab_sks : lab SKSN MOV._act_slide_kick_slide = true. Proof. vm_compute. reflexivity. Qed.
Lemma lab_ds : lab DSN MOV._act_dive_slide = true. Proof. vm_compute. reflexivity. Qed.
Lemma lab_br : lab BRN MOV._act_braking = true. Proof. vm_compute. reflexivity. Qed.
Lemma lab_ta : lab TAN MOV._act_turning_around = true. Proof. vm_compute. reflexivity. Qed.

Local Notation dm f fK := ((prog_defmap MOV.prog) ! f = Some (Gfun (Internal fK))).
Lemma dm_sks : dm MOV._act_slide_kick_slide MOV.f_act_slide_kick_slide. Proof. vm_compute. reflexivity. Qed.
Lemma dm_ds : dm MOV._act_dive_slide MOV.f_act_dive_slide. Proof. vm_compute. reflexivity. Qed.
Lemma dm_br : dm MOV._act_braking MOV.f_act_braking. Proof. vm_compute. reflexivity. Qed.
Lemma dm_ta : dm MOV._act_turning_around MOV.f_act_turning_around. Proof. vm_compute. reflexivity. Qed.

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
Lemma mv_case_row : forall j mg acn f fK,
  (prog_defmap MOV.prog) ! f = Some (Gfun (Internal fK)) ->
  mv_walkX j [] false mg acn fK = true ->
  (forall st, mode_of_action (Int.repr acn) st = M_Ground) -> Int.repr acn <> ACT_LEDGE_GRAB ->
  Int.eq (Int.repr acn) (Int.repr SB_ACT) = false ->
  mov_case_row lp bm MWF acn f.
Proof.
  intros j mg acn f fK Hd Hw Hg Hnl Hsb fd v Hr.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_mov lp H12) Hd Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  exact (kb_reshape _ _ _ _ (kb_rowT lp H12 bm Hbm _ _ _ (incl_refl _) [] false
           (fun _ _ _ _ _ _ _ _ _ _ f0 H => False_ind _ H) (mv_kfinal_all lp H12 Hdma Hsq Hsqf _ _ _ _ Hw Hg Hnl)
           (or_introl Hsb) m t m' vr c Vm Hfw Hc Hb Hact Hfr Hev)).
Qed.

(* what stays assumed *)
Definition mov_rest_rows : Prop :=
  forall n f, In (n, f) mov_case_list -> ~ In f mov_done -> mov_case_row lp bm MWF n f.

(* one proved case: its label, its body, its walk *)
Local Ltac mvcase L D W :=
  match goal with Hin : In (?n, _) mov_case_list |- _ =>
    pose proof (lab_ok _ _ L n Hin) as -> end;
  apply (mv_case_row _ _ _ _ _ D W);
    [ intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
    | vm_compute; discriminate | vm_compute; reflexivity ].

Theorem mov_case_rows_rest : mov_rest_rows -> mov_case_rows lp bm MWF.
Proof.
  intros Hrest n f Hin.
  destruct (Pos.eq_dec f MOV._act_slide_kick_slide) as [-> | N1]; [mvcase lab_sks dm_sks skscheck12 |].
  destruct (Pos.eq_dec f MOV._act_dive_slide) as [-> | N2]; [mvcase lab_ds dm_ds dscheck12 |].
  destruct (Pos.eq_dec f MOV._act_braking) as [-> | N3]; [mvcase lab_br dm_br brcheck12 |].
  destruct (Pos.eq_dec f MOV._act_turning_around) as [-> | N4]; [mvcase lab_ta dm_ta tacheck12 |].
  apply (Hrest n f Hin). unfold mov_done. cbn [In]. intuition congruence.
Qed.
End MVCASES.
