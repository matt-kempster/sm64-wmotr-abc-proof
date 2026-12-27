(* ====================================================================== *)
(* MvRow (GOAL 2): the moving cases proved by a walk (MvRun), taken out   *)
(* of MovSplit.mov_case_rows.  KbRow.kb_rowT turns the walk's kfinalV      *)
(* into the case's row.  EVERY case is proved (mov_case_rows_all), none    *)
(* assumed.  act_freefall_land (2026-12-25) reads its actions from the     *)
(* writable table sFreefallLandAction: lvl_w's TABS pins it, LandSim turns *)
(* the run into one of LandTab.fl_fn, and MvFl walks that.                 *)
(* ====================================================================== *)

From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight Linking.
From SM64.Generated Require mario mario_actions_moving level_update.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog.
From SM64.Proofs Require Import RealFrameLinked AirborneSurface Interp.SymExec2.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirRun FfRun KbRun KbRow MovSplit MvRun MvJoin MvSk MvDs MvBr MvTa MvSl MvWk MvKa MvKb
  Tabs LandTab LandSim MvQs MvFl.
Import ListNotations.

Module MOV := mario_actions_moving.

(* the cases proved *)
Definition mov_done : list ident :=
  [MOV._act_slide_kick_slide; MOV._act_dive_slide; MOV._act_braking;
   MOV._act_turning_around; MOV._act_finish_turning_around; MOV._act_move_punching;
   MOV._act_decelerating; MOV._act_crawling; MOV._act_butt_slide;
   MOV._act_crouch_slide; MOV._act_stomach_slide; MOV._act_walking;
   MOV._act_hard_backward_ground_kb; MOV._act_hard_forward_ground_kb; MOV._act_backward_ground_kb;
   MOV._act_forward_ground_kb; MOV._act_ground_bonk].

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

(* the cases walked in shared files *)
Lemma lab_finish_turning_around : lab 1092 MOV._act_finish_turning_around = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_finish_turning_around : dm MOV._act_finish_turning_around MOV.f_act_finish_turning_around. Proof. vm_compute. reflexivity. Qed.
Lemma w_finish_turning_around : mv_walkX (Some []) tmpcx false mergeS 1092 MOV.f_act_finish_turning_around = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 0 eq_refl)). Qed.
Lemma lab_move_punching : lab 8389719 MOV._act_move_punching = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_move_punching : dm MOV._act_move_punching MOV.f_act_move_punching. Proof. vm_compute. reflexivity. Qed.
Lemma w_move_punching : mv_walkX (Some []) tmpcx false mergeS 8389719 MOV.f_act_move_punching = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 1 eq_refl)). Qed.
Lemma lab_decelerating : lab 67109962 MOV._act_decelerating = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_decelerating : dm MOV._act_decelerating MOV.f_act_decelerating. Proof. vm_compute. reflexivity. Qed.
Lemma w_decelerating : mv_walkX (Some []) tmpcx false mergeS 67109962 MOV.f_act_decelerating = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 2 eq_refl)). Qed.
Lemma lab_crawling : lab 67142728 MOV._act_crawling = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_crawling : dm MOV._act_crawling MOV.f_act_crawling. Proof. vm_compute. reflexivity. Qed.
Lemma w_crawling : mv_walkX (Some []) tmpcx false mergeS 67142728 MOV.f_act_crawling = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 3 eq_refl)). Qed.
Lemma lab_butt_slide : lab 8651858 MOV._act_butt_slide = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_butt_slide : dm MOV._act_butt_slide MOV.f_act_butt_slide. Proof. vm_compute. reflexivity. Qed.
Lemma w_butt_slide : mv_walkX (Some []) tmpcx false mergeS 8651858 MOV.f_act_butt_slide = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 4 eq_refl)). Qed.
Lemma lab_crouch_slide : lab 75531353 MOV._act_crouch_slide = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_crouch_slide : dm MOV._act_crouch_slide MOV.f_act_crouch_slide. Proof. vm_compute. reflexivity. Qed.
Lemma w_crouch_slide : mv_walkX (Some []) tmpcx false mergeS 75531353 MOV.f_act_crouch_slide = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 5 eq_refl)). Qed.
Lemma lab_stomach_slide : lab 9176147 MOV._act_stomach_slide = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_stomach_slide : dm MOV._act_stomach_slide MOV.f_act_stomach_slide. Proof. vm_compute. reflexivity. Qed.
Lemma w_stomach_slide : mv_walkX (Some []) tmpcx false mergeS 9176147 MOV.f_act_stomach_slide = true.
Proof. exact (mv_walks_in _ mvsl_check12 _ _ _ _ (nth_error_In mvsl_list 6 eq_refl)). Qed.
Lemma lab_walking : lab 67109952 MOV._act_walking = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_walking : dm MOV._act_walking MOV.f_act_walking. Proof. vm_compute. reflexivity. Qed.
Lemma w_walking : mv_walkX (Some []) tmpcx false mergeS 67109952 MOV.f_act_walking = true.
Proof. exact (mv_walks_in _ mvwk_check12 _ _ _ _ (nth_error_In mvwk_list 0 eq_refl)). Qed.
Lemma lab_hard_backward_ground_kb : lab 132192 MOV._act_hard_backward_ground_kb = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_hard_backward_ground_kb : dm MOV._act_hard_backward_ground_kb MOV.f_act_hard_backward_ground_kb. Proof. vm_compute. reflexivity. Qed.
Lemma w_hard_backward_ground_kb : mv_walkX (Some mvkbH) tmpcx false mergeS 132192 MOV.f_act_hard_backward_ground_kb = true.
Proof. exact (mv_walks_in _ mvka_check12 _ _ _ _ (nth_error_In mvka_list 0 eq_refl)). Qed.
Lemma lab_hard_forward_ground_kb : lab 132193 MOV._act_hard_forward_ground_kb = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_hard_forward_ground_kb : dm MOV._act_hard_forward_ground_kb MOV.f_act_hard_forward_ground_kb. Proof. vm_compute. reflexivity. Qed.
Lemma w_hard_forward_ground_kb : mv_walkX (Some mvkbH) tmpcx false mergeS 132193 MOV.f_act_hard_forward_ground_kb = true.
Proof. exact (mv_walks_in _ mvka_check12 _ _ _ _ (nth_error_In mvka_list 1 eq_refl)). Qed.
Lemma lab_backward_ground_kb : lab 132194 MOV._act_backward_ground_kb = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_backward_ground_kb : dm MOV._act_backward_ground_kb MOV.f_act_backward_ground_kb. Proof. vm_compute. reflexivity. Qed.
Lemma w_backward_ground_kb : mv_walkX (Some mvkbH) tmpcx false mergeS 132194 MOV.f_act_backward_ground_kb = true.
Proof. exact (mv_walks_in _ mvkb_check12 _ _ _ _ (nth_error_In mvkb_list 0 eq_refl)). Qed.
Lemma lab_forward_ground_kb : lab 132195 MOV._act_forward_ground_kb = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_forward_ground_kb : dm MOV._act_forward_ground_kb MOV.f_act_forward_ground_kb. Proof. vm_compute. reflexivity. Qed.
Lemma w_forward_ground_kb : mv_walkX (Some mvkbH) tmpcx false mergeS 132195 MOV.f_act_forward_ground_kb = true.
Proof. exact (mv_walks_in _ mvkb_check12 _ _ _ _ (nth_error_In mvkb_list 1 eq_refl)). Qed.
Lemma lab_ground_bonk : lab 132198 MOV._act_ground_bonk = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_ground_bonk : dm MOV._act_ground_bonk MOV.f_act_ground_bonk. Proof. vm_compute. reflexivity. Qed.
Lemma w_ground_bonk : mv_walkX (Some mvkbH) tmpcx false mergeS 132198 MOV.f_act_ground_bonk = true.
Proof. exact (mv_walks_in _ mvkb_check12 _ _ _ _ (nth_error_In mvkb_list 2 eq_refl)). Qed.

Lemma lab_fl : lab 67110001 MOV._act_freefall_land = true. Proof. vm_compute. reflexivity. Qed.
Lemma dm_fl : dm MOV._act_freefall_land MOV.f_act_freefall_land. Proof. vm_compute. reflexivity. Qed.
Lemma dm_sja : (prog_defmap mario.prog) ! MOV._set_jumping_action = Some (Gfun (Internal mario.f_set_jumping_action)). Proof. vm_compute. reflexivity. Qed.
(* the live cases are the proved ones and act_freefall_land *)
Lemma mov_all_b : forallb (fun x => existsb (Pos.eqb (snd x)) (MOV._act_freefall_land :: mov_done)) mov_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mov_all : forall n f, In (n, f) mov_case_list -> f <> MOV._act_freefall_land -> In f mov_done.
Proof.
  intros n f H N. pose proof (proj1 (forallb_forall _ _) mov_all_b _ H) as X.
  apply existsb_exists in X as (y & I & E). apply Pos.eqb_eq in E. cbn [snd] in E. subst y.
  destruct I as [E | I]; [congruence | exact I].
Qed.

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

(* the walks' further start fact: read_cells makes actionTimer an integer *)
Lemma tm_start : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f tmpcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros m gp E c0 (_ & _ & Lt & _) _ _ EB EZ _ f [<- | []].
  cbn [fact_holds den]. unfold addr. rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l.
  exists (c_timer c0). split; [exact Lt | apply Int.and_zero].
Qed.
Lemma tm_nlt : forall f, In f tmpcx -> fact_nlt NBF f.
Proof. intros f [<- | []]. cbn [fact_nlt nlt]. unfold Plt, NBF, RM. reflexivity. Qed.

(* a walked case's row, for a handler of any linked unit q *)
Lemma mv_case_row : forall q, linkorder q lp -> forall j mg acn f fK,
  (forall js, j = Some js -> jhelp_ok js) ->
  (prog_defmap q) ! f = Some (Gfun (Internal fK)) ->
  mv_walkX j tmpcx false mg acn fK = true ->
  (forall st, mode_of_action (Int.repr acn) st = M_Ground) -> Int.repr acn <> ACT_LEDGE_GRAB ->
  Int.eq (Int.repr acn) (Int.repr SB_ACT) || negb (MarioFoot.nostop acn) = false ->
  mov_case_row lp bm MWF acn f.
Proof.
  intros q HLO j mg acn f fK Hjs Hd Hw Hg Hnl Hsb0 fd v Hr.
  apply orb_false_iff in Hsb0 as (Hsb & NS). apply negb_false_iff in NS.
  pose proof (resolve_pin_fd lp _ _ _ _ HLO Hd Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  exact (kb_reshape _ _ _ _ _ (kb_rowT lp H12 bm Hbm _ _ _ (incl_refl _) tmpcx false tm_start False
           (mv_kfinal lp H12 Hdma Hsq Hsqf j mg acn fK tmpcx false tm_nlt Hjs Hw Hg Hnl)
           (or_introl Hsb) m t m' vr c Vm Hfw Hc Hb Hact Hfr Hev NS)).
Qed.

(* act_freefall_land *)
Lemma fl_case_row : mov_case_row lp bm MWF 67110001 MOV._act_freefall_land.
Proof.
  intros fd v Hr.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_mov lp H12) dm_fl Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  pose proof (lvl_w_tabs _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hfw)))))))) as T.
  destruct (tini_lp lp H12 MOV._sFreefallLandAction (proj1 (tini_in _ _ (or_introl eq_refl)))) as (tv & Hd & _).
  apply Genv.find_def_symbol in Hd as (bt & Hbt & _).
  destruct (SymbolicLinking.linkorder_resolves_funct lp _ _ _ (linked12_LO_mario lp H12) dm_sja) as (bj & Hbj & _).
  pose proof (fl_run lp H12 bm Hbm bt bj Hbt Hbj m t m' vr T Hev) as Hev'.
  assert (Hg : forall st, mode_of_action (Int.repr 67110001) st = M_Ground)
    by (intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity).
  assert (Hnl : Int.repr 67110001 <> ACT_LEDGE_GRAB) by (vm_compute; discriminate).
  assert (Hsb : Int.eq (Int.repr 67110001) (Int.repr SB_ACT) = false) by (vm_compute; reflexivity).
  exact (kb_reshape _ _ _ _ _ (kb_rowT lp H12 bm Hbm 67110001 fl_fn _ (incl_refl _) tmpcx false tm_start False
           (mq_kfinal lp H12 Hdma Hsq Hsqf 67110001 fl_fn fl_check12 Hg Hnl)
           (or_introl Hsb) m t m' vr c Vm Hfw Hc Hb Hact Hfr Hev' eq_refl)).
Qed.

(* one proved case: its label, its body, its walk *)
Local Ltac mvcase L D W :=
  match goal with Hin : In (?n, _) mov_case_list |- _ =>
    pose proof (lab_ok _ _ L n Hin) as -> end;
  let X := fresh in pose proof (fun J => mv_case_row _ (linked12_LO_mov lp H12) _ _ _ _ _ J D W) as X; apply X; clear X;
    [ intros js E; try discriminate E; injection E as <-; first [exact mvnil_ok | exact mvkbH_ok]
    | intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
    | vm_compute; discriminate | vm_compute; reflexivity ].

Theorem mov_case_rows_all : mov_case_rows lp bm MWF.
Proof.
  intros n f Hin.
  destruct (Pos.eq_dec f MOV._act_freefall_land) as [-> | N0];
    [rewrite (lab_ok _ _ lab_fl n Hin); exact fl_case_row |].
  destruct (Pos.eq_dec f MOV._act_slide_kick_slide) as [-> | N1]; [mvcase lab_sks dm_sks skscheck12 |].
  destruct (Pos.eq_dec f MOV._act_dive_slide) as [-> | N2]; [mvcase lab_ds dm_ds dscheck12 |].
  destruct (Pos.eq_dec f MOV._act_braking) as [-> | N3]; [mvcase lab_br dm_br brcheck12 |].
  destruct (Pos.eq_dec f MOV._act_turning_around) as [-> | N4]; [mvcase lab_ta dm_ta tacheck12 |].
  destruct (Pos.eq_dec f MOV._act_finish_turning_around) as [-> | M0]; [mvcase lab_finish_turning_around dm_finish_turning_around w_finish_turning_around |].
  destruct (Pos.eq_dec f MOV._act_move_punching) as [-> | M1]; [mvcase lab_move_punching dm_move_punching w_move_punching |].
  destruct (Pos.eq_dec f MOV._act_decelerating) as [-> | M2]; [mvcase lab_decelerating dm_decelerating w_decelerating |].
  destruct (Pos.eq_dec f MOV._act_crawling) as [-> | M3]; [mvcase lab_crawling dm_crawling w_crawling |].
  destruct (Pos.eq_dec f MOV._act_butt_slide) as [-> | M4]; [mvcase lab_butt_slide dm_butt_slide w_butt_slide |].
  destruct (Pos.eq_dec f MOV._act_crouch_slide) as [-> | M5]; [mvcase lab_crouch_slide dm_crouch_slide w_crouch_slide |].
  destruct (Pos.eq_dec f MOV._act_stomach_slide) as [-> | M6]; [mvcase lab_stomach_slide dm_stomach_slide w_stomach_slide |].
  destruct (Pos.eq_dec f MOV._act_walking) as [-> | M7]; [mvcase lab_walking dm_walking w_walking |].
  destruct (Pos.eq_dec f MOV._act_hard_backward_ground_kb) as [-> | M8]; [mvcase lab_hard_backward_ground_kb dm_hard_backward_ground_kb w_hard_backward_ground_kb |].
  destruct (Pos.eq_dec f MOV._act_hard_forward_ground_kb) as [-> | M9]; [mvcase lab_hard_forward_ground_kb dm_hard_forward_ground_kb w_hard_forward_ground_kb |].
  destruct (Pos.eq_dec f MOV._act_backward_ground_kb) as [-> | M10]; [mvcase lab_backward_ground_kb dm_backward_ground_kb w_backward_ground_kb |].
  destruct (Pos.eq_dec f MOV._act_forward_ground_kb) as [-> | M11]; [mvcase lab_forward_ground_kb dm_forward_ground_kb w_forward_ground_kb |].
  destruct (Pos.eq_dec f MOV._act_ground_bonk) as [-> | M12]; [mvcase lab_ground_bonk dm_ground_bonk w_ground_bonk |].
  exfalso. pose proof (mov_all n f Hin N0) as I. unfold mov_done in I. cbn [In] in I. intuition congruence.
Qed.
End MVCASES.
