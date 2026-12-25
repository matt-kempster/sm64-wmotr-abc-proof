(* ====================================================================== *)
(* StRow (GOAL 2): the standing, object and cutscene cases proved by a    *)
(* walk (StWk), taken out of StatSplit's three case-row lists, as MvRow   *)
(* does for the moving group.  What is left is st_rest_rows: one assumed  *)
(* row per case not on st_done.                                           *)
(* ====================================================================== *)

From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Ctypesdefs Cop Clight Linking.
From SM64.Generated Require mario_actions_stationary mario_actions_object mario_actions_cutscene level_update.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRWorld.
From SM64.Proofs Require Import RealFrameLinked AirborneSurface Interp.SymExec2.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirRun FfRun KbRun KbRow MovSplit StatSplit MvRun MvJoin MvRow StWk.
Import ListNotations.

(* the cases proved *)
Definition st_done : list ident :=
  [StWk.STA._act_panting;
   StWk.STA._act_standing_against_wall;
   StWk.STA._act_shivering;
   StWk.STA._act_crouching;
   StWk.STA._act_start_crouching;
   StWk.STA._act_stop_crouching;
   StWk.STA._act_start_crawling;
   StWk.STA._act_stop_crawling;
   StWk.STA._act_slide_kick_slide_stop;
   StWk.STA._act_freefall_land_stop;
   StWk.STA._act_ground_pound_land;
   StWk.STA._act_braking_stop;
   StWk.STA._act_butt_slide_stop;
   StWk.OBJ._act_stomach_slide_stop;
   StWk.CUT._act_head_stuck_in_ground;
   StWk.CUT._act_butt_stuck_in_ground;
   StWk.CUT._act_feet_stuck_in_ground;
   StWk.CUT._act_waiting_for_dialog;
   StWk.STA._act_idle;
   StWk.STA._act_start_sleeping;
   StWk.OBJ._act_punching;
   StWk.CUT._act_reading_npc_dialog].
Definition st_case_list : list (Z * ident) := sta_case_list ++ obj_case_list ++ cut_case_list.

(* q: the group's dispatcher calls mario_update_quicksand before its switch
   (StatSplit.qs_done) *)
Definition st_case_listq (q : bool) : list (Z * ident) :=
  if q then sta_case_list ++ obj_case_list else cut_case_list.
Lemma st_listq_in : forall q x, In x (st_case_listq q) -> In x st_case_list.
Proof. intros [|] x I; unfold st_case_list; cbn [st_case_listq] in I; rewrite ?in_app_iff in *; tauto. Qed.
(* f is a case of a group with the quicksand call *)
Definition nocut (f : ident) : bool := forallb (fun x => negb (Pos.eqb (snd x) f)) cut_case_list.
Lemma nocut_q : forall q n f, nocut f = true -> In (n, f) (st_case_listq q) -> q = true.
Proof.
  intros [|] n f N I; [reflexivity |]. pose proof (proj1 (forallb_forall _ _) N _ I) as X.
  cbn [snd] in X. rewrite Pos.eqb_refl in X. discriminate X.
Qed.

(* f is listed under the label k only *)
Definition slab (k : Z) (f : ident) : bool :=
  forallb (fun x => if Pos.eqb (snd x) f then Z.eqb (fst x) k else true) st_case_list.
Lemma slab_ok : forall k f, slab k f = true -> forall n, In (n, f) st_case_list -> n = k.
Proof.
  intros k f L n H. pose proof (proj1 (forallb_forall _ _) L _ H) as X.
  cbn [fst snd] in X. rewrite Pos.eqb_refl in X. apply Z.eqb_eq in X. exact X.
Qed.

Lemma sl_panting : slab 205521413 StWk.STA._act_panting = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_panting : (prog_defmap StWk.STA.prog) ! StWk.STA._act_panting = Some (Gfun (Internal StWk.STA.f_act_panting)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_panting : mv_walkX (Some stH) tmpcx false mergeS 205521413 StWk.STA.f_act_panting = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 0 eq_refl)). Qed.
Lemma sl_standing_against_wall : slab 205521417 StWk.STA._act_standing_against_wall = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_standing_against_wall : (prog_defmap StWk.STA.prog) ! StWk.STA._act_standing_against_wall = Some (Gfun (Internal StWk.STA.f_act_standing_against_wall)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_standing_against_wall : mv_walkX (Some stH) tmpcx false mergeS 205521417 StWk.STA.f_act_standing_against_wall = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 1 eq_refl)). Qed.
Lemma sl_shivering : slab 205521419 StWk.STA._act_shivering = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_shivering : (prog_defmap StWk.STA.prog) ! StWk.STA._act_shivering = Some (Gfun (Internal StWk.STA.f_act_shivering)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_shivering : mv_walkX (Some stH) tmpcx false mergeS 205521419 StWk.STA.f_act_shivering = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 2 eq_refl)). Qed.
Lemma sl_crouching : slab 201359904 StWk.STA._act_crouching = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_crouching : (prog_defmap StWk.STA.prog) ! StWk.STA._act_crouching = Some (Gfun (Internal StWk.STA.f_act_crouching)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_crouching : mv_walkX (Some stH) tmpcx false mergeS 201359904 StWk.STA.f_act_crouching = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 3 eq_refl)). Qed.
Lemma sl_start_crouching : slab 201359905 StWk.STA._act_start_crouching = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_start_crouching : (prog_defmap StWk.STA.prog) ! StWk.STA._act_start_crouching = Some (Gfun (Internal StWk.STA.f_act_start_crouching)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_start_crouching : mv_walkX (Some stH) tmpcx false mergeS 201359905 StWk.STA.f_act_start_crouching = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 4 eq_refl)). Qed.
Lemma sl_stop_crouching : slab 201359906 StWk.STA._act_stop_crouching = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_stop_crouching : (prog_defmap StWk.STA.prog) ! StWk.STA._act_stop_crouching = Some (Gfun (Internal StWk.STA.f_act_stop_crouching)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_stop_crouching : mv_walkX (Some stH) tmpcx false mergeS 201359906 StWk.STA.f_act_stop_crouching = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 5 eq_refl)). Qed.
Lemma sl_start_crawling : slab 201359907 StWk.STA._act_start_crawling = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_start_crawling : (prog_defmap StWk.STA.prog) ! StWk.STA._act_start_crawling = Some (Gfun (Internal StWk.STA.f_act_start_crawling)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_start_crawling : mv_walkX (Some stH) tmpcx false mergeS 201359907 StWk.STA.f_act_start_crawling = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 6 eq_refl)). Qed.
Lemma sl_stop_crawling : slab 201359908 StWk.STA._act_stop_crawling = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_stop_crawling : (prog_defmap StWk.STA.prog) ! StWk.STA._act_stop_crawling = Some (Gfun (Internal StWk.STA.f_act_stop_crawling)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_stop_crawling : mv_walkX (Some stH) tmpcx false mergeS 201359908 StWk.STA.f_act_stop_crawling = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 7 eq_refl)). Qed.
Lemma sl_slide_kick_slide_stop : slab 134218277 StWk.STA._act_slide_kick_slide_stop = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_slide_kick_slide_stop : (prog_defmap StWk.STA.prog) ! StWk.STA._act_slide_kick_slide_stop = Some (Gfun (Internal StWk.STA.f_act_slide_kick_slide_stop)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_slide_kick_slide_stop : mv_walkX (Some stH) tmpcx false mergeS 134218277 StWk.STA.f_act_slide_kick_slide_stop = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 8 eq_refl)). Qed.
Lemma sl_freefall_land_stop : slab 201327154 StWk.STA._act_freefall_land_stop = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_freefall_land_stop : (prog_defmap StWk.STA.prog) ! StWk.STA._act_freefall_land_stop = Some (Gfun (Internal StWk.STA.f_act_freefall_land_stop)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_freefall_land_stop : mv_walkX (Some stH) tmpcx false mergeS 201327154 StWk.STA.f_act_freefall_land_stop = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 9 eq_refl)). Qed.
Lemma sl_ground_pound_land : slab 8389180 StWk.STA._act_ground_pound_land = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_ground_pound_land : (prog_defmap StWk.STA.prog) ! StWk.STA._act_ground_pound_land = Some (Gfun (Internal StWk.STA.f_act_ground_pound_land)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_ground_pound_land : mv_walkX (Some stH) tmpcx false mergeS 8389180 StWk.STA.f_act_ground_pound_land = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 10 eq_refl)). Qed.
Lemma sl_braking_stop : slab 201327165 StWk.STA._act_braking_stop = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_braking_stop : (prog_defmap StWk.STA.prog) ! StWk.STA._act_braking_stop = Some (Gfun (Internal StWk.STA.f_act_braking_stop)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_braking_stop : mv_walkX (Some stH) tmpcx false mergeS 201327165 StWk.STA.f_act_braking_stop = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 11 eq_refl)). Qed.
Lemma sl_butt_slide_stop : slab 201327166 StWk.STA._act_butt_slide_stop = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_butt_slide_stop : (prog_defmap StWk.STA.prog) ! StWk.STA._act_butt_slide_stop = Some (Gfun (Internal StWk.STA.f_act_butt_slide_stop)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_butt_slide_stop : mv_walkX (Some stH) tmpcx false mergeS 201327166 StWk.STA.f_act_butt_slide_stop = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 12 eq_refl)). Qed.
Lemma sl_stomach_slide_stop : slab 902 StWk.OBJ._act_stomach_slide_stop = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_stomach_slide_stop : (prog_defmap StWk.OBJ.prog) ! StWk.OBJ._act_stomach_slide_stop = Some (Gfun (Internal StWk.OBJ.f_act_stomach_slide_stop)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_stomach_slide_stop : mv_walkX (Some stH) tmpcx false mergeS 902 StWk.OBJ.f_act_stomach_slide_stop = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 13 eq_refl)). Qed.
Lemma sl_head_stuck_in_ground : slab 131898 StWk.CUT._act_head_stuck_in_ground = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_head_stuck_in_ground : (prog_defmap StWk.CUT.prog) ! StWk.CUT._act_head_stuck_in_ground = Some (Gfun (Internal StWk.CUT.f_act_head_stuck_in_ground)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_head_stuck_in_ground : mv_walkX (Some stH) tmpcx false mergeS 131898 StWk.CUT.f_act_head_stuck_in_ground = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 14 eq_refl)). Qed.
Lemma sl_butt_stuck_in_ground : slab 131899 StWk.CUT._act_butt_stuck_in_ground = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_butt_stuck_in_ground : (prog_defmap StWk.CUT.prog) ! StWk.CUT._act_butt_stuck_in_ground = Some (Gfun (Internal StWk.CUT.f_act_butt_stuck_in_ground)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_butt_stuck_in_ground : mv_walkX (Some stH) tmpcx false mergeS 131899 StWk.CUT.f_act_butt_stuck_in_ground = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 15 eq_refl)). Qed.
Lemma sl_feet_stuck_in_ground : slab 131900 StWk.CUT._act_feet_stuck_in_ground = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_feet_stuck_in_ground : (prog_defmap StWk.CUT.prog) ! StWk.CUT._act_feet_stuck_in_ground = Some (Gfun (Internal StWk.CUT.f_act_feet_stuck_in_ground)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_feet_stuck_in_ground : mv_walkX (Some stH) tmpcx false mergeS 131900 StWk.CUT.f_act_feet_stuck_in_ground = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 16 eq_refl)). Qed.
Lemma sl_waiting_for_dialog : slab 4874 StWk.CUT._act_waiting_for_dialog = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_waiting_for_dialog : (prog_defmap StWk.CUT.prog) ! StWk.CUT._act_waiting_for_dialog = Some (Gfun (Internal StWk.CUT.f_act_waiting_for_dialog)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_waiting_for_dialog : mv_walkX (Some stH) tmpcx false mergeS 4874 StWk.CUT.f_act_waiting_for_dialog = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 17 eq_refl)). Qed.
Lemma sl_punching : slab 8389504 StWk.OBJ._act_punching = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_punching : (prog_defmap StWk.OBJ.prog) ! StWk.OBJ._act_punching = Some (Gfun (Internal StWk.OBJ.f_act_punching)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_punching : mv_walkX (Some stP) tmpcx false mergeS 8389504 StWk.OBJ.f_act_punching = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 18 eq_refl)). Qed.
Lemma sl_reading_npc_dialog : slab 536875782 StWk.CUT._act_reading_npc_dialog = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_reading_npc_dialog : (prog_defmap StWk.CUT.prog) ! StWk.CUT._act_reading_npc_dialog = Some (Gfun (Internal StWk.CUT.f_act_reading_npc_dialog)). Proof. vm_compute. reflexivity. Qed.
Lemma sw_reading_npc_dialog : mv_walkX (Some stH) tmpcx false mergeS 536875782 StWk.CUT.f_act_reading_npc_dialog = true.
Proof. exact (mv_walks_in _ stwk_check12 _ _ _ _ (nth_error_In stwk_list 19 eq_refl)). Qed.

Lemma sl_idle : slab 205521409 StWk.STA._act_idle = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_idle : (prog_defmap StWk.STA.prog) ! StWk.STA._act_idle = Some (Gfun (Internal StWk.STA.f_act_idle)). Proof. vm_compute. reflexivity. Qed.
Lemma sn_idle : nocut StWk.STA._act_idle = true. Proof. vm_compute. reflexivity. Qed.
Lemma sw_idle : mv_walkX (Some stH) dpcx false mergeS 205521409 StWk.STA.f_act_idle = true.
Proof. exact (mv_walksP_in _ _ stwd_check12 _ _ _ _ (nth_error_In stwd_list 0 eq_refl)). Qed.
Lemma sl_start_sleeping : slab 205521410 StWk.STA._act_start_sleeping = true. Proof. vm_compute. reflexivity. Qed.
Lemma sd_start_sleeping : (prog_defmap StWk.STA.prog) ! StWk.STA._act_start_sleeping = Some (Gfun (Internal StWk.STA.f_act_start_sleeping)). Proof. vm_compute. reflexivity. Qed.
Lemma sn_start_sleeping : nocut StWk.STA._act_start_sleeping = true. Proof. vm_compute. reflexivity. Qed.
Lemma sw_start_sleeping : mv_walkX (Some stH) dpcx false mergeS 205521410 StWk.STA.f_act_start_sleeping = true.
Proof. exact (mv_walksP_in _ _ stwd_check12 _ _ _ _ (nth_error_In stwd_list 1 eq_refl)). Qed.

Section STCASES.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.

(* what stays assumed *)
Definition st_rest_rows : Prop :=
  forall q n f, In (n, f) (st_case_listq q) -> ~ In f st_done -> grp_case_row lp bm MWF q n f.

(* the walk's row asks nothing of the two phantom bits *)
Lemma grp_of_mov : forall q n f, mov_case_row lp bm MWF n f -> grp_case_row lp bm MWF q n f.
Proof.
  intros q n f H fd v Hr m t m' vr c Hok Hw (Hv & Ha & Hfr & _).
  exact (H fd v Hr m t m' vr c Hok Hw (conj Hv (conj Ha Hfr))).
Qed.

(* a walk from the further start fact that quicksandDepth > 30 is false *)
Definition dep0 (m : mem) : Prop := Mem.load Mfloat32 m bm QSD_OFF = Some (Vsingle Float32.zero).
Lemma dp_start : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m -> dep0 m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f dpcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros m gp E c0 RC Hb Hfr Hd EB EZ Hi f I. unfold dpcx in I. apply in_app_or in I as [I | [<- | []]].
  - exact (tm_start lp bm m gp E c0 RC Hb Hfr EB EZ Hi f I).
  - cbn [fact_holds]. exists (Vint Int.zero). cbn [den]. unfold addr.
    rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l.
    change (Mem.load Mfloat32 m bm 192) with (Mem.load Mfloat32 m bm QSD_OFF). rewrite Hd.
    split; [vm_compute; reflexivity | reflexivity].
Qed.
Lemma dp_nlt : forall f, In f dpcx -> fact_nlt NBF f.
Proof.
  intros f I. unfold dpcx in I. apply in_app_or in I as [I | [<- | []]]; [exact (tm_nlt f I) |].
  cbn [fact_nlt nlt]. repeat split; unfold Plt, NBF, RM; reflexivity.
Qed.
Lemma dep_case_row : forall q, linkorder q lp -> forall js mg acn f fK, jhelp_ok js ->
  (prog_defmap q) ! f = Some (Gfun (Internal fK)) ->
  mv_walkX (Some js) dpcx false mg acn fK = true ->
  (forall st, mode_of_action (Int.repr acn) st = M_Ground) -> Int.repr acn <> ACT_LEDGE_GRAB ->
  Int.eq (Int.repr acn) (Int.repr SB_ACT) = false ->
  grp_case_row lp bm MWF true acn f.
Proof.
  intros q HLO js mg acn f fK Hjs Hd Hw Hg Hnl Hsb fd v Hr.
  pose proof (resolve_pin_fd lp _ _ _ _ HLO Hd Hr) as ->.
  intros m t m' vr c Hok Hfw (-> & Hact & Hfr & _ & Hq) Hok' Hc Hb Hev.
  destruct Hok as (Vm & _).
  assert (Hj : forall js0, Some js = Some js0 -> jhelp_ok js0) by (intros js0 E; injection E as <-; exact Hjs).
  exact (kb_reshape _ _ _ _ (kb_rowTP lp H12 bm Hbm _ _ _ (incl_refl _) dpcx false dep0 dp_start False
           (mv_kfinal lp H12 Hdma Hsq Hsqf (Some js) mg acn fK dpcx false dp_nlt Hj Hw Hg Hnl)
           (or_introl Hsb) m t m' vr c Vm Hfw Hc Hb Hact Hfr (Hq eq_refl) Hev)).
Qed.

Local Ltac dpcase LO L D N W :=
  match goal with I : In (?n, _) (st_case_listq ?q), Hin : In (?n, _) st_case_list |- _ =>
    pose proof (slab_ok _ _ L n Hin) as ->; pose proof (nocut_q q _ _ N I) as -> end;
  let X := fresh in
  pose proof (dep_case_row _ (LO lp H12) _ _ _ _ _ stH_ok D W) as X; apply X; clear X;
    [ intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
    | vm_compute; discriminate | vm_compute; reflexivity ].

Local Ltac stcase LO L D W :=
  match goal with Hin : In (?n, _) st_case_list |- _ =>
    pose proof (slab_ok _ _ L n Hin) as -> end;
  apply grp_of_mov;
  let X := fresh in
  pose proof (fun J => mv_case_row lp H12 Hdma Hsq Hsqf bm Hbm MWF _ (LO lp H12) _ _ _ _ _ J D W) as X; apply X; clear X;
    [ intros js E; injection E as <-; first [exact stH_ok | exact stP_ok]
    | intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
    | vm_compute; discriminate | vm_compute; reflexivity ].

Theorem st_case_rows_rest : st_rest_rows ->
  forall q n f, In (n, f) (st_case_listq q) -> grp_case_row lp bm MWF q n f.
Proof.
  intros Hrest q n f Hq. pose proof (st_listq_in _ _ Hq) as Hin.
  destruct (Pos.eq_dec f StWk.STA._act_idle) as [-> | M0]; [dpcase linked12_LO_sta sl_idle sd_idle sn_idle sw_idle |].
  destruct (Pos.eq_dec f StWk.STA._act_start_sleeping) as [-> | M1]; [dpcase linked12_LO_sta sl_start_sleeping sd_start_sleeping sn_start_sleeping sw_start_sleeping |].
  destruct (Pos.eq_dec f StWk.STA._act_panting) as [-> | N0]; [stcase linked12_LO_sta sl_panting sd_panting sw_panting |].
  destruct (Pos.eq_dec f StWk.STA._act_standing_against_wall) as [-> | N1]; [stcase linked12_LO_sta sl_standing_against_wall sd_standing_against_wall sw_standing_against_wall |].
  destruct (Pos.eq_dec f StWk.STA._act_shivering) as [-> | N2]; [stcase linked12_LO_sta sl_shivering sd_shivering sw_shivering |].
  destruct (Pos.eq_dec f StWk.STA._act_crouching) as [-> | N3]; [stcase linked12_LO_sta sl_crouching sd_crouching sw_crouching |].
  destruct (Pos.eq_dec f StWk.STA._act_start_crouching) as [-> | N4]; [stcase linked12_LO_sta sl_start_crouching sd_start_crouching sw_start_crouching |].
  destruct (Pos.eq_dec f StWk.STA._act_stop_crouching) as [-> | N5]; [stcase linked12_LO_sta sl_stop_crouching sd_stop_crouching sw_stop_crouching |].
  destruct (Pos.eq_dec f StWk.STA._act_start_crawling) as [-> | N6]; [stcase linked12_LO_sta sl_start_crawling sd_start_crawling sw_start_crawling |].
  destruct (Pos.eq_dec f StWk.STA._act_stop_crawling) as [-> | N7]; [stcase linked12_LO_sta sl_stop_crawling sd_stop_crawling sw_stop_crawling |].
  destruct (Pos.eq_dec f StWk.STA._act_slide_kick_slide_stop) as [-> | N8]; [stcase linked12_LO_sta sl_slide_kick_slide_stop sd_slide_kick_slide_stop sw_slide_kick_slide_stop |].
  destruct (Pos.eq_dec f StWk.STA._act_freefall_land_stop) as [-> | N9]; [stcase linked12_LO_sta sl_freefall_land_stop sd_freefall_land_stop sw_freefall_land_stop |].
  destruct (Pos.eq_dec f StWk.STA._act_ground_pound_land) as [-> | N10]; [stcase linked12_LO_sta sl_ground_pound_land sd_ground_pound_land sw_ground_pound_land |].
  destruct (Pos.eq_dec f StWk.STA._act_braking_stop) as [-> | N11]; [stcase linked12_LO_sta sl_braking_stop sd_braking_stop sw_braking_stop |].
  destruct (Pos.eq_dec f StWk.STA._act_butt_slide_stop) as [-> | N12]; [stcase linked12_LO_sta sl_butt_slide_stop sd_butt_slide_stop sw_butt_slide_stop |].
  destruct (Pos.eq_dec f StWk.OBJ._act_stomach_slide_stop) as [-> | N13]; [stcase linked12_LO_obj sl_stomach_slide_stop sd_stomach_slide_stop sw_stomach_slide_stop |].
  destruct (Pos.eq_dec f StWk.CUT._act_head_stuck_in_ground) as [-> | N14]; [stcase linked12_LO_cut sl_head_stuck_in_ground sd_head_stuck_in_ground sw_head_stuck_in_ground |].
  destruct (Pos.eq_dec f StWk.CUT._act_butt_stuck_in_ground) as [-> | N15]; [stcase linked12_LO_cut sl_butt_stuck_in_ground sd_butt_stuck_in_ground sw_butt_stuck_in_ground |].
  destruct (Pos.eq_dec f StWk.CUT._act_feet_stuck_in_ground) as [-> | N16]; [stcase linked12_LO_cut sl_feet_stuck_in_ground sd_feet_stuck_in_ground sw_feet_stuck_in_ground |].
  destruct (Pos.eq_dec f StWk.CUT._act_waiting_for_dialog) as [-> | N17]; [stcase linked12_LO_cut sl_waiting_for_dialog sd_waiting_for_dialog sw_waiting_for_dialog |].
  destruct (Pos.eq_dec f StWk.OBJ._act_punching) as [-> | N18]; [stcase linked12_LO_obj sl_punching sd_punching sw_punching |].
  destruct (Pos.eq_dec f StWk.CUT._act_reading_npc_dialog) as [-> | N19]; [stcase linked12_LO_cut sl_reading_npc_dialog sd_reading_npc_dialog sw_reading_npc_dialog |].
  apply (Hrest q n f Hq). unfold st_done. cbn [In]. intuition congruence.
Qed.
Corollary sta_rows_rest : st_rest_rows -> grp_case_rows lp bm MWF true sta_case_list.
Proof. intros H n f I. apply (st_case_rows_rest H true). cbn [st_case_listq]. rewrite in_app_iff. auto. Qed.
Corollary obj_rows_rest : st_rest_rows -> grp_case_rows lp bm MWF true obj_case_list.
Proof. intros H n f I. apply (st_case_rows_rest H true). cbn [st_case_listq]. rewrite in_app_iff. auto. Qed.
Corollary cut_rows_rest : st_rest_rows -> grp_case_rows lp bm MWF false cut_case_list.
Proof. intros H n f I. exact (st_case_rows_rest H false n f I). Qed.
End STCASES.
