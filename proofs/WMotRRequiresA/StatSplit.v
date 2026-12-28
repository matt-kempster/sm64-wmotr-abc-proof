(* ======================================================================= *)
(* StatSplit: GOAL 2's stationary, object and cutscene dispatcher rows,    *)
(* split per action case (MovSplit's analogue, one generic section).       *)
(*                                                                         *)
(* Until 2026-12-24 these three whole rows were entries of NaSplit.na_open.*)
(* This file PROVES each of them (sta_row, obj_row, cut_row) from:         *)
(*   - its cancels call: sta_cancel_row (StaCan) / obj_cancel_row (PROVED,   *)
(*     StCan), at one of the group's live labels; the cutscene           *)
(*     one, check_for_instant_quicksand, is PROVED here (cifq_row: no      *)
(*     WMotR floor is SURFACE_INSTANT_QUICKSAND; memory unchanged);        *)
(*   - mario_update_quicksand(m, 0.5f): MovSplit.qs_call;                  *)
(*   - one row per live case (sta_case_list 18, obj_case_list 2,           *)
(*     cut_case_list 12, computed from the generated switches), the        *)
(*     handler called with the action cell EQUAL to its label, the floor   *)
(*     fresh and both INPUT_STOMPED (0x400) and INPUT_IN_POISON_GAS        *)
(*     (0x100) clear, and quicksandDepth = 0 where the quicksand call ran; *)
(*   - (PROVED, grp_phantom_proved: the same calls with one of the two     *)
(*     bits set cannot happen, fresh has both clear);                      *)
(*   - the epilogue's particleFlags store, PROVED here (epi1_run).         *)
(* StatLeaves gives mem_ok across each call.                               *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_step mario_actions_moving mario_actions_airborne
  mario_actions_stationary mario_actions_object mario_actions_cutscene level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking.
From SM64.Proofs Require Import CensusV2 EngineV2Consumer RestSurface AirborneSurface
  DispatchKit StationarySurface ObjectSurface CutsceneSurface.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld
  NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FloorExec FfWorld AirSplit AutoSplit ProRows MovSplit.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import (coercions) MarioFoot.
Import ListNotations.

Module STA := mario_actions_stationary.
Module OBJ := mario_actions_object.
Module CUT := mario_actions_cutscene.

(* ---------------------------------------------------------------------- *)
(* 1. The live cases, computed from the generated switches.               *)
(* ---------------------------------------------------------------------- *)
Definition live_cases (ls : labeled_statements) : list (Z * ident) :=
  match aut_cases ls with Some l => l | None => [] end.
Definition sta_case_list := live_cases stationary_cases.
Definition obj_case_list := live_cases object_cases.
Definition cut_case_list := live_cases cutscene_cases.

Lemma sta_case_list_eq : sta_case_list =
  [(205521409, STA._act_idle); (205521410, STA._act_start_sleeping);
   (201327107, STA._act_sleeping); (201327108, STA._act_waking_up);
   (205521413, STA._act_panting); (205521417, STA._act_standing_against_wall);
   (205521419, STA._act_shivering); (201359904, STA._act_crouching);
   (201359905, STA._act_start_crouching); (201359906, STA._act_stop_crouching);
   (201359907, STA._act_start_crawling); (201359908, STA._act_stop_crawling);
   (134218277, STA._act_slide_kick_slide_stop); (201327143, STA._act_first_person);
   (201327154, STA._act_freefall_land_stop); (8389180, STA._act_ground_pound_land);
   (201327165, STA._act_braking_stop); (201327166, STA._act_butt_slide_stop)].
Proof. vm_compute. reflexivity. Qed.
Lemma obj_case_list_eq : obj_case_list =
  [(8389504, OBJ._act_punching); (902, OBJ._act_stomach_slide_stop)].
Proof. vm_compute. reflexivity. Qed.
Lemma cut_case_list_eq : cut_case_list =
  [(536875782, CUT._act_reading_npc_dialog); (4872, CUT._act_reading_sign);
   (4874, CUT._act_waiting_for_dialog); (135953, CUT._act_standing_death);
   (135957, CUT._act_death_on_stomach); (135958, CUT._act_death_on_back);
   (6450, CUT._act_spawn_no_spin_airborne); (4915, CUT._act_spawn_no_spin_landing);
   (131898, CUT._act_head_stuck_in_ground); (131899, CUT._act_butt_stuck_in_ground);
   (131900, CUT._act_feet_stuck_in_ground); (4925, CUT._act_putting_on_cap)].
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The shape of a dispatcher's body.                                   *)
(* ---------------------------------------------------------------------- *)
Notation pf_lv := (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) MOV._particleFlags tuint).

(* `t'1 = chk(m); if (t'1) return 1;` *)
Definition chk_stmt (chk : ident) : statement :=
  Ssequence
    (Scall (Some MOV._t'1) (Evar chk (Tfunction [tyMSp] tint cc_default)) [Etempvar MOV._m tyMSp])
    (Sifthenelse (Etempvar MOV._t'1 tint) (Sreturn (Some (Econst_int (Int.repr 1) tint))) Sskip).
(* `t'2 = mario_update_quicksand(m, 0.5f); if (t'2) return 1;` *)
Definition qs_stmt : statement :=
  Ssequence
    (Scall (Some MOV._t'2)
       (Evar MOV._mario_update_quicksand (Tfunction (tyMSp :: tfloat :: nil) tuint cc_default))
       (Etempvar MOV._m tyMSp :: Econst_single (Float32.of_bits (Int.repr 1056964608)) tfloat :: nil))
    (Sifthenelse (Etempvar MOV._t'2 tuint) (Sreturn (Some (Econst_int (Int.repr 1) tint))) Sskip).
(* the switch, the epilogue, `return cancel;` *)
Definition tail_stmt (tsw : ident) (ls : labeled_statements) (epi : statement) : statement :=
  Ssequence
    (Ssequence
       (Sset tsw (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) MOV._action tuint))
       (Sswitch (Etempvar tsw tuint) ls))
    (Ssequence epi (Sreturn (Some (Etempvar MOV._cancel tint)))).

Record grp_facts (f : Clight.function) (chk : ident) (qs : bool) (tsw : ident) (ls : labeled_statements)
    (epi : statement) (ids : list ident) : Prop := mk_grp {
  g_vars : fn_vars f = nil;
  g_params : fn_params f = [(MOV._m, tyMSp)];
  g_ret : fn_return f = tint;
  g_body : fn_body f = Ssequence (chk_stmt chk)
             (if qs then Ssequence qs_stmt (tail_stmt tsw ls epi) else tail_stmt tsw ls epi);
  g_cases : aut_cases ls = Some (live_cases ls);
  g_tmp : ls_tmp_ok ls = true;
  g_tsw : Pos.eqb MOV._m tsw = false;
  g_ids : forallb (fun kf => mem_id (snd kf) ids) (live_cases ls) = true;
  g_chk : mem_id chk ids = true;
  (* `if (!cancel && (m->input & INPUT_IN_WATER)) m->particleFlags |= 1 << 7;` *)
  g_epi : exists c0 a1 x y e1 t1 t2 t3,
    epi = Ssequence
      (Sifthenelse c0 (Ssequence (Sset t1 x) (Sset t2 y)) (Sset t2 a1))
      (Sifthenelse (Etempvar t2 tint)
         (Ssequence (Sset t3 pf_lv) (Sassign pf_lv (Ebinop Oor (Etempvar t3 tuint) e1 tuint)))
         Sskip)
    /\ typeof e1 = tint
    /\ (Pos.eqb MOV._m t1 || Pos.eqb MOV._cancel t1 || Pos.eqb MOV._m t2 || Pos.eqb MOV._cancel t2
        || Pos.eqb MOV._m t3 || Pos.eqb MOV._cancel t3)%bool = false }.

Ltac grp_tac := constructor;
  first [ reflexivity | (vm_compute; reflexivity)
        | (do 8 eexists; split; [vm_compute; reflexivity | split; [reflexivity | vm_compute; reflexivity]]) ].
Lemma sta_facts : grp_facts STA.f_mario_execute_stationary_action STA._check_common_stationary_cancels true
  STA._t'42 stationary_cases stationary_epi stationary_callee_ids.
Proof. grp_tac. Qed.
Lemma obj_facts : grp_facts OBJ.f_mario_execute_object_action OBJ._check_common_object_cancels true
  OBJ._t'16 object_cases object_epi object_callee_ids.
Proof. grp_tac. Qed.
Lemma cut_facts : grp_facts CUT.f_mario_execute_cutscene_action CUT._check_for_instant_quicksand false
  CUT._t'55 cutscene_cases cutscene_epi cutscene_callee_ids.
Proof. grp_tac. Qed.

Section StatSplitS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Variable MWF : mem -> Prop.

  Notation ge := (lp_ge lp).
  Notation mem_ok := (mem_ok_lp bm MWF).
  Notation FSc := (FS lp bm MWF).

  Let LO_mario := linked12_LO_mario lp H12.

  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
  Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
      MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.

  (* ---------------------------------------------------------------------- *)
  (* 3. THE ROWS.                                                           *)
  (* ---------------------------------------------------------------------- *)
  Lemma input_cell : forall m, ffw ge bm m -> exists i, Mem.load Mint16unsigned m bm 2 = Some (Vint i).
  Proof. intros m (_ & (d & F) & _). exact (ex_intro _ _ (ff_Li _ _ _ _ F)). Qed.
  (* INPUT_STOMPED | INPUT_IN_POISON_GAS set in m->input *)
  Definition phantom_bits (m : mem) (b : bool) : Prop :=
    exists i, Mem.load Mint16unsigned m bm 2 = Some (Vint i)
      /\ negb (Int.eq (Int.and i (Int.repr 1280)) Int.zero) = b.
  (* q: the dispatcher called mario_update_quicksand just before its switch
     (standing and object groups), which left quicksandDepth = 0.  Without it
     the rows of act_idle and act_start_sleeping are false: a depth above 30
     would send them to ACT_IN_QUICKSAND. *)
  Definition qs_done (q : bool) (m : mem) : Prop :=
    q = true -> Mem.load Mfloat32 m bm QSD_OFF = Some (Vsingle Float32.zero).
  Definition grp_case_row_at (q b : bool) (n : Z) (f : ident) : Prop :=
    forall fd v, resolves lp f fd ->
      seg_okR lp bm MWF fd [v]
        (fun m => v = Vptr bm Ptrofs.zero /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n))
                  /\ fresh bm m /\ phantom_bits m b /\ qs_done q m)
        (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
  (* each no-A case's handler, called with the action cell = its label, the
     floor fresh and both bits clear, returns FALSE or leaves the floor fresh *)
  Definition grp_case_row (q : bool) := grp_case_row_at q false.
  Definition grp_case_rows (q : bool) (l : list (Z * ident)) : Prop := forall n f, In (n, f) l -> grp_case_row q n f.
  (* ... and with one of the bits set, for the three groups at once.  Taken
     alone this is false (INPUT_STOMPED sends almost every handler to
     ACT_SHOCKWAVE_BOUNCE, INPUT_IN_POISON_GAS sends act_idle to ACT_COUGHING
     and act_standing_death to ACT_SUFFOCATION, all outside R_noA), but fresh
     carries both bits clear (FfWorld.inputs_ok), so its precondition is
     contradictory: PROVED, no longer a premise. *)
  Definition grp_phantom_rows : Prop :=
    forall q n f, In (n, f) (sta_case_list ++ obj_case_list ++ cut_case_list) -> grp_case_row_at q true n f.
  Lemma grp_phantom_proved : grp_phantom_rows.
  Proof.
    intros q n f _ fd v _ m t m' vr c _ _ (_ & _ & Hfr & (i & Li & Hi) & _).
    exfalso. destruct (proj2 (fresh_inputs bm m Hfr) i Li) as (_ & Hz).
    rewrite Hz, Int.eq_true in Hi. discriminate Hi.
  Qed.
  (* the action is one of the dispatcher's live labels (FrameSplit.grp_ok) *)
  Definition has_label (l : list (Z * ident)) (m : mem) : Prop :=
    exists n f, In (n, f) l /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n)).
  Definition grp_cancel_row (l : list (Z * ident)) (chk : ident) : Prop :=
    forall fd v, resolves lp chk fd ->
      seg_okR lp bm MWF fd [v] (fun m => marg_ok bm [v] /\ has_label l m /\ fresh bm m) (fun m' _ => fresh bm m').
  Definition sta_cancel_row := grp_cancel_row sta_case_list STA._check_common_stationary_cancels.
  Definition obj_cancel_row := grp_cancel_row obj_case_list OBJ._check_common_object_cancels.
  Definition lab_total (d : ident) (l : list (Z * ident)) : bool :=
    forallb (fun k => negb (Z.eqb (Int.unsigned (Int.and (Int.repr k) (Int.repr 448))) (disp_grp d))
                      || existsb (fun x => Z.eqb (fst x) k) l) R_noA_list.
  Lemma grp_has_label : forall d l m, lab_total d l = true ->
    fworld lp bm m -> grp_ok bm d m -> has_label l m.
  Proof.
    intros d l m T (Hact & _) (a & La & Hg). pose proof (Hact a La) as Hr. unfold R_noA in Hr.
    pose proof (proj1 (forallb_forall _ _) T _ Hr) as X. cbv beta in X.
    rewrite Int.repr_unsigned, Hg, Z.eqb_refl in X. cbn [negb orb] in X.
    apply existsb_exists in X as ((n & f) & I & E). apply Z.eqb_eq in E. cbn [fst] in E. subst n.
    exists (Int.unsigned a), f. rewrite Int.repr_unsigned. split; assumption.
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* 4. One dispatcher.                                                     *)
  (* ---------------------------------------------------------------------- *)
  Lemma st1_FS : forall m m' x,
    (forall b o, x <> Vptr b o) -> Mem.store Mint32 m bm 8 x = Some m' ->
    forall (c0 : MarioFoot.start), FSc c0 m -> FSc c0 m' /\ (fresh bm m -> fresh bm m').
  Proof.
    intros m m' x Hx Hst c0 (Hok & Hw & c & Hc & Hmc & K0).
    destruct (st_facts bm m m' Mint32 8 x (or_introl eq_refl) eq_refl Hx Hst) as (L & N & P & C).
    pose proof (or_introl eq_refl : 8 = 8 \/ 8 = 192) as Hd.
    assert (HQ : Mem.load Mfloat32 m' bm QSD_OFF = Mem.load Mfloat32 m bm QSD_OFF
                 \/ Mem.load Mfloat32 m' bm QSD_OFF = Some (Vsingle Float32.zero))
      by (left; apply L; right; right; unfold QSD_OFF; lia).
    pose proof Hw as (_ & _ & _ & _ & Hf & _ & _ & HL).
    split; [| exact (cl_fresh bm m m' 8 Hd L)].
    split; [| split].
    - destruct Hok as (Hv & Hnt & HM).
      split; [unfold Mem.valid_block in *; rewrite N; exact Hv |].
      split; [exact (cl_action_sat bm m m' 8 Hd L _ Hnt) |].
      exact (Hwin _ _ _ _ _ HM pf_window Hst).
    - exact (cl_fworld lp bm Hbm m m' 8 Hd L N P C HQ Hw).
    - exists c. split; [exact (cl_cells lp bm m m' 8 Hd L c Hf Hc) |]. split; [exact Hmc |].
      apply (MarioFoot.MF_trans _ _ _ _ _ K0), (MarioFoot.mf_bm ge bm Hbm m m' Hf HL).
      + rewrite N. apply Ple_refl.
      + intros ch b z Nb. apply L. left. exact Nb.
      + intros o Ho. apply L. right. unfold MARIOOBJ_OFF, USED_OFF in Ho. cbn [size_chunk]. lia.
      + intros o Ho. apply L. right. cbn [size_chunk]. lia.
  Qed.

  Section GRP.
    Variables (F : Clight.function) (chk : ident) (qs : bool) (tsw : ident) (ls : labeled_statements)
      (epi : statement) (ids : list ident).
    Hypothesis GF : grp_facts F chk qs tsw ls epi ids.
    Hypothesis Hcp : forall fid, mem_id fid ids = true -> call_pres lp bm (NoA_real bm) MWF fid.
    Hypothesis Hchk : grp_cancel_row (live_cases ls) chk.
    Hypothesis Hcase : grp_case_rows qs (live_cases ls).
    Hypothesis Hph : forall n f, In (n, f) (live_cases ls) -> grp_case_row_at qs true n f.

    (* what m->input holds, when the handler is called *)
    Lemma case_both : forall n f, In (n, f) (live_cases ls) ->
      forall fd v, resolves lp f fd ->
      seg_okR lp bm MWF fd [v]
        (fun m => v = Vptr bm Ptrofs.zero /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n))
                  /\ fresh bm m /\ qs_done qs m)
        (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
    Proof.
      intros n f Hin fd v Hr m t m' vr c Hok Hw (Hv & Ha & Hf & Hq) Hok' Hc Hb Hev.
      pose proof Hw as (_ & _ & _ & _ & Hff & _).
      destruct (input_cell m Hff) as (i & Li).
      destruct (negb (Int.eq (Int.and i (Int.repr 1280)) Int.zero)) eqn:E.
      - exact (Hph n f Hin fd v Hr m t m' vr c Hok Hw
                 (conj Hv (conj Ha (conj Hf (conj (ex_intro _ i (conj Li E)) Hq)))) Hok' Hc Hb Hev).
      - exact (Hcase n f Hin fd v Hr m t m' vr c Hok Hw
                 (conj Hv (conj Ha (conj Hf (conj (ex_intro _ i (conj Li E)) Hq)))) Hok' Hc Hb Hev).
    Qed.

    Lemma call_step_grp : forall (c0 : MarioFoot.start) v le m f rt cc optid t le' m' out (pre : mem -> Prop)
        (post : mem -> val -> Prop),
      budget_ok c0 -> FSc c0 m -> le ! MOV._m = Some v -> marg_ok bm [v] -> pre m ->
      mem_id f ids = true ->
      (forall fd, resolves lp f fd -> seg_okR lp bm MWF fd [v] pre post) ->
      exec_stmt function_entry2 ge empty_env le m
        (Scall optid (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar MOV._m tyMSp]) t le' m' out ->
      FSc c0 m' /\ out = Out_normal /\ exists vr, le' = set_opttemp optid vr le /\ post m' vr.
    Proof.
      intros c0 v le m f rt cc optid t le' m' out pre post Hb HF Hle Hmarg Hpre Hmem Hrow H.
      inv H.
      match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
      match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
        destruct (eval_Evar_fun _ _ _ _ _ _ _ _ He) as (b & Hs & ->) end.
      match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
      match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_expr_Etempvar_val in He; rewrite Hle in He; injection He as <- end.
      match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
        assert (v2 = v) as -> by (unfold tyMSp, tptr, sem_cast in Hc; cbn in Hc;
          destruct v; try discriminate Hc; injection Hc as <-; reflexivity) end.
      destruct HF as (Hok & Hw & Hcells).
      match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
        rename Hf into Hev; rename Hff into Hff0 end.
      destruct Hok as (Hv & Hnt & HM).
      destruct (Hcp f Hmem _ m [v] _ _ _ Hev (ex_intro _ b (conj Hs Hff0)) Hmarg (Hnoa m HM) HM Hv Hnt)
        as (Hv' & Hnt' & HM' & _).
      destruct Hcells as (c1 & Hrc & Hmc & K0).
      pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                    wmotr_cannon wmotr_cannons_proved c0 c1 Hb Hmc) as Hb1.
      destruct (Hrow _ (ex_intro _ b (conj Hs Hff0)) m _ _ _ c1 (conj Hv (conj Hnt HM)) Hw Hpre
                  (conj Hv' (conj Hnt' HM')) Hrc Hb1 Hev) as (K & Hw' & (c2 & Hrc2 & Hmc2) & Hpost).
      split; [| split; [reflexivity | eexists; split; [reflexivity | exact Hpost]]].
      refine (conj (conj Hv' (conj Hnt' HM')) (conj Hw' (ex_intro _ c2 (conj Hrc2 (conj _ (MarioFoot.MF_trans _ _ _ _ _ K0 (MarioFoot.mf_mono _ _ _ _ _ _ (False_ind _) K))))))).
      exact (rt_trans _ _ _ _ _ Hmc Hmc2).
    Qed.

    Lemma sw_part : forall (c : MarioFoot.start) v le m t le' m' out,
      budget_ok c -> FSc c m -> fresh bm m -> qs_done qs m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
      exec_stmt function_entry2 ge empty_env le m
        (Ssequence (Sset tsw (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr))
                                      MOV._action tuint))
                   (Sswitch (Etempvar tsw tuint) ls)) t le' m' out ->
      FSc c m' /\ le' ! MOV._m = Some v
      /\ (fresh bm m' \/ (out = Out_normal /\ le' ! MOV._cancel = Some (Vint Int.zero))).
    Proof.
      intros c v le m t le' m' out Hb HF HFr Hq Hle Hmarg H.
      pose proof (g_cases _ _ _ _ _ _ _ GF) as Gc.
      pose proof (proj1 (Pos.eqb_neq _ _) (g_tsw _ _ _ _ _ _ _ GF)) as Gt.
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ H) as [(t1 & le1 & m1 & t2 & K1 & K2) | (t1 & K1 & Hn)].
      2: { inv K1. congruence. }
      inv K1.
      match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => rename He into Ea end.
      destruct (mov_action_load lp H12 bm _ _ _ _ Hle Hmarg Ea) as (-> & Hld).
      inv K2.
      match type of Hld with Mem.load _ ?M _ _ = _ => rename M into mF end.
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <- end.
      match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => rename Hs into Hsw end.
      match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
      destruct v0 as [| i | | | | ]; cbn in Hsw; try discriminate Hsw. injection Hsw as <-.
      pose proof HF as (_ & (Hact & _) & _).
      pose proof (Hact i Hld) as Hr. unfold R_noA in Hr.
      assert (Hex : existsb (Z.eqb (Int.unsigned i)) R_noA_list = true).
      { apply existsb_exists. exists (Int.unsigned i). split; [exact Hr | apply Z.eqb_refl]. }
      assert (Hle1 : (PTree.set tsw (Vint i) le) ! MOV._m = Some (Vptr bm Ptrofs.zero))
        by (rewrite PTree.gso by exact Gt; exact Hle).
      destruct (aut_cases_select ls _ _ Gc Hex)
        as [Hnone | (s & rest & f & Hsel & Hcc & Hin)].
      - unfold select_switch in Kx. rewrite Hnone, (aut_cases_default ls _ Gc) in Kx.
        cbn in Kx. inv Kx. split; [exact HF |]. split; [exact Hle1 | exact (or_introl HFr)].
      - unfold select_switch in Kx. rewrite Hsel in Kx. cbn [seq_of_labeled_statement] in Kx.
        destruct (aut_case_call_shape s f Hcc) as (t0 & c' & rt & cc & ty' & -> & ->).
        pose proof (ls_tmp_sel _ _ _ _ _ (g_tmp _ _ _ _ _ _ _ GF) Hsel) as Ht0. cbn [tmp_ok] in Ht0.
        apply negb_true_iff, Pos.eqb_neq in Ht0.
        pose proof (proj1 (forallb_forall _ _) (g_ids _ _ _ _ _ _ _ GF) _ Hin) as Hmem. cbn [snd] in Hmem.
        pose proof (fun fd Hr' => case_both _ f Hin fd (Vptr bm Ptrofs.zero) Hr') as Hrow.
        assert (Hpre : Vptr bm Ptrofs.zero = Vptr bm Ptrofs.zero
                       /\ Mem.load Mint32 mF bm 12 = Some (Vint (Int.repr (Int.unsigned i))) /\ fresh bm mF /\ qs_done qs mF)
          by (rewrite Int.repr_unsigned; exact (conj eq_refl (conj Hld (conj HFr Hq)))).
        destruct (seq_inv _ _ _ _ _ _ _ _ _ _ Kx) as [(t3 & le3 & m3 & t4 & K3 & _) | (t3 & K3 & _)].
        { exfalso. exact (seq_break_abnormal _ _ _ _ _ _ _ _ _ K3 eq_refl). }
        destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K3) as [(t5 & le5 & m5 & t6 & K5 & K6) | (t5 & K5 & Hn5)].
        + inv K6.
          destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K5) as [(t7 & le7 & m7 & t8 & K7 & K8) | (t7 & K7 & Hn7)].
          * destruct (call_step_grp c (Vptr bm Ptrofs.zero) _ _ f rt cc _ _ _ _ _ _ _
                        Hb HF Hle1 Hmarg Hpre Hmem Hrow K7)
              as (HF7 & _ & vr & -> & Hpost).
            inv K8.
            match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
              apply eval_expr_Etempvar_val in He; cbn [set_opttemp] in He;
              rewrite PTree.gss in He; injection He as -> end.
            split; [exact HF7 |].
            split; [cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); rewrite PTree.gso by congruence; exact Hle1 |].
            destruct Hpost as [-> | Hf7]; [right | left; exact Hf7].
            split; [reflexivity | apply PTree.gss].
          * congruence.
        + destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K5) as [(t7 & le7 & m7 & t8 & K7 & K8) | (t7 & K7 & Hn7)].
          * inv K8. congruence.
          * destruct (call_step_grp c (Vptr bm Ptrofs.zero) _ _ f rt cc _ _ _ _ _ _ _
                        Hb HF Hle1 Hmarg Hpre Hmem Hrow K7) as (_ & -> & _).
            congruence.
    Qed.

    (* the epilogue: nothing, or one particleFlags store *)
    Lemma epi1_run : forall le m t le' m' out v,
      le ! MOV._m = Some v -> marg_ok bm [v] ->
      exec_stmt function_entry2 ge empty_env le m epi t le' m' out ->
      out = Out_normal /\ le' ! MOV._cancel = le ! MOV._cancel
      /\ (m' = m \/ exists i, Mem.store Mint32 m bm 8 (Vint i) = Some m').
    Proof.
      intros le m t le' m' out v Hle Hmarg H.
      destruct (g_epi _ _ _ _ _ _ _ GF) as (c0 & a1 & x & y & e1 & tt1 & tt2 & tt3 & E & Ty1 & Ne).
      rewrite E in H. clear E.
      apply orb_false_iff in Ne as [Ne N6]. apply orb_false_iff in Ne as [Ne N5].
      apply orb_false_iff in Ne as [Ne N4]. apply orb_false_iff in Ne as [Ne N3].
      apply orb_false_iff in Ne as [N1 N2]. apply Pos.eqb_neq in N1, N2, N3, N4, N5, N6.
      match type of H with exec_stmt _ _ _ _ _ (Ssequence ?p1 _) _ _ _ _ =>
        assert (K : forall t le1 m1 out, exec_stmt function_entry2 ge empty_env le m p1 t le1 m1 out ->
          out = Out_normal /\ m1 = m /\ le1 ! MOV._m = Some v /\ le1 ! MOV._cancel = le ! MOV._cancel) end.
      { clear H. intros t1 le1 m1 out1 H.
        apply x_if in H as (vc & [|] & Ec & Bc & H).
        - apply (seq_set_inv lp) in H as (v1 & E1 & H).
          apply x_set in H as (v2 & E2 & -> & -> & ->).
          split; [reflexivity |]. split; [reflexivity |].
          split; rewrite !PTree.gso by assumption; [exact Hle | reflexivity].
        - apply x_set in H as (v2 & E2 & -> & -> & ->).
          split; [reflexivity |]. split; [reflexivity |].
          split; rewrite !PTree.gso by assumption; [exact Hle | reflexivity]. }
      apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (t1 & H1 & Hn)].
      2: { destruct (K _ _ _ _ H1) as (-> & _). congruence. }
      destruct (K _ _ _ _ H1) as (_ & -> & Hle1 & Hc1). clear H1 K.
      rewrite <- Hc1. clear Hc1 Hle le. rename le1 into le, Hle1 into Hle.
      apply x_if in H2 as (vc & [|] & Ec & Bc & H).
      2: { apply x_skip in H as (-> & -> & ->). auto. }
      apply (seq_set_inv lp) in H as (v1 & E1 & H).
      match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
        assert (HL : L ! MOV._m = Some v) by (rewrite PTree.gso by assumption; exact Hle) end.
      destruct (fld_assign lp H12 bm _ _ MOV._particleFlags tuint Mint32 8 _ _ _ _ _ v
                  HL Hmarg pf_fo ltac:(lia) eq_refl H)
        as (_ & -> & -> & x1 & x2 & X1 & X2 & Hst).
      apply eval_expr_Ebinop_inv in X1 as (w1 & w2 & _ & _ & T1).
      cbn [typeof] in T1, X2. rewrite Ty1 in T1.
      destruct (or_int _ _ _ _ _ T1) as (i & ->). cbn in X2. injection X2 as <-.
      split; [reflexivity |]. split; [rewrite PTree.gso by assumption; reflexivity |].
      right. exists i. exact Hst.
    Qed.

    (* the result a return point owes *)
    Definition done (c : MarioFoot.start) (m : mem) (out : outcome) : Prop :=
      FSc c m /\ (fresh bm m \/ out = Out_return (Some (Vint Int.zero, tint))).

    Lemma tail_run : forall (c : MarioFoot.start) v le m t le' m' out,
      budget_ok c -> FSc c m -> fresh bm m -> qs_done qs m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
      exec_stmt function_entry2 ge empty_env le m (tail_stmt tsw ls epi) t le' m' out -> done c m' out.
    Proof.
      intros c v le m t le' m' out Hb HF Hfr Hq Hle Hmarg H. unfold tail_stmt in H.
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ H) as [(t5 & le5 & m5 & t6 & J5 & J6) | (t5 & J5 & Hout)].
      2: { destruct (sw_part c v _ _ _ _ _ _ Hb HF Hfr Hq Hle Hmarg J5) as (HF5 & _ & [Hf5 | (-> & _)]);
             [exact (conj HF5 (or_introl Hf5)) | congruence]. }
      destruct (sw_part c v _ _ _ _ _ _ Hb HF Hfr Hq Hle Hmarg J5) as (HF5 & Hle5 & Hsw).
      assert (KE : forall t le6 m6 out6, exec_stmt function_entry2 ge empty_env le5 m5 epi t le6 m6 out6 ->
                out6 = Out_normal /\ le6 ! MOV._cancel = le5 ! MOV._cancel /\ FSc c m6 /\ (fresh bm m5 -> fresh bm m6)).
      { intros t7 le6 m6 out6 H6.
        destruct (epi1_run _ _ _ _ _ _ _ Hle5 Hmarg H6) as (-> & Ec & [-> | (i & S1)]).
        - split; [reflexivity |]. split; [exact Ec |]. split; [exact HF5 | exact (fun h => h)].
        - destruct (st1_FS _ _ _ (vi_np i) S1 c HF5) as (HF' & Hfr').
          split; [reflexivity |]. split; [exact Ec |]. split; [exact HF' | exact Hfr']. }
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J6) as [(t7 & le7 & m7 & t8 & J7 & J8) | (t7 & J7 & Hout)].
      2: { destruct (KE _ _ _ _ J7) as (-> & _). congruence. }
      destruct (KE _ _ _ _ J7) as (_ & Ec & HF7 & Hf7).
      destruct Hsw as [Hf5 | (_ & Hc5)].
      - destruct (noset_le _ _ _ _ _ _ _ _ _ J8 eq_refl) as [_ ->]. exact (conj HF7 (or_introl (Hf7 Hf5))).
      - inv J8. split; [exact HF7 | right].
        match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          apply eval_expr_Etempvar_val in He; rewrite Ec, Hc5 in He; injection He as <- end.
        reflexivity.
    Qed.

    Lemma qs_tail_run : forall (b : bool) (c : MarioFoot.start) v le m t le' m' out, b = qs ->
      budget_ok c -> FSc c m -> fresh bm m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
      exec_stmt function_entry2 ge empty_env le m
        (if b then Ssequence qs_stmt (tail_stmt tsw ls epi) else tail_stmt tsw ls epi) t le' m' out ->
      done c m' out.
    Proof.
      intros b c v le m t le' m' out Eb Hb HF Hfr Hle Hmarg H.
      destruct b.
      2: { refine (tail_run _ _ _ _ _ _ _ _ Hb HF Hfr _ Hle Hmarg H).
           intros X. rewrite X in Eb. discriminate Eb. }
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ H) as [(t3 & le3 & m3 & t4 & J3 & J4) | (t3 & J3 & Hout)];
        unfold qs_stmt in J3.
      2: { destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J3) as [(tx & lex & mx & ty & Hx1 & Hx2) | (tx & Hx1 & Hx3)].
           - destruct (qs_call lp H12 bm MWF Hbm Hwin _ c v _ _ _ _ _ _ HF Hfr Hle Hmarg Hx1) as (_ & _ & HF3 & Hf3).
             destruct (noset_le _ _ _ _ _ _ _ _ _ Hx2 eq_refl) as [_ ->]. exact (conj HF3 (or_introl Hf3)).
           - destruct (qs_call lp H12 bm MWF Hbm Hwin _ c v _ _ _ _ _ _ HF Hfr Hle Hmarg Hx1) as (-> & _). congruence. }
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J3) as [(tx & lex & mx & ty & Hx1 & Hx2) | (tx & Hx1 & Hx3)].
      2: { congruence. }
      destruct (qs_callD lp H12 bm MWF Hbm Hwin _ c v _ _ _ _ _ _ HF Hfr Hle Hmarg Hx1) as (_ & -> & HF3 & Hf3 & Hd3).
      destruct (noset_le _ _ _ _ _ _ _ _ _ Hx2 eq_refl) as [-> ->].
      refine (tail_run c v _ _ _ _ _ _ Hb HF3 Hf3 (fun _ => Hd3) _ Hmarg J4).
      rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity). exact Hle.
    Qed.

    Theorem grp_seg : forall v, marg_ok bm [v] ->
      seg_okR lp bm MWF (Internal F) [v] (fun m => has_label (live_cases ls) m /\ fresh bm m)
        (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
    Proof.
      intros v Hmarg m t m' vr c Hok Hw (Hlb & Hfr) Hok' Hc Hb Hev.
      set (cs := MarioFoot.Build_start c m).
    assert (HF0 : FSc cs m) by exact (FS_start lp bm MWF c m Hok Hw Hc).
      enough (HF : FSc cs m' /\ (vr = Vint Int.zero \/ fresh bm m'))
        by (destruct HF as (HF & HP); destruct (FS_out lp bm MWF c m m' HF) as (K & Hw' & HC); exact (conj K (conj Hw' (conj HC HP)))).
      destruct (fc_entry_r ge m F [v] t m' vr (g_vars _ _ _ _ _ _ _ GF) Hev)
        as (le0 & lef & t' & out & Hbind & HB & mr & Hres).
      assert (Hle0 : le0 ! MOV._m = Some v).
      { rewrite (g_params _ _ _ _ _ _ _ GF) in Hbind.
        cbn [bind_parameter_temps] in Hbind. injection Hbind as <-. apply PTree.gss. }
      clear Hbind Hev. rewrite (g_ret _ _ _ _ _ _ _ GF) in Hres. rewrite (g_body _ _ _ _ _ _ _ GF) in HB.
      enough (HD : done cs m' out).
      { destruct HD as (HF & [Hf | ->]); [exact (conj HF (or_intror Hf)) |].
        split; [exact HF | left]. destruct Hres as [_ Hc0]. cbn in Hc0. injection Hc0 as <-. reflexivity. }
      clear Hres.
      pose proof (fun fd Hr => Hchk fd v Hr) as Hpro1.
      pose proof (g_chk _ _ _ _ _ _ _ GF) as Hmc.
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ HB) as [(t1 & le1 & mm1 & t2 & J1 & J2) | (t1 & J1 & Hout)];
        unfold chk_stmt in J1.
      2: { destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J1) as [(ta & lea & ma & tb & Ha & Hb') | (ta & Ha & Hout')].
           - destruct (call_step_grp cs v le0 _ chk _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                         (conj Hmarg (conj Hlb Hfr)) Hmc Hpro1 Ha) as (HFa & _ & _ & _ & Hfa).
             destruct (noset_le _ _ _ _ _ _ _ _ _ Hb' eq_refl) as [_ ->]. exact (conj HFa (or_introl Hfa)).
           - destruct (call_step_grp cs v le0 _ chk _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                         (conj Hmarg (conj Hlb Hfr)) Hmc Hpro1 Ha) as (_ & -> & _).
             congruence. }
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J1) as [(ta & lea & ma & tb & Ha & Hb') | (ta & Ha & Hout')].
      2: { congruence. }
      destruct (call_step_grp cs v le0 _ chk _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                  (conj Hmarg (conj Hlb Hfr)) Hmc Hpro1 Ha) as (HFa & _ & vr1 & -> & Hfa).
      destruct (noset_le _ _ _ _ _ _ _ _ _ Hb' eq_refl) as [-> ->].
      refine (qs_tail_run qs cs v _ _ _ _ _ _ eq_refl Hb HFa Hfa _ Hmarg J2).
      cbn [set_opttemp]. rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity). exact Hle0.
    Qed.

    Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
    Variables (tu : Clight.program) (d : ident).
    Hypothesis LO : linkorder tu lp.
    Hypothesis Hdm : (prog_defmap tu) ! d = Some (Gfun (Internal F)).
    Hypothesis Hlt : lab_total d (live_cases ls) = true.
    Hypothesis His : is_umi d = false /\ is_fk d = false /\ is_disp d = true.

    (* the row NaSplit's body walk asks for *)
    Theorem grp_row : forall fd v, resolves lp d fd ->
      seg_okR lp bm MWF fd [v] (pre_of lp bm d v) (post_of bm d).
    Proof.
      intros fd v Hr.
      pose proof (resolve_pin_fd lp _ _ _ _ LO Hdm Hr) as ->.
      destruct His as (Iu & Ik & Id).
      intros m t m' vr c Hok Hw (Hgv & Hx) Hok' Hc Hb Hev.
      unfold xpre in Hx. rewrite Ik, Id in Hx. destruct Hx as (Hx & Hgrp).
      assert (Hmarg : marg_ok bm [v]).
      { destruct v; cbn; try exact I. destruct Hgv as (gb & Hg & Hl).
        exact (Hgms m (proj2 (proj2 Hok)) gb b i Hg Hl). }
      unfold post_of. rewrite Iu, Ik, Id. cbn [orb].
      exact (grp_seg v Hmarg m t m' vr c Hok Hw (conj (grp_has_label d _ m Hlt Hw Hgrp) Hx) Hok' Hc Hb Hev).
    Qed.
  End GRP.

  (* ---------------------------------------------------------------------- *)
  (* 5. check_for_instant_quicksand: no WMotR floor is instant quicksand.   *)
  (* ---------------------------------------------------------------------- *)
  Lemma dm_cifq : (prog_defmap CUT.prog) ! CUT._check_for_instant_quicksand
    = Some (Gfun (Internal CUT.f_check_for_instant_quicksand)).
  Proof. vm_compute. reflexivity. Qed.

  Lemma cifq_row : grp_cancel_row cut_case_list CUT._check_for_instant_quicksand.
  Proof.
    intros fd v Hr.
    pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_cut lp H12) dm_cifq Hr) as ->.
    intros m t m' vr c Hok Hw (Hmarg & _ & Hfr) Hok' Hc Hb Hev.
    destruct (fc_entry ge m CUT.f_check_for_instant_quicksand [v] t m' vr eq_refl Hev)
      as (le0 & le' & t' & out & Hbind & H).
    assert (Hle : le0 ! MOV._m = Some v).
    { change (fn_params CUT.f_check_for_instant_quicksand) with [(MOV._m, tyMSp)] in Hbind.
      cbn [bind_parameter_temps] in Hbind. injection Hbind as <-. apply PTree.gss. }
    pose proof Hw as (_ & HW & _).
    unfold CUT.f_check_for_instant_quicksand in H. cbn [fn_body] in H.
    enough (E : m' = m).
    { rewrite E. split; [apply MarioFoot.MF_refl | split; [exact Hw |]]. split; [exists c; split; [exact Hc | apply rt_refl] |]. exact Hfr. }
    clear Hok' Hev Hbind.
    (* t'2 := (type == 35 && ..) is 0 *)
    match type of H with exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence ?p1 _) _) _) _ _ _ _ =>
      assert (K1 : forall t le' m' out, exec_stmt function_entry2 ge empty_env le0 m p1 t le' m' out ->
                m' = m /\ out = Out_normal /\ le' ! CUT._t'2 = Some (Vint Int.zero)) end.
    { intros ta le2 m2 out2 Ha.
      apply (seq_set_inv lp) in Ha as (vf & Ef & Ha).
      destruct (ev_fld lp H12 bm MOV._m le0 m v mario._floor (tptr (Tstruct mario._Surface noattr)) Mint32 104 vf Hle
                  Hmarg fo_floor ltac:(lia) eq_refl Ef) as (_ & Lf).
      destruct HW as (_ & _ & Hfl & _).
      destruct (proj2 (proj2 Hfr)) as (fnb & fno & Lfn).
      assert (Efn : vf = Vptr fnb fno)
        by (try change FFW_FLOOR with 104 in Lfn; try change FLOOR_OFF with 104 in Lf; congruence).
      destruct (surface_ok_ptr _ _ _ _ Efn (Hfl vf Lf)) as (sb & so & ty & -> & Lty & Hin).
      apply (seq_set_inv lp) in Ha as (vt & Et & Ha).
      pose proof (ev_stype lp H12 _ _ _ _ _ _ ltac:(apply PTree.gss) Et) as Lt.
      rewrite Lty in Lt. injection Lt as <-.
      assert (Hne : Int.eq ty (Int.repr 35) = false)
        by (rewrite <- (Int.repr_signed ty); rewrite wmotr_surface_types_value in Hin;
            destruct Hin as [X|[X|[X|[X|[X|[]]]]]]; rewrite <- X; reflexivity).
      apply x_if in Ha as (vc & bc & Ec & Bc & Ha).
      apply eval_expr_Ebinop_inv in Ec as (va & vb & Ea & Eb & Sb).
      apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
      apply eval_expr_Econst_int_val in Eb. subst vb.
      cbn [typeof] in Sb, Bc. rewrite sb_eq_si in Sb. injection Sb as <-.
      apply bv_of_bool in Bc. subst bc. rewrite Hne in Ha. cbv iota in Ha.
      apply x_set in Ha as (v4 & E4 & -> & -> & ->).
      apply eval_expr_Econst_int_val in E4. subst v4.
      split; [reflexivity |]. split; [reflexivity |]. apply PTree.gss. }
    (* so t'3 is 0 *)
    match type of H with exec_stmt _ _ _ _ _ (Ssequence (Ssequence ?p2 _) _) _ _ _ _ =>
      assert (K2 : forall t le' m' out, exec_stmt function_entry2 ge empty_env le0 m p2 t le' m' out ->
                m' = m /\ out = Out_normal /\ le' ! CUT._t'3 = Some (Vint Int.zero)) end.
    { intros ta le2 m2 out2 Ha.
      apply seq_inv in Ha as [(tb & leb & mb & tc & Hb1 & Hb2) | (tb & Hb1 & Hn)].
      2: { destruct (K1 _ _ _ _ Hb1) as (_ & -> & _). congruence. }
      destruct (K1 _ _ _ _ Hb1) as (-> & _ & L2).
      apply x_if in Hb2 as (vc & bc & Ec & Bc & Hb2).
      apply eval_expr_Etempvar_val in Ec. rewrite L2 in Ec. injection Ec as <-.
      cbn [typeof] in Bc. apply bv_int in Bc. subst bc.
      change (negb (Int.eq Int.zero Int.zero)) with false in Hb2. cbv iota in Hb2.
      apply x_set in Hb2 as (v4 & E4 & -> & -> & ->).
      apply eval_expr_Econst_int_val in E4. subst v4.
      split; [reflexivity |]. split; [reflexivity |]. apply PTree.gss. }
    match type of H with exec_stmt _ _ _ _ _ (Ssequence ?p3 _) _ _ _ _ =>
      assert (K3 : forall t le' m' out, exec_stmt function_entry2 ge empty_env le0 m p3 t le' m' out ->
                m' = m /\ out = Out_normal) end.
    { intros ta le2 m2 out2 Ha.
      apply seq_inv in Ha as [(tb & leb & mb & tc & Hb1 & Hb2) | (tb & Hb1 & Hn)].
      2: { destruct (K2 _ _ _ _ Hb1) as (_ & -> & _). congruence. }
      destruct (K2 _ _ _ _ Hb1) as (-> & _ & L2).
      apply x_if in Hb2 as (vc & bc & Ec & Bc & Hb2).
      apply eval_expr_Etempvar_val in Ec. rewrite L2 in Ec. injection Ec as <-.
      cbn [typeof] in Bc. apply bv_int in Bc. subst bc.
      change (negb (Int.eq Int.zero Int.zero)) with false in Hb2. cbv iota in Hb2.
      apply x_skip in Hb2 as (_ & -> & ->). split; reflexivity. }
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (t1 & H1 & Hn)].
    2: { destruct (K3 _ _ _ _ H1) as (-> & _). reflexivity. }
    destruct (K3 _ _ _ _ H1) as (-> & _).
    exact (x_ret _ _ _ _ _ _ _ _ _ H2).
  Qed.

  (* ---------------------------------------------------------------------- *)
  (* 6. The three rows.                                                     *)
  (* ---------------------------------------------------------------------- *)
  Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
  (* GOAL 1: every handler keeps mem_ok (StatLeaves) *)
  Hypothesis Hstal : forall fid f, mem_id fid stationary_callee_ids = true ->
      (prog_defmap STA.prog) ! fid = Some (Gfun (Internal f)) -> body_pres lp (NoA_real bm) MWF bm f.
  Hypothesis Hobjl : forall fid f, mem_id fid object_callee_ids = true ->
      (prog_defmap OBJ.prog) ! fid = Some (Gfun (Internal f)) -> body_pres lp (NoA_real bm) MWF bm f.
  Hypothesis Hcutl : forall fid f, mem_id fid cutscene_callee_ids = true ->
      (prog_defmap CUT.prog) ! fid = Some (Gfun (Internal f)) -> body_pres lp (NoA_real bm) MWF bm f.

  Theorem sta_row : sta_cancel_row -> grp_case_rows true sta_case_list -> grp_phantom_rows ->
    forall fd v, resolves lp mario._mario_execute_stationary_action fd ->
      seg_okR lp bm MWF fd [v] (pre_of lp bm mario._mario_execute_stationary_action v)
        (post_of bm mario._mario_execute_stationary_action).
  Proof.
    intros Hc Hcs Hp.
    refine (grp_row _ _ _ _ _ _ _ sta_facts (sta_call_pres lp (linked12_LO_sta lp H12) bm (NoA_real bm) MWF Hnoa Hstal)
              Hc Hcs (fun n f Hin => Hp _ n f (in_or_app _ _ _ (or_introl Hin))) Hgms
              _ _ (linked12_LO_sta lp H12) _ _ _); vm_compute; repeat split; reflexivity.
  Qed.

  Theorem obj_row : obj_cancel_row -> grp_case_rows true obj_case_list -> grp_phantom_rows ->
    forall fd v, resolves lp mario._mario_execute_object_action fd ->
      seg_okR lp bm MWF fd [v] (pre_of lp bm mario._mario_execute_object_action v)
        (post_of bm mario._mario_execute_object_action).
  Proof.
    intros Hc Hcs Hp.
    refine (grp_row _ _ _ _ _ _ _ obj_facts (obj_call_pres lp (linked12_LO_obj lp H12) bm (NoA_real bm) MWF Hnoa Hobjl)
              Hc Hcs (fun n f Hin => Hp _ n f (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hin))))) Hgms
              _ _ (linked12_LO_obj lp H12) _ _ _); vm_compute; repeat split; reflexivity.
  Qed.

  Theorem cut_row : grp_case_rows false cut_case_list -> grp_phantom_rows ->
    forall fd v, resolves lp mario._mario_execute_cutscene_action fd ->
      seg_okR lp bm MWF fd [v] (pre_of lp bm mario._mario_execute_cutscene_action v)
        (post_of bm mario._mario_execute_cutscene_action).
  Proof.
    intros Hcs Hp.
    refine (grp_row _ _ _ _ _ _ _ cut_facts (cut_call_pres lp (linked12_LO_cut lp H12) bm (NoA_real bm) MWF Hnoa Hcutl)
              cifq_row Hcs (fun n f Hin => Hp _ n f (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hin))))) Hgms
              _ _ (linked12_LO_cut lp H12) _ _ _); vm_compute; repeat split; reflexivity.
  Qed.
End StatSplitS.
