(* spine-root: the NON-VACUOUS GOAL-1 capstone (no-A => no-fly) over the
   linked program lp; supersedes the vacuous mario_ge capstone now demoted to
   Unwired/NoAImpliesNoFlyVacuous.v. *)
(* Over mario.prog ALONE the dispatchers are externals that may write any
   action, so "externals never write the action cell" is false there.  Over
   the linked lp they resolve to their real bodies.  The gates on the rows
   below are not decoration: ungated (any-argument, any-external) versions of
   them are false. *)

From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs
  Ctypes Clight ClightBigstep Linking.
From Coq Require Import List. Import ListNotations.
From SM64.Generated Require mario mario_actions_stationary
  mario_actions_moving mario_actions_airborne mario_actions_submerged
  mario_actions_cutscene mario_actions_automatic mario_actions_object
  interaction behavior_actions level_update mario_step surface_collision
  math_util camera audio_external sound_init print.
From SM64.Proofs Require SurfaceBodies MathBodies.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame ReachableRun
  RealFrameValue RealFrameLinked AGates SymbolicLinking FieldNonInterference.
From SM64.Proofs Require Import CensusV2 EngineV2Consumer.
From SM64.Proofs Require Import SpawnInit.
From SM64.Proofs Require Import MWFReal RestSurface AirborneSurface
  DispatchKit CutsceneSurface AutomaticSurface StationarySurface
  MovingSurface ObjectSurface SubmergedSurface FloorsSurface WarpSurface
  ActWriterSurface ObjectLeafSurface FloorsLeafSurface AutomaticLeafSurface
  LocalVarsSurface OutParamSurface WindSurface InterSurface
  MarioStepSurface PerformAirStepSurface PerformWaterStepSurface BullySurface
  RetSurface StationaryLeafSurface MovingLeafSurface AirborneLeafSurface
  MboCSurface SubmergedLeafSurface CutsceneLeafSurface.

Section NoAImpliesNoFlyLinked.
  (* The linked program -- ABSTRACT, never computed (no OOM). *)
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.

  Variable bm : block.
  Variable MWF : mem -> Prop.

  (* ---- REAL flying, by the loaded action value (offset 12 -- which linking
     does NOT move; RealFrameLinked.linking_preserves_action_offset). ---- *)
  Definition mem_flying_lp (m : mem) : Prop :=
    exists v, Mem.load Mint32 m bm 12 = Some (Vint v) /\ is_flying_int v = true.

  (* THE CARRIED INVARIANT IS THE TAINT SET, NOT THE FLYING SET: "not flying" is not inductive, since
     ACT_SHOT_FROM_CANNON's handler writes ACT_FLYING on a later, A-FREE frame. T = F +
     {ACT_SHOT_FROM_CANNON} (Taint.is_tainted); its entry edges are A-gated (Taint.v). *)
  Definition mem_nontainted_lp (m : mem) : Prop := action_sat not_tainted m bm.

  (* Only the load-CONDITIONAL chase rows (gms_cond_lp / mobj_cond_lp) are carried, as projections of
     MWF: a row saying the loads succeed cannot be kept across a callee. *)
  Definition mem_ok_lp (m : mem) : Prop :=
    Mem.valid_block m bm /\ mem_nontainted_lp m /\ MWF m.

  Lemma mem_nontainted_not_flying_lp : forall m, mem_nontainted_lp m -> ~ mem_flying_lp m.
  Proof.
    intros m Hnt [v [Hld Hfly]]. specialize (Hnt v Hld).
    apply not_tainted_not_flying in Hnt. congruence.
  Qed.

  Lemma mem_ok_not_flying_lp : forall m, mem_ok_lp m -> ~ mem_flying_lp m.
  Proof. intros m [_ [Hnt _]]. exact (mem_nontainted_not_flying_lp m Hnt). Qed.

  (* ---- input layer (abstract, as in the spine capstone) ---- *)
  Variable Inp : Type.
  Variable a_pressed    : Inp -> bool.
  Variable spawn_flying : Inp -> bool.

  (* Every step is one big-step eval_funcall of f_execute_mario_action over the linked genv. The input
     i is abstract here; NoARealInput below ties it to the memory the frame reads. *)
  Variable step_lp : Inp -> mem -> mem -> Prop.
  Hypothesis step_lp_real :
    forall i m m', step_lp i m m' -> execute_mario_action_step_lp lp m m'.

  Definition noA_run_real (is : list Inp) : Prop :=
    Forall (fun i => a_pressed i = false) is.
  Definition no_spawn_flying_run (is : list Inp) : Prop :=
    Forall (fun i => spawn_flying i = false) is.

  Variable NoA : mem -> Prop.
  Variable reached_id : ident -> Prop.
  Variable reached_fd : Clight.fundef -> Prop.
  Variable SafeB : block -> Prop.
  (* the engine's per-call argument gate (EngineV2Consumer.call_gate at the
     concrete instantiation) *)
  Variable G : Clight.fundef -> list val -> Prop.

  (* ---- THE REACH RESIDUALS, ALL OVER THE LINKED GENV lp. None is the false
     reach_ext_action_cell; each ranges over lp and is satisfiable. ---- *)

  (* the value engine's per-funcall contract over lp, at not_tainted *)
  Hypothesis Hreach_val :
    reach_value_preserves_reached_g not_tainted bm (lp_ge lp) NoA MWF G reached_fd.
  (* three projections of MWF, proved at MWF_real (mwf_real_ctl, R5, R6) *)
  Hypothesis Hnoa_of_mwf : forall m, MWF m -> NoA m.
  Hypothesis Hmobj_of_mwf : forall m, MWF m -> mobj_cond_lp lp m bm.
  Hypothesis Hgms_of_mwf : forall m, MWF m -> gms_cond_lp lp m bm.
  (* MWF's chase-root row at the marioObj cell (MWFReal.mwf_real_chase_root) *)
  Hypothesis Hchase_safe : forall delta mm b' o',
      field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members
        = Errors.OK (delta, Full) ->
      MWF mm ->
      Mem.loadv Mptr mm (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
      SafeB b'.
  (* Execution-relative: the walk hands the row the SafeB provenance of _t'49 / _t'13. Over every le
     it is FALSE (store1 could hit the controller's A cell). *)
  Hypothesis Hstore_safe :
    forall e le mm a1 a2 tt le' mm' out,
      NoA mm -> MWF mm -> RealFrameValue.prov_ok (Sassign a1 a2) ->
      (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
      (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
      exec_stmt function_entry2 (lp_ge lp) e le mm (Sassign a1 a2) tt le' mm' out ->
      NoA mm' /\ MWF mm'.
  Hypothesis Hbcr :
    forall oid a al le mm vf fd,
      RealFrameValue.reach_chk reached_id (Scall oid a al) ->
      eval_expr (lp_ge lp) empty_env le mm a vf ->
      Genv.find_funct (lp_ge lp) vf = Some fd -> reached_fd fd.
  Hypothesis Hbodyrck :
    RealFrameValue.reach_chk reached_id (fn_body mario.f_execute_mario_action).
  Hypothesis Hbodytck :
    tcall_chk (root_gate_ty G) (fn_body mario.f_execute_mario_action).

  (* input grounding: a no-A frame's starting memory satisfies NoA (same residual
     as the spine capstone's input_grounds_noA). *)
  Hypothesis input_grounds_noA :
    forall i m m', a_pressed i = false -> step_lp i m m' -> NoA m.

  (* THE PER-FRAME OBLIGATION, over lp: a real frame preserves mem_ok_lp. Discharged
     by the re-rooted wrapper -- NO reach_ext_action_cell involved. *)
  Lemma frame_preserves_mem_ok_lp :
    forall i m m',
      a_pressed i = false -> spawn_flying i = false ->
      mem_ok_lp m -> step_lp i m m' -> mem_ok_lp m'.
  Proof.
    intros i m m' Ha _ (Hv & Hsat & HMWF) Hst.
    assert (HnoA : NoA m) by (eapply input_grounds_noA; eassumption).
    destruct (execute_mario_action_preserves_real_reached_lp lp LO_mario not_tainted bm NoA MWF SafeB reached_id reached_fd G m m'
                Hreach_val Hnoa_of_mwf Hmobj_of_mwf Hgms_of_mwf
                Hchase_safe Hstore_safe Hbcr Hbodyrck Hbodytck
                HnoA HMWF Hv Hsat (step_lp_real i m m' Hst))
      as (_ & Hv' & Hs' & HMWF').
    exact (conj Hv' (conj Hs' HMWF')).
  Qed.

  Lemma combine_preconditions_lp :
    forall is,
      noA_run_real is -> no_spawn_flying_run is ->
      noA_run Inp (fun i => orb (a_pressed i) (spawn_flying i)) is.
  Proof.
    unfold noA_run_real, no_spawn_flying_run, noA_run.
    induction is as [| i rest IH]; intros HA HS.
    - constructor.
    - inversion HA; subst. inversion HS; subst.
      constructor; [ apply orb_false_iff; split; assumption | apply IH; assumption ].
  Qed.

(* The no-fly theorem over the linked program; its step is the real eval_funcall. *)
  (* ====================================================================== *)
  Theorem noA_no_spawn_never_flying_lp :
    forall (init : mem) (is : list Inp) (m : mem),
      mem_ok_lp init ->
      noA_run_real is ->
      no_spawn_flying_run is ->
      reachable mem Inp step_lp init is m ->
      ~ mem_flying_lp m.
  Proof.
    intros init is m Hinit HnoA Hnospawn Hreach.
    eapply (noA_run_not_flying mem Inp
              (fun i => orb (a_pressed i) (spawn_flying i)) step_lp
              mem_flying_lp mem_ok_lp init).
    - exact Hinit.
    - intros i s s' Hd Hphi Hst.
      apply orb_false_iff in Hd. destruct Hd as [Ha Hsp].
      eapply frame_preserves_mem_ok_lp; eauto.
    - exact mem_ok_not_flying_lp.
    - exact (combine_preconditions_lp is HnoA Hnospawn).
    - exact Hreach.
  Qed.

End NoAImpliesNoFlyLinked.

(* ---- The no-A invariant made concrete: an input IS the pre-frame memory; a_pressed
   chases gMarioState->controller and tests buttonPressed & A_BUTTON, the bit the
   code's one INPUT_A_PRESSED gate reads. ---- *)
(* ====================================================================== *)

Section NoARealInput.
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.

  Variable bm : block.
  Variable MWF : mem -> Prop.

  (* the spawn-exclusion input bit stays abstract: it models the warp/level
     script (set_mario_initial_action, OUTSIDE the frame). *)
  Variable spawn_flying : mem -> bool.

  Variable reached_id : ident -> Prop.
  Variable reached_fd : Clight.fundef -> Prop.
  Variable SafeB : block -> Prop.
  (* the engine's per-call argument gate (EngineV2Consumer.call_gate at the
     concrete instantiation) *)
  Variable G : Clight.fundef -> list val -> Prop.

  (* THE CONCRETE NO-A INVARIANT: the controller's A bit is clear in memory. *)
  Definition NoA_real (m : mem) : Prop := ctl_a_clear m bm.

  (* the step: the input IS the pre-frame memory, and the frame is one real
     eval_funcall of f_execute_mario_action over globalenv lp. *)
  Definition step_real (i m m' : mem) : Prop :=
    i = m /\ execute_mario_action_step_lp lp m m'.

  Lemma step_real_steps :
    forall i m m', step_real i m m' -> execute_mario_action_step_lp lp m m'.
  Proof. intros i m m' [_ H]; exact H. Qed.

  (* input_grounds_noA, PROVED: an A-silent frame start satisfies NoA_real. *)
  Lemma input_grounds_noA_real :
    forall i m m', a_pressed_real bm i = false -> step_real i m m' -> NoA_real m.
  Proof.
    intros i m m' Ha [Heq _]. subst i.
    exact (a_pressed_real_grounds_ctl bm m Ha).
  Qed.

  (* ---- the engine residuals, now at the CONCRETE invariant (the sharpened
     Phase-B target). Same shapes as the abstract section's. ---- *)
  Hypothesis Hreach_val :
    reach_value_preserves_reached_g not_tainted bm (lp_ge lp) NoA_real MWF G reached_fd.
  (* the three MWF projections replacing the rest row (see the abstract
     section's comment). All three are PROVED at the MWF_real grounding. *)
  Hypothesis Hnoa_of_mwf : forall m, MWF m -> NoA_real m.
  Hypothesis Hmobj_of_mwf : forall m, MWF m -> mobj_cond_lp lp m bm.
  Hypothesis Hgms_of_mwf : forall m, MWF m -> gms_cond_lp lp m bm.
  (* MWF's chase-root row at the marioObj cell (MWFReal.mwf_real_chase_root) *)
  Hypothesis Hchase_safe : forall delta mm b' o',
      field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members
        = Errors.OK (delta, Full) ->
      MWF mm ->
      Mem.loadv Mptr mm (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
      SafeB b'.
  Hypothesis Hstore_safe :
    forall e le mm a1 a2 tt le' mm' out,
      NoA_real mm -> MWF mm -> RealFrameValue.prov_ok (Sassign a1 a2) ->
      (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
      (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
      exec_stmt function_entry2 (lp_ge lp) e le mm (Sassign a1 a2) tt le' mm' out ->
      NoA_real mm' /\ MWF mm'.
  Hypothesis Hbcr :
    forall oid a al le mm vf fd,
      RealFrameValue.reach_chk reached_id (Scall oid a al) ->
      eval_expr (lp_ge lp) empty_env le mm a vf ->
      Genv.find_funct (lp_ge lp) vf = Some fd -> reached_fd fd.
  Hypothesis Hbodyrck :
    RealFrameValue.reach_chk reached_id (fn_body mario.f_execute_mario_action).
  Hypothesis Hbodytck :
    tcall_chk (root_gate_ty G) (fn_body mario.f_execute_mario_action).

  (* the same theorem, where "no A" is the controller's A bit in memory *)
  (* ==================================================================== *)
  Theorem noA_no_spawn_never_flying_real :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init ->
      Forall (fun i => a_pressed_real bm i = false) is ->
      Forall (fun i => spawn_flying i = false) is ->
      reachable mem mem step_real init is m ->
      ~ mem_flying_lp bm m.
  Proof.
    intros init is m Hinit HnoA Hns Hreach.
    exact (noA_no_spawn_never_flying_lp lp LO_mario bm MWF mem
             (a_pressed_real bm) spawn_flying step_real step_real_steps
             NoA_real reached_id reached_fd SafeB G
             Hreach_val Hnoa_of_mwf Hmobj_of_mwf Hgms_of_mwf
             Hchase_safe Hstore_safe Hbcr Hbodyrck Hbodytck
             input_grounds_noA_real init is m Hinit HnoA Hns Hreach).
  Qed.

  (* THE PER-FRAME EXPORT (GOAL 2 consumes this as its seg_action middle):
     one real eval_funcall of execute_mario_action preserves mem_ok_lp.
     No input premise -- the no-A fact the frame needs is a PROJECTION of
     the carried invariant (Hnoa_of_mwf), so it is read off mem_ok itself. *)
  Lemma frame_ok_real :
    forall m m',
      mem_ok_lp bm MWF m ->
      execute_mario_action_step_lp lp m m' ->
      mem_ok_lp bm MWF m'.
  Proof.
    intros m m' (Hv & Hsat & HMWF) Hst.
    destruct (execute_mario_action_preserves_real_reached_lp lp LO_mario
                not_tainted bm NoA_real MWF SafeB reached_id reached_fd G m m'
                Hreach_val Hnoa_of_mwf Hmobj_of_mwf Hgms_of_mwf
                Hchase_safe Hstore_safe Hbcr Hbodyrck Hbodytck
                (Hnoa_of_mwf m HMWF) HMWF Hv Hsat Hst)
      as (_ & Hv' & Hs' & HMWF').
    exact (conj Hv' (conj Hs' HMWF')).
  Qed.

End NoARealInput.

(* ---- The reached set made concrete: root_RID (the 20 callees of the real body)
   and reached_v2 (the censused mario.c bodies plus the named per-symbol rest
   surface).  The engine contract Hreach_val is proved from the rows below. ---- *)
(* ====================================================================== *)

(* The two store-side facts of GOAL 1's root walk, named so that GOAL 2's
   frame split (HeightFrame) can reuse them at the root body's own stores. *)
Definition chase_safe_stmt (bm : block) (SafeB : block -> Prop) (MWF : mem -> Prop) : Prop :=
  forall delta mm b' o',
    field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members
      = Errors.OK (delta, Full) ->
    MWF mm ->
    Mem.loadv Mptr mm (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
    SafeB b'.

Definition store_safe_stmt (lp : Clight.program) (bm : block) (SafeB : block -> Prop)
    (MWF : mem -> Prop) : Prop :=
  forall e le mm a1 a2 tt le' mm' out,
    NoA_real bm mm -> MWF mm -> RealFrameValue.prov_ok (Sassign a1 a2) ->
    (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
    (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
    exec_stmt function_entry2 (lp_ge lp) e le mm (Sassign a1 a2) tt le' mm' out ->
    NoA_real bm mm' /\ MWF mm'.

Section NoARealInputV2.
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.

  Variable bm : block.
  Variable SafeB : block -> Prop.
  Variable MWF : mem -> Prop.

  (* the spawn-exclusion input bit stays abstract (warp/level script). *)
  Variable spawn_flying : mem -> bool.

  (* ---- the engine-v2 residual surface (EngineV2Consumer's hypotheses,
     at the CONCRETE invariant NoA_real bm = the controller A-bit is clear).
     Each is named, satisfiable, and per-cell/per-symbol dischargeable. ---- *)

  (* MWF projections: the run invariant contains the two A-clear cells *)
  Hypothesis Hmwf_inp : forall m, MWF m -> input_a_clear m bm.
  Hypothesis Hmwf_ctl : forall m, MWF m -> ctl_a_clear m bm.

  (* the SafeB chase closure *)
  Hypothesis HactVint : forall mm, MWF mm -> forall av,
      Mem.load Mint32 mm bm 12 = Some av ->
      av = Vundef \/ exists vi, av = Vint vi.
  (* CONDITIONAL on the load: a "the load succeeds" row would make MWF unsatisfiable together with
     Hmwf_free below. *)
  Hypothesis HPgms : forall mm gb b o, MWF mm ->
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      Mem.loadv Mptr mm (Vptr gb Ptrofs.zero) = Some (Vptr b o) ->
      b = bm /\ o = Ptrofs.zero.
  Hypothesis HchaseRoot : forall fld delta mm b' o',
      mem_id fld chase_root_fields = true ->
      field_offset (prog_comp_env mario.prog) fld mario_state_members
        = Errors.OK (delta, Full) ->
      MWF mm ->
      Mem.loadv Mptr mm (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta)))
        = Some (Vptr b' o') ->
      SafeB b'.
  Hypothesis HchaseStep : forall mm b ofs b' o',
      MWF mm -> SafeB b ->
      Mem.loadv Mptr mm (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
  Hypothesis HSafeNotBm : forall bsafe, SafeB bsafe -> bsafe <> bm.

  (* per-cell store stability of MWF *)
  Hypothesis Hmwf_window : forall mm mm' ch (delta : Z) vv,
      MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
  Hypothesis Hmwf_input : forall mm mm' vv,
      MWF mm -> Int.and vv (Int.repr 2) = Int.zero ->
      Mem.store Mint16unsigned mm bm 2 (Vint vv) = Some mm' -> MWF mm'.
  Hypothesis Hmwf_glob : forall gid, mem_id gid stored_globals = true ->
      forall bg, Genv.find_symbol (lp_ge lp) gid = Some bg ->
        bg <> bm /\
        (forall mm mm' ch0 (d : Z) vv,
            MWF mm -> Mem.store ch0 mm bg d vv = Some mm' -> MWF mm').
  Hypothesis Hmwf_chase : forall mm ch bsafe (d : Z) vv mm',
      MWF mm -> SafeB bsafe ->
      (forall bb oo, vv <> Vptr bb oo) ->
      Mem.store ch mm bsafe d vv = Some mm' -> MWF mm'.
  Hypothesis Hmwf_umbi : forall mm mm',
      MWF mm ->
      Mem.unchanged_on (fun b o => ~ umbi_footprint bm b o) mm mm' ->
      input_a_clear mm' bm -> MWF mm'.

  Hypothesis WL_exempt : wl_exempt_ok lp.

  (* Per symbol, and only where lp resolves the symbol to an INTERNAL body; the external path goes
     through Hext_action / Hmwf_ext. Decomposed per symbol below (RestSurface.v). *)
  Hypothesis Hrest_pres : forall m f vargs t m' vres,
      rest_fd lp (Internal f) ->
      (marg_exempt (Internal f) = false -> marg_ok bm vargs) ->
      sargs_ok (Internal f) vargs ->
      wgate bm SafeB (type_of_fundef (Internal f)) vargs ->
      eval_funcall function_entry2 (lp_ge lp) m (Internal f) vargs t m' vres ->
      NoA_real bm m -> MWF m -> Mem.valid_block m bm ->
      action_sat not_tainted m bm ->
      Mem.valid_block m' bm /\ action_sat not_tainted m' bm /\ MWF m'.

  (* No row about return values: one over reached externals would be a hidden vacuity. The census
     leaves call result temps untabled instead (CensusV2.chk_ti_optc). *)

  (* REACHED-GATED externals: over every ef these are FALSE (EF_memcpy, EF_vload). *)
  Hypothesis Hext_action : forall ef targs tres cc vargs m t vres m',
      reached_v2 lp (External ef targs tres cc) ->
      wgate bm SafeB (type_of_fundef (External ef targs tres cc)) vargs ->
      external_call ef (lp_ge lp) vargs m t vres m' ->
      Mem.unchanged_on (action_cell bm) m m'.
  Hypothesis Hmwf_ext : forall ef targs tres cc vargs m t vres m',
      reached_v2 lp (External ef targs tres cc) ->
      wgate bm SafeB (type_of_fundef (External ef targs tres cc)) vargs ->
      external_call ef (lp_ge lp) vargs m t vres m' ->
      Mem.valid_block m bm -> MWF m -> MWF m'.
  (* Function entry allocates fresh Vundef blocks, exit frees them. An unchanged-on-bm row would be
     UNSATISFIABLE for MWF (its controller-chase rows are off bm). *)
  Hypothesis Hmwf_entry : forall f vargs m e le m1,
      function_entry2 (lp_ge lp) f vargs m e le m1 -> MWF m -> MWF m1.
  Hypothesis Hmwf_free : forall m2 m3 l,
      Mem.free_list m2 l = Some m3 -> MWF m2 -> MWF m3.

  (* No separate NoA-stability row: a forall-stmt one would be FALSE (a store through the controller
     chase can set the A bit). NoA is a projection of MWF. *)

  (* the gMarioState symbol block is never a chase target *)
  Hypothesis Hgms_not_safe : forall gb,
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb -> ~ SafeB gb.

  Lemma Hmobj_of_mwf : forall m, MWF m -> mobj_cond_lp lp m bm.
  Proof.
    intros m HM b o Hld.
    assert (Hsafe : SafeB b).
    { eapply (HchaseRoot mario._marioObj 136 m b o);
        [ vm_compute; reflexivity
        | exact marioObj_offset_mario
        | exact HM
        | rewrite Ptrofs.add_zero_l; exact Hld ]. }
    split; [ exact (HSafeNotBm b Hsafe) | ].
    intros gb Hgb Heq. subst b. exact (Hgms_not_safe gb Hgb Hsafe).
  Qed.
  (* the gMarioState conditional row is HPgms, eta-wrapped. *)
  Lemma Hgms_of_mwf : forall m, MWF m -> gms_cond_lp lp m bm.
  Proof.
    intros m HM gb b o Hgb Hld. exact (HPgms m gb b o HM Hgb Hld).
  Qed.

  (* MWF's chase-root row at the marioObj cell (MWFReal.mwf_real_chase_root) *)
  Hypothesis Hchase_safe : forall delta mm b' o',
      field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members
        = Errors.OK (delta, Full) ->
      MWF mm ->
      Mem.loadv Mptr mm (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
      SafeB b'.
  Hypothesis Hstore_safe :
    forall e le mm a1 a2 tt le' mm' out,
      NoA_real bm mm -> MWF mm -> RealFrameValue.prov_ok (Sassign a1 a2) ->
      (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
      (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
      exec_stmt function_entry2 (lp_ge lp) e le mm (Sassign a1 a2) tt le' mm' out ->
      NoA_real bm mm' /\ MWF mm'.

  (* the same theorem with the concrete reached set and the engine contract proved *)
  (* ==================================================================== *)
  Theorem noA_no_spawn_never_flying_real_v2 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init ->
      Forall (fun i => a_pressed_real bm i = false) is ->
      Forall (fun i => spawn_flying i = false) is ->
      reachable mem mem (step_real lp) init is m ->
      ~ mem_flying_lp bm m.
  Proof.
    exact (noA_no_spawn_never_flying_real lp LO_mario bm MWF spawn_flying
             root_RID (reached_v2 lp) SafeB (call_gate bm SafeB)
             (reach_value_preserves_reached_v2 lp LO_mario bm SafeB
                (NoA_real bm) MWF
                Hmwf_inp Hmwf_ctl HactVint HPgms HchaseRoot HchaseStep
                HSafeNotBm Hmwf_window Hmwf_input Hmwf_glob Hmwf_chase
                Hmwf_umbi WL_exempt Hrest_pres
                Hext_action Hmwf_ext Hmwf_entry Hmwf_free Hmwf_ctl)
             Hmwf_ctl Hmobj_of_mwf Hgms_of_mwf Hchase_safe Hstore_safe
             (root_call_resolves lp LO_mario)
             root_body_reach_chk (root_body_tcall_chk bm SafeB)).
  Qed.

  (* the per-frame export at the concrete reached set (see frame_ok_real) *)
  Lemma frame_ok_real_v2 :
    forall m m',
      mem_ok_lp bm MWF m ->
      execute_mario_action_step_lp lp m m' ->
      mem_ok_lp bm MWF m'.
  Proof.
    exact (frame_ok_real lp LO_mario bm MWF
             root_RID (reached_v2 lp) SafeB (call_gate bm SafeB)
             (reach_value_preserves_reached_v2 lp LO_mario bm SafeB
                (NoA_real bm) MWF
                Hmwf_inp Hmwf_ctl HactVint HPgms HchaseRoot HchaseStep
                HSafeNotBm Hmwf_window Hmwf_input Hmwf_glob Hmwf_chase
                Hmwf_umbi WL_exempt Hrest_pres
                Hext_action Hmwf_ext Hmwf_entry Hmwf_free Hmwf_ctl)
             Hmwf_ctl Hmobj_of_mwf Hgms_of_mwf Hchase_safe Hstore_safe
             (root_call_resolves lp LO_mario)
             root_body_reach_chk (root_body_tcall_chk bm SafeB)).
  Qed.

  Lemma frame_call_ok_real_v2 :
    (forall m m', mem_ok_lp bm MWF m -> execute_mario_action_step_lp lp m m' ->
                  mem_ok_lp bm MWF m')
    /\ reach_value_preserves_reached_g not_tainted bm (lp_ge lp) (NoA_real bm) MWF
         (call_gate bm SafeB) (reached_v2 lp)
    /\ (forall m, MWF m -> gms_cond_lp lp m bm)
    /\ chase_safe_stmt bm SafeB MWF /\ store_safe_stmt lp bm SafeB MWF.
  Proof.
    split; [exact frame_ok_real_v2 |].
    split; [| exact (conj Hgms_of_mwf (conj Hchase_safe Hstore_safe))].
    exact (reach_value_preserves_reached_v2 lp LO_mario bm SafeB
             (NoA_real bm) MWF
             Hmwf_inp Hmwf_ctl HactVint HPgms HchaseRoot HchaseStep
             HSafeNotBm Hmwf_window Hmwf_input Hmwf_glob Hmwf_chase
             Hmwf_umbi WL_exempt Hrest_pres
             Hext_action Hmwf_ext Hmwf_entry Hmwf_free Hmwf_ctl).
  Qed.

End NoARealInputV2.

(* ---- The run invariant made concrete: MWF := MWFReal.MWF_real (every load row
   conditional); its projections and stability rows are the mwf_real lemmas. ---- *)
(* ====================================================================== *)

Section NoARealInputMWF.
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.

  Variable bm : block.    (* Mario's MarioState block *)
  Variable bc : block.    (* the controller struct's block *)
  Variable oc0 : ptrofs.  (* the controller struct's offset within bc *)
  Variable SafeB : block -> Prop.  (* blocks the pointer chase can reach *)

  (* the spawn-exclusion input bit stays abstract (warp/level script). *)
  Variable spawn_flying : mem -> bool.

  Notation MWF := (MWF_real lp bm bc oc0 SafeB).


  (* HSafeB_syms: on the linked symbol table SafeB avoids SpawnInit.non_safeb_syms and contains
     sFloorAlignMatrix. It must NOT pin the symbol part exactly: real memory stores &gMarioAnimsBuf,
     &gBodyStates[0], &gPlayerCameraState[0] into chase roots. Hspawn pins bm / bc. *)
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hspawn : exists init, spawn_ok lp init bm bc oc0.

  Lemma Hbc_bm : bc <> bm.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (spawn_Hbc_bm lp init bm bc oc0 Hs).
  Qed.
  Lemma HSafeB_not_bm : forall b, SafeB b -> b <> bm.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (safeb_not_bm lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma HSafeB_not_bc : ~ SafeB bc.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (safeb_not_bc lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Hgms_blk : forall gb,
      Genv.find_symbol (lp_ge lp) mario._gMarioState = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (gms_blk lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Hglob_blk : forall gid bg,
      mem_id gid stored_globals = true ->
      Genv.find_symbol (lp_ge lp) gid = Some bg ->
      bg <> bm /\ bg <> bc /\ ~ SafeB bg.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (glob_blk lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Hgtimer_blk : forall gb,
      Genv.find_symbol (lp_ge lp) interaction._gGlobalTimer = Some gb ->
      gb <> bm /\ gb <> bc /\ ~ SafeB gb.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (gtimer_blk lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Htable_blk : forall tb,
      Genv.find_symbol (lp_ge lp) interaction._sInteractionHandlers = Some tb ->
      tb <> bm /\ tb <> bc /\ ~ SafeB tb.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (table_blk lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Hktab_blk : forall gid kb,
      mem_id gid knockback_table_ids = true ->
      Genv.find_symbol (lp_ge lp) gid = Some kb ->
      kb <> bm /\ kb <> bc /\ ~ SafeB kb.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (ktab_blk lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.
  Lemma Hsfam_safe : forall gb,
      Genv.find_symbol (lp_ge lp) mario_actions_moving._sFloorAlignMatrix
        = Some gb -> SafeB gb.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (sfam_safe lp init bm bc oc0 SafeB Hs HSafeB_syms).
  Qed.

  Lemma Hbc_sym :
    exists gid, Genv.find_symbol (lp_ge lp) gid = Some bc.
  Proof.
    destruct Hspawn as (init & Hs).
    exact (spawn_Hbc_sym lp init bm bc oc0 Hs).
  Qed.
  Lemma Hglob_valid :
    forall m, MWF m -> forall gid bg,
        Genv.find_symbol (lp_ge lp) gid = Some bg -> Mem.valid_block m bg.
  Proof.
    intros m HM gid bg Hs.
    eapply glob_valid_of_nextbound with (lp := lp).
    - eapply mwf_real_nextbound. exact HM.
    - exact Hs.
  Qed.
  Hypothesis LO_surf : linkorder surface_collision.prog lp.
  Hypothesis LO_math : linkorder math_util.prog lp.
  Ltac sb_row := first [ exact Hbc_bm | exact HSafeB_not_bm | exact Hgms_blk
    | exact Hglob_blk | exact Hgtimer_blk | exact Htable_blk | exact Hktab_blk
    | exact LO_surf | exact Hbc_sym | exact LO_mario | exact LO_math
    | exact HSafeB_not_bc ].
  Lemma Hocp_find_floor :
    call_pres_ext_oc lp bm (NoA_real bm) MWF SafeB mario._find_floor.
  Proof. eapply SurfaceBodies.Hocp_find_floor_proved; sb_row. Qed.
  Lemma Hocp_find_ceil :
    call_pres_ext_oc lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_find_ceil.
  Proof. eapply SurfaceBodies.Hocp_find_ceil_proved; sb_row. Qed.
  (* PROVED (was a row): SurfaceBodies.Hwolcp_fwc_proved. *)
  Lemma Hwolcp_fwc :
    call_pres_ext_wol lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._f32_find_wall_collision.
  Proof. eapply SurfaceBodies.Hwolcp_fwc_proved; sb_row. Qed.
  (* chase-root soundness: PROVED (ActWriterSurface.chase_root_sound_proved) *)
  Lemma Hcrs_real : chase_root_sound lp bm MWF SafeB.
  Proof.
    exact (chase_root_sound_proved lp LO_mario bm MWF
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)).
  Qed.
  (* The four math_util vector writers write ONLY through arg0, so their rows are gated on the
     destination (dg): SafeB, a store-safe Mario window, or a caller's local. Any-argument rows are
     FALSE. *)
  Lemma Hdg_v3f_real :
    call_pres_ext_dg lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_copy.
  Proof. eapply MathBodies.Hdg_v3f_proved; sb_row. Qed.
  Lemma Hdg_v3s_real :
    call_pres_ext_dg lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3s_set.
  Proof. eapply MathBodies.Hdg_v3s_proved; sb_row. Qed.
  Lemma Hdg_v3fset_real :
    call_pres_ext_dg lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_set.
  Proof. eapply MathBodies.Hdg_v3fset_proved; sb_row. Qed.
  Lemma Hdg_v3scopy_real :
    call_pres_ext_dg lp bm (NoA_real bm) MWF SafeB mario._vec3s_copy.
  Proof. eapply MathBodies.Hdg_v3scopy_proved; sb_row. Qed.
  Lemma Hdg_spoll_real :
    call_pres_ext_dg lp bm (NoA_real bm) MWF SafeB
      mario_actions_cutscene._anim_spline_poll.
  Proof. eapply MathBodies.Hdg_spoll_proved; sb_row. Qed.
  (* writes the 4x4 matrix only through mtx: gated on mtx SafeB (the one real site passes
     &sFloorAlignMatrix[..]) *)
  Hypothesis Hscp_mtxf_real :
    call_pres_ext_sc lp bm (NoA_real bm) MWF SafeB
      mario_actions_moving._mtxf_align_terrain_triangle.
  (* write only through obj: gated on arg0 SafeB-if-pointer (cs) *)
  Hypothesis Hcsp_omfd_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB
      mario_actions_cutscene._obj_mark_for_deletion.
  Hypothesis Hcsp_scale_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB
      mario_actions_cutscene._obj_scale.
  (* writes through arg0 (object_helpers.c:267), so an any-argument row is FALSE; the real sites pass
     m->heldObj *)
  Hypothesis Hcsp_osh_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB
      interaction._obj_set_held_state.
  (* writes *c (camera.c:2854), so an any-argument row is FALSE; the real sites pass m->area->camera
     *)
  Hypothesis Hcsp_scm_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB
      interaction._set_camera_mode.
  Hypothesis Hsma_real :
    call_pres lp bm (NoA_real bm) MWF mario._set_mario_animation.
  Hypothesis Hsmawa_real :
    call_pres_np3 lp bm (NoA_real bm) MWF mario._set_mario_anim_with_accel.
  Lemma Hscp_v3f :
    call_pres_ext_sc lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_copy.
  Proof. exact (call_pres_ext_sc_of_dg _ _ _ _ _ _ Hdg_v3f_real). Qed.
  Lemma Hscp_v3s :
    call_pres_ext_sc lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3s_set.
  Proof. exact (call_pres_ext_sc_of_dg _ _ _ _ _ _ Hdg_v3s_real). Qed.
  (* act_debug_free_move's vec3f_copy(pos, m->pos): only the destination is a local, so the gate is
     wl; wol's 4-byte window would be UNSOUND for this 12-byte write *)
  Lemma Hwlcp_v3f_real :
    call_pres_ext_wl lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_copy.
  Proof. exact (call_pres_ext_wl_of_dg _ _ _ _ _ _ Hdg_v3f_real). Qed.

  Hypothesis WL_exempt : wl_exempt_ok lp.
  (* The rest surface per symbol (RestSurface.v): per-TU linkorder pins resolve every rest symbol to
     its real generated body; the negative pin keeps the exempt whitelist External. *)
  Hypothesis LO_sta : linkorder mario_actions_stationary.prog lp.
  Hypothesis LO_mov : linkorder mario_actions_moving.prog lp.
  Hypothesis LO_air : linkorder mario_actions_airborne.prog lp.
  Hypothesis LO_sub : linkorder mario_actions_submerged.prog lp.
  Hypothesis LO_cut : linkorder mario_actions_cutscene.prog lp.
  Hypothesis LO_aut : linkorder mario_actions_automatic.prog lp.
  Hypothesis LO_obj : linkorder mario_actions_object.prog lp.
  Hypothesis LO_int : linkorder interaction.prog lp.
  Hypothesis LO_beh : linkorder behavior_actions.prog lp.
  Hypothesis LO_lvl : linkorder level_update.prog lp.
  Hypothesis LO_stp : linkorder mario_step.prog lp.
  (* The negative pin covers only the genuinely external whitelist ids: one over all of exempt_callees
     is REFUTABLE for every link (LinkedTwelve.capstone_negative_pin_refuted) and would make this
     capstone vacuous. *)
  Hypothesis Hrest_ext_only : forall fid f,
      mem_id fid exempt_ext_ids = true ->
      ~ resolves_lp lp fid (Internal f).
  (* set_camera_mode is a pinned rest case; NoAImpliesNoFlyTwelve proves its row from the real body *)
  Hypothesis LO_camera : linkorder camera.prog lp.
  Hypothesis Hscm_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB camera.f_set_camera_mode.
  Hypothesis LO_audio : linkorder audio_external.prog lp.
  Hypothesis LO_sinit : linkorder sound_init.prog lp.
  Hypothesis Hstcm_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB sound_init.f_stop_cap_music.
  Hypothesis Hfcm_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB sound_init.f_fadeout_cap_music.
  Hypothesis Hps_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB audio_external.f_play_sound.
  Hypothesis Hpism_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
      sound_init.f_play_infinite_stairs_music.
  Hypothesis LO_print : linkorder print.prog lp.
  Hypothesis Hptfi_body :
    body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB print.f_print_text_fmt_int.
  (* the stationary family's audio externals write no Mario state. play_sound_if_no_flag does, so it
     must not be in this list *)
  Hypothesis Hpres_sta_ext : forall fid,
      mem_id fid StationaryLeafSurface.sta_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Let Hpres_sta_rest : forall fid f,
      mem_id fid sta_rest_ids = true ->
      (prog_defmap mario_actions_stationary.prog) ! fid
        = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f :=
    ltac:(intros fid f H _; vm_compute in H; discriminate H).
  Lemma Hpres_mov_rest : forall fid f,
      mem_id fid MovingLeafSurface.mov_rest_ids = true ->
      (prog_defmap mario_actions_moving.prog) ! fid
        = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.
  Proof. intros fid f H _; vm_compute in H; discriminate H. Qed.
  Lemma Hpres_mov_ext : forall fid,
      mem_id fid MovingLeafSurface.mov_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Proof.
    intros fid H. unfold mem_id, MovingLeafSurface.mov_ext_ids in H. cbn [existsb] in H.
    rewrite orb_false_r in H. apply Pos.eqb_eq in H. subst fid.
    exact (MathBodies.Hcpx_approach_f32_proved lp bm _ MWF LO_math).
  Qed.
  (* common_air_action_step forwards its 2nd argument to set_mario_action, so plain call_pres is
     FALSE: gated on an untainted argument *)
  (* common_air_knockback_step forwards TWO action arguments: plain call_pres is FALSE *)
  Lemma Hcpx_approach_f32_real :
    call_pres_ext lp bm (NoA_real bm) MWF
      mario_actions_airborne._approach_f32.
  Proof. exact (MathBodies.Hcpx_approach_f32_proved lp bm _ MWF LO_math). Qed.
  Lemma Hw1cp_v3sset_real :
    call_pres_ext_w1 lp bm (NoA_real bm) MWF
      mario._vec3s_set.
  Proof. exact (call_pres_ext_w1_of_dg _ _ _ _ _ _ Hdg_v3s_real). Qed.
  Lemma Hgobj_safe : forall g gb,
      mem_id g CutsceneLeafSurface.gobj_ids = true ->
      Genv.find_symbol (lp_ge lp) g = Some gb -> SafeB gb.
  Proof.
    intros g gb Hg Hfs.
    assert (E : CutsceneLeafSurface.gobj_ids
                = mario_actions_cutscene._gCurrentObject :: gobj_syms)
      by reflexivity.
    rewrite E in Hg.
    assert (Hg' : mem_id g safe_ptr_syms = true).
    { unfold safe_ptr_syms, mem_id in *; cbn [existsb] in *.
      apply orb_true_iff in Hg as [Hg | Hg];
        [ rewrite Hg; reflexivity | ].
      apply orb_true_intro; right; rewrite existsb_app;
        apply orb_true_intro; left; exact Hg. }
    exact (sbs_ptr _ _ HSafeB_syms g gb Hg' Hfs).
  Qed.
  Lemma Hmobj_safe_real : forall m b' o', MWF m ->
      Mem.loadv Mptr m (Vptr bm (Ptrofs.repr 136)) = Some (Vptr b' o') ->
      SafeB b'.
  Proof.
    intros m b' o' HM Hld.
    exact (mwf_real_chase_safe lp bm bc oc0 SafeB 136 m b' o'
             marioObj_offset_mario HM Hld).
  Qed.
  (* spawn_object stores parent and behavior into a pool object, so any-argument rows are FALSE; gated
     (sg): each argument a SafeB pointer, a spawn_bhv_syms script or a non-pointer *)
  Hypothesis Hcp_soawr_real : call_pres_ext_sg lp bm (NoA_real bm) MWF SafeB
      mario_actions_cutscene._spawn_object_abs_with_rot.
  Lemma cs_of_sg_real : forall fid, mem_id fid spawn_fids = true ->
      Pos.eqb fid interaction._obj_set_held_state = false ->
      call_pres_ext_sg lp bm (NoA_real bm) MWF SafeB fid ->
      call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB fid.
  Proof.
    intros fid Hsp Hosh Hs fd m0 vargs0 t0 m1 vres0 Hev Hres (_ & Hg) HN HM HV HA.
    rewrite Hosh, Hsp in Hg.
    destruct (Hs fd m0 vargs0 t0 m1 vres0 Hev Hres Hg HN HM HV HA)
      as (HV' & HA' & HM' & _).
    exact (conj HV' (conj HA' (conj HM' (mwf_real_ctl lp bm bc oc0 SafeB m1 HM')))).
  Qed.
  Lemma Hcs_soawr_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB
      mario_actions_cutscene._spawn_object_abs_with_rot.
  Proof. exact (cs_of_sg_real mario_actions_cutscene._spawn_object_abs_with_rot eq_refl eq_refl Hcp_soawr_real). Qed.
  (* obj_ext_ids without the linked math_util bodies *)
  Definition obj_ext_math (i : ident) : bool :=
    Pos.eqb i mario._atan2s || Pos.eqb i mario_actions_object._approach_s32
    || Pos.eqb i mario_actions_cutscene._anim_spline_init.
  Definition obj_ext_open_ids : list ident :=
    filter (fun i => negb (obj_ext_math i)) obj_ext_ids.
  Lemma mem_id_filter_split : forall (p : ident -> bool) fid l,
      mem_id fid l = true ->
      p fid = true \/ mem_id fid (filter (fun i => negb (p i)) l) = true.
  Proof.
    intros p fid l. unfold mem_id. induction l as [|a l IH]; cbn [existsb filter];
      intros H; [discriminate H|].
    apply orb_true_iff in H as [H|H].
    - apply Pos.eqb_eq in H. subst a. destruct (p fid) eqn:E; [left; reflexivity|].
      right. cbn [negb existsb]. rewrite Pos.eqb_refl. reflexivity.
    - destruct (IH H) as [Hp|H']; [left; exact Hp|right].
      destruct (negb (p a)); cbn [existsb];
        [rewrite H', orb_true_r; reflexivity | exact H'].
  Qed.
  Hypothesis Hpres_obj_ext_open : forall fid,
      mem_id fid obj_ext_open_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Lemma Hpres_obj_ext : forall fid,
      mem_id fid obj_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Proof.
    intros fid H.
    destruct (mem_id_filter_split obj_ext_math fid obj_ext_ids H) as [Hm|Ho];
      [|exact (Hpres_obj_ext_open fid Ho)].
    unfold obj_ext_math in Hm. apply orb_true_iff in Hm as [Hm|Hm];
      [apply orb_true_iff in Hm as [Hm|Hm]|]; apply Pos.eqb_eq in Hm; subst fid.
    - exact (MathBodies.Hcpx_atan2s_proved lp bm _ MWF LO_math).
    - exact (MathBodies.Hcpx_approach_s32_proved lp bm _ MWF LO_math).
    - exact (MathBodies.Hcpx_asi_proved lp bm _ MWF LO_math
               (mwf_real_ctl lp bm bc oc0 SafeB)
               (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)).
  Qed.
  Definition cut_ext_open_ids : list ident :=
    filter (fun i => negb (Pos.eqb i mario_actions_cutscene._spawn_object_abs_with_rot))
      CutsceneLeafSurface.cut_ext_ids.
  Hypothesis Hpres_cut_ext_open : forall fid,
      mem_id fid cut_ext_open_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Lemma Hpres_cut_ext : forall fid,
      mem_id fid CutsceneLeafSurface.cut_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Proof.
    intros fid H.
    destruct (mem_id_filter_split
                (fun i => Pos.eqb i mario_actions_cutscene._spawn_object_abs_with_rot)
                fid _ H) as [E | H'].
    - apply Pos.eqb_eq in E. subst fid. vm_compute in H. discriminate H.
    - exact (Hpres_cut_ext_open fid H').
  Qed.
  Lemma Hxcp_fwl_real :
    call_pres_ext lp bm (NoA_real bm) MWF mario_step._find_water_level.
  Proof. eapply SurfaceBodies.Hxcp_fwl_proved; sb_row. Qed.
  Lemma Hcp_mgtsa_real :
    call_pres lp bm (NoA_real bm) MWF
      mario_step._mario_get_terrain_sound_addend.
  Proof.
    exact (mgtsa_cp lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)).
  Qed.
  (* writes only through accelAssist (graph_node.c:797,834): arg1 must be pinned to NULL, the one real
     site's shape (mario.c:187) *)
  Hypothesis Hgeo_real :
    call_pres_ext_geo lp bm (NoA_real bm) MWF SafeB
      mario._geo_update_animation_frame.
  Hypothesis Hocp_rai_real :
    call_pres_ext_oc lp bm (NoA_real bm) MWF SafeB
      mario._retrieve_animation_index.
  (* PROVED 2026-10-17 from the real math_util body (MathBodies.MathPure). *)
  Lemma Hcpx_approach_real :
    call_pres_ext lp bm (NoA_real bm) MWF
      mario_actions_automatic._approach_s32.
  Proof. exact (MathBodies.Hcpx_approach_s32_proved lp bm _ MWF LO_math). Qed.
  (* PROVED (was a row): SurfaceBodies.Holcp_fwc_proved. *)
  Lemma Holcp_fwc_real :
    call_pres_ext_ol lp bm (NoA_real bm) MWF SafeB
      mario._find_wall_collisions.
  Proof. eapply SurfaceBodies.Holcp_fwc_proved; sb_row. Qed.
  Lemma Hw1cp_v3f_real :
    call_pres_ext_w1 lp bm (NoA_real bm) MWF
      mario_actions_automatic._vec3f_copy.
  Proof. exact (call_pres_ext_w1_of_dg _ _ _ _ _ _ Hdg_v3f_real). Qed.
  Lemma Hw1cp_v3fset_real :
    call_pres_ext_w1 lp bm (NoA_real bm) MWF
      mario_actions_automatic._vec3f_set.
  Proof. exact (call_pres_ext_w1_of_dg _ _ _ _ _ _ Hdg_v3fset_real). Qed.
  Lemma Hscp_v3fset_real :
    call_pres_ext_sc lp bm (NoA_real bm) MWF SafeB
      mario_actions_automatic._vec3f_set.
  Proof. exact (call_pres_ext_sc_of_dg _ _ _ _ _ _ Hdg_v3fset_real). Qed.
  (* the two external leaves of the special-floors family *)
  Hypothesis Hpres_floors_ext : forall fid,
      mem_id fid floors_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.
  Let Hpres_qsand : body_pres lp (NoA_real bm) MWF bm
      mario_step.f_mario_update_quicksand :=
    qsand_pres lp LO_mario LO_stp LO_int bm (NoA_real bm) MWF
      (mwf_real_ctl lp bm bc oc0 SafeB)
      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      SafeB HSafeB_not_bm
      (mwf_real_chase_root lp bm bc oc0 SafeB)
      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      (mwf_real_sglob lp bm bc oc0 SafeB)
      (mwf_real_chase_step lp bm bc oc0 SafeB)
      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      Hcsp_scm_real
      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
      Hcsp_osh_real
      (Hpres_floors_ext mario._raise_background_noise eq_refl).
  Lemma aut_local_store :
    forall m ch b (d : Z) v m',
      local_blk lp bm SafeB b ->
      Mem.store ch m b d v = Some m' -> MWF m -> MWF m'.
  Proof.
    intros m ch b d v m' Hlb Hst HM.
    destruct Hlb as (Hbm & HnS & Hglob).
    destruct Hbc_sym as (gidc & Hfindc).
    pose proof (Hglob _ _ Hfindc) as Hbc.
    eapply mwf_real_local_store; eauto using Hbc_bm.
  Qed.

  Lemma Hcp_pmoo_real :
    call_pres lp bm (NoA_real bm) MWF
      interaction._push_mario_out_of_object.
  Proof.
    exact (pmoo_cp lp LO_mario LO_int bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             Hocp_find_floor
             Hwolcp_fwc
             (Hpres_obj_ext interaction._sqrtf eq_refl)
             (Hpres_obj_ext interaction._atan2s eq_refl)).
  Qed.

  Lemma Hcp_pws_real :
    call_pres lp bm (NoA_real bm) MWF
      mario_actions_submerged._perform_water_step.
  Proof.
    exact (PerformWaterStepSurface.pws_cp lp LO_mario LO_sub bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                SafeB
                (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                (fun m l m' Hf HM =>
                   mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                (mwf_real_safe_valid lp bm bc oc0 SafeB)
                Hglob_valid
                aut_local_store
                Holcp_fwc_real)
             Hocp_find_floor
             Hocp_find_ceil
             Hw1cp_v3f_real
             Hw1cp_v3fset_real
             (PerformWaterStepSurface.apw_cp lp LO_sub bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB) SafeB
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                (fun m l m' Hf HM =>
                   mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                aut_local_store
                (Hpres_obj_ext mario._sqrtf eq_refl)
                (Hpres_obj_ext interaction._atan2s eq_refl))
             Hcrs_real
             Hdg_v3f_real
             Hdg_v3s_real).
  Qed.

  (* find_floor_slope: reads, plus find_floor's out-param into its own local *)
  Definition cap_ffs_lids : list ident := mario._floor :: nil.
  Definition cap_ffs_oc_pids : list ident := mario._find_floor :: nil.
  Definition cap_ffs_xids : list ident := mario._atan2s :: nil.
  Example cap_ffs_pin :
    (prog_defmap mario.prog) ! mario._find_floor_slope
    = Some (Gfun (Internal mario.f_find_floor_slope)).
  Proof. vm_compute. reflexivity. Qed.
  Example cap_ffs_pok :
    match fn_params mario.f_find_floor_slope with
    | (i, ty) :: ps =>
        Pos.eqb i mario_actions_airborne._m
        && proj_sumbool (type_eq ty tyMSp)
        && negb (mem_id mario_actions_airborne._m (map fst ps))
    | nil => false
    end = true.
  Proof. vm_compute. reflexivity. Qed.
  Example cap_ffs_walk :
    wwalk_chk' cap_ffs_lids cap_ffs_oc_pids nil nil nil nil
      false nil nil nil nil cap_ffs_xids nil nil
      (fn_body mario.f_find_floor_slope) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma Hcp_ffs_real :
    call_pres lp bm (NoA_real bm) MWF mario._find_floor_slope.
  Proof.
    apply (call_pres_of_lwalk2 lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             mario.prog mario._find_floor_slope mario.f_find_floor_slope
             nil nil cap_ffs_xids nil cap_ffs_lids cap_ffs_oc_pids nil nil
             LO_mario cap_ffs_pin cap_ffs_pok).
    - intros g Hg Hin; vm_compute in Hin;
        destruct Hin as [Heq | []]; subst g; vm_compute in Hg; discriminate.
    - intros g HH; discriminate HH.
    - intros g HH; discriminate HH.
    - intros g Hg Hin; vm_compute in Hin;
        destruct Hin as [Heq | []]; subst g; vm_compute in Hg; discriminate.
    - intros g HH; discriminate HH.
    - intros g Hg Hin; vm_compute in Hin;
        destruct Hin as [Heq | []]; subst g; vm_compute in Hg; discriminate.
    - intros g HH; discriminate HH.
    - intros g HH; discriminate HH.
    - vm_compute; intro Hin; destruct Hin as [Heq | []]; discriminate Heq.
    - intros lid Hl; unfold cap_ffs_lids in Hl; cbn [mem_id existsb] in Hl;
        apply orb_true_iff in Hl as [Hm | Hf];
        [ apply Pos.eqb_eq in Hm; subst lid; vm_compute; left; reflexivity
        | discriminate Hf ].
    - exact (mwf_real_safe_valid lp bm bc oc0 SafeB).
    - exact Hglob_valid.
    - exact aut_local_store.
    - intros fid' H; discriminate H.
    - intros fid' H; discriminate H.
    - intros fid' H; unfold cap_ffs_xids in H; cbn [mem_id existsb] in H;
        apply orb_true_iff in H as [Hm | H];
        [ apply Pos.eqb_eq in Hm; subst fid';
          exact (Hpres_obj_ext mario._atan2s eq_refl)
        | discriminate H ].
    - intros fid' H; discriminate H.
    - intros fid' H; unfold cap_ffs_oc_pids in H; cbn [mem_id existsb] in H;
        apply orb_true_iff in H as [Hm | H];
        [ apply Pos.eqb_eq in Hm; subst fid'; exact Hocp_find_floor
        | discriminate H ].
    - intros fid' H; discriminate H.
    - intros fid' H; discriminate H.
    - exact cap_ffs_walk.
  Qed.

  Hypothesis Hcp_spawn_real : call_pres_ext_sg lp bm (NoA_real bm) MWF SafeB
      behavior_actions._spawn_object.
  (* its cs form (the engine's objw class) -- star_or_key's xids row *)
  Lemma Hcpx_so_real :
    call_pres_ext_cs lp bm (NoA_real bm) MWF SafeB interaction._spawn_object.
  Proof. exact (cs_of_sg_real interaction._spawn_object eq_refl eq_refl Hcp_spawn_real). Qed.

  (* no Mario pointer among its arguments *)
  Hypothesis Hcp_savefile_real :
    call_pres_ext lp bm (NoA_real bm) MWF interaction._save_file_set_cap_pos.

  Lemma Hcp_mboc_real :
    call_pres lp bm (NoA_real bm) MWF interaction._mario_blow_off_cap.
  Proof.
    exact (mboc_cp lp LO_int LO_mario bm (NoA_real bm) MWF SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             HSafeB_not_bm
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (* HMWF_flags: a Mint32 store at (bm,4) is window-disjoint *)
             (fun mm mm' vv HM Hst =>
                mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                  Hgms_blk Hgtimer_blk Htable_blk Hktab_blk mm mm' Mint32 4 vv
                  HM eq_refl Hst)
             Hcp_spawn_real Hmobj_safe_real
             Hcp_savefile_real).
  Qed.

  Hypothesis Hcpx_ibcd_real :
    call_pres_ext_wl lp bm (NoA_real bm) MWF SafeB
      interaction._init_bully_collision_data.
  Hypothesis Hcpx_tbs_real :
    call_pres_ext_ol lp bm (NoA_real bm) MWF SafeB
      interaction._transfer_bully_speed.
  Lemma Hcpra_bkbm_real :
    call_pres_ret_act lp bm (NoA_real bm) MWF
      interaction._bully_knock_back_mario.
  Proof.
    exact (BullySurface.bkbm_row lp LO_mario LO_int bm (NoA_real bm) MWF SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             Hcpx_ibcd_real Hcpx_tbs_real
             (Hpres_obj_ext interaction._atan2s eq_refl)
             (Hpres_obj_ext interaction._sqrtf eq_refl)).
  Qed.

  Lemma Hpres_ihandler : forall fid f,
      In fid interaction_handler_ids ->
      (prog_defmap interaction.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres_io lp bm (NoA_real bm) MWF SafeB f.
  Proof.
    exact (ihandler_pres_split lp LO_mario LO_int bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             Hcp_pmoo_real
             (mwf_real_ktab lp bm bc oc0 SafeB)
             (moato_row lp LO_mario LO_int bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (Hpres_obj_ext interaction._atan2s eq_refl))
             (msfv_row lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk))
             (Hpres_obj_ext interaction._set_camera_shake_from_hit eq_refl)
             (call_pres_of_body lp bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                mario.prog mario._update_mario_sound_and_camera
                mario.f_update_mario_sound_and_camera LO_mario
                umsc_pin
                (umsc_pres lp LO_mario bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                   (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   SafeB HSafeB_not_bm
                   (mwf_real_chase_root lp bm bc oc0 SafeB)
                   (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (mwf_real_sglob lp bm bc oc0 SafeB)
                   (mwf_real_chase_step lp bm bc oc0 SafeB)
                   (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   Hcsp_scm_real
                   (Hpres_floors_ext mario._raise_background_noise eq_refl)))
             (Hpres_obj_ext interaction._play_sound eq_refl)
             (dasma_row lp LO_mario LO_stp LO_int bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                Hcsp_osh_real)
             Hcpra_bkbm_real
             (msrah_row lp LO_mario LO_int bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                Hcsp_osh_real)
             (smact_pres lp LO_mario LO_stp bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk))
             (msro_row lp LO_mario LO_int bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (Hpres_obj_ext interaction._stop_shell_music eq_refl))
             (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
             (Hpres_obj_ext interaction._bhv_spawn_star_no_level_exit
                eq_refl)
             (Hpres_obj_ext interaction._atan2s eq_refl)
             (Hpres_obj_ext interaction._save_file_get_flags eq_refl)
             (Hpres_obj_ext interaction._virtual_to_segmented eq_refl)
             (Hpres_obj_ext interaction._play_cap_music eq_refl)
             (Hpres_obj_ext interaction._play_shell_music eq_refl)
             (mdho_row lp LO_mario LO_int bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                Hcsp_osh_real)
             Hcsp_scm_real
             (Hpres_obj_ext interaction._save_file_get_total_star_count
                eq_refl)
             (mwf_real_input lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (fun mm v HMx Hld =>
                mwf_real_inp lp bm bc oc0 SafeB mm HMx v Hld)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (Hpres_obj_ext interaction._save_file_collect_star_or_key
                eq_refl)
             (Hpres_obj_ext interaction._drop_queued_background_music
                eq_refl)
             (Hpres_obj_ext interaction._fadeout_level_music eq_refl)
             Hcpx_so_real
             (fun fid f Hmem _ => InterSurface.io_rest_vacuous _ fid Hmem)).
  Qed.
  Lemma Hcp_mgco_real :
    call_pres_mgco lp bm (NoA_real bm) MWF SafeB.
  Proof.
    exact (mgco_cp lp LO_mario LO_int bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)).
  Qed.

  Lemma Hcp_ckpw_real :
    call_pres lp bm (NoA_real bm) MWF
      interaction._check_kick_or_punch_wall.
  Proof.
    exact (ckpw_cp lp LO_mario LO_int bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                SafeB
                (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                (fun m l m' Hf HM =>
                   mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                (mwf_real_safe_valid lp bm bc oc0 SafeB)
                Hglob_valid
                aut_local_store
                Holcp_fwc_real)
             (msfv_row lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                SafeB HSafeB_not_bm
                (mwf_real_chase_root lp bm bc oc0 SafeB)
                (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                (mwf_real_sglob lp bm bc oc0 SafeB)
                (mwf_real_chase_step lp bm bc oc0 SafeB)
                (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                   HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk))
             (Hpres_obj_ext interaction._play_sound eq_refl)).
  Qed.
  Let Hpres_inter : body_pres lp (NoA_real bm) MWF bm
      interaction.f_mario_process_interactions :=
    inter_pres lp LO_mario LO_int bm (NoA_real bm)
      (MWF_real lp bm bc oc0 SafeB) SafeB
      (mwf_real_ctl lp bm bc oc0 SafeB)
      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
      (mwf_real_itab lp bm bc oc0 SafeB)
      Hcp_mgco_real Hcp_ckpw_real Hpres_ihandler.
  Let Hpres_wind : body_pres_s lp (NoA_real bm) MWF bm
      behavior_actions.f_spawn_wind_particles :=
    wind_pres lp bm (NoA_real bm) MWF SafeB
      (mwf_real_ctl lp bm bc oc0 SafeB)
      HSafeB_not_bm
      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
         HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
      Hcp_spawn_real
      (fun b Hb => sbs_ptr _ _ HSafeB_syms behavior_actions._gCurrentObject
                     b eq_refl Hb)
      (mwf_real_chase_step lp bm bc oc0 SafeB).
  (* the warp trigger's five external leaves *)
  Hypothesis Hpres_warp_ext : forall fid,
      mem_id fid warp_ext_ids = true ->
      call_pres_ext lp bm (NoA_real bm) MWF fid.

  (* REACHED-GATED externals: over every ef these are FALSE (EF_memcpy, EF_vload). *)
  Hypothesis Hext_action : forall ef targs tres cc vargs m t vres m',
      reached_v2 lp (External ef targs tres cc) ->
      wgate bm SafeB (type_of_fundef (External ef targs tres cc)) vargs ->
      external_call ef (lp_ge lp) vargs m t vres m' ->
      Mem.unchanged_on (action_cell bm) m m'.
  Hypothesis Hmwf_ext : forall ef targs tres cc vargs m t vres m',
      reached_v2 lp (External ef targs tres cc) ->
      wgate bm SafeB (type_of_fundef (External ef targs tres cc)) vargs ->
      external_call ef (lp_ge lp) vargs m t vres m' ->
      Mem.valid_block m bm -> MWF m -> MWF m'.
  Lemma Hchase_safe : forall delta mm b' o',
      field_offset (prog_comp_env mario.prog) mario._marioObj mario_state_members
        = Errors.OK (delta, Full) ->
      MWF mm ->
      Mem.loadv Mptr mm (Vptr bm (Ptrofs.repr delta)) = Some (Vptr b' o') ->
      SafeB b'.
  Proof. exact (mwf_real_chase_safe lp bm bc oc0 SafeB). Qed.
  Lemma Hstore_safe :
    forall e le mm a1 a2 tt le' mm' out,
      NoA_real bm mm -> MWF mm -> RealFrameValue.prov_ok (Sassign a1 a2) ->
      (forall b o, le ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
      (forall b o, le ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
      exec_stmt function_entry2 (lp_ge lp) e le mm (Sassign a1 a2) tt le' mm' out ->
      NoA_real bm mm' /\ MWF mm'.
  Proof.
    exact (mwf_real_store_safe lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk).
  Qed.

  Lemma Hcp_pgqs_real :
    call_pres_mo lp bm (NoA_real bm) MWF SafeB
      mario_step._perform_ground_quarter_step.
  Proof.
    exact (pgqs_cp lp LO_mario LO_stp bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk
                mario_step._gWaterSurfacePseudoFloor eq_refl)
             (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                SafeB
                (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                (fun m l m' Hf HM =>
                   mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                (mwf_real_safe_valid lp bm bc oc0 SafeB)
                Hglob_valid
                aut_local_store
                Holcp_fwc_real)
             Hocp_find_floor
             Hocp_find_ceil
             Hxcp_fwl_real
             Hw1cp_v3f_real
             Hw1cp_v3fset_real
             (Hpres_obj_ext mario_step._atan2s eq_refl)).
  Qed.

  Lemma Hcp_pgs :
    call_pres lp bm (NoA_real bm) MWF mario_step._perform_ground_step.
  Proof.
    exact (pgs_cp lp LO_mario LO_stp bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             Hcrs_real
             Hcp_pgqs_real
             Hcp_mgtsa_real
             Hdg_v3f_real
             Hdg_v3s_real).
  Qed.

  Lemma Hcp_avw :
    call_pres lp bm (NoA_real bm) MWF mario_step._apply_vertical_wind.
  Proof.
    apply (call_pres_of_wwalk lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             mario_step.prog mario_step._apply_vertical_wind
             mario_step.f_apply_vertical_wind nil nil nil nil
             LO_stp avw_pin avw_vars avw_params);
      try (intros fid' Hfid'; discriminate Hfid').
    exact avw_walk.
  Qed.

  Lemma Hcp_atg :
    call_pres lp bm (NoA_real bm) MWF mario_step._apply_twirl_gravity.
  Proof.
    apply (call_pres_of_wwalk lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             mario_step.prog mario_step._apply_twirl_gravity
             mario_step.f_apply_twirl_gravity nil nil nil nil
             LO_stp atg_pin atg_vars atg_params);
      try (intros fid' Hfid'; discriminate Hfid').
    exact atg_walk.
  Qed.

  Lemma Hcp_ssg :
    call_pres lp bm (NoA_real bm) MWF
      mario_step._should_strengthen_gravity_for_jump_ascent.
  Proof.
    apply (call_pres_of_wwalk lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             mario_step.prog
             mario_step._should_strengthen_gravity_for_jump_ascent
             mario_step.f_should_strengthen_gravity_for_jump_ascent
             nil nil nil nil
             LO_stp ssg_pin ssg_vars ssg_params);
      try (intros fid' Hfid'; discriminate Hfid').
    exact ssg_walk.
  Qed.

  Lemma Hcp_ag :
    call_pres lp bm (NoA_real bm) MWF mario_step._apply_gravity.
  Proof.
    apply (call_pres_of_wwalk_cact lp LO_mario bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             mario_step.prog mario_step._apply_gravity
             mario_step.f_apply_gravity
             (mario_step._apply_twirl_gravity
                :: mario_step._should_strengthen_gravity_for_jump_ascent :: nil)
             nil (mario_step._t'17 :: nil) nil nil
             LO_stp ag_pin ag_vars ag_params ag_cact_nonparam).
    - intros fid' Hfid'.
      apply orb_true_iff in Hfid' as [Hm | Hfid'].
      + apply Pos.eqb_eq in Hm; subst fid'; exact Hcp_atg.
      + apply orb_true_iff in Hfid' as [Hm | Hfid']; [ | discriminate Hfid' ].
        apply Pos.eqb_eq in Hm; subst fid'; exact Hcp_ssg.
    - intros fid' Hfid'; discriminate Hfid'.
    - intros fid' Hfid'; discriminate Hfid'.
    - intros fid' Hfid'; discriminate Hfid'.
    - exact ag_walk.
  Qed.

  Lemma Hcp_clg_real :
    call_pres lp bm (NoA_real bm) MWF mario_step._check_ledge_grab.
  Proof.
    exact (PerformAirStepSurface.clg_cp lp LO_mario LO_stp bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             Hocp_find_floor
             Hw1cp_v3f_real
             (Hpres_obj_ext mario_step._atan2s eq_refl)).
  Qed.

  Lemma Hcp_paqs_real :
    PerformAirStepSurface.call_pres_paqs lp bm (NoA_real bm) MWF SafeB
      mario_step._perform_air_quarter_step.
  Proof.
    exact (PerformAirStepSurface.paqs_cp lp LO_mario LO_stp bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk
                mario_step._gWaterSurfacePseudoFloor eq_refl)
             (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm (NoA_real bm)
                (MWF_real lp bm bc oc0 SafeB)
                (mwf_real_ctl lp bm bc oc0 SafeB)
                SafeB
                (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                (fun m l m' Hf HM =>
                   mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                (mwf_real_safe_valid lp bm bc oc0 SafeB)
                Hglob_valid
                aut_local_store
                Holcp_fwc_real)
             Hocp_find_floor
             Hocp_find_ceil
             Hxcp_fwl_real
             Hwlcp_v3f_real
             Hw1cp_v3f_real
             (Hpres_obj_ext mario_step._atan2s eq_refl)
             Hcp_clg_real).
  Qed.

  Lemma Hcp_pas :
    call_pres lp bm (NoA_real bm) MWF mario_step._perform_air_step.
  Proof.
    exact (pas_cp lp LO_mario LO_stp bm (NoA_real bm)
             (MWF_real lp bm bc oc0 SafeB) SafeB
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
             (fun m l m' Hf HM =>
                mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
             (mwf_real_safe_valid lp bm bc oc0 SafeB)
             Hglob_valid
             aut_local_store
             Hcrs_real
             Hcp_paqs_real
             Hcp_mgtsa_real
             Hcp_ag
             Hcp_avw
             Hdg_v3f_real
             Hdg_v3s_real).
  Qed.

  Lemma Hcp_caas_real :
    call_pres_act2 lp bm (NoA_real bm) MWF
      mario_actions_airborne._common_air_action_step.
  Proof.
    exact (AirborneLeafSurface.caas_act2_row lp LO_mario LO_stp LO_air LO_int bm
             (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             SafeB HSafeB_not_bm
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_sglob lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc
                Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (Hpres_obj_ext mario._play_sound eq_refl)
             Hpres_obj_ext
             Hcsp_osh_real
             Hcsp_scm_real
             (Hpres_obj_ext mario._sqrtf eq_refl)
             (Hpres_obj_ext mario._atan2s eq_refl)
             Hcpx_approach_f32_real
             Hsma_real
             (Hpres_floors_ext mario._raise_background_noise eq_refl)
             Hcp_pas).
  Qed.

  (* ==================================================================== *)
  (* THE MWF-GROUNDED THEOREM: same conclusion as the v2 capstone, but    *)
  (* the carried invariant is the concrete MWF_real -- its 14 projection/ *)
  (* stability hypotheses are PROVED, not assumed.                        *)
  (* ==================================================================== *)
  (* the five lifted surface bodies at MWF_real (SurfaceBodies) *)
  Lemma sb_ff : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                  surface_collision.f_find_floor.
  Proof.
    exact (SurfaceBodies.find_floor_pres lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             Hgms_blk Hglob_blk Hgtimer_blk Htable_blk Hktab_blk LO_surf).
  Qed.
  Lemma sb_fc : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                  surface_collision.f_find_ceil.
  Proof.
    exact (SurfaceBodies.find_ceil_pres lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             Hgms_blk Hglob_blk Hgtimer_blk Htable_blk Hktab_blk LO_surf).
  Qed.
  Lemma sb_ffwc : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                    surface_collision.f_f32_find_wall_collision.
  Proof.
    exact (SurfaceBodies.f32_find_wall_collision_pres lp bm bc oc0 SafeB Hbc_bm
             HSafeB_not_bm Hgms_blk Hglob_blk Hgtimer_blk Htable_blk Hktab_blk LO_surf).
  Qed.
  Lemma sb_fw : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                  surface_collision.f_find_water_level.
  Proof. exact (SurfaceBodies.find_water_level_pres lp bm bc oc0 SafeB). Qed.
  Lemma sb_fp : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                  surface_collision.f_find_poison_gas_level.
  Proof.
    exact (SurfaceBodies.find_poison_gas_level_pres lp bm bc oc0 SafeB Hbc_bm).
  Qed.
  (* the four lifted math_util bodies at MWF_real (MathBodies) *)
  Lemma mb_v3fset : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                      math_util.f_vec3f_set.
  Proof.
    exact (MathBodies.vec3f_set_pres lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk).
  Qed.
  Lemma mb_v3fcopy : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                       math_util.f_vec3f_copy.
  Proof.
    exact (MathBodies.vec3f_copy_pres lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk).
  Qed.
  Lemma mb_v3scopy : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                       math_util.f_vec3s_copy.
  Proof.
    exact (MathBodies.vec3s_copy_pres lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk).
  Qed.
  Lemma mb_atan2s : body_pres_w lp (MWF_real lp bm bc oc0 SafeB) bm SafeB
                      math_util.f_atan2s.
  Proof. exact (MathBodies.atan2s_pres lp bm bc oc0 SafeB LO_math). Qed.

  Lemma frame_call_ok_real_mwf :
    (forall m m',
      mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m ->
      execute_mario_action_step_lp lp m m' ->
      mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m')
    /\ reach_value_preserves_reached_g not_tainted bm (lp_ge lp) (NoA_real bm)
         (MWF_real lp bm bc oc0 SafeB) (call_gate bm SafeB) (reached_v2 lp)
    /\ (forall m, MWF_real lp bm bc oc0 SafeB m -> gms_cond_lp lp m bm)
    /\ chase_safe_stmt bm SafeB (MWF_real lp bm bc oc0 SafeB)
    /\ store_safe_stmt lp bm SafeB (MWF_real lp bm bc oc0 SafeB).
  Proof.
    exact (frame_call_ok_real_v2 lp LO_mario bm SafeB
             (MWF_real lp bm bc oc0 SafeB)
             (mwf_real_inp lp bm bc oc0 SafeB)
             (mwf_real_ctl lp bm bc oc0 SafeB)
             (mwf_real_act_vint lp bm bc oc0 SafeB)
             (mwf_real_pgms lp bm bc oc0 SafeB)
             (mwf_real_chase_root lp bm bc oc0 SafeB)
             (mwf_real_chase_step lp bm bc oc0 SafeB)
             HSafeB_not_bm
             (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_input lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
             (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             (mwf_real_umbi lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
             WL_exempt
             (rest_pres_decompose lp LO_mario LO_sta LO_mov LO_air LO_sub LO_cut
                LO_aut LO_obj LO_int LO_beh LO_lvl LO_stp LO_surf LO_math LO_camera LO_audio LO_sinit LO_print
                Hrest_ext_only
                (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm SafeB
                (stationary_pres lp LO_mario LO_sta LO_stp bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (stationary_leaf_callees_pres lp LO_mario LO_stp LO_sta LO_int bm
                      (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_inp lp bm bc oc0 SafeB)
                      (mwf_real_umbi lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      Hdg_v3f_real
                      Hdg_v3s_real
                      Hsma_real
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hpres_sta_ext
                      Hcp_pgs
                      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                      Hcsp_osh_real
                      (Hpres_obj_ext interaction._sqrtf eq_refl)
                      (Hpres_obj_ext interaction._atan2s eq_refl)
                      (AutomaticLeafSurface.Hffhrp lp LO_mario bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                         (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         SafeB HSafeB_not_bm
                         (mwf_real_chase_root lp bm bc oc0 SafeB)
                         (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_sglob lp bm bc oc0 SafeB)
                         (mwf_real_chase_step lp bm bc oc0 SafeB)
                         (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         Hocp_find_floor
                         (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                         (fun m l m' Hf HM =>
                            mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                         (mwf_real_safe_valid lp bm bc oc0 SafeB)
                         Hglob_valid
                         aut_local_store)
                      Hcsp_scm_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         level_update.prog level_update._level_trigger_warp
                         level_update.f_level_trigger_warp LO_lvl
                         floors_warp_internal
                         (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                               HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            Hpres_warp_ext))
                      (Hpres_obj_ext interaction._save_file_get_total_star_count
                         eq_refl)
                      Hw1cp_v3fset_real
                      LO_lvl
                      (Hpres_obj_ext level_update._save_file_get_flags eq_refl)
                      (Hpres_obj_ext level_update._save_file_get_star_flags eq_refl)
                      (Hpres_cut_ext level_update._create_dialog_box eq_refl)
                      Hpres_sta_rest)
                   Hpres_qsand)
                (moving_pres lp LO_mario LO_mov LO_stp bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (moving_leaf_callees_pres lp LO_mario LO_stp LO_mov LO_int
                      LO_obj bm
                      (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      Hsfam_safe Hscp_mtxf_real
                      (Hpres_obj_ext mario._sqrtf eq_refl)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hsma_real Hsmawa_real
                      Hpres_mov_ext
                      Hcp_pgs
                      Hpres_obj_ext
                      Hcsp_osh_real Hcsp_scm_real
                      (* the dst-gated writer rows (dg) *)
                      Hdg_v3s_real Hdg_v3f_real
                      (mwf_real_ktab lp bm bc oc0 SafeB)
                      (mwf_real_inp lp bm bc oc0 SafeB)
                      (mwf_real_input lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      (mwf_real_safe_valid lp bm bc oc0 SafeB)
                      Hglob_valid
                      aut_local_store
                      Hocp_find_floor
                      Holcp_fwc_real
                      Hwlcp_v3f_real
                      Hpres_mov_rest)
                   Hpres_qsand)
                (airborne_pres lp LO_mario LO_air bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (airborne_leaf_callees_pres lp LO_mario LO_stp LO_air LO_int bm
                      (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hpres_obj_ext
                      Hcsp_osh_real Hcsp_scm_real
                      Hdg_v3s_real Hdg_v3f_real
                      Hcp_caas_real
                      (Hpres_obj_ext mario._sqrtf eq_refl)
                      (Hpres_obj_ext mario._atan2s eq_refl)
                      Hcpx_approach_f32_real
                      Hsma_real
                      (Hpres_floors_ext mario._raise_background_noise eq_refl)
                      Hcp_pas
                      Hcpx_approach_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         level_update.prog level_update._level_trigger_warp
                         level_update.f_level_trigger_warp LO_lvl
                         floors_warp_internal
                         (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                               HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            Hpres_warp_ext))
                      Hcp_mboc_real
                      Hdg_v3fset_real
                      Hw1cp_v3fset_real
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      ltac:(intros fid f H _; vm_compute in H; discriminate H)))
                (submerged_pres lp LO_mario LO_sub bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB) SafeB
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   HSafeB_not_bm
                   (mwf_real_chase_root lp bm bc oc0 SafeB)
                   (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (submerged_leaf_callees_pres_full lp LO_mario LO_stp LO_sub LO_int bm
                      (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      Hsma_real Hsmawa_real
                      Hcp_pas
                      (dasma_row lp LO_mario LO_stp LO_int bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                            Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                         (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         SafeB HSafeB_not_bm
                         (mwf_real_chase_root lp bm bc oc0 SafeB)
                         (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                            HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_sglob lp bm bc oc0 SafeB)
                         (mwf_real_chase_step lp bm bc oc0 SafeB)
                         (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                         (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                         Hcsp_osh_real)
                      Hcp_pgs
                      Hcp_pws_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         level_update.prog level_update._level_trigger_warp
                         level_update.f_level_trigger_warp LO_lvl
                         floors_warp_internal
                         (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                               HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            Hpres_warp_ext))
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      (Hpres_obj_ext interaction._set_camera_shake_from_hit eq_refl)
                      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                      Hcp_mgco_real
                      (Hpres_obj_ext mario_actions_object._approach_s32 eq_refl)
                      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                      (Hpres_obj_ext interaction._play_shell_music eq_refl)
                      Hcsp_osh_real
                      Hcp_ffs_real Hcpx_approach_f32_real
                      (Hpres_obj_ext mario_actions_submerged._sqrtf eq_refl)
                      (Hpres_obj_ext mario_actions_submerged._atan2s eq_refl)
                      Hdg_v3f_real
                      Hdg_v3s_real
                      Hcsp_scm_real
                      Hw1cp_v3sset_real))
                (cutscene_pres lp LO_mario LO_cut bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (CutsceneLeafSurface.cutscene_leaf_callees_pres lp LO_mario
                      LO_stp LO_int LO_lvl LO_cut bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hsma_real Hsmawa_real
                      Hdg_v3f_real
                      Hdg_v3s_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         level_update.prog level_update._level_trigger_warp
                         level_update.f_level_trigger_warp LO_lvl
                         floors_warp_internal
                         (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                               HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            Hpres_warp_ext))
                      Hcp_pas
                      Hcsp_scm_real
                      (Hpres_obj_ext interaction._set_camera_shake_from_hit eq_refl)
                      (StationaryLeafSurface.llit_row lp LO_mario bm
                         (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                         (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         SafeB HSafeB_not_bm
                         (mwf_real_chase_root lp bm bc oc0 SafeB)
                         (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_sglob lp bm bc oc0 SafeB)
                         (mwf_real_chase_step lp bm bc oc0 SafeB)
                         (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         LO_lvl
                         (Hpres_obj_ext level_update._save_file_get_flags eq_refl)
                         (Hpres_obj_ext level_update._save_file_get_star_flags eq_refl)
                         (Hpres_cut_ext level_update._create_dialog_box eq_refl))
                      (ObjectLeafSurface.pmlso_row lp LO_mario bm
                         (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                         (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         SafeB HSafeB_not_bm
                         (mwf_real_chase_root lp bm bc oc0 SafeB)
                         (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_sglob lp bm bc oc0 SafeB)
                         (mwf_real_chase_step lp bm bc oc0 SafeB)
                         (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (Hpres_obj_ext mario._play_sound eq_refl))
                      Hpres_cut_ext
                      Hcsp_omfd_real Hcsp_scale_real Hcs_soawr_real
                      (Hpres_obj_ext interaction._atan2s eq_refl)
                      Hcpx_approach_real
                      Hcpx_so_real
                      (Hpres_obj_ext interaction._save_file_get_flags eq_refl)
                      (Hpres_obj_ext interaction._save_file_set_flags eq_refl)
                      (Hpres_obj_ext mario._sqrtf eq_refl)
                      Hdg_v3fset_real
                      Hcp_pgs
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      (mwf_real_safe_valid lp bm bc oc0 SafeB)
                      Hglob_valid
                      aut_local_store
                      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                      Hgeo_real
                      Hocp_rai_real
                      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                      Hcsp_osh_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         mario.prog mario._update_mario_sound_and_camera
                         mario.f_update_mario_sound_and_camera LO_mario
                         umsc_pin
                         (umsc_pres lp LO_mario bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                               Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                               Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            SafeB HSafeB_not_bm
                            (mwf_real_chase_root lp bm bc oc0 SafeB)
                            (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                               HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                               Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_sglob lp bm bc oc0 SafeB)
                            (mwf_real_chase_step lp bm bc oc0 SafeB)
                            (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                               HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            Hcsp_scm_real
                            (Hpres_floors_ext mario._raise_background_noise eq_refl)))
                      (Hpres_obj_ext interaction._save_file_clear_flags eq_refl)
                      Hcp_spawn_real Hmobj_safe_real
                      Hgobj_safe Hcp_soawr_real
                      Hdg_v3scopy_real
                      (Hpres_obj_ext mario_actions_cutscene._override_viewport_and_clip
                         eq_refl)
                      (Hpres_obj_ext mario_actions_cutscene._reset_cutscene_msg_fade
                         eq_refl)
                      (Hpres_obj_ext mario_actions_cutscene._anim_spline_init eq_refl)
                      Hdg_spoll_real
                      (mwf_real_inp lp bm bc oc0 SafeB)
                      (mwf_real_input lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      Hdg_v3f_real
                      Hdg_v3s_real
                      Hw1cp_v3f_real
                      Hwlcp_v3f_real
                      Hocp_find_floor
                      (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm
                         (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         SafeB
                         (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                         (fun m l m' Hf HM =>
                            mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                         (mwf_real_safe_valid lp bm bc oc0 SafeB)
                         Hglob_valid
                         aut_local_store
                         Holcp_fwc_real)
                      LO_mov
                      (fun fid f Hmem _ =>
                         CutsceneLeafSurface.cut_rest_vacuous _ fid Hmem)))
                (automatic_pres lp LO_mario LO_aut bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (automatic_leaf_callees_pres lp LO_mario LO_stp LO_aut bm
                      (NoA_real bm)
                      (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_inp lp bm bc oc0 SafeB)
                      Hdg_v3s_real
                      Hcsp_scm_real
                      Hsma_real Hsmawa_real
                      Hdg_v3f_real
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hocp_find_floor
                      Hocp_find_ceil
                      (call_pres_ext_wc_of_wol lp bm (NoA_real bm) MWF SafeB
                         mario_actions_automatic._f32_find_wall_collision
                         Hwolcp_fwc)
                      Hdg_v3f_real
                      Hdg_v3s_real
                      (call_pres_ext_ol_of_wol lp bm (NoA_real bm) MWF SafeB
                         mario_actions_automatic._f32_find_wall_collision
                         Hwolcp_fwc)
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      (mwf_real_safe_valid lp bm bc oc0 SafeB)
                      Hglob_valid
                      aut_local_store
                      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                      (Hpres_obj_ext mario._set_sound_moving_speed eq_refl)
                      (Hpres_obj_ext interaction._virtual_to_segmented eq_refl)
                      Hgeo_real
                      Hocp_rai_real
                      Hcpx_approach_real
                      Holcp_fwc_real
                      Hw1cp_v3f_real
                      Hw1cp_v3fset_real))
                (object_pres lp LO_mario LO_obj LO_stp bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (object_callees_pres lp LO_mario LO_stp LO_int LO_obj bm
                      (NoA_real bm)
                      (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk
                         Hgtimer_blk Htable_blk Hktab_blk)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hdg_v3s_real
                      Hdg_v3f_real
                      Hcsp_scm_real
                      (Hpres_obj_ext interaction._segmented_to_virtual
                         eq_refl)
                      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                      Hcsp_osh_real
                      Hsma_real
                      (Hpres_obj_ext mario_actions_object._approach_s32
                         eq_refl)
                      (Hpres_obj_ext interaction._atan2s eq_refl)
                      (Hpres_obj_ext interaction._virtual_to_segmented
                         eq_refl)
                      Hcp_pgs)
                   Hpres_qsand)
                (floors_pres lp LO_mario LO_int LO_lvl bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                   (floors_callees_pres lp LO_mario LO_stp LO_int LO_lvl bm
                      (NoA_real bm)
                      (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk
                         Hgtimer_blk Htable_blk Hktab_blk)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hcsp_scm_real
                      (Hpres_obj_ext interaction._segmented_to_virtual
                         eq_refl)
                      (Hpres_obj_ext interaction._stop_shell_music eq_refl)
                      Hcsp_osh_real
                      (Hpres_floors_ext mario._raise_background_noise
                         eq_refl)
                      (Hpres_floors_ext interaction._spawn_default_star
                         eq_refl)
                      (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                            HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                         (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm
                            Hglob_blk)
                         Hpres_warp_ext))
                   (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                      (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      Hpres_warp_ext))
                Hpres_inter Hpres_wind
                (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                   (MWF_real lp bm bc oc0 SafeB)
                   (mwf_real_ctl lp bm bc oc0 SafeB)
                   (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                      Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                   (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                   Hpres_warp_ext)
                (vfc_pres lp LO_surf (MWF_real lp bm bc oc0 SafeB) bm SafeB
                   (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                   (mwf_real_free lp bm bc oc0 SafeB Hbc_bm)
                   sb_fc)
                sb_ffwc sb_ff sb_fc sb_fp sb_fw
                mb_v3fset mb_v3fcopy mb_v3scopy mb_atan2s Hscm_body
                Hstcm_body Hfcm_body Hps_body Hpism_body Hptfi_body)
             Hext_action Hmwf_ext
             (mwf_real_entry lp bm bc oc0 SafeB Hbc_bm)
             (mwf_real_free lp bm bc oc0 SafeB Hbc_bm)
             (fun gb Hgb => proj2 (proj2 (Hgms_blk gb Hgb)))
             Hchase_safe Hstore_safe).
  Qed.

  Lemma air_leaves_real_mwf :
    forall fid f, mem_id fid airborne_callee_ids = true ->
      (prog_defmap mario_actions_airborne.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
  Proof.
    exact (airborne_leaf_callees_pres lp LO_mario LO_stp LO_air LO_int bm
                      (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
                         Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hpres_obj_ext
                      Hcsp_osh_real Hcsp_scm_real
                      Hdg_v3s_real Hdg_v3f_real
                      Hcp_caas_real
                      (Hpres_obj_ext mario._sqrtf eq_refl)
                      (Hpres_obj_ext mario._atan2s eq_refl)
                      Hcpx_approach_f32_real
                      Hsma_real
                      (Hpres_floors_ext mario._raise_background_noise eq_refl)
                      Hcp_pas
                      Hcpx_approach_real
                      (call_pres_of_body lp bm (NoA_real bm)
                         (MWF_real lp bm bc oc0 SafeB)
                         (mwf_real_ctl lp bm bc oc0 SafeB)
                         level_update.prog level_update._level_trigger_warp
                         level_update.f_level_trigger_warp LO_lvl
                         floors_warp_internal
                         (warp_pres lp LO_mario LO_lvl bm (NoA_real bm)
                            (MWF_real lp bm bc oc0 SafeB)
                            (mwf_real_ctl lp bm bc oc0 SafeB)
                            (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                               HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                            (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                            Hpres_warp_ext))
                      Hcp_mboc_real
                      Hdg_v3fset_real
                      Hw1cp_v3fset_real
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      ltac:(intros fid f H _; vm_compute in H; discriminate H)).
  Qed.

  Lemma auto_leaves_real_mwf :
    forall fid f, mem_id fid automatic_callee_ids = true ->
      (prog_defmap mario_actions_automatic.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
  Proof.
    exact
                   (automatic_leaf_callees_pres lp LO_mario LO_stp LO_aut bm
                      (NoA_real bm)
                      (MWF_real lp bm bc oc0 SafeB)
                      (mwf_real_ctl lp bm bc oc0 SafeB)
                      (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
                      (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      SafeB HSafeB_not_bm
                      (mwf_real_chase_root lp bm bc oc0 SafeB)
                      (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_sglob lp bm bc oc0 SafeB)
                      (mwf_real_chase_step lp bm bc oc0 SafeB)
                      (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
                         HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
                      (mwf_real_inp lp bm bc oc0 SafeB)
                      Hdg_v3s_real
                      Hcsp_scm_real
                      Hsma_real Hsmawa_real
                      Hdg_v3f_real
                      (Hpres_obj_ext mario._play_sound eq_refl)
                      Hocp_find_floor
                      Hocp_find_ceil
                      (call_pres_ext_wc_of_wol lp bm (NoA_real bm) MWF SafeB
                         mario_actions_automatic._f32_find_wall_collision
                         Hwolcp_fwc)
                      Hdg_v3f_real
                      Hdg_v3s_real
                      (call_pres_ext_ol_of_wol lp bm (NoA_real bm) MWF SafeB
                         mario_actions_automatic._f32_find_wall_collision
                         Hwolcp_fwc)
                      (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm)
                      (fun m l m' Hf HM =>
                         mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
                      (mwf_real_safe_valid lp bm bc oc0 SafeB)
                      Hglob_valid
                      aut_local_store
                      (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
                      (Hpres_obj_ext mario._set_sound_moving_speed eq_refl)
                      (Hpres_obj_ext interaction._virtual_to_segmented eq_refl)
                      Hgeo_real
                      Hocp_rai_real
                      Hcpx_approach_real
                      Holcp_fwc_real
                      Hw1cp_v3f_real
                      Hw1cp_v3fset_real).
  Qed.

  Lemma mwf_window_real_mwf : forall mm mm' ch (delta : Z) vv,
      MWF_real lp bm bc oc0 SafeB mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF_real lp bm bc oc0 SafeB mm'.
  Proof.
    exact (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
             Hgms_blk Hgtimer_blk Htable_blk Hktab_blk).
  Qed.

  Lemma frame_ok_real_mwf :
    forall m m',
      mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m ->
      execute_mario_action_step_lp lp m m' ->
      mem_ok_lp bm (MWF_real lp bm bc oc0 SafeB) m'.
  Proof. exact (proj1 frame_call_ok_real_mwf). Qed.

  Theorem noA_no_spawn_never_flying_real_mwf :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init ->
      Forall (fun i => a_pressed_real bm i = false) is ->
      Forall (fun i => spawn_flying i = false) is ->
      reachable mem mem (step_real lp) init is m ->
      ~ mem_flying_lp bm m.
  Proof.
    intros init is m Hinit HnoA _ Hreach.
    eapply (noA_run_not_flying mem mem (a_pressed_real bm) (step_real lp)
              (mem_flying_lp bm) (mem_ok_lp bm MWF) init).
    - exact Hinit.
    - intros i s s' _ Hphi Hst.
      exact (frame_ok_real_mwf s s' Hphi (step_real_steps lp i s s' Hst)).
    - exact (mem_ok_not_flying_lp bm MWF).
    - exact HnoA.
    - exact Hreach.
  Qed.

End NoARealInputMWF.
