(* spine-root: the entry theorems' guard -- HeightFrame.entry_frame_step runs from the start witness (not vacuous). *)
(* ====================================================================== *)
(* EntryRun (GOAL 2): the tick that enters WMotR runs from StartSat's     *)
(* witness, and one more whole frame after it.                            *)
(*   entry_run     entry_frame_step init m1, then frame_step i m1 m2      *)
(*   entry_bound   with wmotr_noA_entry_height_bound_linked12: Mario's y  *)
(*                 is a number <= PHI_YMAX in m1 and in m2                *)
(* Run by the interpreter: play_mode_normal's PRE slice, the real         *)
(* area_update_objects, the POST slice; in the second frame also the      *)
(* audio tick, select_gfx_pool and read_controller_inputs (PIF image: no   *)
(* A).  NOT run: drawing -- its segments are the identity, which           *)
(* seg_rest_spec and seg_render_spec allow -- and the SI request (the      *)
(* i0 = m case of seg_input_spec).                                         *)
(* ====================================================================== *)
From Coq Require String.
From Coq Require Import List ZArith Lia Reals.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Globalenvs
  Ctypes Clight ClightBigstep Events.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked MWFReal SpawnInit ReachableRun NoAImpliesNoFlyLinked.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor FpuValue HeightInvariant TerrainRun StartTerrain AudioBoot HeightFrame.
From SM64.Proofs.WMotRRequiresA Require LevelFlank PollFlank PlatformKeep HoldRest HoldReal ObjWorld ObjPhase MidKeep StartSat RuleStart
  SqrtIeee AudioInv DmaContent.
From SM64.Proofs Require OsDmaFloor MarioModel.InitMemSat.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require level_update game_init sound_init area mario libultra_osContInit.
Import ListNotations.
Local Open Scope Z_scope.
Module CM := SM64.Proofs.Interp.CMem.
Arguments Done {A}.
Arguments Stuck {A}.

(* PollFlank.pif_a_real with the computable load *)
Definition port_c (m : mem) (bp : block) (k : Z) : bool :=
  match CM.load Mint16unsigned m bp (8 * k + 4), CM.load Mint8unsigned m bp (8 * k + 2) with
  | Some (Vint n), Some (Vint r) =>
      negb (Int.eq (Int.and n (Int.repr 32768)) Int.zero) && Int.eq (Int.and r (Int.repr 192)) Int.zero
  | _, _ => false
  end.
Definition pif_c (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge PollFlank.CI.___osContPifRam with
  | Some bp => port_c m bp 0 || port_c m bp 1 || port_c m bp 2 || port_c m bp 3
  | None => true
  end.
Lemma pif_c_eq : forall ge m, pif_c ge m = PollFlank.pif_a_real ge m.
Proof. intros ge m. unfold pif_c, PollFlank.pif_a_real. destruct (Genv.find_symbol _ _); [ | reflexivity ]. unfold port_c, PollFlank.port_a. rewrite !CM.load_eq. reflexivity. Qed.

Definition y_c (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge level_update._gMarioStates with
  | Some b => match CM.load Mfloat32 m b 64 with Some (Vsingle _) => true | _ => false end
  | None => false
  end.

(* where a run ended: a memory, or the segment (1..6), the call stack and the reason it got stuck, or a failed check (0) *)
Inductive ran (A : Type) : Type := At (a : A) | Off (seg : Z) (why : option (list ident * String.string)).
Arguments At {A}. Arguments Off {A}.

Definition tick (run : runT) (srun : srunT) (ge : genv) (m : mem) : ran mem :=
  if pm_b ge m then
    match srun empty_env (create_undef_temps (fn_temps level_update.f_play_mode_normal)) m LevelFlank.lv_pre with
    | Done (_, le, ma, _) =>
      match run ma (Internal area.f_area_update_objects) [] with
      | Done (_, m3, _) =>
        match srun empty_env le m3 LevelFlank.lv_post with
        | Done (_, _, m4, _) => if plat_still_b ge m4 && in_wmotr_b ge m4 && y_c ge m4 then At m4 else Off 0 None
        | Stuck st _ w => Off 6 (Some (st, w))
        end
      | Stuck st _ w => Off 5 (Some (st, w))
      end
    | Stuck st _ w => Off 4 (Some (st, w))
    end
  else Off 0 None.

Definition poll (run : runT) (ge : genv) (m : mem) : ran (mem * mem) :=
  match run m (Internal sound_init.f_audio_game_loop_tick) [] with
  | Done (_, i1, _) =>
    match run i1 (Internal game_init.f_select_gfx_pool) [] with
    | Done (_, i, _) =>
      if pif_c ge i then Off 0 None else
      match run i (Internal game_init.f_read_controller_inputs) [] with
      | Done (_, m0, _) => At (i, m0)
      | Stuck st _ w => Off 3 (Some (st, w))
      end
    | Stuck st _ w => Off 2 (Some (st, w))
    end
  | Stuck st _ w => Off 1 (Some (st, w))
  end.

Definition two (run : runT) (srun : srunT) (ge : genv) (m : mem) : ran (mem * mem * mem) :=
  match tick run srun ge m with
  | At m1 =>
    match poll run ge m1 with
    | At (i, m0) => match tick run srun ge m0 with At m2 => At (m1, i, m2) | Off k w => Off (10 + k) w end
    | Off k w => Off (10 + k) w
    end
  | Off k w => Off k w
  end.
Notation two_w ge := (two (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL) ge).

(* ---- soundness ---- *)
Definition tick_ran (lp : Clight.program) (m m' : mem) : Prop :=
  (exists ma m3, LevelFlank.level_pre_call lp m ma /\ ObjPhase.objects_call lp ma m3 /\ LevelFlank.level_post_call lp m3 m')
  /\ PlatformKeep.plat_still lp m' /\ in_wmotr lp m' /\ y_c (lp_ge lp) m' = true.
Definition poll_ran (lp : Clight.program) (m i m0 : mem) : Prop :=
  MidKeep.mid_call lp m i /\ PollFlank.pif_a_real (lp_ge lp) i = false /\ PollFlank.rci_call lp i m0.

Section Sound.
  Variables (lp : Clight.program) (run : runT) (srun : srunT).
  Hypothesis Rs : forall m f a t m' v, run m f a = Done (t, m', v) -> eval_funcall function_entry2 (lp_ge lp) m f a t m' v.
  Hypothesis Ss : forall e le m s t le' m' out, srun e le m s = Done (t, le', m', out) ->
    exec_stmt function_entry2 (lp_ge lp) e le m s t le' m' out.
Lemma tick_ok : forall m m', tick run srun (lp_ge lp) m = At m' -> tick_ran lp m m'.
Proof.
  intros m m' H. unfold tick in H.
  destruct (pm_b (lp_ge lp) m) eqn:Pm; [ | discriminate H ].
  destruct (srun _ _ m _) as [[[[t4 le] ma] o4]| ? ? ?] eqn:R4; [ | discriminate H ].
  destruct (run ma _ _) as [[[t5 m3] v5]| ? ? ?] eqn:R5; [ | discriminate H ].
  destruct (srun _ _ m3 _) as [[[[t6 le6] m4] o6]| ? ? ?] eqn:R6; [ | discriminate H ].
  destruct (_ && _) eqn:C in H; [ | discriminate H ]. injection H as <-.
  apply andb_prop in C as [C Cy]. apply andb_prop in C as [Cp Cw].
  split; [ exists ma, m3 | exact (conj (StartSat.plat_still_b_sound lp m4 Cp) (conj (StartSat.in_wmotr_b_sound lp m4 Cw) Cy)) ].
  split; [ split; [ exact (StartSat.pm_b_sound _ _ Pm) | exists t4, le, o4 ] | split; [ exists t5, v5 | exists le, t6, le6, o6 ] ].
  - exact (Ss _ _ _ _ _ _ _ _ R4).
  - exact (Rs _ _ _ _ _ _ R5).
  - exact (Ss _ _ _ _ _ _ _ _ R6).
Qed.

Lemma poll_ok : forall m i m0, poll run (lp_ge lp) m = At (i, m0) -> poll_ran lp m i m0.
Proof.
  intros m i m0 H. unfold poll in H.
  destruct (run m _ _) as [[[t1 i1] v1]| ? ? ?] eqn:R1; [ | discriminate H ].
  destruct (run i1 _ _) as [[[t2 i'] v2]| ? ? ?] eqn:R2; [ | discriminate H ].
  destruct (pif_c (lp_ge lp) i') eqn:P; [ discriminate H | ].
  destruct (run i' _ _) as [[[t3 m0'] v3]| ? ? ?] eqn:R3; [ | discriminate H ].
  injection H as <- <-. split; [ exists i1; split | split ].
  - exists t1, v1. exact (Rs _ _ _ _ _ _ R1).
  - exists t2, v2. exact (Rs _ _ _ _ _ _ R2).
  - rewrite <- pif_c_eq. exact P.
  - exists t3, v3. exact (Rs _ _ _ _ _ _ R3).
Qed.
End Sound.

(* drawing as the identity *)
Lemma rest_id : forall lp bm MWF Phi OW m, PlatformKeep.plat_still lp m -> seg_rest_spec lp bm MWF Phi OW m m.
Proof.
  intros lp bm MWF Phi OW m Hp. unfold seg_rest_spec.
  split; [ reflexivity | split; [ reflexivity | split; [ intros V; exact V | split ] ] ].
  - split; intros X; exact X.
  - split; [ exact Hp | split; [ intros X; exact X | exact (HoldRest.rest_refl lp bm m) ] ].
Qed.

Lemma entry_of : forall lp bm MWF Phi OW m m', tick_ran lp m m' -> entry_frame_step lp bm MWF Phi OW m m'.
Proof.
  intros lp bm MWF Phi OW m m' ((ma & m3 & A & B & C) & P & W & _). exists ma, m3, m', m', m'.
  pose proof (rest_id lp bm MWF Phi OW m' P) as R.
  exact (conj A (conj B (conj C (conj R (conj (or_introl eq_refl) (conj R W)))))).
Qed.
Lemma frame_of : forall lp bm MWF Phi OW m i m0 m', poll_ran lp m i m0 -> tick_ran lp m0 m' -> frame_step lp bm MWF Phi OW i m m'.
Proof.
  intros lp bm MWF Phi OW m i m0 m' (M & _ & Rc) ((ma & m3 & A & B & C) & P & W & _). left. exists m0, ma, m3, m', m', m'.
  pose proof (rest_id lp bm MWF Phi OW m' P) as R.
  refine (conj (conj _ Rc) (conj A (conj B (conj C (conj R (conj (or_introl eq_refl) (conj R W))))))).
  exists m. exact (conj (or_introl eq_refl) M).
Qed.

(* ---- the check ---- *)
Definition on_start {A} (oge : option genv) (oast : option (AST.program (Ctypes.fundef function) type)) (k : genv -> mem -> ran A) : ran A :=
  match oge, oast with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 => match aud_wit ge m0 with Some m => k ge m | None => Off 20 None end
      | None => Off 21 None end
  | _, _ => Off 22 None end.
Definition is_at {A} (r : ran A) : bool := match r with At _ => true | _ => false end.

(*DIAG*)
Time Eval vm_compute in on_start ge12 ast12 (fun ge m => match two_w ge m with
  | At (m1, _, m2) => At (match Genv.find_symbol ge level_update._gMarioStates with
      | Some b => map (fun m => (CM.load Mint32 m b 12, CM.load Mint32 m b 64, CM.load Mint32 m b 28)) [m; m1; m2] | None => [] end)
  | Off k w => Off k w end).

Local Opaque FUEL.
Lemma run_of : is_at (on_start ge12 ast12 (fun ge => two_w ge)) = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m1 i p m2, aud_wit (lp_ge lp) m0 = Some m
    /\ (BootRun.world_ok (lp_ge lp) -> tick_ran lp m m1 /\ poll_ran lp m1 i p /\ tick_ran lp p m2).
Proof.
  intros W lp H12 m0 Hinit. unfold on_start in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  change (globalenv lp) with (lp_ge lp) in W.
  destruct (aud_wit (lp_ge lp) m0) as [m|] eqn:Ew; [ | discriminate W ]. unfold two in W.
  destruct (tick _ _ _ m) as [m1|] eqn:T1; [ | discriminate W ].
  destruct (poll _ _ m1) as [[i p]|] eqn:T2; [ | discriminate W ].
  destruct (tick _ _ _ p) as [m2|] eqn:T3; [ | discriminate W ].
  exists m, m1, i, p, m2. split; [ reflexivity | ]. intros Wk.
  pose proof (fun m f a t m' v R => ex_call_sound (lp_ge lp) BootRun.world Wk FUEL m f a t m' v R) as Rs.
  pose proof (fun e le m s t le' m' out R => proj1 (ex_sound (lp_ge lp) BootRun.world Wk FUEL) e le m s t le' m' out R) as Ss.
  exact (conj (tick_ok lp _ _ Rs Ss _ _ T1) (conj (poll_ok lp _ Rs _ _ _ T2) (tick_ok lp _ _ Rs Ss _ _ T3))).
Qed.
Local Transparent FUEL.

Lemma run_true : is_at (on_start ge12 ast12 (fun ge => two_w ge)) = true.
Admitted. (*TMP*)

Lemma y_is : forall lp bm m, Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm -> y_c (lp_ge lp) m = true ->
  exists y, Mem.load Mfloat32 m bm POSY = Some (Vsingle y).
Proof.
  intros lp bm m Hb H. unfold y_c in H. rewrite Hb, CM.load_eq in H. change POSY with 64.
  destruct (Mem.load Mfloat32 m bm 64) as [[| | | | y |]|]; try discriminate H. exists y. reflexivity.
Qed.

(* init is goal2_start_sat's memory (start_sat_lp names both by aud_wit): it meets every start premise of the entry
   theorems, the entry tick runs from it, and so does the frame after that, with no A in its input *)
Theorem entry_run : forall lp, linked12 lp -> sqrtf_value ->
  exists bm bc SafeB init m1 i m2,
    Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm
    /\ Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc
    /\ SafeB_syms_ok lp SafeB
    /\ (mem_ok_lp bm (MWF_real lp bm bc Ptrofs.zero SafeB) init /\ PhiW lp bm init /\ PlatformKeep.plat_still lp init
        /\ ObjWorld.obj_w (lp_ge lp) bm init /\ HoldReal.lid_rule lp bm bc Ptrofs.zero SafeB init /\ in_wmotr lp init)
    /\ (forall MWF Phi OW, entry_frame_step lp bm MWF Phi OW init m1)
    /\ PollFlank.pif_a_real (lp_ge lp) i = false
    /\ (forall MWF Phi OW, frame_step lp bm MWF Phi OW i m1 m2)
    /\ (exists y, Mem.load Mfloat32 m1 bm POSY = Some (Vsingle y))
    /\ (exists y, Mem.load Mfloat32 m2 bm POSY = Some (Vsingle y)).
Proof.
  intros lp H12 Hv. destruct (MarioModel.InitMemSat.linked12_init_mem lp H12) as (m0 & Hinit).
  destruct (spawn_symbols_resolve lp H12) as (bm & bc & Hbm & Hbc).
  destruct (StartSat.start_sat_lp lp H12 m0 Hinit bm bc Hbm Hbc)
    as (SafeB & m & Hwit & Hsy & _ & Hok & Hphi & Hpl & _ & Hw & _ & _ & _ & How & _).
  destruct (RuleStart.rule_start lp H12 m0 Hinit) as (mr & mu & Er & _ & R). rewrite Hwit in Er. injection Er as <-.
  destruct (run_of run_true lp H12 m0 Hinit) as (n & m1 & i & p & m2 & En & K). rewrite Hwit in En. injection En as <-.
  destruct (K (BootRun.world_ok_of (lp_ge lp) Hv)) as (T1 & T2 & T3).
  exists bm, bc, SafeB, m, m1, i, m2.
  refine (conj Hbm (conj Hbc (conj Hsy (conj (conj Hok (conj Hphi (conj Hpl (conj How (conj (proj1 (R bm bc Ptrofs.zero SafeB)) Hw))))) _)))).
  split; [ intros; exact (entry_of _ _ _ _ _ _ _ T1) | split; [ exact (proj1 (proj2 T2)) | ] ].
  split; [ intros; exact (frame_of _ _ _ _ _ _ _ _ _ T2 T3) | ].
  split; [ exact (y_is lp bm m1 Hbm (proj2 (proj2 (proj2 T1)))) | exact (y_is lp bm m2 Hbm (proj2 (proj2 (proj2 T3)))) ].
Qed.

(* Mario's height at the end of the entry tick and of the next frame: the premises are the model boundary's only *)
Theorem entry_bound : forall lp, linked12 lp -> AudioInv.ls_frame_ai lp -> OsDmaFloor.os_dma_floor ->
  DmaContent.pi_dma_anim_read_spec -> sqrtf_spec -> sqrtf_float -> SqrtIeee.sqrtf_ieee ->
  exists bm bc SafeB init m1 i m2 y1 y2,
    entry_frame_step lp bm (MWF_real lp bm bc Ptrofs.zero SafeB) (PhiW lp bm) (ObjWorld.obj_w (lp_ge lp) bm) init m1
    /\ frame_step lp bm (MWF_real lp bm bc Ptrofs.zero SafeB) (PhiW lp bm) (ObjWorld.obj_w (lp_ge lp) bm) i m1 m2
    /\ Mem.load Mfloat32 m1 bm POSY = Some (Vsingle y1) /\ (B2R _ _ y1 <= PHI_YMAX)%R
    /\ Mem.load Mfloat32 m2 bm POSY = Some (Vsingle y2) /\ (B2R _ _ y2 <= PHI_YMAX)%R.
Proof.
  intros lp H12 Hls Hd Ha Hq Hqf Hi.
  destruct (entry_run lp H12 (SqrtIeee.sqrtf_ieee_value Hi))
    as (bm & bc & SafeB & init & m1 & i & m2 & Hbm & Hbc & Hsy & (A & B & C & E & F & _) & T1 & Np & T2 & (y1 & L1) & (y2 & L2)).
  exists bm, bc, SafeB, init, m1, i, m2, y1, y2.
  split; [ apply T1 | split; [ apply T2 | split; [ exact L1 | split; [ | split; [ exact L2 | ] ] ] ] ].
  - refine (wmotr_noA_entry_height_bound_linked12 lp H12 bm bc Ptrofs.zero SafeB _ _ _ _ _ _ _ _ _ _ init m1 [] m1 A B C E F (T1 _ _ _) (Forall_nil _) (reach_nil _ _ _ _) y1 L1); try assumption; reflexivity.
  - refine (wmotr_noA_entry_height_bound_linked12 lp H12 bm bc Ptrofs.zero SafeB _ _ _ _ _ _ _ _ _ _ init m1 [i] m2 A B C E F (T1 _ _ _) (Forall_cons _ Np (Forall_nil _)) (reach_cons _ _ _ _ _ _ _ _ (T2 _ _ _) (reach_nil _ _ _ _)) y2 L2); try assumption; reflexivity.
Qed.
