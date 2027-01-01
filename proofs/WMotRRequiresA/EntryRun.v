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
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor FpuValue HeightInvariant TerrainRun StartTerrain AudioBoot HeightFrame EntryExec.
From SM64.Proofs.WMotRRequiresA Require SafeSet LevelFlank PollFlank PlatformKeep HoldRest HoldReal ObjWorld ObjPhase MidKeep StartSat RuleStart
  SqrtIeee AudioInv DmaContent ExtInert.
From SM64.Proofs Require OsDmaFloor MarioModel.InitMemSat.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require level_update game_init sound_init area mario libultra_osContInit.
Import ListNotations.
Local Open Scope Z_scope.
Arguments Done {A}.
Arguments Stuck {A}.

Lemma pif_c_eq : forall ge m, pif_c ge m = PollFlank.pif_a_real ge m.
Proof. intros ge m. unfold pif_c, PollFlank.pif_a_real. destruct (Genv.find_symbol _ _); [ | reflexivity ]. unfold port_c, PollFlank.port_a. rewrite !CM.load_eq. reflexivity. Qed.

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

Lemma y_is : forall lp bm m, Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm -> y_c (lp_ge lp) m = true ->
  exists y, Mem.load Mfloat32 m bm POSY = Some (Vsingle y).
Proof.
  intros lp bm m Hb H. unfold y_c in H. rewrite Hb, CM.load_eq in H. change POSY with 64.
  destruct (Mem.load Mfloat32 m bm 64) as [[| | | | y |]|]; try discriminate H. exists y. reflexivity.
Qed.

(* init is goal2_start_sat's memory (aud_wit's, by start_sat_lp): it meets every start premise of the entry
   theorems, the entry tick runs from it, and so does the frame after that, with no A in its input *)
Theorem entry_run : forall lp, linked12 lp -> sqrtf_value ->
  exists m0 bm bc heap init m1 i m2,
    Genv.init_mem lp = Some m0 /\ aud_wit (lp_ge lp) m0 = Some init
    /\ Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm
    /\ Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc
    /\ SafeSet.heap_ok lp heap
    /\ (mem_ok_lp bm (MWF_real lp bm bc Ptrofs.zero (SafeSet.safe_set lp heap)) init /\ PhiW lp bm init /\ PlatformKeep.plat_still lp init
        /\ ObjWorld.obj_w (lp_ge lp) bm init /\ HoldReal.lid_rule lp bm bc Ptrofs.zero (SafeSet.safe_set lp heap) init /\ in_wmotr lp init)
    /\ (forall MWF Phi OW, entry_frame_step lp bm MWF Phi OW init m1)
    /\ PollFlank.pif_a_real (lp_ge lp) i = false
    /\ (forall MWF Phi OW, frame_step lp bm MWF Phi OW i m1 m2)
    /\ (exists y, Mem.load Mfloat32 m1 bm POSY = Some (Vsingle y))
    /\ (exists y, Mem.load Mfloat32 m2 bm POSY = Some (Vsingle y)).
Proof.
  intros lp H12 Hv. destruct (MarioModel.InitMemSat.linked12_init_mem lp H12) as (m0 & Hinit).
  destruct (spawn_symbols_resolve lp H12) as (bm & bc & Hbm & Hbc).
  destruct (StartSat.start_sat_lp lp H12 m0 Hinit bm bc Hbm Hbc)
    as (heap & m & Hwit & Hsy & _ & Hok & Hphi & Hpl & _ & Hw & _ & _ & _ & How & _).
  destruct (RuleStart.rule_start lp H12 m0 Hinit) as (mr & mu & Er & _ & _ & R). rewrite Hwit in Er. injection Er as <-.
  destruct (run_of run_true lp H12 m0 Hinit) as (n & m1 & i & p & m2 & En & K). rewrite Hwit in En. injection En as <-.
  destruct (K (BootRun.world_ok_of (lp_ge lp) Hv)) as (T1 & T2 & T3).
  exists m0, bm, bc, heap, m, m1, i, m2.
  refine (conj Hinit (conj Hwit (conj Hbm (conj Hbc (conj Hsy (conj (conj Hok (conj Hphi (conj Hpl (conj How (conj (proj1 (R bm bc Ptrofs.zero (SafeSet.safe_set lp heap))) Hw))))) _)))))).
  split; [ intros; exact (entry_of _ _ _ _ _ _ _ T1) | split; [ exact (proj1 (proj2 T2)) | ] ].
  split; [ intros; exact (frame_of _ _ _ _ _ _ _ _ _ T2 T3) | ].
  split; [ exact (y_is lp bm m1 Hbm (proj2 (proj2 (proj2 T1)))) | exact (y_is lp bm m2 Hbm (proj2 (proj2 (proj2 T3)))) ].
Qed.

(* Mario's height at the end of the entry tick and of the next frame: the premises are the model boundary's only *)
Theorem entry_bound : forall lp, linked12 lp -> AudioInv.ls_frame_ai lp -> OsDmaFloor.os_dma_floor ->
  DmaContent.pi_dma_anim_read_spec -> sqrtf_spec -> ExtInert.sqrtf_float -> SqrtIeee.sqrtf_ieee ->
  exists bm bc heap init m1 i m2 y1 y2,
    entry_frame_step lp bm (MWF_real lp bm bc Ptrofs.zero (SafeSet.safe_set lp heap)) (PhiW lp bm) (ObjWorld.obj_w (lp_ge lp) bm) init m1
    /\ frame_step lp bm (MWF_real lp bm bc Ptrofs.zero (SafeSet.safe_set lp heap)) (PhiW lp bm) (ObjWorld.obj_w (lp_ge lp) bm) i m1 m2
    /\ Mem.load Mfloat32 m1 bm POSY = Some (Vsingle y1) /\ (B2R _ _ y1 <= PHI_YMAX)%R
    /\ Mem.load Mfloat32 m2 bm POSY = Some (Vsingle y2) /\ (B2R _ _ y2 <= PHI_YMAX)%R.
Proof.
  intros lp H12 Hls Hd Ha Hq Hqf Hi.
  destruct (entry_run lp H12 (SqrtIeee.sqrtf_ieee_value Hi))
    as (_ & bm & bc & heap & init & m1 & i & m2 & _ & _ & Hbm & Hbc & Hsy & (A & B & C & E & F & _) & T1 & Np & T2 & (y1 & L1) & (y2 & L2)).
  exists bm, bc, heap, init, m1, i, m2, y1, y2.
  split; [ apply T1 | split; [ apply T2 | split; [ exact L1 | split; [ | split; [ exact L2 | ] ] ] ] ].
  - refine (wmotr_noA_entry_height_bound_linked12 lp H12 bm bc Ptrofs.zero heap _ _ _ _ _ _ _ _ _ _ init m1 [] m1 A B C E F (T1 _ _ _) (Forall_nil _) (reach_nil _ _ _ _) y1 L1); try assumption; reflexivity.
  - refine (wmotr_noA_entry_height_bound_linked12 lp H12 bm bc Ptrofs.zero heap _ _ _ _ _ _ _ _ _ _ init m1 [i] m2 A B C E F (T1 _ _ _) (Forall_cons _ Np (Forall_nil _)) (reach_cons _ _ _ _ _ _ _ _ (T2 _ _ _) (reach_nil _ _ _ _)) y2 L2); try assumption; reflexivity.
Qed.
