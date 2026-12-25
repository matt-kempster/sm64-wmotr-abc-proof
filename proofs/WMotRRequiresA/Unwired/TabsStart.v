(* ===================================================================== *)
(* TabsStart (GOAL 2, design, 2026-12-25; no row changed): TABS (Tabs.v)     *)
(* holds at the real start state (StartTerrain.wit_chain's m11, the witness *)
(* of StartSat) and after the one real frame run from it (the audio tick,   *)
(* the gfx pool, the controller poll, then play_mode_normal's two slices    *)
(* around the real area_update_objects, as StartTerrain.frame_w).           *)
(* The check: each table's block holds the boot image's bytes in both       *)
(* memories (vm), and the entry and the frame keep old blocks' permissions, *)
(* so every load is the boot image's (Tabs.tabs_boot).                      *)
(* ===================================================================== *)
From Coq Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Memdata Globalenvs
  Ctypes Clight ClightBigstep Events.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec WMotREntry EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.WMotRRequiresA Require LevelFlank.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require level_update game_init sound_init area mario.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.Tabs.
Import ListNotations.
Module CM := SM64.Proofs.Interp.CMem.
Arguments Done {A}.

(* ---- the frame, returning its last memory ---- *)
Definition frame_end (run : runT) (srun : srunT) (m : mem) : option mem :=
  match run m (Internal sound_init.f_audio_game_loop_tick) [] with Done (_, i1, _) =>
  match run i1 (Internal game_init.f_select_gfx_pool) [] with Done (_, i, _) =>
  match run i (Internal game_init.f_read_controller_inputs) [] with Done (_, ma0, _) =>
  match srun empty_env (create_undef_temps (fn_temps level_update.f_play_mode_normal)) ma0 LevelFlank.lv_pre with
  | Done (_, le, ma, _) =>
  match run ma (Internal area.f_area_update_objects) [] with Done (_, m3, _) =>
  match srun empty_env le m3 LevelFlank.lv_post with Done (_, _, m4, _) => Some m4
  | _ => None end | _ => None end | _ => None end | _ => None end | _ => None end | _ => None end.

Definition frame_to (ge : genv) (m m4 : mem) : Prop :=
  exists i1 i m0 le ma m3,
    (exists t v, eval_funcall function_entry2 ge m (Internal sound_init.f_audio_game_loop_tick) [] t i1 v)
    /\ (exists t v, eval_funcall function_entry2 ge i1 (Internal game_init.f_select_gfx_pool) [] t i v)
    /\ (exists t v, eval_funcall function_entry2 ge i (Internal game_init.f_read_controller_inputs) [] t m0 v)
    /\ (exists t out, exec_stmt function_entry2 ge empty_env
                        (create_undef_temps (fn_temps level_update.f_play_mode_normal)) m0 LevelFlank.lv_pre
                        t le ma out)
    /\ (exists t v, eval_funcall function_entry2 ge ma (Internal area.f_area_update_objects) [] t m3 v)
    /\ (exists t le' out, exec_stmt function_entry2 ge empty_env le m3 LevelFlank.lv_post t le' m4 out).

Section FR.
  Variables (ge : genv) (run : runT) (srun : srunT).
  Hypothesis Rk : forall m f a t m' v, run m f a = Done (t, m', v) -> acc_keep m m'.
  Hypothesis Sk : forall e le m s t le' m' out, srun e le m s = Done (t, le', m', out) -> acc_keep m m'.
  Lemma frame_end_ok : forall m m4, frame_end run srun m = Some m4 ->
    acc_keep m m4 /\
    ((forall m f a t m' v, run m f a = Done (t, m', v) -> eval_funcall function_entry2 ge m f a t m' v) ->
     (forall e le m s t le' m' out, srun e le m s = Done (t, le', m', out) ->
        exec_stmt function_entry2 ge e le m s t le' m' out) -> frame_to ge m m4).
  Proof.
    intros m m4 H. unfold frame_end in H.
    destruct (run m _ _) as [[[t1 i1] v1]| ? ? ?] eqn:R1; [ | discriminate H ].
    destruct (run i1 _ _) as [[[t2 i] v2]| ? ? ?] eqn:R2; [ | discriminate H ].
    destruct (run i _ _) as [[[t3 m0] v3]| ? ? ?] eqn:R3; [ | discriminate H ].
    destruct (srun _ _ m0 _) as [[[[t4 le] ma] o4]| ? ? ?] eqn:R4; [ | discriminate H ].
    destruct (run ma _ _) as [[[t5 m3] v5]| ? ? ?] eqn:R5; [ | discriminate H ].
    destruct (srun _ le m3 _) as [[[[t6 le6] m4'] o6]| ? ? ?] eqn:R6; [ | discriminate H ].
    injection H as <-. split.
    - refine (acc_keep_trans _ _ _ (Rk _ _ _ _ _ _ R1) _). refine (acc_keep_trans _ _ _ (Rk _ _ _ _ _ _ R2) _).
      refine (acc_keep_trans _ _ _ (Rk _ _ _ _ _ _ R3) _). refine (acc_keep_trans _ _ _ (Sk _ _ _ _ _ _ _ _ R4) _).
      exact (acc_keep_trans _ _ _ (Rk _ _ _ _ _ _ R5) (Sk _ _ _ _ _ _ _ _ R6)).
    - intros Rs Ss. exists i1, i, m0, le, ma, m3.
      split; [ exists t1, v1; exact (Rs _ _ _ _ _ _ R1) | ].
      split; [ exists t2, v2; exact (Rs _ _ _ _ _ _ R2) | ].
      split; [ exists t3, v3; exact (Rs _ _ _ _ _ _ R3) | ].
      split; [ exists t4, o4; exact (Ss _ _ _ _ _ _ _ _ R4) | ].
      split; [ exists t5, v5; exact (Rs _ _ _ _ _ _ R5) | ].
      exists t6, le6, o6; exact (Ss _ _ _ _ _ _ _ _ R6).
  Qed.
End FR.

Lemma bworld_keep : forall ef vargs m t v m', BootRun.world ef vargs m = Some (t, v, m') -> acc_keep m m'.
Proof.
  intros ef vargs m t v m' H. unfold BootRun.world in H.
  destruct ef; try discriminate H. destruct (String.eqb _ _); try discriminate H.
  destruct vargs as [| a [| a2 args]]; try discriminate H; destruct a; try discriminate H.
  destruct (_ && _); [ injection H as _ _ <-; apply acc_keep_refl | discriminate H ].
Qed.

Lemma frame_end_real : forall ge m m4,
  frame_end (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL) m = Some m4 ->
  acc_keep m m4 /\ (BootRun.world_ok ge -> frame_to ge m m4).
Proof.
  intros ge m m4 H.
  destruct (frame_end_ok ge (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL)
              (fun m f a t m' v R => ex_call_keep _ _ bworld_keep _ _ _ _ _ _ _ R)
              (fun e le m s t le' m' out R => proj1 (ex_keep _ _ bworld_keep FUEL) e le m s t le' m' out R)
              m m4 H) as (K & E).
  split; [ exact K | intros Wk ].
  exact (E (fun m f a t m' v R => ex_call_sound ge BootRun.world Wk _ _ _ _ _ _ _ R)
           (fun e le m s t le' m' out R => proj1 (ex_sound ge BootRun.world Wk FUEL) e le m s t le' m' out R)).
Qed.

(* ---- the witness chain keeps old blocks' permissions ---- *)
Lemma wit_keep : forall ge m0 m, aud_wit ge m0 = Some m -> acc_keep m0 m.
Proof.
  intros ge m0 m W. unfold aud_wit in W.
  destruct (wit_chain ge m0) as [[[[[[e6 bp] Lm] bt] bd] m11]|] eqn:WC; [ | discriminate W ].
  injection W as ->. unfold wit_chain in WC.
  destruct (Genv.find_symbol ge mario._gControllers) as [bc|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge mario._gMarioAnimsBuf) as [ab|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge level_update._sWarpDest) as [bw|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge level_update._gCurrLevelNum) as [bL|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge level_update._gCurrCourseNum) as [bC|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge game_init._gMarioAnims) as [bga|]; [ | discriminate WC ].
  destruct (Genv.find_symbol ge game_init._gControllerPads) as [bpads|]; [ | discriminate WC ].
  destruct (sym ge "sPoolStart") as [s1|]; [ | discriminate WC ].
  destruct (sym ge "sPoolEnd") as [s2|]; [ | discriminate WC ].
  destruct (sym ge "sPoolFreeSpace") as [s3|]; [ | discriminate WC ].
  destruct (sym ge "sPoolListHeadL") as [s4|]; [ | discriminate WC ].
  destruct (sym ge "sPoolListHeadR") as [s5|]; [ | discriminate WC ].
  destruct (e_chain bw bL m0) as [e6'|] eqn:Ec; [ | discriminate WC ].
  unfold e_chain in Ec.
  repeat match type of Ec with (match ?x with _ => _ end) = _ => let ee := fresh "ee" in destruct x as [ee|] eqn:?; [ | discriminate Ec ] end.
  destruct (Mem.alloc e6' 0 POOL) as [P0 bp'] eqn:AP.
  destruct (apply_writes P0 _ 0) as [P|] eqn:PW; [ | discriminate WC ].
  destruct (entry_g _ _ _ P) as [Lm'|] eqn:EN; [ | discriminate WC ].
  destruct (Mem.alloc Lm' 0 16384) as [m1 bt'] eqn:A1.
  destruct (Mem.alloc m1 0 1680) as [m3 bd'] eqn:A4.
  destruct (apply_writes m3 _ 0) as [z9|] eqn:Z9; [ | discriminate WC ].
  assert (K0 : acc_keep m0 z9).
  { eapply acc_keep_trans; [ | exact (apply_writes_keep _ _ _ _ Z9) ].
    eapply acc_keep_trans; [ | exact (alloc_keep _ _ _ _ _ A4) ].
    eapply acc_keep_trans; [ | exact (alloc_keep _ _ _ _ _ A1) ].
    eapply acc_keep_trans; [ | exact (entry_keep _ _ _ EN) ].
    eapply acc_keep_trans; [ | exact (apply_writes_keep _ _ _ _ PW) ].
    eapply acc_keep_trans; [ | exact (alloc_keep _ _ _ _ _ AP) ].
    repeat first [ exact (cm_store_keep _ _ _ _ _ _ Ec)
                 | eapply acc_keep_trans; [ | exact (cm_store_keep _ _ _ _ _ _ Ec) ]
                 | match goal with H : CM.store _ m0 _ _ _ = Some ?x |- acc_keep m0 ?x =>
                     exact (cm_store_keep _ _ _ _ _ _ H) end
                 | match goal with H : CM.store _ _ _ _ _ = Some ?x |- acc_keep m0 ?x =>
                     eapply acc_keep_trans; [ | exact (cm_store_keep _ _ _ _ _ _ H) ] end ]. }
  clear - K0 WC.
  repeat match type of WC with
  | (match CM.store ?c ?x ?b ?z ?v with _ => _ end) = _ =>
      let y := fresh "y" in let S := fresh "S" in
      destruct (CM.store c x b z v) as [y|] eqn:S; [ | discriminate WC ];
      pose proof (acc_keep_trans _ _ _ K0 (cm_store_keep _ _ _ _ _ _ S)); clear K0 S; rename H into K0
  end.
  injection WC as _ _ _ _ _ <-. exact K0.
Qed.

(* ---- the check ---- *)
Definition same_tabs (ge : genv) (ids : list ident) (m0 m : mem) : bool :=
  forallb (fun t => match Genv.find_symbol ge t with
    | Some b => (if plt b (Mem.nextblock m0) then true else false)
                && blk_eqb ((Mem.mem_contents m) !! b) ((Mem.mem_contents m0) !! b)
    | None => false end) ids.

Lemma same_tabs_ok : forall ge m0 m, same_tabs ge tab_ids m0 m = true -> acc_keep m0 m -> TABS ge m0 -> TABS ge m.
Proof.
  intros ge m0 m H (_ & K). apply tabs_keep. intros b ch z (t & Ht & Hs).
  pose proof (proj1 (forallb_forall _ _) H t Ht) as C. cbv beta in C. rewrite Hs in C.
  apply andb_prop in C as [V C]. destruct (plt b (Mem.nextblock m0)) as [P|]; [ | discriminate V ].
  apply load_same; [ exact (K b P) | exact (blk_eqb_get _ _ C) ].
Qed.

Definition tabs_chk (oge : option genv) (oast : option (AST.program (Ctypes.fundef function) type)) : bool :=
  match oge, oast with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 =>
          match aud_wit ge m0 with
          | Some m => same_tabs ge tab_ids m0 m
              && match frame_end (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL) m with
                 | Some m4 => same_tabs ge tab_ids m0 m4 | None => false end
          | None => false end
      | None => false end
  | _, _ => false end.

Local Opaque FUEL.
Lemma tabs_start_of : tabs_chk ge12 ast12 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  TABS (lp_ge lp) m0
  /\ exists m m4, aud_wit (lp_ge lp) m0 = Some m /\ TABS (lp_ge lp) m
       /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4) /\ TABS (lp_ge lp) m4.
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp).
  pose proof (tabs_boot lp H12 m0 Hinit) as T0. split; [ exact T0 | ].
  unfold tabs_chk in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ].
  apply andb_prop in W as [W1 W]. pose proof (wit_keep _ _ _ Ew) as K1.
  destruct (frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W ].
  destruct (frame_end_real (globalenv lp) m m4 Ef) as (K2 & E).
  exists m, m4. split; [ reflexivity | ].
  split; [ exact (same_tabs_ok _ _ _ W1 K1 T0) | ].
  split; [ exact E | exact (same_tabs_ok _ _ _ W (acc_keep_trans _ _ _ K1 K2) T0) ].
Qed.

(* the computation: the entry, then the frame *)
Local Transparent FUEL.
Lemma tabs_chk_true : tabs_chk ge12 ast12 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem tabs_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  TABS (lp_ge lp) m0
  /\ exists m m4, aud_wit (lp_ge lp) m0 = Some m /\ TABS (lp_ge lp) m
       /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4) /\ TABS (lp_ge lp) m4.
Proof. exact (tabs_start_of tabs_chk_true). Qed.
