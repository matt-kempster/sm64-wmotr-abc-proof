(* ====================================================================== *)
(* EntryExec (GOAL 2): the interpreter run EntryRun's theorems read: from  *)
(* StartSat's witness (AudioBoot.aud_wit), play_mode_normal's two slices   *)
(* around the real area_update_objects, then the poll and the same again.  *)
(* Kept apart from the proofs: with their imports it passes the 20 GB cap; *)
(* alone it takes 2.5 GB.                                                *)
(* ====================================================================== *)
From Coq Require String.
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Globalenvs
  Ctypes Clight ClightBigstep Events.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require Import TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.WMotRRequiresA Require LevelFlank.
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
  match Genv.find_symbol ge libultra_osContInit.___osContPifRam with
  | Some bp => port_c m bp 0 || port_c m bp 1 || port_c m bp 2 || port_c m bp 3
  | None => true
  end.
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

(* ---- the check ---- *)
Definition on_start {A} (oge : option genv) (oast : option (AST.program (Ctypes.fundef function) type)) (k : genv -> mem -> ran A) : ran A :=
  match oge, oast with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 => match aud_wit ge m0 with Some m => k ge m | None => Off 20 None end
      | None => Off 21 None end
  | _, _ => Off 22 None end.
Definition is_at {A} (r : ran A) : bool := match r with At _ => true | _ => false end.

Lemma run_true : is_at (on_start ge12 ast12 (fun ge => two_w ge)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

