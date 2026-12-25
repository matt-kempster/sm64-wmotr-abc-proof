(* ======================================================================= *)
(* FlgStart.v -- ANTI-SPIRAL CHECK of ObjFlags.FLG (2026-12-25): at the    *)
(* real start state (StartTerrain.wit_chain) and after its first real      *)
(* frame, every pool slot running one of ObjFlags.flg_ids has              *)
(* oFlags & 0x206 = 0.  Checked by running the real code (vm).             *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Memdata Globalenvs
  Ctypes Clight ClightBigstep Events.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import CensusV2 SpawnInit LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec FfWorld WMotRWorld
  HeightInvariant WMotRLevel WMotREntry EntryWarp TerrainRun.
From SM64.Generated Require mario level_update object_list_processor surface_load
  surface_collision wmotr_script graph_node area memory camera interaction audio_external.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
(* SquishData.sq_data's checker *)
From SM64.Proofs.WMotRRequiresA Require Import SquishStart.
From SM64.Proofs.WMotRRequiresA Require FfComplete.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Proofs.WMotRRequiresA Require CourseRun AnimData.
From SM64.Generated Require game_init area level_script sound_init platform_displacement.
From SM64.Proofs.WMotRRequiresA Require LevelFlank.
From SM64.Proofs Require AGates MWFReal.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
Import ListNotations.
Module CM := SM64.Proofs.Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require StartTerrain BhvVM.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjFlags.
Module OF := ObjFlags.
Local Open Scope Z_scope.

(* the memory after the first real frame (StartTerrain.frame_g's own calls) *)
Definition frame_mem (ge : genv) (m : mem) : option mem :=
  let run := ex_call ge BootRun.world StartTerrain.FUEL in
  let srun := ex_stmt ge BootRun.world StartTerrain.FUEL in
  match run m (Internal sound_init.f_audio_game_loop_tick) [] with
  | Done (_, i1, _) =>
  match run i1 (Internal game_init.f_select_gfx_pool) [] with
  | Done (_, i, _) =>
  match run i (Internal game_init.f_read_controller_inputs) [] with
  | Done (_, m0, _) =>
    match srun empty_env (create_undef_temps (fn_temps level_update.f_play_mode_normal)) m0 LevelFlank.lv_pre with
    | Done (_, le, ma, _) =>
      match run ma (Internal area.f_area_update_objects) [] with
      | Done (_, m3, _) =>
        match srun empty_env le m3 LevelFlank.lv_post with
        | Done (_, _, m4, _) => Some m4
        | Stuck _ _ _ => None
        end
      | Stuck _ _ _ => None
      end
    | Stuck _ _ _ => None
    end
  | Stuck _ _ _ => None end
  | Stuck _ _ _ => None end
  | Stuck _ _ _ => None end.

Definition both {A} (d : A) (f : genv -> block -> mem -> mem -> A) : A :=
  match ge12, ast12 with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 =>
        match Genv.find_symbol ge object_list_processor._gObjectPool, StartTerrain.wit_chain ge m0 with
        | Some pool, Some (_, _, _, _, _, m11) =>
            match frame_mem ge m11 with Some m4 => f ge pool m11 m4 | None => d end
        | _, _ => d end
      | None => d
      end
  | _, _ => d
  end.

(* (which of flg_ids, slot, oFlags) *)
Definition rep (ge : genv) (pool : block) (m : mem) : list (nat * Z * Z) :=
  flat_map (fun k => flat_map (fun p => if ObjWorld.runs ge pool m (Z.of_nat k) (snd p) then
      [(fst p, Z.of_nat k, match CM.load Mint32 m pool (Z.of_nat k * ObjWorld.OSZ + OF.O_OFLAGS) with
                           | Some (Vint f) => Int.unsigned f | _ => -1 end)] else [])
    (combine (seq 0 (List.length OF.flg_ids)) OF.flg_ids)) (seq 0 240).

(* the slots, printed; both lists nonempty (the check is not vacuous) *)
Eval vm_compute in both None (fun ge pool m11 m4 =>
  Some (rep ge pool m11, rep ge pool m4, OF.flg_b ge pool m11, OF.flg_b ge pool m4)).

Lemma flg_start_frame : both false (fun ge pool m11 m4 => OF.flg_b ge pool m11 && OF.flg_b ge pool m4
  && (6 <? Z.of_nat (List.length (rep ge pool m11))) && (6 <? Z.of_nat (List.length (rep ge pool m4)))) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
