(* ModelIds.v (unwired) *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Values AST Ctypes Clight Clightdefs.
From SM64.Generated Require object_list_processor behavior_data behavior_actions behavior_script spawn_object mario object_helpers graph_node.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjWorld ObjCensus ObjLists ParticleBits BhvVM BehaviorScripts.
Import ListNotations.
Local Open Scope Z_scope.
Module PB := ParticleBits.
Module OW := ObjWorld.
(* the ids level_main_scripts_entry and script_func_global_1, _3, _18 load (levels/scripts.c), and 0, never loaded *)
Definition LOADED : list Z := [0; 1; 84; 86; 87; 100; 101; 102; 103; 104; 116; 117; 118; 119; 120; 121; 122; 124; 127; 128; 129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 142; 143; 144; 145; 148; 149; 150;
  156; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 170; 180; 185; 186; 187; 188; 190; 192; 194; 195; 200; 201; 202; 203; 204; 205; 206; 207; 212; 215; 216; 217; 218; 219; 220; 223; 224; 225].
Definition loadedb (z : Z) : bool := existsb (Z.eqb z) LOADED.
(* the functions that take a model id, and where *)
Definition POS : list (ident * nat) := map (fun p => (ident_of_string (fst p), snd p)) [
  ("spawn_object_at_origin", 2); ("spawn_object", 1); ("spawn_object_abs_with_rot", 2); ("spawn_object_rel_with_rot", 1); ("spawn_obj_with_transform_flags", 1);
  ("try_to_spawn_object", 3); ("spawn_object_with_scale", 1); ("spawn_object_relative", 5); ("spawn_object_relative_with_scale", 6); ("cur_obj_set_model", 0);
  ("obj_spawn_loot_coins", 5); ("spawn_particle", 1); ("spawn_triangle_break_particles", 1)]%string%nat.
Fixpoint strip (e : expr) : expr := match e with Ecast a _ => strip a | _ => e end.
Definition sharedch (e : expr) : bool := match e with Efield _ f _ => Pos.eqb f graph_node._sharedChild | _ => false end.
Definition site (s : statement) : list (ident * expr) := match s with
  | Scall _ (Evar g _) l => flat_map (fun p => if Pos.eqb (fst p) g then match nth_error l (snd p) with Some a => [(g, strip a)] | None => [] end else []) POS
  | Sassign l r => if sharedch l then [(graph_node._sharedChild, strip r)] else []
  | _ => [] end.
Definition sites : list (ident * (ident * expr)) := flat_map (fun x : ident * function => map (fun q => (fst x, q)) (flat_map site (PB.subs (fn_body (snd x))))) PB.funs.
Definition okc (e : expr) : bool := match PB.kval e with Some z => loadedb z | None => false end.
Definition inot (f : ident) : bool := existsb (fun x => Pos.eqb f (fst (fst x))) ObjTable.otab.
Definition nam := Ctypesdefs.string_of_ident.
(* script words naming a model: 0x1B (low half), 0x1C / 0x2C / 0x29 (next word) *)
Fixpoint smod (l : list init_data) : list Z := match l with
  | Init_int32 w :: r => let op := Int.unsigned (Int.shru w (Int.repr 24)) in
     (if op =? 27 then [Z.land (Int.unsigned w) 65535] else if (op =? 28) || (op =? 44) || (op =? 41) then match r with Init_int32 z :: _ => [Int.unsigned z] | _ => [-5] end else []) ++ smod r
  | _ :: r => smod r | [] => [] end.
Definition info_vars (t : ident) : list (string * list init_data) := flat_map (fun p : Clight.program => flat_map (fun d : ident * globdef Clight.fundef type =>
  match d with (id, Gvar v) => if (match gvar_info v with Tstruct x _ => Pos.eqb x t | Tarray (Tstruct x _) _ _ => Pos.eqb x t | _ => false end) then [(nam id, firstn 3 (gvar_init v))] else [] | _ => [] end) (prog_defs p)) ObjTable.lprogs.
Eval vm_compute in ("SCRIPTS"%string, flat_map (fun x => match filter (fun z => negb (loadedb z)) (smod (BhvVM.words x)) with [] => [] | l => [(nam x, l)] end) BehaviorScripts.reached_bhvs).
Eval vm_compute in ("USES"%string, map nam (filter (fun x => negb (match smod (BhvVM.words x) with [] => true | _ => false end)) BehaviorScripts.reached_bhvs)).
Eval vm_compute in ("LIVE"%string, map (fun x => (nam x, existsb (Pos.eqb x) OW.live_bhvs)) BehaviorScripts.reached_bhvs).
Eval vm_compute in ("INFO"%string, info_vars (ident_of_string "SpawnParticlesInfo")).
Eval vm_compute in ("DROP"%string, info_vars (ident_of_string "WaterDropletParams")).
Eval vm_compute in ("PART"%string, firstn 8 (gvar_init object_list_processor.v_sParticleTypes), List.length (gvar_init object_list_processor.v_sParticleTypes)).
