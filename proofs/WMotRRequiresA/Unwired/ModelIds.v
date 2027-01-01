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
(* stores by field name *)
Definition fld (l : list ident) (s : statement) : bool := match s with Sassign (Efield _ f _) _ => PB.fmem f l | _ => false end.
Definition live1 (l : list ident) := map (fun f => (inot f, nam f)) l.
Definition ids1 (l : list string) : list ident := map ident_of_string l.
Fixpoint rootv (e : expr) : option ident := match e with Evar g _ => Some g | Efield a _ _ => rootv a | Ederef a _ => rootv a | Ebinop _ a _ _ => rootv a | _ => None end.
Definition stg (l : list ident) (s : statement) : bool := match s with Sassign a _ => match rootv a with Some g => PB.fmem g l | None => false end | _ => false end.
Definition useg (l : list ident) (s : statement) : bool := existsb (fun e => existsb (fun g => PB.uses g e) l) (PB.st_es s).
Definition rawst (s : statement) : bool := match s with Sassign (Ederef (Ebinop _ (Etempvar _ _) _ _) _) _ | Sassign (Ederef (Etempvar _ _) _) _ => true | _ => false end.
Eval vm_compute in ("CH"%string, live1 (PB.names (fld (ids1 ["children"]%string)))).
Eval vm_compute in ("STG"%string, map (fun g => (g, live1 (PB.names (stg [ident_of_string g])))) ["gEnvFxMode"; "gLoadedGraphNodes"; "D_8033A160"; "gMarioObject"]%string).
Eval vm_compute in ("USE"%string, map (fun g => (g, live1 (PB.names (useg [ident_of_string g])))) ["gEnvFxMode"; "gLoadedGraphNodes"; "D_8033A160"]%string).
Eval vm_compute in ("RAW"%string, map nam (filter inot (PB.names rawst))).
