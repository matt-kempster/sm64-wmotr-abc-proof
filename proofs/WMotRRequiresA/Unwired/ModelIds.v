(* ModelIds.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- every model id a frame of play can hand to a  *)
(* spawn or a set_model is one the main script or WMotR's three groups load, so gLoadedGraphNodes[id] is NULL or a live node.   *)
(*   RUN        every function a frame can run without A: the script machine, the scripts a slot can run, Mario's turn with     *)
(*              the handlers of NoAActions.R_noA_list                                                                          *)
(*   sites_ok   in RUN a model id is a constant of LOADED, or a parameter handed on by a function of POS, but at the 8 sites    *)
(*              of EXC; the functions of POS are called by name only (pos_called)                                              *)
(*   scripts_ok, tables_ok   what the 8 read: a script's words, and the `model' fields of five tables' structs, never stored    *)
(*   writers    who stores sharedChild, children, prevObj and a graph node's fields in RUN                                     *)
(*   level_ok   the slots filled at level load: the level script's object commands and Mario's, the macro list               *)
(* LEVEL is read off levels/scripts.c, which is not generated.  No level reloads an id of the main script, so an entry there   *)
(* never names a later level's freed pool.                                                                                     *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Values AST Ctypes Clight Clightdefs.
From SM64.Generated Require object_list_processor behavior_data behavior_actions behavior_script spawn_object mario object_helpers graph_node wmotr_script wmotr_level_data macro_special_objects.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjWorld ObjCensus ObjLists ParticleBits BhvVM BehaviorScripts DryProbe.
Import ListNotations.
Local Open Scope Z_scope.
Module PB := ParticleBits.
Module OW := ObjWorld.
(* the ids level_main_scripts_entry and script_func_global_1, _3, _18 load (levels/scripts.c), and 0, never loaded *)
Definition LEVEL : list Z := [0; 1; 84; 86; 87; 100; 101; 102; 103; 104; 116; 117; 118; 119; 120; 121; 122; 124; 127; 128; 129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 142; 143; 144; 145; 148; 149; 150;
  156; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 170; 180; 185; 186; 187; 188; 190; 192; 194; 195; 200; 201; 202; 203; 204; 205; 206; 207; 212; 215; 216; 217; 218; 219; 220; 223; 224; 225].
(* those of them some slot of WMotR can have: 223 (chuckya, whose node calls geo_update_held_mario_pos) is not one.  204 is bhv_celebration_star_init's, which never runs (dead_writers) *)
Definition LOADED : list Z := [0; 1; 116; 117; 118; 121; 122; 127; 128; 129; 130; 131; 132; 134; 135; 136; 137; 138; 139; 142; 143; 144; 148; 149; 150; 158; 159; 160; 161; 162; 163; 164; 165; 166; 167; 168; 185; 190; 195; 201; 204; 212; 215; 219].
Lemma loaded_level : forallb (fun z => existsb (Z.eqb z) LEVEL) LOADED = true /\ existsb (Z.eqb 223) LEVEL = true /\ existsb (Z.eqb 223) LOADED = false.
Proof. vm_compute. auto. Qed.
Definition loadedb (z : Z) : bool := existsb (Z.eqb z) LOADED.
(* the functions that take a model id, and where *)
Definition POS : list (ident * nat) := map (fun p => (ident_of_string (fst p), snd p)) [
  ("spawn_object_at_origin", 2); ("spawn_object", 1); ("spawn_object_abs_with_rot", 2); ("spawn_object_rel_with_rot", 1); ("spawn_obj_with_transform_flags", 1);
  ("try_to_spawn_object", 3); ("spawn_object_with_scale", 1); ("spawn_object_relative", 5); ("spawn_object_relative_with_scale", 6); ("cur_obj_set_model", 0);
  ("obj_spawn_loot_coins", 5); ("spawn_particle", 1); ("spawn_triangle_break_particles", 1)]%string%nat.
Fixpoint strip (e : expr) : expr := match e with Ecast a _ => strip a | _ => e end.
Definition sharedch (e : expr) : bool := match e with Efield _ f _ => Pos.eqb f graph_node._sharedChild | _ => false end.
Definition nam := Ctypesdefs.string_of_ident.
Definition ids1 (l : list string) : list ident := map ident_of_string l.
(* ---- what runs in a frame of play: the script machine, every script a slot can run, and Mario's turn with the handlers of the actions reachable without A ---- *)
Definition STOP : PTree.t unit := fold_right (fun x t => PTree.set x tt t) (PTree.empty _) DryProbe.DISP.
Definition RUN : list ident := Eval vm_compute in map fst (PTree.elements (BehaviorScripts.close 1000000
  (ids1 ["cur_obj_update"; "update_objects"; "update_camera"; "play_mode_normal"; "update_hud_values"]%string ++ BehaviorScripts.reached_bhvs ++ DryProbe.HS ++ DryProbe.ORD ++ DryProbe.EMA) STOP)).
Definition inr (f : ident) : bool := PB.fmem f RUN.

(* ---- the sites: a constant id, a parameter handed on, or a table read (EXC, section below) ---- *)
Definition defs (t : ident) (b : statement) : list expr := flat_map (fun s => match s with Sset x e => if Pos.eqb x t then [strip e] else [] | Scall (Some x) _ _ => if Pos.eqb x t then [Evar x Tvoid] else [] | Sbuiltin (Some x) _ _ _ => if Pos.eqb x t then [Evar x Tvoid] else [] | _ => [] end) (PB.subs b).
(* the only value the temporary can have: its one definition, or, never set, the parameter it is *)
Inductive org := OC (z : Z) | OP (n : nat) | OE (x : option expr).
Fixpoint pidx (x : ident) (l : list (ident * type)) (n : nat) : option nat := match l with [] => None | (y, _) :: r => if Pos.eqb x y then Some n else pidx x r (S n) end.
Definition ksgn (e : expr) : option Z := match e with Eunop Oneg (Econst_int n _) _ => Some (- Int.signed n) | _ => PB.kval e end.
Definition orig (f : function) (e : expr) : org := match ksgn (strip e) with Some z => OC z | None =>
  match strip e with
  | Etempvar t _ => match defs t (fn_body f), pidx t (fn_params f) 0 with
      | [], Some n => OP n
      | [d], None => match ksgn d with Some z => OC z | None => OE (Some d) end
      | _, _ => OE None end
  | x => OE (Some x) end end.
Definition at_pos (f : ident) (n : nat) : bool := existsb (fun p => Pos.eqb (fst p) f && Nat.eqb (snd p) n) POS.
Definition mok (fd : ident * function) (e : expr) : bool := match orig (snd fd) e with OC z => loadedb z | OP n => at_pos (fst fd) n | OE _ => false end.
(* gLoadedGraphNodes[e], e a model id *)
Definition LGN : ident := ident_of_string "gLoadedGraphNodes".
Definition rootis (f : function) (a : expr) : bool := match strip a with Evar g _ => Pos.eqb g LGN | Etempvar t _ => match defs t (fn_body f), pidx t (fn_params f) 0 with [Evar g _], None => Pos.eqb g LGN | _, _ => false end | _ => false end.
Definition ent (fd : ident * function) (e : expr) : bool := match e with Ederef (Ebinop Oadd a i _) _ => rootis (snd fd) a && mok fd i | _ => false end.
Definition entry (fd : ident * function) (e : expr) : bool := ent fd (strip e) || match orig (snd fd) e with OE (Some d) => ent fd d | _ => false end.
Definition scl (fd : ident * function) (s : statement) : list (ident * bool) := match s with
  | Scall _ (Evar g _) l => if Pos.eqb g (ident_of_string "geo_obj_init") then [(g, match nth_error l 1 with Some a => entry fd a | None => false end)] else
      flat_map (fun p => if Pos.eqb (fst p) g then [(g, match nth_error l (snd p) with Some a => mok fd a | None => false end)] else []) POS
  | Sassign l r => if sharedch l then [(graph_node._sharedChild, entry fd r || (Pos.eqb (fst fd) (ident_of_string "geo_obj_init") && match orig (snd fd) r with OP 1%nat => true | _ => false end))] else []
  | _ => [] end.
Definition csites : list (ident * (ident * bool)) := flat_map (fun fd => if inr (fst fd) then map (fun q => (fst fd, q)) (flat_map (scl fd) (PB.subs (fn_body (snd fd)))) else []) PB.funs.
Definition EXC : list string := ["exclamation_box_spawn_contents"; "bhv_mario_update"; "spawn_water_droplet"; "cur_obj_spawn_particles"; "bhv_cmd_set_model"; "bhv_cmd_spawn_child"; "bhv_cmd_spawn_obj"; "bhv_cmd_spawn_child_with_param"]%string.
Lemma sites_ok : (List.length csites, map (fun x => nam (fst x)) (filter (fun x => negb (snd (snd x))) csites)) = (84%nat, EXC).
Proof. vm_compute. reflexivity. Qed.
(* a function of POS or geo_obj_init is only called, by name *)
Definition tkn : list ident := ident_of_string "geo_obj_init" :: map fst POS.
Definition nocall (s : statement) : list expr := match s with Scall _ (Evar _ _) l => l | _ => PB.st_es s end.
Lemma pos_called : PB.names (fun s => existsb (fun e => existsb (fun g => PB.uses g e) tkn) (nocall s)) = [].
Proof. vm_compute. reflexivity. Qed.
Definition vars : list (ident * globvar type) := flat_map (fun p : Clight.program => flat_map (fun d : ident * globdef Clight.fundef type => match d with (id, Gvar v) => [(id, v)] | _ => [] end) (prog_defs p)) ObjTable.lprogs.
Lemma pos_tables : filter (fun d => existsb (fun x => match x with Init_addrof g _ => PB.fmem g tkn | _ => false end) (gvar_init (snd d))) vars = [].
Proof. vm_compute. reflexivity. Qed.

(* ---- what the 8 read ---- *)
(* the script words that name a model: 0x1B (its low half), 0x1C, 0x29, 0x2C (the next word); every word is tried as a command *)
Fixpoint smod (l : list init_data) : list Z := match l with
  | Init_int32 w :: r => let op := Int.unsigned (Int.shru w (Int.repr 24)) in
     (if op =? 27 then [Int.signed (Int.sign_ext 16 w)] else if (op =? 28) || (op =? 44) || (op =? 41) then match r with Init_int32 z :: _ => [Int.unsigned z] | _ => [-5] end else []) ++ smod r
  | _ :: r => smod r | [] => [] end.
Lemma scripts_ok : forallb (fun x => forallb loadedb (smod (BhvVM.words x))) BehaviorScripts.reached_bhvs = true.
Proof. vm_compute. reflexivity. Qed.
Definition MODEL : ident := ident_of_string "model".
(* the structs the four functions read `model' from *)
Definition mstructs : list ident := nodup Pos.eq_dec (flat_map (fun fd : ident * function => if PB.fmem (fst fd) (ids1 (firstn 4 EXC)) then flat_map (fun s => flat_map (fun e => match e with Efield a f _ =>
  if Pos.eqb f MODEL then match typeof a with Tstruct x _ => [x] | _ => [] end else [] | _ => [] end) (PB.st_es s)) (PB.subs (fn_body (snd fd))) else []) PB.funs).
(* size and offset of `model', wherever a unit knows the struct *)
Definition lay (x : ident) : list (Z * Z) := flat_map (fun p : Clight.program => match (prog_comp_env p) ! x with
  | Some co => match field_offset (prog_comp_env p) MODEL (co_members co) with Errors.OK (d, Full) => [(co_sizeof co, d)] | _ => [] end | None => [] end) ObjTable.lprogs.
Definition LAY : list (ident * (Z * Z)) := Eval vm_compute in map (fun x => (x, match lay x with l :: _ => l | [] => (0, 0) end)) mstructs.
Lemma lay_ok : map (fun x => (nam (fst x), snd x)) LAY = [("ExclamationBoxContents", (8, 3)); ("ParticleProperties", (16, 8)); ("WaterDropletParams", (36, 2)); ("SpawnParticlesInfo", (20, 2))]%string.
Proof. vm_compute. reflexivity. Qed.
Lemma lay_all : forallb (fun x => forallb (fun l => (fst l =? fst (snd x)) && (snd l =? snd (snd x))) (lay (fst x))) LAY = true.
Proof. vm_compute. reflexivity. Qed.
(* the cells at offset d of each element of size z; a cell of another width there is -1 *)
Fixpoint mcells (z d o : Z) (l : list init_data) : list Z := match l with [] => [] | i :: r =>
  (if (o mod z =? d) then match i with Init_int8 n => [Int.unsigned (Int.zero_ext 8 n)] | Init_int16 n => [Int.signed (Int.sign_ext 16 n)] | _ => [-1] end else []) ++ mcells z d (o + init_data_size i) r end.
Definition mtabs : list (string * list Z) := flat_map (fun d => match gvar_info (snd d) with Tstruct x _ | Tarray (Tstruct x _) _ _ =>
  flat_map (fun l => if Pos.eqb (fst l) x then match gvar_init (snd d) with [] => [] | i => [(nam (fst d), mcells (fst (snd l)) (snd (snd l)) 0 i)] end else []) LAY | _ => [] end) vars.
Lemma tables_ok : forallb (fun t => negb (Nat.eqb (List.length (snd t)) 0) && forallb loadedb (snd t)) mtabs = true.
Proof. vm_compute. reflexivity. Qed.
Lemma model_kept : filter inr (PB.names (fun s => match s with Sassign (Efield _ f _) _ => Pos.eqb f MODEL | _ => false end)) = [].
Proof. vm_compute. reflexivity. Qed.

(* ---- the writers in RUN ---- *)
Definition wr (f : string) : list string := map nam (filter inr (PB.names (fun s => match s with Sassign (Efield _ g _) _ => Pos.eqb g (ident_of_string f) | _ => false end))).
Definition rootv (e : expr) : option ident := (fix go e := match e with Evar g _ => Some g | Efield a _ _ | Ederef a _ | Ebinop _ a _ _ => go a | _ => None end) e.
Lemma writers : wr "sharedChild" = ["geo_obj_init"; "cur_obj_set_model"; "bhv_cmd_set_model"; "bhv_celebration_star_init"; "bhv_collect_star_init"]%string
  /\ wr "children" = ["geo_add_child"]%string /\ wr "prevObj" = ["bhv_flame_mario_loop"; "unload_object"; "allocate_object"; "bhv_cmd_spawn_obj"]%string.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* gLoadedGraphNodes is never stored; its table only through it, by the level script's commands, none of them in RUN; gEnvFxMode is named by five drawing functions, none in RUN *)
Lemma table_kept : PB.names (fun s => match s with Sassign a _ => match rootv a with Some g => Pos.eqb g LGN | None => false end | _ => false end) = []
  /\ existsb inr (ids1 ["level_cmd_load_model_from_dl"; "level_cmd_load_model_from_geo"; "level_cmd_23"; "spawn_objects_from_info"; "clear_objects"; "init_scene_graph_node_links"]%string) = false
  /\ (let fx := PB.names (fun s => existsb (fun e => PB.uses (ident_of_string "gEnvFxMode") e) (PB.st_es s)) in
      map nam fx = ["envfx_init_snow"; "envfx_cleanup_snow"; "envfx_update_particles"; "envfx_init_bubble"; "envfx_update_bubbles"]%string /\ existsb inr fx = false)
  /\ PB.names (fun s => existsb (fun e => PB.uses (ident_of_string "D_8033A160") e) (PB.st_es s)) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.
(* of the five only geo_obj_init and cur_obj_set_model run: no script has SET_MODEL, and only scripts of ObjWorld.star_cut name the star natives *)
Definition namers (f : string) : list ident := filter (fun x => existsb (fun d => match d with Init_addrof g _ => Pos.eqb g (ident_of_string f) | _ => false end) (BhvVM.words x)) BehaviorScripts.reached_bhvs.
Lemma dead_writers : filter (fun x => existsb (fun d => match d with Init_int32 w => Int.unsigned (Int.shru w (Int.repr 24)) =? 27 | _ => false end) (BhvVM.words x)) BehaviorScripts.reached_bhvs = []
  /\ map nam (namers "bhv_collect_star_init") = ["bhvStarSpawnCoordinates"; "bhvStar"]%string /\ map nam (namers "bhv_celebration_star_init") = ["bhvCelebrationStar"]%string
  /\ existsb (fun x => PB.fmem x ObjWorld.live_bhvs) (namers "bhv_collect_star_init" ++ namers "bhv_celebration_star_init") = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma model_setters : map nam (filter inr (PB.names (fun s => match s with Scall _ (Evar g _) _ => Pos.eqb g (ident_of_string "cur_obj_set_model") | _ => false end)))
  = ["bhv_spawned_star_init"; "bhv_yellow_coin_init"; "bhv_coin_formation_spawn_loop"; "jumping_box_free_update"; "bhv_jumping_box_loop"; "exclamation_box_act_1"]%string.
Proof. vm_compute. reflexivity. Qed.

(* ---- the level's own objects: its script's object commands (0x24, the model the first word's low byte), its macro list ---- *)
Definition w32 (l : list init_data) : list Z := flat_map (fun i => match i with Init_int32 w => [Int.unsigned w] | _ => [] end) l.
Definition lvl_ids : list Z := flat_map (fun v => flat_map (fun w => if w / 65536 =? 9240 then [w mod 256] else []) (w32 (gvar_init v)))
  [wmotr_script.v_script_func_local_1; wmotr_script.v_script_func_local_2; wmotr_script.v_level_wmotr_entry].
(* his: 0x25, the next word's low byte *)
Fixpoint mario_ids (l : list init_data) : list Z := match l with Init_int32 w :: r => (if Int.unsigned w / 16777216 =? 37 then match r with Init_int32 z :: _ => [Int.unsigned z mod 256] | _ => [-1] end else []) ++ mario_ids r | _ :: r => mario_ids r | [] => [] end.
Fixpoint presets (n : nat) (l : list init_data) : list Z := match n, l with
  | S n, Init_int16 w :: r => let p := Int.unsigned w mod 512 in if p <=? 30 then [] else (p - 31) :: presets n (skipn 4 r) | _, _ => [-1] end.
Definition macro_ids : list Z := map (fun p => match nth_error (gvar_init macro_special_objects.v_sMacroObjectPresets) (Z.to_nat (3 * p + 1)) with
  | Some (Init_int16 z) => Int.unsigned z | _ => -1 end) (presets 200 (gvar_init wmotr_level_data.v_wmotr_seg7_macro_objs)).
(* the collision data's one special object is preset 0 (WMotRLevel.terrain_tail) *)
Lemma level_ok : (List.length lvl_ids, mario_ids (gvar_init wmotr_script.v_level_wmotr_entry), List.length macro_ids, forallb loadedb (lvl_ids ++ macro_ids)) = (8%nat, [1], 26%nat, true).
Proof. vm_compute. reflexivity. Qed.
