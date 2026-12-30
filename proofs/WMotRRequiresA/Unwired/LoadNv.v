(* LoadNv.v -- load_object_collision_model keeps every permission of an old block (load_pb) and stores into old blocks only       *)
(* pointers that aim into every load-closed set (load_nv): LidPerm's and CouNv's tables over the loader's call graph.             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs ClightBigstep Memory Maps Globalenvs Events Linking.
From SM64.Generated Require surface_load object_helpers math_util memory mario level_update object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked Generic.PermWalk Generic.PermTab.
From SM64.Proofs.WMotRRequiresA Require ObjPhase FpuFloor FpuValue BuddyCalls BhvStep NvTab SpawnNv NvWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module SL := surface_load.
Module OH := object_helpers.
Definition TB : list (Clight.program * list ident) :=
  [(math_util.prog, [math_util._mtxf_rotate_zxy_and_translate]);
   (memory.prog, [memory._segmented_to_virtual]);
   (OH.prog, [OH._dist_between_objects; OH._obj_apply_scale_to_matrix; OH._obj_build_transform_from_pos_and_angle]);
   (SL.prog, [SL._min_3; SL._max_3; SL._lower_cell_index; SL._upper_cell_index; SL._surface_has_force; SL._surf_has_no_cam_collision; SL._alloc_surface_node; SL._alloc_surface;
      SL._add_surface_to_cell; SL._add_surface; SL._read_surface_data; SL._load_object_surfaces; SL._transform_object_vertices; SL._load_object_collision_model])].
Definition IDS : list ident := OH._sqrtf :: flat_map snd TB.
Definition t_ok (p : Clight.program * list ident) : bool :=
  let d := prog_defmap (fst p) in
  forallb (fun id => match d ! id with Some (Gfun (Internal f)) => s_chk IDS (var_names (fn_vars f)) (fn_body f) | _ => false end) (snd p).
Lemma tb_ok : forallb t_ok TB = true.
Proof. vm_compute. reflexivity. Qed.

Definition ent : Type := (nat * ident * bool * list nat)%type.
Definition prg (n : nat) : Clight.program := match nth_error TB n with Some p => fst p | None => memory.prog end.
Definition GS : list ident := SL._sSurfaceNodePool :: SL._sSurfacePool :: SL._gSurfaceNodesAllocated :: SL._gSurfacesAllocated :: SL._gStaticSurfacePartition :: SL._gDynamicSurfacePartition :: NvTab.gsv.
Definition ok (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : bool := LoadWalk.nyc SL._collisionData GS [] vt r gl f.
Definition raise (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : list nat :=
  fold_left (fun g k => let q := firstn k g ++ 1%nat :: skipn (S k) g in if ok vt f r q then q else g) (seq 0 (List.length gl)) gl.
Definition add (r : bool) (a : list NvWalk.went * list ent) (x : nat * ident) : list NvWalk.went * list ent :=
  let '(n, i) := x in
  match (prog_defmap (prg n)) ! i with
  | Some (Gfun (Internal f)) => let z := map (fun _ => 0%nat) (fn_params f) in if ok (fst a) f r z then let gl := let q := 2%nat :: tl z in if ok (fst a) f r q then raise (fst a) f r q else raise (fst a) f r z in ((i, r, gl) :: fst a, (n, i, r, gl) :: snd a) else a
  | _ => a
  end.
Definition fids : list (nat * ident) := flat_map (fun n => map (pair n) (match nth_error TB n with Some p => snd p | None => [] end)) (seq 0 (List.length TB)).
Definition ENTS : list ent := Eval vm_compute in rev (snd (fold_left (fun a x => add false (add true a x) x) fids (NvWalk.vt0, []))).
