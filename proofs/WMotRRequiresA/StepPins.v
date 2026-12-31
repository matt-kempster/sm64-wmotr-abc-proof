(* StepPins.v -- the functions object_step reaches, pinned to their Clight bodies.  Apart from CalcDW: evaluating prog_defmap beside the invariant's imports takes 20 GB. *)
From Coq Require Import ZArith List.
From compcert Require Import Coqlib Values AST Ctypes Clight Maps Globalenvs.
From SM64.Generated Require obj_behaviors memory math_util surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require ObjAlloc OrientFoot.
Module OB := SM64.Generated.obj_behaviors.
Module SC := SM64.Generated.surface_collision.
Lemma dm1 : (prog_defmap math_util.prog) ! math_util._atan2_lookup = Some (Gfun (Internal math_util.f_atan2_lookup)). Proof. vm_compute; reflexivity. Qed.
Lemma dm2 : (prog_defmap math_util.prog) ! math_util._atan2s = Some (Gfun (Internal math_util.f_atan2s)). Proof. vm_compute; reflexivity. Qed.
Lemma dm3 : (prog_defmap math_util.prog) ! math_util._mtxf_align_terrain_normal = Some (Gfun (Internal math_util.f_mtxf_align_terrain_normal)). Proof. vm_compute; reflexivity. Qed.
Lemma dm4 : (prog_defmap math_util.prog) ! math_util._vec3f_set = Some (Gfun (Internal math_util.f_vec3f_set)). Proof. vm_compute; reflexivity. Qed.
Lemma dm5 : (prog_defmap math_util.prog) ! math_util._vec3f_normalize = Some (Gfun (Internal math_util.f_vec3f_normalize)). Proof. vm_compute; reflexivity. Qed.
Lemma dm6 : (prog_defmap math_util.prog) ! math_util._vec3f_cross = Some (Gfun (Internal math_util.f_vec3f_cross)). Proof. vm_compute; reflexivity. Qed.
Lemma do1 : (prog_defmap OB.prog) ! OB._obj_orient_graph = Some (Gfun (Internal OB.f_obj_orient_graph)). Proof. vm_compute; reflexivity. Qed.
Lemma do2 : (prog_defmap OB.prog) ! OB._calc_obj_friction = Some (Gfun (Internal OB.f_calc_obj_friction)). Proof. vm_compute; reflexivity. Qed.
Lemma do3 : (prog_defmap memory.prog) ! memory._alloc_display_list = Some (Gfun (Internal memory.f_alloc_display_list)). Proof. vm_compute; reflexivity. Qed.
Lemma do4 : (prog_defmap OB.prog) ! OB._obj_find_wall = Some (Gfun (Internal OB.f_obj_find_wall)). Proof. vm_compute; reflexivity. Qed.
Lemma do5 : (prog_defmap OB.prog) ! OB._turn_obj_away_from_steep_floor = Some (Gfun (Internal OB.f_turn_obj_away_from_steep_floor)). Proof. vm_compute; reflexivity. Qed.
Lemma do6 : (prog_defmap OB.prog) ! OB._turn_obj_away_from_surface = Some (Gfun (Internal OB.f_turn_obj_away_from_surface)). Proof. vm_compute; reflexivity. Qed.
Lemma do7 : (prog_defmap OB.prog) ! OB._calc_new_obj_vel_and_pos_y = Some (Gfun (Internal OB.f_calc_new_obj_vel_and_pos_y)). Proof. vm_compute; reflexivity. Qed.
Lemma do8 : (prog_defmap OB.prog) ! OB._obj_update_pos_vel_xz = Some (Gfun (Internal OB.f_obj_update_pos_vel_xz)). Proof. vm_compute; reflexivity. Qed.
Lemma do9 : (prog_defmap OB.prog) ! OB._obj_splash = Some (Gfun (Internal OB.f_obj_splash)). Proof. vm_compute; reflexivity. Qed.
Lemma ds1 : (prog_defmap SC.prog) ! SC._find_floor = Some (Gfun (Internal SC.f_find_floor)). Proof. vm_compute; reflexivity. Qed.
Lemma ds2 : (prog_defmap SC.prog) ! SC._find_water_level = Some (Gfun (Internal SC.f_find_water_level)). Proof. vm_compute; reflexivity. Qed.
Lemma ds3 : (prog_defmap SC.prog) ! SC._find_wall_collisions = Some (Gfun (Internal SC.f_find_wall_collisions)). Proof. vm_compute; reflexivity. Qed.
Lemma ds4 : (prog_defmap SC.prog) ! SC._find_wall_collisions_from_list = Some (Gfun (Internal SC.f_find_wall_collisions_from_list)). Proof. vm_compute; reflexivity. Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Lemma pin : forall q id f, Linking.linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal f)) -> resolves_to G id f.
Proof. intros q id f L D bf g S F. apply (ObjAlloc.fun_res lp q id f L D bf g S). rewrite Genv.find_funct_find_funct_ptr. exact F. Qed.
Notation LM := (linked12_LO_math lp H12).
Notation LO := (linked12_LO_obj_behaviors lp H12).
Notation LS := (linked12_LO_surf lp H12).
Lemma r_lookup : resolves_to G math_util._atan2_lookup math_util.f_atan2_lookup. Proof. exact (pin _ _ _ LM dm1). Qed.
Lemma r_atan2s : resolves_to G math_util._atan2s math_util.f_atan2s. Proof. exact (pin _ _ _ LM dm2). Qed.
Lemma r_align : resolves_to G math_util._mtxf_align_terrain_normal math_util.f_mtxf_align_terrain_normal. Proof. exact (pin _ _ _ LM dm3). Qed.
Lemma r_ap : OrientFoot.a_pins G. Proof. exact (conj (pin _ _ _ LM dm4) (conj (pin _ _ _ LM dm5) (pin _ _ _ LM dm6))). Qed.
Lemma r_orient : resolves_to G OB._obj_orient_graph OB.f_obj_orient_graph. Proof. exact (pin _ _ _ LO do1). Qed.
Lemma r_friction : resolves_to G OB._calc_obj_friction OB.f_calc_obj_friction. Proof. exact (pin _ _ _ LO do2). Qed.
Lemma r_alloc : resolves_to G memory._alloc_display_list memory.f_alloc_display_list. Proof. exact (pin _ _ _ (linked12_LO_memory lp H12) do3). Qed.
Lemma r_surface : resolves_to G OB._turn_obj_away_from_surface OB.f_turn_obj_away_from_surface. Proof. exact (pin _ _ _ LO do6). Qed.
Lemma r_fwc : resolves_to G SC._find_wall_collisions SC.f_find_wall_collisions. Proof. exact (pin _ _ _ LS ds3). Qed.
Lemma r_fwl : resolves_to G SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list. Proof. exact (pin _ _ _ LS ds4). Qed.
Lemma has_alloc : exists b, Genv.find_symbol G memory._alloc_display_list = Some b /\ Genv.find_funct G (Vptr b Integers.Ptrofs.zero) = Some (Internal memory.f_alloc_display_list).
Proof. destruct (linkorder_resolves_internal lp memory.prog _ _ (linked12_LO_memory lp H12) do3) as (b & S & F). exists b. rewrite Genv.find_funct_find_funct_ptr. exact (conj S F). Qed.
Lemma has_align : exists b, Genv.find_symbol G math_util._mtxf_align_terrain_normal = Some b /\ Genv.find_funct G (Vptr b Integers.Ptrofs.zero) = Some (Internal math_util.f_mtxf_align_terrain_normal).
Proof. destruct (linkorder_resolves_internal lp math_util.prog _ _ LM dm3) as (b & S & F). exists b. rewrite Genv.find_funct_find_funct_ptr. exact (conj S F). Qed.
Lemma has_wall : exists b, Genv.find_symbol G OB._obj_find_wall = Some b /\ Genv.find_funct G (Vptr b Integers.Ptrofs.zero) = Some (Internal OB.f_obj_find_wall).
Proof. destruct (linkorder_resolves_internal lp OB.prog _ _ LO do4) as (b & S & F). exists b. rewrite Genv.find_funct_find_funct_ptr. exact (conj S F). Qed.
End S.
