(* ======================================================================= *)
(* SquishGap (GOAL 2, 2026-11-30): WMotR's level data leaves no ceiling    *)
(* within 150 of a floor where one of the two is an object's (dynamic)     *)
(* surface.  The level-data half of the INPUT_SQUISHED repair.             *)
(*                                                                          *)
(* The real update_mario_geometry_inputs (generated/mario.v) ORs           *)
(* INPUT_SQUISHED (0x40) into m->input exactly when m->floor != NULL and   *)
(*   (m->floor->flags & 1  ||  (m->ceil && m->ceil->flags & 1))            *)
(*   && 0.0f <= m->ceilHeight - m->floorHeight  (binary32)                 *)
(*   && m->ceilHeight - m->floorHeight <= 150.0f                           *)
(* (bit 0 = SURFACE_FLAG_DYNAMIC).  Bit 0 is set only by                   *)
(* load_object_surfaces (SquishFlags.v), reached in WMotR only from the    *)
(* exclamation boxes and the cannon lids (CollisionCensus.loaders_value).  *)
(* Both find_floor and find_ceil test the same s16 (x, z), so m->floor and *)
(* m->ceil are triangles over one point.                                    *)
(*                                                                          *)
(* This file checks, on the generated level data, that every pair          *)
(*   (object floor, any ceiling)  and  (object ceiling, any floor)          *)
(* whose x/z extents meet is more than 151 apart vertically, or the        *)
(* ceiling is below the floor (gap < -1).  Extents are widened so the      *)
(* check holds for every placement the objects can have in the game:      *)
(*   - static triangles: y-range +-1 (binary32 plane evaluation; as        *)
(*     WMotRLevel.floor_in);                                               *)
(*   - an object triangle: x/z within s * max(|vx| + |vz|) + 2 of the      *)
(*     object's macro x/z (any yaw; the mesh is scaled by s), y-range      *)
(*     placed at the macro y, +-2 (the s16 vertex rounding of              *)
(*     transform_object_vertices), widened down by WMotRLevel.obj_drop    *)
(*     (the opening lid sinks 15) and, for the lid, +200 in x (the        *)
(*     opening lid slides +4 x for timers 30..79).                          *)
(* WHAT THIS IS NOT: a fact about memory.  The world invariant still has    *)
(* to say that every surface on a partition list is one of these           *)
(* triangles (static: StartTerrain's static_agree at boot; dynamic: the    *)
(* box / lid at its home, an object fact), and that a surface with bit 0   *)
(* is an object's.  The plan is in SKILL.md (2026-11-30 SQUISH).            *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Reals Lra Lia.
From compcert Require Import Coqlib Integers AST.
From SM64.Generated Require macro_special_objects.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel.
Import ListNotations.

Local Open Scope Z_scope.

(* an axis-aligned box: x range, z range, y range *)
Record slab := mk_slab { s_x0 : Z; s_x1 : Z; s_z0 : Z; s_z1 : Z; s_y0 : Z; s_y1 : Z }.

(* a ceiling has normal.y < -0.01 (surface_load.c), and normal.y has the sign
   of the integer cross product tri_ny, so `tri_ny < 0` is a SUPERSET of the
   ceilings (as WMotRLevel.is_floor is of the floors) *)
Definition is_ceil (t : tri) : bool := tri_ny t <? 0.

Definition vx (v : vtx) : Z := let '(x, _, _) := v in x.
Definition vz (v : vtx) : Z := let '(_, _, z) := v in z.
Definition min3 (a b c : Z) : Z := Z.min a (Z.min b c).
Definition max3 (a b c : Z) : Z := Z.max a (Z.max b c).

(* a static triangle's slab *)
Definition tslab (t : tri) : slab :=
  mk_slab (min3 (vx (t_v1 t)) (vx (t_v2 t)) (vx (t_v3 t)))
          (max3 (vx (t_v1 t)) (vx (t_v2 t)) (vx (t_v3 t)))
          (min3 (vz (t_v1 t)) (vz (t_v2 t)) (vz (t_v3 t)))
          (max3 (vz (t_v1 t)) (vz (t_v2 t)) (vz (t_v3 t)))
          (tri_ylo t - 1) (tri_yhi t + 1).

(* a mesh's horizontal reach: max |x| + |z| over its vertices (bounds the
   rotated |x'|, |z'| for every yaw) *)
Definition vreach (v : vtx) : Z := Z.abs (vx v) + Z.abs (vz v).
Definition mesh_reach (ts : list tri) : Z :=
  fold_right Z.max 0 (flat_map (fun t => [vreach (t_v1 t); vreach (t_v2 t); vreach (t_v3 t)]) ts).

(* the opening lid's slide in +x (cannon_door_act_opening: +4 a frame at
   timers 30..79) *)
Definition obj_slide (b : ident) : Z :=
  if Pos.eqb b macro_special_objects._bhvCannonClosed then 200 else 0.

Definition obj_slabs (sel : tri -> bool) (o : mobj) : list slab :=
  match collision_of (bhv_of o) with
  | Some (mesh, s) =>
      let ts := parse mesh in
      let pad := s * mesh_reach ts + 2 in
      map (fun t => mk_slab (m_x o - pad) (m_x o + pad + obj_slide (bhv_of o))
                            (m_z o - pad) (m_z o + pad)
                            (m_y o + s * tri_ylo t - obj_drop (bhv_of o) - 2)
                            (m_y o + s * tri_yhi t + 2))
          (filter sel ts)
  | None => nil
  end.

Definition st_floors : list slab := map tslab (filter is_floor static_tris).
Definition st_ceils : list slab := map tslab (filter is_ceil static_tris).
Definition dyn_floors : list slab := flat_map (obj_slabs is_floor) wmotr_macro_objs.
Definition dyn_ceils : list slab := flat_map (obj_slabs is_ceil) wmotr_macro_objs.

(* non-vacuity: 414 static ceilings, 778 static floors; 7 boxes x 2 top
   triangles + 2 lids x 2 = 18 object floors; 7 boxes x 2 bottom triangles =
   14 object ceilings (the lid mesh is one flat quad, floors only) *)
Lemma slab_counts :
  (length st_ceils, length st_floors, length dyn_floors, length dyn_ceils)
  = (414%nat, 778%nat, 18%nat, 14%nat).
Proof. vm_compute. reflexivity. Qed.

(* the extents: box reach 2 * 52 + 2 = 106, lid 1 * 224 + 2 = 226 *)
Lemma reach_values :
  (mesh_reach (parse (shorts box_init)), mesh_reach (parse (shorts lid_init))) = (52, 224).
Proof. vm_compute. reflexivity. Qed.

(* ---- the check ---- *)
Definition sep (F C : slab) : bool :=
  (s_x1 F <? s_x0 C) || (s_x1 C <? s_x0 F) || (s_z1 F <? s_z0 C) || (s_z1 C <? s_z0 F)
  || (s_y1 F + 151 <? s_y0 C) || (s_y1 C + 1 <? s_y0 F).

Definition squish_check (FL CL DF DC : list slab) : bool :=
  forallb (fun F => forallb (sep F) (CL ++ DC)) DF
  && forallb (fun C => forallb (fun F => sep F C) (FL ++ DF)) DC.

Lemma squish_checks : squish_check st_floors st_ceils dyn_floors dyn_ceils = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- what it means ---- *)
Local Open Scope R_scope.

Definition in_slab (S : slab) (x z : Z) (h : R) : Prop :=
  (s_x0 S <= x <= s_x1 S)%Z /\ (s_z0 S <= z <= s_z1 S)%Z /\ IZR (s_y0 S) <= h <= IZR (s_y1 S).

Lemma sep_sound : forall F C x z hf hc, sep F C = true -> in_slab F x z hf -> in_slab C x z hc ->
  hc - hf < -1 \/ 151 < hc - hf.
Proof.
  intros F C x z hf hc Hs (Fx & Fz & Fy0 & Fy1) (Cx & Cz & Cy0 & Cy1). unfold sep in Hs.
  repeat (apply orb_true_iff in Hs as [Hs | Hs]); apply Z.ltb_lt in Hs; try lia.
  - apply IZR_lt in Hs. rewrite plus_IZR in Hs. right. lra.
  - apply IZR_lt in Hs. rewrite plus_IZR in Hs. left. lra.
Qed.

Theorem squish_generic : forall FL CL DF DC, squish_check FL CL DF DC = true ->
  forall F C x z hf hc,
    ((In F DF /\ In C (CL ++ DC)) \/ (In C DC /\ In F (FL ++ DF))) ->
    in_slab F x z hf -> in_slab C x z hc ->
    hc - hf < -1 \/ 151 < hc - hf.
Proof.
  intros FL CL DF DC H F C x z hf hc Hin HF HC.
  unfold squish_check in H. apply andb_true_iff in H as [H1 H2].
  rewrite forallb_forall in H1, H2.
  apply (sep_sound F C x z); auto.
  destruct Hin as [(A & B) | (A & B)].
  - exact (proj1 (forallb_forall _ _) (H1 F A) C B).
  - exact (proj1 (forallb_forall _ _) (H2 C A) F B).
Qed.

(* THE LEVEL FACT: in WMotR, a point under an object floor and a ceiling, or
   under an object ceiling and a floor, never has a ceiling-to-floor gap in
   [-1, 151] *)
Theorem wmotr_squish_gap : forall F C x z hf hc,
    ((In F dyn_floors /\ In C (st_ceils ++ dyn_ceils))
     \/ (In C dyn_ceils /\ In F (st_floors ++ dyn_floors))) ->
    in_slab F x z hf -> in_slab C x z hc ->
    hc - hf < -1 \/ 151 < hc - hf.
Proof. exact (squish_generic _ _ _ _ squish_checks). Qed.
