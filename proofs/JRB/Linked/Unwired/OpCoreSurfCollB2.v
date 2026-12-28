(* OpCoreSurfCollB2.v -- 70-TU JRB Area 1 `SC.f_find_floor` Instantiations:
   1. Zone C2 Chest-Platform `#344/#345/#349` exclusion & `h <= -2966.0f` cap
      whenever `sy <= -2891` (from `+78u` gate `floor_height_ok_excludes_neg2812`).
   2. Star-3 / Treasure Chest cells (`5 <= cx <= 7, 5 <= cz <= 6`): `h <= -2812.0f`.
   3. Cave Interior cells (`is_cave_interior_cell`): static `h <= -2761.0f`.
   Zero restatements, 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List Lia Lra. Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBDynamicMesh OpSurfaceCollision
  OpRegionPartition OpFindFloorCeilFull OpCoreSurfCollA OpCoreSurfCollB.
Local Open Scope Z_scope.
Local Opaque surface_collision.prog prog_comp_env jrb_linked_full_70.
Module SC := surface_collision.
Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. Fast `vm_compute` Certificates over JRB Area 1 Static Geometry (535 tris) *)
Definition is_zone_c2_floor_cell (cx cz : Z) : bool :=
  ((0 <=? cx) && (cx <=? 11) && (0 <=? cz) && (cz <=? 6)) ||
  ((0 <=? cx) && (cx <=? 9) && (cz =? 7)).

Definition tri_zone_c2_ok (t : tri) : bool :=
  (-16777216 <=? tri_max_y t) && (tri_max_y t <=? 15000) &&
  (((tri_max_y t <=? -2966) &&
    negb (t_idx t =? 344) && negb (t_idx t =? 345) && negb (t_idx t =? 349)) ||
   (-2812 <=? tri_min_y t)).

Definition check_zone_c2_floor_gap (tris : list tri) : bool :=
  forallb (fun t =>
    if tri_ny_sign_floor t then
      if tri_zone_c2_ok t then true
      else forallb (fun cz => forallb (fun cx =>
             negb (is_zone_c2_floor_cell cx cz && tri_in_cell cx cz t)) all_16) all_16
    else true) tris.

Lemma check_zone_c2_floor_gap_area1 : check_zone_c2_floor_gap jrb_area1_tris = true.
Proof. vm_compute; reflexivity. Qed.

Lemma jrb_area1_type_safe : forall t, In t jrb_area1_tris -> 0 <= t_type t <= 100 /\ t_type t <> 18.
Proof.
  assert (Hchk : forallb (fun t => (0 <=? t_type t) && (t_type t <=? 100) && negb (t_type t =? 18)) jrb_area1_tris = true) by (vm_compute; reflexivity).
  intros t Hin; pose proof (proj1 (forallb_forall _ _) Hchk t Hin) as H.
  apply Bool.andb_true_iff in H as [Hr Hne]; apply Bool.andb_true_iff in Hr as [Hlo Hhi].
  apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; apply Bool.negb_true_iff, Z.eqb_neq in Hne; lia.
Qed.

Lemma zone_c2_area1_floor_dichotomy : forall cx cz t,
  0 <= cx <= 15 -> 0 <= cz <= 15 ->
  is_zone_c2_floor_cell cx cz = true ->
  In t jrb_area1_tris -> tri_ny_sign_floor t = true -> tri_in_cell cx cz t = true ->
  -16777216 <= tri_max_y t <= 15000 /\
  ((tri_max_y t <= -2966 /\ t_idx t <> 344 /\ t_idx t <> 345 /\ t_idx t <> 349) \/
   -2812 <= tri_min_y t).
Proof.
  intros cx cz t Hcx Hcz Hc Hin Hfl Htic.
  pose proof check_zone_c2_floor_gap_area1 as Hchk; unfold check_zone_c2_floor_gap in Hchk.
  rewrite forallb_forall in Hchk; specialize (Hchk t Hin); rewrite Hfl in Hchk.
  destruct (tri_zone_c2_ok t) eqn:Hok.
  - unfold tri_zone_c2_ok in Hok.
    apply Bool.andb_true_iff in Hok as [Hrng Hdisj]; apply Bool.andb_true_iff in Hrng as [Hlo Hhi].
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; split; [lia |].
    apply Bool.orb_true_iff in Hdisj as [Hlow | Hhigh].
    + apply Bool.andb_true_iff in Hlow as [Hlow H349]; apply Bool.andb_true_iff in Hlow as [Hlow H345]; apply Bool.andb_true_iff in Hlow as [Hle H344].
      apply Z.leb_le in Hle; apply Bool.negb_true_iff, Z.eqb_neq in H344, H345, H349; left; lia.
    + apply Z.leb_le in Hhigh; right; exact Hhigh.
  - rewrite forallb_forall in Hchk; specialize (Hchk cz (all_16_complete cz Hcz)).
    rewrite forallb_forall in Hchk; specialize (Hchk cx (all_16_complete cx Hcx)).
    rewrite Hc, Htic in Hchk; discriminate Hchk.
Qed.

(* 2. Cell-Floor Representation with Lower+Upper Plane Bounds & Type Soundness *)
Definition cell_floor_plane_bounds
    (tris : list tri) (cx cz : Z) (m : mem) (sn : val) (X Z : int) : Prop :=
  forall s, on_list m sn s ->
    exists t,
      In t tris /\ tri_ny_sign_floor t = true /\ tri_in_cell cx cz t = true /\
      -16777216 <= tri_max_y t <= 16777216 /\ surf_from_tri m s t /\
      (forall bs os, s = Vptr bs os -> Mem.loadv Mint16signed m (Vptr bs os) = Some (Vint (Int.repr (t_type t)))) /\
      (forall bs os nx ny nz oo,
         s = Vptr bs os ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
         Float32.cmp Ceq ny Float32.zero = false ->
         let h := surface_plane_h_f32 X Z nx ny nz oo in
         f32_fin h /\
         (IZR (tri_min_y t) <= f32_R h <= IZR (tri_max_y t))%R /\
         Float32.cmp Cle h (f32_z (tri_max_y t)) = true).

Lemma area1_bounds_no_intangible : forall cx cz m sn X Z,
  cell_floor_plane_bounds jrb_area1_tris cx cz m sn X Z -> no_intangible_on_list m sn.
Proof.
  intros cx cz m sn X Z Hb bs os ty Hon Hty.
  destruct (Hb _ Hon) as (t & Hin & _ & _ & _ & _ & Htype & _).
  rewrite (Htype bs os eq_refl) in Hty; inv Hty.
  pose proof (jrb_area1_type_safe t Hin) as [Hrng Hne].
  unfold Int.eq; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  destruct (zeq (t_type t) 18); [contradiction | reflexivity].
Qed.

(* 3. 70-TU Zone C2 `find_floor` Ban on Chest Platform `#344/#345/#349` *)
Theorem op_core70_find_floor_zone_c2_no_chest :
  forall lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z yPos = Some sy -> f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -32768 <= sy <= -2891 -> -8191 <= sz <= 8191 ->
    is_zone_c2_floor_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pf <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
    cell_floor_plane_bounds jrb_area1_tris (point_cell_index sx) (point_cell_index sz) m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    (exists s_ret h, vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pf o_pf) = Some s_ret /\
      Float32.cmp Cle h (f32_z (-2966)) = true /\
      (s_ret = Vnullptr /\ h = f32_z (-11000) \/
       exists t, In t jrb_area1_tris /\ surf_from_tri m s_ret t /\
         t_idx t <> 344 /\ t_idx t <> 345 /\ t_idx t <> 349 /\ tri_max_y t <= -2966)) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres
         H70 Hgv Hvb Hsx Hsy Hsz Hinx Hsy_hi Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s Hne_nc
         Hld_d Hld_s Hval_s Hdisj_s Hbounds Hfun.
  destruct (point_cell_index_in_bounds sx ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx].
  destruct (point_cell_index_in_bounds sz ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz].
  unfold NUM_CELLS_INDEX in Hcx, Hcz.
  set (P_s := fun (m0 : mem) (s : val) (h : float32) =>
    exists t, In t jrb_area1_tris /\ surf_from_tri m0 s t /\ f32_fin h /\
      (IZR (tri_min_y t) <= f32_R h <= IZR (tri_max_y t))%R /\
      Float32.cmp Cle h (f32_z (tri_max_y t)) = true /\
      -16777216 <= tri_max_y t <= 15000 /\
      ((tri_max_y t <= -2966 /\ t_idx t <> 344 /\ t_idx t <> 345 /\ t_idx t <> 349) \/ -2812 <= tri_min_y t)).
  assert (HP_s : forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false -> P_s m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq L1 L2 L3 L4 Hny0.
    destruct (Hbounds s Hon) as (t & Hin & Hfl & Htic & _ & Hsft & _ & Hpl).
    destruct (Hpl bs os nx ny nz oo Heq L1 L2 L3 L4 Hny0) as (Hfin & [Hlo Hhi] & Hle).
    destruct (zone_c2_area1_floor_dichotomy _ _ t Hcx Hcz Hcell Hin Hfl Htic) as [[Hmy1 Hmy2] Hdich].
    exists t; repeat split; assumption. }
  destruct (op_core70_find_floor lp P_s (fun _ _ _ => False) m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              H70 Hgv Hvb Hsx Hsy Hsz Hinx ltac:(lia) Hinz Hsym_d Hsym_s Hne_d Hne_s Hne_nc Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s (area1_bounds_no_intangible _ _ _ _ _ _ Hbounds)
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon)) HP_s Hfun) as (Htr & (s_ret & h & Hv & Hpf & Hcases) & Hu).
  split; [exact Htr | split; [| exact Hu]]; exists s_ret, h; split; [exact Hv | split; [exact Hpf |]].
  destruct Hcases as [[Hs0 Hh0] | [(_ & (t & Hin & Hsft & Hfin & [Hlo Hhi] & Hle & Hmy & Hdich) & Hok) | (_ & [] & _)]].
  - subst; split; [vm_compute; reflexivity | left; split; reflexivity].
  - destruct Hdich as [(Hmax & H344 & H345 & H349) | Hmin_hi].
    + split; [eapply f32_cmp_le_trans_z; [exact Hle | lia | lia | exact Hmax] | right; exists t; repeat split; assumption].
    + exfalso; eapply floor_height_ok_excludes_neg2812; [exact Hsy_hi | exact Hfin | | exact Hok].
      split; [eapply Rle_trans; [apply IZR_le; exact Hmin_hi | exact Hlo] | eapply Rle_trans; [exact Hhi | apply IZR_le; lia]].
Qed.

(* 4. 70-TU Star-3 / Chest Cells (`h <= -2812.0f`) & Cave Interior (`h <= -2761.0f`) *)
Theorem op_core70_find_floor_star3_chest_le_neg2812 :
  forall lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z yPos = Some sy -> f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -32768 <= sy <= 32767 -> -8191 <= sz <= 8191 ->
    is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pf <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat -> no_intangible_on_list m sn_stat ->
    cell_floor_plane_sound jrb_all_1219_tris (point_cell_index sx) (point_cell_index sz) m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\ exists s_ret h, vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pf o_pf) = Some s_ret /\
      Float32.cmp Cle h (f32_z (-2812)) = true.
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres
         H70 Hgv Hvb Hsx Hsy Hsz Hinx Hiny Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s Hne_nc
         Hld_d Hld_s Hval_s Hdisj_s Hnoint Hsound Hfun.
  set (P_b := fun (_ : mem) (_ : val) (h : float32) => Float32.cmp Cle h (f32_z (-2812)) = true).
  assert (HP_s : forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false -> P_b m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq L1 L2 L3 L4 Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hrng & _ & Hpl).
    pose proof (star3_chest_cells_all1219_floors_le_neg2812 _ _ t Hcell Hin Hfl Htic) as Hle; unfold P_b, chest_floor_y in *.
    eapply f32_cmp_le_trans_z; [exact (Hpl _ _ _ _ _ _ Heq L1 L2 L3 L4 Hny0) | exact Hrng | lia | exact Hle]. }
  destruct (op_core70_find_floor lp P_b (fun _ _ _ => False) m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              H70 Hgv Hvb Hsx Hsy Hsz Hinx Hiny Hinz Hsym_d Hsym_s Hne_d Hne_s Hne_nc Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s Hnoint
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon)) HP_s Hfun) as (Htr & (s_ret & h & Hv & Hpf & Hcases) & _).
  split; [exact Htr | exists s_ret, h; split; [exact Hv | split; [exact Hpf |]]].
  destruct Hcases as [[_ ->] | [(_ & Hpb & _) | (_ & [] & _)]]; [vm_compute; reflexivity | exact Hpb].
Qed.

Theorem op_core70_find_floor_cave_static_le_neg2761 :
  forall lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z yPos = Some sy -> f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -32768 <= sy <= 32767 -> -8191 <= sz <= 8191 ->
    is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pf <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat -> no_intangible_on_list m sn_stat ->
    cell_floor_plane_sound jrb_area1_tris (point_cell_index sx) (point_cell_index sz) m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\ exists s_ret h, vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pf o_pf) = Some s_ret /\
      Float32.cmp Cle h (f32_z (-2761)) = true.
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat sn_stat tr m' vres
         H70 Hgv Hvb Hsx Hsy Hsz Hinx Hiny Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s Hne_nc
         Hld_d Hld_s Hval_s Hdisj_s Hnoint Hsound Hfun.
  set (P_b := fun (_ : mem) (_ : val) (h : float32) => Float32.cmp Cle h (f32_z (-2761)) = true).
  assert (HP_s : forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false -> P_b m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq L1 L2 L3 L4 Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hrng & _ & Hpl).
    pose proof (cave_interior_static_floors_le_neg2761 _ _ t Hcell Hin Hfl Htic) as Hle; unfold P_b in *.
    eapply f32_cmp_le_trans_z; [exact (Hpl _ _ _ _ _ _ Heq L1 L2 L3 L4 Hny0) | exact Hrng | lia | exact Hle]. }
  destruct (op_core70_find_floor lp P_b (fun _ _ _ => False) m xPos yPos zPos b_pf o_pf sx sy sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              H70 Hgv Hvb Hsx Hsy Hsz Hinx Hiny Hinz Hsym_d Hsym_s Hne_d Hne_s Hne_nc Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s Hnoint
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon)) HP_s Hfun) as (Htr & (s_ret & h & Hv & Hpf & Hcases) & _).
  split; [exact Htr | exists s_ret, h; split; [exact Hv | split; [exact Hpf |]]].
  destruct Hcases as [[_ ->] | [(_ & Hpb & _) | (_ & [] & _)]]; [vm_compute; reflexivity | exact Hpb].
Qed.
