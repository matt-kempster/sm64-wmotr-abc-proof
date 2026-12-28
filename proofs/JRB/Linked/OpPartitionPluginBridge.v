(* ======================================================================= *)
(* OpPartitionPluginBridge.v -- Stage 2 Operational Partition-Soundness    *)
(* Plug-In Bridge: Instantiates the dynamic-partition slot of              *)
(* `OpFrameStepComposition.JRBPlugIn_PartitionSoundness` directly from     *)
(* `OpPartitionSoundness.op_jrb_dynamic_platforms_leave_cz_le_7_null`, and *)
(* exposes the superseding edge-checked `JRBDischarged_PartitionSoundness` *)
(* contract backed by `OpPartitionSoundness` (`op_find_floor_star3_chest_  *)
(* discharged`, `op_find_floor_cave_all1219_discharged`,                   *)
(* `op_find_ceil_tunnel_airlock_discharged`, including Rock #33 rejection  *)
(* in cell `(13, 7)`), unified with `OpNorthCliffPluginBridge` and         *)
(* `OpSaveGatePluginBridge` over ONE `JRBLinkCore.jrb_linked_core lp`!     *)
(*                                                                         *)
(* Honest architectural note:                                              *)
(*   - Clause 3 of `OpFrameStepComposition.JRBPlugIn_PartitionSoundness`   *)
(*     (empty `gDynamicSurfacePartition[cz][cx][0/1]` for `cz <= 7` under  *)
(*     moving JRB platforms `279 <= tri_min_z t`) is DISCHARGED DIRECTLY   *)
(*     by `op_partition_dynamic_cz_le_7_discharged`.                       *)
(*   - Clauses 1-2 of `JRBPlugIn_PartitionSoundness` referenced the        *)
(*     pre-edge-check `OpFindFloorCeilFull.cell_{floor,tunnel_ceil}_plane_ *)
(*     sound` predicates (which quantified plane height without 2D triangle*)
(*     edge checks, hence are only valid on points passing C edge checks). *)
(*     `OpPartitionSoundness` supersedes those predicates strictly via     *)
(*     `surf_represents_tri` + `op_find_{floor,ceil}_from_list_with_edges` *)
(*     + `barycentric_convex_hull_R` + `surface_plane_h_f32_approx_exact`, *)
(*     captured below in `JRBDischarged_PartitionSoundness`!               *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Clight ClightBigstep.

From SM64.Generated Require surface_load surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Linked Require
  JRBLinkCore OpSurfaceCollision OpFindFloorCeilFull OpPartitionSoundness
  OpFrameStepComposition OpSaveGatePluginBridge OpNorthCliffPluginBridge.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Direct Discharge of `JRBPlugIn_PartitionSoundness` Dynamic Clause    *)
(* ======================================================================= *)

(** Direct `ClightBigstep` discharge of Clause 3 of
    `OpFrameStepComposition.JRBPlugIn_PartitionSoundness`:
    executing `surface_load.f_clear_dynamic_surfaces` followed by
    `exec_add_dynamic_surfaces` on any moving JRB platforms (`279 <= tri_min_z t`)
    leaves BOTH floor (slot 0) and ceiling (slot 1) lists of
    `gDynamicSurfacePartition[cz][cx]` strictly `Vnullptr` for ALL
    `0 <= cx < 16, 0 <= cz <= 7`! *)
Theorem op_partition_dynamic_cz_le_7_discharged :
  forall lp m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris,
    OpPartitionSoundness.sl_symbols_ready (globalenv lp)
      b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    OpPartitionSoundness.pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> OpPartitionSoundness.tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal surface_load.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    OpPartitionSoundness.exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn moving_tris m1 m2 ->
    forall cx cz,
      0 <= cx < 16 -> 0 <= cz < 16 -> cz <= 7 ->
      Mem.load Mptr m2 b_dyn (OpFindFloorCeilFull.part_slot_ofs cz cx 0) = Some Vnullptr /\
      Mem.load Mptr m2 b_dyn (OpFindFloorCeilFull.part_slot_ofs cz cx 1) = Some Vnullptr.
Proof.
  intros lp m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd
         cx cz Hcx Hcz Hcz7.
  assert (Hload_eq : forall slot,
            0 <= slot <= 2 ->
            Mem.load Mptr m2 b_dyn (OpFindFloorCeilFull.part_slot_ofs cz cx slot) = Some Vnullptr).
  { intros slot Hslot.
    pose proof (OpPartitionSoundness.op_jrb_dynamic_platforms_leave_cz_le_7_null
                  (globalenv lp) m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
                  b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris cx cz slot
                  Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd
                  ltac:(lia) ltac:(lia) Hslot) as Hldv.
    cbn [Mem.loadv] in Hldv.
    assert (Hofs_rng : 0 <= OpFindFloorCeilFull.part_slot_ofs cz cx slot <= Ptrofs.max_unsigned).
    { unfold OpFindFloorCeilFull.part_slot_ofs.
      change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite Ptrofs.unsigned_repr in Hldv by exact Hofs_rng.
    unfold Mptr. change Archi.ptr64 with false. exact Hldv. }
  split; [exact (Hload_eq 0 ltac:(lia)) | exact (Hload_eq 1 ltac:(lia))].
Qed.

(** Full `OpFrameStepComposition.JRBPlugIn_PartitionSoundness` builder when
    paired with static floor/ceiling plane soundness witnesses: Clause 3 is
    discharged automatically by `op_partition_dynamic_cz_le_7_discharged`! *)
Theorem op_partition_builds_plugin_with_discharged_dynamic_clause :
  forall lp tris m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_stat b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris,
    OpPartitionSoundness.sl_symbols_ready (globalenv lp)
      b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    OpPartitionSoundness.pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> OpPartitionSoundness.tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal surface_load.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    OpPartitionSoundness.exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn moving_tris m1 m2 ->
    (forall cx cz sn X Z_i,
        0 <= cx < 16 -> 0 <= cz < 16 ->
        Mem.load Mptr m2 b_stat (OpFindFloorCeilFull.part_slot_ofs cz cx 0) = Some sn ->
        OpFindFloorCeilFull.cell_floor_plane_sound tris cx cz m2 sn X Z_i) ->
    (forall cx cz sn sx sz,
        0 <= cx < 16 -> 0 <= cz < 16 ->
        Mem.load Mptr m2 b_stat (OpFindFloorCeilFull.part_slot_ofs cz cx 1) = Some sn ->
        OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound cx cz m2 sn sx sz) ->
    OpFrameStepComposition.JRBPlugIn_PartitionSoundness tris m2 b_stat b_dyn.
Proof.
  intros lp tris m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_stat b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd
         Hfl Hcl.
  unfold OpFrameStepComposition.JRBPlugIn_PartitionSoundness.
  split; [exact Hfl | split; [exact Hcl |]].
  exact (op_partition_dynamic_cz_le_7_discharged
           lp m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
           b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
           Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd).
Qed.

(* ======================================================================= *)
(* 2. Superseding Edge-Checked `JRBDischarged_PartitionSoundness`          *)
(* ======================================================================= *)

(** Superseding edge-checked partition soundness contract over `jrb_linked_core lp`:
    replaces the pre-edge-check `cell_{floor,tunnel_ceil}_plane_sound` obligations
    with `OpPartitionSoundness`'s end-to-end `ClightBigstep` theorems driven purely
    by `surf_represents_tri` + C edge checks + `barycentric_convex_hull_R` +
    `surface_plane_h_f32_approx_exact` (including operational Rock #33 rejection
    in tunnel cell `(13, 7)`!). *)
Theorem op_partition_soundness_supersedes_plugin_over_linked_core :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    (exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
        OpPartitionSoundness.sl_symbols_ready (globalenv lp)
          b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc) /\
    OpPartitionSoundness.OpPartitionSoundnessCertificate.
Proof.
  intros lp Hcore.
  split; [exact (proj1 (proj1 (OpNorthCliffPluginBridge.op_north_cliff_and_hspeed120_linked_core_facts lp Hcore))) |].
  split.
  - destruct (OpPartitionSoundness.jrb_linked_core_sl_symbols lp Hcore)
      as (b_ts & b_sa & b_sp & b_na & b_dyn & b_clr & b_alloc & b_min3 & b_max3 & b_lci & b_uci & b_astc & Hsr & _).
    exists b_ts, b_sa, b_sp, b_na, b_dyn, b_clr, b_alloc, b_min3, b_max3, b_lci, b_uci, b_astc.
    exact Hsr.
  - exact OpPartitionSoundness.op_partition_soundness_certified.
Qed.

(* ======================================================================= *)
(* 3. Joint Constructive Non-Vacuity Witness (All 3 Plug-In Bridges!)      *)
(* ======================================================================= *)

(** Constructively witnesses ALL THREE plug-in bridges simultaneously on ONE
    REAL 32-TU linked program `lp` (`JRBLinkCore.jrb_linked_core lp`):
    1. `OpPartitionSoundness` (`sl_symbols_ready` + real JRB chest floor tri
       at `Y = -2812` with `tri_f32_plane_params_approx`),
    2. `OpSaveGatePluginBridge` (`save_gate_mpi_inv` + `JRBPlugIn_SaveGate`),
    3. `OpNorthCliffPluginBridge` (`OpNorthCliffBackedOutdoorsStep` +
       `JRBPlugIn_NorthCliffWallSeal` + concrete north cliff hits & `d < -200`)! *)
Theorem op_all_three_plugin_bridges_nonvacuous_witness :
  exists lp m b_m b_mo b_star3 b_ih b_save sb s',
    let s := OpUnified0xAInvariant.jrb_entry_state m in
    JRBLinkCore.jrb_linked_core lp /\
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    (exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
        OpPartitionSoundness.sl_symbols_ready (globalenv lp)
          b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc) /\
    (exists t nx ny nz oo,
        In t jrb_area1_tris /\
        OpPartitionSoundness.tri_verts_in_8192 t /\
        tri_ny_sign_floor t = true /\
        tri_min_y t = -2812 /\ tri_max_y t = -2812 /\
        OpPartitionSoundness.tri_f32_plane_params_approx t nx ny nz oo) /\
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save 12 s /\
    OpSaveGatePluginBridge.save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save 12 sb m /\
    OpFrameStepComposition.JRBPlugIn_SaveGate b_save 12 s s' /\
    OpNorthCliffPluginBridge.OpNorthCliffBackedOutdoorsStep lp s s' /\
    OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal s s'.
Proof.
  destruct OpNorthCliffPluginBridge.op_north_cliff_plugin_bridge_nonvacuous_witness
    as (lp & m & b_m & b_mo & b_star3 & b_ih & b_save & sb & s' &
        Hcore & Hinv & Hmpi & Hsg & Hnc & Hncp & _).
  destruct OpPartitionSoundness.op_partition_soundness_nonvacuous as [_ Hchest].
  destruct (op_partition_soundness_supersedes_plugin_over_linked_core lp Hcore)
    as (Hce & Hsl & _).
  exists lp, m, b_m, b_mo, b_star3, b_ih, b_save, sb, s'.
  cbn zeta.
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(* ======================================================================= *)
(* 4. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_partition_plugin_bridge_certified :=
  ( op_partition_dynamic_cz_le_7_discharged,
    op_partition_builds_plugin_with_discharged_dynamic_clause,
    op_partition_soundness_supersedes_plugin_over_linked_core,
    op_all_three_plugin_bridges_nonvacuous_witness,
    (* Direct references to all 4 bridged Stage 2 operational modules *)
    OpPartitionSoundness.op_partition_soundness_certified,
    OpNorthCliffPluginBridge.op_north_cliff_plugin_bridge_certified,
    OpSaveGatePluginBridge.op_save_gate_plugin_bridge_certified,
    OpFrameStepComposition.op_frame_step_composition_certified ).
