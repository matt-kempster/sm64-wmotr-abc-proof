(* ======================================================================= *)
(*  OpClightTunnelSeal.v                                                   *)
(*                                                                         *)
(*  Direct `ClightBigstep` Derivation of `TunnelAirlock` Submergence       *)
(*  (`MAS.f_perform_water_full_step`) over `JRBLinkCore.jrb_linked_core`:  *)
(*  - `op_find_ceil_tunnel_airlock_framed`                                 *)
(*  - `op_clight_water_full_step_tunnel_sealed`: walks ALL 5 exit paths    *)
(*    of `MAS.f_perform_water_full_step`, deriving `f32_R py' < -3712`.    *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 circular assumptions, 0 warnings.     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision
  mario_actions_submerged.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform OpSurfaceCollision
  OpRegionPartition OpFindFloorCeilFull OpClightStepHelpers
  OpClightStepLoops OpClightWriteSets.

Local Open Scope Z_scope.

Module MS  := SM64.Generated.mario_step.
Module M   := SM64.Generated.mario.
Module MU  := SM64.Generated.math_util.
Module SC  := SM64.Generated.surface_collision.
Module MAS := SM64.Generated.mario_actions_submerged.
Module CSH := OpClightStepHelpers.
Module CWS := OpClightWriteSets.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 2. Framed Tunnel-Airlock Ceiling Bound & `MAS.f_perform_water_full_step`*)
(* ======================================================================= *)

Local Lemma mas_ident_eq :
  MAS._m = MS._m /\
  MAS._MarioState = MS._MarioState /\
  MAS._pos = MS._pos /\
  MAS._floor = MS._floor /\
  MAS._floorHeight = MS._floorHeight /\
  MAS._resolve_and_return_wall_collisions = M._resolve_and_return_wall_collisions /\
  MAS._find_floor = SC._find_floor /\
  MAS._vec3f_find_ceil = M._vec3f_find_ceil /\
  MAS._vec3f_copy = MU._vec3f_copy /\
  MAS._vec3f_set = MU._vec3f_set.
Proof. vm_compute; repeat split; reflexivity. Qed.

Local Transparent Float32.sub Float32.cmp Float32.compare.

Local Lemma f32_cmp_clt_false_cge_true :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    Float32.cmp Clt a b = false ->
    Float32.cmp Cge a b = true.
Proof.
  intros a b Ha Hb Hlt; unfold Float32.cmp, Float32.compare in *.
  rewrite (Binary.Bcompare_correct 24 128 a b Ha Hb) in *.
  destruct (Raux.Rcompare_spec (f32_R a) (f32_R b)); cbn in *; congruence.
Qed.

Local Lemma f32_sub_finite_in_bounds :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    (-100000 <= f32_R a <= 100000)%R -> (-100000 <= f32_R b <= 100000)%R ->
    f32_fin (Float32.sub a b).
Proof.
  intros a b Ha Hb Hba Hbb.
  change (Float32.sub a b) with (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b).
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b Ha Hb) as Hbm.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a - f32_R b)%R) in Hbm.
  assert (Hfmt : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) 262144%R).
  { apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 1 18);
      [unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; assert (H18 : Raux.bpow Zaux.radix2 18 = 262144%R) by (vm_compute; field); rewrite H18; lra | simpl; lia | simpl; lia]. }
  assert (Hfmt_n : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-262144)%R)
    by (apply Generic_fmt.generic_format_opp; exact Hfmt).
  assert (Hle : (r <= 262144)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 262144%R Hfmt).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hge : (-262144 <= r)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-262144)%R Hfmt_n).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hbd : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply Rle_lt_trans with 262144%R; [apply Rabs_le; lra |].
    apply Rlt_trans with (Raux.bpow Zaux.radix2 20);
      [assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576%R) by (vm_compute; field); lra | apply Raux.bpow_lt; lia]. }
  rewrite (Raux.Rlt_bool_true _ _ Hbd) in Hbm; destruct Hbm as [_ [Hfin _]]; exact Hfin.
Qed.

Local Opaque Float32.sub Float32.cmp Float32.compare.

(** Framed tunnel-airlock `SC.f_find_ceil` theorem: returns BOTH the exact
    tunnel ceiling bound (`h = 20000 \/ f32_R h - 160 < -3712`) AND exact
    `Mem.unchanged_on` framing from `OpFindFloorCeilFull.op_find_ceil_inbounds_general`. *)
Theorem op_find_ceil_tunnel_airlock_framed :
  forall lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    OpFindFloorCeilFull.globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pc ->
    OpSurfaceCollision.f32_to_s16_Z xPos = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z zPos = Some sz ->
    4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pc <> b_dyn -> b_pc <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 1))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 1))) = Some sn_stat ->
    OpFindFloorCeilFull.list_valid_in m sn_stat ->
    OpFindFloorCeilFull.list_disjoint_from b_pc m sn_stat ->
    OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) m sn_stat sx sz ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\
      (h = OpSurfaceCollision.f32_z 20000 \/
       (f32_fin h /\ (f32_R h - 160 < -3712)%R /\ (-3712 < -3116)%R))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hrx Hrz Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  destruct (OpRegionPartition.tunnel_airlock_maps_to_cells_12_7_and_13_7 sx sz Hrx Hrz) as [Hcx123 Hcz7].
  assert (Hcell : OpRegionPartition.is_tunnel_airlock_cell (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) = true)
    by (unfold OpRegionPartition.is_tunnel_airlock_cell; rewrite Hcz7; destruct Hcx123 as [-> | ->]; reflexivity).
  set (P_seal := fun (_ : mem) (_ : val) (h : float32) =>
    f32_fin h /\ (f32_R h - 160 < -3712)%R /\ (-3712 < -3116)%R).
  assert (HP_s : forall s bs os nx ny nz oo,
    OpSurfaceCollision.on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false ->
    P_seal m s (OpSurfaceCollision.surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hcl & Htic & Hsub & _ & Hpl).
    destruct (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) as (Hfin & Hm_pl & Hl_pl).
    pose proof (OpRegionPartition.tunnel_airlock_subroof_ceils_classified _ _ t Hcell Hin Hcl Htic Hsub) as Hta.
    destruct (OpRegionPartition.tunnel_airlock_ceils_seal_submerged t Hta) as [[Hm Hmb] | [Hl (Hmax & _ & _)]].
    - destruct (Hm_pl Hm) as [Hxb Hle].
      assert (HzR : (-700 <= IZR sz <= -669)%R)
        by (split; [change (-700)%R with (IZR (-700)); apply IZR_le; lia | change (-669)%R with (IZR (-669)); apply IZR_le; lia]).
      pose proof (Hmb (IZR sx) (IZR sz) Hxb HzR) as Hlt; unfold P_seal; split; [exact Hfin | lra].
    - pose proof (Hl_pl Hl) as Hle.
      assert (HmaxR : (IZR (tri_max_y t) - 160 <= -4050)%R)
        by (assert (H1 : (IZR (tri_max_y t - 160) <= IZR (-4050))%R) by (apply IZR_le; exact Hmax); rewrite minus_IZR in H1; exact H1).
      unfold P_seal; split; [exact Hfin | lra]. }
  destruct (OpFindFloorCeilFull.op_find_ceil_inbounds_general lp P_seal (fun _ _ _ => False)
              m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz ltac:(lia) ltac:(lia) Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s
              (OpFindFloorCeilFull.lvi_nil _) (OpFindFloorCeilFull.ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (OpSurfaceCollision.not_on_list_null _ _ Hon))
              HP_s Hfun) as (Htr & (h & Hv & Hcases) & Hu).
  split; [exact Htr | split; [exists h; split; [exact Hv |] | exact Hu]].
  destruct Hcases as [-> | [(s_ & _ & Hps) | (s_ & _ & [])]]; [left; reflexivity | right; exact Hps].
Qed.

Local Ltac ts_resolve_call id Hsym Hfd :=
  match goal with
  | Hf : eval_expr _ _ _ _ (Evar id _) _ |- _ =>
      inv Hf;
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar id _) _ _ _ |- _ =>
        inv Hlv;
        [ repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gempty in *; discriminate
        | match goal with Hgs : Genv.find_symbol _ id = Some _ |- _ => rewrite Hsym in Hgs; inv Hgs end ]
      end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        cbn [typeof] in Hd; inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end) end
  end;
  match goal with Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
    first [rewrite Hfd in Hff | rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd in Hff]; inv Hff end;
  match goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.

Local Lemma ts_eval_m_field_assign_preserves_pos1 :
  forall ge e le m bm fld ty ofs v tA le' m' outA (py : float32),
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MAS._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset OpMarioStep.ms_ce fld OpMarioStep.mario_state_members = OK (ofs, Full) ->
    (ofs = 104 \/ ofs = 112) ->
    (ty = tfloat \/ ty = tptr (Tstruct MAS._Surface noattr)) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr)))
                               (Tstruct MAS._MarioState noattr)) fld ty) v)
      tA le' m' outA ->
    tA = E0 /\ le' = le /\ outA = Out_normal /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle py).
Proof.
  intros ge e le m bm fld ty ofs v tA le' m' outA py [Hms _] Hlem Hof Hrng Hty Hpy Has.
  destruct mas_ident_eq as (_ & Hms_id & _).
  inv Has.
  repeat split.
  rewrite Hms_id in *.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    eapply (OpMarioStep.eval_lvalue_field_from_temp _ _ _ _ MS._MarioState OpMarioStep.mario_state_members MAS._m bm fld ty ofs) in Hlv;
      [destruct Hlv as (-> & Ho & ->) | exact Hms | exact Hlem | exact Hof | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia] end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; destruct Hty as [-> | ->]; inv Hal;
    try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
    lazymatch goal with Hm : access_mode _ = By_value _ |- _ => cbn [access_mode] in Hm; inv Hm end;
    lazymatch goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hpy | right; left; cbn [size_chunk Mptr Archi.ptr64]; lia] end end.
Qed.

(** **END-TO-END `ClightBigstep` TUNNEL AIRLOCK SUBMERGENCE THEOREM**
    directly on `MAS.f_perform_water_full_step` over `JRBLinkCore.jrb_linked_core lp`:
    Starting submerged below `-3712` (`f32_R py < -3712`), whenever the post-wall-push
    horizontal query `(nx1, nz1)` lies in the tunnel airlock (`4638 <= sx <= 5662`,
    `-700 <= sz <= -669`) and hits a tunnel roof triangle (`ceilH <> 20000.0f`),
    EVERY exit path of `MAS.f_perform_water_full_step` yields a post-step height
    `py'` satisfying **`f32_R py' < -3712` (`< -3116 = CAVE_WATER_LEVEL - 100`)**! *)
Theorem op_clight_water_full_step_tunnel_sealed :
  forall lp m bm b_np base_np b_dyn b_stat b_nc py t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    OpFindFloorCeilFull.globals_valid (globalenv lp) m ->
    Mem.valid_block m b_np ->
    0 <= base_np <= 1000 ->
    b_np <> bm ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    b_np <> b_dyn -> b_np <> b_stat -> b_np <> b_nc ->
    bm <> b_dyn -> bm <> b_stat ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some bm ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some b_np ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    f32_fin py -> (f32_R py < -3712)%R ->
    (* Execution-scoped tunnel airlock partition state for the actual post-rwr &
       post-find_floor memory `(m_rwr, m_ff)` produced by `perform_water_full_step` *)
    (forall m_a1 b_cl m_a2 b_fl m_rwr t_r v_r m_ff t_f nx1 ny1 nz1 fl_h,
       Mem.alloc m 0 4 = (m_a1, b_cl) ->
       Mem.alloc m_a1 0 4 = (m_a2, b_fl) ->
       eval_funcall function_entry2 (globalenv lp) m_a2 (Internal M.f_resolve_and_return_wall_collisions)
         [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))]
         t_r m_rwr v_r ->
       Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1) ->
       Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1) ->
       Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) ->
       eval_funcall function_entry2 (globalenv lp) m_rwr (Internal SC.f_find_floor)
         [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] t_f m_ff (Vsingle fl_h) ->
       f32_fin ny1 /\ (-100000 <= f32_R ny1 <= 100000)%R /\
       f32_fin fl_h /\ (-100000 <= f32_R fl_h <= 100000)%R /\
       exists sx' sz' sn_stat,
         OpSurfaceCollision.f32_to_s16_Z nx1 = Some sx' /\
         OpSurfaceCollision.f32_to_s16_Z nz1 = Some sz' /\
         4638 <= sx' <= 5662 /\ -700 <= sz' <= -669 /\
         Mem.loadv Mint32 m_ff (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some Vnullptr /\
         Mem.loadv Mint32 m_ff (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some sn_stat /\
         OpFindFloorCeilFull.list_valid_in m_ff sn_stat /\
         (forall b_pc, ~ Mem.valid_block m b_pc -> OpFindFloorCeilFull.list_disjoint_from b_pc m_ff sn_stat) /\
         OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound (OpRegionPartition.point_cell_index sx') (OpRegionPartition.point_cell_index sz') m_ff sn_stat sx' sz' /\
         (forall b_fil m_fc t_c m_c vc,
            Mem.alloc m_ff 0 4 = (m_fc, b_fil) ->
            eval_funcall function_entry2 (globalenv lp) m_fc (Internal SC.f_find_ceil)
              [Vsingle nx1; Vsingle (Float32.add fl_h CSH.CKS_F32_80); Vsingle nz1; Vptr b_cl Ptrofs.zero] t_c m_c vc ->
            vc <> Vsingle (OpSurfaceCollision.f32_z 20000) /\
            (forall hc, vc = Vsingle hc -> (-100000 <= f32_R hc)%R))) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAS.f_perform_water_full_step)
      [Vptr bm Ptrofs.zero; Vptr b_np (Ptrofs.repr base_np)] t m' vres ->
    t = E0 /\
    exists py',
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      f32_fin py' /\ (f32_R py' < -3712)%R /\ (-3712 < -3116)%R.
Proof.
  intros lp m bm b_np base_np b_dyn b_stat b_nc py t m' vres
         Hcore Hgv Hvb_np Hbp Hnp_bm Hsym_d Hsym_s Hsym_nc Hnp_d Hnp_s Hnp_nc Hbm_d Hbm_s Hbm_gl Hnp_gl
         Hpy Hpy_fin Hpy_lt Htunnel Hfc.
  pose proof (OpMarioStep.cenv_has_mario_step_linked lp Hcore) as Hce.
  pose proof (SymbolicLinking.linkorder_resolves_funct lp mario.prog M._resolve_and_return_wall_collisions
                M.f_resolve_and_return_wall_collisions (JRBLinkCore.jrb_core_LO_mario lp Hcore)
                ltac:(vm_compute; reflexivity)) as (b_rwr & Hsym_rwr & Hfd_rwr).
  destruct (JRBLinkCore.jrb_core_resolves_find_floor lp Hcore) as (b_ff & Hsym_ff & Hfd_ff).
  destruct (JRBLinkCore.jrb_core_resolves_vec3f_find_ceil lp Hcore) as (b_vfc & Hsym_vfc & Hfd_vfc).
  pose proof (SymbolicLinking.linkorder_resolves_funct lp math_util.prog MU._vec3f_copy
                MU.f_vec3f_copy (JRBLinkCore.jrb_core_LO_math_util lp Hcore)
                ltac:(vm_compute; reflexivity)) as (b_vc & Hsym_vc & Hfd_vc).
  pose proof (SymbolicLinking.linkorder_resolves_funct lp math_util.prog MU._vec3f_set
                MU.f_vec3f_set (JRBLinkCore.jrb_core_LO_math_util lp Hcore)
                ltac:(vm_compute; reflexivity)) as (b_vs & Hsym_vs & Hfd_vs).
  destruct mas_ident_eq as (Hid_m & Hid_MS & Hid_pos & Hid_fl & Hid_fh & Hid_rwr & Hid_ff & Hid_vfc & Hid_vc & Hid_vs).
  assert (Hvb_bm : Mem.valid_block m bm)
    by (eapply Mem.load_valid_access in Hpy as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 64 ltac:(cbn; lia))).
  assert (Hbm_nc : bm <> b_nc) by (intros ->; destruct (Hbm_gl _ Hsym_nc) as [H1 _]; exact (H1 eq_refl)).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps MAS.f_perform_water_full_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    cbn [fn_vars MAS.f_perform_water_full_step] in Hal;
    inv Hal; match goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2;
      match goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?ma1, ?b1_),
    Ha2 : Mem.alloc ?ma1 _ _ = (?ma2, ?b2_) |- _ =>
    rename b1_ into b_cl; rename b2_ into b_fl; rename Ha1 into Hal_cl; rename Ha2 into Hal_fl; rename ma2 into m_al2 end.
  assert (Hfr_cl : ~ Mem.valid_block m b_cl) by (eapply Mem.fresh_block_alloc; exact Hal_cl).
  assert (Hfr_fl : ~ Mem.valid_block m b_fl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]).
  assert (Hbm_ncl : b_cl <> bm) by (intros ->; exact (Hfr_cl Hvb_bm)).
  assert (Hbm_nfl : b_fl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hnp_ncl : b_np <> b_cl) by (intros ->; exact (Hfr_cl Hvb_np)).
  assert (Hnp_nfl : b_np <> b_fl) by (intros ->; exact (Hfr_fl Hvb_np)).
  assert (Hcl_nfl : b_cl <> b_fl).
  { intros ->; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_new_block; exact Hal_cl]. }
  pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ Hal_cl) as Hu_al1.
  pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ Hal_fl) as Hu_al2.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al1 Hu_al2) as Hu_al.
  assert (Hvb_cl2 : Mem.valid_block m_al2 b_cl)
    by (eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_new_block; exact Hal_cl]).
  assert (Hvb_np2 : Mem.valid_block m_al2 b_np)
    by (eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_np]]).
  assert (Hfree_pres : forall mF v_py,
    Mem.free_list mF (blocks_of_env (globalenv lp) (PTree.set MAS._floor (b_fl, tptr (Tstruct MAS._Surface noattr)) (PTree.set MAS._ceil (b_cl, tptr (Tstruct MAS._Surface noattr)) empty_env))) = Some m' ->
    Mem.load Mfloat32 mF bm 64 = Some (Vsingle v_py) ->
    Mem.load Mfloat32 m' bm 64 = Some (Vsingle v_py)).
  { intros mF v_py Hfr Hld; eapply Mem.load_unchanged_on with (P := fun b _ => b = bm); [| intros; reflexivity | exact Hld].
    eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hfr |].
    intros b lo hi Hin o _ ->; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin.
    destruct Hin as [[id [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq.
    apply PTree.elements_complete in Hin_e.
    destruct (Pos.eq_dec id MAS._floor) as [-> | Hf1]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hbm_nfl eq_refl) |].
    rewrite PTree.gso in Hin_e by exact Hf1.
    destruct (Pos.eq_dec id MAS._ceil) as [-> | Hf2]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hbm_ncl eq_refl) |].
    rewrite PTree.gso in Hin_e by exact Hf2; rewrite PTree.gempty in Hin_e; discriminate Hin_e. }
  cbn [fn_body MAS.f_perform_water_full_step] in *.
  (* 1. wall = resolve_and_return_wall_collisions(nextPos, 10.0f, 110.0f) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MAS._t'1) _ _) (Sset MAS._wall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MAS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  rewrite Hid_rwr in *. ts_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MAS._nextPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | Hcs : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
  match goal with Hfc_w : eval_funcall _ _ _ (Internal M.f_resolve_and_return_wall_collisions) _ _ _ _ |- _ =>
    destruct (CWS.op_rwr_writes_only lp _ b_np (Ptrofs.repr base_np) _ _ b_nc _ _ _ Hcore Hsym_nc Hfc_w) as [-> Hu_rwr] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._wall _) _ _ _ _ |- _ => inv Hs end.
  cbn [set_opttemp] in *.
  (* 2. floorHeight = find_floor(nextPos[0], nextPos[1], nextPos[2], &floor) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'14 _) _) (Sset MAS._floorHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso;
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'14 _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
        match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'15 _) _) _ _ _ _ |- _ =>
          inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
          match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'16 _) _) _ _ _ _ |- _ =>
            inv H3; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
            match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end end end end] end.
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MAS._nextPos b_np base_np 0) in He;
      [replace (base_np + 4 * 0) with base_np in He by lia | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia | lia];
    rename He into Lnp0_1 end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MAS._nextPos b_np base_np 1) in He;
      [replace (base_np + 4 * 1) with (base_np + 4) in He by lia | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia | lia];
    rename He into Lnp1_1 end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MAS._nextPos b_np base_np 2) in He;
      [replace (base_np + 4 * 2) with (base_np + 8) in He by lia | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia | lia];
    rename He into Lnp2_1 end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MAS._t'2) _ _) _ _ _ _ |- _ => inv Hc end.
  rewrite Hid_ff in *; ts_resolve_call SC._find_floor Hsym_ff Hfd_ff.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  repeat match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MAS._floor _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar MAS._floor _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gss in *; match goal with Hq : Some (b_fl, _) = Some (?loc_, _) |- _ =>
                  assert (Hbeq : loc_ = b_fl) by congruence; rewrite Hbeq in *; clear Hbeq Hq end
               | rewrite PTree.gss in *; discriminate] end end.
  cbn [typeof] in *.
  repeat match goal with Hcs : sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
  repeat match goal with Hcs : sem_cast ?vv tfloat tfloat _ = Some _ |- _ =>
    is_var vv; destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
  repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
  lazymatch goal with Hfc_f : eval_funcall _ _ _ (Internal SC.f_find_floor) _ _ _ _ |- _ =>
    destruct (CWS.op_find_floor_writes_only lp _ _ _ _ b_fl Ptrofs.zero _ _ _ Hcore Hfc_f) as [-> Hu_ff] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._floorHeight _) _ _ _ _ |- _ => inv Hs end.
  cbn [set_opttemp] in *.
  match goal with He : eval_expr _ _ _ _ (Etempvar MAS._t'2 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  (* 3. ceilHeight = vec3f_find_ceil(nextPos, floorHeight, &ceil) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MAS._t'3) _ _) (Sset MAS._ceilHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MAS._t'3) _ _) _ _ _ _ |- _ => inv Hc end.
  rewrite Hid_vfc in *; ts_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MAS._nextPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MAS._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MAS._ceil _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar MAS._ceil _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *;
                match goal with Hq : Some (b_cl, _) = Some (?loc_, _) |- _ =>
                  assert (Hbeq : loc_ = b_cl) by congruence; rewrite Hbeq in *; clear Hbeq Hq end
               | rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *; discriminate] end end.
  cbn [typeof] in *.
  match goal with Hcs : sem_cast ?vv tfloat tfloat _ = Some _ |- _ =>
    destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
  repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
  (* Bind intermediate memories and loaded floats cleanly *)
  lazymatch type of Hu_rwr with Mem.unchanged_on _ m_al2 ?mR => rename mR into m_rwr end.
  lazymatch type of Hu_ff with Mem.unchanged_on _ m_rwr ?mF => rename mF into m_ff end.
  lazymatch type of Lnp0_1 with Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle ?x_) => rename x_ into nx1 end.
  lazymatch type of Lnp1_1 with Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ?y_) => rename y_ into ny1 end.
  lazymatch type of Lnp2_1 with Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle ?z_) => rename z_ into nz1 end.
  lazymatch goal with Hfc_v : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_np _; Vsingle ?fh_; Vptr b_cl _] _ ?mV _ |- _ =>
    rename fh_ into fl_h; rename mV into m_vfc; rename Hfc_v into Hfc_vfc end.
  assert (Hvb_np_rwr : Mem.valid_block m_rwr b_np)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | exact Hvb_np2]).
  assert (Hu_m_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_np /\
    (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_ff).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros ? ? [Hv _] _; exact Hv] |].
    eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hu_rwr | intros b _ (Hv & Hne & Hgl) _;
        repeat split; [eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]
                      | exact Hne | intros ->; destruct (Hgl _ Hsym_nc) as [Hg1 _]; exact (Hg1 eq_refl)]].
    - eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b _ (Hv & Hne & Hgl) _;
        split; [eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]]
               | split; [intros ->; exact (Hfr_fl Hv) | exact Hgl]]]. }
  assert (Lnp0_2 : Mem.load Mfloat32 m_ff b_np base_np = Some (Vsingle nx1))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]] | exact Lnp0_1]).
  assert (Lnp1_2 : Mem.load Mfloat32 m_ff b_np (base_np + 4) = Some (Vsingle ny1))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]] | exact Lnp1_1]).
  assert (Lnp2_2 : Mem.load Mfloat32 m_ff b_np (base_np + 8) = Some (Vsingle nz1))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]] | exact Lnp2_1]).
  cbn [sizeof] in Hal_cl, Hal_fl.
  lazymatch goal with
  | Hfc_w : eval_funcall _ _ m_al2 (Internal M.f_resolve_and_return_wall_collisions) [_; Vsingle ?f10; Vsingle ?f110] _ m_rwr _,
    Hfc_f : eval_funcall _ _ m_rwr (Internal SC.f_find_floor) _ _ m_ff _ |- _ =>
    replace f10 with (Float32.of_bits (Int.repr 1092616192)) in Hfc_w by (vm_compute; reflexivity);
    replace f110 with (Float32.of_bits (Int.repr 1121714176)) in Hfc_w by (vm_compute; reflexivity);
    destruct (Htunnel _ b_cl m_al2 b_fl m_rwr _ _ m_ff _ nx1 ny1 nz1 fl_h
                Hal_cl Hal_fl Hfc_w Lnp0_1 Lnp1_1 Lnp2_1 Hfc_f)
      as (Hny_fin & Hny_bd & Hfl_fin & Hfl_bd & sx' & sz' & sn_stat &
          Hsx' & Hsz' & Hrx' & Hrz' & Hld_dyn & Hld_stat & Hval_st & Hdisj_st & Hsnd_st & Hceil_hit) end.
  destruct (CSH.op_vec3f_find_ceil_to_find_ceil lp m_ff b_np base_np fl_h b_cl Ptrofs.zero nx1 nz1 _ m_vfc _
              Hcore Hbp Lnp0_2 Lnp2_2 Hfc_vfc) as (m_al & m_fc & b_fil & Hal_f & Hfr_f & Hfc_c).
  (* Apply op_find_ceil_tunnel_airlock_framed on m_al *)
  assert (Hvb_cl_ff : Mem.valid_block m_ff b_cl).
  { eapply Mem.valid_block_unchanged_on; [exact Hu_ff |].
    eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | exact Hvb_cl2]. }
  assert (Hvb_cl_al : Mem.valid_block m_al b_cl) by (eapply Mem.valid_block_alloc; [exact Hal_f | exact Hvb_cl_ff]).
  assert (Hgv_al : OpFindFloorCeilFull.globals_valid (globalenv lp) m_al).
  { intros id b Hs; eapply Mem.valid_block_alloc; [exact Hal_f |];
      eapply Mem.valid_block_unchanged_on; [exact Hu_ff |];
      eapply Mem.valid_block_unchanged_on; [exact Hu_rwr |];
      eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact (Hgv id b Hs)]]. }
  assert (Hcl_nd : b_cl <> b_dyn) by (intros ->; exact (Hfr_cl (Hgv _ _ Hsym_d))).
  assert (Hcl_ns : b_cl <> b_stat) by (intros ->; exact (Hfr_cl (Hgv _ _ Hsym_s))).
  pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Hal_f) as Hu_al_f.
  assert (Hld_dyn_al : Mem.loadv Mint32 m_al (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some Vnullptr)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact Hld_dyn]).
  assert (Hld_stat_al : Mem.loadv Mint32 m_al (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some sn_stat)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact Hld_stat]).
  assert (Hval_st_al : OpFindFloorCeilFull.list_valid_in m_al sn_stat).
  { clear - Hal_f Hu_al_f Hval_st.
    induction Hval_st; [constructor | econstructor].
    - eapply Mem.valid_block_alloc; [exact Hal_f | exact H].
    - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact H0].
    - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact H1].
    - intros bs os Hs; eapply Mem.valid_block_alloc; [exact Hal_f | exact (H2 bs os Hs)].
    - exact IHHval_st. }
  assert (Hdisj_st_al : OpFindFloorCeilFull.list_disjoint_from b_cl m_al sn_stat).
  { pose proof (Hdisj_st b_cl Hfr_cl) as Hd0.
    clear - Hu_al_f Hd0.
    induction Hd0; [constructor | econstructor; [exact H | | | exact H2 | exact IHHd0]].
    - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact H0].
    - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact H1]. }
  assert (Hsnd_st_al : OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound (OpRegionPartition.point_cell_index sx') (OpRegionPartition.point_cell_index sz') m_al sn_stat sx' sz').
  { intros s Hon.
    assert (Hon_and_vb : OpSurfaceCollision.on_list m_ff sn_stat s /\ (forall bs os, s = Vptr bs os -> Mem.valid_block m_ff bs)).
    { clear - Hal_f Hu_al_f Hon Hval_st.
      induction Hval_st; inv Hon.
      - pose proof H1 as H1'; cbn [Mem.loadv] in H1'; eapply Mem.load_unchanged_on in H1'; [| exact Hu_al_f | intros; exact I].
        cbn [Mem.loadv] in *; rewrite H1' in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
        split; [econstructor; exact H1 | exact H2].
      - pose proof H0 as H0'; cbn [Mem.loadv] in H0'; eapply Mem.load_unchanged_on in H0'; [| exact Hu_al_f | intros; exact I].
        cbn [Mem.loadv] in *; rewrite H0' in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
        destruct (IHHval_st ltac:(eassumption)) as [Ho Hv]; split; [econstructor 2; [exact H0 | exact Ho] | exact Hv]. }
    destruct Hon_and_vb as [Hon0 Hvb_s].
    destruct (Hsnd_st s Hon0) as (tri0 & Ht1 & Ht2 & Ht3 & Ht4 & (bs0 & os0 & Hs0 & Llo0 & Lhi0) & Hpl).
    exists tri0; split; [exact Ht1 | split; [exact Ht2 | split; [exact Ht3 | split; [exact Ht4 | split]]]].
    - exists bs0, os0; repeat split; [exact Hs0 | cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact Llo0] | cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_al_f | intros; exact I | exact Lhi0]].
    - intros bs os nx ny nz oo Heq Lnx Lny Lnz Loo Hny0.
      pose proof (Hvb_s bs os Heq) as Hvb_bs.
      cbn [Mem.loadv] in Lnx, Lny, Lnz, Loo.
      rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Hal_f _ _ _ Hvb_bs) in Lnx;
      rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Hal_f _ _ _ Hvb_bs) in Lny;
      rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Hal_f _ _ _ Hvb_bs) in Lnz;
      rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Hal_f _ _ _ Hvb_bs) in Loo.
      exact (Hpl bs os nx ny nz oo Heq Lnx Lny Lnz Loo Hny0). }
  destruct (op_find_ceil_tunnel_airlock_framed lp m_al _ _ _ b_cl Ptrofs.zero sx' sz' b_dyn b_stat sn_stat _ m_fc _
              Hcore Hgv_al Hvb_cl_al Hsx' Hsz' Hrx' Hrz' Hsym_d Hsym_s Hcl_nd Hcl_ns
              Hld_dyn_al Hld_stat_al Hval_st_al Hdisj_st_al Hsnd_st_al Hfc_c)
    as (-> & (ceilH & -> & Hceil_cases) & Hu_fc).
  destruct (Hceil_hit b_fil m_al E0 m_fc (Vsingle ceilH) Hal_f Hfc_c) as [Hnot20k Hceil_lo_fn].
  destruct Hceil_cases as [H20k | (Hch_fin & Hch_lt & _)]; [subst ceilH; exfalso; exact (Hnot20k eq_refl) |].
  pose proof (Hceil_lo_fn ceilH eq_refl) as Hch_lo.
  (* Propagate bm@64 = py and b_np@(base_np+4) = ny1 through vec3f_find_ceil *)
  pose proof (CSH.cks_free_single_env_unch (fun b _ => b <> b_fil) (globalenv lp) _ _ _ _ _ Hfr_f (fun _ Hne => Hne eq_refl)) as Hu_fr_f.
  assert (Hbm_nfil : bm <> b_fil).
  { intros ->; eapply Mem.fresh_block_alloc; [exact Hal_f |].
    eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_bm]]]]. }
  assert (Hnp_nfil : b_np <> b_fil)
    by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal_f | eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_np_rwr]]).
  assert (Hu_vfc : Mem.unchanged_on (fun b _ => b = bm \/ b = b_np) m_ff m_vfc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al_f | intros; exact I] |].
    eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hu_fc | intros b _ [-> | ->] _; repeat split].
      + eapply Mem.valid_block_alloc; [exact Hal_f | eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_bm]]]]].
      + exact (not_eq_sym Hbm_ncl).
      + intros id Hs; exact (proj1 (Hbm_gl id Hs)).
      + eapply Mem.valid_block_alloc; [exact Hal_f | eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_np_rwr]].
      + exact Hnp_ncl.
      + intros id Hs; exact (proj1 (Hnp_gl id Hs)).
    - eapply Mem.unchanged_on_implies; [exact Hu_fr_f | intros b _ [-> | ->] _; [exact Hbm_nfil | exact Hnp_nfil]]. }
  assert (Hpy_5 : Mem.load Mfloat32 m_vfc bm 64 = Some (Vsingle py)).
  { eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; left; reflexivity |].
    eapply Mem.load_unchanged_on; [exact Hu_m_ff | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hnp_bm) | exact Hbm_gl]] | exact Hpy]. }
  assert (Lnp0_5 : Mem.load Mfloat32 m_vfc b_np base_np = Some (Vsingle nx1))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; right; reflexivity | exact Lnp0_2]).
  assert (Lnp1_5 : Mem.load Mfloat32 m_vfc b_np (base_np + 4) = Some (Vsingle ny1))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; right; reflexivity | exact Lnp1_2]).
  assert (Lnp2_5 : Mem.load Mfloat32 m_vfc b_np (base_np + 8) = Some (Vsingle nz1))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; right; reflexivity | exact Lnp2_2]).
  assert (Hvb_bm5 : Mem.valid_block m_vfc bm)
    by (eapply Mem.load_valid_access in Hpy_5 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 64 ltac:(cbn; lia))).
  assert (Hvb_np5 : Mem.valid_block m_vfc b_np)
    by (eapply Mem.load_valid_access in Lnp1_5 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp (base_np + 4) ltac:(cbn; lia))).
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._ceilHeight _) _ _ _ _ |- _ => inv Hs end.
  cbn [set_opttemp] in *.
  match goal with He : eval_expr _ _ _ _ (Etempvar MAS._t'3 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  (* 4. if (floor == NULL) return 3; *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ (Sreturn _) Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq end.
  - (* floor != NULL -> skipped return 3 *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ _ _)) _ _ _ Out_normal |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'13 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
      inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                           | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
    (* 5. t'4 = nextPos[1]; if (t'4 >= floorHeight) ... else ... *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'4 _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'4 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ =>
      inv Hif end.
    destruct b.
    + (* Branch A: nextPos[1] >= floorHeight *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
        inv Hsq end.
      * (* Sub-branch A2: ceilHeight - nextPos[1] < 160 -> Sskip *)
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
          inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'11 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
          inv Hif; destruct b;
          [ exfalso;
            match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ Out_normal |- _ =>
              inv Hs1; [| congruence];
              match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'12 _) _) _) _ _ _ Out_normal |- _ =>
                inv Hs2; [| congruence];
                match goal with Hs3 : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ Out_normal |- _ =>
                  inv Hs3; [| congruence];
                  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) (Sreturn _)) _ _ _ Out_normal |- _ =>
                    inv Hif2; destruct b; match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end end end end end
          | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
        (* if (ceilHeight - floorHeight < 160.0f) return 3; *)
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ =>
          inv Hsq end.
        -- (* ceilHeight - floorHeight >= 160 -> vec3f_set(m->pos, nextPos[0], ceilHeight - 160.0f, nextPos[2]) *)
           match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
             inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                                  | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
           OpMarioStep.step_seq_na.
           repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
             inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
             match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
           match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
           rewrite Hid_vs in *; ts_resolve_call MU._vec3f_set Hsym_vs Hfd_vs.
           repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
           match goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
             rewrite Hid_m, Hid_MS, Hid_pos in He;
             eapply (OpClightStepLoops.sl_eval_m_pos_ptr _ _ _ _ bm) in He;
               [subst | exact Hce | rewrite <- Hid_m; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss] end.
           match goal with He : eval_expr _ _ _ _ (Ebinop Osub (Etempvar MAS._ceilHeight _) (Econst_single _ _) _) _ |- _ =>
             inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
           match goal with He : eval_expr _ _ _ _ (Etempvar MAS._ceilHeight _) _ |- _ =>
             apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
           match goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
             inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end] end.
           cbn [typeof] in *.
           match goal with Hsb : sem_binary_operation _ Osub (Vsingle ceilH) _ _ _ _ = Some _ |- _ =>
             unfold sem_binary_operation, sem_sub, sem_binarith in Hsb; cbn in Hsb; inv Hsb end.
           repeat match goal with Hcs : sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
           repeat match goal with Hcs : sem_cast ?vv tfloat tfloat _ = Some _ |- _ =>
             is_var vv; destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
           repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
           change (Float32.of_bits (Int.repr 1126170624)) with CSH.CKS_F32_160 in *.
           lazymatch goal with Hfc_s : eval_funcall _ _ _ (Internal MU.f_vec3f_set) ?args _ _ _ |- _ =>
             destruct (CSH.op_vec3f_set_exact _ _ bm 60 _ (Float32.sub ceilH CSH.CKS_F32_160) _ _ _ _ Hvb_bm5 ltac:(lia) Hfc_s) as (-> & _ & _ & Lpy_s & _);
             cbn [Z.add] in Lpy_s end.
           cbn [set_opttemp] in *.
           (* m->floor = floor; m->floorHeight = floorHeight; return 2; *)
           OpMarioStep.step_seq_na.
           match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'8 _) (Sassign _ _)) _ _ _ _ |- _ =>
             inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
           match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'8 _) _ _ _ _ |- _ => inv Hs end.
           lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
             destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
             rewrite Hid_fl in Has;
             eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floor _ 104) in Has;
               [destruct Has as (-> & -> & _ & Lpy_s2)
               | exact Hce
               | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
               | exact Hof_fl | left; reflexivity | right; reflexivity | exact Lpy_s] end.
           OpMarioStep.step_seq_na.
           lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
             destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
             rewrite Hid_fh in Has;
             eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floorHeight _ 112) in Has;
               [destruct Has as (-> & -> & _ & Lpy_s3)
               | exact Hce
               | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
               | exact Hof_fh | right; reflexivity | left; reflexivity | exact Lpy_s2] end.
           match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
           repeat (rewrite E0_left in * || rewrite E0_right in *).
           destruct (CSH.f32_sub_160_lt_neg3712 ceilH Hch_fin Hch_lo Hch_lt) as [Hsub_fin Hsub_lt].
           split; [reflexivity | exists (Float32.sub ceilH CSH.CKS_F32_160); repeat split; [eapply Hfree_pres; eassumption | exact Hsub_fin | exact Hsub_lt | lra]].
        -- (* ceilHeight - floorHeight < 160 -> return 3 *)
           match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ _ |- _ =>
             inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                                  | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
           repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | exists py; repeat split; [eapply Hfree_pres; eassumption | exact Hpy_fin | exact Hpy_lt | lra]].
      * (* Sub-branch A1: ceilHeight - nextPos[1] >= 160 -> vec3f_copy(m->pos, nextPos) *)
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
          inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'11 _) _ _ _ _ |- _ => inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
          eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MAS._nextPos b_np base_np 1) in He;
            [replace (base_np + 4 * 1) with (base_np + 4) in He by lia; rewrite Lnp1_5 in He; inv He
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia | lia] end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ Sskip) _ _ _ _ |- _ =>
          inv Hif; destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        match goal with He : eval_expr _ _ _ _ (Ebinop Oge (Ebinop Osub _ _ _) (Econst_single _ _) _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._ceilHeight _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._t'11 _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end] end.
        cbn [typeof] in *.
        match goal with Hsb : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_sub, sem_binarith in Hsb; cbn in Hsb; inv Hsb end.
        match goal with Hsc : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_cmp, sem_binarith in Hsc; cbn in Hsc; inv Hsc end.
        change (Float32.of_bits (Int.repr 1126170624)) with CSH.CKS_F32_160 in *.
        match goal with Hbv : bool_val _ _ _ = Some true |- _ =>
          unfold Val.of_bool in Hbv; destruct (Float32.cmp Cge (Float32.sub ceilH _) CSH.CKS_F32_160) eqn:Hge160;
          [| cbn in Hbv; discriminate Hbv] end.
        (* vec3f_copy(m->pos, nextPos) *)
        OpMarioStep.step_seq_na.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
        rewrite Hid_vc in *; ts_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
          rewrite Hid_m, Hid_MS, Hid_pos in He;
          eapply (OpClightStepLoops.sl_eval_m_pos_ptr _ _ _ _ bm) in He;
            [subst | exact Hce | rewrite <- Hid_m; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._nextPos _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        cbn [typeof] in *.
        repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
        lazymatch goal with Hfc_cp : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ _ _ |- _ =>
          destruct (CSH.op_vec3f_copy_exact _ _ bm 60 b_np base_np _ _ _ _ _ _ (not_eq_sym Hnp_bm) Hvb_bm5 ltac:(lia) ltac:(lia) Lnp0_5 Lnp1_5 Lnp2_5 Hfc_cp)
            as (-> & _ & _ & Lpy_c & _); cbn [Z.add] in Lpy_c end.
        cbn [set_opttemp] in *.
        (* m->floor = floor; m->floorHeight = floorHeight; if (wall != NULL) return 4; else return 0; *)
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'12 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'12 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          rewrite Hid_fl in Has;
          eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floor _ 104) in Has;
            [destruct Has as (-> & -> & _ & Lpy_c2)
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fl | left; reflexivity | right; reflexivity | exact Lpy_c] end.
        OpMarioStep.step_seq_na.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          rewrite Hid_fh in Has;
          eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floorHeight _ 112) in Has;
            [destruct Has as (-> & -> & _ & Lpy_c3)
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fh | right; reflexivity | left; reflexivity | exact Lpy_c2] end.
        match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) (Sreturn _)) _ _ _ _ |- _ =>
          inv Hif2; destruct b; match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end end;
          (repeat (rewrite E0_left in * || rewrite E0_right in *);
           pose proof (CSH.f32_sub_ge_160_implies_lt_neg3712 ceilH _ Hch_fin Hny_fin Hch_lo Hny_bd Hch_lt Hge160) as Hny_lt;
           split; [reflexivity | exists ny1; split; [eapply Hfree_pres; eassumption | split; [exact Hny_fin | split; [exact Hny_lt | lra]]]]).
    + (* Branch B: nextPos[1] < floorHeight *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ =>
        inv Hsq end.
      * (* ceilHeight - floorHeight >= 160 -> vec3f_set(m->pos, nextPos[0], floorHeight, nextPos[2]) *)
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                               | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
        match goal with He : eval_expr _ _ _ _ (Ebinop Olt (Ebinop Osub _ _ _) (Econst_single _ _) _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._ceilHeight _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._floorHeight _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end] end.
        cbn [typeof] in *.
        match goal with Hsb : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_sub, sem_binarith in Hsb; cbn in Hsb; inv Hsb end.
        match goal with Hsc : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_cmp, sem_binarith in Hsc; cbn in Hsc; inv Hsc end.
        change (Float32.of_bits (Int.repr 1126170624)) with CSH.CKS_F32_160 in *.
        match goal with Hbv : bool_val _ _ _ = Some false |- _ =>
          unfold Val.of_bool in Hbv; destruct (Float32.cmp Clt (Float32.sub ceilH _) CSH.CKS_F32_160) eqn:Hlt160;
          [cbn in Hbv; discriminate Hbv |] end.
        assert (Hf160 : f32_fin CSH.CKS_F32_160) by (vm_compute; reflexivity).
        assert (Hsub_fin : f32_fin (Float32.sub ceilH fl_h))
          by (eapply f32_sub_finite_in_bounds; [exact Hch_fin | exact Hfl_fin | lra | exact Hfl_bd]).
        pose proof (f32_cmp_clt_false_cge_true _ _ Hsub_fin Hf160 Hlt160) as Hge160_fl.
        pose proof (CSH.f32_sub_ge_160_implies_lt_neg3712 ceilH _ Hch_fin Hfl_fin Hch_lo Hfl_bd Hch_lt Hge160_fl) as Hfl_lt.
        OpMarioStep.step_seq_na.
        repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
        rewrite Hid_vs in *; ts_resolve_call MU._vec3f_set Hsym_vs Hfd_vs.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
          rewrite Hid_m, Hid_MS, Hid_pos in He;
          eapply (OpClightStepLoops.sl_eval_m_pos_ptr _ _ _ _ bm) in He;
            [subst | exact Hce | rewrite <- Hid_m; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MAS._floorHeight _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        cbn [typeof] in *.
        repeat match goal with Hcs : sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
        repeat match goal with Hcs : sem_cast ?vv tfloat tfloat _ = Some _ |- _ =>
          is_var vv; destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
        repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
        match goal with Hfc_s : eval_funcall _ _ _ (Internal MU.f_vec3f_set) [Vptr bm (Ptrofs.repr 60); Vsingle ?sx0; Vsingle ?fl0; Vsingle ?sz0] _ _ _ |- _ =>
          destruct (CSH.op_vec3f_set_exact _ _ bm 60 sx0 fl0 sz0 _ _ _ Hvb_bm5 ltac:(lia) Hfc_s) as (-> & _ & _ & Lpy_f & _);
          cbn [Z.add] in Lpy_f end.
        cbn [set_opttemp] in *.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'5 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'5 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          rewrite Hid_fl in Has;
          eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floor _ 104) in Has;
            [destruct Has as (-> & -> & _ & Lpy_f2)
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fl | left; reflexivity | right; reflexivity | exact Lpy_f] end.
        OpMarioStep.step_seq_na.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          rewrite Hid_fh in Has;
          eapply (ts_eval_m_field_assign_preserves_pos1 _ _ _ _ bm MS._floorHeight _ 112) in Has;
            [destruct Has as (-> & -> & _ & Lpy_f3)
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fh | right; reflexivity | left; reflexivity | exact Lpy_f2] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | exists fl_h; split; [eapply Hfree_pres; eassumption | split; [exact Hfl_fin | split; [exact Hfl_lt | lra]]]].
      * (* ceilHeight - floorHeight < 160 -> return 3 *)
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ _ |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                               | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | exists py; repeat split; [eapply Hfree_pres; eassumption | exact Hpy_fin | exact Hpy_lt | lra]].
  - (* floor == NULL -> return 3 *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ (Sreturn _) Sskip)) _ _ _ _ |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'13 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
      inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                           | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
    repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | exists py; repeat split; [eapply Hfree_pres; eassumption | exact Hpy_fin | exact Hpy_lt | lra]].
Qed.

