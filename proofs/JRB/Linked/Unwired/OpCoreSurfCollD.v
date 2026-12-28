(* OpCoreSurfCollD.v -- 70-TU `ClightBigstep` Multi-Wall Pushout & Corner Seal
   at `V* = 320` (`SC.f_find_wall_collisions` & `M.f_resolve_and_return_wall_collisions`)
   + `north_cliff_chain`, `cave_island_chain`, `cave_west_chain` instantiations.
   NO `OpTopTrueGeo34` / `OpTopActionRegionFull70B` imports! <= 250L, 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia Lra Psatz. Import ListNotations.
From Flocq Require Import Core.Raux IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require Import JRBLinkFull OpSurfaceCollision OpWallCollisionPushout OpMultiWallCornerSeal OpTopTrueSpeedInvA OpCoreSurfCollA.
Local Open Scope R_scope.
Local Opaque mario.prog surface_collision.prog prog_comp_env jrb_linked_full_70.
Module SC := surface_collision. Module M := mario.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. 70-TU Function Resolution Helpers for Wall Collision Call Chain *)
Lemma jrb_full70_resolves_fwc_ptrs : forall lp, jrb_linked_full_70 lp ->
  (exists b_fwc, Genv.find_symbol (globalenv lp) M._find_wall_collisions = Some b_fwc /\
     Genv.find_funct_ptr (globalenv lp) b_fwc = Some (Internal SC.f_find_wall_collisions)) /\
  (exists b_fl, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b_fl /\
     Genv.find_funct_ptr (globalenv lp) b_fl = Some (Internal SC.f_find_wall_collisions_from_list)).
Proof.
  intros lp H70; destruct (jrb_full70_resolves_sc_fns lp H70) as (_&_&_&_&(b1&Hs1&Hf1)&(b2&Hs2&Hf2)&_).
  rewrite Genv.find_funct_find_funct_ptr in Hf1, Hf2; split; [exists b1; exact (conj Hs1 Hf1) | exists b2; exact (conj Hs2 Hf2)].
Qed.

(* 2. Exact Binary32 Quarter-Step No-Tunneling at `V* = 320` (Ground & Air) *)
Theorem op_core70_f32_qstep_wall_no_tunnel_V320 :
  forall nx ny nz oo px y0 pz vx vz x1 y_eff z1,
    f32_fin nx -> f32_fin ny -> f32_fin nz -> f32_fin oo -> f32_fin x1 -> f32_fin y_eff -> f32_fin z1 ->
    Rabs (f32_R nx) <= 1001 / 1000 -> Rabs (f32_R ny) <= 1001 / 1000 -> Rabs (f32_R nz) <= 1001 / 1000 ->
    f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1001 / 1000 ->
    Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 -> Rabs (f32_R oo) <= 25000 ->
    vx * vx + vz * vz <= 321 * 321 ->
    49 <= f32_R nx * px + f32_R ny * y0 + f32_R nz * pz + f32_R oo ->
    Rabs ((f32_R x1 - px) - vx / 4) <= / 128 -> Rabs ((f32_R z1 - pz) - vz / 4) <= / 128 ->
    Rabs (f32_R ny * (f32_R y_eff - y0)) <= 15 ->
    let d_ref := f32_R nx * f32_R x1 + f32_R ny * f32_R y_eff + f32_R nz * f32_R z1 + f32_R oo in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE nx ny nz oo x1 y_eff z1 in
    f32_fin off_ref /\ Rabs (f32_R off_ref - d_ref) <= 11 / 512 /\ -50 < f32_R off_ref /\
    ((50 < f32_R off_ref /\ 49 < d_ref) \/
     (-50 <= f32_R off_ref <= 50 /\
      Float32.cmp Clt off_ref (Float32.neg WCP_F32_50) = false /\
      Float32.cmp Cgt off_ref WCP_F32_50 = false)).
Proof.
  intros nx ny nz oo px y0 pz vx vz x1 y_eff z1 Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hnx Hny Hnz Hn2 Hx1 Hye Hz1 Hoo Hv Hd0 Hdx Hdz Hdy d_ref off_ref.
  destruct (f32_wall_offset_error_bound BinarySingleNaN.mode_NE nx ny nz oo x1 y_eff z1 Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hnx Hny Hnz Hx1 Hye Hz1 Hoo) as [Hfoff Herr].
  fold off_ref d_ref in Hfoff, Herr.
  assert (Hcs : (f32_R nx * vx + f32_R nz * vz) * (f32_R nx * vx + f32_R nz * vz) <= (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (vx * vx + vz * vz))
    by (set (u := f32_R nx * vx + f32_R nz * vz); set (w := f32_R nx * vz - f32_R nz * vx); assert (Hlag : u * u + w * w = (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (vx * vx + vz * vz)) by (unfold u, w; ring); clearbody u w; nra).
  assert (Hnv : -322 <= f32_R nx * vx + f32_R nz * vz <= 322)
    by (assert (Hs : (f32_R nx * vx + f32_R nz * vz) * (f32_R nx * vx + f32_R nz * vz) <= (1001 / 1000) * (321 * 321)) by (eapply Rle_trans; [exact Hcs | apply Rmult_le_compat; nra]); set (u := f32_R nx * vx + f32_R nz * vz) in *; clearbody u; nra).
  apply Rabs_le_inv in Hdx; apply Rabs_le_inv in Hdz; apply Rabs_le_inv in Hnx; apply Rabs_le_inv in Hnz; apply Rabs_le_inv in Hdy; apply Rabs_le_inv in Herr.
  assert (Hex : -2 / 128 <= f32_R nx * ((f32_R x1 - px) - vx / 4)) by (set (ex := (f32_R x1 - px) - vx / 4) in *; clearbody ex; nra).
  assert (Hez : -2 / 128 <= f32_R nz * ((f32_R z1 - pz) - vz / 4)) by (set (ez := (f32_R z1 - pz) - vz / 4) in *; clearbody ez; nra).
  assert (Hdecomp : d_ref = (f32_R nx * px + f32_R ny * y0 + f32_R nz * pz + f32_R oo) + (f32_R nx * vx + f32_R nz * vz) / 4 + f32_R nx * ((f32_R x1 - px) - vx / 4) + f32_R nz * ((f32_R z1 - pz) - vz / 4) + f32_R ny * (f32_R y_eff - y0)) by (unfold d_ref; field).
  assert (Hoff_lo : -50 < f32_R off_ref) by lra.
  split; [exact Hfoff | split; [apply Rabs_le; lra | split; [exact Hoff_lo |]]].
  destruct (Rlt_le_dec 50 (f32_R off_ref)) as [Hfar | Hnear]; [left; lra | right].
  destruct (wcp_f32_cmp_range_50 off_ref Hfoff ltac:(lra)) as [Hlt Hgt]; split; [lra | exact (conj Hlt Hgt)].
Qed.

(* 3. 70-TU `SC.f_find_wall_collisions` Multi-Wall Seal at `V* = 320` *)
Theorem op_core70_find_wall_collisions_multi_V320 :
  forall lp m b_cd o_cd b_dyn b_stat b_nc b_cam v_stat nodes w_ref
         px y0 pz vx vz x1 dy0 z1 offY sx sz t m' vres,
    jrb_linked_full_70 lp -> let ge := globalenv lp in
    let y_eff := Float32.add dy0 offY in
    let d_ref (px_r pz_r : R) := f32_R (ws_nx w_ref) * px_r + f32_R (ws_ny w_ref) * f32_R y_eff + f32_R (ws_nz w_ref) * pz_r + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1 in
    (Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus)%Z ->
    b_dyn <> b_cd -> b_stat <> b_cd -> b_nc <> b_cd -> b_cam <> b_cd -> (length nodes <= 16)%nat ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle x1) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle z1) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle WCP_F32_50) ->
    f32_to_s16_Z x1 = Some sx -> f32_to_s16_Z z1 = Some sz -> (-8192 < sx < 8192)%Z -> (-8192 < sz < 8192)%Z ->
    let cx := ((sx + 8192) / 1024)%Z in let cz := ((sz + 8192) / 1024)%Z in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    wall_node_list_in_mem m b_cd v_stat nodes ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
    f32_fin x1 -> f32_fin y_eff -> f32_fin z1 ->
    f32_fin (ws_nx w_ref) -> f32_fin (ws_ny w_ref) -> f32_fin (ws_nz w_ref) -> f32_fin (ws_oo w_ref) ->
    Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 -> Rabs (f32_R (ws_ny w_ref)) <= 1001 / 1000 -> Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) + f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) <= 1001 / 1000 ->
    Rabs (f32_R (ws_oo w_ref)) <= 25000 -> vx * vx + vz * vz <= 321 * 321 ->
    49 <= f32_R (ws_nx w_ref) * px + f32_R (ws_ny w_ref) * y0 + f32_R (ws_nz w_ref) * pz + f32_R (ws_oo w_ref) ->
    Rabs ((f32_R x1 - px) - vx / 4) <= / 128 -> Rabs ((f32_R z1 - pz) - vz / 4) <= / 128 ->
    Rabs (f32_R (ws_ny w_ref) * (f32_R y_eff - y0)) <= 15 ->
    ws_type w_ref <> WCP_SURFACE_CAMERA_BOUNDARY -> ws_type w_ref <> WCP_SURFACE_VANISH_CAP_WALLS ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY w_ref))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY w_ref))) = false ->
    wall_proj_passes_f32 w_ref x1 y_eff z1 ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr b_cd o_cd] t m' vres ->
    (50 < f32_R off_ref /\ 49 < d_ref (f32_R x1) (f32_R z1)) \/
    (t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m' /\
     exists (nh nw' : Z) (dx' dz' : float32) (b_hit : block),
       (1 <= nh < Int.modulus)%Z /\ vres = Vint (Int.repr nh) /\ (1 <= nw' <= 4)%Z /\
       In b_hit (map (fun p => snd (fst p)) nodes) /\
       Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx') /\
       Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
       Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz') /\
       Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw')) /\
       Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * (nw' - 1))))) = Some (Vptr b_hit Ptrofs.zero) /\
       f32_fin dx' /\ f32_fin dz' /\ 49 < d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros lp m b_cd o_cd b_dyn b_stat b_nc b_cam v_stat nodes w_ref px y0 pz vx vz x1 dy0 z1 offY sx sz t m' vres
         H70 ge y_eff d_ref off_ref Ho Hdyn_ne Hstat_ne Hnc_ne Hcam_ne Hlen Hsym_d Hsym_s Hsym_nc Hsym_c Lcam
         Ldx Ldy Ldz Loff Lrad Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst Hall Href_in Hfx1 Hfye Hfz1 Hfnx Hfny Hfnz Hfoo
         Hx1 Hye Hz1 Hnx Hny Hnz Hunit Hoo Hv Hd0 Hdx Hdz Hdy Hnt1 Hnt2 Hyl Hyu Hproj Hfun.
  destruct (op_core70_f32_qstep_wall_no_tunnel_V320 (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) px y0 pz vx vz x1 y_eff z1
              Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hnx Hny Hnz (proj2 Hunit) Hx1 Hye Hz1 Hoo Hv Hd0 Hdx Hdz Hdy)
    as (Hfoff & Herr & _ & [Hfar | (Hrng & Hclt & Hcgt)]); [left; exact Hfar | right].
  pose proof (jrb_full70_cenv_has_sc lp H70) as Hc; destruct (jrb_full70_resolves_fwc_ptrs lp H70) as (_ & Hfl_res).
  destruct (exec_fwc_inbounds_to_static_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ho Hdyn_ne Hstat_ne Hnc_ne Hsym_d Hsym_s Hsym_nc Hfl_res
              Ldx Ldy Ldz Loff Lrad Hsx Hsz Hsxb Hszb Ldyn Lstat Hfun)
    as (m1 & m3 & ist & _ & Hu1 & Ldx1 & Ldy1 & Ldz1 & Loff1 & Lrad1 & Lnw1 & Hfc_s & -> & Hu3).
  assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero)) by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu1 | intros; exact Hcam_ne | exact Lcam]).
  assert (Hlst1 : wall_node_list_in_mem m1 b_cd v_stat nodes) by (eapply wall_node_list_unchanged; [exact Hu1 | exact Hlst]).
  assert (Hlen32 : (length nodes <= 32)%nat) by lia; assert (H04 : (0 <= 0 <= 4)%Z) by lia.
  destruct (op_fwcfl_multi_corner_seal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ho Hcam_ne Hsym_c Lcam1 Hlst1 Hlen32 Hfx1 Hfye Hfz1 Hx1 Hye Hz1
              Hnx Hnz (proj1 Hunit) Hall Ldx1 Ldy1 Ldz1 Loff1 Lrad1 H04 Lnw1 Hfc_s)
    as (-> & Hu2 & nhits & dx1 & dz1 & Hnh & Hres_s & Ldx3 & Ldy3 & Ldz3 & Lnw3 & Lw3 & Hfdx1 & Hfdz1 & _ & Hboost).
  assert (Hhit_r : wall_surf_hits_f32 w_ref x1 y_eff z1 WCP_F32_50) by (unfold wall_surf_hits_f32; repeat split; assumption).
  destruct (Hboost Href_in Hhit_r) as [Hnh1 Hd_post]; assert (Hnw_gt : (Z.min 4 (0 + nhits) > 0)%Z) by lia.
  destruct (Lw3 Hnw_gt) as (b_hit & Hin_hit & Lbh3); injection Hres_s as ->.
  assert (HlenR : INR (length nodes) <= 16) by (replace 16 with (INR 16) by (cbn; lra); apply le_INR; exact Hlen).
  apply Rabs_le_inv in Herr; assert (Hcd_ne_nc : b_cd <> b_nc) by exact (not_eq_sym Hnc_ne).
  assert (Hu_all : Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m')
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros b _ [H1 _] _; exact H1] | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu2 | intros b _ [H1 _] _; exact H1] | eapply Mem.unchanged_on_implies; [exact Hu3 | intros b _ [_ H2] _; exact H2]]]).
  split; [reflexivity | split; [exact Hu_all |]]; exists nhits, (Z.min 4 (0 + nhits)), dx1, dz1, b_hit.
  split; [change Int.modulus with 4294967296%Z; lia | split; [reflexivity | split; [lia | split; [exact Hin_hit |]]]].
  repeat split; try assumption; try (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu3 | intros; exact Hcd_ne_nc | eassumption]).
  unfold d_ref, off_ref, y_eff in *; lra.
Qed.

(* 4. 70-TU `M.f_resolve_and_return_wall_collisions` Multi-Corner Seal at `V* = 320` *)
Theorem op_core70_rwr_multi_corner_seal_V320 :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
         px y0 pz vx vz x1 dy0 z1 offY sx sz t m' vres,
    jrb_linked_full_70 lp -> let ge := globalenv lp in
    let y_eff := Float32.add dy0 offY in
    let d_ref (px_r pz_r : R) := f32_R (ws_nx w_ref) * px_r + f32_R (ws_ny w_ref) * f32_R y_eff + f32_R (ws_nz w_ref) * pz_r + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1 in
    (Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus)%Z -> b_nc <> b_pos -> Mem.valid_block m b_nc -> (length nodes <= 16)%nat ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle x1) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle z1) ->
    f32_to_s16_Z x1 = Some sx -> f32_to_s16_Z z1 = Some sz -> (-8192 < sx < 8192)%Z -> (-8192 < sz < 8192)%Z ->
    let cx := ((sx + 8192) / 1024)%Z in let cz := ((sz + 8192) / 1024)%Z in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
    f32_fin x1 -> f32_fin y_eff -> f32_fin z1 ->
    f32_fin (ws_nx w_ref) -> f32_fin (ws_ny w_ref) -> f32_fin (ws_nz w_ref) -> f32_fin (ws_oo w_ref) ->
    Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 -> Rabs (f32_R (ws_ny w_ref)) <= 1001 / 1000 -> Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) + f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) <= 1001 / 1000 ->
    Rabs (f32_R (ws_oo w_ref)) <= 25000 -> vx * vx + vz * vz <= 321 * 321 ->
    49 <= f32_R (ws_nx w_ref) * px + f32_R (ws_ny w_ref) * y0 + f32_R (ws_nz w_ref) * pz + f32_R (ws_oo w_ref) ->
    Rabs ((f32_R x1 - px) - vx / 4) <= / 128 -> Rabs ((f32_R z1 - pz) - vz / 4) <= / 128 ->
    Rabs (f32_R (ws_ny w_ref) * (f32_R y_eff - y0)) <= 15 ->
    ws_type w_ref <> WCP_SURFACE_CAMERA_BOUNDARY -> ws_type w_ref <> WCP_SURFACE_VANISH_CAP_WALLS ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY w_ref))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY w_ref))) = false ->
    wall_proj_passes_f32 w_ref x1 y_eff z1 ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
    (50 < f32_R off_ref /\ 49 < d_ref (f32_R x1) (f32_R z1)) \/
    (t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
     exists (dx' dz' : float32) (b_hit : block),
       vres = Vptr b_hit Ptrofs.zero /\ In b_hit (map (fun p => snd (fst p)) nodes) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
       f32_fin dx' /\ f32_fin dz' /\ 49 < d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref px y0 pz vx vz x1 dy0 z1 offY sx sz t m' vres
         H70 ge y_eff d_ref off_ref Ho Hnc_pos Hvb_nc Hlen Hsym_d Hsym_s Hsym_nc Hsym_c Lcam Lp0 Lp1 Lp2
         Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst_all Hall Href_in Hfx1 Hfye Hfz1 Hfnx Hfny Hfnz Hfoo
         Hx1 Hye Hz1 Hnx Hny Hnz Hunit Hoo Hv Hd0 Hdx Hdz Hdy Hnt1 Hnt2 Hyl Hyu Hproj Hfun.
  destruct (op_core70_f32_qstep_wall_no_tunnel_V320 (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) px y0 pz vx vz x1 y_eff z1
              Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hnx Hny Hnz (proj2 Hunit) Hx1 Hye Hz1 Hoo Hv Hd0 Hdx Hdz Hdy)
    as (_ & _ & _ & [Hfar | (Hrng & _ & _)]); [left; exact Hfar | right].
  pose proof (jrb_full70_cenv_has_sc lp H70) as Hc; destruct (jrb_full70_resolves_fwc_ptrs lp H70) as (Hfwc_res & _).
  destruct (exec_rwr_with_fwc_spec ge m b_pos o_pos x1 dy0 z1 offY WCP_F32_50 b_nc t m' vres
              (fun _ _ _ dx' dz' bh _ => In bh (map (fun p => snd (fst p)) nodes) /\ f32_fin dx' /\ f32_fin dz' /\ 49 < d_ref (f32_R dx') (f32_R dz'))
              Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2)
    as (-> & Hu & _ & _ & _ & dx' & dz' & b_hit & Hres & Lp0' & Lp1' & Lp2' & (Hin_b & Hfdx' & Hfdz' & Hd49)).
  - intros b_cd m_pre t_c m_post v_c Hfr Hu_pre Lx Ly Lz Lo Lr Hfc.
    assert (Hdyn_ne : b_dyn <> b_cd) by (intros ->; exact (Hfr (wcp_load_valid_block _ _ _ _ _ Ldyn))).
    assert (Hstat_ne : b_stat <> b_cd) by (intros ->; exact (Hfr (wcp_load_valid_block _ _ _ _ _ Lstat))).
    assert (Hcam_ne : b_cam <> b_cd) by (intros ->; exact (Hfr (wcp_load_valid_block _ _ _ _ _ Lcam))).
    assert (Hnc_ne : b_nc <> b_cd) by (intros ->; exact (Hfr Hvb_nc)).
    assert (Lcam_p : Mem.loadv Mint16signed m_pre (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero)) by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_pre | intros; exact Hcam_ne | exact Lcam]).
    assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr) by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_pre | intros; exact Hdyn_ne | exact Ldyn]).
    assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat) by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_pre | intros; exact Hstat_ne | exact Lstat]).
    assert (Hlst_p : wall_node_list_in_mem m_pre b_cd v_stat nodes) by (eapply wall_node_list_unchanged; [exact Hu_pre | exact (Hlst_all b_cd Hfr)]).
    assert (Ho0 : (Ptrofs.unsigned Ptrofs.zero + 40 <= Ptrofs.modulus)%Z) by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296%Z; lia).
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 0)) in Lx; rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 4)) in Ly; rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 8)) in Lz; rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 12)) in Lo; rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 16)) in Lr.
    destruct (op_core70_find_wall_collisions_multi_V320 lp m_pre b_cd Ptrofs.zero b_dyn b_stat b_nc b_cam v_stat nodes w_ref px y0 pz vx vz x1 dy0 z1 offY sx sz t_c m_post v_c
                H70 Ho0 Hdyn_ne Hstat_ne Hnc_ne Hcam_ne Hlen Hsym_d Hsym_s Hsym_nc Hsym_c Lcam_p Lx Ly Lz Lo Lr Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Hlst_p Hall Href_in
                Hfx1 Hfye Hfz1 Hfnx Hfny Hfnz Hfoo Hx1 Hye Hz1 Hnx Hny Hnz Hunit Hoo Hv Hd0 Hdx Hdz Hdy Hnt1 Hnt2 Hyl Hyu Hproj Hfc)
      as [[Hgt50 _] | (-> & Hu_c & nh & nw' & dx1 & dz1 & bh & Hnh & Hvc & Hnw & Hin & L0 & L4 & L8 & L22 & Lw & Hfx' & Hfz' & Hd')]; [unfold off_ref, y_eff in Hrng; lra |].
    rewrite !Ptrofs.add_zero_l in L0, L4, L8, L22, Lw; split; [reflexivity | split; [exact Hu_c | exists nh, nw', dx1, dz1, bh; split; [exact Hnh | split; [exact Hvc | split; [exact Hnw | repeat split; assumption]]]]].
  - exact Hfun.
  - split; [reflexivity | split; [exact Hu | exists dx', dz', b_hit; repeat split; assumption]].
Qed.

(* 5. Certified Static Wall Chains (`north_cliff`, `cave_island`, `cave_west`) *)
Definition scd_north_cliff_ids : list Z := [171; 174; 163; 167; 164; 165; 158; 159; 162; 161; 412; 217; 218; 213; 216; 211; 212; 196; 197; 198; 215; 207; 208]%Z.
Definition scd_cave_island_ids : list Z := [321; 322; 324; 326; 327; 328; 303; 307; 304; 305; 310; 312]%Z.
Definition scd_cave_west_ids   : list Z := [335; 336; 325; 333; 331; 332]%Z.
Definition scd_wall_tri_valid (vert : bool) (id : Z) : bool :=
  match find (fun t => (t_idx t =? id)%Z) jrb_area1_tris with
  | None => false
  | Some t => let '(nx, ny, nz) := tri_cross t in let mag2 := (nx * nx + ny * ny + nz * nz)%Z in let nh2 := (nx * nx + nz * nz)%Z in
      ((t_type t =? SURFACE_DEFAULT) && (0 <? mag2) && (999 * mag2 <=? 1000 * nh2) && (1000 * nh2 <=? 1001 * mag2) &&
       (if vert then (ny =? 0) else (1000000 * ny * ny <=? mag2)))%Z
  end.
Theorem jrb_3chains_wall_normals_certified :
  forallb (scd_wall_tri_valid false) scd_north_cliff_ids = true /\
  forallb (scd_wall_tri_valid true) scd_cave_island_ids = true /\
  forallb (scd_wall_tri_valid true) scd_cave_west_ids = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Corollary op_core70_rwr_vertical_cave_seal_V320 :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref px pz vx vz x1 dy0 z1 offY sx sz t m' vres,
    jrb_linked_full_70 lp -> ws_ny w_ref = Float32.zero ->
    let ge := globalenv lp in let y_eff := Float32.add dy0 offY in
    let d_ref (px_r pz_r : R) := f32_R (ws_nx w_ref) * px_r + f32_R (ws_nz w_ref) * pz_r + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE (ws_nx w_ref) Float32.zero (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1 in
    (Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus)%Z -> b_nc <> b_pos -> Mem.valid_block m b_nc -> (length nodes <= 16)%nat ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn -> Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc -> Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle x1) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle z1) ->
    f32_to_s16_Z x1 = Some sx -> f32_to_s16_Z z1 = Some sz -> (-8192 < sx < 8192)%Z -> (-8192 < sz < 8192)%Z ->
    let cx := ((sx + 8192) / 1024)%Z in let cz := ((sz + 8192) / 1024)%Z in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
    f32_fin x1 -> f32_fin y_eff -> f32_fin z1 -> f32_fin (ws_nx w_ref) -> f32_fin (ws_nz w_ref) -> f32_fin (ws_oo w_ref) ->
    Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 -> Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) + f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) <= 1001 / 1000 ->
    Rabs (f32_R (ws_oo w_ref)) <= 25000 -> vx * vx + vz * vz <= 321 * 321 ->
    49 <= f32_R (ws_nx w_ref) * px + f32_R (ws_nz w_ref) * pz + f32_R (ws_oo w_ref) ->
    Rabs ((f32_R x1 - px) - vx / 4) <= / 128 -> Rabs ((f32_R z1 - pz) - vz / 4) <= / 128 ->
    ws_type w_ref <> WCP_SURFACE_CAMERA_BOUNDARY -> ws_type w_ref <> WCP_SURFACE_VANISH_CAP_WALLS ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY w_ref))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY w_ref))) = false ->
    wall_proj_passes_f32 w_ref x1 y_eff z1 ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
    (50 < f32_R off_ref /\ 49 < d_ref (f32_R x1) (f32_R z1)) \/
    (t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
     exists (dx' dz' : float32) (b_hit : block), vres = Vptr b_hit Ptrofs.zero /\ In b_hit (map (fun p => snd (fst p)) nodes) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
       f32_fin dx' /\ f32_fin dz' /\ 49 < d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref px pz vx vz x1 dy0 z1 offY sx sz t m' vres
         H70 Hny0 ge y_eff d_ref off_ref Ho Hnc_pos Hvb_nc Hlen Hsym_d Hsym_s Hsym_nc Hsym_c Lcam Lp0 Lp1 Lp2
         Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst_all Hall Href_in Hfx1 Hfye Hfz1 Hfnx Hfnz Hfoo Hx1 Hye Hz1 Hnx Hnz Hunit Hoo Hv Hd0 Hdx Hdz Hnt1 Hnt2 Hyl Hyu Hproj Hfun.
  assert (Hf0 : f32_fin (ws_ny w_ref)) by (rewrite Hny0; reflexivity); assert (Hr0 : f32_R (ws_ny w_ref) = 0) by (rewrite Hny0; reflexivity).
  destruct (op_core70_rwr_multi_corner_seal_V320 lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref px 0 pz vx vz x1 dy0 z1 offY sx sz t m' vres
              H70 Ho Hnc_pos Hvb_nc Hlen Hsym_d Hsym_s Hsym_nc Hsym_c Lcam Lp0 Lp1 Lp2 Hsx Hsz Hsxb Hszb Ldyn Lstat Hlst_all Hall Href_in
              Hfx1 Hfye Hfz1 Hfnx Hf0 Hfnz Hfoo Hx1 Hye Hz1 Hnx ltac:(rewrite Hr0, Rabs_R0; lra) Hnz Hunit Hoo Hv ltac:(rewrite Hr0; lra) Hdx Hdz ltac:(rewrite Hr0, Rmult_0_l, Rabs_R0; lra)
              Hnt1 Hnt2 Hyl Hyu Hproj Hfun) as [[Hfa Hfb] | (-> & Hu & dx' & dz' & bh & Hr & Hi & L0 & L4 & L8 & Fx & Fz & Hd)];
    [left; unfold d_ref, off_ref, y_eff in *; rewrite Hny0 in Hfa; rewrite Hr0 in Hfb; lra
    | right; split; [reflexivity | split; [exact Hu | exists dx', dz', bh; unfold d_ref in *; rewrite Hr0 in Hd; repeat split; try assumption; lra]]].
Qed.
