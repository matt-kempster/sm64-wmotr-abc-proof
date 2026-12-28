(* OpCoreSurfCollC.v -- 70-TU `ClightBigstep` Contracts for `SC.f_find_ceil`,
   Tunnel Airlock Ceiling Seal, & `M.f_vec3f_find_ceil`. <= 250L, 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia Lra. Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin JRBSeamProof.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBDynamicMesh OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpCoreSurfCollA OpCoreSurfCollB.
Local Open Scope Z_scope. Local Opaque mario.prog surface_collision.prog prog_comp_env jrb_linked_full_70.
Module SC := surface_collision. Module M := mario.

Lemma sem_cast_f32_to_s16_ex : forall f m v1 v2,
  Cop.sem_cast (Vsingle f) tfloat tshort m = Some v1 -> Cop.sem_cast v1 tshort tshort m = Some v2 ->
  exists sy, f32_to_s16_Z f = Some sy /\ -32768 <= sy <= 32767 /\ v2 = Vint (Int.repr sy).
Proof.
  intros f m v1 v2 H1 H2; unfold f32_to_s16_Z.
  change (Cop.sem_cast (Vsingle f) tfloat tshort m) with (match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end) in H1.
  destruct (Float32.to_int f) as [i|] eqn:Ei; [| discriminate H1]; inv H1.
  set (sy := Int.signed (Int.sign_ext 16 i)).
  assert (Hr : -32768 <= sy <= 32767) by (pose proof (Int.sign_ext_range 16 i ltac:(change Int.zwordsize with 32; lia)) as H; change (Zpower.two_p (16 - 1)) with 32768 in H; lia).
  exists sy; repeat split; try lia; rewrite <- (Int.repr_signed (Int.sign_ext 16 i)) in H2; exact (sem_cast_s16_s16 sy m v2 Hr H2).
Qed.

Lemma free_one_fresh_unchanged_gen : forall (Q : block -> Z -> Prop) m mA mB m' b1 n,
  (forall b i, Q b i -> Mem.valid_block m b) -> ~ Mem.valid_block m b1 ->
  Mem.alloc m 0 n = (mA, b1) -> Mem.unchanged_on Q mA mB -> Mem.free mB b1 0 n = Some m' ->
  Mem.unchanged_on Q m m'.
Proof.
  intros Q m mA mB m' b1 n HQ Hnv HA HuB HF; eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact HA |]; eapply cl_unch_trans; [exact HuB |]; eapply Mem.free_unchanged_on; [exact HF | intros i _ Hq; exact (Hnv (HQ _ _ Hq))].
Qed.

Lemma int_20000_f32 : Float32.of_int (Int.repr 20000) = f32_z 20000. Proof. reflexivity. Qed.
(* 1. Complete 70-TU `SC.f_find_ceil` Contract *)
Theorem op_core70_find_ceil :
  forall lp (P_stat P_dyn : mem -> val -> float32 -> Prop)
         m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pc ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz -> -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pc <> b_dyn -> b_pc <> b_stat -> (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pc <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_dyn ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_stat ->
    list_valid_in m sn_dyn -> list_disjoint_from b_pc m sn_dyn -> list_valid_in m sn_stat -> list_disjoint_from b_pc m sn_stat ->
    (forall s bs os nx ny nz oo, on_list m sn_dyn s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false -> P_dyn m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    (forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false -> P_stat m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil) [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
    tr = E0 /\ (exists sy s_ret h, f32_to_s16_Z yPos = Some sy /\ -32768 <= sy <= 32767 /\ vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pc o_pc) = Some s_ret /\
      ((s_ret = Vnullptr /\ h = f32_z 20000) \/ (on_list m sn_stat s_ret /\ P_stat m s_ret h /\ ceil_height_ok_f32 (Vint (Int.repr sy)) h) \/
       (on_list m sn_dyn s_ret /\ P_dyn m s_ret h /\ ceil_height_ok_f32 (Vint (Int.repr sy)) h))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m'.
Proof.
  intros lp P_stat P_dyn m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres
         H70 Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_pcd Hne_pcs Hne_pcnc Hld_d Hld_s Hval_d Hdisj_d Hval_s Hdisj_s HP_d HP_s Hfun.
  pose proof (jrb_full70_cenv_has_sc lp H70) as HC; destruct (jrb_full70_resolves_sc_fns lp H70) as (_ & _ & _ & (b_fcl & Hsym_fcl & Hfd_fcl) & _).
  assert (Hrx : -32768 <= sx <= 32767) by lia; assert (Hrz : -32768 <= sz <= 32767) by lia.
  destruct (point_cell_index_in_bounds sx ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx_rng]; destruct (point_cell_index_in_bounds sz ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz_rng].
  unfold NUM_CELLS_INDEX in Hcx_rng, Hcz_rng; set (cx := point_cell_index sx) in *; set (cz := point_cell_index sz) in *.
  inv Hfun; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  do 3 (lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_ceil fn_vars] in Ha; inv Ha end).
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps SC.f_find_ceil fn_params] in Hb; inv Hb end.
  lazymatch goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ => rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB end; cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD) by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD) by (intro Heq; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpc : bH <> b_pc) by (intro Heq; subst; exact (HnvH Hvb)); assert (HneDpc : bD <> b_pc) by (intro Heq; subst; exact (HnvD Hvb)).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body SC.f_find_ceil] in Hx end.
  sc_init_const_h int_20000_f32; lazymatch goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end.
  sc_init_const_h int_20000_f32; lazymatch goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end.
  sc_cast_xyz Hsx Hrx.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._y _) _) _ _ _ _ |- _ => inv_sseq Hsq end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ Out_normal |- _ =>
    inv Hs; sc_inv_e; lazymatch goal with E : _ ! SC._posY = Some _ |- _ => sc_ptree_in E; inv E; clear E end;
    lazymatch goal with Hc1 : Cop.sem_cast (Vsingle yPos) _ tshort _ = Some _, Hc2 : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hc1, Hc2; destruct (sem_cast_f32_to_s16_ex _ _ _ _ Hc1 Hc2) as (sy & Hsy & Hiny & ->); clear Hc1 Hc2 end end.
  sc_cast_xyz Hsz Hrz; sc_store_null_ptr m_f0 HstPC0.
  assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mB) by (eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
  assert (Hm0 : Mem.loadv Mfloat32 m_f0 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\ Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\
                Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m_f0 /\
                Mem.loadv Mint32 m_f0 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_dyn /\ Mem.loadv Mint32 m_f0 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_stat).
  { cbn [Mem.storev] in HstH0, HstD0, HstPC0; match type of HstH0 with Mem.store _ mB _ _ _ = Some ?mH0 => match type of HstD0 with Mem.store _ mH0 _ _ _ = Some ?mD0 =>
      assert (HuBD0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b) mB mD0) by (eapply cl_unch_trans; [eapply cl_store_unch_other; [exact HstH0 | intros _ _ Hv; exact (HnvH Hv)] | eapply cl_store_unch_other; [exact HstD0 | intros _ _ Hv; exact (HnvD Hv)]]);
      assert (HuPC : Mem.unchanged_on (fun b _ => b <> b_pc) mD0 m_f0) by (eapply cl_store_unch_blk; exact HstPC0) end end;
    assert (HuB0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m_f0) by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuBD0 | intros ? _ [Hv _] _; exact Hv] | eapply cl_unch_weaken; [exact HuPC | intros ? _ [_ Hn] _; exact Hn]]);
    assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f0) by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuAB | intros ? _ [Hv _] _; exact Hv] | exact HuB0]);
    split; [cbn [Mem.loadv]; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPC0) by (left; exact HneHpc); rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstD0) by (left; exact HneHD); rewrite (cl_load_store_eq _ _ _ _ _ _ HstH0); reflexivity
      | split; [cbn [Mem.loadv]; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPC0) by (left; exact HneDpc); rewrite (cl_load_store_eq _ _ _ _ _ _ HstD0); reflexivity
      | split; [exact HuM0 | split; [exact HuB0 | split; [eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_d) | congruence] | exact Hld_d] | eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]]]]]]. }
  destruct Hm0 as (HlH0 & HlD0 & HuM0 & HuB0 & Hld_d0 & Hld_s0); destruct (list_valid_disjoint_unchanged _ b_pc m m_f0 sn_dyn HuM0 (fun _ _ Hv Hn => conj Hv Hn) Hval_d Hdisj_d) as (Hrev_d0 & Hsv_d0).
  sc_oob_skip sx Hrx; sc_oob_skip sz Hrz; sc_cell_idx Hinx; fold cx; sc_cell_idx Hinz; fold cz; sc_part_load HC Hsym_d Hld_d0 cz cx 1; sc_call_from_list Hsym_fcl Hfd_fcl bD.
  lazymatch goal with Hcall : eval_funcall _ _ ?m_c (Internal SC.f_find_ceil_from_list) _ ?td ?m1 ?sd |- _ =>
    assert (Hd_res : td = E0 /\ Mem.unchanged_on (fun b _ => b <> bD) m_c m1 /\ exists hd, Mem.loadv Mfloat32 m1 (Vptr bD Ptrofs.zero) = Some (Vsingle hd) /\
      ((sd = Vnullptr /\ hd = f32_z 20000) \/ (on_list m sn_dyn sd /\ P_dyn m sd hd /\ ceil_height_ok_f32 (Vint (Int.repr sy)) hd)));
    [ destruct (op_find_ceil_from_list_cell_inv (fun _ s => on_list m sn_dyn s) _ _ _ _ _ _ _ _ _ _ _ HC Hrev_d0 Hcall) as [(-> & -> & ->) | (Hon_d & -> & HuD1 & Hhit_d)];
      [ split; [reflexivity | split; [apply cl_unch_refl | exists (f32_z 20000); exact (conj HlD0 (or_introl (conj eq_refl eq_refl)))]]
      | destruct Hhit_d as (bs & os & X & Z & nx & ny & nz & oo & hd & -> & _ & HX & HZ & Lnx & Lny & Lnz & Loo & Hny0 & -> & Hok & HstD); inv HX; inv HZ; destruct (Hsv_d0 _ bs os Hon_d eq_refl) as [Hvbs Hne_pc];
        assert (HPd : P_dyn m (Vptr bs os) (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) by (eapply HP_d; try exact Hon_d; try reflexivity; try exact Hny0; (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvbs | intros; exact (conj Hvbs Hne_pc) | eassumption]));
        split; [reflexivity | split; [exact HuD1 | eexists; split; [cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstD); reflexivity | right; exact (conj Hon_d (conj HPd Hok))]]] ]
    | destruct Hd_res as (-> & HuD1 & h_dyn & HlD1 & Hdyn_spec) ] end.
  match type of HlD1 with Mem.loadv _ ?m1 _ = _ =>
    assert (HuM1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m1) by (eapply cl_unch_trans; [exact HuM0 | eapply cl_unch_weaken; [exact HuD1 | intros b _ [Hv _] _ ->; exact (HnvD Hv)]]);
    assert (HuB1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m1) by (eapply cl_unch_trans; [exact HuB0 | eapply cl_unch_weaken; [exact HuD1 | intros b _ [Hv _] _ ->; exact (HnvD Hv)]]);
    assert (HlH1 : Mem.loadv Mfloat32 m1 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000))) by (eapply unchanged_on_loadv; [exact HuD1 | intros; exact HneHD | exact HlH0]);
    assert (Hld_s1 : Mem.loadv Mint32 m1 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_stat) by (eapply unchanged_on_loadv; [exact HuM1 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]) end.
  destruct (list_valid_disjoint_unchanged _ b_pc m _ sn_stat HuM1 (fun _ _ Hv Hn => conj Hv Hn) Hval_s Hdisj_s) as (Hrev_s1 & Hsv_s1); sc_part_load HC Hsym_s Hld_s1 cz cx 1; sc_call_from_list Hsym_fcl Hfd_fcl bH.
  lazymatch goal with Hcall : eval_funcall _ _ ?m1 (Internal SC.f_find_ceil_from_list) _ ?ts ?m2 ?ss |- _ =>
    assert (Hs_res : ts = E0 /\ Mem.unchanged_on (fun b _ => b <> bH) m1 m2 /\ exists hs, Mem.loadv Mfloat32 m2 (Vptr bH Ptrofs.zero) = Some (Vsingle hs) /\
      ((ss = Vnullptr /\ hs = f32_z 20000) \/ (on_list m sn_stat ss /\ P_stat m ss hs /\ ceil_height_ok_f32 (Vint (Int.repr sy)) hs)));
    [ destruct (op_find_ceil_from_list_cell_inv (fun _ s => on_list m sn_stat s) _ _ _ _ _ _ _ _ _ _ _ HC Hrev_s1 Hcall) as [(-> & -> & ->) | (Hon_s & -> & HuH2 & Hhit_s)];
      [ split; [reflexivity | split; [apply cl_unch_refl | exists (f32_z 20000); exact (conj HlH1 (or_introl (conj eq_refl eq_refl)))]]
      | destruct Hhit_s as (bs & os & X & Z & nx & ny & nz & oo & hs & -> & _ & HX & HZ & Lnx & Lny & Lnz & Loo & Hny0 & -> & Hok & HstH); inv HX; inv HZ; destruct (Hsv_s1 _ bs os Hon_s eq_refl) as [Hvbs Hne_pc];
        assert (HPs : P_stat m (Vptr bs os) (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) by (eapply HP_s; try exact Hon_s; try reflexivity; try exact Hny0; (eapply unchanged_on_loadv_rev; [exact HuM1 | exact Hvbs | intros; exact (conj Hvbs Hne_pc) | eassumption]));
        split; [reflexivity | split; [exact HuH2 | eexists; split; [cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstH); reflexivity | right; exact (conj Hon_s (conj HPs Hok))]]] ]
    | destruct Hs_res as (-> & HuH2 & h_stat & HlH2 & Hstat_spec) ] end.
  match type of HlH2 with Mem.loadv _ ?m2 _ = _ =>
    assert (HuB2 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m2) by (eapply cl_unch_trans; [exact HuB1 | eapply cl_unch_weaken; [exact HuH2 | intros b _ [Hv _] _ ->; exact (HnvH Hv)]]);
    assert (HlD2 : Mem.loadv Mfloat32 m2 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn)) by (eapply unchanged_on_loadv; [exact HuH2 | intros; exact (not_eq_sym HneHD) | exact HlD1]) end.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'7 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
      eapply exec_height_merge in Hm; [destruct Hm as (_ & Ho & _); contradiction | exact HneHD | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | rewrite PTree.gss; reflexivity | cl_ptree_lookup; reflexivity | exact HlH2 | exact HlD2] end] end.
  lazymatch goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ Out_normal, Ht2 : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Ederef _ _) _) _) _ _ _ _ |- _ =>
    eapply exec_height_merge in Hm; [destruct Hm as (-> & _ & HuMg & Hmg_res & HleMg) | exact HneHD | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | rewrite PTree.gss; reflexivity | cl_ptree_lookup; reflexivity | exact HlH2 | exact HlD2]; inv_sseq Ht2 end.
  lazymatch type of Hmg_res with (Mem.loadv _ ?mMg _ = _ /\ ?leMg ! _ = _) \/ _ =>
    assert (Hfin : exists s_ret h_ret, ((s_ret = Vnullptr /\ h_ret = f32_z 20000) \/ (on_list m sn_stat s_ret /\ P_stat m s_ret h_ret /\ ceil_height_ok_f32 (Vint (Int.repr sy)) h_ret) \/ (on_list m sn_dyn s_ret /\ P_dyn m s_ret h_ret /\ ceil_height_ok_f32 (Vint (Int.repr sy)) h_ret)) /\ Mem.loadv Mfloat32 mMg (Vptr bH Ptrofs.zero) = Some (Vsingle h_ret) /\ leMg ! SC._ceil = Some s_ret)
      by (destruct Hmg_res as [[Hl Hf] | [Hl Hf]]; [eexists _, h_stat; split; [destruct Hstat_spec as [Hsp0 | Hsp1]; [left; exact Hsp0 | right; left; exact Hsp1] | split; [exact Hl | exact Hf]] | eexists _, h_dyn; split; [destruct Hdyn_spec as [Hsp0 | Hsp1]; [left; exact Hsp0 | right; right; exact Hsp1] | split; [exact Hl | exact Hf]]]) end.
  destruct Hfin as (s_ret & h_ret & Hret_spec & HlH_mg & Hcl_mg).
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal, Ht3 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Ha; sc_inv_e; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; sc_inv_e end;
    lazymatch goal with E : _ ! SC._pceil = Some (Vptr _ _) |- _ => rewrite HleMg in E by cl_ident_neq; sc_ptree_in E; injection E as <- <- end;
    lazymatch goal with E : _ ! SC._ceil = Some _ |- _ => rewrite Hcl_mg in E; injection E as <- end;
    lazymatch goal with Hcs : Cop.sem_cast s_ret _ _ _ = Some _ |- _ => cbn [typeof] in Hcs; apply cast_ptr_same in Hcs; subst end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => sc_assign_val Has; lazymatch goal with Hst : Mem.storev Mint32 _ (Vptr b_pc o_pc) s_ret = Some ?m_pc |- _ => rename Hst into HstPC; rename m_pc into mPC end end;
    inv Ht3; [| lazymatch goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => pose proof (fun He0 => exec_gNumCalls_inc _ _ _ _ SC._ceil SC._t'6 _ _ _ _ He0 Hnc) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (_ & Ho & _); contradiction end] end.
  lazymatch goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ Out_normal, Hret : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) (Sreturn _)) _ _ _ _ |- _ =>
    pose proof (fun He0 => exec_gNumCalls_inc _ _ _ _ SC._ceil SC._t'6 _ _ _ _ He0 Hnc) as Hres; destruct (Hres ltac:(cl_ptree_lookup; reflexivity)) as (-> & _ & b_nc & Hsym_nc & HuNC); clear Hres; inv_sseq Hret;
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'5 _) _ _ _ Out_normal, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hs; inv Hr; sc_inv_e; lazymatch goal with E : _ ! SC._t'5 = Some _ |- _ => rewrite PTree.gss in E; inv E end;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
        inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! _ = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <- end end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => sc_deref_val Hd end end end end.
  assert (Hne_nc_H : b_nc <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym_nc))).
  lazymatch type of HuNC with Mem.unchanged_on _ mPC ?mNC =>
    assert (HlH_nc : Mem.loadv Mfloat32 mNC (Vptr bH Ptrofs.zero) = Some (Vsingle h_ret)) by (eapply unchanged_on_loadv; [exact HuNC | intros; exact (not_eq_sym Hne_nc_H) | cbn [Mem.storev Mem.loadv] in *; rewrite (cl_load_store_ne _ _ _ _ _ _ _ _ _ HstPC) by (left; exact HneHpc); exact HlH_mg]) end.
  match goal with L1 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some ?v1 |- _ => is_var v1; rewrite HlH_nc in L1; inv L1 end.
  lazymatch goal with Horv : outcome_result_value (Out_return _) _ _ _ |- _ => inv Horv end;
  repeat match goal with Hcs : Cop.sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn [typeof fn_return SC.f_find_ceil Cop.sem_cast Cop.classify_cast tfloat] in Hcs; inv Hcs end.
  lazymatch goal with Hfl : Mem.free_list ?mm (blocks_of_env _ _) = Some m' |- _ => first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl ]; rename Hfl into Hfree end.
  assert (HuAll : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m').
  { match type of Hfree with Mem.free_list _ [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      eapply (free_two_fresh_unchanged_gen _ _ mB _ _ b1 b2); [intros b _ [Hv _]; exact Hv | assumption | assumption | eapply cl_unch_weaken; [exact HuAB | intros b _ [Hv _] _; exact Hv] | | exact Hfree] end.
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuB2 | intros b _ [Hv [Hne _]] _; exact (conj Hv Hne)] |]; eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuMg | intros b _ [Hv _] _ ->; exact (HnvH Hv)] |]; eapply cl_unch_trans; [eapply cl_store_unch_other; [exact HstPC | intros _ _ [_ [Hne _]]; exact (Hne eq_refl)] |]; eapply cl_unch_weaken; [exact HuNC | intros b _ [_ [_ Hall]] _ ->; exact (Hall _ Hsym_nc eq_refl)]. }
  split; [cbn [Eapp E0]; reflexivity | split; [| exact HuAll]]; exists sy, s_ret, h_ret; split; [exact Hsy | split; [exact Hiny | split; [reflexivity | split; [| exact Hret_spec]]]];
  assert (Hlr : Val.load_result Mint32 s_ret = s_ret) by (destruct Hret_spec as [[-> _] | [[Hon _] | [Hon _]]]; [reflexivity | exact (on_list_load_result _ _ _ Hon) | exact (on_list_load_result _ _ _ Hon)]);
  assert (Hpc1 : Mem.loadv Mptr mPC (Vptr b_pc o_pc) = Some s_ret) by (cbn [Mptr Archi.ptr64 Mem.loadv Mem.storev] in HstPC |- *; rewrite (cl_load_store_eq _ _ _ _ _ _ HstPC), Hlr; reflexivity);
  lazymatch type of HuNC with Mem.unchanged_on _ mPC ?mNC =>
    assert (Hpc2 : Mem.loadv Mptr mNC (Vptr b_pc o_pc) = Some s_ret) by (eapply unchanged_on_loadv; [exact HuNC | intros; exact (Hne_pcnc _ Hsym_nc) | exact Hpc1]);
    match type of Hfree with Mem.free_list mNC [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      cbn [Mem.free_list] in Hfree; destruct (Mem.free mNC b1 0 4) as [mF1|] eqn:HF1; [| discriminate]; destruct (Mem.free mF1 b2 0 4) as [mF2|] eqn:HF2; [| discriminate]; inv Hfree;
      eapply unchanged_on_loadv; [eapply (Mem.free_unchanged_on (fun b _ => b <> b2)); [exact HF2 | intros ? _ Hne; exact (Hne eq_refl)] | intros; intro Heq; subst; first [exact (HneHpc eq_refl) | exact (HneDpc eq_refl)] | eapply unchanged_on_loadv; [eapply (Mem.free_unchanged_on (fun b _ => b <> b1)); [exact HF1 | intros ? _ Hne; exact (Hne eq_refl)] | intros; intro Heq; subst; first [exact (HneHpc eq_refl) | exact (HneDpc eq_refl)] | exact Hpc2]] end end.
Qed.
(* 2. 70-TU Tunnel Airlock Ceiling Seal (`4638 <= sx <= 5662, -700 <= sz <= -669`) *)
Theorem op_core70_find_ceil_tunnel_airlock :
  forall lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_full_70 lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pc ->
    f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz -> 4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn -> Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pc <> b_dyn -> b_pc <> b_stat -> (forall b_nc, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc -> b_pc <> b_nc) ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pc m sn_stat -> cell_tunnel_ceil_plane_sound (point_cell_index sx) (point_cell_index sz) m sn_stat sx sz ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil) [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
    tr = E0 /\ (exists s_ret h, vres = Vsingle h /\ Mem.loadv Mptr m' (Vptr b_pc o_pc) = Some s_ret /\
      ((s_ret = Vnullptr /\ h = f32_z 20000) \/ (is_finite 24 128 h = true /\ (B2R 24 128 h - 160 < -3712)%R /\ (-3712 < -3116)%R))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres
         H70 Hgv Hvb Hsx Hsz Hrx_t Hrz_t Hsym_d Hsym_s Hne_d Hne_s Hne_nc Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  destruct (tunnel_airlock_maps_to_cells_12_7_and_13_7 sx sz Hrx_t Hrz_t) as [Hcx123 Hcz7].
  assert (Hcell : is_tunnel_airlock_cell (point_cell_index sx) (point_cell_index sz) = true) by (unfold is_tunnel_airlock_cell; rewrite Hcz7; destruct Hcx123 as [-> | ->]; reflexivity).
  set (P_seal := fun (_ : mem) (_ : val) (h : float32) => is_finite 24 128 h = true /\ (B2R 24 128 h - 160 < -3712)%R /\ (-3712 < -3116)%R).
  assert (HP_s : forall s bs os nx ny nz oo, on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) -> Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false -> P_seal m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0; destruct (Hsound s Hon) as (t & Hin & Hcl & Htic & Hsub & _ & Hpl); destruct (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) as (Hfin & Hm_pl & Hl_pl);
    pose proof (tunnel_airlock_subroof_ceils_classified _ _ t Hcell Hin Hcl Htic Hsub) as Hta; destruct (tunnel_airlock_ceils_seal_submerged t Hta) as [[Hm Hmb] | [Hl (Hmax & _ & _)]].
    - destruct (Hm_pl Hm) as [Hxb Hle]; assert (HzR : (-700 <= IZR sz <= -669)%R) by (split; [change (-700)%R with (IZR (-700)); apply IZR_le; lia | change (-669)%R with (IZR (-669)); apply IZR_le; lia]); pose proof (Hmb (IZR sx) (IZR sz) Hxb HzR); unfold P_seal; split; [exact Hfin | lra].
    - pose proof (Hl_pl Hl) as Hle; assert (HmaxR : (IZR (tri_max_y t) - 160 <= -4050)%R) by (pose proof (IZR_le _ _ Hmax) as H1; rewrite minus_IZR in H1; exact H1); unfold P_seal; split; [exact Hfin | lra]. }
  destruct (op_core70_find_ceil lp P_seal (fun _ _ _ => False) m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              H70 Hgv Hvb Hsx Hsz ltac:(lia) ltac:(lia) Hsym_d Hsym_s Hne_d Hne_s Hne_nc Hld_d Hld_s (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon)) HP_s Hfun) as (Htr & (sy & s_ret & h & _ & _ & Hv & Hpc & Hcases) & Hu).
  split; [exact Htr | split; [| exact Hu]]; exists s_ret, h; split; [exact Hv | split; [exact Hpc |]]; destruct Hcases as [H0 | [(_ & Hps & _) | (_ & [] & _)]]; [left; exact H0 | right; exact Hps].
Qed.
(* 3. 70-TU `M.f_vec3f_find_ceil` Wrapper (`M.f_vec3f_find_ceil -> SC.f_find_ceil`) *)
Theorem op_core70_vec3f_find_ceil :
  forall lp m b_pos o_pos height b_pc o_pc xPos zPos tr m' vres,
    jrb_linked_full_70 lp -> Mem.valid_block m b_pos -> Mem.loadv Mfloat32 m (Vptr b_pos o_pos) = Some (Vsingle xPos) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle zPos) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal M.f_vec3f_find_ceil) [Vptr b_pos o_pos; Vsingle height; Vptr b_pc o_pc] tr m' vres ->
    exists b_fil mA mB, ~ Mem.valid_block m b_fil /\ Mem.alloc m 0 4 = (mA, b_fil) /\
      eval_funcall function_entry2 (globalenv lp) mA (Internal SC.f_find_ceil)
        [Vsingle xPos; Vsingle (Float32.add height (Float32.of_bits (Int.repr 1117782016))); Vsingle zPos; Vptr b_pc o_pc] tr mB vres /\
      Mem.free mB b_fil 0 4 = Some m'.
Proof.
  intros lp m b_pos o_pos height b_pc o_pc xPos zPos tr m' vres H70 Hvb_pos Lx Lz Hfun.
  destruct (jrb_full70_resolves_sc_fns lp H70) as (_ & _ & (b_fc & Hsym_fc & Hfd_fc) & _).
  inv Hfun; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  do 2 (lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [M.f_vec3f_find_ceil fn_vars] in Ha; inv Ha end).
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps M.f_vec3f_find_ceil fn_params] in Hb; inv Hb end.
  lazymatch goal with A : Mem.alloc m 0 _ = (?mA_, ?bf) |- _ => rename mA_ into mA, bf into b_fil, A into HA; cbn [sizeof tarray tuchar] in HA end.
  assert (Hnv : ~ Mem.valid_block m b_fil) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  assert (LxA : Mem.loadv Mfloat32 mA (Vptr b_pos o_pos) = Some (Vsingle xPos)) by (eapply unchanged_on_loadv; [eapply Mem.alloc_unchanged_on; exact HA | intros; exact I | exact Lx]).
  assert (LzA : Mem.loadv Mfloat32 mA (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle zPos)) by (eapply unchanged_on_loadv; [eapply Mem.alloc_unchanged_on; exact HA | intros; exact I | exact Lz]).
  change (1 * Z.max 0 4) with 4 in HA; lazymatch goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body M.f_vec3f_find_ceil] in Hx; inv Hx; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ _ |- _ => inv_sseq H2; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ Out_normal, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ Out_normal |- _ => inv_sseq H2 end;
    lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset M._t'2 _) _ _ _ Out_normal, Hs3 : exec_stmt _ _ _ _ _ (Sset M._t'3 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal |- _ =>
      inv Hs2; inv Hs3; inv Hc; inv Hr; sc_inv_e end end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ => inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl; sc_inv_e end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => sc_deref_val Hd end
  | E : (PTree.set _ _ _) ! M._pos = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | Hbo : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr _)) _ _ = Some _ |- _ => cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int Cop.classify_add tptr tfloat tint sizeof Archi.ptr64 ptrofs_of_int Ptrofs.of_ints Int.signed] in Hbo; inv Hbo
  end;
  assert (Eofs0 : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 0)) = Ptrofs.zero) by (vm_compute; reflexivity);
  assert (Eofs8 : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 2)) = Ptrofs.repr 8) by (vm_compute; reflexivity);
  repeat match goal with L : Mem.loadv Mfloat32 _ (Vptr _ (Ptrofs.add o_pos _)) = Some _ |- _ => first [rewrite Eofs0, Ptrofs.add_zero, LxA in L; inv L | rewrite Eofs8, LzA in L; inv L] end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar M._find_ceil _) _ |- _ => inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar M._find_ceil _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hbf end) end end;
  lazymatch goal with E : Genv.find_symbol _ M._find_ceil = Some _ |- _ => change M._find_ceil with SC._find_ceil in E; rewrite Hsym_fc in E; injection E as <-; clear E end;
  lazymatch goal with E : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfd_fc in E; injection E as <-; clear E end.
  do 4 (lazymatch goal with Hargs : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hargs end); lazymatch goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end; sc_inv_e.
  repeat match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | Hbo : Cop.sem_binary_operation _ Oadd (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ => cbn [typeof Cop.sem_binary_operation Cop.sem_add Cop.classify_add tfloat] in Hbo; injection Hbo as <-; clear Hbo
  | Hcs : Cop.sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; injection Hcs as <-; clear Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof] in Hcs; apply cast_ptr_same in Hcs; subst; clear Hcs
  end.
  lazymatch goal with E : (set_opttemp _ _ _) ! M._t'1 = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; injection E as <-; clear E end;
  lazymatch goal with Horv : outcome_result_value (Out_return _) _ _ _ |- _ => inv Horv end;
  lazymatch goal with HA_ : Mem.alloc m 0 4 = (?mA_, b_fil), Hcall : eval_funcall _ _ _ (Internal SC.f_find_ceil) _ _ ?mB ?vr, Hfl : Mem.free_list ?mB (blocks_of_env _ _) = Some m', Hcs : Cop.sem_cast ?vr _ _ _ = Some vres |- _ =>
    change (Mem.free_list mB [(b_fil, 0, 4)] = Some m') in Hfl; cbn [Mem.free_list] in Hfl; destruct (Mem.free mB b_fil 0 4) as [mF|] eqn:HF; [inv Hfl | discriminate];
    assert (Hvr_eq : vr = vres) by (destruct vr; cbn [typeof fn_return M.f_vec3f_find_ceil Cop.sem_cast Cop.classify_cast tfloat] in Hcs; try discriminate Hcs; inv Hcs; reflexivity); subst vr; exists b_fil, mA_, mB; repeat first [rewrite E0_left | rewrite E0_right]; repeat split; assumption end.
Qed.
