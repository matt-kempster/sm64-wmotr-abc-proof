(* ======================================================================= *)
(* OpTopPartitionAndObjsB.v -- 70-TU Dynamic Surface Partition Soundness   *)
(* (16x16 Envelope + Rock #33 Rejection) & Closed-Stage Block Framing      *)
(* (`reset_debug_objectinfo`, `clear_dynamic_surfaces`, `detect_object_    *)
(* collisions`, `unload_deactivated_objects`, `update_mario_platform`).    *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines, no `JRBTopAssembly`. *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith Reals List String Lia Lra PArith.BinPos.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file object_list_processor surface_load surface_collision
  platform_displacement object_collision debug spawn_object graph_node
  audio_external object_helpers level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpFull70TuCallCollapse
  OpSurfaceLoad OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpPartitionSoundness
  OpUpdateObjectsActionFrame OpTopPartitionAndObjsA.
Local Open Scope Z_scope.

(* 1. 70-TU Lifting of `OpPartitionSoundness` (16x16 Dynamic + Static Envelope) *)

Lemma po70_cenv_has_sl_ext : forall lp, jrb_linked_full_70 lp -> cenv_has_sl_ext (globalenv lp).
Proof. intros lp H70 id co Hco; exact (linkorder_genv_cenv_extends lp surface_load.prog id co (po70_LO_sl lp H70) Hco). Qed.

Lemma po70_cenv_has_sc : forall lp, jrb_linked_full_70 lp -> cenv_has_sc (globalenv lp).
Proof. intros lp H70 id co Hco; exact (linkorder_genv_cenv_extends lp surface_collision.prog id co (po70_LO_sc lp H70) Hco). Qed.

Lemma po70_cenv_has_surface_load : forall lp, jrb_linked_full_70 lp -> cenv_has_surface_load (genv_cenv (globalenv lp)).
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo_c).
  pose proof (jrb_linked_core_has_surface_load_cenv lc Hc) as ((cs & Ecs & Hfl & Hno) & (cv & Ecv & Hx & Hy) & (cn & Ecn & Hnx & Hsz)).
  pose proof (po70_LO_sl lp H70) as Hlo_sl.
  assert (Hcm : forall tid, In tid [surface_load._Surface; surface_load.__732; surface_load._SurfaceNode] ->
    exists co, (prog_comp_env surface_load.prog) ! tid = Some co /\ complete_members (prog_comp_env surface_load.prog) (co_members co) = true).
  { assert (Hchk : forallb (fun tid => match (prog_comp_env surface_load.prog) ! tid with Some co => complete_members (prog_comp_env surface_load.prog) (co_members co) | None => false end)
                     [surface_load._Surface; surface_load.__732; surface_load._SurfaceNode] = true) by (vm_compute; reflexivity).
    intros tid Hin; rewrite forallb_forall in Hchk; specialize (Hchk tid Hin); destruct ((prog_comp_env surface_load.prog) ! tid) as [co|] eqn:Ec; [exists co; auto | discriminate]. }
  assert (Hext : forall id co, (genv_cenv (globalenv lc)) ! id = Some co -> (genv_cenv (globalenv lp)) ! id = Some co)
    by (intros id co H; exact (linkorder_genv_cenv_extends lp lc id co Hlo_c H)).
  assert (Hfo : forall tid fid o, In tid [surface_load._Surface; surface_load.__732; surface_load._SurfaceNode] ->
    forall co, (genv_cenv (globalenv lc)) ! tid = Some co ->
    field_offset (genv_cenv (globalenv lc)) fid (co_members co) = OK (o, Full) ->
    field_offset (genv_cenv (globalenv lp)) fid (co_members co) = OK (o, Full)).
  { intros tid fid o Hin co Hco Hfo0; destruct (Hcm tid Hin) as (co0 & Eco0 & Hcm0).
    pose proof (linkorder_genv_cenv_extends lc surface_load.prog tid co0 (jrb_core_LO_surface_load lc Hc) Eco0) as Ec_lc.
    rewrite Hco in Ec_lc; injection Ec_lc as <-.
    rewrite (linkorder_field_offset_agree_ge lc surface_load.prog fid (co_members co) (jrb_core_LO_surface_load lc Hc) Hcm0) in Hfo0.
    rewrite (linkorder_field_offset_agree_ge lp surface_load.prog fid (co_members co) Hlo_sl Hcm0); exact Hfo0. }
  split; [exists cs; repeat split; [exact (Hext _ _ Ecs) | exact (Hfo _ _ _ (or_introl eq_refl) _ Ecs Hfl) | exact (Hfo _ _ _ (or_introl eq_refl) _ Ecs Hno)] |].
  split; [exists cv; repeat split; [exact (Hext _ _ Ecv) | exact (Hfo _ _ _ (or_intror (or_introl eq_refl)) _ Ecv Hx) | exact (Hfo _ _ _ (or_intror (or_introl eq_refl)) _ Ecv Hy)] |].
  exists cn; repeat split; [exact (Hext _ _ Ecn) | exact (Hfo _ _ _ (or_intror (or_intror (or_introl eq_refl))) _ Ecn Hnx) |].
  cbn [sizeof] in Hsz |- *; rewrite Ecn in Hsz; rewrite (Hext _ _ Ecn); exact Hsz.
Qed.

Theorem po70_sl_symbols_ready : forall lp,
  jrb_linked_full_70 lp ->
  exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
    sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc /\
    b_sp <> b_na /\ b_sp <> b_dyn /\ b_na <> b_dyn /\ b_sa <> b_dyn.
Proof.
  intros lp H70; pose proof (po70_LO_sl lp H70) as Hlo.
  Local Ltac sl_fn Hlo := eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity].
  Local Ltac sl_sy Hlo := eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity].
  assert (H1 : exists b, Genv.find_symbol (globalenv lp) surface_load._clear_spatial_partition = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_clear_spatial_partition)) by (sl_fn Hlo).
  assert (H2 : exists b, Genv.find_symbol (globalenv lp) surface_load._alloc_surface_node = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_alloc_surface_node)) by (sl_fn Hlo).
  assert (H3 : exists b, Genv.find_symbol (globalenv lp) surface_load._min_3 = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_min_3)) by (sl_fn Hlo).
  assert (H4 : exists b, Genv.find_symbol (globalenv lp) surface_load._max_3 = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_max_3)) by (sl_fn Hlo).
  assert (H5 : exists b, Genv.find_symbol (globalenv lp) surface_load._lower_cell_index = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_lower_cell_index)) by (sl_fn Hlo).
  assert (H6 : exists b, Genv.find_symbol (globalenv lp) surface_load._upper_cell_index = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_upper_cell_index)) by (sl_fn Hlo).
  assert (H7 : exists b, Genv.find_symbol (globalenv lp) surface_load._add_surface_to_cell = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_add_surface_to_cell)) by (sl_fn Hlo).
  assert (S1 : exists b, Genv.find_symbol (globalenv lp) surface_load._gTimeStopState = Some b) by (sl_sy Hlo).
  assert (S2 : exists b, Genv.find_symbol (globalenv lp) surface_load._gSurfacesAllocated = Some b) by (sl_sy Hlo).
  assert (S3 : exists b, Genv.find_symbol (globalenv lp) surface_load._sSurfaceNodePool = Some b) by (sl_sy Hlo).
  assert (S4 : exists b, Genv.find_symbol (globalenv lp) surface_load._gSurfaceNodesAllocated = Some b) by (sl_sy Hlo).
  assert (S5 : exists b, Genv.find_symbol (globalenv lp) surface_load._gDynamicSurfacePartition = Some b) by (sl_sy Hlo).
  destruct H1 as [b_clr [? ?]], H2 as [b_alloc [? ?]], H3 as [b_min3 [? ?]], H4 as [b_max3 [? ?]],
           H5 as [b_lci [? ?]], H6 as [b_uci [? ?]], H7 as [b_astc [? ?]],
           S1 as [b_ts ?], S2 as [b_sa ?], S3 as [b_sp ?], S4 as [b_na ?], S5 as [b_dyn ?].
  exists b_ts, b_sa, b_sp, b_na, b_dyn, b_clr, b_alloc, b_min3, b_max3, b_lci, b_uci, b_astc; split;
    [ constructor; try assumption; [exact (po70_cenv_has_surface_load lp H70) | exact (po70_cenv_has_sl_ext lp H70)]
    | repeat split; intro E; subst; lazymatch goal with Hx : Genv.find_symbol _ ?a = Some ?b, Hy : Genv.find_symbol _ ?c = Some ?b |- _ =>
        assert (Eab : a = c) by (eapply Genv.genv_vars_inj; [exact Hx | exact Hy]); discriminate Eab end ].
Qed.

Theorem op_full70_jrb_dynamic_partition_and_lookups :
  forall lp m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris,
    jrb_linked_full_70 lp ->
    sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) -> Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) -> Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal surface_load.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
    (* (a) Star 3 / chest cells & tunnel cell (12,7) dynamic partition = Vnullptr *)
    (forall cx0 cz0 slot0, ((5 <= cx0 <= 7 /\ 5 <= cz0 <= 6) \/ (cx0 = 12 /\ cz0 = 7)) -> 0 <= slot0 <= 2 ->
       Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) = Some Vnullptr) /\
    (* (b) Tunnel airlock (13,7) Rock #33 operationally rejected by `find_ceil_from_list` *)
    (forall sn_dyn sx yv sz ph_d tr_d m_d vr_d, 4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
       (forall s, on_list m2 sn_dyn s -> exists t, In t jrb_dynamic_static_objs_tris /\ tri_in_cell 13 7 t = true /\ tri_ny_sign_ceil t = true /\ surf_represents_tri m2 s t) ->
       eval_funcall function_entry2 (globalenv lp) m2 (Internal surface_collision.f_find_ceil_from_list) [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_d vr_d ->
       vr_d = Vnullptr /\ m_d = m2 /\ tr_d = E0) /\
    (* (c) Static Star 3 / chest floor <= -2811 < -2660 *)
    (forall sn_stat sx yv sz ph_s tr_s m_s vr_s, -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
       is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
       (forall s, on_list m2 sn_stat s -> exists t, In t jrb_area1_tris /\ tri_ny_sign_floor t = true /\ tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\ surf_represents_tri m2 s t) ->
       eval_funcall function_entry2 (globalenv lp) m2 (Internal surface_collision.f_find_floor_from_list) [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_s vr_s ->
       (vr_s = Vnullptr /\ m_s = m2 /\ tr_s = E0) \/
       (tr_s = E0 /\ exists h, Mem.storev Mfloat32 m2 ph_s (Vsingle h) = Some m_s /\ is_finite 24 128 h = true /\ (B2R 24 128 h <= -2811)%R /\ (-2811 < -2660)%R)).
Proof.
  intros lp m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         H70 Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd.
  pose proof (po70_cenv_has_sc lp H70) as Hsc; split; [| split].
  - intros cx0 cz0 slot0 Hc Hs; exact (op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null
      (globalenv lp) m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris cx0 cz0 slot0
      Hsr H1 H2 H3 H4 H5 H6 H7 H8 Hvp Hvs Hwf Hpool Hmod Hts Hts64 Hmov Hclr Hadd Hc Hs).
  - intros sn_dyn sx yv sz ph_d tr_d m_d vr_d Hsx Hsz Hdyn13 Hfc.
    exact (op_find_ceil_from_list_rejects_rock33_in_tunnel (globalenv lp) m2 sn_dyn sx yv sz ph_d tr_d m_d vr_d Hsc Hsx Hsz Hdyn13 Hfc).
  - intros sn_stat sx yv sz ph_s tr_s m_s vr_s Hsx Hsz Hcell Hstat Hfc.
    assert (Hstat' : forall s, on_list m2 sn_stat s ->
      exists t, (In t jrb_area1_tris /\ tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true) /\ tri_verts_in_8192 t /\ tri_ny_sign_floor t = true /\ surf_represents_tri m2 s t)
      by (intros s Hs; destruct (Hstat s Hs) as (t & Hin & Hfl & Htic & Hrep); exists t; repeat split; try assumption; exact (jrb_area1_all_in_8192 t Hin)).
    destruct (op_find_floor_from_list_with_edges _ (globalenv lp) m2 sn_stat sx yv sz ph_s tr_s m_s vr_s Hsc ltac:(lia) ltac:(lia) Hstat' Hfc)
      as [Hm | (Ht & th & h & [Hin Htic] & _ & Hfl & _ & Hfin & _ & _ & _ & [_ Hhi] & Hst & _)]; [left; exact Hm |].
    right; split; [exact Ht |].
    pose proof (star3_chest_cells_all1219_floors_le_neg2812 _ _ th Hcell (jrb_area1_sub_all1219 th Hin) Hfl Htic) as Hmaxy.
    assert (HmaxR : (IZR (tri_max_y th) <= -2812)%R) by (change (-2812)%R with (IZR (-2812)); apply IZR_le; exact Hmaxy).
    exists h; repeat split; try assumption; lra.
Qed.

  (* 2. Generic Closed-Set Block Framing Engine *)

Local Lemma po_sep_el : forall (ge : genv) id0 b0 e le m al tys va,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  eval_exprlist ge e le m al tys va -> exprlist_no_var id0 al = true -> Forall (val_no_blk b0) va.
Proof.
  intros ge id0 b0 e le m al tys va Hsym He Hle Hm Hex; induction Hex; intro Hnv; [constructor |].
  cbn in Hnv; apply andb_prop in Hnv as [H1 H2]; constructor;
    [eapply osr_sem_cast_no_blk; [exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ H H1) | exact H0] | exact (IHHex H2)].
Qed.

Local Lemma po_sep_sel : forall id0 oids n ls,
  ls_sep_ok id0 oids ls = true -> stmt_sep_ok id0 oids (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hs : forall id0 oids l, ls_sep_ok id0 oids l = true -> stmt_sep_ok id0 oids (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros id0 oids n ls H; apply Hs; unfold select_switch.
  assert (Hc : forall l, ls_sep_ok id0 oids l = true -> ls_sep_ok id0 oids (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_sep_ok id0 oids l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
        destruct oz as [z|]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc]).
  destruct (Hc ls H); destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma po_assign_unch_b : forall (ge : genv) b0 ty m loc ofs bf v m', loc <> b0 -> assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Ha; inv Ha;
  [ eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
  | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
  | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
    eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ].
Qed.

Local Lemma po_alloc_unch_b : forall (ge : genv) b0 e m vars e' m', Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof. induction 2; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact H0 | apply IHalloc_variables; eapply Mem.valid_block_alloc; eassumption]]. Qed.

Local Lemma po_free_unch_b : forall b0 l m m', (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)] | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr]].
Qed.

Local Lemma po_alloc_disj : forall (ge : genv) ids e m vars e' m',
  (forall id, In id ids -> e ! id = None) ->
  forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) vars = true ->
  alloc_variables ge e m vars e' m' -> forall id, In id ids -> e' ! id = None.
Proof.
  intros ge ids e m vars e' m' He Hv Hal; revert He Hv; induction Hal; intros He Hv id0 Hin; [exact (He id0 Hin) |].
  cbn in Hv; apply andb_prop in Hv as [H1 H2]; apply IHHal; [| exact H2 | exact Hin].
  intros k Hk; destruct (peq k id) as [-> | Hne]; [apply negb_true_iff in H1; exfalso; eapply diff_false_true; rewrite <- H1; apply existsb_exists; exists id; split; [exact Hk | apply Pos.eqb_refl] | rewrite PTree.gso by exact Hne; exact (He k Hk)].
Qed.

Theorem po70_closed_set_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) (ids : list ident) (Pcall : fundef -> Prop),
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fid, In fid ids -> exists bf fd, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct_ptr ge bf = Some fd /\ Pcall fd) ->
    (forall fn, Pcall (Internal fn) -> stmt_sep_ok id0 (Some ids) (fn_body fn) = true /\ forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) (fn_vars fn) = true) ->
    (forall ef ta tr cc va m t vr m', Pcall (External ef ta tr cc) -> external_call ef ge va m t vr m' ->
       Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
       Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m') ->
    forall fd va m t m' vr, Pcall fd -> eval_funcall function_entry2 ge m fd va t m' vr ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 b0 ids Pcall Hsym Hres Hfn Hext.
  set (Ps := fun e le m s (_ : trace) le' m' out => stmt_sep_ok id0 (Some ids) s = true ->
    (forall id, In id ids -> e ! id = None) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  set (Pf := fun m fd va (_ : trace) m' vr => Pcall fd -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hm : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> Pf m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge Ps Pf); subst Ps Pf; cbn beta; try solve [intros; refine (conj _ (conj _ (conj _ (conj I (Mem.unchanged_on_refl _ _))))); assumption].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hok _ Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2].
      pose proof (proj2 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ _ _ Hl H1) as Hne.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm']; exact (conj Hv' (conj Hm' (conj Hle (conj I (po_assign_unch_b _ _ _ _ _ _ _ _ _ Hne Ha))))).
    - intros e le m id a v Hex Hok _ Hvb Hm He Hle; cbn in Hok; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hok) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| exact (conj I (Mem.unchanged_on_refl _ _))]]]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va f t m' vr Hty Hev Hal Hff _ _ IH Hok Hdisj Hvb Hm He Hle; destruct a; cbn [stmt_sep_ok] in Hok; try discriminate.
      lazymatch type of Hok with match ?ty with _ => _ end = true => destruct ty; try discriminate end; apply andb_prop in Hok as [Hinb Halok]; destruct (proj1 (existsb_exists _ _) Hinb) as [fid [Hfin Eeq]]; apply Pos.eqb_eq in Eeq; subst fid.
      destruct (Hres _ Hfin) as (bf & fd0 & Hsf & Hff0 & Hpc).
      inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite (Hdisj _ Hfin) in *; discriminate | rewrite Hsf in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (cbn in *; discriminate); cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]; rewrite Hff0 in Hff; inv Hff end.
      destruct (IH Hpc Hvb Hm (po_sep_el _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Halok)) as (Hv' & Hm' & Hvr & Hu).
      split; [exact Hv' | split; [exact Hm' | split; [| exact (conj I Hu)]]]; destruct oid as [id1|]; cbn [set_opttemp]; [| exact Hle];
      intros k v0 Eg; destruct (peq k id1) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros; cbn in *; discriminate.
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hok Hd Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (IH1 H1 Hd Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 H2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2);
      exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hok Hd Hvb Hm He Hle; cbn in Hok; exact (IH (proj1 (andb_prop _ _ Hok)) Hd Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hok Hd Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H12 H3]; apply andb_prop in H12 as [_ H2]; destruct b; [exact (IH H2 Hd Hvb Hm He Hle) | exact (IH H3 Hd Hvb Hm He Hle)].
    - intros e le m a v Hex Hok _ Hvb Hm He Hle; cbn in Hok; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hok) (Mem.unchanged_on_refl _ _))))).
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hok Hd Hvb Hm He Hle; cbn in Hok; destruct (IH (proj1 (andb_prop _ _ Hok)) Hd Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hstop; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hok Hd Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (IH1 H1 Hd Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 H2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2);
      split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hstop; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hok Hd Hvb Hm He Hle; pose proof (andb_prop _ _ Hok) as [H1 H2];
      destruct (IH1 H1 Hd Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 H2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 Hok Hd Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m a t v n sl le' m' out _ _ _ IH Hok Hd Hvb Hm He Hle; cbn in Hok;
      destruct (IH (po_sep_sel _ _ n sl (proj2 (andb_prop _ _ Hok))) Hd Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1);
      split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m f va t e le1 le2 m1 m2 out vr m3 Hfe _ IH Horv Hfr Hpc Hvb Hm Hfa; inv Hfe; destruct (Hfn f Hpc) as [Hsep Hvd];
      lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps _ _ _ = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        pose proof (po_alloc_disj ge ids empty_env m (fn_vars f) e m1 (fun id _ => PTree.gempty (block * type) id) Hvd Hal) as Hd1;
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Hsep Hd1 Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ (po_alloc_unch_b _ _ _ _ _ _ _ Hvb Hal) (Mem.unchanged_on_trans _ _ _ _ Hu2 (po_free_unch_b _ _ _ _ Hbl Hfr))))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vr; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vr; exact I ] end.
    - intros m ef ta tr cc va t vr m' Hec Hpc Hvb Hm Hfa; exact (Hext _ _ _ _ _ _ _ _ _ Hpc Hec Hvb Hm Hfa). }
  intros fd va m t m' vr Hpc Hfc Hvb Hnb Hfa; exact (Hm _ _ _ _ _ _ Hfc Hpc Hvb Hnb Hfa).
Qed.

(* 3. Exhaustive 5-Stage Non-Mario Framing Proofs on `jrb_linked_full_70 lp` *)

Definition po_protected_7 : list ident :=
  [ object_list_processor._gMarioStates; save_file._gSaveBuffer; area._gCurrSaveFileNum;
    area._gCurrCourseNum; area._gCurrLevelNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera ].
Definition po_protected_6 : list ident :=
  [ object_list_processor._gMarioStates; save_file._gSaveBuffer; area._gCurrSaveFileNum;
    area._gCurrCourseNum; area._gCurrLevelNum; area._gCurrAreaIndex ].

Definition po_rdo_fns : list (ident * function) :=
  [ (debug._reset_debug_objectinfo, debug.f_reset_debug_objectinfo);
    (debug._set_print_state_info, debug.f_set_print_state_info);
    (debug._update_debug_dpadmask, debug.f_update_debug_dpadmask) ].
Definition po_cds_fns : list (ident * function) :=
  [ (surface_load._clear_dynamic_surfaces, surface_load.f_clear_dynamic_surfaces);
    (surface_load._clear_spatial_partition, surface_load.f_clear_spatial_partition) ].
Definition po_doc_fns : list (ident * function) :=
  [ (object_collision._detect_object_collisions, object_collision.f_detect_object_collisions);
    (object_collision._clear_object_collision, object_collision.f_clear_object_collision);
    (object_collision._check_player_object_collision, object_collision.f_check_player_object_collision);
    (object_collision._check_destructive_object_collision, object_collision.f_check_destructive_object_collision);
    (object_collision._check_pushable_object_collision, object_collision.f_check_pushable_object_collision);
    (object_collision._check_collision_in_list, object_collision.f_check_collision_in_list);
    (object_collision._detect_object_hitbox_overlap, object_collision.f_detect_object_hitbox_overlap);
    (object_collision._detect_object_hurtbox_overlap, object_collision.f_detect_object_hurtbox_overlap) ].
Definition po_udo_fns : list (ident * function) :=
  (object_list_processor._unload_deactivated_objects, object_list_processor.f_unload_deactivated_objects) ::
  [ (object_list_processor._unload_deactivated_objects_in_list, object_list_processor.f_unload_deactivated_objects_in_list);
    (object_list_processor._set_object_respawn_info_bits, object_list_processor.f_set_object_respawn_info_bits);
    (spawn_object._unload_object, spawn_object.f_unload_object);
    (spawn_object._deallocate_object, spawn_object.f_deallocate_object);
    (graph_node._geo_add_child, graph_node.f_geo_add_child);
    (graph_node._geo_remove_child, graph_node.f_geo_remove_child);
    (audio_external._stop_sounds_from_source, audio_external.f_stop_sounds_from_source);
    (audio_external._update_background_music_after_sound, audio_external.f_update_background_music_after_sound);
    (audio_external._begin_background_music_fade, audio_external.f_begin_background_music_fade);
    (audio_external._seq_player_fade_to_normal_volume, audio_external.f_seq_player_fade_to_normal_volume);
    (audio_external._seq_player_fade_to_target_volume, audio_external.f_seq_player_fade_to_target_volume) ].
Definition po_ump_fns : list (ident * function) :=
  [ (platform_displacement._update_mario_platform, platform_displacement.f_update_mario_platform);
    (surface_collision._find_floor, surface_collision.f_find_floor);
    (surface_collision._find_floor_from_list, surface_collision.f_find_floor_from_list);
    (object_helpers._absf, object_helpers.f_absf) ].

Definition po_fn_ok (id0 : ident) (ids : list ident) (f : function) : bool :=
  stmt_sep_ok id0 (Some ids) (fn_body f) && forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) (fn_vars f).

Theorem po70_5stages_closed_sep_ok :
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (map fst po_rdo_fns) (snd nf)) po_rdo_fns) po_protected_7 = true /\
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (map fst po_cds_fns) (snd nf)) po_cds_fns) po_protected_7 = true /\
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (object_collision._sqrtf :: map fst po_doc_fns) (snd nf)) po_doc_fns) po_protected_7 = true /\
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (map fst po_udo_fns) (snd nf)) po_udo_fns) po_protected_7 = true /\
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (map fst po_ump_fns) (snd nf)) po_ump_fns) po_protected_6 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Ltac po_close_noext fns Hchk Hres id0 b0 m m' vr Hsym Hfc Hvb Hm :=
  let Pcall := fresh "Pc" in set (Pcall := fun fd : fundef => exists fn fid, fd = Internal fn /\ In (fid, fn) fns);
  eapply (po70_closed_set_preserves_block _ id0 b0 (map fst fns) Pcall Hsym);
  [ intros fid Hin_f; apply in_map_iff in Hin_f as ([id1 fn1] & E1 & Hin1); cbn in E1; subst id1;
    destruct (Hres fid fn1 Hin1) as (bf & Hs & Hf); exists bf, (Internal fn1); repeat split; try assumption; eexists _, _; split; [reflexivity | exact Hin1]
  | intros fn (fn0 & fid & E0 & Hin0); inv E0; rewrite forallb_forall in Hchk; pose proof (Hchk id0 ltac:(assumption)) as H1; rewrite forallb_forall in H1; exact (andb_prop _ _ (H1 (fid, fn0) Hin0))
  | intros ? ? ? ? ? ? ? ? ? (fn0 & ? & E0 & _); discriminate E0
  | eexists _, _; split; [reflexivity | left; reflexivity]
  | exact Hfc | exact Hvb | exact Hm | constructor ].

Theorem op_full70_rdo_cds_udo_ump_preserve_blocks :
  forall lp id0 b0 m t m' vr, jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
    ((In id0 po_protected_7 /\ eval_funcall function_entry2 (globalenv lp) m (Internal debug.f_reset_debug_objectinfo) nil t m' vr) \/
     (In id0 po_protected_7 /\ eval_funcall function_entry2 (globalenv lp) m (Internal surface_load.f_clear_dynamic_surfaces) nil t m' vr) \/
     (In id0 po_protected_7 /\ eval_funcall function_entry2 (globalenv lp) m (Internal object_list_processor.f_unload_deactivated_objects) nil t m' vr) \/
     (In id0 po_protected_6 /\ eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_update_mario_platform) nil t m' vr)) ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp id0 b0 m t m' vr H70 Hsym Hvb Hm Hc; destruct po70_5stages_closed_sep_ok as (Hrdo & Hcds & _ & Hudo & Hump).
  Local Ltac res_from L := eapply linkorder_resolves_funct; [exact L | vm_compute; reflexivity].
  destruct Hc as [[Hin Hfc] | [[Hin Hfc] | [[Hin Hfc] | [Hin Hfc]]]].
  - assert (Hr : forall fid fn, In (fid, fn) po_rdo_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
      by (pose proof (po70_LO_debug lp H70) as L; intros fid fn H; repeat (destruct H as [E | H]; [inv E; res_from L |]); contradiction).
    destruct (ltac:(po_close_noext po_rdo_fns Hrdo Hr id0 b0 m m' vr Hsym Hfc Hvb Hm) : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m') as (A & B & _ & C); exact (conj A (conj B C)).
  - assert (Hr : forall fid fn, In (fid, fn) po_cds_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
      by (pose proof (po70_LO_sl lp H70) as L; intros fid fn H; repeat (destruct H as [E | H]; [inv E; res_from L |]); contradiction).
    destruct (ltac:(po_close_noext po_cds_fns Hcds Hr id0 b0 m m' vr Hsym Hfc Hvb Hm) : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m') as (A & B & _ & C); exact (conj A (conj B C)).
  - assert (Hr : forall fid fn, In (fid, fn) po_udo_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)).
    { pose proof (po70_LO_olp lp H70) as Lo; pose proof (po70_udo_11_resolved lp H70) as H11; intros fid fn [E | H]; [inv E; res_from Lo | exact (H11 fid fn H)]. }
    destruct (ltac:(po_close_noext po_udo_fns Hudo Hr id0 b0 m m' vr Hsym Hfc Hvb Hm) : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m') as (A & B & _ & C); exact (conj A (conj B C)).
  - assert (Hr : forall fid fn, In (fid, fn) po_ump_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
      by (pose proof (po70_LO_pd lp H70) as L1; pose proof (po70_LO_sc lp H70) as L2; pose proof (po70_LO_oh lp H70) as L3; intros fid fn H; repeat (destruct H as [E | H]; [inv E; first [res_from L1 | res_from L2 | res_from L3] |]); contradiction).
    destruct (ltac:(po_close_noext po_ump_fns Hump Hr id0 b0 m m' vr Hsym Hfc Hvb Hm) : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m') as (A & B & _ & C); exact (conj A (conj B C)).
Qed.

Theorem op_full70_doc_preserves_blocks :
  forall lp b_save bm b_pool id0 b0 m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 -> In id0 po_protected_7 ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_detect_object_collisions) nil t m' vr ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 m t m' vr H70 (_ & _ & Hsq & _) Hsym Hin Hvb Hm Hfc.
  destruct po70_5stages_closed_sep_ok as (_ & _ & Hdoc & _ & _); pose proof (po70_LO_oc lp H70) as Loc.
  pose (sq_ef := EF_external "sqrtf"%string (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default)).
  assert (Hsq_r : exists b, Genv.find_symbol (globalenv lp) object_collision._sqrtf = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (External sq_ef (tfloat :: nil) tfloat cc_default)).
  { destruct Loc as [Hlo_a _]. Local Transparent Linker_program Linker_def Linker_fundef.
    assert (Hd : (prog_defmap object_collision.prog) ! object_collision._sqrtf = Some (Gfun (External sq_ef (tfloat :: nil) tfloat cc_default))) by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo_a Hd) as (gd' & Hgd' & Hlo_g); destruct gd' as [[f_i | ef ta tr cc] |]; [| | inv Hlo_g].
    - exfalso; assert (Hno_sq : forallb (fun q => forallb (fun ig => match ig with (id, Gfun (Internal _)) => negb (Pos.eqb id object_collision._sqrtf) | _ => true end) (prog_defs q)) jrb_full_tus = true) by (vm_compute; reflexivity);
      rewrite forallb_forall in Hno_sq;
      destruct (link_chain_internal_origin _ _ _ _ _ H70 Hgd') as [Hmi | (q0 & Hq0 & Hdm0)];
        [ pose proof (Hno_sq mario.prog ltac:(unfold jrb_full_tus; apply in_or_app; left; left; reflexivity)) as Hm1; rewrite forallb_forall in Hm1; specialize (Hm1 _ (in_prog_defmap _ _ Hmi)); cbn in Hm1; discriminate |].
      apply in_app_or in Hq0 as [Hc | Ht].
      + pose proof (Hno_sq q0 ltac:(unfold jrb_full_tus; apply in_or_app; left; right; exact Hc)) as H1; rewrite forallb_forall in H1; specialize (H1 _ (in_prog_defmap _ _ Hdm0)); cbn in H1; discriminate.
      + apply in_app_or in Ht as [Hng | [<- | []]].
        * pose proof (Hno_sq q0 ltac:(unfold jrb_full_tus; apply in_or_app; right; exact Hng)) as H1; rewrite forallb_forall in H1; specialize (H1 _ (in_prog_defmap _ _ Hdm0)); cbn in H1; discriminate.
        * pose proof (in_prog_defmap _ _ Hdm0) as Hl; assert (Hl0 : forallb (fun ig => match ig with (_, Gfun (Internal _)) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_compute; reflexivity);
          rewrite forallb_forall in Hl0; specialize (Hl0 _ Hl); discriminate.
    - inv Hlo_g; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end;
      destruct (proj1 (Genv.find_def_symbol _ _ _) Hgd') as (b & Hs & Hd0); exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hd0]. }
  set (Pcall := fun fd : fundef => (exists fn fid, fd = Internal fn /\ In (fid, fn) po_doc_fns) \/ fd = External sq_ef (tfloat :: nil) tfloat cc_default).
  assert (Hres : forall fid, In fid (object_collision._sqrtf :: map fst po_doc_fns) -> exists bf fd, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some fd /\ Pcall fd).
  { intros fid [<- | Hin_f]; [destruct Hsq_r as (b & Hs & Hf); exists b, (External sq_ef (tfloat :: nil) tfloat cc_default); exact (conj Hs (conj Hf (or_intror eq_refl))) |].
    apply in_map_iff in Hin_f as ([id1 fn1] & E1 & Hin1); cbn in E1; subst id1;
    assert (H1 : exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn1))
      by (revert Hin1; unfold po_doc_fns; intro H; repeat (destruct H as [E | H]; [inv E; eapply linkorder_resolves_funct; [exact Loc | vm_compute; reflexivity] |]); contradiction);
    destruct H1 as (bf & Hs & Hf); exists bf, (Internal fn1); exact (conj Hs (conj Hf (or_introl (ex_intro _ fn1 (ex_intro _ fid (conj eq_refl Hin1)))))). }
  destruct (po70_closed_set_preserves_block (globalenv lp) id0 b0 (object_collision._sqrtf :: map fst po_doc_fns) Pcall Hsym Hres
    (fun fn Hpc => match Hpc with or_introl (ex_intro _ fn0 (ex_intro _ fid (conj E0 Hin0))) =>
       eq_ind_r (fun f => stmt_sep_ok id0 (Some (object_collision._sqrtf :: map fst po_doc_fns)) (fn_body f) = true /\ forallb (fun '(id, _) => negb (existsb (Pos.eqb id) (object_collision._sqrtf :: map fst po_doc_fns))) (fn_vars f) = true)
         (andb_prop _ _ (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hdoc id0 Hin) (fid, fn0) Hin0)) (ltac:(inv E0; reflexivity))
     | or_intror E => False_ind _ ltac:(discriminate E) end)
    (fun ef ta tr cc va m0 t0 vr0 m1 Hpc Hec Hv0 Hm0 _ =>
       match Hpc with or_introl (ex_intro _ _ (ex_intro _ _ (conj E _))) => False_ind _ ltac:(discriminate E)
       | or_intror E => ltac:(inv E; destruct (Hsq _ _ _ _ _ _ Hec) as (-> & _ & [r ->] & _); exact (conj Hv0 (conj Hm0 (conj I (Mem.unchanged_on_refl _ _))))) end)
    (Internal object_collision.f_detect_object_collisions) nil m t m' vr
    (or_introl (ex_intro _ _ (ex_intro _ _ (conj eq_refl (or_introl eq_refl))))) Hfc Hvb Hm (Forall_nil _)) as (A & B & _ & C).
  exact (conj A (conj B C)).
Qed.
