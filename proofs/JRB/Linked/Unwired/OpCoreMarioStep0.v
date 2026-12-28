(* OpCoreMarioStep0.v -- 70-TU Shared `mario_step` & `mario_actions_submerged`
   Foundation: fn resolution, write-sets (`rwr`/`find_floor`/`find_ceil`/
   `apply_water_current`), `apply_gravity`, `check_ledge_grab`, & gfx-sync frame. *)
From Coq Require Import Bool ZArith Reals List Lia. Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision mario_actions_submerged.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull OpMarioStep OpQuarterStepAndPlatform OpPerformStepLoops OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpCoreSurfCollA OpCoreSurfCollC.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog mario_actions_submerged.prog prog_comp_env jrb_linked_full_70.
Module M := mario. Module MS := mario_step. Module MU := math_util. Module SC := surface_collision. Module MAS := mario_actions_submerged.

(* 1. 70-TU Step Function Resolution Bundle *)
Lemma jrb_full70_resolves_step_fns : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp MS._perform_ground_quarter_step (Internal MS.f_perform_ground_quarter_step) /\
  resolves_lp lp MS._perform_air_quarter_step (Internal MS.f_perform_air_quarter_step) /\
  resolves_lp lp MS._apply_gravity (Internal MS.f_apply_gravity) /\
  resolves_lp lp MS._should_strengthen_gravity_for_jump_ascent (Internal MS.f_should_strengthen_gravity_for_jump_ascent) /\
  resolves_lp lp MS._apply_vertical_wind (Internal MS.f_apply_vertical_wind) /\
  resolves_lp lp MS._check_ledge_grab (Internal MS.f_check_ledge_grab) /\
  resolves_lp lp M._mario_get_terrain_sound_addend (Internal M.f_mario_get_terrain_sound_addend) /\
  resolves_lp lp MU._vec3f_copy (Internal MU.f_vec3f_copy) /\
  resolves_lp lp MU._vec3f_set (Internal MU.f_vec3f_set) /\
  resolves_lp lp MU._vec3s_set (Internal MU.f_vec3s_set) /\
  resolves_lp lp MU._atan2s (Internal MU.f_atan2s) /\
  resolves_lp lp MU._atan2_lookup (Internal MU.f_atan2_lookup) /\
  resolves_lp lp MAS._perform_water_full_step (Internal MAS.f_perform_water_full_step) /\
  resolves_lp lp MAS._apply_water_current (Internal MAS.f_apply_water_current).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_mario_step lp H70) as LOms; pose proof (jrb_full70_LO_mario lp H70) as LOm;
  pose proof (jrb_full70_LO_math_util lp H70) as LOmu; pose proof (jrb_full70_LO_submerged lp H70) as LOmas;
  repeat split;
    [ eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_perform_ground_quarter_step))))]
    | eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_perform_air_quarter_step))))]
    | eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_apply_gravity))))]
    | eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_should_strengthen_gravity_for_jump_ascent))))]
    | eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_apply_vertical_wind))))]
    | eapply linkorder_resolves_funct; [exact LOms  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MS.f_check_ledge_grab))))]
    | eapply linkorder_resolves_funct; [exact LOm   | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal M.f_mario_get_terrain_sound_addend))))]
    | eapply linkorder_resolves_funct; [exact LOmu  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MU.f_vec3f_copy))))]
    | eapply linkorder_resolves_funct; [exact LOmu  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MU.f_vec3f_set))))]
    | eapply linkorder_resolves_funct; [exact LOmu  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MU.f_vec3s_set))))]
    | eapply linkorder_resolves_funct; [exact LOmu  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MU.f_atan2s))))]
    | eapply linkorder_resolves_funct; [exact LOmu  | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MU.f_atan2_lookup))))]
    | eapply linkorder_resolves_funct; [exact LOmas | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MAS.f_perform_water_full_step))))]
    | eapply linkorder_resolves_funct; [exact LOmas | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal MAS.f_apply_water_current))))] ].
Qed.

(* 2. Shared Alloc/Free Preservation Helper & 70-TU Surface-Collision Write-Sets *)

Lemma core70_alloc_vars_fresh :
  forall ge vs e0 m0 ma eb mb,
    Ple (Mem.nextblock m0) (Mem.nextblock ma) ->
    (forall id b ty, e0 ! id = Some (b, ty) -> ~ Mem.valid_block m0 b) ->
    alloc_variables ge e0 ma vs eb mb ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) ma mb /\
    (forall id b ty, eb ! id = Some (b, ty) -> ~ Mem.valid_block m0 b).
Proof.
  intros ge vs; induction vs as [| [vid vty] vr IH]; intros e0 m0 ma eb mb Hnb He0 Hal; inv Hal.
  - split; [apply cl_unch_refl | exact He0].
  - lazymatch goal with Hal1 : Mem.alloc ma 0 _ = (?m1, ?b1), Hrest : alloc_variables _ _ ?m1 vr _ _ |- _ =>
      assert (Hfr : ~ Mem.valid_block m0 b1) by (intros Hv; unfold Mem.valid_block in Hv; pose proof (Mem.alloc_result _ _ _ _ _ Hal1) as ->; unfold Plt in Hv; unfold Ple in Hnb; lia);
      assert (Hnb1 : Ple (Mem.nextblock m0) (Mem.nextblock m1)) by (eapply Ple_trans; [exact Hnb | pose proof (Mem.nextblock_alloc _ _ _ _ _ Hal1) as ->; apply Ple_succ]);
      destruct (IH (PTree.set vid (b1, vty) e0) m0 m1 eb mb Hnb1 ltac:(intros id b ty Hg; destruct (Pos.eq_dec id vid) as [-> | Hne]; [rewrite PTree.gss in Hg; inv Hg; exact Hfr | rewrite PTree.gso in Hg by exact Hne; exact (He0 _ _ _ Hg)]) Hrest) as [Hu2 He2];
      split; [eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 | exact Hu2] | exact He2] end.
Qed.

Lemma core70_alloc_free_fresh_unch :
  forall ge vars (P : block -> Z -> Prop) m e1 m1 m2 m',
    (forall b o, P b o -> Mem.valid_block m b) ->
    alloc_variables ge empty_env m vars e1 m1 ->
    Mem.unchanged_on P m1 m2 -> Mem.free_list m2 (blocks_of_env ge e1) = Some m' ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge vars P m e1 m1 m2 m' HP Hal Hu Hfr.
  destruct (core70_alloc_vars_fresh ge vars empty_env m m e1 m1 (Ple_refl _) ltac:(intros ? ? ? H; rewrite PTree.gempty in H; discriminate H) Hal) as [Hu_al Hfr_e].
  assert (Hu_fr : Mem.unchanged_on P m2 m').
  { eapply free_list_unchanged_on_pred; [exact Hfr |].
    intros b lo hi Hin o _ Hpo; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin;
    destruct Hin as [[id [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq;
    exact (Hfr_e _ _ _ (PTree.elements_complete _ _ _ Hin_e) (HP _ _ Hpo)). }
  eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al | intros ? ? H _; exact (HP _ _ H)] | eapply cl_unch_trans; [exact Hu | exact Hu_fr]].
Qed.

Theorem op_core70_fwc_writes_only :
  forall lp (P : block -> Z -> Prop) m v_cd b_nc t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    (forall b0 o0, v_cd = Vptr b0 o0 -> forall o, ~ P b0 o) -> (forall o, ~ P b_nc o) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_wall_collisions) [v_cd] t m' vres ->
    t = E0 /\ Mem.unchanged_on P m m'.
Proof.
  intros lp P m v_cd b_nc t m' vres H70 Hsym_nc Hforb_cd Hforb_nc Hfc.
  destruct (jrb_full70_resolves_sc_fns lp H70) as (_&_&_&_&_&(b_fl&Hsym_fl&Hfd_fl)&_); clear H70.
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars SC.f_find_wall_collisions] in Ha; inv Ha end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_wall_collisions create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_wall_collisions) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [SC._gNumCalls] [SC._colData] [(SC._find_wall_collisions_from_list, 1%nat)] P) in Hx;
      [destruct Hx as (-> & Hu & _) | intros ? ? ? [<- | []] Hl; rewrite PTree.gempty in Hl; discriminate Hl | intros ? ? [<- | []] _ Hs o; rewrite Hsym_nc in Hs; inv Hs; exact (Hforb_nc o)
      | intros ? ? ? [<- | []] Hl o; rewrite PTree.gss in Hl; inv Hl; exact (Hforb_cd _ _ eq_refl o) | | vm_compute; reflexivity] end.
  - lazymatch goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; exact (conj eq_refl Hu).
  - intros fid idx [Heq | []]; inv Heq; split; [apply PTree.gempty |].
    intros b fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc; rewrite Hsym_fl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fl; rewrite Hfd_fl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| ? ?]]]; [discriminate | discriminate | inv Hnth; exact (op_fwcfl_writes_only _ P _ _ _ _ _ _ Hforb Hc) | inv Hc; lazymatch goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end; lazymatch goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_wall_collisions_from_list create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end].
Qed.

Theorem op_core70_rwr_writes_only :
  forall lp m b_pos o_pos offY rad b_nc t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    eval_funcall function_entry2 (globalenv lp) m (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pos /\ b <> b_nc) m m'.
Proof.
  intros lp m b_pos o_pos offY rad b_nc t m' vres H70 Hsym_nc Hfc.
  destruct (jrb_full70_resolves_sc_fns lp H70) as (_&_&_&_&(b_fwc&Hsym_fwc&Hfd_fwc)&_).
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps M.f_resolve_and_return_wall_collisions create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables (globalenv lp) empty_env m (fn_vars M.f_resolve_and_return_wall_collisions) e1 m1) by exact Hal;
    cbn [fn_vars M.f_resolve_and_return_wall_collisions] in Hal; inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal2 end end.
  rename b1 into b_cd; assert (Hfr : ~ Mem.valid_block m b_cd) by (eapply Mem.fresh_block_alloc; eassumption).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body M.f_resolve_and_return_wall_collisions) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [M._collisionData] [M._pos] [(M._find_wall_collisions, 0%nat)] (fun b _ => Mem.valid_block m b /\ b <> b_pos /\ b <> b_nc)) in Hx;
      [destruct Hx as (-> & Hu & _) | intros ? ? ? [<- | []] Hl o [Hvb _]; rewrite PTree.gss in Hl; inv Hl; exact (Hfr Hvb)
      | intros ? ? [<- | []] Hl; rewrite PTree.gss in Hl; discriminate Hl
      | intros ? ? ? [<- | []] Hl o [_ [Hne _]]; repeat (rewrite PTree.gso in Hl by cl_ident_neq); rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl)
      | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply core70_alloc_free_fresh_unch; [intros ? ? [Hv _]; exact Hv | exact Hal_c | exact Hu | eassumption]].
  - intros fid idx [Heq | []]; inv Heq; split; [rewrite PTree.gso by cl_ident_neq; apply PTree.gempty |].
    intros b fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc; change M._find_wall_collisions with SC._find_wall_collisions in Hs; rewrite Hsym_fwc in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fwc; rewrite Hfd_fwc in Hf; inv Hf.
    destruct args as [| v0 [| ? ?]]; [discriminate | inv Hnth; exact (op_core70_fwc_writes_only lp _ _ _ b_nc _ _ _ H70 Hsym_nc Hforb (fun _ H => proj2 (proj2 H) eq_refl) Hc) | inv Hc; lazymatch goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end; lazymatch goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_wall_collisions create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end].
Qed.

Theorem op_core70_find_floor_writes_only :
  forall lp m xPos yPos zPos b_pf o_pf t m' vres,
    jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor) [xPos; yPos; zPos; Vptr b_pf o_pf] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pf o_pf t m' vres H70 Hfc.
  destruct (jrb_full70_resolves_sc_fns lp H70) as (_ & (b_fl & Hsym_fl & Hfd_fl) & _); clear H70.
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_floor create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables (globalenv lp) empty_env m (fn_vars SC.f_find_floor) e1 m1) by exact Hal;
    cbn [fn_vars SC.f_find_floor] in Hal; inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2; lazymatch goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with Ha1 : Mem.alloc m _ _ = (?ma1, ?b_ht), Ha2 : Mem.alloc ?ma1 _ _ = (?ma2, ?b_dh) |- _ =>
    assert (Hfr1 : ~ Mem.valid_block m b_ht) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr2 : ~ Mem.valid_block m b_dh) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]) end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_floor) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [SC._dynamicHeight; SC._height; SC._gNumCalls; SC._gNumFindFloorMisses; SC._gFindFloorIncludeSurfaceIntangible]
              [SC._pfloor] [(SC._find_floor_from_list, 4%nat)]
              (fun b _ => Mem.valid_block m b /\ b <> b_pf /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible))) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply core70_alloc_free_fresh_unch; [intros ? ? [Hv _]; exact Hv | exact Hal_c | exact Hu | eassumption]].
  - intros id blk0 ty0 Hin Hl o [Hvb _]; destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]];
      repeat (first [rewrite PTree.gss in Hl; inv Hl; first [exact (Hfr1 Hvb) | exact (Hfr2 Hvb)] | rewrite PTree.gso in Hl by cl_ident_neq | rewrite PTree.gempty in Hl; discriminate Hl]).
  - intros id blk0 Hin Hl Hs o [_ [_ Hglb]]; destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]];
      [rewrite PTree.gss in Hl; discriminate Hl | rewrite PTree.gso in Hl by cl_ident_neq; rewrite PTree.gss in Hl; discriminate Hl | exact (proj1 (Hglb _ Hs) eq_refl) | exact (proj1 (proj2 (Hglb _ Hs)) eq_refl) | exact (proj2 (proj2 (Hglb _ Hs)) eq_refl)].
  - intros id blk0 o0 [<- | []] Hl o [_ [Hne _]]; rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl).
  - intros fid idx [Heq | []]; inv Heq; split; [repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty |].
    intros blk fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc; rewrite Hsym_fl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fl; rewrite Hfd_fl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| v2 [| v3 [| v4 [| ? ?]]]]]]; try discriminate Hnth;
      [inv Hnth; exact (op_find_floor_from_list_writes_only _ _ _ _ _ _ _ _ _ _ _ Hforb Hc)
      | inv Hc; lazymatch goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end; lazymatch goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_floor_from_list create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end].
Qed.

Theorem op_core70_find_ceil_writes_only :
  forall lp m xPos yPos zPos b_pc o_pc t m' vres,
    jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil) [xPos; yPos; zPos; Vptr b_pc o_pc] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pc o_pc t m' vres H70 Hfc.
  destruct (jrb_full70_resolves_sc_fns lp H70) as (_&_&_&(b_cl&Hsym_cl&Hfd_cl)&_); clear H70.
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_ceil create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables (globalenv lp) empty_env m (fn_vars SC.f_find_ceil) e1 m1) by exact Hal;
    cbn [fn_vars SC.f_find_ceil] in Hal; inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2; lazymatch goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with Ha1 : Mem.alloc m _ _ = (?ma1, ?b_ht), Ha2 : Mem.alloc ?ma1 _ _ = (?ma2, ?b_dh) |- _ =>
    assert (Hfr1 : ~ Mem.valid_block m b_ht) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr2 : ~ Mem.valid_block m b_dh) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]) end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_ceil) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [SC._dynamicHeight; SC._height; SC._gNumCalls] [SC._pceil] [(SC._find_ceil_from_list, 4%nat)]
              (fun b _ => Mem.valid_block m b /\ b <> b_pc /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls))) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply core70_alloc_free_fresh_unch; [intros ? ? [Hv _]; exact Hv | exact Hal_c | exact Hu | eassumption]].
  - intros id blk0 ty0 Hin Hl o [Hvb _]; destruct Hin as [<- | [<- | [<- | []]]];
      repeat (first [rewrite PTree.gss in Hl; inv Hl; first [exact (Hfr1 Hvb) | exact (Hfr2 Hvb)] | rewrite PTree.gso in Hl by cl_ident_neq | rewrite PTree.gempty in Hl; discriminate Hl]).
  - intros id blk0 Hin Hl Hs o [_ [_ Hglb]]; destruct Hin as [<- | [<- | [<- | []]]];
      [rewrite PTree.gss in Hl; discriminate Hl | rewrite PTree.gso in Hl by cl_ident_neq; rewrite PTree.gss in Hl; discriminate Hl | exact (Hglb _ Hs eq_refl)].
  - intros id blk0 o0 [<- | []] Hl o [_ [Hne _]]; rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl).
  - intros fid idx [Heq | []]; inv Heq; split; [repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty |].
    intros blk fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc; rewrite Hsym_cl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_cl; rewrite Hfd_cl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| v2 [| v3 [| v4 [| ? ?]]]]]]; try discriminate Hnth;
      [inv Hnth; exact (op_find_ceil_from_list_writes_only _ _ _ _ _ _ _ _ _ _ _ Hforb Hc)
      | inv Hc; lazymatch goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end; lazymatch goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps SC.f_find_ceil_from_list create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end].
Qed.

(* 3. 70-TU `apply_gravity`, `check_ledge_grab` (vy > 0), & `atan2s` *)
Theorem op_core70_apply_gravity_default :
  forall lp m0 bm act flags input vy t m1 vres,
    jrb_linked_full_70 lp ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) -> Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) -> Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    act <> Int.repr c_ACT_TWIRLING -> act <> Int.repr c_ACT_SHOT_FROM_CANNON -> act <> Int.repr c_ACT_LONG_JUMP ->
    act <> Int.repr c_ACT_SLIDE_KICK -> act <> Int.repr c_ACT_BBH_ENTER_SPIN -> act <> Int.repr c_ACT_LAVA_BOOST ->
    act <> Int.repr c_ACT_FALL_AFTER_STAR_GRAB -> act <> Int.repr c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr c_ACT_FLAG_METAL_WATER) = Int.zero ->
    (Int.and act (Int.repr c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/ Float32.cmp Cgt vy f32_20 = false) ->
    (Int.and flags (Int.repr c_MARIO_WING_CAP) = Int.zero \/ Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal MS.f_apply_gravity) [Vptr bm Ptrofs.zero] t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
    Mem.load Mfloat32 m1 bm 76 = Some (Vsingle (f32_grav_step vy f32_4 f32_neg75)).
Proof.
  intros lp m0 bm act flags input vy t m1 vres H70 Hact Hfl Hin Hvy H1 H2 H3 H4 H5 H6 H7 H8 Hmw Hcj Hwc Hfc.
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&(b_sg&Hsym_sg&Hfd_sg)&_).
  eapply apply_gravity_skip_to_default; [exact (jrb_full70_cenv_has_mario_step lp H70) | exact Hact | exact Hfl | exact Hin | exact Hvy | exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7 | exact H8 | exact Hmw | exact Hcj | exact Hwc | exact Hsym_sg | exact Hfd_sg | exact Hfc].
Qed.

Theorem op_core70_check_ledge_grab_pos_vel_false :
  forall lp m0 bm vwall vipos vnpos vy t m1 vres,
    jrb_linked_full_70 lp -> Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) -> Float32.cmp Cgt vy f32_0 = true ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal MS.f_check_ledge_grab) [Vptr bm Ptrofs.zero; vwall; vipos; vnpos] t m1 vres ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m0 m1 /\ vres = Vint Int.zero.
Proof.
  intros lp m0 bm vwall vipos vnpos vy t m1 vres H70 Hvy Hgt Hfc.
  eapply eval_funcall_check_ledge_grab_pos_vel_false; [exact (jrb_full70_cenv_has_mario_step lp H70) | exact Hvy | exact Hgt | exact Hfc].
Qed.

Theorem op_core70_atan2s_pure :
  forall lp m y x t m' vres,
    jrb_linked_full_70 lp -> eval_funcall function_entry2 (globalenv lp) m (Internal MU.f_atan2s) [y; x] t m' vres -> m' = m /\ t = E0.
Proof.
  intros lp m y x t m' vres H70 Hfc; destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&(b_al&Hsym_al&Hfd_al)&_).
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MU.f_atan2s] in Ha; inv Ha end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MU.f_atan2s create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MU.f_atan2s) _ _ _ _ |- _ =>
    eapply (exec_stmt_pure_or_calls _ [MU._atan2_lookup]) in Hx; [destruct Hx as [-> ->] | | vm_compute; reflexivity] end.
  - lazymatch goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; exact (conj eq_refl eq_refl).
  - intros fid [<- | []]; split; [apply PTree.gempty | intros b fd m0 args t0 m0' vr Hs Hf Hc; rewrite Hsym_al in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_al; rewrite Hfd_al in Hf; inv Hf; exact (op_atan2_lookup_pure _ _ _ _ _ _ Hc)].
Qed.
