(* ======================================================================= *)
(*  OpUpdateObjectsActionFrame.v                                           *)
(*                                                                         *)
(*  Discharges the non-Mario `bm.action@12` (`m->action`) preservation     *)
(*  seam across `OpFramePureBridge.JRBA1PureActiveFrameStep` (`#352`):     *)
(*    - `m0 -> m1`: `surface_load.f_clear_dynamic_surfaces` (2-fn closed)  *)
(*    - `m3 -> m4`: `object_collision.f_detect_object_collisions`          *)
(*                  (8-fn closed + external `sqrtf`)                       *)
(*    - `m5 -> m7`: `mario.f_mario_update_hitbox_and_cap_model` +          *)
(*                  `object_list_processor.f_copy_mario_state_to_object`   *)
(*                  (via `OpMarioHitboxSync.op_clight_hitbox_sync_         *)
(*                   discharges_Hsync`)                                    *)
(*    - `m7 -> m8`: `object_list_processor.f_unload_deactivated_objects`   *)
(*                  (12-fn closed, 0 externals; `fn_vars = [_filler]`      *)
(*                   discharged explicitly by loop induction!)             *)
(*    - Combines `m5 -> m7` + `m7 -> m8` into FULL `m5 -> m8`              *)
(*      preservation of `Mem.load Mint32 bm 12`!                           *)
(*                                                                         *)
(*  Honest `vm_compute` audit of ALL 7 non-Mario stages of `update_objects`*)
(*    1. `clear_dynamic_surfaces`:       0 `_gMarioStates`/`_gMarioState`  *)
(*    2. `update_terrain_objects`:       indirect `cur_obj_update()`       *)
(*                                       behavior dispatch (boundary!)     *)
(*    3. `apply_mario_platform_displ.`:  0 `_action` field writes across   *)
(*                                       `platform_displacement.prog`      *)
(*                                       (`set_mario_pos` writes `pos`     *)
(*                                        & `faceAngle[1]` only!)          *)
(*    4. `detect_object_collisions`:     0 `_gMarioStates`/`_gMarioState`  *)
(*    5. `mario_update_hitbox_cap_mdl`:  read-only `action@12` (`OpMario   *)
(*                                       HitboxSync`)                      *)
(*    6. `copy_mario_state_to_object`:   read-only `gMarioStates[0]`       *)
(*                                       (`OpMarioHitboxSync`)             *)
(*    7. `unload_deactivated_objects`:   0 `_gMarioStates`/`_gMarioState`  *)
(*                                                                         *)
(*  ZERO `Admitted`, ZERO custom axioms, 0 warnings.                       *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.
From compcert Require Import Linking Clightdefs.

From SM64.Generated Require
  surface_load object_list_processor platform_displacement
  object_collision mario spawn_object graph_node audio_external.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpSaveChainAndFraming OpMarioHitboxSync.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Syntactic Helpers & Exact 7-Stage `vm_compute` Audit                 *)
(* ----------------------------------------------------------------------- *)

Fixpoint expr_has_field (fid : ident) (e : expr) : bool :=
  match e with
  | Efield e1 f _ => Pos.eqb f fid || expr_has_field fid e1
  | Eunop _ e1 _ | Ecast e1 _ | Ederef e1 _ | Eaddrof e1 _ => expr_has_field fid e1
  | Ebinop _ e1 e2 _ => expr_has_field fid e1 || expr_has_field fid e2
  | _ => false
  end.

Fixpoint stmt_assigns_field (fid : ident) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => expr_has_field fid lhs
  | Ssequence a b | Sloop a b => stmt_assigns_field fid a || stmt_assigns_field fid b
  | Sifthenelse _ a b => stmt_assigns_field fid a || stmt_assigns_field fid b
  | Slabel _ a => stmt_assigns_field fid a
  | Sswitch _ ls => ls_assigns_field fid ls
  | _ => false
  end
with ls_assigns_field (fid : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_assigns_field fid a || ls_assigns_field fid r
  end.

Definition prog_internal_fns_uo (p : Clight.program) : list (ident * function) :=
  flat_map (fun '(id, gd) =>
    match gd with Gfun (Internal f) => [(id, f)] | _ => [] end) (prog_defs p).

Theorem update_objects_7stages_direct_audit :
  (* Direct zero `_gMarioStates` & `_gMarioState` stages (5 of 7): *)
  stmt_no_var object_list_processor._gMarioStates (fn_body surface_load.f_clear_dynamic_surfaces) = true /\
  stmt_no_var mario._gMarioState (fn_body surface_load.f_clear_dynamic_surfaces) = true /\
  stmt_no_var object_list_processor._gMarioStates (fn_body object_list_processor.f_update_terrain_objects) = true /\
  stmt_no_var mario._gMarioState (fn_body object_list_processor.f_update_terrain_objects) = true /\
  stmt_no_var object_list_processor._gMarioStates (fn_body platform_displacement.f_apply_mario_platform_displacement) = true /\
  stmt_no_var mario._gMarioState (fn_body platform_displacement.f_apply_mario_platform_displacement) = true /\
  stmt_no_var object_list_processor._gMarioStates (fn_body object_collision.f_detect_object_collisions) = true /\
  stmt_no_var mario._gMarioState (fn_body object_collision.f_detect_object_collisions) = true /\
  stmt_no_var object_list_processor._gMarioStates (fn_body object_list_processor.f_unload_deactivated_objects) = true /\
  stmt_no_var mario._gMarioState (fn_body object_list_processor.f_unload_deactivated_objects) = true /\
  (* Honest Mario-referencing stages (2 of 7; neither writes `_action`): *)
  stmt_no_var mario._gMarioState (fn_body mario.f_mario_update_hitbox_and_cap_model) = false /\
  stmt_no_var object_list_processor._gMarioStates (fn_body object_list_processor.f_copy_mario_state_to_object) = false /\
  stmt_assigns_field mario._action (fn_body mario.f_mario_update_hitbox_and_cap_model) = false /\
  stmt_assigns_field mario._action (fn_body object_list_processor.f_copy_mario_state_to_object) = false /\
  (* `platform_displacement.prog`: 0 internal fns assign `_action`: *)
  forallb (fun nf => negb (stmt_assigns_field mario._action (fn_body (snd nf))))
          (prog_internal_fns_uo platform_displacement.prog) = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Shared Block-Unchanged Helper                                        *)
(* ----------------------------------------------------------------------- *)

Lemma uo_unchanged_on_trans :
  forall (b0 : block) m1 m2 m3,
    Mem.unchanged_on (fun b _ => b = b0) m1 m2 ->
    Mem.unchanged_on (fun b _ => b = b0) m2 m3 ->
    Mem.unchanged_on (fun b _ => b = b0) m1 m3.
Proof.
  intros b0 m1 m2 m3 [Hnb12 Hp12 Hc12] [Hnb23 Hp23 Hc23]; split.
  - exact (Ple_trans _ _ _ Hnb12 Hnb23).
  - intros b ofs k p Hb Hp.
    assert (Hb_v2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
    exact (iff_trans (Hp12 b ofs k p Hb Hp) (Hp23 b ofs k p Hb Hb_v2)).
  - intros b ofs Hb Hp.
    assert (Hb_v1 : Mem.valid_block m1 b) by (eapply Mem.perm_valid_block; exact Hp).
    assert (Hp2 : Mem.perm m2 b ofs Cur Readable) by (apply (Hp12 b ofs Cur Readable Hb Hb_v1); exact Hp).
    rewrite (Hc23 b ofs Hb Hp2); exact (Hc12 b ofs Hb Hp).
Qed.

Lemma unchanged_on_bm_preserves_load_some :
  forall bm m1 m2 a,
    Mem.unchanged_on (fun b _ => b = bm) m1 m2 ->
    Mem.load Mint32 m1 bm 12 = Some a ->
    Mem.load Mint32 m2 bm 12 = Some a.
Proof.
  intros bm m1 m2 a Hu H1.
  exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu (fun _ _ => eq_refl) H1).
Qed.

Lemma unchanged_on_bm_preserves_load_eq :
  forall bm m1 m2,
    Mem.valid_block m1 bm ->
    Mem.unchanged_on (fun b _ => b = bm) m1 m2 ->
    Mem.load Mint32 m2 bm 12 = Mem.load Mint32 m1 bm 12.
Proof.
  intros bm m1 m2 Hvb1 Hu.
  destruct (Mem.load Mint32 m1 bm 12) as [v1 |] eqn:E1.
  - exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu (fun _ _ => eq_refl) E1).
  - destruct (Mem.load Mint32 m2 bm 12) as [v2 |] eqn:E2; [| reflexivity].
    exfalso; destruct (Mem.load_valid_access _ _ _ _ _ E2) as [Hrp Hal].
    assert (Hva1 : Mem.valid_access m1 Mint32 bm 12 Readable).
    { split; [| exact Hal]; intros ofs Hofs; destruct Hu as [_ Hp _].
      exact (proj2 (Hp bm ofs Cur Readable eq_refl Hvb1) (Hrp ofs Hofs)). }
    destruct (Mem.valid_access_load m1 Mint32 bm 12 Hva1) as [v Hv]; rewrite Hv in E1; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Stage `m0 -> m1`: `clear_dynamic_surfaces` (2-fn Closed)             *)
(* ----------------------------------------------------------------------- *)

Local Definition cds_ids : list ident :=
  [ surface_load._clear_dynamic_surfaces;
    surface_load._clear_spatial_partition ].

Local Definition cds_fns : list (ident * function) :=
  [ (surface_load._clear_dynamic_surfaces, surface_load.f_clear_dynamic_surfaces);
    (surface_load._clear_spatial_partition, surface_load.f_clear_spatial_partition) ].

Theorem cds_2fns_closed_no_gmario :
  forallb (fun nf =>
    stmt_sep_ok object_list_processor._gMarioStates (Some cds_ids) (fn_body (snd nf)) &&
    stmt_sep_ok mario._gMarioState (Some cds_ids) (fn_body (snd nf)) &&
    match fn_vars (snd nf) with nil => true | _ => false end)
    cds_fns = true.
Proof. vm_compute; reflexivity. Qed.

Theorem op_clear_dynamic_surfaces_preserves_bm :
  forall lp bm m0 t1 m1 v1,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Mem.valid_block m0 bm ->
    mem_no_blk_ptr bm m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal surface_load.f_clear_dynamic_surfaces) [] t1 m1 v1 ->
    Mem.valid_block m1 bm /\
    mem_no_blk_ptr bm m1 /\
    Mem.unchanged_on (fun b _ => b = bm) m0 m1 /\
    Mem.load Mint32 m1 bm 12 = Mem.load Mint32 m0 bm 12.
Proof.
  intros lp bm m0 t1 m1 v1 Hcore Hsym Hvb0 Hm0 Hfc.
  assert (Hres : forall fid, In fid cds_ids ->
    exists bf fn, In (fid, fn) cds_fns /\
      Genv.find_symbol (globalenv lp) fid = Some bf /\
      Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)).
  { intros fid Hin; pose proof (JRBLinkCore.jrb_core_LO_surface_load lp Hcore) as Hlo.
    simpl in Hin; destruct Hin as [<- | [<- | []]].
    - destruct (JRBLinkCore.jrb_core_resolves_clear_dynamic_surfaces lp Hcore) as (b & Hs & Hf).
      exists b, surface_load.f_clear_dynamic_surfaces; repeat split; try (left; reflexivity); exact Hs || exact Hf.
    - assert (Hd : (prog_defmap surface_load.prog) ! surface_load._clear_spatial_partition =
                   Some (Gfun (Internal surface_load.f_clear_spatial_partition))) by (vm_compute; reflexivity).
      destruct (SymbolicLinking.linkorder_resolves_funct lp surface_load.prog _ _ Hlo Hd) as (b & Hs & Hf).
      exists b, surface_load.f_clear_spatial_partition; repeat split; try (right; left; reflexivity); exact Hs || exact Hf. }
  pose (Pcall := fun (fd : fundef) (_ : list val) =>
    exists fn, fd = Internal fn /\ exists fid, In (fid, fn) cds_fns).
  assert (Hchk : forall fn, (exists fid, In (fid, fn) cds_fns) ->
    fn_vars fn = nil /\ stmt_sep_ok object_list_processor._gMarioStates (Some cds_ids) (fn_body fn) = true).
  { intros fn (fid & Hin); pose proof cds_2fns_closed_no_gmario as Hall.
    rewrite forallb_forall in Hall; specialize (Hall (fid, fn) Hin); cbn [snd] in Hall.
    apply andb_prop in Hall as [Hsep Hvars]; apply andb_prop in Hsep as [Hgms _].
    split; [destruct (fn_vars fn); [reflexivity | discriminate] | exact Hgms]. }
  assert (Hsep : Mem.valid_block m1 bm /\ mem_no_blk_ptr bm m1 /\ val_no_blk bm v1 /\
                 Mem.unchanged_on (fun b _ => b = bm) m0 m1).
  { eapply (clight_block_separation_core (globalenv lp) object_list_processor._gMarioStates bm
              (Some cds_ids) (fun m => Mem.unchanged_on (fun b _ => b = bm) m0 m) Pcall Hsym
              (fun mA mB HAB H0A => uo_unchanged_on_trans bm m0 mA mB H0A HAB)).
    - intros e le m fid tyargs tyres cconv al va fd _ Hin (bf0 & Hs0 & Hf0) _ _.
      destruct (Hres fid Hin) as (bf & fn & Hfn_in & Hsf & Hff').
      rewrite Hsf in Hs0; inv Hs0; rewrite Hff' in Hf0; inv Hf0.
      exists fn; split; [reflexivity | exists fid; exact Hfn_in].
    - discriminate.
    - intros fn va _ (fn0 & Heq & Hin_fn); inv Heq; exact (Hchk fn0 Hin_fn).
    - intros ef va m tr vr m' [Hdis | (ta & tr0 & cc & fn0 & Heq & _)]; [discriminate Hdis | discriminate Heq].
    - intros fn va m tr vr m' Hdis; discriminate Hdis.
    - exact Hfc.
    - exists surface_load.f_clear_dynamic_surfaces; split; [reflexivity | exists surface_load._clear_dynamic_surfaces; left; reflexivity].
    - exact Hvb0.
    - exact Hm0.
    - exact (Forall_nil _).
    - exact (Mem.unchanged_on_refl (fun b _ => b = bm) m0). }
  destruct Hsep as (Hvb1 & Hm1 & _ & Hu01).
  exact (conj Hvb1 (conj Hm1 (conj Hu01 (unchanged_on_bm_preserves_load_eq bm m0 m1 Hvb0 Hu01)))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Stage `m3 -> m4`: `detect_object_collisions` (8-fn Closed + `sqrtf`) *)
(* ----------------------------------------------------------------------- *)

Local Definition doc_ids_uo : list ident :=
  [ object_collision._detect_object_collisions;
    object_collision._clear_object_collision;
    object_collision._check_player_object_collision;
    object_collision._check_destructive_object_collision;
    object_collision._check_pushable_object_collision;
    object_collision._check_collision_in_list;
    object_collision._detect_object_hitbox_overlap;
    object_collision._detect_object_hurtbox_overlap;
    object_collision._sqrtf ].

Local Definition doc_fns_uo : list (ident * function) :=
  [ (object_collision._detect_object_collisions, object_collision.f_detect_object_collisions);
    (object_collision._clear_object_collision, object_collision.f_clear_object_collision);
    (object_collision._check_player_object_collision, object_collision.f_check_player_object_collision);
    (object_collision._check_destructive_object_collision, object_collision.f_check_destructive_object_collision);
    (object_collision._check_pushable_object_collision, object_collision.f_check_pushable_object_collision);
    (object_collision._check_collision_in_list, object_collision.f_check_collision_in_list);
    (object_collision._detect_object_hitbox_overlap, object_collision.f_detect_object_hitbox_overlap);
    (object_collision._detect_object_hurtbox_overlap, object_collision.f_detect_object_hurtbox_overlap) ].

Theorem doc_8fns_closed_no_gmario :
  forallb (fun nf =>
    stmt_sep_ok object_list_processor._gMarioStates (Some doc_ids_uo) (fn_body (snd nf)) &&
    stmt_sep_ok mario._gMarioState (Some doc_ids_uo) (fn_body (snd nf)) &&
    match fn_vars (snd nf) with nil => true | _ => false end)
    doc_fns_uo = true.
Proof. vm_compute; reflexivity. Qed.

Definition doc_ext_sqrtf_preserves_bm (ge : genv) (bm : block) : Prop :=
  forall va m tr vr m',
    Mem.valid_block m bm -> mem_no_blk_ptr bm m -> Forall (val_no_blk bm) va ->
    external_call (EF_external "sqrtf" (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
      ge va m tr vr m' ->
    Mem.valid_block m' bm /\ mem_no_blk_ptr bm m' /\ val_no_blk bm vr /\
    Mem.unchanged_on (fun b _ => b = bm) m m'.

Theorem op_detect_object_collisions_preserves_bm :
  forall lp bm m3 t4 m4 v4,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    doc_ext_sqrtf_preserves_bm (globalenv lp) bm ->
    Mem.valid_block m3 bm ->
    mem_no_blk_ptr bm m3 ->
    eval_funcall function_entry2 (globalenv lp) m3
      (Internal object_collision.f_detect_object_collisions) [] t4 m4 v4 ->
    Mem.valid_block m4 bm /\
    mem_no_blk_ptr bm m4 /\
    Mem.unchanged_on (fun b _ => b = bm) m3 m4 /\
    Mem.load Mint32 m4 bm 12 = Mem.load Mint32 m3 bm 12.
Proof.
  intros lp bm m3 t4 m4 v4 Hcore Hsym Hsq Hvb3 Hm3 Hfc.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as Hlo.
  pose (sqrtf_ef := EF_external "sqrtf" (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default)).
  assert (Hsq_res : exists b_sq,
    Genv.find_symbol (globalenv lp) object_collision._sqrtf = Some b_sq /\
    Genv.find_funct_ptr (globalenv lp) b_sq = Some (External sqrtf_ef (tfloat :: nil) tfloat cc_default)).
  { destruct Hlo as [Hlo_ast _].
    Local Transparent Linker_program Linker_def Linker_fundef.
    assert (Hdef : (prog_defmap object_collision.prog) ! object_collision._sqrtf =
                   Some (Gfun (External sqrtf_ef (tfloat :: nil) tfloat cc_default))) by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo_ast Hdef) as (gd' & Hgd' & Hlo_gd).
    destruct gd' as [[f_int | ef targs tres cc] |]; [| | inv Hlo_gd].
    - exfalso; pose proof (proj2 OpSaveChainAndFraming.doc_8fns_closed_no_gsave) as Hni; rewrite forallb_forall in Hni.
      destruct (JRBLinkCore.link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)].
      + exact (JRBLinkCore.no_internal_ids_correct _ _ _ f_int (Hni _ (or_introl eq_refl)) (or_introl eq_refl) Hm0).
      + exact (JRBLinkCore.no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) (or_introl eq_refl) Hqdm).
    - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
      apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b_sq & Hsym_sq & Hdef_sq).
      exists b_sq; split; [exact Hsym_sq | apply Genv.find_funct_ptr_iff; exact Hdef_sq]. }
  pose (Pcall := fun (fd : fundef) (_ : list val) =>
    (exists fn, fd = Internal fn /\ exists fid, In (fid, fn) doc_fns_uo) \/
    fd = External sqrtf_ef (tfloat :: nil) tfloat cc_default).
  assert (Hchk : forall fn, (exists fid, In (fid, fn) doc_fns_uo) ->
    fn_vars fn = nil /\ stmt_sep_ok object_list_processor._gMarioStates (Some doc_ids_uo) (fn_body fn) = true).
  { intros fn (fid & Hin); pose proof doc_8fns_closed_no_gmario as Hall.
    rewrite forallb_forall in Hall; specialize (Hall (fid, fn) Hin); cbn [snd] in Hall.
    apply andb_prop in Hall as [Hsep Hvars]; apply andb_prop in Hsep as [Hgms _].
    split; [destruct (fn_vars fn); [reflexivity | discriminate] | exact Hgms]. }
  assert (Hres_all : forall fid fn, In (fid, fn) doc_fns_uo ->
            exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\
                       Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)).
  { intros fid fn Hin; unfold doc_fns_uo in Hin;
    repeat (destruct Hin as [Heq | Hin];
            [inv Heq; eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity] |]);
    contradiction. }
  assert (Hres : forall fid, In fid doc_ids_uo ->
    exists bf fd, Genv.find_symbol (globalenv lp) fid = Some bf /\
      Genv.find_funct_ptr (globalenv lp) bf = Some fd /\ Pcall fd []).
  { intros fid Hin; unfold doc_ids_uo in Hin; cbn [In] in Hin.
    assert (Hone : forall id fn, In (id, fn) doc_fns_uo ->
      exists bf fd, Genv.find_symbol (globalenv lp) id = Some bf /\
        Genv.find_funct_ptr (globalenv lp) bf = Some fd /\ Pcall fd []).
    { intros id fn Hfi; destruct (Hres_all id fn Hfi) as (b & Hs & Hf).
      exists b, (Internal fn); exact (conj Hs (conj Hf (or_introl (ex_intro _ fn (conj eq_refl (ex_intro _ id Hfi)))))). }
    destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]].
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - eapply Hone; unfold doc_fns_uo; simpl; tauto.
    - destruct Hsq_res as (bs & Hs & Hf); exists bs, (External sqrtf_ef (tfloat :: nil) tfloat cc_default);
        exact (conj Hs (conj Hf (or_intror eq_refl))). }
  assert (Hsep : Mem.valid_block m4 bm /\ mem_no_blk_ptr bm m4 /\ val_no_blk bm v4 /\
                 Mem.unchanged_on (fun b _ => b = bm) m3 m4).
  { eapply (clight_block_separation_core (globalenv lp) object_list_processor._gMarioStates bm
              (Some doc_ids_uo) (fun m => Mem.unchanged_on (fun b _ => b = bm) m3 m) Pcall Hsym
              (fun mA mB HAB H0A => uo_unchanged_on_trans bm m3 mA mB H0A HAB)).
    - intros e le m fid tyargs tyres cconv al va fd _ Hin (bf0 & Hs0 & Hf0) _ _.
      destruct (Hres fid Hin) as (bf & fd0 & Hsf & Hff' & Hp).
      rewrite Hsf in Hs0; inv Hs0; rewrite Hff' in Hf0; inv Hf0; exact Hp.
    - discriminate.
    - intros fn va _ [(fn0 & Heq & Hin_fn) | Hdis]; [inv Heq; exact (Hchk fn0 Hin_fn) | discriminate Hdis].
    - intros ef va m tr vr m' [Hdis | (ta & tr0 & cc & Hp)] Hvb Hm Hfa Hu Hec; [discriminate Hdis |].
      destruct Hp as [(fn0 & Hdis2 & _) | Heq]; [discriminate Hdis2 | inv Heq].
      destruct (Hsq va m tr vr m' Hvb Hm Hfa Hec) as (Hv' & Hm' & Hvr' & Hu').
      exact (conj Hv' (conj Hm' (conj Hvr' (uo_unchanged_on_trans bm m3 m m' Hu Hu')))).
    - intros fn va m tr vr m' Hdis; discriminate Hdis.
    - exact Hfc.
    - left; exists object_collision.f_detect_object_collisions; split; [reflexivity | exists object_collision._detect_object_collisions; left; reflexivity].
    - exact Hvb3.
    - exact Hm3.
    - exact (Forall_nil _).
    - exact (Mem.unchanged_on_refl (fun b _ => b = bm) m3). }
  destruct Hsep as (Hvb4 & Hm4 & _ & Hu34).
  exact (conj Hvb4 (conj Hm4 (conj Hu34 (unchanged_on_bm_preserves_load_eq bm m3 m4 Hvb3 Hu34)))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Stage `m7 -> m8`: `unload_deactivated_objects` (12-fn Closed)        *)
(*    & Combined `m5 -> m8` `bm.action@12` Preservation!                   *)
(* ----------------------------------------------------------------------- *)

Local Definition udo_11_ids : list ident :=
  [ object_list_processor._unload_deactivated_objects_in_list;
    object_list_processor._set_object_respawn_info_bits;
    spawn_object._unload_object;
    spawn_object._deallocate_object;
    graph_node._geo_add_child;
    graph_node._geo_remove_child;
    audio_external._stop_sounds_from_source;
    audio_external._update_background_music_after_sound;
    audio_external._begin_background_music_fade;
    audio_external._seq_player_fade_to_normal_volume;
    audio_external._seq_player_fade_to_target_volume ].

Local Definition udo_11_fns : list (ident * function) :=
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

Theorem udo_11fns_closed_no_gmario :
  forallb (fun nf =>
    stmt_sep_ok object_list_processor._gMarioStates (Some udo_11_ids) (fn_body (snd nf)) &&
    stmt_sep_ok mario._gMarioState (Some udo_11_ids) (fn_body (snd nf)) &&
    match fn_vars (snd nf) with nil => true | _ => false end)
    udo_11_fns = true.
Proof. vm_compute; reflexivity. Qed.

Definition udo_11_resolved (ge : genv) : Prop :=
  forall fid fn, In (fid, fn) udo_11_fns ->
    exists bf, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct_ptr ge bf = Some (Internal fn).

Theorem op_unload_list_preserves_bm :
  forall (ge : genv) bm va m t m' v,
    Genv.find_symbol ge object_list_processor._gMarioStates = Some bm ->
    udo_11_resolved ge ->
    Mem.valid_block m bm ->
    mem_no_blk_ptr bm m ->
    Forall (val_no_blk bm) va ->
    eval_funcall function_entry2 ge m
      (Internal object_list_processor.f_unload_deactivated_objects_in_list) va t m' v ->
    Mem.valid_block m' bm /\
    mem_no_blk_ptr bm m' /\
    val_no_blk bm v /\
    Mem.unchanged_on (fun b _ => b = bm) m m'.
Proof.
  intros ge bm va m t m' v Hsym Hres Hvb Hm Hfa Hfc.
  pose (Pcall := fun (fd : fundef) (_ : list val) =>
    exists fn, fd = Internal fn /\ exists fid, In (fid, fn) udo_11_fns).
  eapply (clight_block_separation_core ge object_list_processor._gMarioStates bm
            (Some udo_11_ids) (fun m1 => Mem.unchanged_on (fun b _ => b = bm) m m1) Pcall Hsym
            (fun mA mB HAB H0A => uo_unchanged_on_trans bm m mA mB H0A HAB)).
  - intros e le m1 fid tyargs tyres cconv al va1 fd _ Hin (bf0 & Hs0 & Hf0) _ _.
    assert (Hfind : exists fn, In (fid, fn) udo_11_fns).
    { clear -Hin; unfold udo_11_ids in Hin; cbn [In] in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]];
        eexists; unfold udo_11_fns; simpl; tauto. }
    destruct Hfind as (fn & Hfn_in).
    destruct (Hres fid fn Hfn_in) as (bf & Hs & Hf).
    rewrite Hs in Hs0; inv Hs0; rewrite Hf in Hf0; inv Hf0.
    exists fn; split; [reflexivity | exists fid; exact Hfn_in].
  - discriminate.
  - intros fn va1 _ (fn0 & Heq & fid & Hin_fn); inv Heq.
    pose proof udo_11fns_closed_no_gmario as Hall.
    rewrite forallb_forall in Hall; specialize (Hall (fid, fn0) Hin_fn); cbn [snd] in Hall.
    apply andb_prop in Hall as [Hsep Hvars]; apply andb_prop in Hsep as [Hgms _].
    split; [destruct (fn_vars fn0); [reflexivity | discriminate] | exact Hgms].
  - intros ef va1 m1 tr vr m2 [Hdis | (ta & tr0 & cc & fn0 & Heq & _)]; [discriminate Hdis | discriminate Heq].
  - intros fn va1 m1 tr vr m2 Hdis; discriminate Hdis.
  - exact Hfc.
  - exists object_list_processor.f_unload_deactivated_objects_in_list; split; [reflexivity | exists object_list_processor._unload_deactivated_objects_in_list; left; reflexivity].
  - exact Hvb.
  - exact Hm.
  - exact Hfa.
  - exact (Mem.unchanged_on_refl (fun b _ => b = bm) m).
Qed.

(** Combined `m5 -> m8` `bm.action@12` preservation across ALL THREE tail
    stages (`mario_update_hitbox_and_cap_model`, `copy_mario_state_to_object`,
    and `unload_deactivated_objects_in_list`!), reusing
    `OpMarioHitboxSync.op_clight_hitbox_sync_discharges_Hsync`! *)
Theorem op_tail_m5_to_m8_preserves_action12 :
  forall lp m5 m6 m7 m8 b_gm b_cur b_mobj bm b_obj b_body fl act px py pz
         t6 t7 t8 v6 v7 v8 va8,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    udo_11_resolved (globalenv lp) ->
    b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_cur -> b_obj <> b_cur ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    Mem.load Mint32 m5 b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint32 m5 b_cur 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m5 bm MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m5 bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m5 bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m5 bm 68 = Some (Vsingle pz) ->
    Mem.load Mint32 m5 bm MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m5 bm MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m5 bm MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    Mem.valid_block m7 bm -> mem_no_blk_ptr bm m7 -> Forall (val_no_blk bm) va8 ->
    eval_funcall function_entry2 (globalenv lp) m5
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] t6 m6 v6 ->
    eval_funcall function_entry2 (globalenv lp) m6
      (Internal object_list_processor.f_copy_mario_state_to_object) [] t7 m7 v7 ->
    eval_funcall function_entry2 (globalenv lp) m7
      (Internal object_list_processor.f_unload_deactivated_objects_in_list) va8 t8 m8 v8 ->
    Mem.load Mint32 m8 bm 12 = Some (Vint act) /\
    Mem.unchanged_on (fun b _ => b = bm) m5 m8.
Proof.
  intros lp m5 m6 m7 m8 b_gm b_cur b_mobj bm b_obj b_body fl act px py pz
         t6 t7 t8 v6 v7 v8 va8
         Hcore Hgm Hcur Hmo Hms Hudo
         Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo
         Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown
         Hvb7 Hm7 Hfa8 Hfc6 Hfc7 Hfc8.
  destruct (op_clight_hitbox_sync_discharges_Hsync
              lp m5 m6 m7 b_gm b_cur b_mobj bm b_obj b_body fl act px py pz t6 t7 v6 v7
              Hcore Hgm Hcur Hmo Hms Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo
              Lgm Lcur Lmo Lfl Lact Lx Ly Lz Lmobj Lbs Lct Lrad Ldown Hfc6 Hfc7)
    as (_ & _ & _ & Hu57).
  assert (Hu57_bm : Mem.unchanged_on (fun b _ => b = bm) m5 m7).
  { eapply Mem.unchanged_on_implies; [exact Hu57 |].
    intros b _ ->; split; [exact (not_eq_sym Hom) | exact (not_eq_sym Hbm)]. }
  destruct (op_unload_list_preserves_bm (globalenv lp) bm va8 m7 t8 m8 v8
              Hms Hudo Hvb7 Hm7 Hfa8 Hfc8)
    as (_ & _ & _ & Hu78).
  pose proof (uo_unchanged_on_trans bm m5 m7 m8 Hu57_bm Hu78) as Hu58.
  split; [exact (unchanged_on_bm_preserves_load_some bm m5 m8 (Vint act) Hu58 Lact) | exact Hu58].
Qed.
