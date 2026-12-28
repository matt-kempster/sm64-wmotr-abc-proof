(* ======================================================================= *)
(* OpBoatClightBridge.v — Full `ClightBigstep.eval_funcall` Bridge from    *)
(* `behavior_actions.f_bhv_ship_part_3_loop` + `OpGSineTable` to           *)
(* `JRBDynamicMesh` & `OpQuarterStepAndPlatform` Outdoor Containment.      *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz String.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop
  IEEE754.Binary.
From SM64.Generated Require
  mario behavior_actions object_helpers math_util.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec JRBDynamicMesh OpJRBObjects
  OpQuarterStepAndPlatform OpOutsideSaveCore OpGSineTable.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 3. Full `ClightBigstep.eval_funcall` on `f_bhv_ship_part_3_loop`        *)
(* ======================================================================= *)

Definition cenv_has_object_header (ce : composite_env) : Prop :=
  exists co_obj co_on co_gno,
    ce ! object_helpers._Object = Some co_obj /\
    field_offset ce object_helpers._header (co_members co_obj) = OK (0, Full) /\
    ce ! object_helpers._ObjectNode = Some co_on /\
    field_offset ce object_helpers._gfx (co_members co_on) = OK (0, Full) /\
    ce ! object_helpers._GraphNodeObject = Some co_gno /\
    field_offset ce object_helpers._scale (co_members co_gno) = OK (44, Full).

Definition oh_header_cenv_ok (ce : composite_env) : bool :=
  match ce ! object_helpers._Object, ce ! object_helpers._ObjectNode, ce ! object_helpers._GraphNodeObject with
  | Some co1, Some co2, Some co3 =>
      let eq_ok (r : res (Z * bitfield)) (z : Z) :=
        match r with OK (o, Full) => Z.eqb o z | _ => false end in
      eq_ok (field_offset ce object_helpers._header (co_members co1)) 0 &&
      eq_ok (field_offset ce object_helpers._gfx (co_members co2)) 0 &&
      eq_ok (field_offset ce object_helpers._scale (co_members co3)) 44 &&
      complete_members ce (co_members co1) &&
      complete_members ce (co_members co2) &&
      complete_members ce (co_members co3)
  | _, _, _ => false
  end.

Lemma oh_header_cenv_ok_true : oh_header_cenv_ok (prog_comp_env object_helpers.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma oh_header_cenv_ok_elim :
  forall ce ce',
    (forall id co, ce ! id = Some co -> ce' ! id = Some co) ->
    oh_header_cenv_ok ce = true ->
    cenv_has_object_header ce'.
Proof.
  intros ce ce' Hext Hchk.
  unfold oh_header_cenv_ok in Hchk.
  destruct (ce ! object_helpers._Object) as [co1|] eqn:E1; [| discriminate Hchk].
  destruct (ce ! object_helpers._ObjectNode) as [co2|] eqn:E2; [| discriminate Hchk].
  destruct (ce ! object_helpers._GraphNodeObject) as [co3|] eqn:E3; [| discriminate Hchk].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hc3].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hc2].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hc1].
  apply andb_true_iff in Hchk; destruct Hchk as [Hchk Hf3].
  apply andb_true_iff in Hchk; destruct Hchk as [Hf1 Hf2].
  destruct (field_offset ce object_helpers._header (co_members co1)) as [[o1 [|]] |] eqn:F1; try discriminate Hf1.
  destruct (field_offset ce object_helpers._gfx (co_members co2)) as [[o2 [|]] |] eqn:F2; try discriminate Hf2.
  destruct (field_offset ce object_helpers._scale (co_members co3)) as [[o3 [|]] |] eqn:F3; try discriminate Hf3.
  apply Z.eqb_eq in Hf1; apply Z.eqb_eq in Hf2; apply Z.eqb_eq in Hf3; subst o1 o2 o3.
  exists co1, co2, co3; repeat split;
    [ exact (Hext _ _ E1)
    | rewrite (field_offset_stable _ _ Hext _ _ Hc1); exact F1
    | exact (Hext _ _ E2)
    | rewrite (field_offset_stable _ _ Hext _ _ Hc2); exact F2
    | exact (Hext _ _ E3)
    | rewrite (field_offset_stable _ _ Hext _ _ Hc3); exact F3 ].
Qed.

Lemma jrb_linked_core_has_object_header_cenv :
  forall lp, jrb_linked_core lp -> cenv_has_object_header (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  eapply oh_header_cenv_ok_elim; [| exact oh_header_cenv_ok_true].
  intros id co H; exact (JRBLinkCore.linkorder_genv_cenv_extends lp object_helpers.prog id co (jrb_core_LO_object_helpers lp Hcore) H).
Qed.

Lemma ship3_no_internal_play_sound :
  forallb (fun q => no_internal_ids q [behavior_actions._cur_obj_play_sound_1]) (mario.prog :: jrb_core_rest) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma jrb_linked_core_resolves_ship3_helpers :
  forall lp,
    jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) object_helpers._cur_obj_scale = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_helpers.f_cur_obj_scale)) /\
    (exists b, Genv.find_symbol (globalenv lp) object_helpers._cur_obj_set_pos_to_home_with_debug = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_helpers.f_cur_obj_set_pos_to_home_with_debug)) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_actions._cur_obj_play_sound_1 = Some b /\
               Genv.find_funct_ptr (globalenv lp) b =
                 Some (External (EF_external "cur_obj_play_sound_1" (mksignature [AST.Xint] AST.Xvoid cc_default))
                                [tint] tvoid cc_default)).
Proof.
  intros lp Hcore; repeat split.
  - eapply SymbolicLinking.linkorder_resolves_funct;
      [exact (jrb_core_LO_object_helpers lp Hcore)
      | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal object_helpers.f_cur_obj_scale))))].
  - eapply SymbolicLinking.linkorder_resolves_funct;
      [exact (jrb_core_LO_object_helpers lp Hcore)
      | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal object_helpers.f_cur_obj_set_pos_to_home_with_debug))))].
  - pose proof (jrb_core_LO_behavior_actions lp Hcore) as [Hlo _].
    assert (Hdm : (prog_defmap behavior_actions.prog) ! behavior_actions._cur_obj_play_sound_1 =
                  Some (@Gfun fundef type (External (EF_external "cur_obj_play_sound_1" (mksignature [AST.Xint] AST.Xvoid cc_default))
                                                    [tint] tvoid cc_default)))
      by (vm_cast_no_check (eq_refl (Some (@Gfun fundef type (External (EF_external "cur_obj_play_sound_1" (mksignature [AST.Xint] AST.Xvoid cc_default)) [tint] tvoid cc_default))))).
    Local Transparent Linker_program Linker_def Linker_fundef.
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd).
    destruct gd' as [[f_int | ef' targs' tres' cc'] |]; [| | inv Hlo_gd].
    + exfalso; unfold jrb_linked_core in Hcore; pose proof ship3_no_internal_play_sound as Hni; rewrite forallb_forall in Hni.
      destruct (link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)].
      * exact (no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) (or_introl eq_refl) Hm0).
      * exact (no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) (or_introl eq_refl) Hqdm).
    + inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
      apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hsym & Hdef).
      exists b; split; [exact Hsym | apply Genv.find_funct_ptr_iff; exact Hdef].
    Local Opaque Linker_program Linker_def Linker_fundef.
Qed.

(** Predicate capturing all memory locations preserved across the helper/sound
    steps of `bhv_ship_part_3_loop`: everything outside `bo`, AND inside `bo`
    all bytes at offsets `>= Ptrofs.unsigned oo + 208` (which covers
    `oFaceAnglePitch@208`, `oFaceAngleRoll@216`, `oShipPart3UnkF4@244`,
    `oShipPart3UnkF8@248`, etc., while leaving `header.gfx.scale@44..56` and
    `oPosX/Y/Z@160..172` free for `cur_obj_set_pos_to_home_with_debug`!). *)
Definition ship3_preserved_mem (bo : block) (oo : ptrofs) (b : block) (ofs : Z) : Prop :=
  b <> bo \/ ofs >= Ptrofs.unsigned oo + 208.

Lemma op_cur_obj_scale_unchanged :
  forall lp m bgcur bo oo vargs t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) behavior_actions._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    bgcur <> bo ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_helpers.f_cur_obj_scale) vargs t m' vres ->
    Mem.unchanged_on (ship3_preserved_mem bo oo) m m'.
Proof.
  intros lp m bgcur bo oo vargs t m' vres Hcore Hsym Hcur Hne Hoo Hfc.
  destruct (jrb_linked_core_has_object_header_cenv lp Hcore) as (co1 & co2 & co3 & H1 & F1 & H2 & F2 & H3 & F3).
  destruct (eval_funcall_no_vars_body _ _ object_helpers.f_cur_obj_scale _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex).
  assert (Hinv :
    Mem.unchanged_on (ship3_preserved_mem bo oo) m m' /\
    Mem.load Mint32 m' bgcur 0 = Some (Vptr bo oo) /\
    (forall id, (id = object_helpers._t'3 \/ id = object_helpers._t'2 \/ id = object_helpers._t'1) ->
                forall v, le' ! id = Some v -> v = Vundef \/ v = Vptr bo oo)).
  { eapply (exec_stmt_inv (globalenv lp) empty_env
      (fun le mx =>
         Mem.unchanged_on (ship3_preserved_mem bo oo) m mx /\
         Mem.load Mint32 mx bgcur 0 = Some (Vptr bo oo) /\
         (forall id, (id = object_helpers._t'3 \/ id = object_helpers._t'2 \/ id = object_helpers._t'1) ->
                     forall v, le ! id = Some v -> v = Vundef \/ v = Vptr bo oo))
      (fun id rhs =>
         (id = object_helpers._t'3 \/ id = object_helpers._t'2 \/ id = object_helpers._t'1) /\
         rhs = Evar object_helpers._gCurrentObject (tptr (Tstruct object_helpers._Object noattr)))
      (fun lhs _ =>
         exists tid idx,
           (tid = object_helpers._t'3 \/ tid = object_helpers._t'2 \/ tid = object_helpers._t'1) /\
           0 <= idx < 3 /\
           lhs = Ederef (Ebinop Oadd (Efield (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct object_helpers._Object noattr)))
                     (Tstruct object_helpers._Object noattr)) object_helpers._header (Tstruct object_helpers._ObjectNode noattr))
                     object_helpers._gfx (Tstruct object_helpers._GraphNodeObject noattr)) object_helpers._scale (tarray tfloat 3))
                   (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
      (fun _ _ _ => False)); [| | | exact Hex | |].
    - clear Hcore Hex Hfc; intros le mx id rhs v (Hu & Hc & Htp) [_ ->] Hv.
      split; [exact Hu | split; [exact Hc |]].
      pose proof (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym Hc Hv) as ->.
      intros id' Hid' v0 E; destruct (Pos.eq_dec id id') as [-> | Hn];
        [rewrite PTree.gss in E; injection E as <-; right; reflexivity
        | rewrite PTree.gso in E by (exact (not_eq_sym Hn)); exact (Htp id' Hid' v0 E)].
    - clear Hcore Hex Hfc; intros le mx lhs rhs b0 o0 bf v1 v2 my (Hu & Hc & Htp) (tid & idx & Htid & Hidx & ->) Hl _ _ Ha.
      inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield _ object_helpers._scale _) _ |- _ => inv He; inv_deref_any end;
      lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ object_helpers._scale _) _ _ _ |- _ => inv Hl1; clean_typeof end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield _ object_helpers._gfx _) _ |- _ => inv He; inv_deref_any end;
      lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ object_helpers._gfx _) _ _ _ |- _ => inv Hl2; clean_typeof end;
      lazymatch goal with He : eval_expr _ _ _ _ (Efield _ object_helpers._header _) _ |- _ => inv He; inv_deref_any end;
      lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Efield _ object_helpers._header _) _ _ _ |- _ => inv Hl3; clean_typeof end;
      lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Etempvar _ _) _) _ |- _ => inv He; inv_deref_any end;
      lazymatch goal with Hl4 : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ => inv Hl4 end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with E : le ! tid = Some ?vp |- _ => destruct (Htp tid Htid vp E) as [Hbad | Hpt]; [discriminate Hbad | inv Hpt] end.
      repeat match goal with
      | E : _ ! object_helpers._Object = Some ?c |- _ => tryif constr_eq E H1 then fail else (rewrite H1 in E; injection E as <-)
      | E : _ ! object_helpers._ObjectNode = Some ?c |- _ => tryif constr_eq E H2 then fail else (rewrite H2 in E; injection E as <-)
      | E : _ ! object_helpers._GraphNodeObject = Some ?c |- _ => tryif constr_eq E H3 then fail else (rewrite H3 in E; injection E as <-)
      end.
      repeat match goal with
      | E : field_offset _ object_helpers._header _ = OK (_, _) |- _ => tryif constr_eq E F1 then fail else (rewrite F1 in E; injection E; intros; subst)
      | E : field_offset _ object_helpers._gfx _ = OK (_, _) |- _ => tryif constr_eq E F2 then fail else (rewrite F2 in E; injection E; intros; subst)
      | E : field_offset _ object_helpers._scale _ = OK (_, _) |- _ => tryif constr_eq E F3 then fail else (rewrite F3 in E; injection E; intros; subst)
      end.
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hs; rewrite op_sem_add_array_int in Hs; cbn [sizeof] in Hs; injection Hs as <- <- end.
      inv_assign Ha.
      assert (Hofs : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.add (Ptrofs.add oo (Ptrofs.repr 0)) (Ptrofs.repr 0)) (Ptrofs.repr 44))
                                                 (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))) =
                     Ptrofs.unsigned oo + (44 + 4 * idx)).
      { rewrite !Ptrofs.add_zero.
        unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia).
        rewrite !Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add;
          rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr idx), (Ptrofs.unsigned_repr (4 * idx)), (Ptrofs.unsigned_repr 44),
                  (Ptrofs.unsigned_repr (44 + 4 * idx)) by (rewrite obj_ptrofs_max_unsigned; lia).
        apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range oo); lia. }
      lazymatch goal with Hst : Mem.store Mfloat32 _ _ _ _ = Some _ |- _ => rewrite Hofs in Hst;
        assert (Hu1 : Mem.unchanged_on (ship3_preserved_mem bo oo) mx my)
          by (eapply Mem.store_unchanged_on; [exact Hst | intros oX HoX [Hnb | Hge]; [exact (Hnb eq_refl) | cbn [size_chunk] in HoX; lia]]);
        split; [exact (Mem.unchanged_on_trans _ _ _ _ Hu Hu1)
               | split; [eapply Mem.load_unchanged_on; [exact Hu1 | intros ? _; left; exact Hne | exact Hc] | exact Htp]] end.
    - clear; intros; contradiction.
    - clear; cbn [fn_body object_helpers.f_cur_obj_scale stmt_ok];
        repeat (first [apply conj | exact I | reflexivity | left; reflexivity | right; left; reflexivity | right; right; reflexivity | eexists _, _; refine (conj _ (conj _ eq_refl)); [auto | lia]]).
    - split; [apply Mem.unchanged_on_refl | split; [exact Hcur |]].
      intros id Hid v E.
      destruct vargs as [| v0 [| ? ?]]; cbn [bind_parameter_temps] in Hbp; [discriminate Hbp | | discriminate Hbp].
      inv Hbp; destruct Hid as [-> | [-> | ->]]; cbn in E; injection E as <-; left; reflexivity. }
  exact (proj1 Hinv).
Qed.

Lemma op_cur_obj_set_pos_to_home_with_debug_unchanged :
  forall lp m bgcur bo oo t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) behavior_actions._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    bgcur <> bo ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_helpers.f_cur_obj_set_pos_to_home_with_debug) nil t m' vres ->
    Mem.unchanged_on (ship3_preserved_mem bo oo) m m'.
Proof.
  intros lp m bgcur bo oo t m' vres Hcore Hsym Hcur Hne Hoo Hfc.
  pose proof (jrb_linked_core_has_jrb_object_cenv lp Hcore) as Hce.
  destruct (jrb_linked_core_resolves_ship3_helpers lp Hcore) as ((b_sc & Hsym_sc & Hfp_sc) & _).
  destruct (eval_funcall_no_vars_body _ _ object_helpers.f_cur_obj_set_pos_to_home_with_debug _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hinv :
    Mem.unchanged_on (ship3_preserved_mem bo oo) m m' /\
    Mem.load Mint32 m' bgcur 0 = Some (Vptr bo oo) /\
    (forall id, (id = object_helpers._t'10 \/ id = object_helpers._t'6 \/ id = object_helpers._t'2) ->
                forall v, le' ! id = Some v -> v = Vundef \/ v = Vptr bo oo)).
  { eapply (exec_stmt_inv (globalenv lp) empty_env
      (fun le mx =>
         Mem.unchanged_on (ship3_preserved_mem bo oo) m mx /\
         Mem.load Mint32 mx bgcur 0 = Some (Vptr bo oo) /\
         (forall id, (id = object_helpers._t'10 \/ id = object_helpers._t'6 \/ id = object_helpers._t'2) ->
                     forall v, le ! id = Some v -> v = Vundef \/ v = Vptr bo oo))
      (fun id rhs =>
         ((id = object_helpers._t'10 \/ id = object_helpers._t'6 \/ id = object_helpers._t'2) ->
          rhs = Evar object_helpers._gCurrentObject (tptr (Tstruct object_helpers._Object noattr))))
      (fun lhs _ =>
         exists tid idx,
           (tid = object_helpers._t'10 \/ tid = object_helpers._t'6 \/ tid = object_helpers._t'2) /\
           0 <= idx < 3 /\
           lhs = Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct object_helpers._Object noattr)))
                     (Tstruct object_helpers._Object noattr)) object_helpers._rawData (Tunion object_helpers.__727 noattr))
                     object_helpers._asF32 (tarray tfloat 80))
                   (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr idx) tint) tint) (tptr tfloat)) tfloat)
      (fun opt fn _ => opt = None /\ fn = Evar object_helpers._cur_obj_scale (Tfunction [tfloat] tvoid cc_default))); [| | | exact Hex | |].
    - clear Hcore Hex Hfc; intros le mx id rhs v (Hu & Hc & Htp) Hrhs Hv.
      split; [exact Hu | split; [exact Hc |]].
      intros id' Hid' v0 E; destruct (Pos.eq_dec id id') as [-> | Hn];
        [rewrite PTree.gss in E; injection E as <-; specialize (Hrhs Hid'); subst rhs;
         right; exact (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym Hc Hv)
        | rewrite PTree.gso in E by (exact (not_eq_sym Hn)); exact (Htp id' Hid' v0 E)].
    - clear Hcore Hex Hfc; intros le mx lhs rhs b0 o0 bf v1 v2 my (Hu & Hc & Htp) (tid & idx & Htid & Hidx & ->) Hl _ _ Ha.
      assert (Htid_ptr : le ! tid = Some (Vptr bo oo)).
      { inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Efield _ object_helpers._asF32 _) _ |- _ => inv He; inv_deref_any end;
        lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ object_helpers._asF32 _) _ _ _ |- _ => inv Hl1 end;
        lazymatch goal with He : eval_expr _ _ _ _ (Efield _ object_helpers._rawData _) _ |- _ => inv He; inv_deref_any end;
        lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ object_helpers._rawData _) _ _ _ |- _ => inv Hl2 end;
        lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Etempvar _ _) _) _ |- _ => inv He; inv_deref_any end;
        lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ => inv Hl3 end;
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with E : le ! tid = Some ?vp |- _ => destruct (Htp tid Htid vp E) as [Hbad | Hpt]; [discriminate Hbad | inv Hpt; exact E] end. }
      destruct (eval_obj_raw_asF32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid_ptr (eval_idx_add_const _ _ _ 6 idx) eq_refl Hl) as (-> & -> & ->).
      inv_assign Ha.
      rewrite (obj_field_ofs_add oo (6 + idx) ltac:(lia) ltac:(lia)) in *.
      lazymatch goal with Hst : Mem.store Mfloat32 _ _ _ _ = Some _ |- _ =>
        assert (Hu1 : Mem.unchanged_on (ship3_preserved_mem bo oo) mx my)
          by (eapply Mem.store_unchanged_on; [exact Hst | intros oX HoX [Hnb | Hge]; [exact (Hnb eq_refl) | cbn [size_chunk] in HoX; lia]]);
        split; [exact (Mem.unchanged_on_trans _ _ _ _ Hu Hu1)
               | split; [eapply Mem.load_unchanged_on; [exact Hu1 | intros ? _; left; exact Hne | exact Hc] | exact Htp]] end.
    - clear Hex Hfc; intros le mx opt fn args tyf tyr cc vf fd vargs0 t0 my vres0 (Hu & Hc & Htp) (-> & ->) _ Ha _ Hff Hfc0.
      assert (Hfd : fd = Internal object_helpers.f_cur_obj_scale).
      { eapply ose_call_resolve_lp; [exists b_sc; split; [exact Hsym_sc | exact Hfp_sc] | exact Ha | exact Hff]. }
      subst fd.
      pose proof (op_cur_obj_scale_unchanged _ _ _ _ _ _ _ _ _ Hcore Hsym Hc Hne Hoo Hfc0) as Hu1.
      split; [exact (Mem.unchanged_on_trans _ _ _ _ Hu Hu1)
             | split; [eapply Mem.load_unchanged_on; [exact Hu1 | intros ? _; left; exact Hne | exact Hc] | exact Htp]].
    - clear; cbn [fn_body object_helpers.f_cur_obj_set_pos_to_home_with_debug stmt_ok];
        repeat (first
                [ apply conj
                | exact I
                | reflexivity
                | split; reflexivity
                | intro H; destruct H as [E | [E | E]];
                    first [reflexivity | exfalso; revert E; apply Pos.eqb_neq; reflexivity]
                | eexists _, _; refine (conj _ (conj _ eq_refl)); [auto | lia]]).
    - split; [apply Mem.unchanged_on_refl | split; [exact Hcur |]].
      intros id [-> | [-> | ->]] v E; cbn in E; injection E as <-; left; reflexivity. }
  exact (proj1 Hinv).
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `behavior_actions.f_bhv_ship_part_3_loop`**:
    Executes the ENTIRE lifted `-DVERSION_JP=1` `bhv_ship_part_3_loop()` body inside
    `jrb_linked_core lp` (consuming ONLY `JRBTopSpec.spec_extcall_abi_ok` +
    `gSineTable_intact`, ZERO extra extcall hypotheses!):
      - Proves post-frame `o->oFaceAnglePitch = p` with **`-1024 <= Int.signed p <= 1024`**,
      - Proves post-frame `o->oFaceAngleRoll = 0`,
      - Inductively preserves **`o->oShipPart3UnkF8 = 0`** and **`gSineTable_intact`**. *)
Theorem op_bhv_ship_part_3_loop_eval_funcall :
  forall lp b_save bm b_pool bgcur bsin oo m t m' vres phase0,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "cur_obj_play_sound_1"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b = b_pool) mx my) ->
    Genv.find_symbol (globalenv lp) behavior_actions._gCurrentObject = Some bgcur ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bgcur <> b_pool -> bsin <> b_pool ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr b_pool oo) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint phase0) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) ->
    gSineTable_intact m bsin ->
    eval_funcall function_entry2 (globalenv lp) m (Internal behavior_actions.f_bhv_ship_part_3_loop) nil t m' vres ->
    exists p : int,
      -1024 <= Int.signed p <= 1024 /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p) /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) = Some (Vint Int.zero) /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero).
Proof.
  intros lp b_save bm b_pool bgcur bsin oo m t m' vres phase0
         Hcore Habi Hs1_ext Hsym_cur Hsym_sin Hne_cur Hne_sin Hoo Hcur Hph0 Hroll0 Hsin Hfc.
  pose proof (jrb_linked_core_has_jrb_object_cenv lp Hcore) as Hce.
  destruct (jrb_linked_core_resolves_ship3_helpers lp Hcore) as (_ & (b_hd & Hsym_hd & Hfp_hd) & Hps1).
  destruct (eval_funcall_no_vars_body _ _ behavior_actions.f_bhv_ship_part_3_loop _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body behavior_actions.f_bhv_ship_part_3_loop] in Hex.
  (* 1-2. Read-only prefix: `_sp1E = (s16)oFaceAnglePitch; _sp1C = (s16)oFaceAngleRoll` *)
  assert (Hseq_3set : forall id1 e1 id2 e2 id3 e3 s2 tA leA mA leB mB outA,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Ssequence (Sset id1 e1) (Ssequence (Sset id2 e2) (Sset id3 e3))) s2) tA leB mB outA ->
    exists le1 t2, exec_stmt function_entry2 (globalenv lp) empty_env le1 mA s2 t2 leB mB outA).
  { clear; intros id1 e1 id2 e2 id3 e3 s2 tA leA mA leB mB outA Hs.
    destruct (exec_seq_inv Hs) as [(? & le1 & m1 & t2 & _ & Hs1 & Hs2) | [Hne Hs1]];
      (destruct (exec_seq_inv Hs1) as [(? & ? & ? & ? & _ & Ha & Hbc) | [Hn1 Ha]];
        [destruct (exec_set_inv Ha) as (? & _ & _ & -> & -> & _);
         destruct (exec_seq_inv Hbc) as [(? & ? & ? & ? & _ & Hb & Hc) | [Hn2 Hb]];
         [destruct (exec_set_inv Hb) as (? & _ & _ & -> & -> & _);
          destruct (exec_set_inv Hc) as (? & _ & _ & -> & -> & Ho)
         | destruct (exec_set_inv Hb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
        | destruct (exec_set_inv Ha) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]);
      [eexists _, _; exact Hs2 | exact (False_ind _ (Hne Ho))]. }
  destruct (Hseq_3set _ _ _ _ _ _ _ _ _ _ _ _ _ Hex) as (le1 & t1 & Hex1).
  destruct (Hseq_3set _ _ _ _ _ _ _ _ _ _ _ _ _ Hex1) as (le2 & t2 & Hex2).
  clear Hex Hex1.
  (* 3. `cur_obj_set_pos_to_home_with_debug()` — preserves all bytes `>= oo + 208` and `b <> b_pool` *)
  destruct (exec_seq_inv Hex2) as [(t3a & le3 & m3 & t3b & _ & Hcall3 & Hex3) | [Hne Hcall3]];
    [| destruct (exec_call_inv Hcall3) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_inv Hcall3) as (? & ? & ? & vf3 & vargs3 & fd3 & vr3 & _ & Ha3 & Hargs3 & Hff3 & _ & Hfc3 & -> & _).
  inv Hargs3.
  assert (Hfd3 : fd3 = Internal object_helpers.f_cur_obj_set_pos_to_home_with_debug)
    by (eapply ose_call_resolve_lp; [exists b_hd; split; [exact Hsym_hd | exact Hfp_hd] | exact Ha3 | exact Hff3]); subst fd3.
  pose proof (op_cur_obj_set_pos_to_home_with_debug_unchanged _ _ _ _ _ _ _ _ Hcore Hsym_cur Hcur Hne_cur Hoo Hfc3) as Hu3.
  assert (Hcur3 : Mem.load Mint32 m3 bgcur 0 = Some (Vptr b_pool oo))
    by (eapply Mem.load_unchanged_on; [exact Hu3 | intros ? _; left; exact Hne_cur | exact Hcur]).
  assert (Hph3 : Mem.load Mint32 m3 b_pool (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint phase0))
    by (eapply Mem.load_unchanged_on; [exact Hu3 | intros oX HoX; right; unfold OBJ_UNKF4_OFF in *; cbn [size_chunk] in HoX; lia | exact Hph0]).
  assert (Hroll3 : Mem.load Mint32 m3 b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero))
    by (eapply Mem.load_unchanged_on; [exact Hu3 | intros oX HoX; right; unfold OBJ_UNKF8_OFF in *; cbn [size_chunk] in HoX; lia | exact Hroll0]).
  assert (Hsin3 : gSineTable_intact m3 bsin)
    by (eapply gSineTable_intact_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? ->; left; exact Hne_sin] | exact Hsin]).
  (* 4. `o->rawData.asS32[27] += 256` *)
  destruct (exec_seq_inv Hex3) as [(t4a & le4 & m4 & t4b & _ & Hinc4 & Hex4) | [Hne Hinc4]];
    [| destruct (exec_seq_inv Hinc4) as [(? & ? & ? & ? & _ & _ & Hx) | [_ Hx]];
       [destruct (exec_seq_inv Hx) as [(? & ? & ? & ? & _ & _ & Hy) | [_ Hy]];
        [destruct (exec_seq_inv Hy) as [(? & ? & ? & ? & _ & _ & Hz) | [_ Hz]];
         [destruct (exec_assign_inv Hz) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
         | destruct (exec_set_inv Hz) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
        | destruct (exec_set_inv Hy) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]
       | destruct (exec_set_inv Hx) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  assert (Hst4 : Mem.store Mint32 m3 b_pool (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) (Vint (Int.add phase0 (Int.repr 256))) = Some m4).
  { destruct (exec_seq_inv Hinc4) as [(? & le4a & m4a & ? & _ & HsA & HsB) | [Hne HsA]];
      [| destruct (exec_set_inv HsA) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv HsA) as (vA & HvA & _ & -> & -> & _); pose proof (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym_cur Hcur3 HvA) as ->.
    destruct (exec_seq_inv HsB) as [(? & le4b & m4b & ? & _ & HsC & HsD) | [Hne HsC]];
      [| destruct (exec_set_inv HsC) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv HsC) as (vC & HvC & _ & -> & -> & _); pose proof (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym_cur Hcur3 HvC) as ->.
    destruct (exec_seq_inv HsD) as [(? & le4c & m4c & ? & _ & HsE & HsF) | [Hne HsE]];
      [| destruct (exec_set_inv HsE) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv HsE) as (vE & HvE & _ & -> & -> & _).
    inv HvE.
    assert (Ht18 : (PTree.set behavior_actions._t'18 (Vptr b_pool oo) (PTree.set behavior_actions._t'17 (Vptr b_pool oo) le2)) ! behavior_actions._t'18 = Some (Vptr b_pool oo))
      by (rewrite PTree.gss; reflexivity).
    destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Ht18 (eval_idx_const _ _ _ 27) eq_refl ltac:(eassumption)) as (-> & -> & ->).
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
    rewrite (obj_field_ofs_add oo 27 ltac:(lia) ltac:(lia)) in *; change (136 + 4 * 27) with OBJ_UNKF4_OFF in *.
    lazymatch goal with Hld : Mem.load Mint32 m3 b_pool _ = Some _ |- _ => rewrite Hph3 in Hld; injection Hld as <- end.
    destruct (exec_assign_inv HsF) as (b4 & o4 & bf4 & v4a & v4b & Hl4 & Hr4 & Hc4 & Ha4 & _ & _).
    assert (Ht17 : (PTree.set behavior_actions._t'19 (Vint phase0) (PTree.set behavior_actions._t'18 (Vptr b_pool oo) (PTree.set behavior_actions._t'17 (Vptr b_pool oo) le2))) ! behavior_actions._t'17 = Some (Vptr b_pool oo))
      by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss; reflexivity).
    destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Ht17 (eval_idx_const _ _ _ 27) eq_refl Hl4) as (-> & -> & ->).
    inv Hr4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar behavior_actions._t'19 _) _ |- _ => inv He; [lazymatch goal with E : _ ! behavior_actions._t'19 = Some _ |- _ => rewrite PTree.gss in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 256) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite op_sem_add_tint in Hs; injection Hs as <- end.
    cbn [typeof] in Hc4; rewrite op_sem_cast_tint_tint in Hc4; injection Hc4 as <-.
    inv_assign Ha4.
    rewrite (obj_field_ofs_add oo 27 ltac:(lia) ltac:(lia)) in *; change (136 + 4 * 27) with OBJ_UNKF4_OFF in *; assumption. }
  set (phase1 := Int.add phase0 (Int.repr 256)) in *.
  assert (Hcur4 : Mem.load Mint32 m4 bgcur 0 = Some (Vptr b_pool oo))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4); [exact Hcur3 | left; exact Hne_cur]).
  assert (Hph4 : Mem.load Mint32 m4 b_pool (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint phase1))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst4); reflexivity).
  assert (Hroll4 : Mem.load Mint32 m4 b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4); [exact Hroll3 | right; unfold OBJ_UNKF4_OFF, OBJ_UNKF8_OFF; cbn [size_chunk]; lia]).
  assert (Hsin4 : gSineTable_intact m4 bsin)
    by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst4 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin3]).
  (* 5. `s_ship3_set_pitch` via `OpJRBObjects.op_ship3_set_pitch_bounded` + `gSineTable_all_in_unit_interval` *)
  set (idx1 := Int.shr (Int.zero_ext 16 phase1) (Int.repr 4)).
  assert (Hidx1 : 0 <= Int.signed idx1 < 4096).
  { unfold idx1.
    assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 phase1) < 65536)
      by (rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 16) with 65536; apply Z_mod_lt; lia).
    unfold Int.shr.
    rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 phase1)) by (unfold Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; cbn; lia).
    rewrite (Int.unsigned_repr 4) by (unfold Int.max_unsigned, Int.modulus, two_power_nat; cbn; lia).
    rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 4) with 16.
    assert (Hd : 0 <= Int.unsigned (Int.zero_ext 16 phase1) / 16 < 4096)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; cbn; lia); exact Hd. }
  destruct (gSineTable_all_in_unit_interval (Int.signed idx1) ltac:(lia)) as (s1 & Hnth1 & Hfs1 & Hbs1).
  pose proof (Hsin4 (Int.signed idx1) s1 ltac:(lia) Hnth1) as Hld_s1.
  destruct (exec_seq_inv Hex4) as [(t5a & le5 & m5 & t5b & _ & Hsp5 & Hex5) | [Hne Hsp5]];
    [| destruct (op_ship3_set_pitch_bounded (globalenv lp) le4 m4 bgcur bsin b_pool oo phase1 s1 _ _ _ _
                    Hce Hsym_cur Hsym_sin Hcur4 Hoo Hph4 Hld_s1 Hfs1 Hbs1 Hsp5) as (_ & _ & Ho & _); exact (False_ind _ (Hne Ho))].
  destruct (op_ship3_set_pitch_bounded (globalenv lp) le4 m4 bgcur bsin b_pool oo phase1 s1 _ _ _ _
              Hce Hsym_cur Hsym_sin Hcur4 Hoo Hph4 Hld_s1 Hfs1 Hbs1 Hsp5) as (p & _ & _ & Hst5 & Hp_bnd).
  assert (Hcur5 : Mem.load Mint32 m5 bgcur 0 = Some (Vptr b_pool oo))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5); [exact Hcur4 | left; exact Hne_cur]).
  assert (Hpitch5 : Mem.load Mint32 m5 b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst5); reflexivity).
  assert (Hroll5 : Mem.load Mint32 m5 b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5); [exact Hroll4 | right; unfold OBJ_FACE_PITCH_OFF, OBJ_UNKF8_OFF; cbn [size_chunk]; lia]).
  assert (Hsin5 : Mem.load Mfloat32 m5 bsin 0 = Some (Vsingle Float32.zero)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5); [| left; exact Hne_sin].
    exact (Hsin4 0 Float32.zero ltac:(lia) gSineTable_entry0_zero). }
  (* 6. `s_ship3_set_roll` via `OpJRBObjects.op_ship3_set_roll_zero` + `gSineTable_entry0_zero` *)
  destruct (exec_seq_inv Hex5) as [(t6a & le6 & m6 & t6b & _ & Hsr6 & Hex6) | [Hne Hsr6]];
    [| destruct (op_ship3_set_roll_zero (globalenv lp) le5 m5 bgcur bsin b_pool oo _ _ _ _
                  Hce Hsym_cur Hsym_sin Hcur5 Hoo Hroll5 Hsin5 Hsr6) as (_ & Ho & _); exact (False_ind _ (Hne Ho))].
  destruct (op_ship3_set_roll_zero (globalenv lp) le5 m5 bgcur bsin b_pool oo _ _ _ _
              Hce Hsym_cur Hsym_sin Hcur5 Hoo Hroll5 Hsin5 Hsr6) as (_ & _ & Hst6).
  assert (Hcur6 : Mem.load Mint32 m6 bgcur 0 = Some (Vptr b_pool oo))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6); [exact Hcur5 | left; exact Hne_cur]).
  assert (Hpitch6 : Mem.load Mint32 m6 b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6); [exact Hpitch5 | right; unfold OBJ_FACE_PITCH_OFF, OBJ_FACE_ROLL_OFF; cbn [size_chunk]; lia]).
  assert (Hfroll6 : Mem.load Mint32 m6 b_pool (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) = Some (Vint Int.zero))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst6); reflexivity).
  assert (Hroll6 : Mem.load Mint32 m6 b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6); [exact Hroll5 | right; unfold OBJ_FACE_ROLL_OFF, OBJ_UNKF8_OFF; cbn [size_chunk]; lia]).
  (* 7-8. `oAngleVelPitch@276` & `oAngleVelRoll@284` (pure writes to indices 35 & 37, zero calls) *)
  destruct (exec_seq_inv Hex6) as [(t7a & le7 & m7 & t7b & _ & Hav7 & Hex7) | [Hne Hav7]];
    [| destruct (exec_seq_inv Hav7) as [(? & ? & ? & ? & _ & _ & H2) | [Hn H1]];
       [destruct (exec_seq_inv H2) as [(? & ? & ? & ? & _ & _ & H4) | [Hn2 H3]];
        [destruct (exec_seq_inv H4) as [(? & ? & ? & ? & _ & _ & H6) | [Hn3 H5]];
         [destruct (exec_assign_inv H6) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
         | destruct (exec_set_inv H5) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn3 Ho))]
        | destruct (exec_set_inv H3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]].
  destruct (exec_seq_inv Hex7) as [(t8a & le8 & m8 & t8b & _ & Hav8 & Hex8) | [Hne Hav8]];
    [| destruct (exec_seq_inv Hav8) as [(? & ? & ? & ? & _ & _ & H2) | [Hn H1]];
       [destruct (exec_seq_inv H2) as [(? & ? & ? & ? & _ & _ & H4) | [Hn2 H3]];
        [destruct (exec_seq_inv H4) as [(? & ? & ? & ? & _ & _ & H6) | [Hn3 H5]];
         [destruct (exec_assign_inv H6) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
         | destruct (exec_set_inv H5) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn3 Ho))]
        | destruct (exec_set_inv H3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]].
  assert (Havel_step : forall tid1 tid2 tid3 idx18 ofs18 idx_dst leX mX tX leY mY outX,
    idx_dst = 35 \/ idx_dst = 37 ->
    tid1 <> tid2 -> tid1 <> tid3 ->
    Mem.load Mint32 mX b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p) ->
    Mem.load Mint32 mX b_pool (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) = Some (Vint Int.zero) ->
    Mem.load Mint32 mX b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) ->
    Mem.load Mint32 mX bgcur 0 = Some (Vptr b_pool oo) ->
    exec_stmt function_entry2 (globalenv lp) empty_env leX mX
      (Ssequence (Sset tid1 (Evar behavior_actions._gCurrentObject (tptr (Tstruct behavior_actions._Object noattr))))
        (Ssequence (Sset tid2 (Evar behavior_actions._gCurrentObject (tptr (Tstruct behavior_actions._Object noattr))))
          (Ssequence (Sset tid3 (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar tid2 (tptr (Tstruct behavior_actions._Object noattr))) (Tstruct behavior_actions._Object noattr))
                        behavior_actions._rawData (Tunion behavior_actions.__727 noattr)) behavior_actions._asS32 (tarray tint 80))
                        (Ebinop Oadd (Econst_int (Int.repr idx18) tint) (Econst_int (Int.repr ofs18) tint) tint) (tptr tint)) tint))
            (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar tid1 (tptr (Tstruct behavior_actions._Object noattr))) (Tstruct behavior_actions._Object noattr))
                        behavior_actions._rawData (Tunion behavior_actions.__727 noattr)) behavior_actions._asS32 (tarray tint 80))
                        (Econst_int (Int.repr idx_dst) tint) (tptr tint)) tint)
              (Ebinop Osub (Etempvar tid3 tint) (Etempvar (if Z.eqb idx_dst 35 then behavior_actions._sp1E else behavior_actions._sp1C) tshort) tint)))))
      tX leY mY outX ->
    Mem.load Mint32 mY b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p) /\
    Mem.load Mint32 mY b_pool (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) = Some (Vint Int.zero) /\
    Mem.load Mint32 mY b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) /\
    Mem.load Mint32 mY bgcur 0 = Some (Vptr b_pool oo)).
  { clear Hcore Hex2 Hex3 Hex4 Hex5 Hex6 Hex7 Hex8 Hav7 Hav8 Hfc.
    intros tid1 tid2 tid3 idx18 ofs18 idx_dst leX mX tX leY mY outX Hidx Hn12 Hn13 HpX HfrX HrX HcX Hst.
    destruct (exec_seq_inv Hst) as [(? & leA & mA & ? & _ & H1 & H2) | [Hn H1]];
      [| destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H1) as (v1 & Hv1 & _ & -> & -> & _); pose proof (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym_cur HcX Hv1) as ->.
    destruct (exec_seq_inv H2) as [(? & leB & mB & ? & _ & H3 & H4) | [Hn H3]];
      [| destruct (exec_set_inv H3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H3) as (v2 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv H4) as [(? & leC & mC & ? & _ & H5 & H6) | [Hn H5]];
      [| destruct (exec_set_inv H5) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H5) as (v3 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv H6) as (bD & oD & bfD & vDa & vDb & HlD & _ & _ & HaD & _ & _).
    assert (Htid1 : (PTree.set tid3 v3 (PTree.set tid2 v2 (PTree.set tid1 (Vptr b_pool oo) leX))) ! tid1 = Some (Vptr b_pool oo))
      by (rewrite PTree.gso by exact Hn13; rewrite PTree.gso by exact Hn12; apply PTree.gss).
    destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid1 (eval_idx_const _ _ _ idx_dst) eq_refl HlD) as (-> & -> & ->).
    inv_assign HaD.
    rewrite (obj_field_ofs_add oo idx_dst ltac:(lia) ltac:(lia)) in *.
    lazymatch goal with HstD : Mem.store Mint32 _ _ _ _ = Some _ |- _ =>
      repeat split;
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ HstD); [exact HpX | right; unfold OBJ_FACE_PITCH_OFF; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ HstD); [exact HfrX | right; unfold OBJ_FACE_ROLL_OFF; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ HstD); [exact HrX | right; unfold OBJ_UNKF8_OFF; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ HstD); [exact HcX | left; exact Hne_cur] ] end. }
  destruct (Havel_step behavior_actions._t'6 behavior_actions._t'7 behavior_actions._t'8 18 0 35 _ _ _ _ _ _
              (or_introl eq_refl) (ltac:(apply Pos.eqb_neq; reflexivity)) (ltac:(apply Pos.eqb_neq; reflexivity))
              Hpitch6 Hfroll6 Hroll6 Hcur6 Hav7) as (Hp7 & Hfr7 & Hr7 & Hc7).
  destruct (Havel_step behavior_actions._t'3 behavior_actions._t'4 behavior_actions._t'5 18 2 37 _ _ _ _ _ _
              (or_intror eq_refl) (ltac:(apply Pos.eqb_neq; reflexivity)) (ltac:(apply Pos.eqb_neq; reflexivity))
              Hp7 Hfr7 Hr7 Hc7 Hav8) as (Hp8 & Hfr8 & Hr8 & _).
  (* 9. Optional sound tail: `if (gMarioObject->oPosY > 1000.0f) cur_obj_play_sound_1(...)` *)
  destruct (exec_seq_inv Hex8) as [(? & le9a & m9a & ? & _ & Hs9a & Hex9b) | [Hne Hs9a]];
    [| destruct (exec_set_inv Hs9a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs9a) as (? & _ & _ & -> & -> & _).
  destruct (exec_seq_inv Hex9b) as [(? & le9b & m9b & ? & _ & Hs9b & Hif9) | [Hne Hs9b]];
    [| destruct (exec_set_inv Hs9b) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs9b) as (? & _ & _ & -> & -> & _).
  destruct (exec_if_inv Hif9) as (? & b9 & _ & _ & Hbr9).
  destruct b9.
  - destruct (exec_call_var_inv Hbr9) as (vf9 & vargs9 & fd9 & vr9 & Ha9 & _ & Hff9 & Hfc9 & _ & _).
    pose proof (ose_call_resolve_lp Hps1 Ha9 Hff9) as ->.
    inv Hfc9.
    pose proof (Hs1_ext _ _ _ _ _ _ ltac:(eassumption)) as Hu_snd.
    exists p; split; [exact Hp_bnd | repeat split;
      (eapply Mem.load_unchanged_on; [exact Hu_snd | intros ? _; reflexivity | assumption])].
  - destruct (exec_skip_inv Hbr9) as (_ & _ & -> & _).
    exists p; split; [exact Hp_bnd | repeat split; assumption].
Qed.

(* ======================================================================= *)
(* 4. End-to-End Boat Clight -> `JRBDynamicMesh` & Outdoor Safety Bridge   *)
(* ======================================================================= *)

(** **END-TO-END BOAT `ClightBigstep` BRIDGE (`op_ship3_clight_to_dynamic_mesh_safe`)**:
    Ties an actual `ClightBigstep.eval_funcall` execution of the linked
    `behavior_actions.f_bhv_ship_part_3_loop` + `math_util.v_gSineTable`
    directly to:
      1. Bounded pitch `|Int.signed p| <= 1024`, zero roll (`roll = 0`), and
         inductively preserved `oShipPart3UnkF8 = 0`,
      2. Exact IEEE-754 `gSineTable` trig values `(sin_f, cos_f)` at `p`
         satisfying `B2R sin_f ∈ [-981/10000, +981/10000]` and
         `B2R cos_f ∈ [9951/10000, 1]`,
      3. `JRBDynamicMesh` soundness (`rot_interval_sound_R` at `(B2R cos_f, B2R sin_f)`,
         exact 6 candidate HSW tris, ZERO self-wall & static-wall uphill pins,
         `bhvJRBSlidingBox` strictly above Water Box 0 `worldY >= 1210 > 1044 > 1024`),
      4. `OpQuarterStepAndPlatform` strict outdoor platform-displacement containment:
         - Ship 3: `z' = 2375 + ly * B2R sin_f + lz * B2R cos_f > 260 > -669 > -906`,
         - Sliding Box: `z' > 2500 > -669 > -906`. *)
Theorem op_ship3_clight_to_dynamic_mesh_safe :
  forall lp b_save bm b_pool bgcur bsin oo m t m' vres phase0,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "cur_obj_play_sound_1"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b = b_pool) mx my) ->
    Genv.find_symbol (globalenv lp) behavior_actions._gCurrentObject = Some bgcur ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bgcur <> b_pool -> bsin <> b_pool ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr b_pool oo) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint phase0) ->
    Mem.load Mint32 m b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) ->
    gSineTable_intact m bsin ->
    eval_funcall function_entry2 (globalenv lp) m (Internal behavior_actions.f_bhv_ship_part_3_loop) nil t m' vres ->
    exists (p : int) (sin_f cos_f : float32),
      (* 1. Post-frame Clight memory guarantees *)
      -1024 <= Int.signed p <= 1024 /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) = Some (Vint p) /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) = Some (Vint Int.zero) /\
      Mem.load Mint32 m' b_pool (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) /\
      (* 2. Exact gSineTable entries at `p` *)
      let idx := Int.signed (Int.shr (Int.zero_ext 16 p) (Int.repr 4)) in
      nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat idx) = Some (Init_float32 sin_f) /\
      nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (1024 + idx)) = Some (Init_float32 cos_f) /\
      (- (981 / 10000) <= B2R 24 128 sin_f <= 981 / 10000)%R /\
      (9951 / 10000 <= B2R 24 128 cos_f <= 1)%R /\
      (* 3. JRBDynamicMesh interval soundness + 0 uphill pins + SlidingBox above water *)
      (forall y z : Z,
        (IZR (rot_y_lo_s y z) / 10000 <= IZR y * B2R 24 128 cos_f - IZR z * B2R 24 128 sin_f <= IZR (rot_y_hi_s y z) / 10000)%R /\
        (IZR (rot_y_lo_s y z) / 10000 <= IZR y * B2R 24 128 cos_f + IZR z * B2R 24 128 sin_f <= IZR (rot_y_hi_s y z) / 10000)%R) /\
      map t_idx ship3_hsw_cands = [71; 80; 81; 119; 120; 128] /\
      forallb (fun f => forallb (fun w => if (t_idx w =? t_idx f) || negb (local_bbox_near f w) then true else ship3_pair_dot_strictly_neg f w) ship3_band_walls) ship3_hsw_cands = true /\
      forallb static_wall_far_from_ship3_hsw JRBGeometry.jrb_area1_tris = true /\
      (forall rel_z ly lz : R,
        (541 <= rel_z <= 2171)%R -> (0 <= ly <= 154)%R -> (-76 <= lz <= 77)%R ->
        let world_y := (820 + (614 + ly) * B2R 24 128 cos_f - (rel_z + lz) * B2R 24 128 sin_f)%R in
        (1210 <= world_y)%R /\ (1044 < world_y)%R /\ (1024 < world_y)%R) /\
      (* 4. OpQuarterStepAndPlatform strict outdoor containment (`z' > 260 > -669 > -906`) *)
      (forall ly lz : R,
        (-511 <= ly <= 1700)%R -> (-1945 <= lz <= 3482)%R ->
        let z' := (2375 + ly * B2R 24 128 sin_f + lz * B2R 24 128 cos_f)%R in
        (260 < z')%R /\ (-669 < z')%R /\ (-906 < z')%R) /\
      (forall rel_z vel_z dy dz : R,
        (541 <= rel_z <= 2171)%R -> (-30 <= vel_z <= 30)%R -> (-210 <= dy <= 210)%R -> (-210 <= dz <= 210)%R ->
        let box_z := (2375 + 614 * B2R 24 128 sin_f + rel_z * B2R 24 128 cos_f)%R in
        let z' := (box_z + vel_z + dy * B2R 24 128 sin_f + dz * B2R 24 128 cos_f)%R in
        (2500 < z')%R /\ (-669 < z')%R /\ (-906 < z')%R).
Proof.
  intros lp b_save bm b_pool bgcur bsin oo m t m' vres phase0
         Hcore Habi Hs1_ext Hsym_cur Hsym_sin Hne_cur Hne_sin Hoo Hcur Hph0 Hroll0 Hsin Hfc.
  destruct (op_bhv_ship_part_3_loop_eval_funcall lp b_save bm b_pool bgcur bsin oo m t m' vres phase0
              Hcore Habi Hs1_ext Hsym_cur Hsym_sin Hne_cur Hne_sin Hoo Hcur Hph0 Hroll0 Hsin Hfc)
    as (p & Hp_bnd & Hpitch & Hfroll & Hunkf8).
  pose proof (gSineTable_ship3_pitch_trig_bounds (Int.signed p) Hp_bnd) as Htrig.
  rewrite Int.repr_signed in Htrig.
  destruct Htrig as (sin_f & cos_f & _ & Hns & Hnc & _ & _ & Hbs & Hbc).
  destruct jrb_dynamic_platforms_displaced_strictly_outdoors as (Hout_ship & Hout_box & _).
  exists p, sin_f, cos_f.
  split; [exact Hp_bnd | split; [exact Hpitch | split; [exact Hfroll | split; [exact Hunkf8 |
  split; [exact Hns | split; [exact Hnc | split; [exact Hbs | split; [exact Hbc |
  split; [intros y z; exact (rot_interval_sound_R y z _ _ Hbc Hbs) |
  split; [exact (proj1 ship3_only_6_candidate_hsw_tris) |
  split; [exact ship3_zero_self_wall_uphill_pins |
  split; [exact ship3_zero_static_wall_uphill_pins |
  split; [intros rel_z ly lz Hrz Hly Hlz; pose proof (sliding_box_always_above_water_box_0 (B2R 24 128 cos_f) (B2R 24 128 sin_f) rel_z ly lz ltac:(lra) Hbs Hrz Hly Hlz) as Hsb; cbv zeta in Hsb; destruct Hsb; nra |
  split; [intros ly lz Hly Hlz; destruct (Hout_ship _ _ ly lz Hbc Hbs Hly Hlz) as [H260 H906]; lra |
          intros rel_z vel_z dy dz Hrz Hvz Hdy Hdz; destruct (Hout_box _ _ rel_z vel_z dy dz Hbc Hbs Hrz Hvz Hdy Hdz) as [H2500 H906]; lra]]]]]]]]]]]]]].
Qed.

Definition op_boat_clight_bridge_certified :=
  ( jrb_linked_core_resolves_gSineTable,
    init_mem_gSineTable_intact,
    gSineTable_length,
    gSineTable_entry0_zero,
    gSineTable_all_in_unit_interval,
    gSineTable_ship3_pitch_trig_bounds,
    op_bhv_ship_part_3_loop_eval_funcall,
    op_ship3_clight_to_dynamic_mesh_safe ).

