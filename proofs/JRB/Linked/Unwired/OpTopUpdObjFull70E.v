(* ======================================================================= *)
(* OpTopUpdObjFull70E.v -- Direct 70-TU `ClightBigstep` Proofs for:        *)
(*   1. Exact `Object`/`MarioState` composite layouts on `jrb_linked_70`.  *)
(*   2. `update_mario_platform`: reuses `tmi_find_floor_frame` + exact     *)
(*      `mobj_temps` switch-body induction to frame ALL of `gObjectPool`   *)
(*      outside `gMarioObject->platform@532` (hence `@308` unconditionally).*)
(* ZERO `Admitted`, ZERO custom axioms, <= 340 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util object_list_processor surface_load surface_collision platform_displacement object_collision debug object_helpers.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopMarioGeoInputsC
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C.
Local Open Scope Z_scope.
Definition uo_cenv_obj_ms_ext (ge : genv) : Prop :=
  (exists co, (genv_cenv ge) ! object_list_processor._Object = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) object_collision._collidedObjInteractTypes (co_members co) = OK (112, Full) /\
    field_offset (genv_cenv ge) object_list_processor._activeFlags (co_members co) = OK (116, Full) /\
    field_offset (genv_cenv ge) object_collision._numCollidedObjs (co_members co) = OK (118, Full) /\
    field_offset (genv_cenv ge) object_collision._collidedObjs (co_members co) = OK (120, Full) /\
    field_offset (genv_cenv ge) object_list_processor._rawData (co_members co) = OK (136, Full) /\
    field_offset (genv_cenv ge) object_list_processor._platform (co_members co) = OK (532, Full) /\
    sizeof (genv_cenv ge) (Tstruct object_list_processor._Object noattr) = 608) /\
  (exists co, (genv_cenv ge) ! platform_displacement._MarioState = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) mario._action (co_members co) = OK (12, Full) /\
    field_offset (genv_cenv ge) platform_displacement._faceAngle (co_members co) = OK (44, Full) /\
    field_offset (genv_cenv ge) platform_displacement._pos (co_members co) = OK (60, Full) /\
    field_offset (genv_cenv ge) mario._marioObj (co_members co) = OK (136, Full) /\
    field_offset (genv_cenv ge) mario._controller (co_members co) = OK (156, Full) /\
    sizeof (genv_cenv ge) (Tstruct platform_displacement._MarioState noattr) = 200).
Local Lemma uo_cenv_obj_ms_ext_chk : forall (ce : composite_env),
  match ce ! object_list_processor._Object, ce ! platform_displacement._MarioState with | Some c1, Some c2 => match co_su c1, co_su c2,
            field_offset ce object_collision._collidedObjInteractTypes (co_members c1), field_offset ce object_list_processor._activeFlags (co_members c1),
            field_offset ce object_collision._numCollidedObjs (co_members c1), field_offset ce object_collision._collidedObjs (co_members c1),
            field_offset ce object_list_processor._rawData (co_members c1), field_offset ce object_list_processor._platform (co_members c1),
            field_offset ce mario._action (co_members c2), field_offset ce platform_displacement._faceAngle (co_members c2),
            field_offset ce platform_displacement._pos (co_members c2), field_offset ce mario._marioObj (co_members c2),
            field_offset ce mario._controller (co_members c2) with | Struct, Struct,
        OK (o1, Full), OK (o2, Full), OK (o3, Full), OK (o4, Full), OK (o5, Full), OK (o6, Full),
        OK (m1, Full), OK (m2, Full), OK (m3, Full), OK (m4, Full), OK (m5, Full) =>
          Z.eqb o1 112 && Z.eqb o2 116 && Z.eqb o3 118 && Z.eqb o4 120 && Z.eqb o5 136 && Z.eqb o6 532 &&
          Z.eqb (co_sizeof c1) 608 && complete_members ce (co_members c1) && Z.eqb m1 12 && Z.eqb m2 44 && Z.eqb m3 60 && Z.eqb m4 136 && Z.eqb m5 156 &&
          Z.eqb (co_sizeof c2) 200 && complete_members ce (co_members c2) | _, _, _, _, _, _, _, _, _, _, _, _, _ => false end
  | _, _ => false end = true -> (exists c1, ce ! object_list_processor._Object = Some c1 /\ co_su c1 = Struct /\
     field_offset ce object_collision._collidedObjInteractTypes (co_members c1) = OK (112, Full) /\
     field_offset ce object_list_processor._activeFlags (co_members c1) = OK (116, Full) /\
     field_offset ce object_collision._numCollidedObjs (co_members c1) = OK (118, Full) /\
     field_offset ce object_collision._collidedObjs (co_members c1) = OK (120, Full) /\
     field_offset ce object_list_processor._rawData (co_members c1) = OK (136, Full) /\
     field_offset ce object_list_processor._platform (co_members c1) = OK (532, Full) /\
     co_sizeof c1 = 608 /\ complete_members ce (co_members c1) = true) /\
  (exists c2, ce ! platform_displacement._MarioState = Some c2 /\ co_su c2 = Struct /\ field_offset ce mario._action (co_members c2) = OK (12, Full) /\
     field_offset ce platform_displacement._faceAngle (co_members c2) = OK (44, Full) /\
     field_offset ce platform_displacement._pos (co_members c2) = OK (60, Full) /\ field_offset ce mario._marioObj (co_members c2) = OK (136, Full) /\
     field_offset ce mario._controller (co_members c2) = OK (156, Full) /\ co_sizeof c2 = 200 /\ complete_members ce (co_members c2) = true).
Proof.
  intros ce H; destruct (ce ! object_list_processor._Object) as [c1|] eqn:E1; [| discriminate];
  destruct (ce ! platform_displacement._MarioState) as [c2|] eqn:E2; [| discriminate];
  destruct (co_su c1) eqn:S1; [| discriminate]; destruct (co_su c2) eqn:S2; [| discriminate];
  destruct (field_offset ce object_collision._collidedObjInteractTypes (co_members c1)) as [[o1 [|]]|] eqn:F1; try discriminate;
  destruct (field_offset ce object_list_processor._activeFlags (co_members c1)) as [[o2 [|]]|] eqn:F2; try discriminate;
  destruct (field_offset ce object_collision._numCollidedObjs (co_members c1)) as [[o3 [|]]|] eqn:F3; try discriminate;
  destruct (field_offset ce object_collision._collidedObjs (co_members c1)) as [[o4 [|]]|] eqn:F4; try discriminate;
  destruct (field_offset ce object_list_processor._rawData (co_members c1)) as [[o5 [|]]|] eqn:F5; try discriminate;
  destruct (field_offset ce object_list_processor._platform (co_members c1)) as [[o6 [|]]|] eqn:F6; try discriminate;
  destruct (field_offset ce mario._action (co_members c2)) as [[m1 [|]]|] eqn:M1; try discriminate;
  destruct (field_offset ce platform_displacement._faceAngle (co_members c2)) as [[m2 [|]]|] eqn:M2; try discriminate;
  destruct (field_offset ce platform_displacement._pos (co_members c2)) as [[m3 [|]]|] eqn:M3; try discriminate;
  destruct (field_offset ce mario._marioObj (co_members c2)) as [[m4 [|]]|] eqn:M4; try discriminate;
  destruct (field_offset ce mario._controller (co_members c2)) as [[m5 [|]]|] eqn:M5; try discriminate;
  repeat match goal with H0 : (_ && _)%bool = true |- _ => apply andb_prop in H0 as [? ?] end;
  repeat match goal with H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0 end; subst; split; [exists c1; auto 12 | exists c2; auto 12].
Qed.
Lemma uo70_cenv_obj_ms_ext : forall lp, jrb_linked_full_70 lp -> uo_cenv_obj_ms_ext (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_pd lp H70) as Lpd.
  destruct (uo_cenv_obj_ms_ext_chk (prog_comp_env platform_displacement.prog) (ltac:(vm_compute; reflexivity)))
    as [(c1 & E1 & S1 & F1 & F2 & F3 & F4 & F5 & F6 & Z1 & Hcm1) (c2 & E2 & S2 & M1 & M2 & M3 & M4 & M5 & Z2 & Hcm2)]; split.
  - exists c1; repeat split; try exact (linkorder_genv_cenv_extends lp _ _ _ Lpd E1); try exact S1;
      try (rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lpd Hcm1); assumption).
    cbn [sizeof]; rewrite (linkorder_genv_cenv_extends lp _ _ _ Lpd E1); exact Z1.
  - exists c2; repeat split; try exact (linkorder_genv_cenv_extends lp _ _ _ Lpd E2); try exact S2;
      try (rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lpd Hcm2); assumption).
    cbn [sizeof]; rewrite (linkorder_genv_cenv_extends lp _ _ _ Lpd E2); exact Z2.
Qed.
Local Lemma uo_absf_unch : forall (ge : genv) m va t m' vr,
  eval_funcall function_entry2 ge m (Internal object_helpers.f_absf) va t m' vr -> m' = m /\ t = E0.
Proof.
  intros ge m va t m' vr Hfc; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [object_helpers.f_absf fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with Hal : alloc_variables _ _ _ nil _ _ |- _ => inv Hal end;
  lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
    inv Hex; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb; auto end end.
Qed.
Local Lemma uo_eval_gvar_load_e : forall (ge : genv) e le m id ty ch b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch -> eval_expr ge e le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge e le m id ty ch b v He Hs Ham Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof] in *; try rewrite Ham in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; assumption end.
Qed.
Local Lemma uo_eval_gvar_lval_e : forall (ge : genv) e le m id ty b loc ofs bf,
  e ! id = None -> Genv.find_symbol ge id = Some b -> eval_lvalue ge e le m (Evar id ty) loc ofs bf -> loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m id ty b loc ofs bf He Hs Hl; inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; auto]. Qed.
Local Lemma uo_eval_gfun_e : forall (ge : genv) e le m id ty b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hs (ps & r & cc & ->) Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Local Lemma uo_seq_norm_e : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.
Local Lemma uo_alloc_vars_fresh_e : forall (ge : genv) e m vars e' m' b0,
  Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' ->
  Mem.valid_block m' b0 /\ (forall id b ty, e' ! id = Some (b, ty) -> e ! id = Some (b, ty) \/ b <> b0).
Proof.
  intros ge e m vars e' m' b0 Hvb Hal; induction Hal.
  - split; [exact Hvb | intros; left; assumption].
  - destruct (IHHal (Mem.valid_block_alloc _ _ _ _ _ H _ Hvb)) as [Hvb' Hlk]; split; [exact Hvb' |].
    intros id0 b1' ty0 H0; destruct (Hlk _ _ _ H0) as [Hl | Hne]; [| right; exact Hne]. destruct (peq id0 id) as [-> | Hn];
      [rewrite PTree.gss in Hl; inv Hl; right; intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)
      | rewrite PTree.gso in Hl by exact Hn; left; exact Hl].
Qed.
Local Lemma uo_free_unch_e : forall b0 l m m',
  (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate]. eapply Mem.unchanged_on_trans;
  [eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)]
  | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr]].
Qed.
Local Definition ump_mobj_tids : list ident :=
  [platform_displacement._t'13; platform_displacement._t'5; platform_displacement._t'4].
Local Definition is_mptr (ty : type) : bool :=
  match access_mode ty with By_value ch => if chunk_eq ch Mptr then true else false | _ => false end.
Local Lemma is_mptr_spec : forall ty, is_mptr ty = true -> access_mode ty = By_value Mptr.
Proof.
  intros ty H; unfold is_mptr in H; destruct (access_mode ty) as [ch| | |] eqn:Ea; try discriminate;
  destruct (chunk_eq ch Mptr) as [-> |]; [reflexivity | discriminate].
Qed.
Fixpoint ump_sw_ok (s : statement) : bool := match s with | Sskip | Sbreak => true | Sset tid (Evar id t0) =>
      if existsb (Pos.eqb tid) ump_mobj_tids then Pos.eqb id platform_displacement._gMarioObject && is_mptr t0 else true
  | Sset tid _ => negb (existsb (Pos.eqb tid) ump_mobj_tids) | Sassign (Evar id t0) _ => Pos.eqb id platform_displacement._gMarioPlatform && is_mptr t0
  | Sassign (Efield (Ederef (Etempvar tid _) (Tstruct sid _)) fld t0) _ => Pos.eqb sid object_list_processor._Object &&
      Pos.eqb fld object_list_processor._platform && existsb (Pos.eqb tid) ump_mobj_tids && is_mptr t0
  | Ssequence a b | Sifthenelse _ a b => ump_sw_ok a && ump_sw_ok b | Sswitch _ ls => ump_ls_ok ls | _ => false end
with ump_ls_ok (ls : labeled_statements) : bool := match ls with LSnil => true | LScons _ s r => ump_sw_ok s && ump_ls_ok r end.
Local Lemma ump_sw_ok_sel : forall n ls, ump_ls_ok ls = true -> ump_sw_ok (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hs : forall l, ump_ls_ok l = true -> ump_sw_ok (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity). intros n ls H; apply Hs; unfold select_switch.
  assert (Hc : forall l, ump_ls_ok l = true -> ump_ls_ok (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ump_ls_ok l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
        destruct oz as [z|]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc]).
  destruct (Hc ls H); destruct (select_switch_case n ls); assumption.
Qed.
Local Lemma ump_sw_preserves_W : forall (ge : genv) e le m s t le' m' out
    b_mobj b_plat b_pool omobj co_obj (W : block -> Z -> Prop), e ! platform_displacement._gMarioObject = None ->
  e ! platform_displacement._gMarioPlatform = None -> Genv.find_symbol ge platform_displacement._gMarioObject = Some b_mobj ->
  Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj -> co_su co_obj = Struct ->
  field_offset (genv_cenv ge) object_list_processor._platform (co_members co_obj) = OK (532, Full) -> Ptrofs.unsigned omobj + 536 <= Ptrofs.modulus ->
  (forall o, ~ W b_plat o) -> (forall o, Ptrofs.unsigned omobj + 532 <= o < Ptrofs.unsigned omobj + 536 -> ~ W b_pool o) -> (forall o, W b_mobj o) ->
  Mem.load Mptr m b_mobj 0 = Some (Vptr b_pool omobj) -> (forall tid b o, In tid ump_mobj_tids -> le ! tid = Some (Vptr b o) -> b = b_pool /\ o = omobj) ->
  ump_sw_ok s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> Mem.unchanged_on W m m'.
Proof.
  intros ge e le m s t le' m' out b_mobj b_plat b_pool omobj co_obj W He_mo He_mp Sm Sp Cco Suo Fplat Hmod Hne_p Hdisj_532 Hbm Lm Hle0 Hok Hex.
  assert (Hgen : forall s0 e0 le0 m0 t0 le1 m1 out0, exec_stmt function_entry2 ge e0 le0 m0 s0 t0 le1 m1 out0 -> e0 = e -> ump_sw_ok s0 = true ->
    Mem.load Mptr m0 b_mobj 0 = Some (Vptr b_pool omobj) ->
    (forall tid b o, In tid ump_mobj_tids -> le0 ! tid = Some (Vptr b o) -> b = b_pool /\ o = omobj) ->
    Mem.unchanged_on W m0 m1 /\ Mem.load Mptr m1 b_mobj 0 = Some (Vptr b_pool omobj) /\
    (forall tid b o, In tid ump_mobj_tids -> le1 ! tid = Some (Vptr b o) -> b = b_pool /\ o = omobj)).
  { intros s0 e0 le0 m0 t0 le1 m1 out0 He; induction He; intros -> Hok0 Lm0 Htk; cbn [ump_sw_ok] in Hok0; try discriminate;
    try exact (conj (Mem.unchanged_on_refl _ _) (conj Lm0 Htk)).
    - destruct a1; try discriminate.
      + apply andb_prop in Hok0 as [Hid Htp]; apply Pos.eqb_eq in Hid; subst i; apply is_mptr_spec in Htp as Eam.
        destruct (uo_eval_gvar_lval_e _ _ _ _ _ _ _ _ _ _ He_mp Sp H) as (-> & -> & ->). lazymatch goal with Has : assign_loc _ _ _ _ _ Full _ _ |- _ =>
          inv Has; [| lazymatch goal with Hx : access_mode _ = By_copy |- _ => cbn [typeof] in Hx; rewrite Eam in Hx; discriminate Hx end] end.
        unfold Mem.storev in *. lazymatch goal with Hst : Mem.store _ ?mA _ _ _ = Some ?mB |- _ => assert (Hu : Mem.unchanged_on W mA mB)
            by (eapply Mem.store_unchanged_on; [exact Hst | intros i0 _ Hw; exact (Hne_p i0 Hw)]);
          exact (conj Hu (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu (fun _ _ => Hbm _) Lm0) Htk)) end.
      + destruct a1; try discriminate; destruct a1; try discriminate; destruct t1; try discriminate.
        apply andb_prop in Hok0 as [Hft Htp]; apply andb_prop in Hft as [Hsf Ht]; apply andb_prop in Hsf as [Hs Hf];
        apply Pos.eqb_eq in Hs; rewrite Hs in *; apply Pos.eqb_eq in Hf; rewrite Hf in *; apply is_mptr_spec in Htp as Eam.
        apply existsb_exists in Ht as (t1' & Htin & Hteq); apply Pos.eqb_eq in Hteq; subst t1'. inv H; cbn [typeof] in *; try discriminate.
        lazymatch goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end. rewrite Cco in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
        rewrite Fplat in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
        lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end end.
        lazymatch goal with Ht0 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
        lazymatch goal with Hg : _ ! _ = Some (Vptr _ _) |- _ => pose proof (Htk _ _ _ Htin Hg) as [Eb Eo]; subst end.
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
        lazymatch goal with Has : assign_loc _ _ _ _ _ Full _ _ |- _ =>
          inv Has; [| lazymatch goal with Hx : access_mode _ = By_copy |- _ => cbn [typeof] in Hx; rewrite Eam in Hx; discriminate Hx end] end.
        unfold Mem.storev in *. lazymatch goal with Ham : access_mode _ = By_value _ |- _ => cbn [typeof] in Ham; rewrite Eam in Ham; inv Ham end.
        lazymatch goal with Hst : Mem.store _ ?mA _ (Ptrofs.unsigned (Ptrofs.add ?oo (Ptrofs.repr 532))) _ = Some ?mB |- _ =>
          replace (Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr 532))) with (Ptrofs.unsigned oo + 532) in Hst
            by (unfold Ptrofs.add; rewrite Ptrofs.unsigned_repr; [change (Ptrofs.unsigned (Ptrofs.repr 532)) with 532; reflexivity |]; pose proof (Ptrofs.unsigned_range oo); change (Ptrofs.unsigned (Ptrofs.repr 532)) with 532; change Ptrofs.max_unsigned with (Ptrofs.modulus - 1); lia);
          assert (Hu : Mem.unchanged_on W mA mB) by (eapply Mem.store_unchanged_on; [exact Hst | intros i1 Hi Hw;
                apply (Hdisj_532 i1); [change (size_chunk Mptr) with 4 in Hi; lia | exact Hw]]);
          exact (conj Hu (conj (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu (fun _ _ => Hbm _) Lm0) Htk)) end.
    - (* Sset *) split; [apply Mem.unchanged_on_refl | split; [exact Lm0 |]]; intros tid b o Htin Hg; destruct (peq tid id) as [-> | Hn].
      + rewrite PTree.gss in Hg; inv Hg; assert (Hex_id : existsb (Pos.eqb id) ump_mobj_tids = true)
          by (apply existsb_exists; exists id; exact (conj Htin (Pos.eqb_refl id))).
        destruct a; cbn [ump_sw_ok] in Hok0; rewrite Hex_id in Hok0; try discriminate;
        apply andb_prop in Hok0 as [Hid Htp]; apply Pos.eqb_eq in Hid; subst i; apply is_mptr_spec in Htp as Eam;
        pose proof (uo_eval_gvar_load_e _ _ _ _ _ _ Mptr _ _ He_mo Sm Eam H) as Lm'; rewrite Lm0 in Lm'; inv Lm'; exact (conj eq_refl eq_refl).
      + rewrite PTree.gso in Hg by exact Hn; exact (Htk _ _ _ Htin Hg).
    - apply andb_prop in Hok0 as [H1 H2]; destruct (IHHe1 eq_refl H1 Lm0 Htk) as (Hu1 & Lm1 & Htk1);
      destruct (IHHe2 eq_refl H2 Lm1 Htk1) as (Hu2 & Lm2 & Htk2); exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj Lm2 Htk2)).
    - exact (IHHe eq_refl (proj1 (andb_prop _ _ Hok0)) Lm0 Htk).
    - apply andb_prop in Hok0 as [H1 H2]; destruct b; [exact (IHHe eq_refl H1 Lm0 Htk) | exact (IHHe eq_refl H2 Lm0 Htk)].
    - exact (IHHe eq_refl (ump_sw_ok_sel _ _ Hok0) Lm0 Htk). } exact (proj1 (Hgen _ _ _ _ _ _ _ _ Hex eq_refl Hok Lm Hle0)).
Qed.
Theorem op_full70_ump_preserves_pool_and_istat :
  forall lp b_mobj b_pool b_plat omobj m t m' vres, jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat -> b_plat <> b_pool -> b_mobj <> b_plat -> b_mobj <> b_pool ->
    Mem.valid_block m b_pool -> Mem.valid_block m b_mobj -> Mem.load Mptr m b_mobj 0 = Some (Vptr b_pool omobj) ->
    Ptrofs.unsigned omobj + 536 <= Ptrofs.modulus -> tmi_geo_globals_disj (globalenv lp)
      (fun b o => b = b_mobj \/ (b = b_pool /\ (o < Ptrofs.unsigned omobj + 532 \/ Ptrofs.unsigned omobj + 536 <= o))) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_update_mario_platform) nil t m' vres -> Mem.valid_block m' b_pool /\
    Mem.unchanged_on (fun b o => b = b_pool /\ (o < Ptrofs.unsigned omobj + 532 \/ Ptrofs.unsigned omobj + 536 <= o)) m m' /\
    (forall ist, Mem.load Mint32 m b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint ist) ->
       Mem.load Mint32 m' b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint ist)).
Proof.
  intros lp b_mobj b_pool b_plat omobj m t m' vres H70 Sm Sp Hne_pp Hne_mp Hne_mpo Hvb Hvm Lm Hmod Hgd Hfc.
  set (Wp := fun b o => b = b_pool /\ (o < Ptrofs.unsigned omobj + 532 \/ Ptrofs.unsigned omobj + 536 <= o)). set (W := fun b o => b = b_mobj \/ Wp b o).
  assert (Hval : forall b o, W b o -> Mem.valid_block m b) by (intros b o [-> | [-> _]]; assumption).
  assert (Hne_p : forall o, ~ W b_plat o) by (intros o [E | [E _]]; [exact (Hne_mp (eq_sym E)) | exact (Hne_pp E)]).
  assert (Hdisj_532 : forall o, Ptrofs.unsigned omobj + 532 <= o < Ptrofs.unsigned omobj + 536 -> ~ W b_pool o)
    by (intros o Ho [E | [_ [Hlt | Hge]]]; [exact (Hne_mpo (eq_sym E)) | lia | lia]).
  pose proof (po70_LO_sc lp H70) as Lsc; pose proof (po70_LO_oh lp H70) as Loh.
  destruct (linkorder_resolves_funct lp surface_collision.prog surface_collision._find_floor surface_collision.f_find_floor Lsc ltac:(vm_compute; reflexivity)) as [bff [Sff Fff]].
  destruct (linkorder_resolves_funct lp object_helpers.prog object_helpers._absf object_helpers.f_absf Loh ltac:(vm_compute; reflexivity)) as [baf [Saf Faf]].
  destruct (uo70_cenv_obj_ms_ext lp H70) as [(co_obj & Cco & Suo & _ & _ & _ & _ & _ & Fplat & _) _].
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [platform_displacement.f_update_mario_platform fn_vars fn_params fn_temps fn_body fn_return] in *.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => pose proof Hal as Hal0 end.
  destruct (uo_alloc_vars_fresh_e _ _ _ _ _ _ _ Hvb Hal0) as [_ Lkp]. destruct (uo_alloc_vars_fresh_e _ _ _ _ _ _ _ Hvm Hal0) as [_ Lkm].
  assert (Hne_ep : forall id b ty, e ! id = Some (b, ty) -> b <> b_pool)
    by (intros id b ty H0; destruct (Lkp _ _ _ H0) as [Hg | Hn]; [unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate | exact Hn]).
  assert (Hne_em : forall id b ty, e ! id = Some (b, ty) -> b <> b_mobj)
    by (intros id b ty H0; destruct (Lkm _ _ _ H0) as [Hg | Hn]; [unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate | exact Hn]).
  assert (Hdisj_id : forall id, In id [platform_displacement._gMarioObject; platform_displacement._gMarioPlatform; platform_displacement._find_floor; platform_displacement._absf] -> e ! id = None).
  { assert (Hdom : forall e0 mA vs eB mB id, alloc_variables (globalenv lp) e0 mA vs eB mB -> e0 ! id = None -> ~ In id (map fst vs) -> eB ! id = None)
      by (induction 1; intros Hn Hni; [exact Hn | apply IHalloc_variables; [rewrite PTree.gso; [exact Hn | intro E; subst; exact (Hni (or_introl eq_refl))] | intro Hi; exact (Hni (or_intror Hi))]]).
    intros id Hin; eapply (Hdom _ _ _ _ _ _ Hal0 (PTree.gempty _ id)); cbn [In map fst] in *; intro Hi;
    repeat match goal with H0 : _ \/ _ |- _ => destruct H0 as [H0 | H0] end; repeat match goal with H0 : _ \/ _ |- _ => destruct H0 as [H0 | H0] end;
    try contradiction; subst; exact (ltac:(vm_compute; discriminate)). }
  assert (He_mo : e ! platform_displacement._gMarioObject = None) by (apply Hdisj_id; cbn; tauto).
  assert (He_mp : e ! platform_displacement._gMarioPlatform = None) by (apply Hdisj_id; cbn; tauto).
  assert (He_ff : e ! platform_displacement._find_floor = None) by (apply Hdisj_id; cbn; tauto).
  assert (He_af : e ! platform_displacement._absf = None) by (apply Hdisj_id; cbn; tauto). assert (Hu_al : Mem.unchanged_on W m m1).
  { clear -Hal0 Hval; revert Hval; induction Hal0; intro Hval; [apply Mem.unchanged_on_refl |];
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | apply IHHal0; intros b o Hw; exact (Mem.valid_block_alloc _ _ _ _ _ H _ (Hval b o Hw))]. }
  assert (Hfr_u : Mem.unchanged_on W m2 m'). { assert (Hfp : Mem.unchanged_on (fun b _ => b = b_pool) m2 m')
      by (eapply uo_free_unch_e; [| eassumption]; intros b lo hi Hin; apply in_map_iff in Hin as ([id0 [bx ty0]] & E0 & HinE); inv E0; exact (Hne_ep _ _ _ (PTree.elements_complete _ _ _ HinE))).
    assert (Hfm : Mem.unchanged_on (fun b _ => b = b_mobj) m2 m')
      by (eapply uo_free_unch_e; [| eassumption]; intros b lo hi Hin; apply in_map_iff in Hin as ([id0 [bx ty0]] & E0 & HinE); inv E0; exact (Hne_em _ _ _ (PTree.elements_complete _ _ _ HinE))).
    split; [exact (Mem.unchanged_on_nextblock _ _ _ Hfp)
           | intros b o k p [-> | [-> _]] Hv; [exact (Mem.unchanged_on_perm _ _ _ Hfm _ o k p eq_refl Hv) | exact (Mem.unchanged_on_perm _ _ _ Hfp _ o k p eq_refl Hv)]
           | intros b o [-> | [-> _]] Hp; [exact (Mem.unchanged_on_contents _ _ _ Hfm _ o eq_refl Hp) | exact (Mem.unchanged_on_contents _ _ _ Hfp _ o eq_refl Hp)] ]. }
  assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_al (Hval b o Hw))).
  assert (Hfin : Mem.unchanged_on W m1 m2 -> Mem.valid_block m' b_pool /\ Mem.unchanged_on Wp m m' /\
    (forall ist, Mem.load Mint32 m b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint ist) -> Mem.load Mint32 m' b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint ist))).
  { intro Hu_b; pose proof (Mem.unchanged_on_implies W Wp m m' (Mem.unchanged_on_trans _ _ _ _ Hu_al (Mem.unchanged_on_trans _ _ _ _ Hu_b Hfr_u)) (fun _ _ H _ => or_intror H)) as Hu_all;
    split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_all Hvb) | split; [exact Hu_all
             | intros ist List; eapply Mem.load_unchanged_on; [exact Hu_all | intros i Hi; change (size_chunk Mint32) with 4 in Hi; split; [reflexivity | left; lia] | exact List] ]]. }
  apply Hfin. assert (Htk_init : forall tid b o, In tid ump_mobj_tids -> le1 ! tid = Some (Vptr b o) -> b = b_pool /\ o = omobj).
  { intros tid b o _ Hg; exfalso; lazymatch goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hbt; inv Hbt end;
    repeat lazymatch type of Hg with | (PTree.set ?id0 Vundef _) ! tid = Some _ =>
          destruct (peq tid id0) as [-> | ?]; [rewrite PTree.gss in Hg; discriminate | rewrite PTree.gso in Hg by congruence]
      | (PTree.empty _) ! tid = Some _ => rewrite PTree.gempty in Hg; discriminate end. }
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sifthenelse _ (Sreturn None) Sskip)) _) _ _ _ _ |- _ => inv Hex;
    [ lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ (Sreturn None) Sskip)) _ _ _ _ |- _ =>
        inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hs; inv Hi; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb end end end
    | lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ (Sreturn None) Sskip)) _ _ _ _ |- _ =>
        inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hs; inv Hi; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb; apply Mem.unchanged_on_refl end end end ] end.
  do 3 (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
    eapply uo_seq_norm_e in Hsq; [| intros ? ? ? ? Hx0; inv Hx0;
      [ lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; reflexivity end
      | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end ]];
    destruct Hsq as (? & ? & ? & ? & Hrd & ? & _); eapply uo_seq_norm_e in Hrd; [| intros ? ? ? ? Hx1; inv Hx1; reflexivity];
    destruct Hrd as (? & ? & ? & ? & Hs1 & Hs2 & _); inv Hs1; inv Hs2 end).
  lazymatch goal with Hff0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some _) _ _) _) _) _ _ _ _ |- _ =>
    eapply uo_seq_norm_e in Hff0; [| intros ? ? ? ? Hx2; inv Hx2;
      [ lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; reflexivity end
      | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end ]];
    destruct Hff0 as (? & ? & ? & ? & Hff_blk & Hrest & _) end. eapply uo_seq_norm_e in Hff_blk; [| intros ? ? ? ? Hx3; inv Hx3; reflexivity].
  destruct Hff_blk as (? & ? & ? & ? & Hcff & Hs_fh & _); inv Hs_fh; inv Hcff.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar platform_displacement._find_floor _) _ |- _ =>
    pose proof (uo_eval_gfun_e _ _ _ _ _ _ _ _ He_ff Sff (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) Hv) as -> end.
  lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fff in Hf; inv Hf end.
  lazymatch goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: _ :: _ :: nil) _ _ |- _ =>
    inv Hal; lazymatch goal with H2 : eval_exprlist _ _ _ _ (_ :: _ :: _ :: nil) _ _ |- _ =>
      inv H2; lazymatch goal with H3 : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
        inv H3; lazymatch goal with H4 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
          inv H4; lazymatch goal with H5 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H5 end end end end end.
  assert (He_fl_some : exists b_fl ty_fl, e ! platform_displacement._floor = Some (b_fl, ty_fl)). { clear -Hal0; inv Hal0;
    assert (Hkeep : forall e0 mA vs eB mB id v0, alloc_variables (globalenv lp) e0 mA vs eB mB ->
      e0 ! id = Some v0 -> ~ In id (map fst vs) -> eB ! id = Some v0)
      by (induction 1; intros Hz0 Hn; [exact Hz0 | apply IHalloc_variables; [rewrite PTree.gso; [exact Hz0 | intro E; subst; exact (Hn (or_introl eq_refl))] | intro Hi; exact (Hn (or_intror Hi))]]);
    cbn [In map fst] in *; eexists _, _; eapply (Hkeep _ _ _ _ _ _ _ ltac:(eassumption) (PTree.gss _ _ _));
    intro Hi; destruct Hi as [Hi | []]; revert Hi; vm_compute; discriminate. }
  lazymatch goal with Hfc0 : eval_funcall _ _ _ (Internal surface_collision.f_find_floor) _ _ _ _ |- _ => destruct He_fl_some as (b_fl0 & ty_fl0 & Efl0);
    pose proof (conj (Hne_ep _ _ _ Efl0) (Hne_em _ _ _ Efl0)) as [Hfn_p Hfn_m];
    lazymatch goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar platform_displacement._floor _) _) _ |- _ =>
      inv Ha; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar platform_displacement._floor _) _ _ _ |- _ => inv Hl; [| congruence] end end;
    lazymatch goal with H : e ! platform_displacement._floor = Some _ |- _ => rewrite Efl0 in H; inv H end;
    lazymatch goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end;
    lazymatch goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
      let E := fresh in assert (E : forall b o t1 t2 m0 v', sem_cast (Vptr b o) (tptr t1) (tptr t2) m0 = Some v' -> v' = Vptr b o)
        by (intros ? ? ? ? ? ? Hsc; cbv [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hsc; inv Hsc; reflexivity);
      cbn [typeof] in Hc; apply E in Hc; subst end; pose proof (tmi_find_floor_frame (globalenv lp) _ _ _ _ _ _ _ _ _ W Hval1 Hgd
                  (fun i _ Hw => match Hw with or_introl E => Hfn_m E | or_intror (conj E _) => Hfn_p E end)
                  (fun b Hs => tmi_linkorder_fun surface_collision.prog lp surface_collision._find_floor_from_list surface_collision.f_find_floor_from_list Lsc ltac:(vm_compute; reflexivity) b Hs) Hfc0) as Hu_ff end.
  eapply Mem.unchanged_on_trans; [exact Hu_ff |]. assert (Lm_ff : Mem.load Mptr _ b_mobj 0 = Some (Vptr b_pool omobj))
    by (exact (Mem.load_unchanged_on _ _ _ _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ Hu_al Hu_ff) (fun _ _ => or_introl eq_refl) Lm)).
  lazymatch goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) _) (Sswitch _ _)) _ _ _ _ |- _ =>
    inv Hrest; [| lazymatch goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
      inv H0; [lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H1; destruct b; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end end
              | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end.
  lazymatch goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
    inv H0; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hc; inv Hi;
      lazymatch goal with Hv : eval_expr _ _ _ _ (Evar platform_displacement._absf _) _ |- _ =>
        pose proof (uo_eval_gfun_e _ _ _ _ _ _ _ _ He_af Saf (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) Hv) as -> end;
      lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Faf in Hf; inv Hf end;
      lazymatch goal with Hfc : eval_funcall _ _ _ (Internal object_helpers.f_absf) _ _ _ _ |- _ =>
        destruct (uo_absf_unch _ _ _ _ _ _ Hfc) as [Eabs _]; subst end;
      lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb end end end. all:
    lazymatch goal with Hsw : exec_stmt _ _ _ ?le_sw ?m_sw (Sswitch ?ea ?ls) ?t_sw ?le_sw' ?m_sw' ?o_sw |- _ =>
      exact (ump_sw_preserves_W (globalenv lp) e le_sw m_sw (Sswitch ea ls) t_sw le_sw' m_sw' o_sw b_mobj b_plat b_pool omobj co_obj W
               He_mo He_mp Sm Sp Cco Suo Fplat Hmod Hne_p Hdisj_532 (fun _ => or_introl eq_refl) Lm_ff
               (fun tid b0 o0 Htin Hg => ltac:(cbn [set_opttemp] in Hg; repeat lazymatch type of Hg with | (PTree.set ?id0 _ _) ! tid = Some _ =>
                       destruct (peq tid id0) as [-> | ?]; [ exfalso; cbn [In ump_mobj_tids] in Htin;
                         repeat (destruct Htin as [Ht0 | Htin]; [revert Ht0; vm_compute; discriminate |]); contradiction
                       | rewrite PTree.gso in Hg by congruence ] end; exact (Htk_init tid b0 o0 Htin Hg))) ltac:(vm_compute; reflexivity) Hsw) end.
Qed.
