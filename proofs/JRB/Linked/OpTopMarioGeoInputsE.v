(* OpTopMarioGeoInputsE.v — Exact `ClightBigstep` frame lemmas for
   `find_wall_collisions`, `f32_find_wall_collision` (preserving `*yPtr`!),
   and `level_trigger_warp(m, 18)`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario surface_collision level_update area audio_external sound_init.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpTopMarioGeoInputsA
  OpTopMarioGeoInputsB OpTopMarioGeoInputsD.

Local Open Scope Z_scope.
Local Opaque mario.prog surface_collision.prog level_update.prog
  area.prog audio_external.prog sound_init.prog prog_comp_env.
Module M := mario.
Module SC := surface_collision.
Module LU := level_update.
Module AR := area.
Module AE := audio_external.
Module SI := sound_init.

(** 1. `find_wall_collisions(colData)`: preserves any `W` disjoint from
    `gNumCalls` and `colData@{[0..4), [8..12), [22..40)}`. *)
Lemma tmi_find_wall_collisions_frame :
  forall (ge : genv) m bd od t m' vres co (W : block -> Z -> Prop),
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) SC._x (co_members co) = Errors.OK (0, Full) ->
    field_offset (genv_cenv ge) SC._z (co_members co) = Errors.OK (8, Full) ->
    field_offset (genv_cenv ge) SC._numWalls (co_members co) = Errors.OK (22, Full) ->
    field_offset (genv_cenv ge) SC._walls (co_members co) = Errors.OK (24, Full) ->
    Ptrofs.unsigned od + 40 <= Ptrofs.modulus ->
    tmi_wcd_disj W bd od ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    (forall b, Genv.find_symbol ge SC._gNumCalls = Some b -> b <> bd) ->
    (forall b, Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_wall_collisions_from_list)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr bd od] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m bd od t m' vres co W Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hval Hgd Hnc_ne Hres Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars SC.f_find_wall_collisions] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params SC.f_find_wall_collisions bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body SC.f_find_wall_collisions] in Hb; rename Hb into Hb0 end.
  inv Hb0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv H1 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'7 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ => inv H2; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end] end.
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ _ |- _ => inv Hs1 end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ => inv Hs2 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => inv H2; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end] end.
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hs1 end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ => inv Hs2 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Hcd : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ => inv Hcd end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ => rename Hlv into Hlv_nw end.
  match type of Hlv_nw with eval_lvalue _ _ ?le_nw _ _ _ _ _ =>
    assert (Hcd_eq : forall x, x = SC._colData -> le_nw ! x = Some (Vptr bd od))
      by (intros x ->; rewrite !PTree.gso by (unfold SC._colData, SC._z, SC._t'6, SC._x, SC._t'7, SC._numCollisions; discriminate); rewrite PTree.gss; reflexivity) end.
  pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfnw (Hcd_eq _ eq_refl) Hlv_nw) as (-> & -> & ->); clear Hlv_nw.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  cbn [typeof] in Hal0; inv Hal0; [| cbn [tshort access_mode] in *; discriminate].
  cbn [tshort access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.storev in *; rewrite (tmi_ptrofs_add_small od 22 Hmod ltac:(lia)) in *.
  match goal with Hst : Mem.store Mint16signed _ bd (Ptrofs.unsigned od + 22) _ = Some ?m1 |- _ =>
    assert (Hu0 : Mem.unchanged_on W _ m1) by (eapply Mem.store_unchanged_on; [exact Hst | intros j Hj Hw; exact (proj2 (proj2 Hdisj) j (ltac:(change (size_chunk Mint16signed) with 2 in Hj; lia)) Hw)]);
    assert (Hnw0 : tmi_wcd_nw_inv m1 bd od) by (exists Int.zero; split; [pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Ls; cbn [Val.load_result] in Ls; match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tshort in Hsc; cbn in Hsc; inv Hsc end; exact Ls | change (Int.signed Int.zero) with 0; lia]) end.
  assert (Hval1 : forall b o, W b o -> Mem.valid_block _ b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu0 (Hval b o Hw))).
  match goal with Hrest : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hrest into Hr0 end.
  pose proof (tmi_exec_wcd_ok ge empty_env _ _ _ _ _ m' _ [SC._gNumCalls] [SC._colData] [SC._find_wall_collisions_from_list] co bd od W Hr0
                (proj2 tmi_wcd_checks) Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw0 Hval1
                (fun id b Hi Hs o => match Hi with or_introl Heq => conj (Hgd SC._gNumCalls b ltac:(unfold tmi_geo_write_globals; cbn; left; reflexivity) (eq_ind id (fun x => Genv.find_symbol ge x = Some b) Hs SC._gNumCalls (eq_sym Heq)) o) (Hnc_ne b (eq_ind id (fun x => Genv.find_symbol ge x = Some b) Hs SC._gNumCalls (eq_sym Heq))) | or_intror Hf => False_rect _ Hf end)
                (fun id _ => PTree.gempty _ id) (fun id _ => PTree.gempty _ id)
                (fun id Hi => match Hi with or_introl Heq => Hcd_eq id (eq_sym Heq) | or_intror Hf => False_rect _ Hf end)
                (fun fid b fd va t0 m0 m2 vr Hi Hs Hf Hval0 Hnw2 Hlast Hfc0 =>
                   match Hi with or_introl Heq =>
                     ltac:(subst fid; rewrite (Hres b Hs) in Hf; inv Hf;
                           pose proof Hfc0 as Hfc0'; inv Hfc0'; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
                           match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ =>
                             destruct va as [| sn [| vp [|]]]; cbn [fn_params SC.f_find_wall_collisions_from_list bind_parameter_temps] in Hbt; try discriminate; cbn in Hlast; inv Hlast end;
                           exact (tmi_find_wall_collisions_from_list_frame ge m0 sn bd od t0 m2 vr co W Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw2 Hval0 Hfc0))
                   | or_intror Hf => False_rect _ Hf end)) as (Hu1 & _ & _).
  eapply Mem.unchanged_on_trans; [exact Hu0 | exact Hu1].
Qed.

(** Helper: `f32_find_wall_collision` `Sset` + `Sassign` of one `collision.{x,y,z}` field. *)
Local Lemma tmi_fwc_store_col :
  forall (ge : genv) e le m m_o tr le_o out_s b_col co f ofs tid tp bp op (W : block -> Z -> Prop),
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    e ! SC._collision = Some (b_col, Tstruct SC._WallCollisionData noattr) ->
    le ! tp = Some (Vptr bp op) -> tid <> SC._xPtr -> tid <> SC._yPtr -> tid <> SC._zPtr ->
    (forall o, ~ W b_col o) ->
    exec_stmt function_entry2 ge e le m
      (Ssequence (Sset tid (Ederef (Etempvar tp (tptr tfloat)) tfloat))
        (Sassign (Efield (Evar SC._collision (Tstruct SC._WallCollisionData noattr)) f tfloat) (Etempvar tid tfloat)))
      tr le_o m_o out_s ->
    out_s = Out_normal /\ Mem.unchanged_on W m m_o /\
    (forall x, x <> tid -> le_o ! x = le ! x) /\
    (exists v, Mem.load Mfloat32 m bp (Ptrofs.unsigned op) = Some v /\
               Mem.store Mfloat32 m b_col ofs v = Some m_o).
Proof.
  intros ge e le m m_o tr le_o out_s b_col co f ofs tid tp bp op W Hco Hsu Hfo Hbd Hec Htp Nx Ny Nz Hnw Hex.
  inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset tid _) _ _ _ _ |- _ => inv H1 end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tp _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Htp in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; [| discriminate | discriminate] end.
  cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Has end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ f _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tunion _ _ |- _ => inv Hty end];
    cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tstruct _ _ |- _ => inv Hty end;
    match goal with Hc : _ ! SC._WallCollisionData = Some _ |- _ => rewrite Hco in Hc; inv Hc end;
    match goal with Hfd : field_offset _ f _ = Errors.OK _ |- _ => rewrite Hfo in Hfd; inv Hfd end;
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite Hec in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end | rewrite Hec in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tfloat in Hsc; cbn in Hsc; match type of Hsc with context [match ?vv with _ => _ end] => destruct vv; cbn in Hsc; try discriminate end; inv Hsc end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  cbn [typeof] in Hal0; inv Hal0.
  cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.loadv, Mem.storev in *; change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
  rewrite Ptrofs.add_zero_l in *; rewrite Ptrofs.unsigned_repr in * by lia.
  split; [reflexivity | split; [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (Hnw j Hw)] | split; [intros x Hx; rewrite PTree.gso by exact Hx; reflexivity | eexists; split; eassumption]]].
Qed.

(** Helper: `f32_find_wall_collision` `Sset` + `Sassign` writing `collision.{x,y,z}` back to `*{x,y,z}Ptr`. *)
Local Lemma tmi_fwc_writeback :
  forall (ge : genv) e le m m_o tr le_o out_s b_col co f ofs tid tp bp op (W : block -> Z -> Prop),
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    e ! SC._collision = Some (b_col, Tstruct SC._WallCollisionData noattr) ->
    le ! tp = Some (Vptr bp op) -> tid <> tp ->
    (forall j, Ptrofs.unsigned op <= j < Ptrofs.unsigned op + 4 -> ~ W bp j) ->
    exec_stmt function_entry2 ge e le m
      (Ssequence (Sset tid (Efield (Evar SC._collision (Tstruct SC._WallCollisionData noattr)) f tfloat))
        (Sassign (Ederef (Etempvar tp (tptr tfloat)) tfloat) (Etempvar tid tfloat)))
      tr le_o m_o out_s ->
    out_s = Out_normal /\ Mem.unchanged_on W m m_o /\
    (forall x, x <> tid -> le_o ! x = le ! x) /\
    (exists v, Mem.load Mfloat32 m b_col ofs = Some v /\
               Mem.store Mfloat32 m bp (Ptrofs.unsigned op) v = Some m_o).
Proof.
  intros ge e le m m_o tr le_o out_s b_col co f ofs tid tp bp op W Hco Hsu Hfo Hbd Hec Htp Ntp Hdisj Hex.
  inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset tid _) _ _ _ _ |- _ => inv H1 end.
  match goal with He : eval_expr _ _ _ _ (Efield _ f _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ f _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tunion _ _ |- _ => inv Hty end];
    cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tstruct _ _ |- _ => inv Hty end;
    match goal with Hc : _ ! SC._WallCollisionData = Some _ |- _ => rewrite Hco in Hc; inv Hc end;
    match goal with Hfd : field_offset _ f _ = Errors.OK _ |- _ => rewrite Hfo in Hfd; inv Hfd end;
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite Hec in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end | rewrite Hec in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hdr; inv Hdr; [| discriminate | discriminate] end.
  cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Has end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tp _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gso in * by (exact (not_eq_sym Ntp)); rewrite Htp in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tfloat in Hsc; cbn in Hsc; match type of Hsc with context [match ?vv with _ => _ end] => destruct vv; cbn in Hsc; try discriminate end; inv Hsc end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  cbn [typeof] in Hal0; inv Hal0.
  cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.loadv, Mem.storev in *; rewrite Ptrofs.add_zero_l in *; rewrite Ptrofs.unsigned_repr in * by lia.
  split; [reflexivity | split; [eapply Mem.store_unchanged_on; [eassumption | intros j Hj Hw; exact (Hdisj j (ltac:(change (size_chunk Mfloat32) with 4 in Hj; lia)) Hw)] | split; [intros x Hx; rewrite PTree.gso by exact Hx; reflexivity | eexists; split; eassumption]]].
Qed.

Local Ltac ne_id := apply Pos.eqb_neq; vm_compute; reflexivity.
(** 2. `f32_find_wall_collision(xPtr, yPtr, zPtr, offsetY, radius)`:
    preserves `W` disjoint from `gNumCalls`, `*xPtr`, `*yPtr`, `*zPtr` AND
    proves `*yPtr` keeps its EXACT `Vsingle py` value! *)
Lemma tmi_f32_find_wall_collision_frame :
  forall (ge : genv) m bx ox by_ oy bz oz voff vrad t m' vres co (W : block -> Z -> Prop),
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) SC._x (co_members co) = Errors.OK (0, Full) ->
    field_offset (genv_cenv ge) SC._y (co_members co) = Errors.OK (4, Full) ->
    field_offset (genv_cenv ge) SC._z (co_members co) = Errors.OK (8, Full) ->
    field_offset (genv_cenv ge) SC._offsetY (co_members co) = Errors.OK (12, Full) ->
    field_offset (genv_cenv ge) SC._radius (co_members co) = Errors.OK (16, Full) ->
    field_offset (genv_cenv ge) SC._numWalls (co_members co) = Errors.OK (22, Full) ->
    field_offset (genv_cenv ge) SC._walls (co_members co) = Errors.OK (24, Full) ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    Ple (Genv.genv_next ge) (Mem.nextblock m) ->
    tmi_geo_globals_disj ge W ->
    (forall j, Ptrofs.unsigned ox <= j < Ptrofs.unsigned ox + 4 -> ~ W bx j) ->
    (forall j, Ptrofs.unsigned oy <= j < Ptrofs.unsigned oy + 4 -> ~ W by_ j) ->
    (forall j, Ptrofs.unsigned oz <= j < Ptrofs.unsigned oz + 4 -> ~ W bz j) ->
    (forall b, Genv.find_symbol ge SC._find_wall_collisions = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_wall_collisions)) ->
    (forall b, Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal SC.f_find_wall_collisions_from_list)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
      [Vptr bx ox; Vptr by_ oy; Vptr bz oz; voff; vrad] t m' vres ->
    Mem.unchanged_on W m m' /\
    (forall py, Mem.valid_block m bx -> Mem.valid_block m by_ ->
       (by_ <> bx \/ Ptrofs.unsigned ox + 4 <= Ptrofs.unsigned oy \/ Ptrofs.unsigned oy + 4 <= Ptrofs.unsigned ox) ->
       (by_ <> bz \/ Ptrofs.unsigned oz + 4 <= Ptrofs.unsigned oy \/ Ptrofs.unsigned oy + 4 <= Ptrofs.unsigned oz) ->
       Mem.load Mfloat32 m by_ (Ptrofs.unsigned oy) = Some (Vsingle py) ->
       Mem.load Mfloat32 m' by_ (Ptrofs.unsigned oy) = Some (Vsingle py)).
Proof.
  intros ge m bx ox by_ oy bz oz voff vrad t m' vres co W Hco Hsu Hfx Hfy Hfz Hfoff Hfrad Hfnw Hfw Hval Hge_ple Hgd Hdx Hdy Hdz HresW HresL Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars SC.f_f32_find_wall_collision] in *; match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  match goal with Hal2 : alloc_variables _ _ _ [] _ _ |- _ => inv Hal2 end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params SC.f_f32_find_wall_collision bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Ha : Mem.alloc m 0 _ = (?ma, ?bc) |- _ =>
    assert (Hu_a : Mem.unchanged_on W m ma) by (eapply Mem.alloc_unchanged_on; exact Ha);
    assert (Hfr_bc : ~ Mem.valid_block m bc) by exact (Mem.fresh_block_alloc _ _ _ _ _ Ha);
    rename Ha into Ha0; rename ma into m_a; rename bc into b_col end.
  assert (Hnw_col : forall o, ~ W b_col o) by (intros o Hw; exact (Hfr_bc (Hval b_col o Hw))).
  assert (Hval_col : Mem.valid_block m_a b_col) by (exact (Mem.valid_new_block _ _ _ _ _ Ha0)).
  assert (Hec : (PTree.set SC._collision (b_col, Tstruct SC._WallCollisionData noattr) empty_env) ! SC._collision = Some (b_col, Tstruct SC._WallCollisionData noattr)) by (rewrite PTree.gss; reflexivity).
  (* Step helper for field stores of offsetY, radius, numWalls *)
  assert (Hcol_st : forall le_s m_s f ofs rhs tr le_o m_o out_s,
            field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full) ->
            typeof rhs = tfloat ->
            exec_stmt function_entry2 ge (PTree.set SC._collision (b_col, Tstruct SC._WallCollisionData noattr) empty_env) le_s m_s
              (Sassign (Efield (Evar SC._collision (Tstruct SC._WallCollisionData noattr)) f (typeof rhs)) rhs) tr le_o m_o out_s ->
            out_s = Out_normal /\ le_o = le_s /\ Mem.unchanged_on W m_s m_o /\
            (exists v, Mem.storev Mfloat32 m_s (Vptr b_col (Ptrofs.repr ofs)) v = Some m_o)).
  { intros le_s m_s f ofs rhs tr le_o m_o out_s Hfo0 Hty_f Hex; inv Hex.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ f _) _ _ _ |- _ => rename Hlv into Hlv_f end.
    inv Hlv_f; [| cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tunion _ _ |- _ => inv Hty end].
    cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tstruct _ _ |- _ => inv Hty end.
    match goal with Hc : _ ! SC._WallCollisionData = Some _ |- _ => rewrite Hco in Hc; inv Hc end.
    match goal with Hfd : field_offset _ f _ = Errors.OK _ |- _ => rewrite Hfo0 in Hfd; inv Hfd end.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
    match goal with Hlv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => rename Hlv0 into Hlv_v end.
    inv Hlv_v; [| rewrite Hec in *; discriminate].
    rewrite PTree.gss in *; repeat match goal with Hq : Some (?x, _) = Some (?y, _) |- _ => first [constr_eq x y; clear Hq | assert (x = y) as Hxy by congruence; first [constr_eq x b_col; rewrite <- Hxy in * | rewrite Hxy in *]; clear Hxy Hq] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
    cbn [typeof] in Hal0; rewrite Hty_f in Hal0; inv Hal0; [| cbn [tfloat access_mode] in *; discriminate].
    cbn [tfloat access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
    cbn [Mem.storev] in *; rewrite Ptrofs.add_zero_l in *.
    split; [reflexivity | split; [reflexivity | split; [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (Hnw_col j Hw)] | eexists; eassumption]]]. }
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body SC.f_f32_find_wall_collision] in Hb; rename Hb into Hb0 end.
  (* Unroll the 12 straight-line steps of `f32_find_wall_collision` cleanly via `tmi_fwc_store_col`, `tmi_find_wall_collisions_frame`, and `tmi_fwc_writeback` *)
  inv Hb0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv H1 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._offsetY _) _) _ _ _ _ |- _ => rename Ha into H_off end.
  pose proof (Hcol_st _ _ SC._offsetY 12 (Etempvar SC._offsetY tfloat) _ _ _ _ Hfoff eq_refl H_off) as (_ & -> & Hu_off & (voff_s & Hst_off)).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._radius _) _) _ _ _ _ |- _ => rename Ha into H_rad end.
  pose proof (Hcol_st _ _ SC._radius 16 (Etempvar SC._radius tfloat) _ _ _ _ Hfrad eq_refl H_rad) as (_ & -> & Hu_rad & (vrad_s & Hst_rad)).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ => rename Hx into Hcx end.
  eapply tmi_fwc_store_col in Hcx; [destruct Hcx as (_ & Hu_cx & Hkp_cx & (vx & _ & Hst_cx)) | exact Hco | exact Hsu | exact Hfx | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | ne_id | ne_id | exact Hnw_col].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => rename Hx into Hcy end.
  eapply tmi_fwc_store_col in Hcy; [destruct Hcy as (_ & Hu_cy & Hkp_cy & (vy & Hld_vy & Hst_cy)) | exact Hco | exact Hsu | exact Hfy | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | rewrite Hkp_cx by ne_id; rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | ne_id | ne_id | exact Hnw_col].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) _) _ _ _ _ |- _ => rename Hx into Hcz end.
  eapply tmi_fwc_store_col in Hcz; [destruct Hcz as (_ & Hu_cz & Hkp_cz & (vz & _ & Hst_cz)) | exact Hco | exact Hsu | exact Hfz | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | rewrite Hkp_cy by ne_id; rewrite Hkp_cx by ne_id; rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | ne_id | ne_id | exact Hnw_col].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Hnw_a : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ => inv Hnw_a end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
    inv Hlv; [| cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tunion _ _ |- _ => inv Hty end];
    cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tstruct _ _ |- _ => inv Hty end;
    match goal with Hc : _ ! SC._WallCollisionData = Some _ |- _ => rewrite Hco in Hc; inv Hc end;
    match goal with Hfd : field_offset _ SC._numWalls _ = Errors.OK _ |- _ => rewrite Hfnw in Hfd; inv Hfd end;
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
    match goal with Hlv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv0; [rewrite PTree.gss in *; repeat match goal with Hq : Some (?x, _) = Some (?y, _) |- _ => first [constr_eq x y; clear Hq | assert (x = y) as Hxy by congruence; first [constr_eq x b_col; rewrite <- Hxy in * | rewrite Hxy in *]; clear Hxy Hq] end | rewrite PTree.gss in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Hal; inv Hal; [| cbn [tshort access_mode] in *; discriminate] end.
  cbn [tshort access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.storev in *; rewrite Ptrofs.add_zero_l in *; rewrite (Ptrofs.unsigned_repr 22) in * by (change Ptrofs.max_unsigned with 4294967295; lia).
  match type of Ha0 with Mem.alloc _ _ _ = (_, ?bc) => try (rename bc into b_col) end.
  match goal with Hst_nw : Mem.store Mint16signed _ b_col 22 _ = Some ?m_nw |- _ =>
    assert (Hu_nw : Mem.unchanged_on W _ m_nw) by (eapply Mem.store_unchanged_on; [exact Hst_nw | intros j _ Hw; exact (Hnw_col j Hw)]);
    rename Hst_nw into Hst_nw0 end.
  (* Call `find_wall_collisions(&collision)` with `W' = W \/ (b = b_col /\ 4 <= o < 8)`! *)
  set (W' := fun b o => W b o \/ (b = b_col /\ 4 <= o < 8)).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hcall_s : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Hcall_s; [| match goal with Hy : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hy; congruence end] end.
  match goal with Hsc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hsc end.
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gso in * by (unfold SC._find_wall_collisions, SC._collision; discriminate); rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ => match goal with Hs : Genv.find_symbol _ SC._find_wall_collisions = Some _ |- _ => rewrite (HresW _ Hs) in Hf; inv Hf end end.
  match goal with Hevl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hevl; match goal with Ht : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Ht end end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._collision _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; repeat match goal with Hq : Some (?x, _) = Some (?y, _) |- _ => first [constr_eq x y; clear Hq | assert (x = y) as Hxy by congruence; first [constr_eq x b_col; rewrite <- Hxy in * | rewrite Hxy in *]; clear Hxy Hq] end | rewrite PTree.gss in *; discriminate] end.
  match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [typeof Archi.ptr64 tptr] in Hsc; inv Hsc end.
  match goal with Hfc_w : eval_funcall _ _ _ (Internal SC.f_find_wall_collisions) _ _ _ _ |- _ => rename Hfc_w into Hfc_w0 end.
  match type of Hfc_w0 with eval_funcall _ _ ?mw _ _ _ _ _ =>
  assert (Hval_pre : forall b o, W' b o -> Mem.valid_block mw b)
    by (intros b o [Hw | [-> _]];
        [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_nw (Mem.valid_block_unchanged_on _ _ _ _ Hu_cz (Mem.valid_block_unchanged_on _ _ _ _ Hu_cy (Mem.valid_block_unchanged_on _ _ _ _ Hu_cx (Mem.valid_block_unchanged_on _ _ _ _ Hu_rad (Mem.valid_block_unchanged_on _ _ _ _ Hu_off (Mem.valid_block_unchanged_on _ _ _ _ Hu_a (Hval b o Hw))))))))
        | exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_nw (Mem.valid_block_unchanged_on _ _ _ _ Hu_cz (Mem.valid_block_unchanged_on _ _ _ _ Hu_cy (Mem.valid_block_unchanged_on _ _ _ _ Hu_cx (Mem.valid_block_unchanged_on _ _ _ _ Hu_rad (Mem.valid_block_unchanged_on _ _ _ _ Hu_off Hval_col))))))]) end.
  assert (Hgd' : tmi_geo_globals_disj ge W')
    by (intros id b Hi Hs o [Hw | [-> _]]; [exact (Hgd id b Hi Hs o Hw) | exact (Hfr_bc (Pos.lt_le_trans _ _ _ (Genv.genv_symb_range ge id Hs) Hge_ple))]).
  assert (Hdisj_col : tmi_wcd_disj W' b_col Ptrofs.zero).
  { unfold tmi_wcd_disj, W'; change (Ptrofs.unsigned Ptrofs.zero) with 0.
    repeat split; (intros j Hj [Hw | [_ Hb0]]; [exact (Hnw_col j Hw) | lia]). }
  assert (Hnc_col : forall b, Genv.find_symbol ge SC._gNumCalls = Some b -> b <> b_col)
    by (intros b Hs Heq; subst; exact (Hfr_bc (Pos.lt_le_trans _ _ _ (Genv.genv_symb_range ge _ Hs) Hge_ple))).
  match type of Hco with _ ! _ = Some ?co_v =>
    pose proof (tmi_find_wall_collisions_frame ge _ b_col Ptrofs.zero _ _ _ co_v W' Hco Hsu Hfx Hfz Hfnw Hfw ltac:(change (Ptrofs.unsigned Ptrofs.zero) with 0; change Ptrofs.modulus with 4294967296; lia) Hdisj_col Hval_pre Hgd' Hnc_col HresL Hfc_w0) as Hu_w' end.
  assert (Hu_w : Mem.unchanged_on W _ _) by (eapply Mem.unchanged_on_implies; [exact Hu_w' | intros b o Hw _; exact (or_introl Hw)]).
  match goal with Hsnc : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv Hsnc end.
  (* 3 writebacks: xPtr, yPtr, zPtr *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'4 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hwx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'4 _) _) _ _ _ _ |- _ => rename Hwx into Hwbx end.
  eapply tmi_fwc_writeback in Hwbx; [destruct Hwbx as (_ & Hu_wx & Hkp_wx & (vx_w & _ & Hst_wx)) | exact Hco | exact Hsu | exact Hfx | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | cbn [set_opttemp]; rewrite !PTree.gso by ne_id; rewrite Hkp_cz by ne_id; rewrite Hkp_cy by ne_id; rewrite Hkp_cx by ne_id; rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | exact Hdx].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'3 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hwy : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'3 _) _) _ _ _ _ |- _ => rename Hwy into Hwby end.
  eapply tmi_fwc_writeback in Hwby; [destruct Hwby as (_ & Hu_wy & Hkp_wy & (vy' & Hld_wy & Hst_wy)) | exact Hco | exact Hsu | exact Hfy | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | rewrite Hkp_wx by ne_id; cbn [set_opttemp]; rewrite !PTree.gso by ne_id; rewrite Hkp_cz by ne_id; rewrite Hkp_cy by ne_id; rewrite Hkp_cx by ne_id; rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | exact Hdy].
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'2 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hwz : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'2 _) _) _ _ _ _ |- _ => rename Hwz into Hwbz end.
  eapply tmi_fwc_writeback in Hwbz; [destruct Hwbz as (_ & Hu_wz & _ & (vz_w & _ & Hst_wz)) | exact Hco | exact Hsu | exact Hfz | change Ptrofs.max_unsigned with 4294967295; lia | ltac:(rewrite PTree.gss; reflexivity) | rewrite Hkp_wy by ne_id; rewrite Hkp_wx by ne_id; cbn [set_opttemp]; rewrite !PTree.gso by ne_id; rewrite Hkp_cz by ne_id; rewrite Hkp_cy by ne_id; rewrite Hkp_cx by ne_id; rewrite !PTree.gso by ne_id; rewrite PTree.gss; reflexivity | ne_id | exact Hdz].
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with Hfr : Mem.free_list _ _ = Some m' |- _ => rename Hfr into Hfr0 end.
  assert (Hu_f : Mem.unchanged_on W m2 m').
  { eapply tmi_free_blocks_of_env_unch; [| exact Hfr0].
    intros id b ty He0; destruct (ident_eq id SC._collision) as [-> | Hni];
      [rewrite PTree.gss in He0; inv He0; exact Hnw_col | rewrite PTree.gso in He0 by exact Hni; rewrite PTree.gempty in He0; discriminate]. }
  assert (Hfr_by : forall b0, b0 <> b_col -> Mem.unchanged_on (fun b _ => b = b0) m2 m').
  { intros b0 Hne; eapply tmi_free_blocks_of_env_unch; [| exact Hfr0].
    intros id b ty He0; destruct (ident_eq id SC._collision) as [-> | Hni];
      [rewrite PTree.gss in He0; inv He0; intros _ ->; exact (Hne eq_refl) | rewrite PTree.gso in He0 by exact Hni; rewrite PTree.gempty in He0; discriminate]. }
  split.
  { eapply Mem.unchanged_on_trans; [exact Hu_a | eapply Mem.unchanged_on_trans; [exact Hu_off | eapply Mem.unchanged_on_trans; [exact Hu_rad | eapply Mem.unchanged_on_trans; [exact Hu_cx | eapply Mem.unchanged_on_trans; [exact Hu_cy | eapply Mem.unchanged_on_trans; [exact Hu_cz | eapply Mem.unchanged_on_trans; [exact Hu_nw | eapply Mem.unchanged_on_trans; [exact Hu_w | eapply Mem.unchanged_on_trans; [exact Hu_wx | eapply Mem.unchanged_on_trans; [exact Hu_wy | eapply Mem.unchanged_on_trans; [exact Hu_wz | exact Hu_f]]]]]]]]]]]. }
  intros py Hbx_val Hby_val Hdisj_yx Hdisj_yz Hpy.
  assert (Hby_ne_col : by_ <> b_col) by (intro Heq; subst; exact (Hfr_bc Hby_val)).
  assert (Hbx_ne_col : bx <> b_col) by (intro Heq; subst; exact (Hfr_bc Hbx_val)).
  (* Trace `Vsingle py` from `m -> m1 -> ... -> b_col@4 -> (preserved by W'!) -> by_@oy -> m'` *)
  assert (Hpy_a : Mem.load Mfloat32 m1 by_ (Ptrofs.unsigned oy) = Some (Vsingle py)).
  { eapply (Mem.load_unchanged_on (fun b _ => Mem.valid_block m b)); [eapply Mem.alloc_unchanged_on; exact Ha0 | intros _ _; exact Hby_val | exact Hpy]. }
  match type of Hst_off with Mem.store _ _ _ _ _ = Some ?m_off =>
    assert (Hpy_off : Mem.load Mfloat32 m_off by_ (Ptrofs.unsigned oy) = Some (Vsingle py))
      by (eapply (Mem.load_unchanged_on (fun b _ => b <> b_col)); [eapply Mem.store_unchanged_on; [exact Hst_off | intros ? ? Hn; exact (Hn eq_refl)] | intros _ _; exact Hby_ne_col | exact Hpy_a]) end.
  match type of Hst_rad with Mem.store _ _ _ _ _ = Some ?m_rad =>
    assert (Hpy_rad : Mem.load Mfloat32 m_rad by_ (Ptrofs.unsigned oy) = Some (Vsingle py))
      by (eapply (Mem.load_unchanged_on (fun b _ => b <> b_col)); [eapply Mem.store_unchanged_on; [exact Hst_rad | intros ? ? Hn; exact (Hn eq_refl)] | intros _ _; exact Hby_ne_col | exact Hpy_off]) end.
  match type of Hst_cx with Mem.store _ _ _ _ _ = Some ?m_cx =>
    assert (Hpy_cx : Mem.load Mfloat32 m_cx by_ (Ptrofs.unsigned oy) = Some (Vsingle py))
      by (eapply (Mem.load_unchanged_on (fun b _ => b <> b_col)); [eapply Mem.store_unchanged_on; [exact Hst_cx | intros ? ? Hn; exact (Hn eq_refl)] | intros _ _; exact Hby_ne_col | exact Hpy_rad]) end.
  match type of Hst_cy with Mem.store _ _ _ _ _ = Some ?m_cy =>
    assert (Hcol4_cy : Mem.load Mfloat32 m_cy b_col 4 = Some (Vsingle py))
      by (rewrite Hpy_cx in Hld_vy; inv Hld_vy; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_cy) as Ls; cbn [Val.load_result] in Ls; exact Ls) end.
  match type of Hst_cz with Mem.store _ _ _ _ _ = Some ?m_cz =>
    assert (Hcol4_cz : Mem.load Mfloat32 m_cz b_col 4 = Some (Vsingle py));
    [erewrite Mem.load_store_other; [exact Hcol4_cy | exact Hst_cz | right; left; change (size_chunk Mfloat32) with 4; lia] |] end.
  match type of Hst_nw0 with Mem.store _ _ _ _ _ = Some ?m_nw =>
    assert (Hcol4_nw : Mem.load Mfloat32 m_nw b_col 4 = Some (Vsingle py));
    [erewrite Mem.load_store_other; [exact Hcol4_cz | exact Hst_nw0 | right; left; change (size_chunk Mfloat32) with 4; lia] |] end.
  match type of Hu_w' with Mem.unchanged_on _ _ ?m_w =>
    assert (Hcol4_w : Mem.load Mfloat32 m_w b_col 4 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact Hu_w' | intros j Hj; right; split; [reflexivity | change (size_chunk Mfloat32) with 4 in Hj; lia] | exact Hcol4_nw]) end.
  match type of Hst_wx with Mem.store _ _ _ _ _ = Some ?m_wx =>
    assert (Hcol4_wx : Mem.load Mfloat32 m_wx b_col 4 = Some (Vsingle py))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_wx Mfloat32 b_col 4 (or_introl (not_eq_sym Hbx_ne_col))); exact Hcol4_w) end.
  rewrite Hcol4_wx in Hld_wy; inv Hld_wy.
  match type of Hst_wy with Mem.store _ _ _ _ _ = Some ?m_wy =>
    assert (Hpy_wy : Mem.load Mfloat32 m_wy by_ (Ptrofs.unsigned oy) = Some (Vsingle py))
      by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_wy) as Ls; cbn [Val.load_result] in Ls; exact Ls) end.
  match type of Hst_wz with Mem.store _ _ _ _ _ = Some ?m_wz =>
    assert (Hpy_wz : Mem.load Mfloat32 m_wz by_ (Ptrofs.unsigned oy) = Some (Vsingle py))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_wz Mfloat32 by_ (Ptrofs.unsigned oy) (ltac:(destruct Hdisj_yz as [Hne | [Hl | Hr]]; [left; exact Hne | right; right; change (size_chunk Mfloat32) with 4; lia | right; left; change (size_chunk Mfloat32) with 4; lia]))); exact Hpy_wy) end.
  exact (Mem.load_unchanged_on _ _ _ _ _ _ _ (Hfr_by by_ Hby_ne_col) (fun _ _ => eq_refl) Hpy_wz).
Qed.
