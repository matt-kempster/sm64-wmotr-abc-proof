(* OpTopLvlInitFull70K.v -- `warp_area` full dispatch +                   *)
(* `initiate_delayed_warp` tick/idle + `sWarpDest` field helper (<= 250L).  *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D
  OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G
  OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area.

(* 1. Reusable `sWarpDest` Field Load Helper *)
Lemma k_wd_cenv_ok :
  match (prog_comp_env LU.prog) ! LU._WarpDest with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      (match co_su co with Struct => true | Union => false end) &&
      (match field_offset (prog_comp_env LU.prog) LU._type (co_members co) with OK (o', Full) => Z.eqb o' 0 | _ => false end) &&
      (match field_offset (prog_comp_env LU.prog) LU._areaIdx (co_members co) with OK (o', Full) => Z.eqb o' 2 | _ => false end) &&
      (match field_offset (prog_comp_env LU.prog) LU._nodeId (co_members co) with OK (o', Full) => Z.eqb o' 3 | _ => false end)
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma k_ld_wd_u8 : forall (ge : genv) (b_wd : block) (wd_co : composite) le m fld z v,
  Genv.find_symbol ge LU._sWarpDest = Some b_wd ->
  (genv_cenv ge) ! LU._WarpDest = Some wd_co ->
  field_offset (genv_cenv ge) fld (co_members wd_co) = OK (z, Full) ->
  0 <= z <= 3 ->
  eval_expr ge empty_env le m (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) fld tuchar) v ->
  Mem.load Mint8unsigned m b_wd z = Some v.
Proof.
  intros ge b_wd wd_co le m fld z v Swd Hco Hfo Hz He.
  inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [| match goal with Ht : typeof (Evar _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
  match goal with He0 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He0 end;
  match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Swd in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
  match goal with Ht : typeof (Evar _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
  match goal with Ec : _ ! LU._WarpDest = Some _ |- _ => first [constr_eq Ec Hco; fail 1 | rewrite Hco in Ec; inv Ec] end;
  match goal with Hf : field_offset _ _ _ = OK _ |- _ => first [constr_eq Hf Hfo; fail 1 | rewrite Hfo in Hf; inv Hf] end;
  rewrite Ptrofs.add_zero_l in *;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode typeof tuchar] in *; try discriminate end;
  match goal with Hc : By_value Mint8unsigned = By_value _ |- _ => inv Hc end;
  match goal with H1 : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in H1; rewrite Ptrofs.unsigned_repr in H1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact H1 end.
Qed.

Lemma k_wd_fields : forall lp, jrb_linked_full_70 lp ->
  exists wd_co,
    (genv_cenv (globalenv lp)) ! LU._WarpDest = Some wd_co /\
    field_offset (genv_cenv (globalenv lp)) LU._type (co_members wd_co) = OK (0, Full) /\
    field_offset (genv_cenv (globalenv lp)) LU._areaIdx (co_members wd_co) = OK (2, Full) /\
    field_offset (genv_cenv (globalenv lp)) LU._nodeId (co_members wd_co) = OK (3, Full).
Proof.
  intros lp H70; assert (LO_lu : linkorder LU.prog lp) by h_lo H70.
  pose proof k_wd_cenv_ok as Hwk; destruct ((prog_comp_env LU.prog) ! LU._WarpDest) as [wd_co|] eqn:Ewd; [| discriminate Hwk].
  apply andb_prop in Hwk as [Hwk Hn]; apply andb_prop in Hwk as [Hwk Ha];
  apply andb_prop in Hwk as [Hwk Ht]; apply andb_prop in Hwk as [Hcmp _].
  exists wd_co; repeat split;
    [exact (linkorder_genv_cenv_extends lp LU.prog LU._WarpDest wd_co LO_lu Ewd)
    | rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._type (co_members wd_co) LO_lu Hcmp);
      destruct (field_offset (prog_comp_env LU.prog) LU._type (co_members wd_co)) as [[o' []]|]; try discriminate Ht; apply Z.eqb_eq in Ht; subst; reflexivity
    | rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._areaIdx (co_members wd_co) LO_lu Hcmp);
      destruct (field_offset (prog_comp_env LU.prog) LU._areaIdx (co_members wd_co)) as [[o' []]|]; try discriminate Ha; apply Z.eqb_eq in Ha; subst; reflexivity
    | rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._nodeId (co_members wd_co) LO_lu Hcmp);
      destruct (field_offset (prog_comp_env LU.prog) LU._nodeId (co_members wd_co)) as [[o' []]|]; try discriminate Hn; apply Z.eqb_eq in Hn; subst; reflexivity].
Qed.

(* 2. Full `warp_area` Dispatch (`type = 0` Idle, `2` Area Change, Other) *)
Theorem op_full70_warp_area_full :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_unload_mario_area) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall ai m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_load_area) [Vint ai] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_init_mario_after_warp) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_warp_area) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m t m' vr H70 Habi Hm Hv Hfi Huma Hla Himaw Hfc.
  pose proof (proj1 Hm) as (_&_&_&Swd&_).
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_ar : linkorder AR.prog lp) by h_lo H70.
  destruct (k_wd_fields lp H70) as (wd_co & Hco & Hft & Hfa & _).
  destruct (lui_wdest_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (wt&wl&wa&wn&Hwt&Hwl&Hwa&Hwn&Hjrb).
  destruct (Int.eq_dec wt Int.zero) as [-> | Hnz].
  { destruct (op_full70_warp_area_idle lp f m t m' vr H70 Hm Hwt Hfc) as [_ ->]; exact (conj Hfi Hv). }
  destruct (linkorder_resolves_internal lp LU.prog LU._level_control_timer LU.f_level_control_timer LO_lu ltac:(vm_compute; reflexivity)) as [blct [Slct Hflct]].
  destruct (linkorder_resolves_internal lp AR.prog AR._unload_mario_area AR.f_unload_mario_area LO_ar ltac:(vm_compute; reflexivity)) as [buma [Suma Hfuma]].
  destruct (linkorder_resolves_internal lp AR.prog AR._load_area AR.f_load_area LO_ar ltac:(vm_compute; reflexivity)) as [bla [Sla Hfla]].
  destruct (linkorder_resolves_internal lp LU.prog LU._init_mario_after_warp LU.f_init_mario_after_warp LO_lu ltac:(vm_compute; reflexivity)) as [bimaw [Simaw Hfimaw]].
  unfold LU.f_warp_area in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&m0&Hs1&Hif&_) end.
  assert (Hm0 : m0 = m1) by (inv Hs1; reflexivity); subst m0.
  inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
    [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi Hv) end].
  assert (Hca_n : forall t0 le0 m0 o0,
    exec_stmt function_entry2 (globalenv lp) empty_env x1 m1
      (Ssequence (Sset LU._t'2 (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) LU._type tuchar))
        (Sifthenelse (Ebinop Oeq (Etempvar LU._t'2 tuchar) (Econst_int (Int.repr 2) tint) tint)
          (Ssequence (Scall None (Evar LU._level_control_timer (Tfunction (tint :: nil) tushort cc_default)) (Econst_int (Int.repr 3) tint :: nil))
            (Ssequence (Scall None (Evar LU._unload_mario_area (Tfunction nil tvoid cc_default)) nil)
              (Ssequence (Sset LU._t'3 (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) LU._areaIdx tuchar))
                (Scall None (Evar LU._load_area (Tfunction (tint :: nil) tvoid cc_default)) (Etempvar LU._t'3 tuchar :: nil))))) Sskip))
      t0 le0 m0 o0 -> o0 = Out_normal).
  { intros t0 le0 m0 o0 Hs; inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end].
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end;
    match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end].
    repeat match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hr; [| first [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end]] end;
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; reflexivity end. }
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ (Scall None (Evar LU._init_mario_after_warp _) _)) _ _ _ _ |- _ =>
    eapply lu_seq_n in Hq; [| exact Hca_n]; destruct Hq as (?&?&?&ma1&Hca&Him&_) end.
  assert (H1 : LvlUpdFullInv f ma1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma1 b)).
  { eapply lu_seq_n in Hca; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hca as (?&?&?&m0'&Hs2&Hif2&_).
    assert (m0' = m1) by (inv Hs2; reflexivity); subst m0'.
    inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end;
      [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi Hv) end].
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m_l&Hc_l&Hr1&_) end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m_u&Hc_u&Hr2&_) end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m_a&Hs3&Hc_a&_) end.
    assert (m_a = m_u) by (inv Hs3; reflexivity); subst m_a.
    assert (Hfl : LvlUpdFullInv f m_l /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_l b)).
    { inv Hc_l; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Slct | do 3 eexists; reflexivity]; subst end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hflct in Hfp; inv Hfp end;
      repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
      repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
      repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof] in Hc; inv Hc end;
      match goal with Hfc0 : eval_funcall _ _ _ (Internal LU.f_level_control_timer) _ _ _ _ |- _ => eapply op_full70_audio_menu_preserves_full in Hfc0; [destruct Hfc0 as [Hfi_l Hu_l]; exact (conj Hfi_l (f_val_unch f _ _ _ Hv Hu_l)) | exact H70 | exact Habi | exact Hm | exact Hv | exact Hflct | repeat constructor | do 11 right; left; reflexivity | exact Hfi] end. }
    destruct Hfl as [Hfi_l Hv_l].
    assert (Hfu : LvlUpdFullInv f m_u /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_u b))
      by (inv Hc_u; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Suma | do 3 eexists; reflexivity]; subst end;
          match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfuma in Hfp; inv Hfp end;
          repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
          repeat match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
          exact (Huma m_l _ m_u _ Hv_l Hfi_l ltac:(eassumption))).
    destruct Hfu as [Hfi_u Hv_u].
    inv Hc_a; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Sla | do 3 eexists; reflexivity]; subst end;
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfla in Hfp; inv Hfp end;
    repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
    repeat match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hc : Cop.sem_cast ?vc _ _ _ = Some _ |- _ =>
      destruct vc; cbn [Cop.sem_cast Cop.classify_cast typeof] in Hc; try discriminate Hc; inv Hc end.
    - match goal with Hf : eval_funcall _ _ _ (Internal AR.f_load_area) _ _ _ _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast Cop.cast_int_int typeof tuchar tint] in Hf;
        exact (Hla _ m_u _ ma1 _ Hv_u Hfi_u Hf) end.
    - exfalso. inv Hs3.
      match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
        eapply k_ld_wd_u8 in He; [| exact Swd | exact Hco | exact Hfa | lia] end.
      rewrite PTree.gss in H6. injection H6 as ->.
      pose proof (Mem.load_result _ _ _ _ _ H15) as Hlr.
      change (size_chunk_nat Mint8unsigned) with 1%nat in Hlr.
      cbn [Mem.getN decode_val proj_bytes] in Hlr.
      destruct (ZMap.get 2 (PMap.get (lb_wdest (fb_lg f)) (Mem.mem_contents m_u))); discriminate Hlr. }
  destruct H1 as [Hfi1 Hv1].
  inv Him; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Simaw | do 3 eexists; reflexivity]; subst end;
  match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfimaw in Hfp; inv Hfp end;
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
  exact (Himaw ma1 _ m' _ Hv1 Hfi1 ltac:(eassumption)).
Qed.

(* 3. `initiate_delayed_warp` Timer-Tick Case (0 Callee Hyps!) *)
Fixpoint k_pure_ok (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => k_pure_ok s1 && k_pure_ok s2
  | _ => false
  end.
Local Lemma k_pure_out_n : forall lp e le m s t le' m' o,
  k_pure_ok s = true ->
  exec_stmt function_entry2 (globalenv lp) e le m s t le' m' o ->
  o = Out_normal.
Proof.
  intros lp e le m s t le' m' o Hk Hex.
  induction Hex; cbn [k_pure_ok] in Hk; try discriminate Hk; try reflexivity;
    apply andb_true_iff in Hk as [H1 H2];
    [exact (IHHex2 H2) | exact (IHHex H1) | destruct b; [exact (IHHex H1) | exact (IHHex H2)]].
Qed.

Theorem op_full70_initiate_delayed_warp_tick :
  forall lp (f : LvlUpdFullBlocks) b_dwt m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpTimer = Some b_dwt ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (exists op dwt,
      Mem.load Mint16signed m (lb_dwop (fb_lg f)) 0 = Some (Vint op) /\
      Int.eq op Int.zero = false /\
      Mem.load Mint16signed m b_dwt 0 = Some (Vint dwt) /\
      Int.eq (Int.sign_ext 16 (Int.sub dwt Int.one)) Int.zero = false) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_initiate_delayed_warp) nil t m' vr ->
    t = E0 /\ LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_dwt m t m' vr H70 Habi Hm Sdwt Hv Hfi (op & dwt & Hop & Hnz & Hdwt & Hdwt_nz) Hfc.
  pose proof (proj1 Hm) as (_&_&_&_&_&_&_&_&_&_&_&Sdw&_).
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70.
  assert (Hgd : lu_prot_disj (globalenv lp) (lu_fb_W f) [LU._sDelayedWarpTimer])
    by (eapply lu_fb_W_disj; [exact Hm | vm_compute; reflexivity]).
  unfold LU.f_initiate_delayed_warp in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse (Etempvar LU._t'3 _) _ _)) _ _ _ _ |- _ =>
    inv H0; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply k_pure_out_n in Ha; [contradiction | reflexivity] end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'29 _) _) _ _ _ _ |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._t'29 _) _ _ _ _ |- _ => inv H0; contradiction end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._t'29 _) _ _ _ _ |- _ =>
    inv H0; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Sdw | reflexivity]; rewrite Hop in He; inv He end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end.
  2:{ exfalso.
      match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in H11.
      cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint] in H11.
      change (Int.repr 0) with Int.zero in H11. rewrite Hnz in H11. inv H11.
      cbn [Archi.ptr64 Cop.bool_val Cop.classify_bool typeof Val.of_bool negb] in H16.
      rewrite Hnz in H16. cbn in H16. discriminate H16. }
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset LU._t'3 _)) _ _ _ _ |- _ =>
    inv Hq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply k_pure_out_n in Ha; [contradiction | reflexivity] end] end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    inv Hq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply k_pure_out_n in Ha; [contradiction | reflexivity] end] end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'30 _) (Sset LU._t'4 _)) _ _ _ _ |- _ =>
    inv Hq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply k_pure_out_n in Ha; [contradiction | reflexivity] end] end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._t'30 _) _ _ _ _ |- _ =>
    inv H0; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Sdwt | reflexivity]; rewrite Hdwt in He; inv He end end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._t'4 _) _ _ _ _ |- _ =>
    inv H0;
    match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ho : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith, Cop.sem_cast in Ho;
      cbn [Cop.classify_sub Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in Ho;
      inv Ho end;
    match goal with Hc : Cop.sem_cast _ _ _ _ = _ |- _ =>
      cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; inv Hc end end.
  match goal with Hwr : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sDelayedWarpTimer _) _) _ _ ?ms _ |- _ =>
    inv Hwr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Sdwt in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ =>
    inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode typeof tshort] in Hm; try discriminate Hm; inv Hm end end.
  match goal with
  | Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst
  | Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
      change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst
  end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tshort Archi.ptr64] in Hc; inv Hc end.
  match goal with Hst : Mem.store _ ?m_in ?bl _ ?vv = Some ?ms |- _ =>
    assert (Hu : Mem.unchanged_on (lu_fb_W f) m_in ms)
      by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hw; exact (Hgd LU._sDelayedWarpTimer bl (or_introl eq_refl) Sdwt i Hw)]);
    assert (Hnb' : spec_mem_no_blk (lb_dbgtxt (fb_lg f)) ms /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) ms /\ spec_mem_no_blk (lb_cred (fb_lg f)) ms /\ spec_mem_no_blk (lb_demo (fb_lg f)) ms)
      by (destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4);
          assert (Hv0 : forall bx, OpSaveChainAndFraming.val_no_blk bx vv) by (intro bx; cbn [OpSaveChainAndFraming.val_no_blk]; exact I);
          exact (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N1 (Hv0 _) Hst)
                (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N2 (Hv0 _) Hst)
                (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N3 (Hv0 _) Hst)
                      (osr_mem_store_no_blk _ _ _ _ _ _ _ N4 (Hv0 _) Hst))))) end.
  match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._t'3 _) _ _ _ _ |- _ =>
    inv H0;
    match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ho : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in Ho;
      cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in Ho;
      inv Ho end;
    match goal with Hc : Cop.sem_cast _ _ _ _ = _ |- _ =>
      cbn [Cop.sem_cast Cop.classify_cast typeof Val.of_bool tbool tint Archi.ptr64] in Hc;
      change (Int.repr 0) with Int.zero in Hc; change (Int.repr 1) with Int.one in Hc; rewrite ?Hdwt_nz in Hc;
      cbn [negb bool_val Cop.bool_val Cop.classify_bool Val.of_bool] in Hc; inv Hc end end.
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end;
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb; [cbn in Hbv; discriminate Hbv |] end;
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  rewrite ?E0_left, ?E0_right; split; [reflexivity |].
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  pose proof (conj (Plt_Ple_trans _ _ _ V1 (Mem.unchanged_on_nextblock _ _ _ Hu))
                   (conj (Plt_Ple_trans _ _ _ V2 (Mem.unchanged_on_nextblock _ _ _ Hu))
                         (conj (Plt_Ple_trans _ _ _ V3 (Mem.unchanged_on_nextblock _ _ _ Hu))
                               (Plt_Ple_trans _ _ _ V4 (Mem.unchanged_on_nextblock _ _ _ Hu))))) as Hvb'.
  pose proof (lu_ext_of_unch f _ _ (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f _ _ He' Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu)).
Qed.
