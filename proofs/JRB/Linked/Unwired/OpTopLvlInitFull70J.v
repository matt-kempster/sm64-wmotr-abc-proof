(* OpTopLvlInitFull70J.v -- FULL `update_hud_values` (0 callee hyps!)    *)
(* and `reset_dialog_render_state` (0 callee hyps!) for Stub #9 (<=300L). *)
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
  OpTopLvlInitFull70H OpTopLvlInitFull70I
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module IM := ingame_menu. Module CM := camera.

(* 1. Fast Top-Level Certs & Standalone Induction Helpers *)
Fixpoint j_hud_ok (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset id (Evar gv (Tpointer _ _)) =>
      if tmi_in_id id [LU._t'19; LU._t'16] then Pos.eqb gv LU._gMarioState else true
  | Sset id _ => negb (tmi_in_id id [LU._t'19; LU._t'16])
  | Sassign (Efield (Ederef (Etempvar p _) (Tstruct sn _)) fld (Tint I8 Signed _)) _ =>
      tmi_in_id p [LU._t'19; LU._t'16] && Pos.eqb sn LU._MarioState && Pos.eqb fld LU._numLives
  | Sassign (Efield (Evar gv (Tstruct _ _)) _ ft) _ => Pos.eqb gv LU._gHudDisplay && tmi_by_value_b ft
  | Ssequence a b | Sifthenelse _ a b => j_hud_ok a && j_hud_ok b
  | Scall None (Evar fid (Tfunction _ _ _)) _ => Pos.eqb fid AE._play_sound
  | _ => false end.

Lemma j_hud_body_ok : j_hud_ok (fn_body LU.f_update_hud_values) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma j_ext_av_no_gms : forallb (fun i => negb (Pos.eqb i LU._gMarioState)) lu_ext_av = true.
Proof. vm_compute; reflexivity. Qed.
Lemma j_ms_numlives_ok :
  match (prog_comp_env LU.prog) ! LU._MarioState with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      match field_offset (prog_comp_env LU.prog) LU._numLives (co_members co) with OK (o', Full) => Z.eqb o' 173 | _ => false end
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Fixpoint j_tcd_ok (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ => true
  | Sassign lhs _ => tmi_lhs_ok lu_ext_av [] [] lhs
  | Ssequence a b | Sifthenelse _ a b => j_tcd_ok a && j_tcd_ok b
  | Scall None (Evar fid (Tfunction _ _ _)) _ => Pos.eqb fid CM._trigger_cutscene_dialog
  | _ => false end.
Lemma j_tail_rd_ok :
  j_tcd_ok (match fn_body IM.f_reset_dialog_render_state with Ssequence _ s => s | _ => Sskip end) = true.
Proof. vm_compute; reflexivity. Qed.

Local Lemma j_exec_hud_ok : forall (ge : genv) (W : block -> Z -> Prop) (bm b_gms : block) mco
  (Hco : (genv_cenv ge) ! LU._MarioState = Some mco)
  (Hfo : field_offset (genv_cenv ge) LU._numLives (co_members mco) = OK (173, Full))
  (Sgms : Genv.find_symbol ge LU._gMarioState = Some b_gms)
  (Hhud_d : forall b o, Genv.find_symbol ge LU._gHudDisplay = Some b -> ~ W b o)
  (Hbm_w : forall b o, b = bm -> 173 <= o < 174 -> ~ W b o)
  (Hbm_gms : forall o, W b_gms o)
  (H_ps : forall b fd va t0 m0 m1 vr0, Genv.find_symbol ge AE._play_sound = Some b ->
     Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
     (forall x o, W x o -> Mem.valid_block m0 x) ->
     eval_funcall function_entry2 ge m0 fd va t0 m1 vr0 -> Mem.unchanged_on W m0 m1),
  forall e le m0 s t0 le' m1 o0, exec_stmt function_entry2 ge e le m0 s t0 le' m1 o0 ->
    j_hud_ok s = true -> (forall b o, W b o -> Mem.valid_block m0 b) ->
    (forall id b ty, e ! id = Some (b, ty) -> False) ->
    (forall id b o, In id [LU._t'19; LU._t'16] -> le ! id = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero) ->
    Mem.load Mptr m0 b_gms 0 = Some (Vptr bm Ptrofs.zero) ->
    Mem.unchanged_on W m0 m1 /\ (forall id b o, In id [LU._t'19; LU._t'16] -> le' ! id = Some (Vptr b o) -> b = bm /\ o = Ptrofs.zero).
Proof.
  intros ge W bm b_gms mco Hco Hfo Sgms Hhud_d Hbm_w Hbm_gms H_ps e le m0 s t0 le' m1 o0 Hex.
  induction Hex; intros Hk Hv0 He Hp Hgm0; cbn [j_hud_ok] in Hk; try discriminate;
    try exact (conj (Mem.unchanged_on_refl _ _) Hp).
  - (* Sassign *)
    destruct a1; try discriminate Hk; destruct a1; try discriminate Hk;
      [destruct t0; try discriminate Hk
      | destruct a1; try discriminate Hk; destruct t0; try discriminate Hk].
    + apply andb_true_iff in Hk as [Hk Hbv]; apply Pos.eqb_eq in Hk; subst; split; [| exact Hp].
      inv H; [match goal with He0 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He0 end | match goal with Ht : typeof (Evar _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
      match goal with Hl0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hl0; [exfalso; exact (He _ _ _ ltac:(eassumption)) | pose proof (Hhud_d loc) as Hd] end.
      match goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0; cbn [access_mode] in *; try discriminate end.
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
        [eapply Mem.store_unchanged_on; [eassumption | intros x _ Hw; exact (Hd x ltac:(eassumption) Hw)]
        | unfold tmi_by_value_b in Hbv; match goal with E : access_mode _ = By_copy |- _ => cbn [typeof] in E; rewrite E in Hbv; discriminate Hbv end
        | match goal with Hsb : context [store_bitfield] |- _ => inv Hsb end;
          eapply Mem.store_unchanged_on; [eassumption | intros x _ Hw; exact (Hd x ltac:(eassumption) Hw)]].
    + destruct t; try discriminate Hk; destruct i2; try discriminate Hk; destruct s; try discriminate Hk.
      apply andb_true_iff in Hk as [Hk Hfl]; apply andb_true_iff in Hk as [Hin Hsn];
      apply tmi_in_id_spec in Hin; apply Pos.eqb_eq in Hfl; apply Pos.eqb_eq in Hsn; subst; split; [| exact Hp].
      inv H; [| match goal with Ht : typeof (Ederef _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
      match goal with Hd1 : deref_loc _ _ _ _ _ _ |- _ => inv Hd1; cbn [access_mode typeof] in *; try discriminate; try (match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end) end.
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
      match goal with He2 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        inv He2; [| match goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end] end.
      match goal with E : le ! _ = Some _ |- _ => destruct (Hp _ _ _ Hin E) as [-> ->] end.
      match goal with Ht : Tstruct LU._MarioState _ = Tstruct _ _ |- _ => inv Ht end.
      match goal with Ec : _ ! LU._MarioState = Some _ |- _ => first [constr_eq Ec Hco; fail 1 | rewrite Hco in Ec; inv Ec] end.
      match goal with Hf : field_offset _ _ _ = OK _ |- _ => first [constr_eq Hf Hfo; fail 1 | rewrite Hfo in Hf; inv Hf] end.
      rewrite Ptrofs.add_zero_l in *.
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end; cbn [Mem.storev access_mode] in *; try discriminate;
        [match goal with Hc : By_value _ = By_value _ |- _ => inv Hc end;
         match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
           eapply Mem.store_unchanged_on; [exact Hst | intros x Hx Hw; exact (Hbm_w bm x eq_refl ltac:(change (Ptrofs.unsigned (Ptrofs.repr 173)) with 173 in Hx; cbn [size_chunk] in Hx; lia) Hw)] end].
  - (* Sset *)
    split; [apply Mem.unchanged_on_refl | intros id0 b0 o0 Hi Hl].
    destruct (peq id0 id) as [->|Hn]; [| rewrite PTree.gso in Hl by exact Hn; exact (Hp _ _ _ Hi Hl)].
    rewrite PTree.gss in Hl; inv Hl; rewrite (proj2 (tmi_in_id_spec id [LU._t'19; LU._t'16]) Hi) in Hk.
    destruct a; try discriminate Hk; destruct t; try discriminate Hk; apply Pos.eqb_eq in Hk; subst.
    inv H; match goal with Hl0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl0; [exfalso; exact (He _ _ _ ltac:(eassumption)) | rewrite Sgms in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode Mem.loadv Archi.ptr64] in *; try discriminate; try (match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end) end.
    match goal with E : context [By_value chunk] |- _ => cbn [Mptr Archi.ptr64] in E; inv E end.
    match goal with H0 : Mem.load Mptr _ _ (Ptrofs.unsigned Ptrofs.zero) = Some _ |- _ => rewrite Ptrofs.unsigned_zero, Hgm0 in H0; inv H0; exact (conj eq_refl eq_refl) end.
  - (* Scall play_sound *)
    destruct optid; try discriminate Hk; destruct a; try discriminate Hk;
    match type of Hk with match ?tt with _ => _ end = true => destruct tt; try discriminate Hk end;
    apply Pos.eqb_eq in Hk; subst.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl0; [exfalso; exact (He _ _ _ ltac:(eassumption)) |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn in *; discriminate); try (match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end) end.
    split; [eapply H_ps; [eassumption | eassumption | exact Hv0 | eassumption] | exact Hp].
  - (* Ssequence *)
    apply andb_true_iff in Hk as [H1 H2]; destruct (IHHex1 H1 Hv0 He Hp Hgm0) as [Hu1 Hp1].
    assert (Hgm1 : Mem.load Mptr m1 b_gms 0 = Some (Vptr bm Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu1 | intros x _; exact (Hbm_gms x) | exact Hgm0]).
    destruct (IHHex2 H2 (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv0 b o Hw)) He Hp1 Hgm1) as [Hu2 Hp2].
    exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Hp2).
  - (* Ssequence skip/abort *)
    apply andb_true_iff in Hk as [H1 _]; exact (IHHex H1 Hv0 He Hp Hgm0).
  - (* Sifthenelse *)
    apply andb_true_iff in Hk as [H1 H2]; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [exact (IHHex H1 Hv0 He Hp Hgm0) | exact (IHHex H2 Hv0 He Hp Hgm0)].
Qed.

Local Lemma j_exec_tcd_ok : forall (ge : genv) (W : block -> Z -> Prop)
  (Hgd : lu_prot_disj ge W lu_ext_av)
  (H_tcd : forall b fd va t0 m0 m1 vr0, Genv.find_symbol ge CM._trigger_cutscene_dialog = Some b ->
     Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
     (forall x o, W x o -> Mem.valid_block m0 x) ->
     eval_funcall function_entry2 ge m0 fd va t0 m1 vr0 -> Mem.unchanged_on W m0 m1),
  forall e le m0 s t0 le' m2 o0, exec_stmt function_entry2 ge e le m0 s t0 le' m2 o0 ->
    j_tcd_ok s = true ->
    (forall b o, W b o -> Mem.valid_block m0 b) -> (forall id b ty, e ! id = Some (b, ty) -> False) ->
    Mem.unchanged_on W m0 m2.
Proof.
  intros ge W Hgd H_tcd e le m0 s t0 le' m2 o0 Hex; induction Hex; intros Hk Hv0 He;
    cbn [j_tcd_ok] in Hk; try discriminate; try apply Mem.unchanged_on_refl.
  - unfold tmi_lhs_ok in Hk; apply andb_true_iff in Hk as [Hbv Hlhs].
    assert (Hd : forall x, ~ W loc x)
      by (eapply tmi_lhs_write_disjoint_W; [unfold tmi_lhs_ok; rewrite Hbv, Hlhs; reflexivity | intros ? ? ? ? E; exfalso; exact (He _ _ _ E) | exact Hgd | intros ? ? ? [] | exact H]).
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
      [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hd i Hw)]
      | unfold tmi_by_value_b in Hbv; match goal with E : access_mode _ = By_copy |- _ => rewrite E in Hbv; discriminate end
      | match goal with Hs : context [store_bitfield] |- _ => inv Hs end; eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hd i Hw)]].
  - destruct optid; try discriminate Hk; destruct a; try discriminate Hk;
    destruct t0; try discriminate Hk; apply Pos.eqb_eq in Hk; subst;
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [exfalso; exact (He _ _ _ ltac:(eassumption)) |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate; try (match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end) end;
    eapply H_tcd; [eassumption | eassumption | exact Hv0 | eassumption].
  - apply andb_true_iff in Hk as [H1 H2]; pose proof (IHHex1 H1 Hv0 He) as Hu1;
    exact (Mem.unchanged_on_trans _ _ _ _ Hu1 (IHHex2 H2 (fun b o Hw => Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hv0 b o Hw)) He)).
  - apply andb_true_iff in Hk as [H1 _]; exact (IHHex H1 Hv0 He).
  - apply andb_true_iff in Hk as [H1 H2]; match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [exact (IHHex H1 Hv0 He) | exact (IHHex H2 Hv0 He)].
Qed.

(* 2. FULL `update_hud_values` Closure (0 Remaining Callee Hyps!) *)
Theorem op_full70_update_hud_values_full :
  forall lp (f : LvlUpdFullBlocks) b_gms m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    Mem.valid_block m b_gms ->
    Mem.load Mptr m b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero) ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_update_hud_values) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_gms m t m' vr H70 Habi Hm Sgms Vgms Hgms_ld Hv Hfi Hfc.
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_ae : linkorder AE.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd.
  pose proof j_ms_numlives_ok as Hmk; destruct ((prog_comp_env LU.prog) ! LU._MarioState) as [mco|] eqn:Emco; [| discriminate Hmk].
  apply andb_prop in Hmk as [Hcmp Hfo_b].
  assert (Hco : (genv_cenv (globalenv lp)) ! LU._MarioState = Some mco) by exact (linkorder_genv_cenv_extends lp LU.prog LU._MarioState mco LO_lu Emco).
  assert (Hfo : field_offset (genv_cenv (globalenv lp)) LU._numLives (co_members mco) = OK (173, Full)).
  { rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._numLives (co_members mco) LO_lu Hcmp).
    destruct (field_offset (prog_comp_env LU.prog) LU._numLives (co_members mco)) as [[o' []]|]; try discriminate Hfo_b; apply Z.eqb_eq in Hfo_b; subst; reflexivity. }
  assert (Hbm_ne_gms : fb_bm f <> b_gms)
    by (pose proof Hm as (_&_&_&_&_&_&_&_&Sbm&_); eapply Genv.global_addresses_distinct; [| exact Sbm | exact Sgms]; apply Pos.eqb_neq; vm_compute; reflexivity).
  set (W := fun b o => lu_bm_lives_W f b o \/ b = b_gms).
  assert (HgdW : lu_prot_disj (globalenv lp) W lu_ext_av).
  { intros id b Hi Hs0 o [[Hw _] | E]; [exact (Hgd id b Hi Hs0 o Hw) |].
    pose proof j_ext_av_no_gms as Hno; rewrite forallb_forall in Hno; specialize (Hno id Hi); apply negb_true_iff, Pos.eqb_neq in Hno.
    exact (Genv.global_addresses_distinct _ Hno Hs0 Sgms E). }
  assert (O_ps : lu_stmt_ok lu_ext_av [] [] [] (fn_body AE.f_play_sound) = true) by (vm_compute; reflexivity).
  assert (H_ps : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_play_sound) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (intros; h_leaf W HgdW O_ps).
  destruct (linkorder_resolves_internal lp LU.prog LU._update_hud_values LU.f_update_hud_values LO_lu ltac:(vm_compute; reflexivity)) as [b_uh [Suh Hfuh]].
  destruct (lu_z4_nb_preserved lp (fb_save f) (fb_bm f) (fb_pool f) (fb_lg f) b_uh (Internal LU.f_update_hud_values) m nil t m' vr H70 Habi (proj1 Hm) Hfuh Hfc (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) (Forall_nil _)) as [Hvb' Hnb'].
  unfold LU.f_update_hud_values in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  assert (HvW : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o [[Hw _]| ->]; [exact (Hv b o Hw) | exact Vgms]).
  assert (Hbm_w : forall b o, b = fb_bm f -> 173 <= o < 174 -> ~ W b o)
    by (intros b o -> Ho [[_ [Nb|No]]|Eg]; [exact (Nb eq_refl) | lia | exact (Hbm_ne_gms Eg)]).
  assert (Hp0 : forall id b o, In id [LU._t'19; LU._t'16] -> (create_undef_temps (fn_temps LU.f_update_hud_values)) ! id = Some (Vptr b o) -> b = fb_bm f /\ o = Ptrofs.zero).
  { intros id b o [<-|[<-|[]]] Hl; vm_compute in Hl; discriminate Hl. }
  destruct (j_exec_hud_ok (globalenv lp) W (fb_bm f) b_gms mco Hco Hfo Sgms
    (fun b o Hs => HgdW LU._gHudDisplay b ltac:(unfold lu_ext_av, lu_audio_av; simpl; tauto) Hs o)
    Hbm_w
    (fun _ => or_intror eq_refl)
    (fun b fd va t0 m0 m1 vr0 Hs Hfp Hv0 Hc => ltac:(h_res_call lp LO_ae AE._play_sound AE.f_play_sound Hs Hfp Hv0 H_ps Hc))
    _ _ _ _ _ _ _ _ ltac:(eassumption) j_hud_body_ok HvW
    (fun _ _ _ E => ltac:(unfold empty_env in E; rewrite PTree.gempty in E; discriminate))
    Hp0 Hgms_ld) as [HuW _].
  assert (Hu : Mem.unchanged_on (lu_bm_lives_W f) m1 m') by (eapply Mem.unchanged_on_implies; [exact HuW | intros b o Hw _; left; exact Hw]).
  split; [exact (i_unch_lives_preserves_full lp f m1 m' Hvb' Hnb' Hm Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) | intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (Mem.unchanged_on_nextblock _ _ _ HuW))].
Qed.

(* 3. FULL `reset_dialog_render_state` Closure (0 Callee Hyps!) *)
Theorem op_full70_reset_dialog_render_state_preserves :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal IM.f_reset_dialog_render_state) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m t m' vr H70 Habi Hm Hv Hfi Hfc.
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_cm : linkorder CM.prog lp) by h_lo H70; assert (LO_im : linkorder IM.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd.
  destruct (lo_resolves_symbol IM.prog lp IM._reset_dialog_render_state (Gfun (Internal IM.f_reset_dialog_render_state)) LO_im ltac:(vm_compute; reflexivity)) as [b_rd Srd].
  assert (Hfrd : Genv.find_funct_ptr (globalenv lp) b_rd = Some (Internal IM.f_reset_dialog_render_state))
    by exact (tmi_linkorder_fun IM.prog lp IM._reset_dialog_render_state IM.f_reset_dialog_render_state LO_im ltac:(vm_compute; reflexivity) b_rd Srd).
  assert (O_tcd : lu_stmt_ok lu_ext_av [] [] [CM._start_object_cutscene_without_focus] (fn_body CM.f_trigger_cutscene_dialog) = true) by (vm_compute; reflexivity).
  assert (O_soc : lu_stmt_ok lu_ext_av [] [] [] (fn_body CM.f_start_object_cutscene_without_focus) = true) by (vm_compute; reflexivity).
  assert (H_soc : forall m0 va0 t0 m1 vr0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_start_object_cutscene_without_focus) va0 t0 m1 vr0 -> Mem.unchanged_on (lu_fb_W f) m0 m1) by (intros; h_leaf (lu_fb_W f) Hgd O_soc).
  assert (H_tcd : forall m0 va0 t0 m1 vr0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_trigger_cutscene_dialog) va0 t0 m1 vr0 -> Mem.unchanged_on (lu_fb_W f) m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_tcd | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_cm CM._start_object_cutscene_without_focus CM.f_start_object_cutscene_without_focus Hs Hfp Hv2 H_soc Hc]).
  destruct (lu_z4_nb_preserved lp (fb_save f) (fb_bm f) (fb_pool f) (fb_lg f) b_rd (Internal IM.f_reset_dialog_render_state) m nil t m' vr H70 Habi (proj1 Hm) Hfrd Hfc (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) (Forall_nil _)) as [Hvb' Hnb'].
  unfold IM.f_reset_dialog_render_state in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma1&Hc1&Hrest&_) end.
  assert (H1 : LvlUpdFullInv f ma1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma1 b)).
  { destruct (linkorder_resolves_internal lp LU.prog LU._level_set_transition LU.f_level_set_transition LO_lu ltac:(vm_compute; reflexivity)) as [bl [Hsl Hfl]].
    inv Hc1; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsl | do 3 eexists; reflexivity]; subst end;
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfl in Hfp; inv Hfp end;
    repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
    repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
    repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] | He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end;
    destruct (op_full70_level_set_transition_preserves lp f Int.zero (Vint Int.zero) m1 _ ma1 _ Hm (or_introl eq_refl) Hv Hfi ltac:(eassumption)) as (_&Hfi1&Hu1);
    exact (conj Hfi1 (f_val_unch f _ _ _ Hv Hu1)). }
  destruct H1 as [Hfi1 Hv1].
  assert (Hu_tail : Mem.unchanged_on (lu_fb_W f) ma1 m')
    by (eapply j_exec_tcd_ok; [exact Hgd | intros b fd va t0 m0 m2 vr0 Hs Hfp Hv0 Hc; h_res_call lp LO_cm CM._trigger_cutscene_dialog CM.f_trigger_cutscene_dialog Hs Hfp Hv0 H_tcd Hc | exact Hrest | exact j_tail_rd_ok | exact Hv1 | intros ? ? ? E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate]).
  pose proof (lu_ext_of_unch f ma1 m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu_tail Hvb' Hnb' (lfi_ext _ _ Hfi1)) as He'.
  exact (conj (lu_unch_preserves_full f ma1 m' He' Hu_tail (Hv1 (fb_crs f) 0 ltac:(h_in_prot)) (Hv1 (fb_area f) 0 ltac:(h_in_prot)) Hfi1) (f_val_unch f _ _ _ Hv1 Hu_tail)).
Qed.
