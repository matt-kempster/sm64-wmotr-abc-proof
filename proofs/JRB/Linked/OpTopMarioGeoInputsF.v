(* OpTopMarioGeoInputsF.v — Exact `ClightBigstep` frame lemmas for
   `sound_init.f_fadeout_music` (discharged directly, zero opaque hyp!) and
   `level_update.f_level_trigger_warp(m, 18)`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario surface_collision level_update area audio_external sound_init.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpTopMarioGeoInputsA OpTopMarioGeoInputsB.

Local Open Scope Z_scope.
Local Opaque mario.prog surface_collision.prog level_update.prog
  area.prog audio_external.prog sound_init.prog prog_comp_env.
Module M := mario.
Module LU := level_update.
Module AR := area.
Module AE := audio_external.
Module SI := sound_init.

(** 6 static audio globals mutated by `fadeout_music` and its callees. *)
Definition tmi_audio_write_globals : list ident :=
  [AE._gSequencePlayers; AE._D_80360928; AE._sHasStartedFadeOut;
   SI._sCurrentMusic; SI._sCurrentShellMusic; SI._sCurrentCapMusic].

Definition tmi_audio_globals_disj (ge : genv) (W : block -> Z -> Prop) : Prop :=
  forall id b, In id tmi_audio_write_globals -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o.

Local Lemma tmi_eval_ptr_add_evar_arr_blk : forall (ge : genv) e le m id ty idx t b o,
  e ! id = None -> tmi_is_arr_ty ty = true -> tmi_is_int_ty (typeof idx) = true ->
  eval_expr ge e le m (Ebinop Oadd (Evar id ty) idx t) (Vptr b o) ->
  Genv.find_symbol ge id = Some b.
Proof.
  intros ge e le m id ty idx t b o Hnl Harr Hint Hev.
  inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with He1 : eval_expr _ _ _ _ (Evar id ty) _ |- _ => inv He1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Evar id ty) _ _ _ |- _ =>
    inv Hl1; [rewrite Hnl in *; discriminate |] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; destruct ty; cbn in Harr; try discriminate;
    inv Hd; try (cbn [access_mode] in *; discriminate);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  destruct (typeof idx) eqn:Hti; cbn in Hint; try discriminate.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ =>
    unfold sem_binary_operation, sem_add, classify_add in Hs;
    try destruct i; try destruct s; cbn in Hs;
    unfold sem_add_ptr_int in Hs;
    destruct v2; cbn [Archi.ptr64] in Hs; try discriminate; inv Hs; assumption end.
Qed.

Local Lemma tmi_assign_field_temp_scalar_disj :
  forall (ge : genv) e le m p tp ts f tf rhs tr le' m' out b o0 (W : block -> Z -> Prop),
    tmi_by_value_b tf = true ->
    (match ts with Tstruct _ _ | Tunion _ _ => True | _ => False end) ->
    le ! p = Some (Vptr b o0) -> (forall o, ~ W b o) ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar p tp) ts) f tf) rhs) tr le' m' out ->
    out = Out_normal /\ le' = le /\ Mem.unchanged_on W m m'.
Proof.
  intros ge e le m p tp ts f tf rhs tr le' m' out b o0 W Hbv Hts Hp Hnw Hex.
  inv Hex; split; [reflexivity | split; [reflexivity |]].
  assert (Hloc : loc = b).
  { match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv end;
      match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; destruct ts; cbn in Hts; try contradiction; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
      match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar p _) _ |- _ => inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end;
      rewrite Hp in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq; reflexivity end. }
  subst loc; match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has end;
    [cbn [Mem.storev] in *; eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (Hnw j Hw)]
    | unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end
    | match goal with Hst : context [store_bitfield] |- _ => inv Hst; eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (Hnw j Hw)] end].
Qed.

(** Generic temp-pointer-disjoint write checker for straight-line audio helpers
    whose only memory writes go through a single local pointer `tp` holding a
    block disjoint from `W`. *)
Fixpoint tmi_ptr_temp_writes_ok (tp : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id tp)
  | Sassign (Efield (Ederef (Etempvar p _) ts) _ tf) _ =>
      Pos.eqb p tp && tmi_by_value_b tf &&
      match ts with Tstruct _ _ | Tunion _ _ => true | _ => false end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      tmi_ptr_temp_writes_ok tp s1 && tmi_ptr_temp_writes_ok tp s2
  | _ => false
  end.

Local Lemma tmi_exec_ptr_temp_writes_ok :
  forall (ge : genv) e le m s t le' m' out tp b o0 (W : block -> Z -> Prop),
    tmi_ptr_temp_writes_ok tp s = true ->
    le ! tp = Some (Vptr b o0) -> (forall o, ~ W b o) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    Mem.unchanged_on W m m' /\ le' ! tp = Some (Vptr b o0).
Proof.
  intros ge e le m s t le' m' out tp b o0 W Hok Hp Hnw Hex.
  revert Hok Hp; induction Hex; intros Hok Hp; cbn [tmi_ptr_temp_writes_ok] in Hok; try discriminate.
  - exact (conj (Mem.unchanged_on_refl _ _) Hp).
  - destruct a1; try discriminate; destruct a1; try discriminate; destruct a1; try discriminate.
    apply andb_true_iff in Hok as [Hpt Hts]; apply andb_true_iff in Hpt as [Heq Hbv]; apply Pos.eqb_eq in Heq; subst i0.
    assert (Hts_p : match t0 with Tstruct _ _ | Tunion _ _ => True | _ => False end) by (destruct t0; cbn in Hts |- *; try discriminate; exact I).
    destruct (tmi_assign_field_temp_scalar_disj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbv Hts_p Hp Hnw ltac:(eapply exec_Sassign; eassumption)) as (_ & _ & Hu).
    exact (conj Hu Hp).
  - apply negb_true_iff in Hok; apply Pos.eqb_neq in Hok.
    split; [apply Mem.unchanged_on_refl | rewrite PTree.gso by (exact (not_eq_sym Hok)); exact Hp].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHex1 H1 Hp) as [Hu1 Hp1]; destruct (IHHex2 H2 Hp1) as [Hu2 Hp2].
    exact (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) Hp2).
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHex H1 Hp).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b0; [exact (IHHex H1 Hp) | exact (IHHex H2 Hp)].
  - exact (conj (Mem.unchanged_on_refl _ _) Hp).
  - exact (conj (Mem.unchanged_on_refl _ _) Hp).
Qed.

(** 1. `audio_external.f_seq_player_fade_to_zero_volume`: writes only `gSequencePlayers`. *)
Lemma tmi_seq_player_fade_to_zero_volume_frame :
  forall (ge : genv) m vargs t m' vres (W : block -> Z -> Prop),
    tmi_audio_globals_disj ge W ->
    eval_funcall function_entry2 ge m (Internal AE.f_seq_player_fade_to_zero_volume) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vargs t m' vres W Hag Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars AE.f_seq_player_fade_to_zero_volume] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body AE.f_seq_player_fade_to_zero_volume] in Hb; rename Hb into Hb0 end.
  inv Hb0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset AE._seqPlayer _) _ _ _ _ |- _ => inv H1 end.
  assert (Hsp : exists bg og, Genv.find_symbol ge AE._gSequencePlayers = Some bg /\ (PTree.set AE._seqPlayer v le1) ! AE._seqPlayer = Some (Vptr bg og)).
  { match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => destruct v as [| | | | | bg og]; try (inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; match goal with He1 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He1 end; match goal with Hl1 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl1; [rewrite PTree.gempty in *; discriminate |] end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end; match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hs; cbn [Archi.ptr64] in Hs; destruct v2; cbn in Hs; discriminate end) end.
    exists bg, og; split; [eapply tmi_eval_ptr_add_evar_arr_blk; [| | | eassumption]; [apply PTree.gempty | reflexivity | reflexivity] | rewrite PTree.gss; reflexivity]. }
  destruct Hsp as (bg & og & Hsy & Hsp).
  assert (Hnw : forall o, ~ W bg o) by (intros o; exact (Hag AE._gSequencePlayers bg ltac:(unfold tmi_audio_write_globals; cbn; tauto) Hsy o)).
  eapply proj1; eapply tmi_exec_ptr_temp_writes_ok; [| exact Hsp | exact Hnw | eassumption]; vm_compute; reflexivity.
Qed.

(** 2. `audio_external.f_fade_channel_volume_scale`: writes only `D_80360928`. *)
Lemma tmi_fade_channel_volume_scale_frame :
  forall (ge : genv) m vargs t m' vres (W : block -> Z -> Prop),
    tmi_audio_globals_disj ge W ->
    eval_funcall function_entry2 ge m (Internal AE.f_fade_channel_volume_scale) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vargs t m' vres W Hag Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars AE.f_fade_channel_volume_scale] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body AE.f_fade_channel_volume_scale] in Hb; rename Hb into Hb0 end.
  inv Hb0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset AE._t'1 _) _ _ _ _ |- _ => inv H1 end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; apply Mem.unchanged_on_refl end].
  match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset AE._temp _) _) _ _ _ _ |- _ =>
    inv Hbr; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
  match goal with Hst : exec_stmt _ _ _ _ _ (Sset AE._temp _) _ _ _ _ |- _ => inv Hst end.
  assert (Htm : exists bd od, Genv.find_symbol ge AE._D_80360928 = Some bd /\ (PTree.set AE._temp v0 (PTree.set AE._t'1 v le1)) ! AE._temp = Some (Vptr bd od)).
  { match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hed : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ => inv Hed end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ => inv Hl end.
    match goal with loc_v : block, Hs : sem_binary_operation _ Oadd (Vptr ?bl _) _ ?vv _ _ = Some _ |- _ =>
      assert (Hsy : Genv.find_symbol ge AE._D_80360928 = Some bl) by (eapply tmi_eval_ptr_add_evar_arr_blk; [| | | eassumption]; [apply PTree.gempty | reflexivity | reflexivity]);
      cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hs; cbn [Archi.ptr64] in Hs; destruct vv; cbn in Hs; try discriminate; inv Hs; eexists; eexists; exact (conj Hsy (PTree.gss _ _ _)) end. }
  destruct Htm as (bd & od & Hsy & Htm).
  assert (Hnw : forall o, ~ W bd o) by (intros o; exact (Hag AE._D_80360928 bd ltac:(unfold tmi_audio_write_globals; cbn; tauto) Hsy o)).
  eapply proj1; eapply tmi_exec_ptr_temp_writes_ok; [| exact Htm | exact Hnw | eassumption]; vm_compute; reflexivity.
Qed.

(** 3. `audio_external.f_func_803210D4` and `sound_init.f_fadeout_music`: via `tmi_eval_funcall_writes_ok_ple`! *)
Lemma tmi_audio_writes_checks :
  tmi_stmt_writes_ok [AE._sHasStartedFadeOut] [] [] [AE._seq_player_fade_to_zero_volume; AE._fade_channel_volume_scale] (fn_body AE.f_func_803210D4) = true /\
  tmi_stmt_writes_ok [SI._sCurrentMusic; SI._sCurrentShellMusic; SI._sCurrentCapMusic] [] [] [SI._func_803210D4] (fn_body SI.f_fadeout_music) = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma tmi_fadeout_music_frame :
  forall (lp : Clight.program) m vargs t m' vres (W : block -> Z -> Prop),
    linkorder AE.prog lp -> linkorder SI.prog lp ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_audio_globals_disj (globalenv lp) W ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_fadeout_music) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros lp m vargs t m' vres W HloAE HloSI Hval Hag Hfc.
  destruct tmi_audio_writes_checks as [Hf1 Hf2].
  assert (Hfunc : forall m0 va0 t0 m1 vr0,
            (forall b o, W b o -> Mem.valid_block m0 b) ->
            eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_func_803210D4) va0 t0 m1 vr0 ->
            Mem.unchanged_on W m0 m1).
  { intros m0 va0 t0 m1 vr0 Hval0 Hc0.
    eapply tmi_eval_funcall_writes_ok_ple; [exact Hc0 | exact Hf1 | vm_compute; reflexivity | exact Hval0 | | intros _ _ _ _ _ [] |].
    - intros id b [<- | []] Hs o; exact (Hag AE._sHasStartedFadeOut b ltac:(unfold tmi_audio_write_globals; cbn; tauto) Hs o).
    - intros fid b fd va t1 m2 m3 vr Hi Hs Hfp _ Hc1; cbn in Hi; destruct Hi as [<- | [<- | []]].
      + pose proof (tmi_linkorder_fun AE.prog lp AE._seq_player_fade_to_zero_volume AE.f_seq_player_fade_to_zero_volume HloAE ltac:(vm_compute; reflexivity) b Hs) as Hfd.
        rewrite Hfd in Hfp; inv Hfp; exact (tmi_seq_player_fade_to_zero_volume_frame _ _ _ _ _ _ W Hag Hc1).
      + pose proof (tmi_linkorder_fun AE.prog lp AE._fade_channel_volume_scale AE.f_fade_channel_volume_scale HloAE ltac:(vm_compute; reflexivity) b Hs) as Hfd.
        rewrite Hfd in Hfp; inv Hfp; exact (tmi_fade_channel_volume_scale_frame _ _ _ _ _ _ W Hag Hc1). }
  eapply tmi_eval_funcall_writes_ok_ple; [exact Hfc | exact Hf2 | vm_compute; reflexivity | exact Hval | | intros _ _ _ _ _ [] |].
  - intros id b Hi Hs o; apply Hag with id; [cbn in Hi; unfold tmi_audio_write_globals; cbn; tauto | exact Hs].
  - intros fid b fd va t1 m2 m3 vr [<- | []] Hs Hfp Hval0 Hc1.
    pose proof (tmi_linkorder_fun AE.prog lp AE._func_803210D4 AE.f_func_803210D4 HloAE ltac:(vm_compute; reflexivity) b Hs) as Hfd.
    rewrite Hfd in Hfp; inv Hfp; exact (Hfunc _ _ _ _ _ Hval0 Hc1).
Qed.

(** 4. `level_update.f_level_trigger_warp(m, 18)`: writes `m->invincTimer@38` (2B),
    4 globals in `tmi_geo_write_globals`, plus `play_transition`, `play_sound`,
    and `fadeout_music` (all discharged!). *)
Local Lemma tmi_ltw18_assign_ms_invinc :
  forall (ge : genv) e le m bm ms_co tr le' m' out (W : block -> Z -> Prop),
    (genv_cenv ge) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv ge) M._invincTimer (co_members ms_co) = Errors.OK (38, Full) ->
    (forall j, 38 <= j < 40 -> ~ W bm j) -> le ! LU._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar LU._m (tptr (Tstruct LU._MarioState noattr))) (Tstruct LU._MarioState noattr)) LU._invincTimer tshort)
               (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)) tr le' m' out ->
    out = Out_normal /\ le' = le /\ Mem.unchanged_on W m m'.
Proof.
  intros ge e le m bm ms_co tr le' m' out W Hms Hmsu Hf_inv Hdisj Hm Hex.
  inv Hex; split; [reflexivity | split; [reflexivity |]].
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hlv; [| cbn [typeof] in *; match goal with Ht : Tstruct _ _ = Tunion _ _ |- _ => inv Ht end] end.
  cbn [typeof] in *; match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => inv Ht end.
  match goal with Hc : _ ! LU._MarioState = Some _ |- _ =>
    change LU._MarioState with M._MarioState in Hc; rewrite Hms in Hc; inv Hc end.
  match goal with Hfd : field_offset _ LU._invincTimer _ = Errors.OK _ |- _ =>
    change LU._invincTimer with M._invincTimer in Hfd; rewrite Hf_inv in Hfd; inv Hfd end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hd : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._m _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  rewrite Hm in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rewrite Ptrofs.add_zero_l in Has; cbn [typeof] in Has; inv Has; [| cbn [tshort access_mode] in *; discriminate] end.
  cbn [tshort access_mode Mem.storev] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  change (Ptrofs.unsigned (Ptrofs.repr 38)) with 38 in *.
  eapply Mem.store_unchanged_on; [eassumption | intros j Hj Hw; exact (Hdisj j ltac:(change (size_chunk Mint16signed) with 2 in Hj; lia) Hw)].
Qed.

Local Lemma tmi_ltw18_assign_gvar_disj :
  forall (ge : genv) e le m id ty rhs tr le' m' out (W : block -> Z -> Prop),
    e ! id = None -> tmi_by_value_b ty = true ->
    (forall b, Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    exec_stmt function_entry2 ge e le m (Sassign (Evar id ty) rhs) tr le' m' out ->
    out = Out_normal /\ le' = le /\ Mem.unchanged_on W m m'.
Proof.
  intros ge e le m id ty rhs tr le' m' out W Hnl Hbv Hdisj Hex.
  inv Hex; split; [reflexivity | split; [reflexivity |]].
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite Hnl in *; discriminate |] end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has end;
    [cbn [Mem.storev] in *; eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (Hdisj _ ltac:(eassumption) j Hw)]
    | unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end].
Qed.

Local Lemma tmi_resolve_eq : forall q (lp : Clight.program) fid fid' fn b fv,
  linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) ->
  fid' = fid ->
  Genv.find_symbol (globalenv lp) fid' = Some b ->
  Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fv ->
  fv = Internal fn.
Proof.
  intros q lp fid fid' fn b fv Hlo Hdm -> Hs Hfp.
  pose proof (tmi_linkorder_fun q lp fid fn Hlo Hdm b Hs) as Hfd.
  rewrite Hfd in Hfp; inv Hfp; reflexivity.
Qed.

Local Ltac tmi_call_resolve q lp fid fn Hlo :=
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ (Evar _ _) _) _ _ _ _ |- _ => inv Hc end;
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
  match goal with Hfp : Genv.find_funct _ (Vptr ?bl Ptrofs.zero) = Some ?fv, Hs : Genv.find_symbol _ ?id0 = Some ?bl |- _ =>
    let Heq := fresh "Heq" in
    assert (Heq : fv = Internal fn) by (eapply (tmi_resolve_eq q lp fid id0 fn bl fv Hlo); [vm_compute; reflexivity | reflexivity | exact Hs | exact Hfp]);
    subst fv end.

Lemma tmi_level_trigger_warp_18_frame :
  forall (lp : Clight.program) m bm t m' vres ms_co (W : block -> Z -> Prop),
    linkorder AR.prog lp -> linkorder AE.prog lp -> linkorder SI.prog lp ->
    (genv_cenv (globalenv lp)) ! M._MarioState = Some ms_co -> co_su ms_co = Struct ->
    field_offset (genv_cenv (globalenv lp)) M._invincTimer (co_members ms_co) = Errors.OK (38, Full) ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj (globalenv lp) W ->
    tmi_audio_globals_disj (globalenv lp) W ->
    (forall j, 38 <= j < 40 -> ~ W bm j) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal LU.f_level_trigger_warp) [Vptr bm Ptrofs.zero; Vint (Int.repr 18)] t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros lp m bm t m' vres ms_co W HloAR HloAE HloSI Hms Hmsu Hf_inv Hval Hgd Hag Hinv_d Hfc.
  set (ge := globalenv lp) in *.
  assert (Hga : forall id, In id [LU._sDelayedWarpArg; LU._sDelayedWarpOp; LU._sDelayedWarpTimer; LU._sSourceWarpNodeId] ->
                  forall b, Genv.find_symbol ge id = Some b -> forall o, ~ W b o)
    by (intros id Hi b Hs o; apply Hgd with id; [cbn in Hi; unfold tmi_geo_write_globals; cbn; tauto | exact Hs]).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars LU.f_level_trigger_warp] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params LU.f_level_trigger_warp bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body LU.f_level_trigger_warp] in Hb; rename Hb into Hb0 end.
  inv Hb0; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H0 : exec_stmt _ _ _ _ _ (Sset LU._val04 _) _ _ _ _ |- _ => inv H0 end.
  assert (Hmain : forall le_s m_s t_s le_e m_e o_s,
            le_s ! LU._m = Some (Vptr bm Ptrofs.zero) -> le_s ! LU._warpOp = Some (Vint (Int.repr 18)) ->
            (forall b0 o0, W b0 o0 -> Mem.valid_block m_s b0) ->
            exec_stmt function_entry2 ge empty_env le_s m_s
              (match fn_body LU.f_level_trigger_warp with Ssequence _ (Ssequence b1 _) => b1 | _ => Sskip end)
              t_s le_e m_e o_s ->
            o_s = Out_normal /\ Mem.unchanged_on W m_s m_e).
  { intros le_s m_s t_s le_e m_e o_s Hms_k Hwo_k Hval_s Hbr.
    cbn [fn_body LU.f_level_trigger_warp] in Hbr.
    inv Hbr; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'7 _) _ _ _ _ |- _ => inv Hs; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'7 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj eq_refl (Mem.unchanged_on_refl _ _)) end].
    match goal with Hx : exec_stmt _ _ _ ?l_cur _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => rename Hx into Hr0; set (le1 := l_cur) in * end.
    assert (Hm1 : le1 ! LU._m = Some (Vptr bm Ptrofs.zero)) by (unfold le1; rewrite PTree.gso by discriminate; exact Hms_k).
    assert (Hwo1 : le1 ! LU._warpOp = Some (Vint (Int.repr 18))) by (unfold le1; rewrite PTree.gso by discriminate; exact Hwo_k).
    inv Hr0; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end].
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_ms_invinc in Ha; [destruct Ha as (_ & -> & Hu1) | exact Hms | exact Hmsu | exact Hf_inv | exact Hinv_d | exact Hm1] end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sDelayedWarpArg _) _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_gvar_disj in Ha; [destruct Ha as (_ & -> & Hu2) | apply PTree.gempty | reflexivity | exact (Hga LU._sDelayedWarpArg ltac:(cbn; tauto))] end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sDelayedWarpOp _) _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_gvar_disj in Ha; [destruct Ha as (_ & -> & Hu3) | apply PTree.gempty | reflexivity | exact (Hga LU._sDelayedWarpOp ltac:(cbn; tauto))] end.
    assert (Hu13 : Mem.unchanged_on W m1 _) by (eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]]).
    assert (Hval3 : forall b0 o0, W b0 o0 -> Mem.valid_block _ b0) by (intros b0 o0 Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu13 (Hval_s b0 o0 Hw))).
    assert (Hsw_k : forall m_a le_a t_a le_b m_b o_a, le_a ! LU._warpOp = Some (Vint (Int.repr 18)) ->
              (forall b0 o0, W b0 o0 -> Mem.valid_block m_a b0) ->
              exec_stmt function_entry2 ge empty_env le_a m_a
                (match fn_body LU.f_level_trigger_warp with Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sw _)))) _)) _) => sw | _ => Sskip end)
                t_a le_b m_b o_a -> o_a = Out_normal /\ Mem.unchanged_on W m_a m_b).
    { intros m_a le_a t_a le_b m_b o_a Hwa Hva Hsw; cbn [fn_body LU.f_level_trigger_warp] in Hsw; inv Hsw.
      match goal with He : eval_expr _ _ _ _ (Etempvar LU._warpOp _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      rewrite Hwa in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
      match goal with Hst : sem_switch_arg _ _ = Some _ |- _ => cbn [typeof sem_switch_arg] in Hst; inv Hst end.
      change (Int.unsigned (Int.repr 18)) with 18 in *; cbn [select_switch select_switch_case zeq seq_of_labeled_statement] in *.
      assert (Hc1_k : forall m_0 le_0 t_0 le_1 m_1 o_0,
                exec_stmt function_entry2 ge empty_env le_0 m_0
                  (Ssequence (Sset LU._t'25 (Efield (Ederef (Etempvar LU._m (tptr (Tstruct LU._MarioState noattr))) (Tstruct LU._MarioState noattr)) LU._numLives tschar))
                    (Sifthenelse (Ebinop Oeq (Etempvar LU._t'25 tschar) (Econst_int (Int.repr 0) tint) tint)
                      (Sassign (Evar LU._sDelayedWarpOp tshort) (Econst_int (Int.repr 20) tint)) Sskip)) t_0 le_1 m_1 o_0 ->
                o_0 = Out_normal /\ Mem.unchanged_on W m_0 m_1).
      { intros m_0 le_0 t_0 le_1 m_1 o_0 Hc1; inv Hc1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end].
        match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
        match goal with H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H end; destruct b;
          [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_gvar_disj in Ha; [destruct Ha as (Ho & _ & Hu); exact (conj Ho Hu) | apply PTree.gempty | reflexivity | exact (Hga LU._sDelayedWarpOp ltac:(cbn; tauto))] end
          | match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H; exact (conj eq_refl (Mem.unchanged_on_refl _ _)) end]. }
      assert (Hc18 : forall t_0 le_0 m_0 o_0,
                exec_stmt function_entry2 ge empty_env le_a m_a
                  (match select_switch 18 (match fn_body LU.f_level_trigger_warp with Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Sswitch _ ls) _)))) _)) _) => ls | _ => LSnil end) with LScons _ s _ => s | LSnil => Sskip end)
                  t_0 le_0 m_0 o_0 -> o_0 = Out_break /\ Mem.unchanged_on W m_a m_0).
      { intros t_0 le_0 m_0 o_0 Hs18; cbn [fn_body LU.f_level_trigger_warp select_switch select_switch_case zeq] in Hs18.
        inv Hs18; [| match goal with Hy : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'25 _) _) _ _ _ _ |- _ => destruct (Hc1_k _ _ _ _ _ _ Hy) as [Ho _]; congruence end].
        match goal with Hy : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'25 _) _) _ _ _ _ |- _ => destruct (Hc1_k _ _ _ _ _ _ Hy) as [_ Hu_c1] end.
        match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sDelayedWarpTimer _) _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_gvar_disj in Ha; [destruct Ha as (_ & _ & Hu_c2) | apply PTree.gempty | reflexivity | exact (Hga LU._sDelayedWarpTimer ltac:(cbn; tauto))] end.
        match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
        match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sSourceWarpNodeId _) _) _ _ _ _ |- _ => eapply tmi_ltw18_assign_gvar_disj in Ha; [destruct Ha as (_ & _ & Hu_c3) | apply PTree.gempty | reflexivity | exact (Hga LU._sSourceWarpNodeId ltac:(cbn; tauto))] end.
        assert (Hval_pt : forall b0 o0, W b0 o0 -> Mem.valid_block _ b0) by (intros b0 o0 Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_c3 (Mem.valid_block_unchanged_on _ _ _ _ Hu_c2 (Mem.valid_block_unchanged_on _ _ _ _ Hu_c1 (Hva b0 o0 Hw))))).
        match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar LU._play_transition _) _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
        tmi_call_resolve AR.prog lp AR._play_transition AR.f_play_transition HloAR.
        match goal with Hfc0 : eval_funcall _ _ _ (Internal AR.f_play_transition) _ _ _ _ |- _ => pose proof (tmi_play_transition_frame lp _ _ _ _ _ W HloAR Hval_pt Hgd Hfc0) as Hu_c4 end.
        assert (Hval_ps : forall b0 o0, W b0 o0 -> Mem.valid_block _ b0) by (intros b0 o0 Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_c4 (Hval_pt b0 o0 Hw))).
        match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar LU._play_sound _) _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
        tmi_call_resolve AE.prog lp AE._play_sound AE.f_play_sound HloAE.
        match goal with Hfc0 : eval_funcall _ _ _ (Internal AE.f_play_sound) _ _ _ _ |- _ => pose proof (tmi_play_sound_frame ge _ _ _ _ _ W Hval_ps Hgd Hfc0) as Hu_c5 end.
        match goal with Hbrk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbrk end.
        split; [reflexivity | eapply Mem.unchanged_on_trans; [exact Hu_c1 | eapply Mem.unchanged_on_trans; [exact Hu_c2 | eapply Mem.unchanged_on_trans; [exact Hu_c3 | eapply Mem.unchanged_on_trans; [exact Hu_c4 | exact Hu_c5]]]]]. }
      cbn [fn_body LU.f_level_trigger_warp select_switch select_switch_case zeq] in Hc18.
      match goal with Hs : exec_stmt _ _ _ _ _ _ t_a le_b m_b _ |- _ =>
        inv Hs; [match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'25 _) _) _) _ _ _ _ |- _ => destruct (Hc18 _ _ _ _ H0) as [Ho _]; congruence end
                | match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'25 _) _) _) _ _ _ _ |- _ => destruct (Hc18 _ _ _ _ H0) as [-> Hu]; exact (conj eq_refl Hu) end] end. }
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => destruct (Hsw_k _ _ _ _ _ _ Hwo1 Hval3 Hsw) as [Ho _]; congruence end] end.
    match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => destruct (Hsw_k _ _ _ _ _ _ Hwo1 Hval3 Hsw) as [_ Hu4] end.
    assert (Hu14 : Mem.unchanged_on W m1 _) by (eapply Mem.unchanged_on_trans; [exact Hu13 | exact Hu4]).
    assert (Hval_f : forall b0 o0, W b0 o0 -> Mem.valid_block _ b0) by (intros b0 o0 Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu14 (Hval_s b0 o0 Hw))).
    match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Etempvar LU._val04 _) _ _) _) _ _ _ _ |- _ =>
      inv Hx; [match goal with Hp : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._val04 _) _ _) _ _ _ _ |- _ => inv Hp; destruct b; [match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hb1; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end] end
              | match goal with Hp : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._val04 _) _ _) _ _ _ _ |- _ => inv Hp; destruct b; [match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hb1; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end;
    match goal with Hif_f : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'5 _) _ _) _ _ _ _ |- _ => inv Hif_f end;
    (destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj eq_refl Hu14) end]);
    match goal with Hfo : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'8 _) _) _ _ _ _ |- _ => inv Hfo; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'8 _) _ _ _ _ |- _ => inv Hs end;
    tmi_call_resolve SI.prog lp SI._fadeout_music SI.f_fadeout_music HloSI;
    match goal with Hfc0 : eval_funcall _ _ _ (Internal SI.f_fadeout_music) _ _ _ _ |- _ =>
      exact (conj eq_refl (Mem.unchanged_on_trans _ _ _ _ Hu14 (tmi_fadeout_music_frame lp _ _ _ _ _ W HloAE HloSI Hval_f Hag Hfc0))) end. }
  assert (Hm_0 : (PTree.set LU._val04 v (PTree.set LU._warpOp (Vint (Int.repr 18)) (PTree.set LU._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps LU.f_level_trigger_warp))))) ! LU._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  assert (Hw_0 : (PTree.set LU._val04 v (PTree.set LU._warpOp (Vint (Int.repr 18)) (PTree.set LU._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps LU.f_level_trigger_warp))))) ! LU._warpOp = Some (Vint (Int.repr 18)))
    by (rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  match goal with Hsq : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'7 _) _) _ _ _ _ |- _ => destruct (Hmain _ _ _ _ _ _ Hm_0 Hw_0 Hval Hm) as [Ho _]; congruence end] end.
  match goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'7 _) _) _ _ _ _ |- _ => destruct (Hmain _ _ _ _ _ _ Hm_0 Hw_0 Hval Hm) as [_ Hu] end.
  match goal with Hret : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ _ |- _ => inv Hret; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; exact Hu end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
Qed.
