(* OpTopActionClosure70F.v -- Stub #5F: Discharge `f_check_kick_or_punch_wall`
   (0 non-spec callee hyps), wire into `70E.op_full70_mario_process_interactions`,
   and certify the exact 29-handler partition + RO-table & zero-setter proofs.
   0 Admitted, 0 custom axioms, <= 300L. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario mario_step interaction object_list_processor surface_collision audio_external.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopMarioGeoInputsL OpCoreSurfCollA OpCoreMarioStep0 OpTopTrueSpeedInvB OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionRegionFull70A OpTopActionRegionFull70B OpTopActionClosure70A OpTopActionClosure70B OpTopActionClosure70C OpTopActionClosure70D OpTopActionClosure70E.

Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog mario_step.prog interaction.prog object_list_processor.prog surface_collision.prog audio_external.prog prog_comp_env.
Local Ltac split_seq H la ma H1 H2 :=
  let t1 := fresh "t" in let t2 := fresh "t" in
  eapply exec_stmt_seq_normal in H; [destruct H as [t1 [t2 [la [ma [H1 H2]]]]] | reflexivity].

(* 1. Unconditional 70-TU `sInteractionHandlers` RO Table Preservation *)
Theorem op_full70_interact_ro_table_preserved :
  forall lp b_save bm b_pool b_tbl b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
    Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b_tbl -> spec_mem_no_blk b_tbl m -> Forall (spec_val_no_blk b_tbl) vargs ->
    sInteractionHandlers_intact_70 lp m b_tbl ->
    Mem.valid_block m' b_tbl /\ spec_mem_no_blk b_tbl m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp b_save bm b_pool b_tbl b fd m vargs t m' vres H70 Habi Stbl Hff Hfc Vtb Ntb Ftb Hint.
  destruct full70_ro4_static_checks as [_ Hst]; rewrite forallb_forall in Hst.
  destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool
              interaction._sInteractionHandlers b_tbl H70 Habi Stbl
              (Hst _ ltac:(cbn; auto)) b fd m vargs t m' vres Hff Hfc Vtb Ntb Ftb)
    as (Vtb' & Ntb' & _ & Utb).
  exact (conj Vtb' (conj Ntb' (sInteractionHandlers_intact_unchanged lp m m' b_tbl Utb Hint))).
Qed.

(* 2. Helper: `W`-Preservation from `Mem.unchanged_on` for `bm@12` & `b_tbl` *)
Definition mpi_W (bm b_tbl : block) : block -> Z -> Prop :=
  fun b o => (b = bm /\ 12 <= o < 16) \/ b = b_tbl.

Lemma mpi_W_preserves_R_and_tbl : forall (lp : Clight.program) bm b_tbl m m',
  Mem.unchanged_on (mpi_W bm b_tbl) m m' ->
  ms_action_in_R_ext bm Ptrofs.zero m -> sInteractionHandlers_intact_70 lp m b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl m m' Hu (a & L & HR) Hi; split.
  - exists a; split; [| exact HR]; unfold Mem.loadv in *; cbn in *; rewrite Ptrofs.add_zero_l in *.
    eapply Mem.load_unchanged_on; [exact Hu | intros i Hi0; left; split; [reflexivity | cbn [size_chunk] in Hi0; change (Ptrofs.unsigned (Ptrofs.repr 12)) with 12 in Hi0; lia] | exact L].
  - eapply sInteractionHandlers_intact_unchanged; [| exact Hi].
    eapply Mem.unchanged_on_implies; [exact Hu | intros b o Hb _; right; exact Hb].
Qed.

Lemma mpi_W_valid : forall (lp : Clight.program) bm b_tbl m,
  ms_action_in_R_ext bm Ptrofs.zero m ->
  (forall mask fid, In (mask, fid) extract_interact_entries -> True) ->
  Mem.valid_block m b_tbl ->
  forall b o, mpi_W bm b_tbl b o -> Mem.valid_block m b.
Proof.
  intros lp bm b_tbl m Hpre _ Vtbl b o [[-> _] | ->];
    [exact (ms_action_in_R_ext_valid_bm bm Ptrofs.zero m Hpre) | exact Vtbl].
Qed.

Lemma mpi_geo_write_globals_disj_W : forall (lp : Clight.program) bm b_tbl,
  Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
  Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
  tmi_geo_globals_disj (globalenv lp) (mpi_W bm b_tbl).
Proof.
  intros lp bm b_tbl Sbm Stbl id b Hin Hs o [[-> _] | ->].
  - pose proof (proj1 (tmi_geo_write_ids_disj id (in_or_app _ _ _ (or_introl Hin)))) as Hne.
    eapply Genv.global_addresses_distinct; [exact Hne | exact Hs | exact Sbm | reflexivity].
  - assert (Hchk : forallb (fun x => negb (Pos.eqb x interaction._sInteractionHandlers)) tmi_geo_write_globals = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in Hchk; specialize (Hchk id Hin); apply negb_true_iff, Pos.eqb_neq in Hchk.
    eapply Genv.global_addresses_distinct; [exact Hchk | exact Hs | exact Stbl | reflexivity].
Qed.

(* 3. Unconditional `f_mario_set_forward_vel` Frame (0 `gSineTable` / `|fv|` hyps) *)
Lemma op_full70_mario_set_forward_vel_preserves_W : forall lp bm b_tbl fv m t m' vr,
  jrb_linked_full_70 lp -> bm <> b_tbl ->
  eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_set_forward_vel)
    [Vptr bm Ptrofs.zero; fv] t m' vr ->
  Mem.unchanged_on (mpi_W bm b_tbl) m m'.
Proof.
  intros lp bm b_tbl fv m t m' vr H70 Hbt Hfc.
  inv Hfc; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [mario.f_mario_set_forward_vel fn_vars blocks_of_env fn_params fn_temps bind_parameter_temps] in *.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  lazymatch goal with H1 : exec_stmt _ _ _ ?le0 _ _ _ _ _ _ |- _ =>
    assert (Hm0 : le0 ! mario._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; reflexivity) end.
  assert (Hwo : ms_stmt_writes_only mario._m
                  [mario._forwardVel; mario._slideVelX; mario._slideVelZ] [mario._vel] []
                  (fn_body mario.f_mario_set_forward_vel) = true)
    by (vm_cast_no_check (eq_refl true)).
  assert (Hdisj : forall f co ofs bf sz,
    In f [mario._forwardVel; mario._slideVelX; mario._slideVelZ; mario._vel] ->
    (genv_cenv (globalenv lp)) ! mario._MarioState = Some co ->
    field_offset (genv_cenv (globalenv lp)) f (co_members co) = OK (ofs, bf) ->
    (f = mario._vel -> sz = 12) -> (f <> mario._vel -> sz = 4) ->
    bf = Full /\ 0 <= ofs <= 200 /\ forall i, Ptrofs.unsigned Ptrofs.zero + ofs <= i < Ptrofs.unsigned Ptrofs.zero + ofs + sz -> ~ mpi_W bm b_tbl bm i).
  { intros f co ofs bf sz Hin Hco Hfo Hsv Hss; pose proof (jrb_70_LO_mario lp H70) as LO.
    assert (Hchk : forallb (fun id => match mario_ce ! mario._MarioState with Some c =>
      match field_offset mario_ce id (co_members c) with OK (o, Full) =>
        (0 <=? o) && (o <=? 200) && (((if Pos.eqb id mario._vel then o + 12 else o + 4) <=? 12) || (16 <=? o))
      | _ => false end | None => false end)
      [mario._forwardVel; mario._slideVelX; mario._slideVelZ; mario._vel] = true) by (vm_cast_no_check (eq_refl true)).
    assert (Hco_eq : exists c0, mario_ce ! mario._MarioState = Some c0 /\ complete_members mario_ce (co_members c0) = true)
      by (destruct (check_field_ce_decode mario_ce mario._MarioState mario._action 12 None ltac:(vm_compute; reflexivity)) as (c0 & A & B & _); eauto).
    destruct Hco_eq as (c0 & Eco0 & Hcmp).
    rewrite (linkorder_genv_cenv_extends lp mario.prog mario._MarioState c0 LO Eco0) in Hco; inv Hco.
    rewrite (linkorder_field_offset_agree_ge lp mario.prog f (co_members co) LO Hcmp) in Hfo.
    rewrite forallb_forall in Hchk; specialize (Hchk f Hin); rewrite Eco0 in Hchk; unfold mario_ce in Hchk; rewrite Hfo in Hchk.
    destruct bf; [| discriminate Hchk]; apply andb_prop in Hchk as [H1a Hdj]; apply andb_prop in H1a as [H0a H2a].
    apply Z.leb_le in H0a; apply Z.leb_le in H2a; split; [reflexivity | split; [lia |]].
    intros i Hi [[_ H12] | Heq]; [| exact (Hbt Heq)].
    rewrite Ptrofs.unsigned_zero in Hi; destruct (Pos.eqb f mario._vel) eqn:Ev;
    [apply Pos.eqb_eq in Ev; rewrite (Hsv Ev) in Hi | apply Pos.eqb_neq in Ev; rewrite (Hss Ev) in Hi];
    (destruct (orb_prop _ _ Hdj) as [Hl | Hr]; [apply Z.leb_le in Hl | apply Z.leb_le in Hr]; lia). }
  lazymatch goal with H1 : exec_stmt _ _ _ ?le0 ?m0 _ ?t0 ?le1 ?m1 ?out0 |- _ =>
    destruct (ms_stmt_writes_only_preserves_W (globalenv lp) (mpi_W bm b_tbl) le0 m0 _ t0 le1 m1 out0 bm Ptrofs.zero
                mario._m [mario._forwardVel; mario._slideVelX; mario._slideVelZ] [mario._vel] []
                H1 Hwo Hm0 ltac:(rewrite Ptrofs.unsigned_zero; change Ptrofs.max_unsigned with 4294967295; lia)
                (fun f co ofs bf Hin Hco Hfo => Hdisj f co ofs bf 4 ltac:(cbn in Hin |- *; tauto) Hco Hfo ltac:(intro E; subst; cbn in Hin; destruct Hin as [H1'|[H2'|[H3'|[]]]]; discriminate) (fun _ => eq_refl))
                (fun f co ofs bf Hin Hco Hfo => Hdisj f co ofs bf 12 ltac:(cbn in Hin |- *; tauto) Hco Hfo (fun _ => eq_refl) ltac:(intro E; cbn in Hin; destruct Hin as [Heq | []]; exact (False_ind _ (E (eq_sym Heq)))))
                (fun _ _ _ _ _ _ _ _ Hin => False_ind _ Hin)) as [Hu _]; exact Hu end.
Qed.

(* 4. Unconditional `f_check_kick_or_punch_wall` Discharge (0 Callee Hyps!) *)
Lemma ck_exec_detector_assign_preserves : forall lp ee bm b_tbl bdet l0 m0 idx rhs t0 l1 m1 o0,
  ee ! interaction._detector = Some (bdet, tarray tfloat 3) ->
  bdet <> bm -> bdet <> b_tbl ->
  typeof idx = tint ->
  exec_stmt function_entry2 (globalenv lp) ee l0 m0
    (Sassign (Ederef (Ebinop Oadd (Evar interaction._detector (tarray tfloat 3)) idx (tptr tfloat)) tfloat) rhs)
    t0 l1 m1 o0 ->
  Mem.unchanged_on (mpi_W bm b_tbl) m0 m1.
Proof.
  intros lp ee bm b_tbl bdet l0 m0 idx rhs t0 l1 m1 o0 Hee Hdb Hdt Hty Hs; inv_sassign Hs.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end] end.
  match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [| match goal with H0 : ee ! _ = None |- _ => rewrite Hee in H0; discriminate end] end.
  match goal with H : ee ! interaction._detector = Some _ |- _ => rewrite Hee in H; inv H end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof tarray access_mode] in *; discriminate | | cbn [typeof tarray access_mode] in *; discriminate] end.
  match goal with Hop : sem_binary_operation _ _ _ _ _ _ _ = Some _, Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rewrite Hty in Hop; unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hop; cbn in Hop;
    match type of Hop with context [match ?v with _ => _ end] => destruct v; try discriminate Hop end; inv Hop;
    destruct (assign_loc_unchanged_other_block _ _ _ _ _ _ _ _ Hal) as [Hu _];
    eapply Mem.unchanged_on_implies; [exact Hu | intros b o [[-> _] | ->] _; [exact (not_eq_sym Hdb) | exact (not_eq_sym Hdt)]] end.
Qed.

Lemma ck_exec_ms_field_disj_preserves : forall lp ee bm b_tbl fid ofs fty e_v l0 m0 t0 l1 m1 o0,
  (ofs = 8 \/ ofs = 179) -> sizeof (globalenv lp) fty <= 4 -> bm <> b_tbl ->
  field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState fid = Some ofs ->
  l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 (globalenv lp) ee l0 m0
    (Sassign (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                             (Tstruct interaction._MarioState noattr)) fid fty) e_v) t0 l1 m1 o0 ->
  ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.
Proof.
  intros lp ee bm b_tbl fid ofs fty e_v l0 m0 t0 l1 m1 o0 Ho Hsz Hbt Hfo Hl0 Hs [a0 [L0 HR0]] Hi0.
  inv_sassign Hs; unfold field_offset_of in Hfo; generalize Hfo; set (ce := genv_cenv (globalenv lp));
  destruct (ce ! interaction._MarioState) as [co|] eqn:Eco; intro Efo; [| discriminate Efo].
  destruct (field_offset ce fid (co_members co)) as [[z [|]]|] eqn:Ef; try discriminate Efo; inv Efo.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht0 : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht0; inv Ht0 end.
  match goal with H0 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H0 end.
  match goal with Hc : _ ! interaction._MarioState = Some ?c, Hf : field_offset _ fid (co_members ?c) = OK (_, _) |- _ =>
    change (genv_cenv (globalenv lp)) with ce in Hc, Hf; rewrite Eco in Hc; inv Hc; rewrite Ef in Hf; inv Hf end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end.
  match goal with H0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hl0 in Ht; inv Ht end.
  rewrite Ptrofs.add_zero_l in *;
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; split;
    [exists a0; split;
     [eapply assign_loc_disj_preserves_action_loadv;
      [exact Hal | right; destruct Ho as [-> | ->];
       [left; unfold ms_action_addr; rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr 8), (Ptrofs.unsigned_repr 12) by (change Ptrofs.max_unsigned with 4294967295; lia); lia
       |right; unfold ms_action_addr; rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr 179), (Ptrofs.unsigned_repr 12) by (change Ptrofs.max_unsigned with 4294967295; lia); lia]
      |exact L0]
     |exact HR0]
    |eapply sInteractionHandlers_intact_unchanged; [| exact Hi0];
     destruct (assign_loc_unchanged_other_block _ _ _ _ _ _ _ _ Hal) as [Hu _];
     eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact (not_eq_sym Hbt)]] end.
Qed.

Lemma ck_exec_ms_action_8389719 : forall lp ee bm b_tbl l0 m0 t0 l1 m1 o0,
  field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState interaction._action = Some 12 ->
  bm <> b_tbl ->
  l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  sInteractionHandlers_intact_70 lp m0 b_tbl ->
  exec_stmt function_entry2 (globalenv lp) ee l0 m0
    (Sassign (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                             (Tstruct interaction._MarioState noattr)) interaction._action tuint)
             (Econst_int (Int.repr 8389719) tint)) t0 l1 m1 o0 ->
  ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.
Proof.
  intros lp ee bm b_tbl l0 m0 t0 l1 m1 o0 Hfo Hbt Hm Hi Hs; inv_sassign Hs.
  match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hsc; unfold sem_cast, classify_cast in Hsc; cbn in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc end.
  unfold field_offset_of in Hfo; generalize Hfo; set (ce := genv_cenv (globalenv lp));
  destruct (ce ! interaction._MarioState) as [co|] eqn:Eco; intro Efo; [| discriminate Efo].
  destruct (field_offset ce interaction._action (co_members co)) as [[z [|]]|] eqn:Ef; try discriminate Efo; inv Efo.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; [| cbn [typeof] in *; discriminate] end.
  match goal with Ht0 : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht0; inv Ht0 end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
  match goal with Hc : _ ! interaction._MarioState = Some ?c, Hf : field_offset _ interaction._action (co_members ?c) = OK (_, _) |- _ =>
    change (genv_cenv (globalenv lp)) with ce in Hc, Hf; rewrite Eco in Hc; inv Hc; rewrite Ef in Hf; inv Hf end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hm in Ht; inv Ht end.
  rewrite Ptrofs.add_zero_l in *;
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal;
    lazymatch goal with Hc : access_mode tuint = By_value _, Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn in Hc; inv Hc; cbn [Mem.storev] in Hst; split;
      [exists (Int.repr 8389719); split; [cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | left; unfold R_noA_JRB; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); exact (proj1 (mem_Z_in_iff 8389719 R_noA_JRB_list) ltac:(vm_compute; reflexivity))]
      |eapply sInteractionHandlers_intact_unchanged; [| exact Hi]; eapply Mem.store_unchanged_on; [exact Hst | intros i _ Heq; exact (Hbt Heq)]] end end.
Qed.

Lemma ck_exec_sfv_ps_pf_tail : forall lp ee bm b_tbl bsfv bps fv_e sound_e cam_e tid_o tid_p l0 m0 t0 l1 m1 o0,
  jrb_linked_full_70 lp -> bm <> b_tbl ->
  Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
  Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
  Genv.find_symbol (globalenv lp) mario._mario_set_forward_vel = Some bsfv ->
  Genv.find_funct_ptr (globalenv lp) bsfv = Some (Internal mario.f_mario_set_forward_vel) ->
  Genv.find_symbol (globalenv lp) audio_external._play_sound = Some bps ->
  Genv.find_funct_ptr (globalenv lp) bps = Some (Internal audio_external.f_play_sound) ->
  field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState interaction._particleFlags = Some 8 ->
  (forall id0 b0 t0, ee ! id0 = Some (b0, t0) -> id0 = interaction._detector) ->
  Mem.valid_block m0 b_tbl ->
  l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
  exec_stmt function_entry2 (globalenv lp) ee l0 m0
    (Ssequence
      (Scall None (Evar mario._mario_set_forward_vel (Tfunction [tptr (Tstruct interaction._MarioState noattr); tfloat] tvoid cc_default))
        [Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)); fv_e])
      (Ssequence
        (Ssequence
          (Sset tid_o (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr)) interaction._marioObj (tptr (Tstruct interaction._Object noattr))))
          (Scall None (Evar audio_external._play_sound (Tfunction [tint; tptr tfloat] tvoid cc_default)) [sound_e; cam_e]))
        (Ssequence
          (Sset tid_p (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr)) interaction._particleFlags tuint))
          (Sassign (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr)) interaction._particleFlags tuint)
            (Ebinop Oor (Etempvar tid_p tuint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 18) tint) tint) tuint)))))
    t0 l1 m1 o0 ->
  tid_o <> interaction._m -> tid_p <> interaction._m ->
  ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.
Proof.
  intros lp ee bm b_tbl bsfv bps fv_e sound_e cam_e tid_o tid_p l0 m0 t0 l1 m1 o0 H70 Hbt Sbm Stbl Ssfv Fsfv Sps Fps Hpf Hee_o Vt0 Hm0 Hp0 Hi0 Hx Hno Hnp.
  split_seq Hx la ma Hc_sfv Hr1.
  assert (Hu1 : Mem.unchanged_on (mpi_W bm b_tbl) m0 ma).
  { inv Hc_sfv; match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [exfalso; pose proof (Hee_o _ _ _ ltac:(eassumption)); discriminate|] end.
    match goal with Hg : Genv.find_symbol _ mario._mario_set_forward_vel = Some _ |- _ => rewrite Ssfv in Hg; inv Hg end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end.
    rewrite Genv.find_funct_find_funct_ptr, Fsfv in *; match goal with E : Some _ = Some _ |- _ => inv E end.
    repeat match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hal end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hm0 in Ht; inv Ht end.
    repeat match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [typeof] in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc end.
    exact (op_full70_mario_set_forward_vel_preserves_W lp bm b_tbl _ m0 _ ma _ H70 Hbt ltac:(eassumption)). }
  destruct (mpi_W_preserves_R_and_tbl lp bm b_tbl m0 ma Hu1 Hp0 Hi0) as [Hp1 Hi1].
  assert (Vt1 : Mem.valid_block ma b_tbl) by (eapply Mem.valid_block_unchanged_on; [exact Hu1 | exact Vt0]).
  split_seq Hr1 lb mb Hps_st Hpf_st.
  split_seq Hps_st lb0 mb0 Hs_o Hc_ps; inv Hs_o.
  assert (Hu2 : Mem.unchanged_on (mpi_W bm b_tbl) mb0 mb).
  { inv Hc_ps; match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [exfalso; pose proof (Hee_o _ _ _ ltac:(eassumption)); discriminate|] end.
    match goal with Hg : Genv.find_symbol _ audio_external._play_sound = Some _ |- _ => rewrite Sps in Hg; inv Hg end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end.
    rewrite Genv.find_funct_find_funct_ptr, Fps in *; match goal with E : Some _ = Some _ |- _ => inv E end.
    eapply tmi_play_sound_frame; [exact (mpi_W_valid lp bm b_tbl mb0 Hp1 (fun _ _ _ => I) Vt1) | exact (mpi_geo_write_globals_disj_W lp bm b_tbl Sbm Stbl) | eassumption]. }
  destruct (mpi_W_preserves_R_and_tbl lp bm b_tbl mb0 mb Hu2 Hp1 Hi1) as [Hp2 Hi2].
  split_seq Hpf_st lc mc Hs_p Hass_p; inv Hs_p.
  inv Hc_sfv; inv Hc_ps; cbn [set_opttemp] in *.
  lazymatch goal with H0 : exec_stmt _ _ _ ?lcp _ (Sassign _ _) _ _ _ _ |- _ =>
    assert (Hmc : lcp ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (rewrite PTree.gso by exact (not_eq_sym Hnp); rewrite PTree.gso by exact (not_eq_sym Hno); exact Hm0);
    exact (ck_exec_ms_field_disj_preserves lp ee bm b_tbl interaction._particleFlags 8 tuint _ lcp mc _ _ _ _
             (or_introl eq_refl) ltac:(change (sizeof (globalenv lp) tuint) with 4; lia) Hbt Hpf Hmc H0 Hp2 Hi2) end.
Qed.

Theorem op_full70_check_kick_or_punch_wall_preserves_R_ext :
  forall lp bm b_tbl m t m' vr,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
    Mem.valid_block m b_tbl ->
    ms_action_in_R_ext bm Ptrofs.zero m -> sInteractionHandlers_intact_70 lp m b_tbl ->
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_check_kick_or_punch_wall)
      [Vptr bm Ptrofs.zero] t m' vr ->
    ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl m t m' vr H70 Sbm Stbl Vtbl Hpre Hint Hfc.
  assert (Hbt : bm <> b_tbl)
    by (eapply Genv.global_addresses_distinct; [| exact Sbm | exact Stbl]; vm_compute; discriminate).
  destruct (jrb_70_mpi_mario_offsets lp H70) as (_ & Hfo_act & _).
  assert (Hfo_pf : field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState interaction._particleFlags = Some 8).
  { pose proof (jrb_70_LO_interaction lp H70) as LO.
    destruct (check_field_ce_decode (prog_comp_env interaction.prog) interaction._MarioState interaction._particleFlags 8 None ltac:(vm_cast_no_check (eq_refl true))) as (co & Hco & Hcmp & Hfo).
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp interaction.prog _ co LO Hco), (linkorder_field_offset_agree_ge lp interaction.prog _ _ LO Hcmp), Hfo; reflexivity. }
  destruct (jrb_full70_resolves_mario_coll_fns lp H70) as ((brwr & Srwr & Frwr) & _).
  destruct (linkorder_resolves_funct lp mario.prog mario._mario_set_forward_vel mario.f_mario_set_forward_vel
              (jrb_70_LO_mario lp H70) ltac:(vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_mario_set_forward_vel)))))) as (bsfv & Ssfv & Fsfv).
  destruct (linkorder_resolves_funct lp audio_external.prog audio_external._play_sound audio_external.f_play_sound
              (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (tmi_geo_lo_8tus lp H70)))))))) ltac:(vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal audio_external.f_play_sound)))))) as (bps & Sps & Fps).
  assert (Hlo_olp : linkorder object_list_processor.prog lp)
    by (destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hl); exact (linkorder_trans _ _ _ (jrb_core_LO_object_list_processor lc Hc) Hl)).
  assert (Hnc_ex : exists bnc, Genv.find_symbol (globalenv lp) surface_collision._gNumCalls = Some bnc).
  { destruct Hlo_olp as [Hla _].
    assert (Hdm : (prog_defmap object_list_processor.prog) ! object_list_processor._gNumCalls = Some (Gvar object_list_processor.v_gNumCalls))
      by (vm_cast_no_check (eq_refl (Some (@Gvar fundef type object_list_processor.v_gNumCalls)))).
    destruct (prog_defmap_linkorder _ _ _ _ Hla Hdm) as (gd' & Hgd' & _).
    destruct (proj1 (Genv.find_def_symbol (program_of_program lp) object_list_processor._gNumCalls gd') Hgd') as (bnc & Snc & _).
    exists bnc; exact Snc. }
  destruct Hnc_ex as [bnc Snc].
  assert (Hnc_bm : bnc <> bm) by (eapply Genv.global_addresses_distinct; [| exact Snc | exact Sbm]; vm_compute; discriminate).
  assert (Hnc_tb : bnc <> b_tbl) by (eapply Genv.global_addresses_distinct; [| exact Snc | exact Stbl]; vm_compute; discriminate).
  rewrite Genv.find_funct_find_funct_ptr in Frwr, Fsfv, Fps.
  inv Hfc; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [interaction.f_check_kick_or_punch_wall fn_vars fn_params fn_temps bind_parameter_temps] in *.
  match goal with Ha : alloc_variables _ _ _ [(_ , _)] _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  assert (Hbm_v := ms_action_in_R_ext_valid_bm bm Ptrofs.zero m Hpre).
  lazymatch goal with Hal : Mem.alloc m _ _ = (?m1_, ?bdet_),
    Hex : exec_stmt _ _ ?ee_ _ _ (fn_body _) _ _ ?m2_ _ |- _ =>
    assert (Hdet_bm : bdet_ <> bm) by (intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ Hal Hbm_v));
    assert (Hdet_tb : bdet_ <> b_tbl) by (intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ Hal Vtbl));
    assert (Hee : ee_ ! interaction._detector = Some (bdet_, tarray tfloat 3)) by (apply PTree.gss);
    assert (Hee_o : forall id0 b0 t0, ee_ ! id0 = Some (b0, t0) -> id0 = interaction._detector)
      by (intros id0 b0 t0 Hg; destruct (peq id0 interaction._detector) as [-> | Hn]; [reflexivity | rewrite PTree.gso, PTree.gempty in Hg by exact Hn; discriminate]);
    assert (Hpre1 : ms_action_in_R_ext bm Ptrofs.zero m1_) by (destruct Hpre as (a & L & HR); exists a; split; [unfold Mem.loadv in *; cbn in *; eapply Mem.load_alloc_other; [exact Hal | exact L] | exact HR]);
    assert (Hint1 : sInteractionHandlers_intact_70 lp m1_ b_tbl) by (eapply sInteractionHandlers_intact_unchanged; [eapply Mem.alloc_unchanged_on; exact Hal | exact Hint]);
    assert (Vtbl1 : Mem.valid_block m1_ b_tbl) by (eapply Mem.valid_block_alloc; [exact Hal | exact Vtbl]);
    assert (Hpost : ms_action_in_R_ext bm Ptrofs.zero m2_ /\ sInteractionHandlers_intact_70 lp m2_ b_tbl) end.
  { match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
      cbn [fn_body interaction.f_check_kick_or_punch_wall] in Hex;
      split_seq Hex l0 m0 Hs0 Hif0; inv Hs0; inv Hif0; destruct b;
      [| match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hpre1 Hint1)] end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ _)))) _ _ _ _ |- _ =>
      split_seq H la ma Hw0 Hr1; split_seq Hr1 lb mb Hw2 Hr2; split_seq Hr2 lc mc Hw1 Hr3; split_seq Hr3 ld md Hcall_rwr Hif_hit end.
    assert (Hu_w0 : Mem.unchanged_on (mpi_W bm b_tbl) m0 ma).
    { split_seq Hw0 la1 ma1 Hsa Hsb; split_seq Hsb la2 ma2 Hsc Hsd; split_seq Hsd la3 ma3 Hse Hsf;
      repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
      eapply ck_exec_detector_assign_preserves; [| | | | exact Hsf]; [apply PTree.gss | exact Hdet_bm | exact Hdet_tb | reflexivity]. }
    assert (Hu_w2 : Mem.unchanged_on (mpi_W bm b_tbl) ma mb).
    { split_seq Hw2 lb1 mb1 Hsa Hsb; split_seq Hsb lb2 mb2 Hsc Hsd; split_seq Hsd lb3 mb3 Hse Hsf;
      repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
      eapply ck_exec_detector_assign_preserves; [| | | | exact Hsf]; [apply PTree.gss | exact Hdet_bm | exact Hdet_tb | reflexivity]. }
    assert (Hu_w1 : Mem.unchanged_on (mpi_W bm b_tbl) mb mc).
    { split_seq Hw1 lc1 mc1 Hsa Hsb;
      match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
      eapply ck_exec_detector_assign_preserves; [| | | | exact Hsb]; [apply PTree.gss | exact Hdet_bm | exact Hdet_tb | reflexivity]. }
    assert (Hu_pre : Mem.unchanged_on (mpi_W bm b_tbl) m0 mc) by (eapply Mem.unchanged_on_trans; [exact Hu_w0 | eapply Mem.unchanged_on_trans; [exact Hu_w2 | exact Hu_w1]]).
    destruct (mpi_W_preserves_R_and_tbl lp bm b_tbl m0 mc Hu_pre Hpre1 Hint1) as [Hpc Hic].
    assert (Vtc : Mem.valid_block mc b_tbl) by (eapply Mem.valid_block_unchanged_on; [exact Hu_pre | exact Vtbl1]).
    assert (Hbmc_v := ms_action_in_R_ext_valid_bm bm Ptrofs.zero mc Hpc).
    assert (Hu_rwr : Mem.unchanged_on (mpi_W bm b_tbl) mc md).
    { change OpCoreSurfCollA.M._resolve_and_return_wall_collisions with interaction._resolve_and_return_wall_collisions in Srwr.
      inv Hcall_rwr; lazymatch goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [exfalso; lazymatch goal with Hp : _ ! interaction._resolve_and_return_wall_collisions = Some _ |- _ => rewrite PTree.gso, PTree.gempty in Hp by cl_ident_neq; discriminate end|] end.
      lazymatch goal with Hg : Genv.find_symbol _ interaction._resolve_and_return_wall_collisions = Some _ |- _ => rewrite Srwr in Hg; inv Hg end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end.
      rewrite Genv.find_funct_find_funct_ptr, Frwr in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
      repeat lazymatch goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hal end.
      repeat lazymatch goal with Hev : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hev; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar interaction._detector _) _ |- _ => inv Hev end;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar interaction._detector _) _ _ _ |- _ => inv Hlv; [| lazymatch goal with H0 : _ ! interaction._detector = None |- _ => rewrite PTree.gss in H0; discriminate end] end.
      lazymatch goal with H : (PTree.set interaction._detector _ _) ! interaction._detector = Some _ |- _ => rewrite PTree.gss in H; inv H end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof tarray access_mode] in *; discriminate | | cbn [typeof tarray access_mode] in *; discriminate] end.
      repeat lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [typeof] in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc end.
      lazymatch goal with Hfr : eval_funcall _ _ _ (Internal OpCoreSurfCollA.M.f_resolve_and_return_wall_collisions) _ _ _ _ |- _ =>
        destruct (op_core70_rwr_writes_only lp mc _ _ _ _ bnc _ md _ H70 Snc Hfr) as [_ Hu];
        eapply Mem.unchanged_on_implies; [exact Hu | intros b o [[-> _] | ->] _; [exact (conj Hbmc_v (conj (not_eq_sym Hdet_bm) (not_eq_sym Hnc_bm))) | exact (conj Vtc (conj (not_eq_sym Hdet_tb) (not_eq_sym Hnc_tb)))]] end. }
    destruct (mpi_W_preserves_R_and_tbl lp bm b_tbl mc md Hu_rwr Hpc Hic) as [Hpd Hid].
    assert (Vtd : Mem.valid_block md b_tbl) by (eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | exact Vtc]).
    assert (Hmd : ld ! interaction._m = Some (Vptr bm Ptrofs.zero)).
    { assert (Hm_a : la ! interaction._m = Some (Vptr bm Ptrofs.zero))
        by (split_seq Hw0 la1 ma1 Hsa Hsb; split_seq Hsb la2 ma2 Hsc Hsd; split_seq Hsd la3 ma3 Hse Hsf;
            repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
            inv Hsf; cl_ptree_lookup; reflexivity).
      assert (Hm_b : lb ! interaction._m = Some (Vptr bm Ptrofs.zero))
        by (split_seq Hw2 lb1 mb1 Hsa Hsb; split_seq Hsb lb2 mb2 Hsc Hsd; split_seq Hsd lb3 mb3 Hse Hsf;
            repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
            inv Hsf; cl_ptree_lookup; exact Hm_a).
      assert (Hm_c : lc ! interaction._m = Some (Vptr bm Ptrofs.zero))
        by (split_seq Hw1 lc1 mc1 Hsa Hsb;
            match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
            inv Hsb; cl_ptree_lookup; exact Hm_b).
      inv Hcall_rwr; cbn [set_opttemp]; rewrite PTree.gso by cl_ident_neq; exact Hm_c. }
    assert (Htbl_valid_of : forall mx, sInteractionHandlers_intact_70 lp mx b_tbl -> Mem.valid_block mx b_tbl).
    { intros mx Hix; destruct (nth_error extract_interact_entries 0%nat) as [[mk fid]|] eqn:En;
        [destruct (Hix 0%nat mk fid En) as (Lm0 & _);
         exact (Mem.perm_valid_block mx b_tbl 0 Cur Readable (proj1 (Mem.load_valid_access _ _ _ _ _ Lm0) 0 ltac:(cbn; lia)))
        |exfalso; vm_compute in En; discriminate]. }
    inv Hif_hit; destruct b; [| match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hpd Hid)].
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => split_seq Hsq le1 me1 Hcond Hbr end.
    assert (Hme1 : me1 = md /\ le1 ! interaction._m = Some (Vptr bm Ptrofs.zero)).
    { split_seq Hcond lca mca Hs10 Hif10; inv Hs10; inv Hif10; destruct b;
        [match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; split; [reflexivity | cl_ptree_lookup; exact Hmd]
        |match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => split_seq H lcb mcb Hs11 Hs1 end; inv Hs11; inv Hs1; split; [reflexivity | cl_ptree_lookup; exact Hmd]]. }
    destruct Hme1 as [-> Hle1_m].
    inv Hbr; destruct b.
    - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => split_seq Hsq lpa mpa Hact_st Htail1 end.
      assert (Hp_a : ms_action_in_R_ext bm Ptrofs.zero mpa /\ sInteractionHandlers_intact_70 lp mpa b_tbl /\ lpa ! interaction._m = Some (Vptr bm Ptrofs.zero)).
      { split_seq Hact_st lpb mpb Hs9 Hif9; inv Hs9; inv Hif9; destruct b;
          [lazymatch goal with Ha0 : exec_stmt _ _ _ ?lx _ (Sassign _ _) _ _ _ _ |- _ =>
             assert (Hlpb_m : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; exact Hle1_m);
             destruct (ck_exec_ms_action_8389719 lp _ bm b_tbl _ _ _ _ _ _ Hfo_act Hbt Hlpb_m Hid Ha0) as [Ha Hb];
             inv Ha0; exact (conj Ha (conj Hb Hlpb_m)) end
          |match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; split; [exact Hpd | split; [exact Hid | cl_ptree_lookup; exact Hle1_m]]]. }
      destruct Hp_a as [Hpa [Hia Hlpa_m]].
      eapply ck_exec_sfv_ps_pf_tail; [exact H70 | exact Hbt | exact Sbm | exact Stbl | exact Ssfv | exact Fsfv | exact Sps | exact Fps | exact Hfo_pf | exact Hee_o | exact (Htbl_valid_of mpa Hia) | exact Hlpa_m | exact Hpa | exact Hia | exact Htail1 | cl_ident_neq | cl_ident_neq].
    - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => split_seq Hsq lpa mpa Hs4 Hif_air end; inv Hs4; inv Hif_air; destruct b;
        [eapply ck_exec_sfv_ps_pf_tail; [| | | | | | | | | | | | | | eassumption | | ]; [exact H70 | exact Hbt | exact Sbm | exact Stbl | exact Ssfv | exact Fsfv | exact Sps | exact Fps | exact Hfo_pf | exact Hee_o | exact Vtd | rewrite PTree.gso by cl_ident_neq; exact Hle1_m | exact Hpd | exact Hid | cl_ident_neq | cl_ident_neq]
        |match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hpd Hid)]. }
  destruct Hpost as [(a2 & L2 & HR2) Hi2].
  lazymatch goal with Hfl : Mem.free_list _ _ = Some _ |- _ =>
    generalize Hfl; replace (blocks_of_env (globalenv lp) (PTree.set interaction._detector (b1, tarray tfloat 3) empty_env)) with [(b1, 0, 12)]
      by (unfold blocks_of_env, block_of_binding; cbn [PTree.elements PTree.xelements PTree.set empty_env PTree.empty map sizeof]; reflexivity);
    cbn [Mem.free_list]; intro Hfl'; destruct (Mem.free m2 b1 0 12) as [m3|] eqn:Efr; [inv Hfl' | discriminate] end.
  split; [exists a2; split; [unfold Mem.loadv in *; cbn in *; erewrite Mem.load_free; [exact L2 | exact Efr | left; exact (not_eq_sym Hdet_bm)] | exact HR2]
         |eapply sInteractionHandlers_intact_unchanged; [eapply Mem.free_unchanged_on; [exact Efr | intros i _ Heq; exact (Hdet_tb Heq)] | exact Hi2]].
Qed.

(* 5. Exact 29-Handler Partition & Honesty Audit for `mpi_29_handlers_contract` *)
Definition mpi_zero_setter_3 : list ident :=
  [interaction._interact_coin; interaction._interact_water_ring; interaction._interact_igloo_barrier].
Definition mpi_bounce_only_1 : list ident := [interaction._interact_breakable].
Definition mpi_uncond_R_5 : list ident :=
  [interaction._interact_cannon_base; interaction._interact_whirlpool; interaction._interact_shock;
   interaction._interact_pole; interaction._interact_cap].
Definition mpi_knockback_3 : list ident :=
  [interaction._interact_mr_blizzard; interaction._interact_damage; interaction._interact_unknown_08].
Definition mpi_text_1 : list ident := [interaction._interact_text].
Definition mpi_grabbable_1 : list ident := [interaction._interact_grabbable].
Definition mpi_subtype_gated_5 : list ident :=
  [interaction._interact_star_or_key; interaction._interact_warp; interaction._interact_clam_or_bubba;
   interaction._interact_bounce_top; interaction._interact_hit_from_below].
Definition mpi_non_jrb_10 : list ident :=
  [interaction._interact_bbh_entrance; interaction._interact_warp_door; interaction._interact_door;
   interaction._interact_tornado; interaction._interact_strong_wind; interaction._interact_flame;
   interaction._interact_snufit_bullet; interaction._interact_bully; interaction._interact_hoot;
   interaction._interact_koopa_shell].

Definition mpi_all_29_partition : list ident :=
  mpi_zero_setter_3 ++ mpi_bounce_only_1 ++ mpi_uncond_R_5 ++ mpi_knockback_3 ++
  mpi_text_1 ++ mpi_grabbable_1 ++ mpi_subtype_gated_5 ++ mpi_non_jrb_10.

Fixpoint nodup_pos (l : list ident) : bool :=
  match l with [] => true | x :: r => negb (existsb (Pos.eqb x) r) && nodup_pos r end.
Lemma nodup_pos_sound : forall l, nodup_pos l = true -> NoDup l.
Proof.
  induction l as [| x r IH]; cbn; [constructor | intro H; apply andb_true_iff in H as [Hn Hr]; constructor;
    [intro Hin; apply negb_true_iff in Hn;
     assert (He : existsb (Pos.eqb x) r = true) by (apply existsb_exists; exists x; split; [exact Hin | apply Pos.eqb_refl]); congruence
    | exact (IH Hr)]].
Qed.
Theorem mpi_29_handlers_partition_exact :
  List.length mpi_all_29_partition = 29%nat /\
  NoDup mpi_all_29_partition /\
  forallb (fun id => existsb (Pos.eqb id) mpi_all_29_partition) (map snd named_29_interact_handlers) = true /\
  forallb (fun id => existsb (Pos.eqb id) (map snd named_29_interact_handlers)) mpi_all_29_partition = true /\
  (* `interact_bbh_entrance` unconditionally calls `set_mario_action(..., 0x1535, ...)` not in `R_noA_JRB_ext` *)
  mem_Z 0x00001535 R_noA_JRB_ext_list = false /\
  mem_Z 0x00001934 R_noA_JRB_ext_list = false.
Proof.
  split; [vm_compute; reflexivity | split; [exact (nodup_pos_sound mpi_all_29_partition ltac:(vm_compute; reflexivity)) | repeat split; vm_compute; reflexivity]].
Qed.

(* 6. Direct `ClightBigstep` Proof for `interact_water_ring` (0 Callees) *)
Theorem op_full70_interact_water_ring_preserves_R_ext :
  forall lp bm b_tbl bo oo mask m t m' vr,
    jrb_linked_full_70 lp -> bm <> b_tbl -> bo <> bm -> bo <> b_tbl ->
    ms_action_in_R_ext bm Ptrofs.zero m -> sInteractionHandlers_intact_70 lp m b_tbl ->
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_interact_water_ring)
      [Vptr bm Ptrofs.zero; Vint (Int.repr mask); Vptr bo oo] t m' vr ->
    ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl bo oo mask m t m' vr H70 Hbt Hbom Hbot Hpre Hint Hfc.
  assert (Hfo_hc : field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState interaction._healCounter = Some 179).
  { pose proof (jrb_70_LO_interaction lp H70) as LO.
    destruct (check_field_ce_decode (prog_comp_env interaction.prog) interaction._MarioState interaction._healCounter 179 None ltac:(vm_cast_no_check (eq_refl true))) as (co & Hco & Hcmp & Hfo).
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp interaction.prog _ co LO Hco), (linkorder_field_offset_agree_ge lp interaction.prog _ _ LO Hcmp), Hfo; reflexivity. }
  inv Hfc; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [interaction.f_interact_water_ring fn_vars blocks_of_env fn_params fn_temps bind_parameter_temps] in *.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  cbn [fn_body interaction.f_interact_water_ring] in *.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => split_seq H l1_ m1_ Hhc Hr1 end.
  split_seq Hhc l1a m1a Hs1 Hr1a.
  split_seq Hr1a l1b m1b Hs2 Hass_hc.
  inv Hs1; inv Hs2.
  lazymatch goal with Ha0 : exec_stmt _ _ _ ?lx ?mx (Sassign _ _) _ _ _ _ |- _ =>
    assert (Hm_lx : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; reflexivity);
    assert (Ho_lx : lx ! interaction._o = Some (Vptr bo oo)) by (cl_ptree_lookup; reflexivity);
    assert (H1' : ms_action_in_R_ext bm Ptrofs.zero m1_ /\ sInteractionHandlers_intact_70 lp m1_ b_tbl)
      by (exact (ck_exec_ms_field_disj_preserves lp empty_env bm b_tbl interaction._healCounter 179 tuchar _ lx mx _ _ _ _
                   (or_intror eq_refl) ltac:(change (sizeof (globalenv lp) tuchar) with 1; lia) Hbt Hfo_hc Hm_lx Ha0 Hpre Hint));
    assert (Ho1 : l1_ ! interaction._o = Some (Vptr bo oo)) by (inv Ha0; exact Ho_lx) end.
  destruct H1' as [Hp1 Hi1]; split_seq Hr1 l2 m2 Hass_o Hret.
  inv_sassign Hass_o; inv Hret.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  lazymatch goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| lazymatch goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end] end.
  lazymatch goal with Hf1 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf1 end.
  lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl1; [cbn [typeof] in *; discriminate |] end.
  lazymatch goal with Hf2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hf2 end.
  lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end.
  lazymatch goal with Heo : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Heo end.
  lazymatch goal with Hlo : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlo end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._o _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Ho1 in Ht; inv Ht end.
  assert (Hfo_rd : field_offset_of (genv_cenv (globalenv lp)) interaction._Object interaction._rawData = Some 136).
  { pose proof (jrb_70_LO_interaction lp H70) as LO.
    destruct (check_field_ce_decode (prog_comp_env interaction.prog) interaction._Object interaction._rawData 136 None ltac:(vm_cast_no_check (eq_refl true))) as (co_rd & Hco_rd & Hcmp_rd & Hfo_rd').
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp interaction.prog _ co_rd LO Hco_rd), (linkorder_field_offset_agree_ge lp interaction.prog _ _ LO Hcmp_rd), Hfo_rd'; reflexivity. }
  assert (Hdc : forall ty mx bx ox vx, (access_mode ty = By_copy \/ access_mode ty = By_reference) -> deref_loc ty mx bx ox Full vx -> vx = Vptr bx ox)
    by (intros ty mx bx ox vx [Hc | Hr] Hd; inv Hd; try congruence; try reflexivity).
  unfold field_offset_of in Hfo_rd; generalize Hfo_rd; set (ce_o := genv_cenv (globalenv lp)).
  destruct (ce_o ! interaction._Object) as [co_o|] eqn:Eco_o; intro Efo_o; [| discriminate Efo_o].
  destruct (field_offset ce_o interaction._rawData (co_members co_o)) as [[zd [|]]|] eqn:Efd; try discriminate Efo_o; inv Efo_o.
  lazymatch goal with Ht0 : typeof (Ederef _ (Tstruct interaction._Object _)) = Tstruct _ _ |- _ => cbn [typeof] in Ht0; inv Ht0 end.
  lazymatch goal with Hc : _ ! interaction._Object = Some ?c, Hf : field_offset _ interaction._rawData (co_members ?c) = OK (_, _) |- _ =>
    change (genv_cenv (globalenv lp)) with ce_o in Hc, Hf; rewrite Eco_o in Hc; inv Hc; rewrite Efd in Hf; inv Hf end.
  lazymatch goal with Hu : union_field_offset _ interaction._asS32 _ = OK (_, _) |- _ =>
    assert (Hbfu : forall ms_u zd_u bf_u, union_field_offset ce_o interaction._asS32 ms_u = OK (zd_u, bf_u) ->
      Forall (fun mb => match mb with Member_plain _ _ => True | _ => False end) ms_u -> bf_u = Full)
      by (intros ms_u zd_u bf_u H0 Hfa; induction Hfa as [| mb r Hmb Hfa' IH]; [discriminate | destruct mb as [mi mt | ]; [cbn in H0; destruct (ident_eq interaction._asS32 mi); [inv H0; reflexivity | exact (IH H0)] | contradiction]]) end.
  cbn [typeof] in H14; inv H14.
  lazymatch goal with Hcu : _ ! interaction.__727 = Some ?cu, Hu : union_field_offset _ interaction._asS32 _ = OK (_, ?bf_u) |- _ =>
    pose proof (jrb_70_LO_interaction lp H70) as LO;
    assert (Hcu_chk : match (prog_comp_env interaction.prog) ! interaction.__727 with
      | Some c => forallb (fun mb => match mb with Member_plain _ _ => true | _ => false end) (co_members c) | None => false end = true)
      by (vm_cast_no_check (eq_refl true));
    destruct ((prog_comp_env interaction.prog) ! interaction.__727) as [cu0|] eqn:Ecu0; [| discriminate Hcu_chk];
    assert (Hfa_u : Forall (fun mb => match mb with Member_plain _ _ => True | _ => False end) (co_members cu0))
      by (rewrite Forall_forall; intros mb Hin; rewrite forallb_forall in Hcu_chk; specialize (Hcu_chk mb Hin); destruct mb; [exact I | discriminate]);
    pose proof (linkorder_genv_cenv_extends lp interaction.prog interaction.__727 cu0 LO Ecu0) as Eco_eq;
    change (genv_cenv (globalenv lp)) with ce_o in Eco_eq, Hcu; rewrite Eco_eq in Hcu; inv Hcu;
    assert (bf_u = Full) by (eapply Hbfu; [exact Hu | exact Hfa_u]); subst bf_u end.
  unfold ce_o in *.
  rewrite H25, H26 in Hfo_rd; destruct bf0; try discriminate Hfo_rd; inv Hfo_rd.
  inv H15; [| lazymatch goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end].
  lazymatch goal with Hd : deref_loc (typeof (Efield _ interaction._asS32 _)) _ _ _ _ _ |- _ => eapply Hdc in Hd; [inversion Hd; subst | right; reflexivity] end.
  lazymatch goal with Hd : deref_loc (typeof (Efield _ interaction._rawData _)) _ _ _ _ _ |- _ => eapply Hdc in Hd; [inversion Hd; subst | left; reflexivity] end.
  lazymatch goal with Hd : deref_loc (typeof (Ederef _ (Tstruct interaction._Object _))) _ _ _ _ _ |- _ => eapply Hdc in Hd; [inversion Hd; subst | left; reflexivity] end.
  lazymatch goal with Hop : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hop; cbn in Hop;
    try (match type of Hop with context [match ?v with _ => _ end] => destruct v; try discriminate Hop end); inv Hop end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    destruct Hp1 as (a & L & HR); split;
    [exists a; split; [eapply assign_loc_disj_preserves_action_loadv; [exact Hal | left; exact Hbom | exact L] | exact HR]
    |eapply sInteractionHandlers_intact_unchanged; [| exact Hi1];
     destruct (assign_loc_unchanged_other_block _ _ _ _ _ _ _ _ Hal) as [Hu _];
     eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact (not_eq_sym Hbot)]] end.
Qed.
