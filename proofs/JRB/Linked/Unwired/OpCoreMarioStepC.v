(* OpCoreMarioStepC.v -- 70-TU `ClightBigstep` Contracts for `MAS.f_apply_water_current`,
   `MAS.f_perform_water_full_step`, & `MAS.f_perform_water_step` (framing + exact
   5-branch vertical postcondition + Tunnel Airlock `< -3712` seal). 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia Lra. Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision mario_actions_submerged.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBTopSpec OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpMarioStep OpQuarterStepAndPlatform OpClightStepHelpers OpClightStepLoops OpCoreSurfCollA OpCoreSurfCollB OpCoreSurfCollC OpCoreHelpersA OpCoreMarioStep0.
From SM64.Proofs.Linked Require OpClightKinematicSteps OpClightAirQStepBody.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog mario_actions_submerged.prog prog_comp_env jrb_linked_full_70.
Module M := mario. Module MS := mario_step. Module MU := math_util. Module SC := surface_collision. Module MAS := mario_actions_submerged.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. 70-TU `MAS.f_apply_water_current`: Writes ONLY `b_step` (NEVER `bm`!) *)
Fixpoint awc_stmt_ok (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id MAS._step)
  | Sassign (Ederef (Ebinop Oadd (Etempvar id (Tpointer _ _)) idx _) _) _ => Pos.eqb id MAS._step && match typeof idx with Tint _ _ _ => true | _ => false end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => awc_stmt_ok s1 && awc_stmt_ok s2
  | Scall optid (Evar fid (Tfunction _ _ _)) _ =>
      match optid with Some id => negb (Pos.eqb id MAS._step) | None => true end &&
      (Pos.eqb fid MAS._atan2s || Pos.eqb fid MAS._sqrtf)
  | _ => false
  end.

Lemma exec_awc_stmt_ok :
  forall lp b_save bm b_pool b_step o_step le m s t le' m' out,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    le ! MAS._step = Some (Vptr b_step o_step) -> awc_stmt_ok s = true ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m s t le' m' out ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_step) m m' /\ le' ! MAS._step = Some (Vptr b_step o_step).
Proof.
  intros lp b_save bm b_pool b_step o_step le m s t le' m' out H70 Habi Hst Hok Hexec.
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&(b_at&Hsym_at&Hfd_at)&_).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&(b_sq&Hsym_sq&Hfd_sq)).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_at.
  remember empty_env as e eqn:He_emp; revert Hst Hok He_emp; induction Hexec; intros Hst Hok He_emp; subst e; cbn [awc_stmt_ok] in Hok; try discriminate Hok;
    try (split; [reflexivity | split; [apply cl_unch_refl | exact Hst]]).
  - destruct a1; try discriminate Hok; destruct a1; try discriminate Hok; destruct b; try discriminate Hok; destruct a1_1; try discriminate Hok; destruct t1; try discriminate Hok.
    apply Bool.andb_true_iff in Hok as [Hid Hidx]; apply Pos.eqb_eq in Hid; subst i; inv H; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MAS._step _) _ |- _ => apply cl_eval_temp_inv in He; rewrite Hst in He; inv He end.
    assert (Hb_eq : loc = b_step).
    { lazymatch goal with Hbo : Cop.sem_binary_operation _ Oadd (Vptr b_step o_step) _ ?vv _ _ = Some (Vptr loc _) |- _ =>
        unfold Cop.sem_binary_operation, Cop.sem_add in Hbo; destruct (typeof a1_2); try discriminate Hidx; destruct i;
        cbn [typeof Cop.classify_add typeconv Cop.sem_add_ptr_int] in Hbo; destruct vv; cbn [Archi.ptr64] in Hbo; try discriminate Hbo; inv Hbo; reflexivity end. }
    subst loc; split; [reflexivity | split; [| exact Hst]]; inv H2;
      [lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; eapply Mem.store_unchanged_on; [exact Hs | intros ? _ Hne; exact (Hne eq_refl)] end
      | lazymatch goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ => eapply Mem.storebytes_unchanged_on; [exact Hs | intros ? _ Hne; exact (Hne eq_refl)] end].
  - apply Bool.negb_true_iff, Pos.eqb_neq in Hok; split; [reflexivity | split; [apply cl_unch_refl | rewrite PTree.gso by congruence; exact Hst]].
  - destruct a; try discriminate Hok; destruct t0; try discriminate Hok; apply Bool.andb_true_iff in Hok as [Hopt Hfn].
    assert (Hkeep : (set_opttemp optid vres le) ! MAS._step = Some (Vptr b_step o_step))
      by (destruct optid; [cbn [set_opttemp]; apply Bool.negb_true_iff, Pos.eqb_neq in Hopt; rewrite PTree.gso by congruence; exact Hst | exact Hst]).
    inv H0; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hbf end) end.
    rewrite Genv.find_funct_find_funct_ptr in H2; apply Bool.orb_true_iff in Hfn as [Hf1 | Hf2]; apply Pos.eqb_eq in Hf1 || apply Pos.eqb_eq in Hf2; subst i.
    + change MAS._atan2s with MU._atan2s in *; rewrite Hsym_at in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite Hfd_at in H2; inv H2.
      destruct vargs as [| va [| vb [| ? ?]]]; try (inv H4; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end; lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params MU.f_atan2s bind_parameter_temps] in Hb; discriminate Hb end).
      destruct (op_core70_atan2s_pure lp _ _ _ _ _ _ H70 H4) as [-> ->]; split; [reflexivity | split; [apply cl_unch_refl | exact Hkeep]].
    + change MAS._sqrtf with mario_actions_moving._sqrtf in *; rewrite Hsym_sq in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite Hfd_sq in H2; inv H2.
      inv H4; destruct Habi as (_&_&Hsq&_).
      destruct (Hsq _ _ _ _ _ _ ltac:(eassumption)) as (-> & -> & _); split; [reflexivity | split; [apply cl_unch_refl | exact Hkeep]].
  - apply Bool.andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 Hst H1 eq_refl) as (-> & Hu1 & Hst1); destruct (IHHexec2 Hst1 H2 eq_refl) as (-> & Hu2 & Hst2); split; [reflexivity | split; [eapply cl_unch_trans; eassumption | exact Hst2]].
  - apply Bool.andb_true_iff in Hok as [H1 _]; exact (IHHexec Hst H1 eq_refl).
  - apply Bool.andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHexec Hst H1 eq_refl) | exact (IHHexec Hst H2 eq_refl)].
  - apply Bool.andb_true_iff in Hok as [H1 _]; exact (IHHexec Hst H1 eq_refl).
  - apply Bool.andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 Hst H1 eq_refl) as (-> & Hu1 & Hst1); destruct (IHHexec2 Hst1 H2 eq_refl) as (-> & Hu2 & Hst2); split; [reflexivity | split; [eapply cl_unch_trans; eassumption | exact Hst2]].
  - apply Bool.andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 Hst H1 eq_refl) as (-> & Hu1 & Hst1); destruct (IHHexec2 Hst1 H2 eq_refl) as (-> & Hu2 & Hst2); destruct (IHHexec3 Hst2 ltac:(cbn; rewrite H1, H2; reflexivity) eq_refl) as (-> & Hu3 & Hst3); split; [reflexivity | split; [eapply cl_unch_trans; [exact Hu1 | eapply cl_unch_trans; eassumption] | exact Hst3]].
Qed.

Theorem op_core70_apply_water_current_writes_only :
  forall lp b_save bm b_pool m b_step o_step t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAS.f_apply_water_current) [Vptr bm Ptrofs.zero; Vptr b_step o_step] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_step) m m'.
Proof.
  intros lp b_save bm b_pool m b_step o_step t m' vres H70 Habi Hfc; inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars MAS.f_apply_water_current] in Ha; inv Ha end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MAS.f_apply_water_current bind_parameter_temps create_undef_temps] in Hb; inv Hb end.
  lazymatch goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ => cbn [blocks_of_env empty_env PTree.elements Mem.free_list] in Hf; inv Hf end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MAS.f_apply_water_current) _ _ _ _ |- _ =>
    eapply (exec_awc_stmt_ok lp b_save bm b_pool b_step o_step) in Hx; [destruct Hx as (-> & Hu & _); exact (conj eq_refl Hu) | exact H70 | exact Habi | apply PTree.gss | vm_compute; reflexivity] end.
Qed.

(* 2. 70-TU `MAS.f_perform_water_full_step`: Exact Framing + 4-Case `py'` *)
Local Lemma wf_m_field_assign_frame :
  forall ge e le m bm fid ty ch ofs v t le' m' out,
    cenv_has_mario_step ge -> le ! MAS._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset ms_ce fid mario_state_members = OK (ofs, Full) ->
    access_mode ty = By_value ch -> 0 <= ofs <= 200 ->
    exec_stmt function_entry2 ge e le m (Sassign (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) fid ty) v) t le' m' out ->
    t = E0 /\ le' = le /\ out = Out_normal /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ ofs + size_chunk ch <= o) m m'.
Proof.
  intros ge e le m bm fid ty ch ofs v t le' m' out Hce Hlem Hfo Ham Hofs Hexec; inv Hexec.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| discriminate] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar MAS._m _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hlem in Ht; inv Ht end end end.
  lazymatch goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ |- _ => inv Hbf end) end.
  destruct Hce as ([co0 [Hco [Hmem Hfog]]] & _); change MAS._MarioState with MS._MarioState in *; rewrite Hco in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Hmem in *; rewrite (Hfog _ _ Hfo) in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has;
    [ lazymatch goal with Hx : access_mode _ = _ |- _ => rewrite Ham in Hx; inv Hx end;
      lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hs by (change Ptrofs.max_unsigned with 4294967295; lia); split; [reflexivity | split; [reflexivity | split; [reflexivity | eapply Mem.store_unchanged_on; [exact Hs | intros i Hi [Hne | [Hlo | Hhi]]; lia]]]] end
    | lazymatch goal with Hx : access_mode _ = _ |- _ => rewrite Ham in Hx; discriminate Hx end ] end.
Qed.

Local Lemma wf_tail_commit :
  forall ge b_cl b_fl bm le0 m0 py0 tr_t le_t m_t out_t s_ret tid_f,
    cenv_has_mario_step ge ->
    le0 ! MAS._m = Some (Vptr bm Ptrofs.zero) -> Mem.load Mfloat32 m0 bm 64 = Some (Vsingle py0) ->
    (s_ret = Sreturn (Some (Econst_int (Int.repr 2) tint)) \/ s_ret = Sreturn (Some (Econst_int (Int.repr 1) tint)) \/
     s_ret = Sifthenelse (Ebinop One (Etempvar MAS._wall (tptr (Tstruct MAS._Surface noattr))) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Sreturn (Some (Econst_int (Int.repr 4) tint))) (Sreturn (Some (Econst_int (Int.repr 0) tint)))) ->
    tid_f <> MAS._m ->
    exec_stmt function_entry2 ge
      (PTree.set MAS._floor (b_fl, tptr (Tstruct MAS._Surface noattr)) (PTree.set MAS._ceil (b_cl, tptr (Tstruct MAS._Surface noattr)) empty_env))
      le0 m0
      (Ssequence (Ssequence (Sset tid_f (Evar MAS._floor (tptr (Tstruct MAS._Surface noattr)))) (Sassign (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._floor (tptr (Tstruct MAS._Surface noattr))) (Etempvar tid_f (tptr (Tstruct MAS._Surface noattr)))))
        (Ssequence (Sassign (Efield (Ederef (Etempvar MAS._m (tptr (Tstruct MAS._MarioState noattr))) (Tstruct MAS._MarioState noattr)) MAS._floorHeight tfloat) (Etempvar MAS._floorHeight tfloat)) s_ret))
      tr_t le_t m_t out_t ->
    tr_t = E0 /\ Mem.load Mfloat32 m_t bm 64 = Some (Vsingle py0) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 104 \/ (108 <= o < 112) \/ 116 <= o) m0 m_t.
Proof.
  intros ge b_cl b_fl bm le0 m0 py0 tr_t le_t m_t out_t s_ret tid_f Hce Hlem0 Hpy0 Hsret Hne_tm Hxt.
  destruct ms_offsets_exact as (_&_&_&_&_&_&_&_&_&_&Hof_fl&_). destruct ms_offsets_quarter_exact as (Hof_fh&_).
  inv Hxt; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset tid_f _) _) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end].
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset tid_f _) _) _ _ _ Out_normal, H2 : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) s_ret) _ _ _ _ |- _ =>
    inv_sseq H1; inv_sseq H2; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset tid_f _) _ _ _ Out_normal, Ha1 : exec_stmt _ _ _ _ _ (Sassign (Efield _ MAS._floor _) _) _ _ _ Out_normal, Ha2 : exec_stmt _ _ _ _ _ (Sassign (Efield _ MAS._floorHeight _) _) _ _ _ Out_normal, Hr : exec_stmt _ _ _ _ _ s_ret _ _ _ _ |- _ =>
      inv Hs; destruct (wf_m_field_assign_frame _ _ _ _ bm MAS._floor (tptr (Tstruct MAS._Surface noattr)) Mptr 104 _ _ _ _ _ Hce ltac:(rewrite PTree.gso by exact (not_eq_sym Hne_tm); exact Hlem0) Hof_fl eq_refl ltac:(lia) Ha1) as (-> & -> & _ & Hu1);
      destruct (wf_m_field_assign_frame _ _ _ _ bm MAS._floorHeight tfloat Mfloat32 112 _ _ _ _ _ Hce ltac:(rewrite PTree.gso by exact (not_eq_sym Hne_tm); exact Hlem0) Hof_fh eq_refl ltac:(lia) Ha2) as (-> & -> & _ & Hu2);
      lazymatch type of Hu1 with Mem.unchanged_on _ ?m_in _ =>
      lazymatch type of Hu2 with Mem.unchanged_on _ _ ?m3 =>
      assert (Hm_ret : forall trR mR, exec_stmt function_entry2 ge (PTree.set MAS._floor (b_fl, tptr (Tstruct MAS._Surface noattr)) (PTree.set MAS._ceil (b_cl, tptr (Tstruct MAS._Surface noattr)) empty_env)) (PTree.set tid_f v le0) m3 s_ret trR le_t mR out_t -> trR = E0 /\ mR = m3)
        by (intros trR mR Hrr; destruct Hsret as [-> | [-> | ->]]; [inv Hrr; exact (conj eq_refl eq_refl) | inv Hrr; exact (conj eq_refl eq_refl) | inv Hrr; destruct b; lazymatch goal with Hrb : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hrb; exact (conj eq_refl eq_refl) end]);
      destruct (Hm_ret _ _ Hr) as [-> ->];
      assert (Hu12 : Mem.unchanged_on (fun b o => b <> bm \/ o < 104 \/ (108 <= o < 112) \/ 116 <= o) m_in m3)
        by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu1 | intros b o [Hne | [Hlo | [Hmid | Hhi]]] _; [left; exact Hne | right; left; exact Hlo | right; right; cbn [size_chunk Mptr Archi.ptr64]; lia | right; right; cbn [size_chunk Mptr Archi.ptr64]; lia]] | eapply cl_unch_weaken; [exact Hu2 | intros b o [Hne | [Hlo | [Hmid | Hhi]]] _; [left; exact Hne | right; left; lia | right; left; lia | right; right; cbn [size_chunk]; lia]]]);
      repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | split; [eapply Mem.load_unchanged_on; [exact Hu12 | intros i Hi; cbn [size_chunk] in Hi; right; left; lia | exact Hpy0] | exact Hu12]] end end end end.
Qed.

Local Lemma vfc_ret_single :
  forall ge m args t m' vres,
    eval_funcall function_entry2 ge m (Internal M.f_vec3f_find_ceil) args t m' vres ->
    exists f, vres = Vsingle f.
Proof.
  intros ge m args t m' vres Hfc; inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body M.f_vec3f_find_ceil) _ _ _ _ |- _ =>
    cbn [fn_body M.f_vec3f_find_ceil] in Hx; inv Hx;
    [ lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
    | lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ _ |- _ =>
        inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ _ |- _ =>
          inv_sseq H2; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end ] end.
  lazymatch goal with Hor : outcome_result_value _ _ _ _ |- _ => inv Hor end.
  lazymatch goal with Hcs : Cop.sem_cast ?vv _ (fn_return M.f_vec3f_find_ceil) _ = Some _ |- _ =>
    destruct vv; cbn [typeof fn_return M.f_vec3f_find_ceil Cop.sem_cast Cop.classify_cast tfloat] in Hcs; try discriminate Hcs; inv Hcs; eexists; reflexivity end.
Qed.

Local Ltac wf_inv_exprs :=
  repeat match goal with
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in He
  | He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | E : (PTree.set _ _ _) ! MAS._ceilHeight = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | E : (PTree.set _ _ _) ! MAS._floorHeight = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | E : (PTree.set _ _ _) ! MAS._nextPos = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | E : (PTree.set _ _ _) ! MAS._t'11 = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | Hbo : Cop.sem_binary_operation _ Osub (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith in Hbo; cbn in Hbo; inv Hbo
  | Hbo : Cop.sem_binary_operation _ Oge (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith in Hbo; cbn in Hbo; inv Hbo
  | Hbo : Cop.sem_binary_operation _ Olt (Vsingle _) _ (Vsingle _) _ _ = Some _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith in Hbo; cbn in Hbo; inv Hbo
  end.

Local Ltac wf_inv_casts :=
  repeat match goal with
  | Hcs : Cop.sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; inv Hcs
  | Hcs : Cop.sem_cast ?vv _ tfloat _ = Some _ |- _ => destruct vv; cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; try discriminate Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs
  end.

Definition wf_bm_preserved (ge : genv) (m : mem) (bm b_np : block) (b : block) (o : Z) : Prop :=
  Mem.valid_block m b /\ b <> b_np /\
  (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
  (b <> bm \/ o < 60 \/ (72 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o).

Theorem op_core70_water_full_step_exact :
  forall lp m bm b_np base_np b_nc py t m' vres,
    jrb_linked_full_70 lp -> Mem.valid_block m bm -> Mem.valid_block m b_np -> 0 <= base_np <= 1000 -> b_np <> bm ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some bm -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some b_np -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAS.f_perform_water_full_step) [Vptr bm Ptrofs.zero; Vptr b_np (Ptrofs.repr base_np)] t m' vres ->
    t = E0 /\ Mem.unchanged_on (wf_bm_preserved (globalenv lp) m bm b_np) m m' /\
    exists m_al1 m_al2 b_cl b_fl m_rwr m_ff m_vfc nx1 ny1 nz1 fl_h ceil_h py',
      Mem.alloc m 0 4 = (m_al1, b_cl) /\ Mem.alloc m_al1 0 4 = (m_al2, b_fl) /\
      (exists v_r, eval_funcall function_entry2 (globalenv lp) m_al2 (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))] E0 m_rwr v_r) /\
      Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1) /\ Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1) /\ Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) /\
      eval_funcall function_entry2 (globalenv lp) m_rwr (Internal SC.f_find_floor) [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] E0 m_ff (Vsingle fl_h) /\
      eval_funcall function_entry2 (globalenv lp) m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_np (Ptrofs.repr base_np); Vsingle fl_h; Vptr b_cl Ptrofs.zero] E0 m_vfc (Vsingle ceil_h) /\
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_np /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_ff /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      (py' = py \/ (py' = ny1 /\ Float32.cmp Cge (Float32.sub ceil_h ny1) CKS_F32_160 = true) \/ py' = Float32.sub ceil_h CKS_F32_160 \/ (py' = fl_h /\ Float32.cmp Clt (Float32.sub ceil_h fl_h) CKS_F32_160 = false)).
Proof.
  intros lp m bm b_np base_np b_nc py t m' vres H70 Hvb_bm Hvb_np Hbp Hnp_bm Hsym_nc Hbm_gl Hnp_gl Hpy Hfc.
  pose proof (jrb_full70_cenv_has_mario_step lp H70) as Hce.
  destruct (jrb_full70_resolves_sc_fns lp H70) as ((b_ff&Hsym_ff&Hfd_ff)&_).
  destruct (jrb_full70_resolves_mario_coll_fns lp H70) as ((b_rwr&Hsym_rwr&Hfd_rwr)&(b_vfc&Hsym_vfc&Hfd_vfc)).
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&(b_vc&Hsym_vc&Hfd_vc)&(b_vs&Hsym_vs&Hfd_vs)&_).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_ff, Hfd_rwr, Hfd_vfc, Hfd_vc, Hfd_vs.
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MAS.f_perform_water_full_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables (globalenv lp) empty_env m (fn_vars MAS.f_perform_water_full_step) e1 m1) by exact Hal;
    cbn [fn_vars MAS.f_perform_water_full_step] in Hal; inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2; lazymatch goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with Ha1 : Mem.alloc m 0 _ = (?ma1, ?b1_), Ha2 : Mem.alloc ?ma1 0 _ = (?ma2, ?b2_) |- _ =>
    rename ma1 into m_al1, ma2 into m_al2, b1_ into b_cl, b2_ into b_fl, Ha1 into Hal_cl, Ha2 into Hal_fl end; cbn [sizeof tptr Archi.ptr64] in Hal_cl, Hal_fl.
  assert (Hfr_cl : ~ Mem.valid_block m b_cl) by (eapply Mem.fresh_block_alloc; exact Hal_cl).
  assert (Hfr_fl : ~ Mem.valid_block m b_fl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]).
  assert (Hcl_ne_fl : b_cl <> b_fl) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_new_block; exact Hal_cl]).
  assert (Hbm_ncl : b_cl <> bm) by (intros ->; exact (Hfr_cl Hvb_bm)); assert (Hbm_nfl : b_fl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hnp_ncl : b_np <> b_cl) by (intros ->; exact (Hfr_cl Hvb_np)); assert (Hnp_nfl : b_np <> b_fl) by (intros ->; exact (Hfr_fl Hvb_np)).
  assert (Hu_al : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_al2) by (eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact Hal_cl | eapply Mem.alloc_unchanged_on; exact Hal_fl]).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MAS.f_perform_water_full_step) _ _ _ _ |- _ => cbn [fn_body MAS.f_perform_water_full_step] in Hx end.
  (* Step 1: wall = resolve_and_return_wall_collisions(nextPos, 10.0f, 110.0f) *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) (Sset MAS._wall _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset MAS._wall _)) _ _ _ Out_normal |- _ =>
    inv H1; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MAS._wall _) _ _ _ Out_normal |- _ =>
      inv Hc; inv Hs; sc_inv_e end end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._resolve_and_return_wall_collisions _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._resolve_and_return_wall_collisions with M._resolve_and_return_wall_collisions in Hs; rewrite Hsym_rwr in Hs; inv Hs end;
    rewrite Genv.find_funct_find_funct_ptr, Hfd_rwr in Hff; inv Hff end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 3 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end; sc_inv_e.
  repeat match goal with
  | E : (PTree.set _ _ _) ! MAS._nextPos = Some _ |- _ => sc_ptree_in E; inv E
  | He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | Hcs : Cop.sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs
  end.
  lazymatch goal with Hfw : eval_funcall _ _ m_al2 (Internal M.f_resolve_and_return_wall_collisions) _ _ ?mR ?vR |- _ =>
    destruct (op_core70_rwr_writes_only lp m_al2 b_np (Ptrofs.repr base_np) _ _ b_nc _ mR vR H70 Hsym_nc Hfw) as [-> Hu_rwr]; rename mR into m_rwr, Hfw into Hfc_rwr end.
  (* Step 2: floorHeight = find_floor(nextPos[0], nextPos[1], nextPos[2], &floor) *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset MAS._t'14 _) _) (Sset MAS._floorHeight _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Sset MAS._floorHeight _)) _ _ _ _ |- _ => inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'14 _) _) _ _ _ _ |- _ => inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'15 _) _) _ _ _ _ |- _ => inv_sseq H3; lazymatch goal with H4 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'16 _) _) _ _ _ _ |- _ => inv_sseq H4; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ (Sset MAS._floorHeight _)) _ _ _ Out_normal |- _ =>
    inv H1; [| lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'14 _) _) _ _ _ _ |- _ => inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'15 _) _) _ _ _ _ |- _ => inv_sseq H3; lazymatch goal with H4 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'16 _) _) _ _ _ _ |- _ => inv_sseq H4; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end end];
    lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'14 _) _) _ _ _ Out_normal, Hsf : exec_stmt _ _ _ _ _ (Sset MAS._floorHeight _) _ _ _ Out_normal |- _ =>
      inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'15 _) _) _ _ _ Out_normal |- _ => inv_sseq H3 end;
      lazymatch goal with H4 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'16 _) _) _ _ _ Out_normal |- _ => inv_sseq H4 end;
      lazymatch goal with Hs14 : exec_stmt _ _ _ _ _ (Sset MAS._t'14 _) _ _ _ Out_normal, Hs15 : exec_stmt _ _ _ _ _ (Sset MAS._t'15 _) _ _ _ Out_normal, Hs16 : exec_stmt _ _ _ _ _ (Sset MAS._t'16 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal |- _ =>
        inv Hs14; inv Hs15; inv Hs16; inv Hc; inv Hsf; sc_inv_e end end end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) _ _) tfloat) _ |- _ =>
      eapply (eval_expr_ptr_idx_load _ _ _ _ _ b_np base_np) in He; [| cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq]) | lia | lia]; cbn [Z.mul Z.add Pos.mul] in He; rewrite ?Z.add_0_r in He
  end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._find_floor _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._find_floor with SC._find_floor in Hs; rewrite Hsym_ff in Hs; inv Hs end;
    rewrite Genv.find_funct_find_funct_ptr, Hfd_ff in Hff; inv Hff end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end; sc_inv_e.
  lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MAS._floor _) _) _ |- _ =>
    inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._floor _) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! MAS._floor = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <-; clear E end end end.
  repeat match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | E : (set_opttemp _ _ _) ! _ = Some _ |- _ => cbn [set_opttemp] in E; sc_ptree_in E; injection E as <-; clear E
  | Hcs : Cop.sem_cast ?vv _ tfloat _ = Some _ |- _ => destruct vv; cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; try discriminate Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs
  end.
  lazymatch type of Hu_rwr with Mem.unchanged_on _ _ ?mR => try rename mR into m_rwr end;
  lazymatch goal with Hff : eval_funcall _ _ ?mR (Internal SC.f_find_floor) [Vsingle ?x1; Vsingle ?y1; Vsingle ?z1; Vptr b_fl Ptrofs.zero] _ ?mF ?vf |- _ =>
    destruct (op_core70_find_floor_writes_only lp mR _ _ _ b_fl Ptrofs.zero _ mF vf H70 Hff) as [-> Hu_ff]; rename mF into m_ff, x1 into nx1, y1 into ny1, z1 into nz1, Hff into Hfc_ff end.
  (* Step 3: ceilHeight = vec3f_find_ceil(nextPos, floorHeight, &ceil) *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some MAS._t'3) _ _) (Sset MAS._ceilHeight _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => inv H1; [lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end | lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MAS._t'3) _ _) (Sset MAS._ceilHeight _)) _ _ _ Out_normal |- _ =>
    inv H1; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MAS._ceilHeight _) _ _ _ Out_normal |- _ =>
      inv Hc; inv Hs; sc_inv_e end end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3f_find_ceil _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
    lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_find_ceil with M._vec3f_find_ceil in Hs; rewrite Hsym_vfc in Hs; inv Hs end;
    rewrite Genv.find_funct_find_funct_ptr, Hfd_vfc in Hff; inv Hff end.
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  do 3 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end; sc_inv_e.
  lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MAS._ceil _) _) _ |- _ =>
    inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MAS._ceil _) _ _ _ |- _ => inv Hl; lazymatch goal with E : _ ! MAS._ceil = _ |- _ => sc_ptree_in E; try discriminate E; injection E as <-; clear E end end end.
  repeat match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ => sc_ptree_in E; injection E as <-; clear E
  | E : (set_opttemp _ _ _) ! _ = Some _ |- _ => cbn [set_opttemp] in E; sc_ptree_in E; injection E as <-; clear E
  | Hcs : Cop.sem_cast ?vv _ tfloat _ = Some _ |- _ => destruct vv; cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hcs; try discriminate Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tptr Archi.ptr64] in Hcs; inv Hcs
  end.
  lazymatch type of Hu_rwr with Mem.unchanged_on _ _ ?mR => try rename mR into m_rwr end;
  lazymatch type of Hu_ff with Mem.unchanged_on _ _ ?mF => try rename mF into m_ff end;
  assert (Hvb_np_rwr : Mem.valid_block m_rwr b_np) by (eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_np]]]).
  assert (Hvb_np_ff : Mem.valid_block m_ff b_np) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_np_rwr]).
  assert (Hu_m_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_np /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_ff).
  { eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al | intros ? ? [Hv _] _; exact Hv] |]; eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_rwr | intros b _ (Hv & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]] | split; [exact Hne | intros ->; exact (proj1 (Hgl _ Hsym_nc) eq_refl)]]] | eapply cl_unch_weaken; [exact Hu_ff | intros b _ (Hv & _ & Hgl) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]] | split; [intros ->; exact (Hfr_fl Hv) | exact Hgl]]]]. }
  lazymatch goal with L0 : Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1), L1 : Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1), L2 : Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) |- _ =>
    assert (L0f : Mem.loadv Mfloat32 m_ff (Vptr b_np (Ptrofs.repr base_np)) = Some (Vsingle nx1)) by (cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]] | exact L0]);
    assert (L2f : Mem.loadv Mfloat32 m_ff (Vptr b_np (Ptrofs.add (Ptrofs.repr base_np) (Ptrofs.repr 8))) = Some (Vsingle nz1)) by (cbn [Mem.loadv]; unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr base_np), (Ptrofs.unsigned_repr 8), (Ptrofs.unsigned_repr (base_np + 8)) by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]] | exact L2]) end.
  lazymatch goal with Hfv : eval_funcall _ _ m_ff (Internal OpCoreSurfCollA.M.f_vec3f_find_ceil) [Vptr b_np (Ptrofs.repr base_np); Vsingle ?flh; Vptr b_cl Ptrofs.zero] _ ?mV ?vc |- _ =>
    destruct (op_core70_vec3f_find_ceil lp m_ff b_np (Ptrofs.repr base_np) flh b_cl Ptrofs.zero nx1 nz1 _ mV vc H70 Hvb_np_ff L0f L2f Hfv) as (b_fil & mA_v & mB_v & Hfr_fil & HA_v & Hfc_c & HF_v);
    destruct (op_core70_find_ceil_writes_only lp mA_v _ _ _ b_cl Ptrofs.zero _ mB_v vc H70 Hfc_c) as [-> Hu_c];
    assert (Hu_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> b_cl /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m_ff mV)
      by (eapply free_one_fresh_unchanged_gen; [intros ? ? [Hv _]; exact Hv | exact Hfr_fil | exact HA_v | eapply cl_unch_weaken; [exact Hu_c | intros b _ (Hv & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact HA_v | exact Hv] | split; [exact Hne | exact Hgl]]] | exact HF_v]);
    rename flh into fl_h, mV into m_vfc, Hfv into Hfc_vfc end.
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_np /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_vfc).
  { eapply cl_unch_trans; [exact Hu_m_ff | eapply cl_unch_weaken; [exact Hu_vfc | intros b _ (Hv & Hne & Hgl) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_ff | exact Hv] | split; [intros ->; exact (Hfr_cl Hv) | intros id Hs; exact (proj1 (Hgl id Hs))]]]]. }
  assert (Hu_al2_vfc : Mem.unchanged_on (wf_bm_preserved (globalenv lp) m bm b_np) m_al2 m_vfc).
  { eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_rwr | intros b _ (Hv & Hne & Hgl & _) _; split; [eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]] | split; [exact Hne | intros ->; exact (proj1 (Hgl _ Hsym_nc) eq_refl)]]] |]; eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_ff | intros b _ (Hv & _ & Hgl & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_rwr | eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]] | split; [intros ->; exact (Hfr_fl Hv) | exact Hgl]]] | eapply cl_unch_weaken; [exact Hu_vfc | intros b _ (Hv & _ & Hgl & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_ff | exact Hv] | split; [intros ->; exact (Hfr_cl Hv) | intros id Hs; exact (proj1 (Hgl id Hs))]]]]. }
  (* Helper for closing all 5 exit paths cleanly *)
  assert (Hclose : forall m_end py' ch,
    Mem.unchanged_on (wf_bm_preserved (globalenv lp) m bm b_np) m_vfc m_end ->
    Mem.free_list m_end (blocks_of_env (globalenv lp) (PTree.set MAS._floor (b_fl, tptr (Tstruct MAS._Surface noattr)) (PTree.set MAS._ceil (b_cl, tptr (Tstruct MAS._Surface noattr)) empty_env))) = Some m' ->
    Mem.load Mfloat32 m_end bm 64 = Some (Vsingle py') ->
    (py' = py \/ (py' = ny1 /\ Float32.cmp Cge (Float32.sub ch ny1) CKS_F32_160 = true) \/ py' = Float32.sub ch CKS_F32_160 \/ (py' = fl_h /\ Float32.cmp Clt (Float32.sub ch fl_h) CKS_F32_160 = false)) ->
    eval_funcall function_entry2 (globalenv lp) m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_np (Ptrofs.repr base_np); Vsingle fl_h; Vptr b_cl Ptrofs.zero] E0 m_vfc (Vsingle ch) ->
    Mem.unchanged_on (wf_bm_preserved (globalenv lp) m bm b_np) m m' /\
    exists m_a1 m_a2 b_c b_f m_r m_f m_v x1 y1 z1 fh ch0 py0,
      Mem.alloc m 0 4 = (m_a1, b_c) /\ Mem.alloc m_a1 0 4 = (m_a2, b_f) /\
      (exists v_r, eval_funcall function_entry2 (globalenv lp) m_a2 (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))] E0 m_r v_r) /\
      Mem.load Mfloat32 m_r b_np base_np = Some (Vsingle x1) /\ Mem.load Mfloat32 m_r b_np (base_np + 4) = Some (Vsingle y1) /\ Mem.load Mfloat32 m_r b_np (base_np + 8) = Some (Vsingle z1) /\
      eval_funcall function_entry2 (globalenv lp) m_r (Internal SC.f_find_floor) [Vsingle x1; Vsingle y1; Vsingle z1; Vptr b_f Ptrofs.zero] E0 m_f (Vsingle fh) /\
      eval_funcall function_entry2 (globalenv lp) m_f (Internal M.f_vec3f_find_ceil) [Vptr b_np (Ptrofs.repr base_np); Vsingle fh; Vptr b_c Ptrofs.zero] E0 m_v (Vsingle ch0) /\
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_np /\ (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m_f /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py0) /\
      (py0 = py \/ (py0 = y1 /\ Float32.cmp Cge (Float32.sub ch0 y1) CKS_F32_160 = true) \/ py0 = Float32.sub ch0 CKS_F32_160 \/ (py0 = fh /\ Float32.cmp Clt (Float32.sub ch0 fh) CKS_F32_160 = false))).
  { intros m_end py' ch Hu_e Hfr_e Lpy_e Hdisj Hfc_v'; split.
    - eapply core70_alloc_free_fresh_unch; [intros ? ? [Hv _]; exact Hv | exact Hal_c | eapply cl_unch_trans; [exact Hu_al2_vfc | exact Hu_e] | exact Hfr_e].
    - assert (Lpy' : Mem.load Mfloat32 m' bm 64 = Some (Vsingle py')).
      { eapply Mem.load_unchanged_on with (P := fun b _ => b = bm); [| intros; reflexivity | exact Lpy_e]; eapply free_list_unchanged_on_pred; [exact Hfr_e |].
        intros b lo hi Hin o _ ->; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin; destruct Hin as [[id [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq; apply PTree.elements_complete in Hin_e.
        destruct (Pos.eq_dec id MAS._floor) as [-> | Hn1]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hbm_nfl eq_refl) | rewrite PTree.gso in Hin_e by exact Hn1; destruct (Pos.eq_dec id MAS._ceil) as [-> | Hn2]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hbm_ncl eq_refl) | rewrite PTree.gso in Hin_e by exact Hn2; rewrite PTree.gempty in Hin_e; discriminate Hin_e]]. }
      exists m_al1, m_al2, b_cl, b_fl, m_rwr, m_ff, m_vfc, nx1, ny1, nz1, fl_h, ch, py';
      split; [exact Hal_cl | split; [exact Hal_fl | split; [eexists; exact Hfc_rwr | split; [assumption | split; [assumption | split; [assumption | split; [exact Hfc_ff | split; [exact Hfc_v' | split; [exact Hu_m_ff | split; [exact Lpy' | exact Hdisj]]]]]]]]]]. }
  assert (Hpy_vfc : Mem.load Mfloat32 m_vfc bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hnp_bm) | exact Hbm_gl]] | exact Hpy]).
  assert (Hvb_bm_vfc : Mem.valid_block m_vfc bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hvb_bm]).
  assert (Hvb_np_vfc : Mem.valid_block m_vfc b_np) by (eapply Mem.valid_block_unchanged_on; [exact Hu_vfc | exact Hvb_np_ff]).
  (* Tail commit helper is wf_tail_commit above. *)
  destruct (vfc_ret_single _ _ _ _ _ _ Hfc_vfc) as [ceil_h ->].
  (* Step 4: if (floor == NULL) return 3; *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ (Sreturn _) Sskip)) _) _ _ _ _ |- _ => inv Hsq end.
  2: (lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ (Sreturn _) Sskip)) _ _ _ _ |- _ =>
        inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'13 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
          inv Hs; inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; contradiction end] end end;
      repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [apply cl_unch_refl | eassumption | exact Hpy_vfc | left; reflexivity | exact Hfc_vfc]]).
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'13 _) (Sifthenelse _ (Sreturn _) Sskip)) _ _ _ Out_normal |- _ =>
    inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'13 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
      inv Hs; inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end] end end.
  (* Step 5: nextPos[1] >= floorHeight branch *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'4 _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
    inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'4 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi; destruct b end end.
  - (* Branch A: nextPos[1] >= floorHeight *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ => inv Hsq end.
    + (* A2: ceilHeight - nextPos[1] < 160 -> check ceilHeight - floorHeight < 160 or vec3f_set(..., ceilHeight - 160, ...) *)
      lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
        inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'11 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
          inv Hs; inv Hi; destruct b; [exfalso; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ Out_normal |- _ =>
            inv Hb; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
            lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'12 _) _) _) _ _ _ Out_normal |- _ =>
              inv H2; [lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) (Sifthenelse _ (Sreturn _) (Sreturn _))) _ _ _ Out_normal |- _ => inv_sseq H3; lazymatch goal with H4 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) (Sreturn _)) _ _ _ Out_normal |- _ => inv H4; destruct b; lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end end end | congruence] end end
          | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end] end end.
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ => inv Hsq end.
      * (* A2a: vec3f_set(m->pos, nextPos[0], ceilHeight - 160, nextPos[2]) *)
        lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
          inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end] end.
        lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'9 _) _) _) _ _ _ _ |- _ =>
          inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'9 _) _) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'10 _) _) _ _ _ _ |- _ => inv_sseq H2; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end] end.
        lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'9 _) _) _ _ _ Out_normal |- _ =>
          inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'10 _) _) _ _ _ Out_normal |- _ => inv_sseq H2 end;
          lazymatch goal with Hs9 : exec_stmt _ _ _ _ _ (Sset MAS._t'9 _) _ _ _ Out_normal, Hs10 : exec_stmt _ _ _ _ _ (Sset MAS._t'10 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hs9; inv Hs10; inv Hc end end.
        lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3f_set _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
          inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
          lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_set with MU._vec3f_set in Hs; rewrite Hsym_vs in Hs; inv Hs end;
          rewrite Genv.find_funct_find_funct_ptr, Hfd_vs in Hff; inv Hff end.
        lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
        do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
        lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
          change MAS._m with MS._m in He; change MAS._MarioState with MS._MarioState in He; change MAS._pos with MS._pos in He;
          eapply (sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | change MS._m with MAS._m; cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq])] end.
        wf_inv_exprs; wf_inv_casts.
        lazymatch goal with Hfs : eval_funcall _ _ ?mv (Internal MU.f_vec3f_set) [Vptr bm (Ptrofs.repr 60); Vsingle ?sx0; Vsingle ?sy0; Vsingle ?sz0] _ ?mS _ |- _ =>
          change (Float32.of_bits (Int.repr 1126170624)) with CKS_F32_160 in Hfs;
          destruct (OpClightKinematicSteps.ocs_vec3f_set_range _ mv bm 60 sx0 sy0 sz0 _ mS _ Hvb_bm_vfc ltac:(lia) Hfs) as (-> & HuS & _ & LpyS & _); cbn [Z.add] in LpyS end.
        lazymatch goal with Htl : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'8 _) _) _) _ _ _ _ |- _ =>
          eapply wf_tail_commit in Htl; [destruct Htl as (-> & LpyT & HuT) | exact Hce | cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq]) | exact LpyS | left; reflexivity | cl_ident_neq] end.
        repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuS | intros b o (Hv & _ & _ & Hbm) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hv] | destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; right; lia | right; right; lia | right; right; lia]]] | eapply cl_unch_weaken; [exact HuT | intros b o (_ & _ & _ & Hbm) _; destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]]] | eassumption | exact LpyT | right; right; left; reflexivity | exact Hfc_vfc]].
      * (* A2b: ceilHeight - floorHeight < 160 -> return 3 *)
        lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ _ |- _ =>
          inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; contradiction end] end;
        repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [apply cl_unch_refl | eassumption | exact Hpy_vfc | left; reflexivity | exact Hfc_vfc]].
    + (* A1: ceilHeight - nextPos[1] >= 160 -> vec3f_copy(m->pos, nextPos) *)
      lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'11 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
        inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MAS._t'11 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
          inv Hs; inv Hi; destruct b; [| lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; contradiction end] end end.
      lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MAS._nextPos _) _ _) tfloat) _ |- _ =>
        eapply (eval_expr_ptr_idx_load _ _ _ _ _ b_np base_np) in He; [| cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq]) | lia | lia]; cbn [Z.mul Z.add Pos.mul] in He;
        lazymatch type of Hu_m_vfc with Mem.unchanged_on _ _ ?mv =>
        lazymatch goal with L1 : Mem.load Mfloat32 _ b_np (base_np + 4) = Some (Vsingle ny1) |- _ =>
          assert (L1v : Mem.load Mfloat32 mv b_np (base_np + 4) = Some (Vsingle ny1)) by (eapply Mem.load_unchanged_on with (P := fun b _ => b = b_np); [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_ff | intros b o -> _; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]]] | eapply cl_unch_weaken; [exact Hu_vfc | intros b o -> _; split; [exact Hvb_np_ff | split; [exact Hnp_ncl | intros id Hs; exact (proj1 (Hnp_gl id Hs))]]]] | intros; reflexivity | exact L1]);
          rewrite L1v in He; inv He end end end.
      wf_inv_exprs;
      lazymatch goal with Hbv : Cop.bool_val (Val.of_bool (Float32.cmp Cge (Float32.sub ceil_h ny1) _)) _ _ = Some true |- _ => change (Float32.of_bits (Int.repr 1126170624)) with CKS_F32_160 in Hbv; unfold Val.of_bool in Hbv; destruct (Float32.cmp Cge (Float32.sub ceil_h ny1) CKS_F32_160) eqn:Hge160; [| cbn in Hbv; discriminate Hbv] end.
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
        inv Hsq; [| lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
        lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hc end end.
      lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3f_copy _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
        inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
        lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_copy with MU._vec3f_copy in Hs; rewrite Hsym_vc in Hs; inv Hs end;
        rewrite Genv.find_funct_find_funct_ptr, Hfd_vc in Hff; inv Hff end.
      lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
      do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
      lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
        change MAS._m with MS._m in He; change MAS._MarioState with MS._MarioState in He; change MAS._pos with MS._pos in He;
        eapply (sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | change MS._m with MAS._m; cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq])] end.
      wf_inv_exprs; wf_inv_casts.
      lazymatch type of Hu_m_vfc with Mem.unchanged_on _ _ ?mv =>
      assert (L0v : Mem.load Mfloat32 mv b_np base_np = Some (Vsingle nx1)) by (eapply Mem.load_unchanged_on with (P := fun b _ => b = b_np); [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_ff | intros b o -> _; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]]] | eapply cl_unch_weaken; [exact Hu_vfc | intros b o -> _; split; [exact Hvb_np_ff | split; [exact Hnp_ncl | intros id Hs; exact (proj1 (Hnp_gl id Hs))]]]] | intros; reflexivity | eassumption]);
      assert (L2v : Mem.load Mfloat32 mv b_np (base_np + 8) = Some (Vsingle nz1)) by (eapply Mem.load_unchanged_on with (P := fun b _ => b = b_np); [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_ff | intros b o -> _; split; [exact Hvb_np_rwr | split; [exact Hnp_nfl | exact Hnp_gl]]] | eapply cl_unch_weaken; [exact Hu_vfc | intros b o -> _; split; [exact Hvb_np_ff | split; [exact Hnp_ncl | intros id Hs; exact (proj1 (Hnp_gl id Hs))]]]] | intros; reflexivity | eassumption]);
      lazymatch goal with Hfc_cp : eval_funcall _ _ mv (Internal MU.f_vec3f_copy) _ _ ?mC _ |- _ =>
        destruct (OpClightAirQStepBody.ocs_vec3f_copy_range _ mv bm 60 b_np base_np nx1 ny1 nz1 _ mC _ (not_eq_sym Hnp_bm) Hvb_bm_vfc ltac:(lia) Hbp L0v L1v L2v Hfc_cp) as (-> & HuC & _ & LpyC & _); cbn [Z.add] in LpyC end end.
      lazymatch goal with Htl : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'12 _) _) _) _ _ _ _ |- _ =>
        eapply wf_tail_commit in Htl; [destruct Htl as (-> & LpyT & HuT) | exact Hce | cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq]) | exact LpyC | right; right; reflexivity | cl_ident_neq] end.
      repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuC | intros b o (Hv & _ & _ & Hbm) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hv] | destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; right; lia | right; right; lia | right; right; lia]]] | eapply cl_unch_weaken; [exact HuT | intros b o (_ & _ & _ & Hbm) _; destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]]] | eassumption | exact LpyT | right; left; exact (conj eq_refl Hge160) | exact Hfc_vfc]].
  - (* Branch B: nextPos[1] < floorHeight *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ => inv Hsq end.
    + (* B1: ceilHeight - floorHeight >= 160 -> vec3f_set(m->pos, nextPos[0], floorHeight, nextPos[2]) *)
      lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end] end.
      wf_inv_exprs;
      lazymatch goal with Hbv : Cop.bool_val (Val.of_bool (Float32.cmp Clt (Float32.sub ceil_h fl_h) _)) _ _ = Some false |- _ => change (Float32.of_bits (Int.repr 1126170624)) with CKS_F32_160 in Hbv; unfold Val.of_bool in Hbv; destruct (Float32.cmp Clt (Float32.sub ceil_h fl_h) CKS_F32_160) eqn:Hlt160; [cbn in Hbv; discriminate Hbv |] end.
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'6 _) _) _) _ _ _ _ |- _ =>
        inv Hsq; [| lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'6 _) _) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'7 _) _) _ _ _ _ |- _ => inv_sseq H2; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end end end] end.
      lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'6 _) _) _ _ _ Out_normal |- _ =>
        inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MAS._t'7 _) _) _ _ _ Out_normal |- _ => inv_sseq H2 end;
        lazymatch goal with Hs6 : exec_stmt _ _ _ _ _ (Sset MAS._t'6 _) _ _ _ Out_normal, Hs7 : exec_stmt _ _ _ _ _ (Sset MAS._t'7 _) _ _ _ Out_normal, Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hs6; inv Hs7; inv Hc end end.
      lazymatch goal with Hf : eval_expr _ _ _ _ (Evar MAS._vec3f_set _) _, Hff : Genv.find_funct _ _ = Some _ |- _ =>
        inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! _ = Some _ |- _ => sc_ptree_in E; discriminate E end |] end;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode] in Hm; discriminate Hm end) end;
        lazymatch goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => change MAS._vec3f_set with MU._vec3f_set in Hs; rewrite Hsym_vs in Hs; inv Hs end;
        rewrite Genv.find_funct_find_funct_ptr, Hfd_vs in Hff; inv Hff end.
      lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
      do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
      lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MAS._m _) _) MAS._pos _) _ |- _ =>
        change MAS._m with MS._m in He; change MAS._MarioState with MS._MarioState in He; change MAS._pos with MS._pos in He;
        eapply (sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | change MS._m with MAS._m; cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq])] end.
      wf_inv_exprs; wf_inv_casts.
      lazymatch goal with Hfs : eval_funcall _ _ ?mv (Internal MU.f_vec3f_set) [Vptr bm (Ptrofs.repr 60); Vsingle ?sx0; Vsingle ?sy0; Vsingle ?sz0] _ ?mS _ |- _ =>
        destruct (OpClightKinematicSteps.ocs_vec3f_set_range _ mv bm 60 sx0 sy0 sz0 _ mS _ Hvb_bm_vfc ltac:(lia) Hfs) as (-> & HuS & _ & LpyS & _); cbn [Z.add] in LpyS end.
      lazymatch goal with Htl : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MAS._t'5 _) _) _) _ _ _ _ |- _ =>
        eapply wf_tail_commit in Htl; [destruct Htl as (-> & LpyT & HuT) | exact Hce | cbn [set_opttemp]; repeat (first [apply PTree.gss | rewrite PTree.gso by cl_ident_neq]) | exact LpyS | right; left; reflexivity | cl_ident_neq] end.
      repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [eapply cl_unch_trans; [eapply cl_unch_weaken; [exact HuS | intros b o (Hv & _ & _ & Hbm) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hv] | destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; right; lia | right; right; lia | right; right; lia]]] | eapply cl_unch_weaken; [exact HuT | intros b o (_ & _ & _ & Hbm) _; destruct Hbm as [Hne | [Hlo | [Hmid | [Hmid2 | Hhi]]]]; [left; exact Hne | right; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]]] | eassumption | exact LpyT | right; right; right; exact (conj eq_refl Hlt160) | exact Hfc_vfc]].
    + (* B2: ceilHeight - floorHeight < 160 -> return 3 *)
      lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) (Sreturn _) Sskip) _ _ _ _ |- _ =>
        inv Hi; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | lazymatch goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; contradiction end] end;
      repeat first [rewrite E0_left | rewrite E0_right]; split; [reflexivity | eapply Hclose; [apply cl_unch_refl | eassumption | exact Hpy_vfc | left; reflexivity | exact Hfc_vfc]].
Qed.
