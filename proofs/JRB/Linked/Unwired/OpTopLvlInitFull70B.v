(* OpTopLvlInitFull70B.v -- 70-TU ClightBigstep closures for all branches of *)
(* `lvl_init_or_update`, `init_level`, `play_mode_*`, `level_set_transition`,*)
(* `initiate_delayed_warp`, `check_instant_warp`, and 70-TU JRB entry spawn. *)
From Coq Require Import Bool ZArith Reals List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_update area object_list_processor jrb_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpUnified0xAInvariant OpJRBEntryAndWarps
  OpTopLvlInitUpdateStep OpTopLvlInitFull70A OpTopActionClosureRawA.
Local Open Scope Z_scope.

(* 1. Compact ClightBigstep Inversion Helpers *)
Local Lemma b_seq_n : forall fe (ge : genv) e le m s1 s2 t le' m' out,
  exec_stmt fe ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 o1, exec_stmt fe ge e le m s1 t1 le1 m1 o1 -> o1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt fe ge e le m s1 t1 le1 m1 Out_normal /\ exec_stmt fe ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof. intros ? ? ? ? ? ? ? ? ? ? ? H Hn; inv H; [do 4 eexists; repeat split; eassumption | specialize (Hn _ _ _ _ ltac:(eassumption)); subst; contradiction]. Qed.
Local Lemma b_sset_inv : forall fe (ge : genv) e le m id a t le' m' out,
  exec_stmt fe ge e le m (Sset id a) t le' m' out ->
  exists v, eval_expr ge e le m a v /\ t = E0 /\ le' = PTree.set id v le /\ m' = m /\ out = Out_normal.
Proof. intros; inv H; eexists; repeat split; eauto. Qed.
Local Lemma b_ev_tmp : forall (ge : genv) e le m id ty v, eval_expr ge e le m (Etempvar id ty) v -> le ! id = Some v.
Proof. intros; inv H; [assumption | inv H0]. Qed.
Local Lemma b_ev_int : forall (ge : genv) e le m i ty v, eval_expr ge e le m (Econst_int i ty) v -> v = Vint i.
Proof. intros; inv H; [reflexivity | inv H0]. Qed.
Local Lemma b_ev_fn : forall (ge : genv) le m id ty b vf,
  Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge empty_env le m (Evar id ty) vf -> vf = Vptr b Ptrofs.zero.
Proof.
  intros ge le m id ty b vf Hs (ps & r & cc & ->) He; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
              | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Local Lemma b_ev_gld : forall (ge : genv) le m id ty ch b v,
  Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  eval_expr ge empty_env le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge le m id ty ch b v Hs Ham He; inv He.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
            | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; cbn in *; try rewrite Ham in *; try discriminate;
    match goal with Hm : Mem.load _ _ _ _ = Some _ |- _ =>
      rewrite Ptrofs.unsigned_zero in Hm; match goal with E : By_value _ = By_value _ |- _ => inv E end; exact Hm end end.
Qed.
Local Lemma b_sw_s16 : forall i n, Cop.sem_switch_arg (Vint i) tshort = Some n -> n = Int.unsigned i.
Proof. intros i n H; unfold Cop.sem_switch_arg in H; cbn in H; inv H; reflexivity. Qed.
Local Lemma b_sassign_gvar : forall fe (ge : genv) le m id ty rhs ch b t le' m' out,
  Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  exec_stmt fe ge empty_env le m (Sassign (Evar id ty) rhs) t le' m' out ->
  exists v v2, eval_expr ge empty_env le m rhs v /\ Cop.sem_cast v (typeof rhs) ty m = Some v2 /\
    Mem.store ch m b 0 v2 = Some m' /\ t = E0 /\ le' = le /\ out = Out_normal.
Proof.
  intros fe ge le m id ty rhs ch b t le' m' out Hs Ham H; inv H.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
            | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; unfold Mem.storev in *; cbn in *; try rewrite Ham in *; try discriminate;
    match goal with E : By_value _ = By_value _ |- _ => inv E end;
    match goal with Hm : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm; eexists _, _; repeat split; eauto end end.
Qed.
Local Ltac b_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Lemma b_sw_arm_br : forall fe (ge : genv) e le m n ls s_arm t le' m' out,
  (exists r, select_switch n ls = LScons (Some n) (Ssequence s_arm Sbreak) r) ->
  exec_stmt fe ge e le m (seq_of_labeled_statement (select_switch n ls)) t le' m' out ->
  (forall t1 le1 m1 o1, exec_stmt fe ge e le m s_arm t1 le1 m1 o1 -> o1 = Out_normal) ->
  exec_stmt fe ge e le m s_arm t le' m' Out_normal /\ out = Out_break.
Proof.
  intros fe ge e le m n ls s_arm t le' m' out [r Hs] Hexec Hn; rewrite Hs in Hexec; cbn [seq_of_labeled_statement] in Hexec; inv Hexec.
  - exfalso; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence s_arm Sbreak) _ _ _ _ |- _ =>
      inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end
              | match goal with Hsa : exec_stmt _ _ _ _ _ s_arm _ _ _ _ |- _ => specialize (Hn _ _ _ _ Hsa); subst; contradiction end] end.
  - lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence s_arm Sbreak) _ _ _ _ |- _ =>
      inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; rewrite E0_right; split; [assumption | reflexivity] end
              | match goal with Hsa : exec_stmt _ _ _ _ _ s_arm _ _ _ _ |- _ => specialize (Hn _ _ _ _ Hsa); subst; contradiction end] end.
Qed.
Local Ltac b_step_arm Hsel :=
  eapply b_sw_arm_br in Hsel; [| eexists; vm_compute; reflexivity
   | intros ? ? ? ? Hc; eapply b_seq_n in Hc; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity];
     destruct Hc as (? & ? & ? & ? & _ & Hss & _); inv Hss; reflexivity].
Local Ltac b_res lo := eapply linkorder_resolves_funct; [exact lo | vm_compute; reflexivity].

(* 2. 70-TU Lifted `OpJRBEntryAndWarps` -> `lu_a1_active_inv` & Controller *)
Theorem op_full70_entry_and_warps_defs :
  forall lp, jrb_linked_full_70 lp ->
    (exists b, Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry)) /\
    resolves_lp lp mario._init_mario (Internal mario.f_init_mario) /\
    resolves_lp lp mario._init_mario_from_save_file (Internal mario.f_init_mario_from_save_file) /\
    resolves_lp lp level_update._init_mario_after_warp (Internal level_update.f_init_mario_after_warp) /\
    resolves_lp lp level_update._set_mario_initial_action (Internal level_update.f_set_mario_initial_action).
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo).
  pose proof (jrb_core_LO_jrb_script lc Hc) as Ljs; pose proof (jrb_core_LO_mario lc Hc) as Lm; pose proof (jrb_core_LO_level_update lc Hc) as Llu.
  split; [eapply linkorder_resolves_gvar_definite; [exact (linkorder_trans _ _ _ Ljs Hlo) | vm_compute; reflexivity | reflexivity] |].
  split; [b_res (linkorder_trans _ _ _ Lm Hlo) | split; [b_res (linkorder_trans _ _ _ Lm Hlo) |
          split; [b_res (linkorder_trans _ _ _ Llu Hlo) | b_res (linkorder_trans _ _ _ Llu Hlo)]]].
Qed.

Theorem op_full70_jrb_entry_establishes_a1_active :
  forall b_crs b_area b_bm b_pool b_ctrl b_save m0 py act_z omobj istat,
    (py = 2126 \/ py = 1126) ->
    (act_z = c_ACT_SPAWN_SPIN_AIRBORNE_Z \/ act_z = c_ACT_IDLE_Z \/ act_z = c_ACT_WATER_IDLE_Z) ->
    b_pool <> b_bm -> b_pool <> b_ctrl -> b_pool <> b_save ->
    Mem.load Mint32 m0 b_bm 12 = Some (Vint (Int.repr act_z)) ->
    Mem.load Mfloat32 m0 b_bm 60 = Some (Vsingle (f32_of_Z (-6750))) ->
    Mem.load Mfloat32 m0 b_bm 64 = Some (Vsingle (f32_of_Z py)) ->
    Mem.load Mfloat32 m0 b_bm 68 = Some (Vsingle (f32_of_Z 1482)) ->
    Mem.load Mfloat32 m0 b_bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 b_bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 b_bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 b_bm 84 = Some (Vsingle ZERO_F32) ->
    Mem.load Mptr m0 b_bm 136 = Some (Vptr b_pool omobj) ->
    Mem.load Mptr m0 b_bm 156 = Some (Vptr b_ctrl Ptrofs.zero) ->
    Mem.load Mint32 m0 b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint istat) ->
    Int.and istat (Int.repr 19) = Int.zero ->
    spec_all4_jrb_star3_bit0 b_save m0 ->
    lu_a1_active_inv b_crs b_area b_bm b_pool b_ctrl b_save m0 /\
    Mem.load Mptr m0 b_bm 156 = Some (Vptr b_ctrl Ptrofs.zero).
Proof.
  intros b_crs b_area b_bm b_pool b_ctrl b_save m0 py act_z omobj istat
         Hpy Hact Hnbm Hnct Hnsv Hla Hlx Hly Hlz Hlvx Hlvy Hlvz Hlfv Hmo Hmc His Han Hst3.
  split; [| exact Hmc]. intros _ _.
  destruct set_mario_initial_action_spin_cases_exact as (_ & HinS & HinI & HinW).
  assert (HR : R_noA_JRB (Int.repr act_z))
    by (unfold R_noA_JRB; destruct Hact as [-> | [-> | ->]];
        [change (Int.unsigned (Int.repr c_ACT_SPAWN_SPIN_AIRBORNE_Z)) with c_ACT_SPAWN_SPIN_AIRBORNE_Z; exact HinS
        | change (Int.unsigned (Int.repr c_ACT_IDLE_Z)) with c_ACT_IDLE_Z; exact HinI
        | change (Int.unsigned (Int.repr c_ACT_WATER_IDLE_Z)) with c_ACT_WATER_IDLE_Z; exact HinW]).
  split; [exists (Int.repr act_z); split; [exact Hla | left; exact HR] |].
  split; [exists (f32_of_Z py); split; [exact Hly | destruct Hpy as [-> | ->]; vm_compute; reflexivity] |].
  split; [exists b_pool, omobj, istat; repeat split; try assumption; reflexivity |].
  exists (mkJRBUnifiedState m0 (Int.repr act_z) (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)
            ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OutdoorsBay 4%R); split; [reflexivity |].
  intros fi cp Hfi Hcp.
  exact (jrb_unified_strong_implies_weak b_bm b_save (112 * fi + 56 * cp + 14) _
           (jrb_any_valid_entry_satisfies_strong_invariant b_bm b_save (112 * fi + 56 * cp + 14) m0 py act_z
              Hpy Hact Hla Hlx Hly Hlz Hlvx Hlvy Hlvz Hlfv (Hst3 fi cp Hfi Hcp))).
Qed.

(* 3. Generalized 3-Way `lvl_init_or_update` Dispatch (ANY `unused : val`) *)
Theorem op_full70_lvl_init_or_update_dispatch_any :
  forall lp io_arg (unused : val) m t m' vres,
    jrb_linked_full_70 lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_lvl_init_or_update) [Vint io_arg; unused] t m' vres ->
    (Int.unsigned io_arg = 0 /\ exists v_init, eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_init_level) nil t m' v_init /\ Cop.sem_cast v_init tint tint m' = Some vres) \/
    (Int.unsigned io_arg = 1 /\ exists v_upd, eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_update_level) nil t m' v_upd /\ Cop.sem_cast v_upd tint tint m' = Some vres) \/
    (Int.unsigned io_arg <> 0 /\ Int.unsigned io_arg <> 1 /\ t = E0 /\ m' = m /\ vres = Vint Int.zero).
Proof.
  intros lp io_arg unused m t m' vres H70 Hfc.
  destruct (lu70_resolves_init_level lp H70) as (b_il & Hsym_il & Hfp_il).
  destruct (lu70_resolves_update_level lp H70) as (b_ul & Hsym_ul & Hfp_ul).
  unfold level_update.f_lvl_init_or_update in Hfc; b_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply b_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (? & ? & ? & ? & Hs0 & Hrest & ->) end.
  apply b_sset_inv in Hs0 as (? & Hev0 & -> & -> & -> & _); apply b_ev_int in Hev0; subst.
  inv Hrest.
  Local Ltac b_sw_nil Hsb :=
    match type of Hsb with exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?nn ?lss)) _ _ _ _ =>
      let Hn := fresh "Hn" in
      assert (Hn : select_switch nn lss = LSnil) by
        (unfold select_switch; cbn [select_switch_default select_switch_case];
         destruct (zeq 0 nn); [exfalso; congruence |]; destruct (zeq 1 nn); [exfalso; congruence | reflexivity]);
      rewrite Hn in Hsb; cbn [seq_of_labeled_statement] in Hsb; inv Hsb end.
  2:{ exfalso; match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end;
      match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Hev; do 2 (rewrite PTree.gso in Hev by discriminate); rewrite PTree.gss in Hev; inv Hev end;
      match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ => apply b_sw_s16 in Hcl; subst end;
      destruct (zeq (Int.unsigned io_arg) 0) as [Hz | Nz]; [rewrite Hz in *; match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => b_step_arm Hsb; destruct Hsb as [_ ->]; cbn [outcome_switch] in *; contradiction end |];
      destruct (zeq (Int.unsigned io_arg) 1) as [Ho | No]; [rewrite Ho in *; match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => b_step_arm Hsb; destruct Hsb as [_ ->]; cbn [outcome_switch] in *; contradiction end |];
      match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => b_sw_nil Hsb; cbn [outcome_switch] in *; contradiction end. }
  match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ Out_normal |- _ => inv Hsw end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Hev; do 2 (rewrite PTree.gso in Hev by discriminate); rewrite PTree.gss in Hev; inv Hev end.
  match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ => apply b_sw_s16 in Hcl; subst end.
  Local Ltac b_close_io Hsb Hsym Hfp :=
    b_step_arm Hsb; destruct Hsb as [Hcs _];
    eapply b_seq_n in Hcs; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity];
    destruct Hcs as (? & ? & ? & ? & Hcall & Hset & ->); inv Hcall;
    match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply b_ev_fn in Hef; [| exact Hsym | do 3 eexists; reflexivity]; subst end;
    match goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfp in Hff; inv Hff end;
    match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end;
    apply b_sset_inv in Hset as (? & Ht & -> & -> & -> & _); apply b_ev_tmp in Ht; cbn [set_opttemp] in Ht; rewrite PTree.gss in Ht; inv Ht;
    match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end;
    match goal with Hr : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Hr; rewrite PTree.gss in Hr; inv Hr end;
    match goal with Horv : outcome_result_value _ _ _ _ |- _ => inv Horv end;
    rewrite ?E0_left, ?E0_right; eexists; split; [eassumption | eassumption].
  match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
    destruct (zeq (Int.unsigned io_arg) 0) as [Hz | Hnz]; [left; split; [exact Hz | rewrite Hz in *; b_close_io Hsb Hsym_il Hfp_il] |];
    destruct (zeq (Int.unsigned io_arg) 1) as [Ho | Hno]; [right; left; split; [exact Ho | rewrite Ho in *; b_close_io Hsb Hsym_ul Hfp_ul] |];
    right; right; split; [exact Hnz | split; [exact Hno |]]; b_sw_nil Hsb end.
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with Hr : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Hr; rewrite PTree.gss in Hr; inv Hr end.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ => inv Horv end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = _ |- _ => cbn in Hc; inv Hc end.
  rewrite ?E0_left, ?E0_right; repeat split; reflexivity.
Qed.

(* 4. Exact Leaf/Helper Proofs: `set_play_mode`, `level_set_transition`, *)
(*    `initiate_delayed_warp` Guard, `check_instant_warp` Guard           *)
Theorem op_full70_set_play_mode_step :
  forall lp b_mode b_d803 pm m t m' vres,
    Genv.find_symbol (globalenv lp) level_update._sCurrPlayMode = Some b_mode ->
    Genv.find_symbol (globalenv lp) level_update._D_80339ECA = Some b_d803 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_set_play_mode) [Vint pm] t m' vres ->
    t = E0 /\ Mem.load Mint16signed m' b_mode 0 = Some (Vint (Int.sign_ext 16 pm)) /\
    Mem.unchanged_on (fun b _ => b <> b_mode /\ b <> b_d803) m m'.
Proof.
  intros lp b_mode b_d803 pm m t m' vres Hm Hd Hfc; unfold level_update.f_set_play_mode in Hfc; b_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply b_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (? & ? & ? & ? & Hs1' & Hs2' & ->) end.
  eapply b_sassign_gvar in Hs1'; [| exact Hm | reflexivity]; destruct Hs1' as (v1 & v2 & He1 & Hc1 & Hs1 & -> & -> & _).
  apply b_ev_tmp in He1; rewrite PTree.gss in He1; inv He1; cbn in Hc1; inv Hc1.
  eapply b_sassign_gvar in Hs2'; [| exact Hd | reflexivity]; destruct Hs2' as (v3 & v4 & He2 & Hc2 & Hs2 & -> & -> & _).
  apply b_ev_int in He2; subst; cbn in Hc2; inv Hc2.
  assert (Hne : b_mode <> b_d803) by (eapply Genv.global_addresses_distinct; [| exact Hm | exact Hd]; apply Pos.eqb_neq; vm_compute; reflexivity).
  split; [reflexivity | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2 _ _ _ (or_introl Hne)); pose proof (Mem.load_store_same _ _ _ _ _ _ Hs1) as L1; cbn [Val.load_result] in L1; rewrite Int.sign_ext_idem in L1 by lia; exact L1 |]].
  constructor; [rewrite (Mem.nextblock_store _ _ _ _ _ _ Hs2), (Mem.nextblock_store _ _ _ _ _ _ Hs1); apply Ple_refl | intros b o k p _ _; split; [intro Hp; exact (Mem.perm_store_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.perm_store_1 _ _ _ _ _ _ Hs1 _ _ _ _ Hp)) | intro Hp; exact (Mem.perm_store_2 _ _ _ _ _ _ Hs1 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hs2 _ _ _ _ Hp))] | intros b o [Hn1 Hn2] _; erewrite Mem.store_mem_contents by exact Hs2; erewrite Mem.store_mem_contents by exact Hs1; rewrite PMap.gso by exact Hn2; rewrite PMap.gso by exact Hn1; reflexivity].
Qed.

Theorem op_full70_level_set_transition_step :
  forall lp lg len vfn m t m' vres,
    LvlUpdExtBlocksMatch (globalenv lp) lg ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_level_set_transition) [Vint len; vfn] t m' vres ->
    t = E0 /\ Mem.load Mint16signed m' (lb_ttmr lg) 0 = Some (Vint (Int.sign_ext 16 len)) /\
    Mem.load Mptr m' (lb_tupd lg) 0 = Some (Val.load_result Mptr vfn) /\
    Mem.unchanged_on (fun b _ => b <> lb_ttmr lg /\ b <> lb_tupd lg) m m'.
Proof.
  intros lp lg len vfn m t m' vres Hm Hfc; destruct Hm as (_ & _ & _ & _ & Stu & Stt & _).
  unfold level_update.f_level_set_transition in Hfc; b_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply b_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (? & ? & ? & ? & Hs1' & Hs2' & ->) end.
  eapply b_sassign_gvar in Hs1'; [| exact Stt | reflexivity]; destruct Hs1' as (v1 & v2 & He1 & Hc1 & Hs1 & -> & -> & _).
  apply b_ev_tmp in He1; rewrite PTree.gso in He1 by discriminate; rewrite PTree.gss in He1; inv He1; cbn in Hc1; inv Hc1.
  eapply b_sassign_gvar in Hs2'; [| exact Stu | reflexivity]; destruct Hs2' as (v3 & v4 & He2 & Hc2 & Hs2 & -> & -> & _).
  apply b_ev_tmp in He2; rewrite PTree.gss in He2; inv He2; unfold Cop.sem_cast, Cop.classify_cast in Hc2; cbn [Archi.ptr64] in Hc2; inv Hc2.
  assert (Hne : lb_ttmr lg <> lb_tupd lg) by (eapply Genv.global_addresses_distinct; [| exact Stt | exact Stu]; apply Pos.eqb_neq; vm_compute; reflexivity).
  split; [reflexivity | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2 _ _ _ (or_introl Hne)); pose proof (Mem.load_store_same _ _ _ _ _ _ Hs1) as L1; cbn [Val.load_result] in L1; rewrite Int.sign_ext_idem in L1 by lia; exact L1 | split; [pose proof (Mem.load_store_same _ _ _ _ _ _ Hs2) as L2; destruct v3; inv H1; exact L2 |]]].
  constructor; [rewrite (Mem.nextblock_store _ _ _ _ _ _ Hs2), (Mem.nextblock_store _ _ _ _ _ _ Hs1); apply Ple_refl | intros b o k p _ _; split; [intro Hp; exact (Mem.perm_store_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.perm_store_1 _ _ _ _ _ _ Hs1 _ _ _ _ Hp)) | intro Hp; exact (Mem.perm_store_2 _ _ _ _ _ _ Hs1 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hs2 _ _ _ _ Hp))] | intros b o [Hn1 Hn2] _; erewrite Mem.store_mem_contents by exact Hs2; erewrite Mem.store_mem_contents by exact Hs1; rewrite PMap.gso by exact Hn2; rewrite PMap.gso by exact Hn1; reflexivity].
Qed.

Theorem op_full70_initiate_delayed_warp_idle :
  forall lp lg m t m' vres,
    LvlUpdExtBlocksMatch (globalenv lp) lg ->
    Mem.load Mint16signed m (lb_dwop lg) 0 = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_initiate_delayed_warp) nil t m' vres ->
    t = E0 /\ m' = m.
Proof.
  intros lp lg m t m' vres Hm Hdw Hfc; destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sdw & _).
  unfold level_update.f_initiate_delayed_warp in Hfc; b_inv_fn Hfc.
  assert (Hstep1 : forall m0 le0 t0 le1 m2 o1, Mem.load Mint16signed m0 (lb_dwop lg) 0 = Some (Vint Int.zero) -> exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Ssequence (Sset level_update._t'29 (Evar level_update._sDelayedWarpOp tshort)) (Sifthenelse (Ebinop One (Etempvar level_update._t'29 tshort) (Econst_int (Int.repr 0) tint) tint) (Ssequence (Ssequence (Ssequence (Sset level_update._t'30 (Evar level_update._sDelayedWarpTimer tshort)) (Sset level_update._t'4 (Ecast (Ebinop Osub (Etempvar level_update._t'30 tshort) (Econst_int (Int.repr 1) tint) tint) tshort))) (Sassign (Evar level_update._sDelayedWarpTimer tshort) (Etempvar level_update._t'4 tshort))) (Sset level_update._t'3 (Ecast (Ebinop Oeq (Etempvar level_update._t'4 tshort) (Econst_int (Int.repr 0) tint) tint) tbool))) (Sset level_update._t'3 (Econst_int (Int.repr 0) tint)))) t0 le1 m2 o1 -> t0 = E0 /\ m2 = m0 /\ le1 ! level_update._t'3 = Some (Vint Int.zero) /\ o1 = Out_normal).
  { intros m0 le0 t0 le1 m2 o1 Hdw0 Hst; eapply b_seq_n in Hst; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
    destruct Hst as (? & ? & ? & ? & Hs1 & Hif1 & ->); apply b_sset_inv in Hs1 as (? & He1 & -> & -> & -> & _).
    eapply b_ev_gld in He1; [| exact Sdw | reflexivity]; rewrite Hdw0 in He1; inv He1; inv Hif1.
    match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply b_ev_int in Hi; subst end.
    match goal with Hb : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => cbn in Hb; inv Hb end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb; [unfold Cop.bool_val, Val.of_bool in Hbv; cbn in Hbv; inv Hbv |] end.
    match goal with Hsk : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply b_sset_inv in Hsk as (? & He2 & -> & -> & -> & ->); apply b_ev_int in He2; subst end.
    split; [rewrite E0_left; reflexivity | split; [reflexivity | split; [rewrite PTree.gss; reflexivity | reflexivity]]]. }
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply b_seq_n in H; [| intros ? ? ? ? Hst; exact (proj2 (proj2 (proj2 (Hstep1 _ _ _ _ _ _ Hdw Hst))))];
    destruct H as (? & ? & ? & ? & Hst & Hif2 & ->) end.
  destruct (Hstep1 _ _ _ _ _ _ Hdw Hst) as (-> & -> & Hle3 & _).
  inv Hif2; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Ht; rewrite Hle3 in Ht; inv Ht end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb; [unfold Cop.bool_val, Val.of_bool in Hbv; cbn in Hbv; inv Hbv |] end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end; split; reflexivity.
Qed.

(* 5. Complete Branch Decompositions: `play_mode_paused`, `frame_advance`, *)
(*    `change_area`, `change_level`, `play_mode_normal`, `init_level`,     *)
(*    and Master `lvl_init_or_update` Composition                          *)
Definition lu_paused_step_hyp (lp : Clight.program) (lg : LvlUpdExtBlocks) (Inv : mem -> Prop) : Prop :=
  forall m t m' vres,
    (exists mo, Mem.load Mint16signed m (lb_menu lg) 0 = Some (Vint mo) /\
      ((Int.signed mo = 0 /\ eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres) \/
       (Int.signed mo = 1 /\ eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres) \/
       (Int.signed mo <> 0 /\ Int.signed mo <> 1 /\ Mem.load Mint8signed m (lb_dbgsel lg) 0 = Some (Vint Int.zero) /\
          eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres))) -> Inv m'.

Theorem op_full70_play_mode_paused_preserves :
  forall lp b_save b_ctrl lg (Inv : mem -> Prop) m t m' vres,
    LvlUpdExtBlocksMatch (globalenv lp) lg -> LvlUpdExtInv b_save b_ctrl lg m ->
    (forall mo, Mem.load Mint16signed m (lb_menu lg) 0 = Some (Vint mo) ->
      (Int.signed mo = 0 /\ eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres) \/
      (Int.signed mo = 1 /\ eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres) \/
      (Int.signed mo <> 0 /\ Int.signed mo <> 1 /\ Mem.load Mint8signed m (lb_dbgsel lg) 0 = Some (Vint Int.zero) /\
         eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres) -> Inv m') ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_paused) nil t m' vres -> Inv m'.
Proof.
  intros lp b_save b_ctrl lg Inv m t m' vres _ Hi Hbr Hfc.
  destruct (lui_menu_ok _ _ _ _ Hi) as [mo Hmo]; pose proof (lui_dbgsel_zero _ _ _ _ Hi) as Hds.
  apply (Hbr mo Hmo).
  destruct (zeq (Int.signed mo) 0) as [H0 | N0]; [left; exact (conj H0 Hfc) |].
  destruct (zeq (Int.signed mo) 1) as [H1 | N1]; [right; left; exact (conj H1 Hfc) | right; right; exact (conj N0 (conj N1 (conj Hds Hfc)))].
Qed.

Theorem op_full70_play_mode_change_area_dispatch :
  forall lp lg m t m' vres,
    jrb_linked_full_70 lp -> LvlUpdExtBlocksMatch (globalenv lp) lg ->
    (exists vtu, Mem.load Mptr m (lb_tupd lg) 0 = Some vtu /\ is_valid_tupd lg vtu) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_play_mode_change_area) nil t m' vres ->
    (Mem.load Mptr m (lb_tupd lg) 0 = Some (Vint Int.zero)) \/
    (Mem.load Mptr m (lb_tupd lg) 0 = Some (Vint (Int.repr (-1)))) \/
    (Mem.load Mptr m (lb_tupd lg) 0 = Some (Vptr (lb_basic lg) Ptrofs.zero) /\
       exists t1 m1, eval_funcall function_entry2 (globalenv lp) m (Internal level_update.f_basic_update) [Vptr (lb_ttmr lg) Ptrofs.zero] t1 m1 Vundef).
Proof.
  intros lp lg m t m' vres H70 Hm (vtu & Htu & Hvtu) Hfc.
  destruct Hm as (_ & _ & _ & _ & Stu & Stt & _ & _ & _ & _ & _ & _ & Sbas & _).
  destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo).
  assert (Hb0 : resolves_lp lp level_update._basic_update (Internal level_update.f_basic_update)) by b_res (linkorder_trans _ _ _ (jrb_core_LO_level_update lc Hc) Hlo).
  destruct Hb0 as (b0 & S0 & Hf0).
  rewrite Sbas in S0; inv S0.
  destruct Hvtu as [-> | [-> | ->]]; [left; exact Htu | right; left; exact Htu | right; right; split; [exact Htu |]].
  unfold level_update.f_play_mode_change_area in Hfc; b_inv_fn Hfc.
  assert (Hstep1 : forall m0 le0 t0 le1 m3 o1, Mem.load Mptr m0 (lb_tupd lg) 0 = Some (Vptr (lb_basic lg) Ptrofs.zero) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (match fn_body level_update.f_play_mode_change_area with Ssequence s1 _ => s1 | _ => Sskip end) t0 le1 m3 o1 ->
    exists t1 m2, eval_funcall function_entry2 (globalenv lp) m0 (Internal level_update.f_basic_update) [Vptr (lb_ttmr lg) Ptrofs.zero] t1 m2 Vundef).
  { intros m0 le0 t0 le1 m3 o1 Htu0 Hs10; cbn [level_update.f_play_mode_change_area fn_body] in Hs10.
    eapply b_seq_n in Hs10; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hs10 as (? & ? & ? & ? & Hs1 & Hif1 & _).
    apply b_sset_inv in Hs1 as (? & He1 & -> & -> & -> & _); eapply b_ev_gld in He1; [| exact Stu | reflexivity]; rewrite Htu0 in He1; inv He1; inv Hif1.
    match goal with Hc : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b_ev_tmp in Ht; rewrite PTree.gss in Ht; inv Ht end;
      match goal with Hca : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv Hca; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Hu : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ =>
          inv Hu; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply b_ev_int in Hi; subst end;
          match goal with Ho : Cop.sem_unary_operation _ _ _ _ = _ |- _ => cbn in Ho; inv Ho end end;
        match goal with Hsc : Cop.sem_cast _ _ _ _ = _ |- _ => cbn in Hsc; inv Hsc end end;
      match goal with Hb : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr in Hb; cbn in Hb; discriminate Hb || inv Hb end end. }
  cbn [level_update.f_play_mode_change_area fn_body] in Hstep1.
  lazymatch goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H; [eapply Hstep1; [exact Htu | eassumption] | eapply Hstep1; [exact Htu | eassumption]] end.
Qed.

Theorem op_full70_lvl_init_or_update_full :
  forall lp b_save b_ctrl lg (CoreInv : mem -> Prop) (b_mode : block)
         io_arg (unused : val) m_in m' eep eep' t vres,
    jrb_linked_full_70 lp -> LvlUpdExtBlocksMatch (globalenv lp) lg -> b_mode = lb_mode lg ->
    LvlUpdGlobalInv b_save b_ctrl lg CoreInv m_in -> spec_eeprom_trace eep t eep' ->
    (forall v_init, Cop.sem_cast v_init tint tint m' = Some vres ->
       Mem.load Mptr m_in (lb_cred lg) 0 = Some (Vint Int.zero) ->
       Mem.load Mptr m_in (lb_demo lg) 0 = Some (Vint Int.zero) ->
       Mem.load Mint8signed m_in (lb_dbgsel lg) 0 = Some (Vint Int.zero) ->
       eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_init_level) nil t m' v_init ->
       LvlUpdGlobalInv b_save b_ctrl lg CoreInv m') ->
    (forall t1 t2 m1 v1 v_upd mode, t = t1 ** t2 -> Cop.sem_cast v_upd tint tint m' = Some vres -> lu_update_tail m1 v1 t2 m' v_upd ->
       ((Int.unsigned mode = 0 /\ Mem.load Mptr m_in (lb_demo lg) 0 = Some (Vint Int.zero) /\
           eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_play_mode_normal) nil t1 m1 v1) \/
        (Int.unsigned mode = 2 /\ Mem.load Mint8signed m_in (lb_dbgsel lg) 0 = Some (Vint Int.zero) /\
           eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_play_mode_paused) nil t1 m1 v1) \/
        (Int.unsigned mode = 3 /\ (exists vtu, Mem.load Mptr m_in (lb_tupd lg) 0 = Some vtu /\ is_valid_tupd lg vtu) /\
           eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_play_mode_change_area) nil t1 m1 v1) \/
        (Int.unsigned mode = 4 /\ (exists vtu, Mem.load Mptr m_in (lb_tupd lg) 0 = Some vtu /\ is_valid_tupd lg vtu) /\
           eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_play_mode_change_level) nil t1 m1 v1) \/
        (Int.unsigned mode = 5 /\ eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_play_mode_frame_advance) nil t1 m1 v1)) ->
       LvlUpdGlobalInv b_save b_ctrl lg CoreInv m') ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal level_update.f_lvl_init_or_update) [Vint io_arg; unused] t m' vres ->
    LvlUpdGlobalInv b_save b_ctrl lg CoreInv m'.
Proof.
  intros lp b_save b_ctrl lg CoreInv b_mode io_arg unused m_in m' eep eep' t vres
         H70 Hm -> Hgi Heep Hinit Hupd Hfc.
  pose proof (lgi_ext _ _ _ _ _ Hgi) as He; destruct Hm as (Sm & _).
  destruct (lui_mode_ok _ _ _ _ He) as [mode [Hmode _]].
  destruct (op_full70_lvl_init_or_update_dispatch_any lp io_arg unused m_in t m' vres H70 Hfc)
    as [[_ [v_init [Hil Hci]]] | [[_ [v_upd [Hul Hcu]]] | [_ [_ [Ht [Hm' _]]]]]].
  - exact (Hinit v_init Hci (lui_cred_null _ _ _ _ He) (lui_demo_null _ _ _ _ He) (lui_dbgsel_zero _ _ _ _ He) Hil).
  - destruct (op_full70_update_level_dispatch lp (lb_mode lg) mode m_in t m' v_upd H70 Sm Hmode Hul) as (t1 & t2 & m1 & v1 & Ht & Htl & Hbr).
    apply (Hupd t1 t2 m1 v1 v_upd mode Ht Hcu Htl).
    destruct Hbr as [[E0' H0] | [[E2 H2] | [[E3 H3] | [[E4 H4] | [E5 H5]]]]];
      [left; exact (conj E0' (conj (lui_demo_null _ _ _ _ He) H0))
      | right; left; exact (conj E2 (conj (lui_dbgsel_zero _ _ _ _ He) H2))
      | right; right; left; exact (conj E3 (conj (lui_tupd_ok _ _ _ _ He) H3))
      | right; right; right; left; exact (conj E4 (conj (lui_tupd_ok _ _ _ _ He) H4))
      | right; right; right; right; exact (conj E5 H5)].
  - subst t m'; exact Hgi.
Qed.
