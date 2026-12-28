(* OpTopLvlInitFull70E.v -- Exact ClightBigstep closures for `initiate_warp`, *)
(* `fade_into_special_warp`, `set_play_mode`, `level_set_transition`,       *)
(* FULL `play_mode_paused`, `play_mode_frame_advance`, and                  *)
(* `play_mode_change_level` for Stub #9 (`<= 400L`).                        *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module SI := sound_init. Module IM := ingame_menu.

Local Ltac e_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac e_ne Hne Ha Hb := eapply Hne; [exact Ha | exact Hb | apply Pos.eqb_neq; vm_compute; reflexivity].
Local Ltac e_in_prot := unfold lu_fb_W, lu_prot_W; simpl; tauto.
Local Ltac e_ld_other Hld Hne S1 S2 L := exact (Hld _ _ _ _ ltac:(e_ne Hne S1 S2) ltac:(e_in_prot) L).
Local Ltac e_lo_lu H70 := apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; apply in_or_app; left; repeat (try (apply in_eq); apply in_cons)].
Local Ltac e_lo_im H70 := apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; left; apply in_or_app; right; cbn; repeat (try (apply in_eq); apply in_cons)].

(* Helper: preserve `lu_bounds_inv`, `lu_a1_active_inv`, `spec_all4_jrb_star3_bit0`
   across any `Mem.unchanged_on (fun b _ => b <> b_excl /\ lu_fb_W f b 0)` where
   `b_excl` is one of the 12 `LvlUpdExtBlocks` NOT in core (`mode`, `tupd`, `ttmr`, `wdest`). *)
Local Lemma e_sassign_nb : forall (ge : genv) le m id ty rhs t le' m' out b0,
  exec_stmt function_entry2 ge empty_env le m (Sassign (Evar id ty) rhs) t le' m' out ->
  spec_mem_no_blk b0 m ->
  (match access_mode ty with By_value _ => True | _ => False end) ->
  (forall v v2, eval_expr ge empty_env le m rhs v -> Cop.sem_cast v (typeof rhs) ty m = Some v2 -> spec_val_no_blk b0 v2) ->
  spec_mem_no_blk b0 m'.
Proof.
  intros ge le m id ty rhs t le' m' out b0 H Hm Ham Hv; inv H.
  destruct (access_mode ty) eqn:A; try contradiction.
  cbn [typeof] in *.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ _ |- _ => idtac end ||
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; [cbn [Mem.storev] in *; eapply osr_mem_store_no_blk; [exact Hm | eapply Hv; eassumption | eassumption]
            | congruence
            | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end;
              cbn [Mem.storev] in *; eapply osr_mem_store_no_blk; [exact Hm | | eassumption]; exact I] end.
Qed.
Local Lemma e_ext_upd_core : forall (f : LvlUpdFullBlocks) (b_excl : block) m m',
  b_excl <> fb_save f -> b_excl <> fb_sfn f -> b_excl <> fb_crs f ->
  b_excl <> fb_lvl f -> b_excl <> fb_area f -> b_excl <> fb_camcoll f ->
  b_excl <> fb_bm f -> b_excl <> fb_pool f ->
  Mem.unchanged_on (fun b _ => b <> b_excl /\ lu_fb_W f b 0) m m' ->
  Mem.valid_block m (fb_crs f) -> Mem.valid_block m (fb_area f) ->
  lu_bounds_inv (fb_sfn f) (fb_crs f) (fb_lvl f) (fb_area f) (fb_camcoll f) (fb_bm f) (fb_ctrl f) m ->
  lu_a1_active_inv (fb_crs f) (fb_area f) (fb_bm f) (fb_pool f) (fb_ctrl f) (fb_save f) m ->
  spec_all4_jrb_star3_bit0 (fb_save f) m ->
  lu_bounds_inv (fb_sfn f) (fb_crs f) (fb_lvl f) (fb_area f) (fb_camcoll f) (fb_bm f) (fb_ctrl f) m' /\
  lu_a1_active_inv (fb_crs f) (fb_area f) (fb_bm f) (fb_pool f) (fb_ctrl f) (fb_save f) m' /\
  spec_all4_jrb_star3_bit0 (fb_save f) m'.
Proof.
  intros f bx m m' Nsv Nsf Ncr Nlv Nar Ncc Nbm Npo Hu Vc Va Hb Ha Hs.
  assert (Hld : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  assert (Hrev : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v).
  { intros ch b o v Hn Hw Hv Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
    destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
      [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hn Hw) Hv) (Hp x Hx)) | exact Hal]
      | rewrite (Hld _ _ _ _ Hn Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  assert (Hs' : spec_all4_jrb_star3_bit0 (fb_save f) m')
    by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb & L & Hz); exists sb; exact (conj (Hld _ _ _ _ (not_eq_sym Nsv) ltac:(e_in_prot) L) Hz)).
  split; [| split; [| exact Hs']].
  - destruct Hb as ((sfn & L1 & H1) & (crs & lvl & L2 & L3 & H2 & H3) & L4 & H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ (not_eq_sym Nsf) ltac:(e_in_prot) L1) H1)
      | exists crs, lvl; repeat split; [exact (Hld _ _ _ _ (not_eq_sym Ncr) ltac:(e_in_prot) L2) | exact (Hld _ _ _ _ (not_eq_sym Nlv) ltac:(e_in_prot) L3) | lia | lia | exact (proj1 H3) | exact (proj2 H3)]
      | exact (Hld _ _ _ _ (not_eq_sym Ncc) ltac:(e_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ (not_eq_sym Nbm) ltac:(e_in_prot) (H5 aidx (Hrev _ _ _ _ (not_eq_sym Nar) ltac:(e_in_prot) Va La) (Hrev _ _ _ _ (not_eq_sym Ncr) ltac:(e_in_prot) Vc Lc)))].
  - intros Lc La; destruct (Ha (Hrev _ _ _ _ (not_eq_sym Ncr) ltac:(e_in_prot) Vc Lc) (Hrev _ _ _ _ (not_eq_sym Nar) ltac:(e_in_prot) Va La)) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bp & om & ist & Lmo & Ebp & N1 & N2 & N3 & Lis & Hi) & (s & Hsm & His)).
    split; [exists act; exact (conj (Hld _ _ _ _ (not_eq_sym Nbm) ltac:(e_in_prot) Lact) HR) |].
    split; [exists py; exact (conj (Hld _ _ _ _ (not_eq_sym Nbm) ltac:(e_in_prot) Lpy) Hpy) |].
    split; [exists bp, om, ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ (not_eq_sym Nbm) ltac:(e_in_prot) Lmo) | exact (Hld _ _ _ _ (not_eq_sym Npo) ltac:(e_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0 & HR' & Hreg); destruct Hm0 as (L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [exact (not_eq_sym Nbm) | e_in_prot | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

(* 1. `set_play_mode` & `level_set_transition` Lifted to `LvlUpdFullInv` *)
Theorem op_full70_set_play_mode_preserves :
  forall lp (f : LvlUpdFullBlocks) pm m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    is_valid_play_mode (Int.sign_ext 16 pm) ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_set_play_mode) [Vint pm] t m' vr ->
    t = E0 /\ LvlUpdFullInv f m'.
Proof.
  intros lp f pm m t m' vr H70 Hm Hpm Hv [He Hb Ha Hs] Hfc.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (LO_lu : linkorder LU.prog lp) by e_lo_lu H70.
  destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_d Sd].
  destruct (op_full70_set_play_mode_step lp (lb_mode (fb_lg f)) b_d pm m t m' vr Sm Sd Hfc) as (-> & Hlm & Hu0).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hd_o : forall b, lu_fb_W f b 0 -> b <> b_d) by (intros b Hw; exact (fun E => lu_fb_W_disj (globalenv lp) f [LU._D_80339ECA] Hm ltac:(vm_compute; reflexivity) LU._D_80339ECA b_d (or_introl eq_refl) Sd 0 (eq_ind b (fun x => lu_fb_W f x 0) Hw b_d E))).
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_mode (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.unchanged_on_implies; [exact Hu0 | intros b _ [N Hw] _; exact (conj N (Hd_o b Hw))]).
  assert (Hld : forall ch b o v, b <> lb_mode (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v) by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b Hb0; exact (Plt_Ple_trans _ _ _ Hb0 (Mem.unchanged_on_nextblock _ _ _ Hu0))).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m').
  { intros b0 Hb0; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
      cbn [LU.f_set_play_mode fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
      match goal with Ha0 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha0 end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
      match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
      match goal with Hs0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity]; destruct Hs0 as (?&?&?&?&Hs1&Hs2&_) end;
      eapply e_sassign_nb; [exact Hs2 | eapply e_sassign_nb; [exact Hs1 | exact Hb0 | exact I |] | exact I |];
      intros v v2 Hev Hc; (inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]);
      try (rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end); cbn [Cop.sem_cast Cop.classify_cast] in Hc; inv Hc; exact I. }
  destruct (e_ext_upd_core f (lb_mode (fb_lg f)) m m' ltac:(e_ne Hne Sm Ssv) ltac:(e_ne Hne Sm Ssf) ltac:(e_ne Hne Sm Scrs) ltac:(e_ne Hne Sm Slv) ltac:(e_ne Hne Sm Sar) ltac:(e_ne Hne Sm Scc) ltac:(e_ne Hne Sm Sbm) ltac:(e_ne Hne Sm Spo) Hu (Hv (fb_crs f) 0 ltac:(e_in_prot)) (Hv (fb_area f) 0 ltac:(e_in_prot)) Hb Ha Hs) as (Hb' & Ha' & Hs').
  split; [reflexivity | constructor; [| exact Hb' | exact Ha' | exact Hs']].
  destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
    [exists (Int.sign_ext 16 pm); exact (conj Hlm Hpm) | e_ld_other Hld Hne Sdm Sm I2 | e_ld_other Hld Hne Sdt Sm I3 | e_ld_other Hld Hne Sds Sm I4 | e_ld_other Hld Hne Scr Sm I5
    | destruct I6 as (x & L & P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sdw Sm) ltac:(e_in_prot) L) P)
    | destruct I7 as (x & L & P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Stu Sm) ltac:(e_in_prot) L) P)
    | destruct I8 as (x & L); exists x; e_ld_other Hld Hne Stt Sm L
    | destruct I9 as (x & L & P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sca Sm) ltac:(e_in_prot) L) P)
    | destruct I10 as (wt & wl & wa & wn & L0 & L1 & L2 & L3 & P); exists wt, wl, wa, wn; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Sm) ltac:(e_in_prot) L0) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Sm) ltac:(e_in_prot) L1) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Sm) ltac:(e_in_prot) L2) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Sm) ltac:(e_in_prot) L3) P))))
    | destruct I11 as (x & L); exists x; e_ld_other Hld Hne Ssp Sm L | destruct I12 as (x & L); exists x; e_ld_other Hld Hne Smn Sm L
    | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) | exact (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4))))].
Qed.

Theorem op_full70_level_set_transition_preserves :
  forall lp (f : LvlUpdFullBlocks) len vfn m t m' vr,
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    is_valid_tupd (fb_lg f) (Val.load_result Mptr vfn) ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_level_set_transition) [Vint len; vfn] t m' vr ->
    t = E0 /\ LvlUpdFullInv f m' /\ Mem.unchanged_on (fun b _ => b <> lb_ttmr (fb_lg f) /\ b <> lb_tupd (fb_lg f) /\ lu_fb_W f b 0) m m'.
Proof.
  intros lp f len vfn m t m' vr Hm Hvfn Hv [He Hb Ha Hs] Hfc.
  pose proof Hm as (Hlm & Ssv & Sct & Ssf & Scrs & Slv & Sar & Scc & Sbm & Spo).
  pose proof Hlm as (Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&Sbas&_).
  destruct (op_full70_level_set_transition_step lp (fb_lg f) len vfn m t m' vr Hlm Hfc) as (-> & Htt & Htu & Hu0).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_ttmr (fb_lg f) /\ b <> lb_tupd (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.unchanged_on_implies; [exact Hu0 | intros b _ [N1 [N2 _]] _; exact (conj N1 N2)]).
  assert (Hld : forall ch b o v, b <> lb_ttmr (fb_lg f) -> b <> lb_tupd (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v) by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; repeat split; assumption | assumption]).
  assert (Hrev : forall ch b o v, b <> lb_ttmr (fb_lg f) -> b <> lb_tupd (fb_lg f) -> lu_fb_W f b 0 -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v).
  { intros ch b o v N1 N2 Hw Hv0 Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
    destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
      [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj N1 (conj N2 Hw)) Hv0) (Hp x Hx)) | exact Hal]
      | rewrite (Hld _ _ _ _ N1 N2 Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b Hb0; exact (Plt_Ple_trans _ _ _ Hb0 (Mem.unchanged_on_nextblock _ _ _ Hu0))).
  assert (Hnb : forall b0, b0 <> lb_basic (fb_lg f) -> spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m').
  { intros b0 Hnb0 Hb0; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
      cbn [LU.f_level_set_transition fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
      match goal with Ha0 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha0 end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
      match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
      match goal with Hs0 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity]; destruct Hs0 as (?&?&?&?&Hs1&Hs2&_) end;
      assert (Hle1 : x1 = PTree.set LU._updateFunction vfn (PTree.set LU._length (Vint len) (PTree.empty val))) by (inv Hs1; reflexivity); subst x1;
      eapply e_sassign_nb; [exact Hs2 | eapply e_sassign_nb; [exact Hs1 | exact Hb0 | exact I |] | exact I |];
      intros v v2 Hev Hc; (inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]).
    - match goal with Hg : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gso in Hg by discriminate; rewrite PTree.gss in Hg; inv Hg end;
      cbn [Cop.sem_cast Cop.classify_cast] in Hc; inv Hc; exact I.
    - match goal with Hg : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in Hg; inv Hg end;
      unfold Cop.sem_cast, Cop.classify_cast in Hc; cbn [typeof Archi.ptr64] in Hc; inv Hc;
      destruct Hvfn as [Ev|[Ev|Ev]]; destruct v; cbn [Val.load_result Mptr Archi.ptr64] in Ev; try discriminate Ev; inv Ev;
        match goal with E : Some _ = Some _ |- _ => inv E end; try exact I; exact (not_eq_sym Hnb0). }
  assert (Hst3' : spec_all4_jrb_star3_bit0 (fb_save f) m') by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb & L & Z); exists sb; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Ssv Stt) ltac:(e_ne Hne Ssv Stu) ltac:(e_in_prot) L) Z)).
  split; [reflexivity | split; [| exact Hu]]; constructor; [| | | exact Hst3'].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
      [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sm Stt) ltac:(e_ne Hne Sm Stu) ltac:(e_in_prot) L) P)
      | exact (Hld _ _ _ _ ltac:(e_ne Hne Sdm Stt) ltac:(e_ne Hne Sdm Stu) ltac:(e_in_prot) I2)
      | exact (Hld _ _ _ _ ltac:(e_ne Hne Sdt Stt) ltac:(e_ne Hne Sdt Stu) ltac:(e_in_prot) I3)
      | exact (Hld _ _ _ _ ltac:(e_ne Hne Sds Stt) ltac:(e_ne Hne Sds Stu) ltac:(e_in_prot) I4)
      | exact (Hld _ _ _ _ ltac:(e_ne Hne Scr Stt) ltac:(e_ne Hne Scr Stu) ltac:(e_in_prot) I5)
      | destruct I6 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sdw Stt) ltac:(e_ne Hne Sdw Stu) ltac:(e_in_prot) L) P)
      | exists (Val.load_result Mptr vfn); exact (conj Htu Hvfn) | exists (Int.sign_ext 16 len); exact Htt
      | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sca Stt) ltac:(e_ne Hne Sca Stu) ltac:(e_in_prot) L) P)
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Stt) ltac:(e_ne Hne Swd Stu) ltac:(e_in_prot) L0) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Stt) ltac:(e_ne Hne Swd Stu) ltac:(e_in_prot) L1) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Stt) ltac:(e_ne Hne Swd Stu) ltac:(e_in_prot) L2) (conj (Hld _ _ _ _ ltac:(e_ne Hne Swd Stt) ltac:(e_ne Hne Swd Stu) ltac:(e_in_prot) L3) P))))
      | destruct I11 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(e_ne Hne Ssp Stt) ltac:(e_ne Hne Ssp Stu) ltac:(e_in_prot) L)
      | destruct I12 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(e_ne Hne Smn Stt) ltac:(e_ne Hne Smn Stu) ltac:(e_in_prot) L)
      | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) | exact (conj (Hnb _ ltac:(e_ne Hne Sdt Sbas) N1) (conj (Hnb _ ltac:(e_ne Hne Sds Sbas) N2) (conj (Hnb _ ltac:(e_ne Hne Scr Sbas) N3) (Hnb _ ltac:(e_ne Hne Sdm Sbas) N4))))].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Ssf Stt) ltac:(e_ne Hne Ssf Stu) ltac:(e_in_prot) L1) H1)
      | exists crs, lvl; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Scrs Stt) ltac:(e_ne Hne Scrs Stu) ltac:(e_in_prot) L2) (conj (Hld _ _ _ _ ltac:(e_ne Hne Slv Stt) ltac:(e_ne Hne Slv Stu) ltac:(e_in_prot) L3) (conj H2 H3)))
      | exact (Hld _ _ _ _ ltac:(e_ne Hne Scc Stt) ltac:(e_ne Hne Scc Stu) ltac:(e_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ ltac:(e_ne Hne Sbm Stt) ltac:(e_ne Hne Sbm Stu) ltac:(e_in_prot) (H5 aidx (Hrev _ (fb_area f) _ _ ltac:(e_ne Hne Sar Stt) ltac:(e_ne Hne Sar Stu) ltac:(e_in_prot) (Hv (fb_area f) 0 ltac:(e_in_prot)) La) (Hrev _ (fb_crs f) _ _ ltac:(e_ne Hne Scrs Stt) ltac:(e_ne Hne Scrs Stu) ltac:(e_in_prot) (Hv (fb_crs f) 0 ltac:(e_in_prot)) Lc)))].
  - intros Lc La.
    assert (Lc0 : Mem.load Mint16signed m (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (apply (Hrev _ (fb_crs f)); [e_ne Hne Scrs Stt | e_ne Hne Scrs Stu | e_in_prot | exact (Hv (fb_crs f) 0 ltac:(e_in_prot)) | exact Lc]).
    assert (La0 : Mem.load Mint16signed m (fb_area f) 0 = Some (Vint (Int.repr 1))) by (apply (Hrev _ (fb_area f)); [e_ne Hne Sar Stt | e_ne Hne Sar Stu | e_in_prot | exact (Hv (fb_area f) 0 ltac:(e_in_prot)) | exact La]).
    destruct (Ha Lc0 La0) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sbm Stt) ltac:(e_ne Hne Sbm Stu) ltac:(e_in_prot) Lact) HR) |].
    split; [exists py; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sbm Stt) ltac:(e_ne Hne Sbm Stu) ltac:(e_in_prot) Lpy) Hpy) |].
    split; [exists bp, om, ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ ltac:(e_ne Hne Sbm Stt) ltac:(e_ne Hne Sbm Stu) ltac:(e_in_prot) Lmo) | exact (Hld _ _ _ _ ltac:(e_ne Hne Spo Stt) ltac:(e_ne Hne Spo Stu) ltac:(e_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0 & HR' & Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [e_ne Hne Sbm Stt | e_ne Hne Sbm Stu | e_in_prot | assumption]); exact (Hst3' fi cp Hfi Hcp).
Qed.

(* 2. Audio/Menu/Transition Corollaries, `initiate_warp` *)
Local Definition e_fo_b (ce : composite_env) (f : ident) (ms : members) (o : Z) : bool :=
  match field_offset ce f ms with OK (o', Full) => Z.eqb o' o | _ => false end.
Local Lemma e_wd_cenv_ok :
  match (prog_comp_env LU.prog) ! LU._WarpDest with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      (match co_su co with Struct => true | Union => false end) &&
      e_fo_b (prog_comp_env LU.prog) LU._type (co_members co) 0 &&
      e_fo_b (prog_comp_env LU.prog) LU._levelNum (co_members co) 1 &&
      e_fo_b (prog_comp_env LU.prog) LU._areaIdx (co_members co) 2 &&
      e_fo_b (prog_comp_env LU.prog) LU._nodeId (co_members co) 3 &&
      e_fo_b (prog_comp_env LU.prog) LU._arg (co_members co) 4
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma e_fo_b_ok : forall ce f ms o, e_fo_b ce f ms o = true -> field_offset ce f ms = OK (o, Full).
Proof. intros ce f ms o H; unfold e_fo_b in H; destruct (field_offset ce f ms) as [[o' []]|]; try discriminate; apply Z.eqb_eq in H; subst; reflexivity. Qed.
Local Lemma e_st_wd : forall (ge : genv) (b_wd : block) (wd_co : composite) le0 m0 fld ft z rhs ch t0 le1 m1 out0,
  Genv.find_symbol ge LU._sWarpDest = Some b_wd ->
  (genv_cenv ge) ! LU._WarpDest = Some wd_co -> co_su wd_co = Struct ->
  field_offset (genv_cenv ge) fld (co_members wd_co) = OK (z, Full) ->
  0 <= z <= 4 -> access_mode ft = By_value ch ->
  exec_stmt function_entry2 ge empty_env le0 m0 (Sassign (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) fld ft) rhs) t0 le1 m1 out0 ->
  exists v v2, eval_expr ge empty_env le0 m0 rhs v /\ Cop.sem_cast v (typeof rhs) ft m0 = Some v2 /\
    Mem.store ch m0 b_wd z v2 = Some m1 /\ t0 = E0 /\ le1 = le0 /\ out0 = Out_normal.
Proof.
  intros ge b_wd wd_co le0 m0 fld ft z rhs ch t0 le1 m1 out0 Swd Hco Hsu Hfo Hz Ham Hsx.
  inv Hsx; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
  - match goal with He0 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He0 end.
    match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Swd in Hg; inv Hg end] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end.
    match goal with Ht : typeof (Evar _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
    match goal with E : _ ! LU._WarpDest = Some ?co' |- _ => first [constr_eq E Hco; fail 1 | rewrite Hco in E; inv E] end.
    match goal with Hf : field_offset _ _ _ = OK _ |- _ => rewrite Hfo in Hf; inv Hf end.
    rewrite Ptrofs.add_zero_l in *; match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev typeof] in *; try (rewrite Ham in *; discriminate) end.
    rewrite Ham in *; match goal with E : By_value _ = By_value _ |- _ => inv E end.
    match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia); eexists _, _; split; [eassumption | split; [eassumption | exact (conj Hst (conj eq_refl (conj eq_refl eq_refl)))]] end.
  - match goal with Ht : typeof (Evar _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end.
Qed.
Theorem op_full70_audio_menu_preserves_full :
  forall lp (f : LvlUpdFullBlocks) b_fd fd m va t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    Genv.find_funct_ptr (globalenv lp) b_fd = Some fd ->
    Forall (fun v => spec_val_no_blk (lb_dbgtxt (fb_lg f)) v /\ spec_val_no_blk (lb_dbgsel (fb_lg f)) v /\
                     spec_val_no_blk (lb_cred (fb_lg f)) v /\ spec_val_no_blk (lb_demo (fb_lg f)) v) va ->
    (fd = Internal IM.f_set_menu_mode \/ fd = Internal IM.f_get_dialog_id \/
     fd = Internal LU.f_pressed_pause \/ fd = Internal AE.f_sound_banks_disable \/
     fd = Internal AE.f_sound_banks_enable \/ fd = Internal SI.f_enable_background_sound \/
     fd = Internal SI.f_reset_volume \/ fd = Internal AE.f_set_audio_muted \/
     fd = Internal SI.f_raise_background_noise \/ fd = Internal SI.f_lower_background_noise \/
     fd = Internal SI.f_fadeout_music \/ fd = Internal LU.f_level_control_timer \/
     fd = Internal SF.f_check_if_should_set_warp_checkpoint \/ fd = Internal AR.f_play_transition) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m fd va t m' vr ->
    LvlUpdFullInv f m' /\ Mem.unchanged_on (lu_fb_W f) m m'.
Proof.
  intros lp f b_fd fd m va t m' vr H70 Habi Hm Hv Hff Hfa Hwhich Hfi Hfc.
  assert (Hu : Mem.unchanged_on (lu_fb_W f) m m').
  { destruct Hwhich as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]];
      try exact (op_full70_play_transition_frame_lu lp f m va t m' vr H70 Hm Hv Hfc);
      apply (op_full70_audio_menu_frames lp (lu_fb_W f) H70 (lu_fb_W_disj _ f lu_audio_av Hm lu_audio_av_notin_protected) m va t m' vr Hv);
      tauto. }
  destruct (lu_z4_nb_preserved lp (fb_save f) (fb_bm f) (fb_pool f) (fb_lg f) b_fd fd m va t m' vr H70 Habi (proj1 Hm) Hff Hfc (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) Hfa) as [Hvb' Hnb'].
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi)) as He'.
  split; [| exact Hu].
  exact (lu_unch_preserves_full f m m' He' Hu (Hv (fb_crs f) 0 ltac:(e_in_prot)) (Hv (fb_area f) 0 ltac:(e_in_prot)) Hfi).
Qed.

Theorem op_full70_initiate_warp_preserves :
  forall lp (f : LvlUpdFullBlocks) dl da dn a3 m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    (Int.unsigned (Int.zero_ext 8 dl) = 12 -> Int.unsigned (Int.zero_ext 8 da) = 1 -> Int.unsigned (Int.zero_ext 8 dn) = 10) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_initiate_warp) [Vint dl; Vint da; Vint dn; Vint a3] t m' vr ->
    LvlUpdFullInv f m' /\ Mem.unchanged_on (fun b _ => b <> lb_wdest (fb_lg f) /\ lu_fb_W f b 0) m m'.
Proof.
  intros lp f dl da dn a3 m t m' vr H70 Habi Hm Hv Hjrb [He Hb Ha Hs] Hfc.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (LO_lu : linkorder LU.prog lp) by e_lo_lu H70.
  destruct (linkorder_resolves_funct _ _ _ _ LO_lu (ltac:(vm_compute; reflexivity) : (prog_defmap LU.prog) ! LU._initiate_warp = Some (Gfun (Internal LU.f_initiate_warp)))) as [b_iw [Siw Hff_iw]].
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hwd_ok : lu_stmt_ok [LU._sWarpDest] [] [] [] (fn_body LU.f_initiate_warp) = true) by (vm_compute; reflexivity).
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_wdest (fb_lg f) /\ lu_fb_W f b 0) m m').
  { eapply lu_eval_funcall_ptr_writes_ok; [exact Hfc | exact Hwd_ok | vm_compute; reflexivity | | | intros ? ? ? ? _ [] | intros ? ? ? ? ? ? ? ? []].
    - intros b o [_ Hw]; exact (Hv b o Hw).
    - intros id b [<- | []] Hs0 o [Hn _]; rewrite Swd in Hs0; inv Hs0; exact (Hn eq_refl). }
  destruct (lu_z4_nb_preserved lp (fb_save f) (fb_bm f) (fb_pool f) (fb_lg f) b_iw (Internal LU.f_initiate_warp) m [Vint dl; Vint da; Vint dn; Vint a3] t m' vr H70 Habi (proj1 Hm) Hff_iw Hfc (lui_z4_vb _ _ _ _ He) (lui_z4_nb _ _ _ _ He) ltac:(repeat constructor)) as [Hvb' Hnb'].
  pose proof e_wd_cenv_ok as Hwdk; destruct ((prog_comp_env LU.prog) ! LU._WarpDest) as [wd_co|] eqn:Hwd_co; [| discriminate Hwdk].
  apply andb_prop in Hwdk as [Hwdk Hfg]; apply andb_prop in Hwdk as [Hwdk Hfn]; apply andb_prop in Hwdk as [Hwdk Hfa];
  apply andb_prop in Hwdk as [Hwdk Hfl]; apply andb_prop in Hwdk as [Hwdk Hft]; apply andb_prop in Hwdk as [Hcmp Hsu].
  assert (Hsu_wd : co_su wd_co = Struct) by (destruct (co_su wd_co); [reflexivity | discriminate Hsu]).
  apply e_fo_b_ok in Hft; apply e_fo_b_ok in Hfl; apply e_fo_b_ok in Hfa; apply e_fo_b_ok in Hfn; apply e_fo_b_ok in Hfg.
  assert (Hco : (genv_cenv (globalenv lp)) ! LU._WarpDest = Some wd_co) by exact (linkorder_genv_cenv_extends lp LU.prog LU._WarpDest wd_co LO_lu Hwd_co).
  assert (Hfo_ge : forall fld z, field_offset (prog_comp_env LU.prog) fld (co_members wd_co) = OK (z, Full) -> field_offset (genv_cenv (globalenv lp)) fld (co_members wd_co) = OK (z, Full)) by (intros fld z Hf; rewrite (linkorder_field_offset_agree_ge lp LU.prog fld (co_members wd_co) LO_lu Hcmp); exact Hf).
  assert (Hst_wd : forall le0 m0 fld ft z rhs ch t0 le1 m1 out0, field_offset (prog_comp_env LU.prog) fld (co_members wd_co) = OK (z, Full) -> 0 <= z <= 4 -> access_mode ft = By_value ch -> exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Sassign (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) fld ft) rhs) t0 le1 m1 out0 -> exists v v2, eval_expr (globalenv lp) empty_env le0 m0 rhs v /\ Cop.sem_cast v (typeof rhs) ft m0 = Some v2 /\ Mem.store ch m0 (lb_wdest (fb_lg f)) z v2 = Some m1 /\ t0 = E0 /\ le1 = le0 /\ out0 = Out_normal)
    by (intros le0 m0 fld ft z rhs ch t0 le1 m1 out0 Hfo Hz Ham Hsx; exact (e_st_wd (globalenv lp) (lb_wdest (fb_lg f)) wd_co le0 m0 fld ft z rhs ch t0 le1 m1 out0 Swd Hco Hsu_wd (Hfo_ge _ _ Hfo) Hz Ham Hsx)).
  assert (Hwt_l : exists wt wl wa wn,
    Mem.load Mint8unsigned m' (lb_wdest (fb_lg f)) 0 = Some (Vint wt) /\
    Mem.load Mint8unsigned m' (lb_wdest (fb_lg f)) 1 = Some (Vint wl) /\
    Mem.load Mint8unsigned m' (lb_wdest (fb_lg f)) 2 = Some (Vint wa) /\
    Mem.load Mint8unsigned m' (lb_wdest (fb_lg f)) 3 = Some (Vint wn) /\
    (Int.unsigned wt <> 0 -> Int.unsigned wl = 12 -> Int.unsigned wa = 1 -> Int.unsigned wn = 10)).
  { assert (Has_type : forall le0 m0 k t0 le1 m1 o0,
      exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Sassign (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) LU._type tuchar) (Econst_int k tint)) t0 le1 m1 o0 ->
      o0 = Out_normal /\ le1 = le0 /\ exists wt, Mem.load Mint8unsigned m1 (lb_wdest (fb_lg f)) 0 = Some (Vint wt)).
    { intros le0 m0 k t0 le1 m1 o0 Hs0; eapply (Hst_wd le0 m0 LU._type tuchar 0 _ Mint8unsigned) in Hs0; [| assumption | lia | reflexivity].
      destruct Hs0 as (v & v2 & He0 & Hc0 & Hst0 & -> & -> & ->); inv He0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      cbn [Cop.sem_cast Cop.classify_cast] in Hc0; inv Hc0; repeat split; try reflexivity; eexists; exact (Mem.load_store_same _ _ _ _ _ _ Hst0). }
    assert (Hkeep : forall (l : temp_env),
      l ! LU._destLevel = Some (Vint dl) -> l ! LU._destArea = Some (Vint da) ->
      l ! LU._destWarpNode = Some (Vint dn) -> l ! LU._arg3 = Some (Vint a3) ->
      forall id v, (id = LU._t'1 \/ id = LU._t'2 \/ id = LU._t'3) ->
      (PTree.set id v l) ! LU._destLevel = Some (Vint dl) /\
      (PTree.set id v l) ! LU._destArea = Some (Vint da) /\
      (PTree.set id v l) ! LU._destWarpNode = Some (Vint dn) /\
      (PTree.set id v l) ! LU._arg3 = Some (Vint a3)).
    { intros l H1 H2 H3 H4 id v [-> | [-> | ->]]; repeat split; rewrite PTree.gso by discriminate; assumption. }
    unfold LU.f_initiate_warp in Hfc; e_inv_fn Hfc.
    Local Ltac iw_step Hty Hst Hk :=
      destruct (Hty _ _ _ _ _ _ _ Hst) as (-> & -> & Hwt);
      exact (conj eq_refl (conj (proj1 Hk) (conj (proj1 (proj2 Hk)) (conj (proj1 (proj2 (proj2 Hk))) (conj (proj2 (proj2 (proj2 Hk))) Hwt))))).
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
      assert (Hif : forall le0 m0 t0 le_o m_o oo,
        le0 ! LU._destLevel = Some (Vint dl) -> le0 ! LU._destArea = Some (Vint da) ->
        le0 ! LU._destWarpNode = Some (Vint dn) -> le0 ! LU._arg3 = Some (Vint a3) ->
        exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 s1 t0 le_o m_o oo ->
        oo = Out_normal /\ le_o ! LU._destLevel = Some (Vint dl) /\ le_o ! LU._destArea = Some (Vint da) /\ le_o ! LU._destWarpNode = Some (Vint dn) /\ le_o ! LU._arg3 = Some (Vint a3) /\
        exists wt, Mem.load Mint8unsigned m_o (lb_wdest (fb_lg f)) 0 = Some (Vint wt)) end.
    { intros le0 m0 t0 le_o m_o oo Hd1 Hd2 Hd3 Hd4 Hs1.
      inv Hs1; match goal with Hb0 : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        [match goal with Hst : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => iw_step Has_type Hst (conj Hd1 (conj Hd2 (conj Hd3 Hd4))) end |].
      match goal with Hq1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hq1; [| intros ? ? ? ? Hss; inv Hss; reflexivity];
        destruct Hq1 as (? & ? & le_a & ? & Hsa1 & Hif2 & _); inv Hsa1 end.
      match goal with Hx : exec_stmt _ _ _ (PTree.set LU._t'1 ?vv _) _ _ _ _ _ _ |- _ =>
        pose proof (Hkeep le0 Hd1 Hd2 Hd3 Hd4 LU._t'1 vv (or_introl eq_refl)) as Ka end.
      inv Hif2; match goal with Hb0 : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        [match goal with Hst : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => iw_step Has_type Hst Ka end |].
      match goal with Hq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hss; inv Hss; reflexivity];
        destruct Hq2 as (? & ? & le_b & ? & Hsa2 & Hq3 & _); inv Hsa2 end.
      match goal with Hx : exec_stmt _ _ _ (PTree.set LU._t'2 ?vv _) _ _ _ _ _ _ |- _ =>
        pose proof (Hkeep _ (proj1 Ka) (proj1 (proj2 Ka)) (proj1 (proj2 (proj2 Ka))) (proj2 (proj2 (proj2 Ka))) LU._t'2 vv (or_intror (or_introl eq_refl))) as Kb end.
      match goal with Hq3 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hq3; [| intros ? ? ? ? Hss; inv Hss; reflexivity];
        destruct Hq3 as (? & ? & le_c & ? & Hsa3 & Hif3 & _); inv Hsa3 end.
      match goal with Hx : exec_stmt _ _ _ (PTree.set LU._t'3 ?vv _) _ _ _ _ _ _ |- _ =>
        pose proof (Hkeep _ (proj1 Kb) (proj1 (proj2 Kb)) (proj1 (proj2 (proj2 Kb))) (proj2 (proj2 (proj2 Kb))) LU._t'3 vv (or_intror (or_intror eq_refl))) as Kc end.
      inv Hif3; match goal with Hb0 : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        match goal with Hst : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => iw_step Has_type Hst Kc end. }
    assert (Hle_init : forall (l : temp_env),
      l = PTree.set LU._arg3 (Vint a3) (PTree.set LU._destWarpNode (Vint dn) (PTree.set LU._destArea (Vint da) (PTree.set LU._destLevel (Vint dl) (PTree.set LU._t'1 Vundef (PTree.set LU._t'2 Vundef (PTree.set LU._t'3 Vundef (PTree.empty val))))))) ->
      l ! LU._destLevel = Some (Vint dl) /\ l ! LU._destArea = Some (Vint da) /\ l ! LU._destWarpNode = Some (Vint dn) /\ l ! LU._arg3 = Some (Vint a3)).
    { intros l ->; repeat split; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)); rewrite PTree.gss; reflexivity. }
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
      eapply lu_seq_n in H; [| intros t0 le_o m_o oo Hs1;
        pose proof (Hle_init _ eq_refl) as (G1&G2&G3&G4); exact (proj1 (Hif _ _ _ _ _ _ G1 G2 G3 G4 Hs1))];
      destruct H as (? & ? & le_o & m_o & Hif_exec & Hrest1 & _) end.
    pose proof (Hle_init _ eq_refl) as (G1&G2&G3&G4).
    destruct (Hif _ _ _ _ _ _ G1 G2 G3 G4 Hif_exec) as (_ & Hl1 & Ha1 & Hn1 & Hg1 & [wt Hwt0]).
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hss; inv Hss; reflexivity]; destruct H as (? & ? & ? & m_l & Hs_l & Hrest2 & _) end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hss; inv Hss; reflexivity]; destruct H as (? & ? & ? & m_a & Hs_a & Hrest3 & _) end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hss; inv Hss; reflexivity]; destruct H as (? & ? & ? & m_n & Hs_n & Hs_g & _) end.
    eapply (Hst_wd _ _ LU._levelNum tuchar 1 _ Mint8unsigned) in Hs_l; [| assumption | lia | reflexivity]; destruct Hs_l as (vl & vl2 & He_l & Hc_l & Hst_l & _ & -> & _).
    inv He_l; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite Hl1 in *; match goal with E : Some _ = Some _ |- _ => inv E end; cbn [Cop.sem_cast Cop.classify_cast] in Hc_l; inv Hc_l.
    eapply (Hst_wd _ _ LU._areaIdx tuchar 2 _ Mint8unsigned) in Hs_a; [| assumption | lia | reflexivity]; destruct Hs_a as (va & va2 & He_a & Hc_a & Hst_a & _ & -> & _).
    inv He_a; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite Ha1 in *; match goal with E : Some _ = Some _ |- _ => inv E end; cbn [Cop.sem_cast Cop.classify_cast] in Hc_a; inv Hc_a.
    eapply (Hst_wd _ _ LU._nodeId tuchar 3 _ Mint8unsigned) in Hs_n; [| assumption | lia | reflexivity]; destruct Hs_n as (vn & vn2 & He_n & Hc_n & Hst_n & _ & -> & _).
    inv He_n; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite Hn1 in *; match goal with E : Some _ = Some _ |- _ => inv E end; cbn [Cop.sem_cast Cop.classify_cast] in Hc_n; inv Hc_n.
    eapply (Hst_wd _ _ LU._arg tuint 4 _ Mint32) in Hs_g; [| assumption | lia | reflexivity]; destruct Hs_g as (vg & vg2 & He_g & Hc_g & Hst_g & _ & -> & _).
    Local Ltac wd_oth Hs := erewrite Mem.load_store_other; [| exact Hs | right; first [left; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]].
    Local Ltac wd_sm Hs := pose proof (Mem.load_store_same _ _ _ _ _ _ Hs) as Ls; cbn [Val.load_result] in Ls; rewrite Int.zero_ext_idem in Ls by lia; exact Ls.
    exists wt, (Int.zero_ext 8 dl), (Int.zero_ext 8 da), (Int.zero_ext 8 dn); repeat split;
      [ wd_oth Hst_g; wd_oth Hst_n; wd_oth Hst_a; wd_oth Hst_l; exact Hwt0
      | wd_oth Hst_g; wd_oth Hst_n; wd_oth Hst_a; wd_sm Hst_l
      | wd_oth Hst_g; wd_oth Hst_n; wd_sm Hst_a
      | wd_oth Hst_g; wd_sm Hst_n
      | intros _ Hdl; exact (Hjrb Hdl) ]. }
  destruct (e_ext_upd_core f (lb_wdest (fb_lg f)) m m' ltac:(e_ne Hne Swd Ssv) ltac:(e_ne Hne Swd Ssf) ltac:(e_ne Hne Swd Scrs) ltac:(e_ne Hne Swd Slv) ltac:(e_ne Hne Swd Sar) ltac:(e_ne Hne Swd Scc) ltac:(e_ne Hne Swd Sbm) ltac:(e_ne Hne Swd Spo) Hu (Hv (fb_crs f) 0 ltac:(e_in_prot)) (Hv (fb_area f) 0 ltac:(e_in_prot)) Hb Ha Hs) as (Hb' & Ha' & Hs').
  assert (Hld : forall ch b o v, b <> lb_wdest (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v) by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  split; [constructor; [| exact Hb' | exact Ha' | exact Hs'] | exact Hu].
  destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 _ _]; constructor;
    [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sm Swd) ltac:(e_in_prot) L) P)
    | e_ld_other Hld Hne Sdm Swd I2 | e_ld_other Hld Hne Sdt Swd I3 | e_ld_other Hld Hne Sds Swd I4 | e_ld_other Hld Hne Scr Swd I5
    | destruct I6 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sdw Swd) ltac:(e_in_prot) L) P)
    | destruct I7 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Stu Swd) ltac:(e_in_prot) L) P)
    | destruct I8 as (x&L); exists x; e_ld_other Hld Hne Stt Swd L
    | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(e_ne Hne Sca Swd) ltac:(e_in_prot) L) P)
    | exact Hwt_l
    | destruct I11 as (x&L); exists x; e_ld_other Hld Hne Ssp Swd L | destruct I12 as (x&L); exists x; e_ld_other Hld Hne Smn Swd L
    | exact Hvb' | exact Hnb' ].
Qed.

