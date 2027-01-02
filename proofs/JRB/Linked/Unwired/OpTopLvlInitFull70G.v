(* OpTopLvlInitFull70G.v -- Exact ClightBigstep closures for                *)
(* `warp_area_idle`, `play_mode_change_level`, `play_mode_change_area`,     *)
(* and `basic_update` for Stub #9 (`<= 400L`).                              *)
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
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C
  OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module CM := camera.

(* 1. Small Composite Certificates & Frame Helpers *)
Local Lemma g_fo_eq_ok : forall ce f ms o,
  (match field_offset ce f ms with OK (o', Full) => Z.eqb o' o | _ => false end) = true -> field_offset ce f ms = OK (o, Full).
Proof. intros ce f ms o H; destruct (field_offset ce f ms) as [[o' []]|]; try discriminate; apply Z.eqb_eq in H; subst; reflexivity. Qed.
Local Lemma g_wd_type_ok :
  match (prog_comp_env LU.prog) ! LU._WarpDest with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      (match co_su co with Struct => true | Union => false end) &&
      (match field_offset (prog_comp_env LU.prog) LU._type (co_members co) with OK (o', Full) => Z.eqb o' 0 | _ => false end)
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma g_hud_flags_ok :
  match (prog_comp_env LU.prog) ! LU._HudDisplay with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      (match co_su co with Struct => true | Union => false end) &&
      (match field_offset (prog_comp_env LU.prog) LU._flags (co_members co) with OK (o', Full) => Z.eqb o' 10 | _ => false end)
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma g_dm_spm : (prog_defmap LU.prog) ! LU._set_play_mode = Some (Gfun (Internal LU.f_set_play_mode)). Proof. vm_compute; reflexivity. Qed.
Local Lemma g_dm_bu : (prog_defmap LU.prog) ! LU._basic_update = Some (Gfun (Internal LU.f_basic_update)). Proof. vm_compute; reflexivity. Qed.
Local Lemma g_dm_auo : (prog_defmap AR.prog) ! AR._area_update_objects = Some (Gfun (Internal AR.f_area_update_objects)). Proof. vm_compute; reflexivity. Qed.
Local Lemma g_dm_uhv : (prog_defmap LU.prog) ! LU._update_hud_values = Some (Gfun (Internal LU.f_update_hud_values)). Proof. vm_compute; reflexivity. Qed.
Local Lemma g_dm_uc : (prog_defmap CM.prog) ! CM._update_camera = Some (Gfun (Internal CM.f_update_camera)). Proof. vm_compute; reflexivity. Qed.

Local Ltac g_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac g_lo_lu H70 :=
  apply jrb_full_70_LO_tu; [exact H70 |
    unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest;
    apply in_or_app; left; apply in_or_app; left; repeat (try (apply in_eq); apply in_cons)].
Local Ltac g_in_prot := unfold lu_fb_W, lu_prot_W; simpl; tauto.
Local Lemma g_preserves_ttmr_or_tupd : forall lp (f : LvlUpdFullBlocks) (bx : block) m m',
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  (bx = lb_ttmr (fb_lg f) \/ bx = lb_tupd (fb_lg f)) ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  Mem.unchanged_on (fun b _ => b <> bx /\ lu_fb_W f b 0) m m' ->
  (forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') ->
  (exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr)) ->
  (exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu) ->
  LvlUpdFullInv f m ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f bx m m' Hm Hbx Hv Hu Hnb Htt' Htu' [He Hb Ha Hs].
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hbx_ne : forall i b, Genv.find_symbol (globalenv lp) i = Some b -> i <> LU._sTransitionTimer -> i <> LU._sTransitionUpdate -> b <> bx).
  { intros i b Hs0 N1 N2; destruct Hbx as [-> | ->]; [eapply Hne; [exact Hs0 | exact Stt | exact N1] | eapply Hne; [exact Hs0 | exact Stu | exact N2]]. }
  assert (Hld : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  assert (Hrev : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v).
  { intros ch b o v Hn Hw Hv0 Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
    destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
      [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hn Hw) Hv0) (Hp x Hx)) | exact Hal]
      | rewrite (Hld _ _ _ _ Hn Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b Hb0; exact (Plt_Ple_trans _ _ _ Hb0 (Mem.unchanged_on_nextblock _ _ _ Hu))).
  Local Ltac gn Hbx_ne Hs0 := eapply Hbx_ne; [exact Hs0 | apply Pos.eqb_neq; vm_compute; reflexivity | apply Pos.eqb_neq; vm_compute; reflexivity].
  assert (Hs' : spec_all4_jrb_star3_bit0 (fb_save f) m')
    by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb&L&Z); exists sb; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Ssv) ltac:(g_in_prot) L) Z)).
  split; [constructor; [| | | exact Hs'] | intros b o Hw; exact (Hvb b (Hv b o Hw))].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
      [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Sm) ltac:(g_in_prot) L) P)
      | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Sdm) ltac:(g_in_prot) I2)
      | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Sdt) ltac:(g_in_prot) I3)
      | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Sds) ltac:(g_in_prot) I4)
      | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Scr) ltac:(g_in_prot) I5)
      | destruct I6 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Sdw) ltac:(g_in_prot) L) P)
      | exact Htu' | exact Htt'
      | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Sca) ltac:(g_in_prot) L) P)
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Swd) ltac:(g_in_prot) L0) (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Swd) ltac:(g_in_prot) L1) (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Swd) ltac:(g_in_prot) L2) (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Swd) ltac:(g_in_prot) L3) P))))
      | destruct I11 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(gn Hbx_ne Ssp) ltac:(g_in_prot) L)
      | destruct I12 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(gn Hbx_ne Smn) ltac:(g_in_prot) L)
      | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4))))
      | exact (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4))))].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Ssf) ltac:(g_in_prot) L1) H1)
      | exists crs, lvl; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Scrs) ltac:(g_in_prot) L2) (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Slv) ltac:(g_in_prot) L3) (conj H2 H3)))
      | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Scc) ltac:(g_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ ltac:(gn Hbx_ne Sbm) ltac:(g_in_prot) (H5 aidx (Hrev _ (fb_area f) _ _ ltac:(gn Hbx_ne Sar) ltac:(g_in_prot) (Hv (fb_area f) 0 ltac:(g_in_prot)) La) (Hrev _ (fb_crs f) _ _ ltac:(gn Hbx_ne Scrs) ltac:(g_in_prot) (Hv (fb_crs f) 0 ltac:(g_in_prot)) Lc)))].
  - intros Lc La.
    assert (Lc0 : Mem.load Mint16signed m (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (apply (Hrev _ (fb_crs f)); [gn Hbx_ne Scrs | g_in_prot | exact (Hv (fb_crs f) 0 ltac:(g_in_prot)) | exact Lc]).
    assert (La0 : Mem.load Mint16signed m (fb_area f) 0 = Some (Vint (Int.repr 1))) by (apply (Hrev _ (fb_area f)); [gn Hbx_ne Sar | g_in_prot | exact (Hv (fb_area f) 0 ltac:(g_in_prot)) | exact La]).
    destruct (Ha Lc0 La0) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Sbm) ltac:(g_in_prot) Lact) HR) |].
    split; [exists py; exact (conj (Hld _ _ _ _ ltac:(gn Hbx_ne Sbm) ltac:(g_in_prot) Lpy) Hpy) |].
    split; [exists bp, om, ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ ltac:(gn Hbx_ne Sbm) ltac:(g_in_prot) Lmo) | exact (Hld _ _ _ _ ltac:(gn Hbx_ne Spo) ltac:(g_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0 & HR' & Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [gn Hbx_ne Sbm | g_in_prot | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

Local Lemma g_sassign_ttmr_preserves : forall lp (f : LvlUpdFullBlocks) rhs le m t le' m' out,
  LvlUpdFullBlocksMatch (globalenv lp) f -> (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  LvlUpdFullInv f m -> (typeof rhs = tint \/ typeof rhs = tshort) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Evar LU._sTransitionTimer tshort) rhs) t le' m' out ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f rhs le m t le' m' out Hm Hv Hfi Hty Hst; pose proof (proj1 Hm) as (Sm&Sdm&Sca&Swd&Stu&Stt&_).
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stt in Hg; inv Hg end] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; rename Hm0 into Hst_m end.
  assert (Hv_int : forall v0 v1, Cop.sem_cast v0 (typeof rhs) tshort m = Some v1 -> exists k, v1 = Vint k).
  { intros v0 v1 Hc; destruct Hty as [Ht|Ht]; rewrite Ht in Hc; destruct v0; cbn [Cop.sem_cast Cop.classify_cast] in Hc; try discriminate Hc; inv Hc; eexists; reflexivity. }
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some ?v |- _ => destruct (Hv_int _ _ Hc) as [k ->] end.
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_ttmr (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ [N _]; exact (N eq_refl)]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') by (intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m]; exact I).
  match goal with H : access_mode tshort = By_value _ |- _ => cbn [access_mode] in H; inv H end.
  assert (Htt' : exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr)) by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_m) as Ls; cbn [Val.load_result] in Ls; eexists; exact Ls).
  assert (Hne_ut : lb_tupd (fb_lg f) <> lb_ttmr (fb_lg f)) by (eapply Genv.global_addresses_distinct; [| exact Stu | exact Stt]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Htu' : exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu)
    by (destruct (lui_tupd_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (vtu&L&P); exists vtu; split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_m _ _ _ (or_introl Hne_ut)); exact L | exact P]).
  exact (g_preserves_ttmr_or_tupd lp f (lb_ttmr (fb_lg f)) m m' Hm (or_introl eq_refl) Hv Hu Hnb Htt' Htu' Hfi).
Qed.

Local Lemma g_sassign_tupd_null_preserves : forall lp (f : LvlUpdFullBlocks) ty_fn rhs le m t le' m' out,
  LvlUpdFullBlocksMatch (globalenv lp) f -> (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  LvlUpdFullInv f m -> rhs = Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid) ->
  (exists ps r cc, ty_fn = tptr (Tfunction ps r cc)) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Evar LU._sTransitionUpdate ty_fn) rhs) t le' m' out ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f ty_fn rhs le m t le' m' out Hm Hv Hfi -> (ps&r&cc&->) Hst; pose proof (proj1 Hm) as (Sm&Sdm&Sca&Swd&Stu&Stt&_).
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stu in Hg; inv Hg end] end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; rename Hm0 into Hst_m end.
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_tupd (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ [N _]; exact (N eq_refl)]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') by (intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m]; exact I).
  match goal with H : access_mode _ = By_value _ |- _ => first [cbn [access_mode] in H; inv H | idtac] end.
  assert (Htu' : exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu)
    by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_m) as Ls; cbn [Val.load_result Mptr Archi.ptr64] in Ls; exists (Vint Int.zero); exact (conj Ls (or_introl eq_refl))).
  assert (Hne_tu : lb_ttmr (fb_lg f) <> lb_tupd (fb_lg f)) by (eapply Genv.global_addresses_distinct; [| exact Stt | exact Stu]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Htt' : exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr))
    by (destruct (lui_ttmr_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (tmr&L); exists tmr; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_m _ _ _ (or_introl Hne_tu)); exact L).
  exact (g_preserves_ttmr_or_tupd lp f (lb_tupd (fb_lg f)) m m' Hm (or_intror eq_refl) Hv Hu Hnb Htt' Htu' Hfi).
Qed.

Local Lemma g_st_hud_flags : forall (ge : genv) (b_hd : block) (hco : composite) le m t le' m' out,
  Genv.find_symbol ge LU._gHudDisplay = Some b_hd ->
  (genv_cenv ge) ! LU._HudDisplay = Some hco ->
  field_offset (genv_cenv ge) LU._flags (co_members hco) = OK (10, Full) ->
  exec_stmt function_entry2 ge empty_env le m (Sassign (Efield (Evar LU._gHudDisplay (Tstruct LU._HudDisplay noattr)) LU._flags tshort) (Econst_int (Int.repr 0) tint)) t le' m' out ->
  Mem.store Mint16signed m b_hd 10 (Vint Int.zero) = Some m'.
Proof.
  intros ge b_hd hco le m t le' m' out Shd Hco Hfo Hst.
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [| match goal with Ht : typeof (Evar _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
  match goal with He0 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He0 end.
  match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Shd in Hg; inv Hg end] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end.
  match goal with Ht : typeof (Evar _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with E : _ ! LU._HudDisplay = Some ?co' |- _ => first [constr_eq E Hco; fail 1 | rewrite Hco in E; inv E] end.
  match goal with Hf : field_offset _ _ _ = OK _ |- _ => rewrite Hfo in Hf; inv Hf end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof] in Hc; inv Hc end.
  rewrite Ptrofs.add_zero_l in *; match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with H : access_mode tshort = By_value _ |- _ => cbn [access_mode] in H; inv H end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_repr in Hm0 by (change Ptrofs.max_unsigned with 4294967295; lia); change (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Hm0; exact Hm0 end.
Qed.

Local Lemma g_sassign_hud_flags_zero_preserves : forall lp (f : LvlUpdFullBlocks) le m t le' m' out,
  jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Efield (Evar LU._gHudDisplay (Tstruct LU._HudDisplay noattr)) LU._flags tshort) (Econst_int (Int.repr 0) tint)) t le' m' out ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f le m t le' m' out H70 Hm Hv Hfi Hst; assert (LO_lu : linkorder LU.prog lp) by g_lo_lu H70.
  pose proof (proj1 Hm) as (_&_&_&_&_&_&_&_&_&_&_&_&_&Shd).
  pose proof g_hud_flags_ok as Hhk; destruct ((prog_comp_env LU.prog) ! LU._HudDisplay) as [hco|] eqn:Ehco; [| discriminate Hhk].
  apply andb_prop in Hhk as [Hhk Hfl]; apply andb_prop in Hhk as [Hcmp Hsu].
  assert (Hco : (genv_cenv (globalenv lp)) ! LU._HudDisplay = Some hco) by exact (linkorder_genv_cenv_extends lp LU.prog LU._HudDisplay hco LO_lu Ehco).
  assert (Hfo : field_offset (genv_cenv (globalenv lp)) LU._flags (co_members hco) = OK (10, Full))
    by (rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._flags (co_members hco) LO_lu Hcmp); exact (g_fo_eq_ok _ _ _ _ Hfl)).
  pose proof (g_st_hud_flags _ _ _ _ _ _ _ _ _ Shd Hco Hfo Hst) as Hst_m.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected LU._gHudDisplay _ ltac:(unfold lu_audio_av; simpl; tauto) Shd) as Hdisj.
  assert (Hu : Mem.unchanged_on (lu_fb_W f) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ Hw; exact (Hdisj i Hw)]).
  assert (Hvb : forall b0, Mem.valid_block m b0 -> Mem.valid_block m' b0) by (intros b0 Hb0; eapply Mem.store_valid_block_1; [exact Hst_m | exact Hb0]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') by (intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m]; exact I).
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4); destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4)))) (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f m m' He' Hu (Hv (fb_crs f) 0 ltac:(g_in_prot)) (Hv (fb_area f) 0 ltac:(g_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu)).
Qed.

(* 2. `warp_area_idle`, `play_mode_change_level`, `play_mode_change_area`, `basic_update` *)
Local Lemma g_ld_wd_type : forall (ge : genv) (b_wd : block) (wd_co : composite) le m v,
  Genv.find_symbol ge LU._sWarpDest = Some b_wd ->
  (genv_cenv ge) ! LU._WarpDest = Some wd_co ->
  field_offset (genv_cenv ge) LU._type (co_members wd_co) = OK (0, Full) ->
  eval_expr ge empty_env le m (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) LU._type tuchar) v ->
  Mem.load Mint8unsigned m b_wd 0 = Some v.
Proof.
  intros ge b_wd wd_co le m v Swd Hco Hfo He.
  inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [match goal with He0 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He0 end;
     match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Swd in Hg; inv Hg end] end;
     match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
     match goal with Ht : typeof (Evar _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
     match goal with E : _ ! LU._WarpDest = Some ?co' |- _ => first [constr_eq E Hco; fail 1 | rewrite Hco in E; inv E] end;
     match goal with Hf : field_offset _ _ _ = OK _ |- _ => rewrite Hfo in Hf; inv Hf; rewrite Ptrofs.add_zero_l in * end
    | match goal with Ht : typeof (Evar _ _) = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode typeof tuchar] in *; try discriminate end.
  match goal with H : By_value Mint8unsigned = By_value _ |- _ => inv H end.
  match goal with H1 : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in H1; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in H1; exact H1 end.
Qed.

Theorem op_full70_warp_area_idle :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 0 = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_warp_area) nil t m' vr ->
    t = E0 /\ m' = m.
Proof.
  intros lp f m t m' vr H70 Hm Hwt Hfc; pose proof (proj1 Hm) as (_&_&_&Swd&_).
  assert (LO_lu : linkorder LU.prog lp) by g_lo_lu H70.
  pose proof g_wd_type_ok as Hwdk; destruct ((prog_comp_env LU.prog) ! LU._WarpDest) as [wd_co|] eqn:Hwd_co; [| discriminate Hwdk].
  apply andb_prop in Hwdk as [Hwdk Hft]; apply andb_prop in Hwdk as [Hcmp _].
  assert (Hfo : field_offset (genv_cenv (globalenv lp)) LU._type (co_members wd_co) = OK (0, Full))
    by (rewrite (linkorder_field_offset_agree_ge lp LU.prog LU._type (co_members wd_co) LO_lu Hcmp); exact (g_fo_eq_ok _ _ _ _ Hft)).
  assert (Hco : (genv_cenv (globalenv lp)) ! LU._WarpDest = Some wd_co) by exact (linkorder_genv_cenv_extends lp LU.prog LU._WarpDest wd_co LO_lu Hwd_co).
  unfold LU.f_warp_area in Hfc; g_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
    destruct H as (?&?&?&m0&Hs1&Hif&->); inv Hs1 end.
  match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    pose proof (g_ld_wd_type _ _ _ _ _ _ Swd Hco Hfo He) as Hl0; rewrite Hwt in Hl0; inv Hl0 end.
  inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [exfalso | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end; rewrite ?E0_left; split; reflexivity].
  match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ho : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => cbn in Ho; inv Ho end.
  match goal with Hb : Cop.bool_val _ _ _ = Some true |- _ => cbn [Cop.bool_val Val.of_bool] in Hb; discriminate Hb end.
Qed.

Theorem op_full70_play_mode_change_level_full :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_basic_update) [Vptr (lb_ttmr (fb_lg f)) Ptrofs.zero] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_play_mode_change_level) nil t m' vr ->
    LvlUpdFullInv f m'.
Proof.
  intros lp f m t m' vr H70 Hm Hv Hfi Hbu Hfc; pose proof (proj1 Hm) as (_&_&_&_&Stu&Stt&_&_&_&_&_&_&Sbas&_).
  assert (LO_lu : linkorder LU.prog lp) by g_lo_lu H70.
  destruct (linkorder_resolves_internal lp LU.prog LU._basic_update LU.f_basic_update LO_lu g_dm_bu) as [bb [Sbb Hfb]].
  rewrite Sbas in Sbb; inv Sbb.
  destruct (lui_tupd_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (vtu & Htu & Hvtu).
  unfold LU.f_play_mode_change_level in Hfc; g_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs;
      eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity];
      destruct Hs as (?&?&?&?&?&Hif&_); inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
         eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end
      | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end]];
    destruct H as (?&?&?&ma1&Htu_blk&Htail&_) end.
  assert (H1 : LvlUpdFullInv f ma1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma1 b)).
  { eapply lu_seq_n in Htu_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Htu_blk as (?&?&?&m0&Hs6&Hif&_).
    inv Hs6; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Stu | reflexivity]; rewrite Htu in He; inv He end.
    inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi Hv) end].
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m0'&Hs7&Hsc&_) end.
    inv Hs7; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Stu | reflexivity]; rewrite Htu in He; inv He end.
    destruct Hvtu as [-> | [-> | ->]].
    - exfalso;
        match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hi; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hs0 : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hs0; inv Hs0 end;
        match goal with Ho : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => cbn in Ho; inv Ho end;
        match goal with Hb : Cop.bool_val _ _ _ = Some true |- _ => cbn [Cop.bool_val Val.of_bool] in Hb; discriminate Hb end.
    - inv Hsc; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; discriminate Hfp end.
    - inv Hsc; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfb in Hfp; inv Hfp end;
      match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
      match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
      match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
      match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stt in Hg; inv Hg end] end;
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end;
      exact (Hbu m0' _ ma1 _ Hv Hfi ltac:(eassumption)). }
  destruct H1 as [Hfi1 Hv1].
  assert (Hdec_step : forall le0 m0 t0 le_o m_o oo,
    LvlUpdFullInv f m0 -> (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0
      (Ssequence (Ssequence (Sset LU._t'5 (Evar LU._sTransitionTimer tshort)) (Sset LU._t'1 (Ecast (Ebinop Osub (Etempvar LU._t'5 tshort) (Econst_int (Int.repr 1) tint) tint) tshort)))
                 (Sassign (Evar LU._sTransitionTimer tshort) (Etempvar LU._t'1 tshort))) t0 le_o m_o oo ->
    oo = Out_normal /\ LvlUpdFullInv f m_o /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_o b)).
  { intros le0 m0 t0 le_o m_o oo Hfi0 Hv0 Hd; eapply lu_seq_n in Hd; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hs0&_); inv Hs0; reflexivity].
    destruct Hd as (?&?&?&m0'&Hs1&Hsa&_); assert (m0' = m0) by (eapply lu_seq_n in Hs1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hs1 as (?&?&?&?&Ha&Hb&_); inv Ha; inv Hb; reflexivity); subst m0'.
    split; [assert (oo = Out_normal) by (inv Hsa; reflexivity); assumption | eapply g_sassign_ttmr_preserves; [exact Hm | exact Hv0 | exact Hfi0 | | exact Hsa]; right; reflexivity]. }
  assert (Hblk_step : forall le0 m0 t0 le_o m_o oo,
    LvlUpdFullInv f m0 -> (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (match fn_body LU.f_play_mode_change_level with Ssequence _ (Ssequence s _) => s | _ => Sskip end) t0 le_o m_o oo ->
    LvlUpdFullInv f m_o /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_o b)).
  { intros le0 m0 t0 le_o m_o oo Hfi0 Hv0 Hbk; cbn [LU.f_play_mode_change_level fn_body] in Hbk.
    eapply lu_seq_n in Hbk; [| intros ? ? ? ? Hd; exact (proj1 (Hdec_step _ _ _ _ _ _ Hfi0 Hv0 Hd))].
    destruct Hbk as (?&?&?&ma2&Hdec&Hif2&_); destruct (Hdec_step _ _ _ _ _ _ Hfi0 Hv0 Hdec) as (_&Hfi2&Hv2).
    inv Hif2; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi2 Hv2) end].
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma3&Hhud&Hr1&_) end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma4&Htt&Hr2&_) end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma5&Htu0&Hret_blk&_) end.
    destruct (g_sassign_hud_flags_zero_preserves lp f _ ma2 _ _ ma3 _ H70 Hm Hv2 Hfi2 Hhud) as [Hfi3 Hv3].
    assert (Ht4 : LvlUpdFullInv f ma4 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma4 b)) by (eapply g_sassign_ttmr_preserves; [exact Hm | exact Hv3 | exact Hfi3 | | exact Htt]; left; reflexivity).
    destruct Ht4 as [Hfi4 Hv4].
    assert (Ht5 : LvlUpdFullInv f ma5 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma5 b)) by (eapply g_sassign_tupd_null_preserves; [exact Hm | exact Hv4 | exact Hfi4 | reflexivity | do 3 eexists; reflexivity | exact Htu0]).
    destruct Ht5 as [Hfi5 Hv5].
    eapply lu_seq_n in Hret_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hret_blk as (?&?&?&ma5'&Hst2&Hif3&_).
    assert (ma5' = ma5) by (inv Hst2; reflexivity); subst ma5'.
    inv Hif3; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&ma5''&Hs&Hret&_);
        assert (ma5'' = ma5) by (inv Hs; reflexivity); subst ma5'';
        assert (m_o = ma5) by (inv Hret; reflexivity); subst m_o; exact (conj Hfi5 Hv5) end. }
  inv Htail; [destruct (Hblk_step _ _ _ _ _ _ Hfi1 Hv1 ltac:(eassumption)) as [Hfi' _];
              match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret; exact Hfi' end
             | exact (proj1 (Hblk_step _ _ _ _ _ _ Hfi1 Hv1 ltac:(eassumption)))].
Qed.

Theorem op_full70_basic_update_preserves :
  forall lp (f : LvlUpdFullBlocks) arg m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_area_update_objects) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_update_hud_values) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_update_camera) [cam_p] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_basic_update) [arg] t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f arg m t m' vr H70 Hm Hv Hfi Hao Hud Hcam Hfc; assert (LO_lu : linkorder LU.prog lp) by g_lo_lu H70.
  assert (LO_ar : linkorder AR.prog lp) by g_lo_lu H70.
  assert (LO_cm : linkorder CM.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; left; apply in_or_app; right; cbn [map snd]; repeat (first [apply in_eq | apply in_cons])]).
  unfold LU.f_basic_update in Hfc; g_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma1&Hc1&Hrest&_) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma2&Hc2&Htail&_) end.
  assert (H1 : LvlUpdFullInv f ma1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma1 b)).
  { destruct (linkorder_resolves_internal lp AR.prog AR._area_update_objects AR.f_area_update_objects LO_ar g_dm_auo) as [b0 [Hs0 Hf0]];
    inv Hc1; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hs0 | do 3 eexists; reflexivity]; subst end;
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hf0 in Hfp; inv Hfp end;
    match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end; exact (Hao _ _ _ _ Hv Hfi ltac:(eassumption)). }
  destruct H1 as [Hfi1 Hv1].
  assert (Hb2 : LvlUpdFullInv f ma2 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma2 b)).
  { destruct (linkorder_resolves_internal lp LU.prog LU._update_hud_values LU.f_update_hud_values LO_lu g_dm_uhv) as [b0 [Hs0 Hf0]];
    inv Hc2; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hs0 | do 3 eexists; reflexivity]; subst end;
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hf0 in Hfp; inv Hfp end;
    match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end; exact (Hud _ _ _ _ Hv1 Hfi1 ltac:(eassumption)). }
  destruct Hb2 as [Hfi2 Hv2].
  eapply lu_seq_n in Htail; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Htail as (?&?&?&ma2'&Hs1&Hif&_).
  assert (ma2' = ma2) by (inv Hs1; reflexivity); subst ma2'.
  inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
    [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi2 Hv2) end].
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&m_a&Hs2&Hr&_) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&m_b&Hs3&Hc3&_) end.
  assert (m_a = ma2) by (inv Hs2; reflexivity); subst m_a; assert (m_b = ma2) by (inv Hs3; reflexivity); subst m_b.
  destruct (linkorder_resolves_internal lp CM.prog CM._update_camera CM.f_update_camera LO_cm g_dm_uc) as [b0 [Hs0 Hf0]];
  inv Hc3; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hs0 | do 3 eexists; reflexivity]; subst end;
  match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hf0 in Hfp; inv Hfp end;
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
  match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
  exact (Hcam _ ma2 _ m' _ Hv2 Hfi2 ltac:(eassumption)).
Qed.
