(* ======================================================================= *)
(* PauseCall.v -- the real play_mode_paused call between the poll and the    *)
(* draw of a paused frame.                                                   *)
(*   pause_w      in PLAY_MODE_PAUSED no warp is pending.  FfWorld.warp_w    *)
(*                says this for NORMAL only, and an unpause sets NORMAL.     *)
(*   pause_keeps  the call keeps mem_ok, phiw, plat_still, obj_w, the lid    *)
(*                rule and pause_w, and the mode after it is PAUSED or       *)
(*                NORMAL; or the player left the course (CHANGE_LEVEL).      *)
(*   tail_pause   the end of play_mode_normal gives pause_w, if the slice    *)
(*                starts in NORMAL.                                          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking Errors.
From SM64.Generated Require mario level_update audio_external sound_init ingame_menu save_file camera area.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked RealFrameValue AGates CensusV2 RestSurface MWFReal SpawnInit
  MathGeomBodies MathGeomGated MathBodies LinkedTwelve MtxfBody SaveFileBody
  ObjExtBodies AudioBodies OsDmaFloor.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require NoAImpliesNoFlyTwelve SaveDoSaveBody.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim LevelGvars LevelFlank LevelWalk RenderKeep.
From SM64.Proofs.WMotRRequiresA Require LevelWarp LevelKeep AudioInv FfWorld LvlSave.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

Ltac vr := vm_compute; reflexivity.

(* ---- 1. the call, cut at its two menu tests ---- *)
Definition PMP : statement := fn_body LU.f_play_mode_paused.
Definition branch (s : statement) : statement * statement :=
  match s with Ssequence _ (Sifthenelse _ a b) => (a, b) | _ => (Sskip, Sskip) end.
Definition pp_menu : statement := fst (branch (sq1 PMP)).
Definition pp_go : statement := fst (branch (snd (branch (sq1 PMP)))).
Definition pp_exit : statement := snd (branch (snd (branch (sq1 PMP)))).

(* what an unpause may write, but sWarpDest: PMX = the mode and lvl_safe_gvars *)
Definition MMX : list ident := [ingame_menu._gMenuMode].

Section PK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm_sym : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hfloor : os_dma_floor.
  Notation G := (lp_ge lp).
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation OF := (ow_facts bm MWF).
  Notation phiw := (RenderKeep.phiw lp bm).
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Let Hspawn := NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0.

  Definition mode_is (k : Z) (m : mem) : Prop :=
    forall b, Genv.find_symbol G LU._sCurrPlayMode = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr k)).
  Definition pause_w (m : mem) : Prop :=
    forall bp bw, Genv.find_symbol G LU._sCurrPlayMode = Some bp -> Genv.find_symbol G LU._sWarpDest = Some bw ->
      Mem.load Mint16signed m bp 0 = Some (Vint (Int.repr 2)) -> Mem.load Mint8unsigned m bw 0 = Some (Vint Int.zero).
  (* update_level's switch calls play_mode_paused in PLAY_MODE_PAUSED only *)
  Definition pause_call (m m' : mem) : Prop :=
    mode_is 2 m /\ exists t v, eval_funcall function_entry2 G m (Internal LU.f_play_mode_paused) nil t m' v.

  (* ---- 2. raise_background_noise ---- *)
  Let LOx := linked12_LO_audio_external lp H12.
  Let LOs := linked12_LO_sound_init lp H12.
  Let LOi := linked12_LO_ingame_menu lp H12.
  Let LOl := linked12_LO_lvl lp H12.
  Notation lf := (lfun lp bm bc oc0 SafeB PMX).
  Ltac ids_l :=
    let g := fresh "g" in let Hg := fresh "Hg" in
    intros g Hg; cbn [mem_id existsb] in Hg;
    repeat (apply orb_true_iff in Hg as [Hg | Hg];
            [ apply Pos.eqb_eq in Hg; subst g; assumption | ]);
    discriminate Hg.
  Ltac lvp q LO f gt ids :=
    refine (lfun_of_body lp bm bc oc0 SafeB PMX q _ f LO _ _ _);
    [ vr
    | apply (lv_body lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor PMX sb_pm gt NOID ids f); [ vr | ids_l ]
    | apply (lv_body_ai lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor PMX sb_pm gt NOID ids f); [ vr | ids_l ] ].
  Lemma p_muted : lf AX._set_audio_muted.
  Proof. lvp AX.prog LOx AX.f_set_audio_muted NOGT NOID. Qed.
  Lemma p_fade_normal : lf AX._seq_player_fade_to_normal_volume.
  Proof. lvp AX.prog LOx AX.f_seq_player_fade_to_normal_volume gt_sp NOID. Qed.
  Lemma p_fade_target : lf AX._seq_player_fade_to_target_volume.
  Proof. lvp AX.prog LOx AX.f_seq_player_fade_to_target_volume gt_sp NOID. Qed.
  Lemma p_bbmf : lf AX._begin_background_music_fade.
  Proof.
    pose proof p_fade_normal. pose proof p_fade_target.
    lvp AX.prog LOx AX.f_begin_background_music_fade NOGT [AX._seq_player_fade_to_normal_volume; AX._seq_player_fade_to_target_volume].
  Qed.
  Lemma p_unlower : lf AX._seq_player_unlower_volume.
  Proof.
    pose proof p_bbmf. pose proof p_fade_normal.
    lvp AX.prog LOx AX.f_seq_player_unlower_volume NOGT [AX._begin_background_music_fade; AX._seq_player_fade_to_normal_volume].
  Qed.
  Lemma p_raise : lf SI._raise_background_noise.
  Proof.
    pose proof p_unlower. pose proof p_muted.
    lvp SI.prog LOs SI.f_raise_background_noise NOGT [AX._seq_player_unlower_volume; AX._set_audio_muted].
  Qed.
  Definition go_ids : list ident := [SI._raise_background_noise; LU._set_play_mode].
  Lemma go_ids_ok : forall g, mem_id g go_ids = true -> lf g.
  Proof.
    pose proof p_raise. pose proof (lfp_set_play_mode lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor). ids_l.
  Qed.

  (* the same call off gSaveBuffer *)
  Notation nf := (lfun_of lp bm bc oc0 SafeB LvlSave.NY).
  Ltac nbp q LO f gt ids :=
    refine (LvlSave.nfun_body lp bm bc oc0 SafeB LvlSave.NY q _ f LO _ _);
    [ vr | apply (LvlSave.nb_body lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 LvlSave.NY gt NOID ids f); [ vr | ids_l ] ].
  Lemma n_unlower : nf AX._seq_player_unlower_volume.
  Proof.
    pose proof (LvlSave.n_bbmf lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0).
    pose proof (LvlSave.n_fade_normal lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0).
    nbp AX.prog LOx AX.f_seq_player_unlower_volume NOGT [AX._begin_background_music_fade; AX._seq_player_fade_to_normal_volume].
  Qed.
  Lemma n_raise : nf SI._raise_background_noise.
  Proof.
    pose proof n_unlower. pose proof (LvlSave.n_set_audio_muted lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0).
    nbp SI.prog LOs SI.f_raise_background_noise NOGT [AX._seq_player_unlower_volume; AX._set_audio_muted].
  Qed.
  Lemma n_go : forall g, mem_id g go_ids = true -> nf g.
  Proof.
    pose proof n_raise. pose proof (LvlSave.n_spm lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0). ids_l.
  Qed.
  Lemma n_menu : lfun_of lp bm bc oc0 SafeB MMX IML._set_menu_mode.
  Proof.
    refine (LvlSave.nfun_body lp bm bc oc0 SafeB MMX IML.prog _ IML.f_set_menu_mode LOi _ _);
    [ vr | apply (LvlSave.nb_body lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 MMX NOGT NOID NOID IML.f_set_menu_mode); [ vr | ids_l ] ].
  Qed.

  (* ---- 3. the three arms ---- *)
  Lemma nbg : forall Xs ids s le m t le' m' out, LvlSave.nb_stmt_chk Xs ids s = true ->
    (forall g, mem_id g ids = true -> lfun_of lp bm bc oc0 SafeB Xs g) -> xs le m s t le' m' out -> OF m -> OF m' /\ fx lp bm Xs m m'.
  Proof.
    intros Xs ids s le m t le' m' out C I X O.
    exact (LvlSave.nb_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Xs ids s C I le m t le' m' out X O).
  Qed.
  (* CAM_MOVE_PAUSE_SCREEN off: bit 11 stays *)
  Lemma flag_store : forall le m t le' m' out, xs le m (sq1 (sq2 pp_go)) t le' m' out -> OF m -> OF m' /\ LvlSave.fxf lp bm m m'.
  Proof.
    intros le m t le' m' out Hx Hok.
    destruct (nbg LvlSave.NX NOID (sq1 (sq2 pp_go)) _ _ _ _ _ _ ltac:(vr) ltac:(intros g Hg; discriminate Hg) Hx Hok) as (Hok' & F).
    split; [ exact Hok' | ]. split; [ exact F | ]. intros bf Sf f L.
    cbv [pp_go PMP branch sq1 sq2 fst snd fn_body LU.f_play_mode_paused] in Hx.
    apply LevelWarp.seq_plain in Hx as (t1 & le1 & m1 & t2 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v & Hv & -> & -> & _). eapply ev_gvar in Hv; [ | apply PTree.gempty | reflexivity ].
    destruct Hv as (b & Hs & Hv). change LU._gCameraMovementFlags with LvlSave.FLG in Hs. rewrite Sf in Hs. injection Hs as <-.
    cbn [Mem.loadv] in Hv. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hv. rewrite L in Hv. injection Hv as <-.
    apply assign_inv in Hx as (b & o & bf0 & v2 & v & Hl & Hr & Hc & Ha & _ & _).
    inv Hl; [ match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end | ].
    match goal with H : _ = Some ?x |- _ => tryif constr_eq x bf then fail else (assert (x = bf) as -> by (change LU._gCameraMovementFlags with LvlSave.FLG in H; change (globalenv lp) with G in H; congruence)) end.
    apply ev_binop in Hr as (x1 & x2 & E1 & E2 & Hr). apply ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
    assert (x2 = Vint (Int.not (Int.repr 32768))) as ->.
    { inv E2; [ | match goal with H : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv H end ].
      match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_const in H; subst end.
      match goal with H : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end. reflexivity. }
    cbn [typeof] in Hr. cbn in Hr. injection Hr as <-.
    cbn in Hc. injection Hc as <-.
    inv Ha; try match goal with H : access_mode _ = By_copy |- _ => discriminate H end.
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; change (Ptrofs.unsigned Ptrofs.zero) with 0 in H; apply Mem.load_store_same in H; rewrite H end.
    cbn [Val.load_result]. eexists. split; [ reflexivity | ].
    rewrite !Int.bits_sign_ext by (vm_compute; repeat split; congruence). change (if zlt 11 16 then 11 else 16 - 1) with 11.
    rewrite Int.bits_and by (vm_compute; split; congruence). change (Int.testbit (Int.not (Int.repr 32768)) 11) with true. apply andb_true_r.
  Qed.

  Lemma go_arm : forall le m t le' m' out bp, Genv.find_symbol G LU._sCurrPlayMode = Some bp ->
    xs le m pp_go t le' m' out -> OF m ->
    OF m' /\ fx lp bm PMX m m' /\ LvlSave.fxf lp bm m m' /\ cl_rel G m m'
    /\ (AudioInv.AudioInv G m -> AudioInv.AudioInv G m') /\ Mem.load Mint16signed m' bp 0 = Some (Vint Int.zero).
  Proof.
    intros le m t le' m' out bp Hbp Hx Hok.
    destruct (lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor PMX sb_pm go_ids pp_go ltac:(vr) go_ids_ok _ _ _ _ _ _ Hx Hok) as (Hok' & F).
    pose proof (lv_stmt_ai lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor PMX sb_pm go_ids pp_go ltac:(vr) go_ids_ok _ _ _ _ _ _ Hx Hok) as AIx.
    pose proof (cl_stmt G pp_go ltac:(vr) _ _ _ _ _ _ Hx) as Cl.
    split; [ exact Hok' | split; [ exact F | ] ].
    assert (Q : LvlSave.fxf lp bm m m' /\ Mem.load Mint16signed m' bp 0 = Some (Vint Int.zero)).
    { change pp_go with (Ssequence (sq1 pp_go) (Ssequence (sq1 (sq2 pp_go)) (sq2 (sq2 pp_go)))) in Hx.
      apply LevelWarp.seq_plain in Hx as (t1 & le1 & m1 & t2 & HR & Hx); [ | reflexivity ].
      destruct (nbg LvlSave.NY go_ids (sq1 pp_go) _ _ _ _ _ _ ltac:(vr) n_go HR Hok) as (Ok1 & F1).
      apply LevelWarp.seq_plain in Hx as (t3 & le2 & m2 & t4 & HF & Hx); [ | reflexivity ].
      destruct (flag_store _ _ _ _ _ _ HF Ok1) as (Ok2 & F2).
      destruct (nbg LvlSave.NY go_ids (sq2 (sq2 pp_go)) _ _ _ _ _ _ ltac:(vr) n_go Hx Ok2) as (_ & F3).
      split.
      - exact (LvlSave.fxf_trans lp bm _ _ _ (LvlSave.ny_fxf lp bm Hbm_sym _ _ F1)
                 (LvlSave.fxf_trans lp bm _ _ _ F2 (LvlSave.ny_fxf lp bm Hbm_sym _ _ F3))).
      - cbv [pp_go PMP branch sq1 sq2 fst snd fn_body LU.f_play_mode_paused] in Hx.
        destruct (LevelWarp.spm_step lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor bp Hbp _ _ _ _ _ _ _ _ _ Hx Ok2) as (_ & _ & x & Cx & L).
        vm_compute in Cx. injection Cx as <-. rewrite L. vm_compute. reflexivity. }
    exact (conj (proj1 Q) (conj Cl (conj AIx (proj2 Q)))).
  Qed.
  (* leaving the course: initiate_warp or not, then fade_into_special_warp *)
  Lemma fsw_mode : forall m vargs t m' vres bp, Genv.find_symbol G LU._sCurrPlayMode = Some bp ->
    eval_funcall function_entry2 G m (Internal LU.f_fade_into_special_warp) vargs t m' vres ->
    Mem.load Mint16signed m' bp 0 = Some (Vint (Int.repr 4)).
  Proof.
    intros m vargs t m' vres bp Hbp H.
    destruct (LevelWarp.fun_entry G LU.f_fade_into_special_warp _ _ _ _ _ eq_refl H) as (le0 & le & out & _ & Hx).
    cbn [LU.f_fade_into_special_warp fn_body] in Hx.
    do 4 (apply LevelWarp.seq_plain in Hx as (? & ? & ? & ? & _ & Hx); [ | reflexivity ]).
    destruct (LevelWarp.lu_call lp H12 _ _ _ _ _ _ _ _ _ _ _ _ _ LevelWarp.dm_ws Hx) as (va & t1 & v1 & _ & Hf).
    exact (LevelWarp.ws_val lp bp Hbp _ _ _ _ _ Hf).
  Qed.
  Lemma dm_fsw : (prog_defmap LU.prog) ! LU._fade_into_special_warp = Some (Gfun (Internal LU.f_fade_into_special_warp)).
  Proof. vr. Qed.
  Lemma glob_store : forall id ty a le m t le' m' out bp k, Genv.find_symbol G LU._sCurrPlayMode = Some bp ->
    Pos.eqb id LU._sCurrPlayMode = false -> access_mode ty = By_value Mint16signed -> xs le m (Sassign (Evar id ty) a) t le' m' out ->
    Mem.load Mint16signed m bp 0 = k -> Mem.load Mint16signed m' bp 0 = k.
  Proof.
    intros id ty a le m t le' m' out bp k Hbp N Ac Hx L.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & Ha & _ & _).
    apply lv_gvar in Hl; [ | apply PTree.gempty ]. destruct Hl as (Hs & -> & ->).
    eapply store_by_value in Ha; [ | exact Ac | reflexivity ].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Ha); [ exact L | left ]. intros <-.
    pose proof (Genv.genv_vars_inj G _ _ Hs Hbp) as E. rewrite E, Pos.eqb_refl in N. discriminate N.
  Qed.
  Lemma exit_arm : forall le m t le' m' out bp, Genv.find_symbol G LU._sCurrPlayMode = Some bp ->
    xs le m pp_exit t le' m' out -> Mem.load Mint16signed m' bp 0 = Some (Vint (Int.repr 4)).
  Proof.
    intros le m t le' m' out bp Hbp Hx.
    cbv [pp_exit PMP branch sq1 snd fst fn_body LU.f_play_mode_paused] in Hx.
    apply LevelWarp.seq_plain in Hx as (? & ? & m1 & ? & HE & Hx); [ | reflexivity ].
    apply LevelWarp.seq_plain in Hx as (? & ? & m2 & ? & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (? & _ & _ & -> & _).
    refine (glob_store _ _ _ _ _ _ _ _ _ bp _ Hbp _ _ Hx _); [ vr | vr | ].
    apply LevelWarp.seq_plain in HE as (? & ? & m3 & ? & HS & HE); [ | reflexivity ].
    apply set_inv in HS as (? & _ & _ & -> & _).
    apply if_inv in HE as (? & bb & _ & _ & HE). destruct bb.
    - destruct (LevelWarp.lu_call lp H12 _ _ _ _ _ _ _ _ _ _ _ _ _ dm_fsw HE) as (va & t1 & v1 & _ & Hf).
      exact (fsw_mode _ _ _ _ _ bp Hbp Hf).
    - apply LevelWarp.seq_plain in HE as (? & ? & m4 & ? & _ & HE); [ | reflexivity ].
      apply LevelWarp.seq_plain in HE as (? & ? & m5 & ? & HF & HE); [ | reflexivity ].
      refine (glob_store _ _ _ _ _ _ _ _ _ bp _ Hbp _ _ HE _); [ vr | vr | ].
      destruct (LevelWarp.lu_call lp H12 _ _ _ _ _ _ _ _ _ _ _ _ _ dm_fsw HF) as (va & t1 & v1 & _ & Hf).
      exact (fsw_mode _ _ _ _ _ bp Hbp Hf).
  Qed.

  (* ---- 4. the call ---- *)
  Theorem pause_eff : forall m m' bp, Genv.find_symbol G LU._sCurrPlayMode = Some bp -> pause_call m m' -> OF m ->
    (* the menu stays *)
    (OF m' /\ fx lp bm MMX m m' /\ cl_rel G m m')
    (* back to the game *)
    \/ (OF m' /\ fx lp bm PMX m m' /\ LvlSave.fxf lp bm m m' /\ cl_rel G m m'
        /\ (AudioInv.AudioInv G m -> AudioInv.AudioInv G m') /\ Mem.load Mint16signed m' bp 0 = Some (Vint Int.zero))
    (* out of the course *)
    \/ Mem.load Mint16signed m' bp 0 = Some (Vint (Int.repr 4)).
  Proof.
    intros m m' bp Hbp (_ & t & v & H) Hok.
    destruct (entry0 G LU.f_play_mode_paused m t m' v eq_refl eq_refl H) as (le & out & Hx).
    cbn [LU.f_play_mode_paused fn_body] in Hx.
    apply LevelWarp.seq_plain in Hx as (? & ? & m1 & ? & Hx & HR); [ | reflexivity ]. apply ret_inv in HR as (-> & _).
    apply LevelWarp.seq_plain in Hx as (? & ? & m2 & ? & HS & Hx); [ | reflexivity ]. apply set_inv in HS as (? & _ & _ & -> & _).
    apply if_inv in Hx as (? & bb & _ & _ & Hx). destruct bb.
    { left. match type of Hx with exec_stmt _ _ _ ?l _ _ ?u ?l1 ?m9 ?o => change (xs l m pp_menu u l1 m9 o) in Hx end.
      destruct (nbg MMX [IML._set_menu_mode] pp_menu _ _ _ _ _ _ ltac:(vr) ltac:(pose proof n_menu; ids_l) Hx Hok) as (A & B).
      exact (conj A (conj B (cl_stmt G pp_menu ltac:(vr) _ _ _ _ _ _ Hx))). }
    right.
    apply LevelWarp.seq_plain in Hx as (? & ? & m3 & ? & HS & Hx); [ | reflexivity ]. apply set_inv in HS as (? & _ & _ & -> & _).
    apply if_inv in Hx as (? & bb & _ & _ & Hx). destruct bb.
    - left. match type of Hx with exec_stmt _ _ _ ?l _ _ ?u ?l1 ?m9 ?o => change (xs l m pp_go u l1 m9 o) in Hx end. exact (go_arm _ _ _ _ _ _ bp Hbp Hx Hok).
    - right. match type of Hx with exec_stmt _ _ _ ?l _ _ ?u ?l1 ?m9 ?o => change (xs l m pp_exit u l1 m9 o) in Hx end. exact (exit_arm _ _ _ _ _ _ bp Hbp Hx).
  Qed.
End PK.
