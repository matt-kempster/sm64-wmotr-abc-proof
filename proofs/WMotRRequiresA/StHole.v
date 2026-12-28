(* ====================================================================== *)
(* StHole (GOAL 2): calls a standing / object / cutscene handler makes    *)
(* that the walk (MvRun) has no region for.                               *)
(*                                                                        *)
(* Each writes only named globals, none of them a world global (and       *)
(* level_trigger_warp also m->invincTimer): HoleX keeps the frame world   *)
(* across it, and Mario's state but for invincTimer is unchanged          *)
(* (hole_keep).  A handler is cut at such a call: the walk before, the    *)
(* hole, the walk after (StCut).                                          *)
(*   level_trigger_warp(m, WARP_OP_DEATH)      LtwFrame, LtwAudio         *)
(*   raise_ / lower_background_noise, stop_sound, enable_ /               *)
(*   disable_time_stop, load_level_init_text, trigger_cutscene_dialog,    *)
(*   create_dialog_inverted_box                the real bodies, walked    *)
(*   by AudioWire's reflective walker (footprint and AudioInv).           *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require audio_external sound_init level_update ingame_menu object_helpers save_file
  object_list_processor mario camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked AGates CensusV2 AirborneSurface HeightInvariant HeightMoveCatalog
  WMotRWorld FrameSplit LinkedTwelve AudioBodies.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import BodyFrame LsContract CapAudio AudioInv AudioWire FfWorld.
From SM64.Proofs.WMotRRequiresA Require HoleX LtwFrame LtwAudio SfRow AnimWorld AnimKeep ProRows RenderAnim.
From SM64.Proofs Require MarioModel.BootMWF.
From SM64.Proofs Require Import MarioModel.RealFrameValue.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- two closed injections of one memory are closed together ---- *)
Definition junion (f g : meminj) : meminj :=
  fun b => match f b with Some x => Some x | None => g b end.
Lemma junion_l : forall f g, inject_incr f (junion f g).
Proof. intros f g b b' d H. unfold junion. rewrite H. reflexivity. Qed.
Lemma junion_r : forall f g, flat_part f -> flat_part g -> inject_incr g (junion f g).
Proof.
  intros f g Ff Fg b b' d H. unfold junion. destruct (f b) as [[b1 d1]|] eqn:E; [| exact H].
  destruct (Ff _ _ _ E) as (-> & ->). destruct (Fg _ _ _ H) as (-> & ->). reflexivity.
Qed.
Lemma junion_inv : forall f g b x, junion f g b = Some x -> f b = Some x \/ g b = Some x.
Proof. intros f g b x H. unfold junion in H. destruct (f b); auto. Qed.
Lemma closed_union : forall f g m, closed_by f m -> closed_by g m -> closed_by (junion f g) m.
Proof.
  intros f g m (Ff & If) (Fg & Ig). pose proof (junion_l f g) as Il. pose proof (junion_r f g Ff Fg) as Ir.
  assert (FU : flat_part (junion f g))
    by (intros b b' d H; destruct (junion_inv _ _ _ _ H) as [E | E]; [exact (Ff _ _ _ E) | exact (Fg _ _ _ E)]).
  split; [exact FU |]. constructor.
  - constructor.
    + intros b1 b2 d ofs k p H. destruct (junion_inv _ _ _ _ H) as [E | E];
        [exact (Mem.mi_perm _ _ _ (Mem.mi_inj _ _ _ If) _ _ _ _ _ _ E) | exact (Mem.mi_perm _ _ _ (Mem.mi_inj _ _ _ Ig) _ _ _ _ _ _ E)].
    + intros b1 b2 d ch ofs p H _. destruct (FU _ _ _ H) as (_ & ->). apply Z.divide_0_r.
    + intros b1 ofs b2 d H P. destruct (junion_inv _ _ _ _ H) as [E | E].
      * exact (memval_inject_incr _ _ _ _ (Mem.mi_memval _ _ _ (Mem.mi_inj _ _ _ If) _ _ _ _ E P) Il).
      * exact (memval_inject_incr _ _ _ _ (Mem.mi_memval _ _ _ (Mem.mi_inj _ _ _ Ig) _ _ _ _ E P) Ir).
  - intros b Hb. unfold junion. rewrite (Mem.mi_freeblocks _ _ _ If b Hb). exact (Mem.mi_freeblocks _ _ _ Ig b Hb).
  - intros b b' d H. destruct (junion_inv _ _ _ _ H) as [E | E];
      [exact (Mem.mi_mappedblocks _ _ _ If _ _ _ E) | exact (Mem.mi_mappedblocks _ _ _ Ig _ _ _ E)].
  - intros b1 b1' d1 b2 b2' d2 o1 o2 N H1 H2 _ _.
    destruct (FU _ _ _ H1) as (-> & _). destruct (FU _ _ _ H2) as (-> & _). left. exact N.
  - intros b b' d ofs H P. destruct (FU _ _ _ H) as (_ & ->).
    pose proof (Ptrofs.unsigned_range_2 ofs). lia.
  - intros b1 ofs b2 d k p H P. destruct (FU _ _ _ H) as (-> & ->). left. rewrite Z.add_0_r in P. exact P.
Qed.

Module AX := audio_external.
Module SI := sound_init.
Module LU := level_update.
Module IG := ingame_menu.
Module OH := object_helpers.
Module SF := save_file.
Module CAL := camera.

(* ---------------------------------------------------------------------- *)
(* 1. The world across a hole.                                            *)
(* ---------------------------------------------------------------------- *)
(* ws may be a hole: no world global but the two delayed-warp cells and
   sObjectCutscene *)
Definition hole_ids_ok (ws : list ident) : bool :=
  forallb (fun id => negb (existsb (Pos.eqb id) HoleX.safe_ids) || existsb (Pos.eqb id) HoleX.warp_ids) ws
  && negb (existsb (Pos.eqb level_update._gMarioStates) ws)
  && negb (existsb (Pos.eqb object_list_processor._gObjectPool) ws)
  && (MarioFoot.mf_free ws && negb (existsb (Pos.eqb camera._gCameraMovementFlags) ws)).

Section HK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Variable ws : list ident.
  Hypothesis Hws : hole_ids_ok ws = true.

  (* what a call leaves *)
  Definition holeG (K : mem -> mem -> Prop) (m m' : mem) : Prop :=
    fworld lp bm m'
    /\ (forall ch z, z + size_chunk ch <= 38 \/ 40 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z)
    /\ (forall c, read_cells bm m c -> read_cells bm m' c)
    /\ (fresh bm m -> fresh bm m')
    /\ K m m'.
  Definition hole : mem -> mem -> Prop := holeG (MarioFoot.MFt ge bm).
  (* ... but for gTimeStopState: enable_ / disable_time_stop *)
  Definition hole0 : mem -> mem -> Prop := holeG (MarioFoot.MFz ge bm).
  (* sObjectCutscene kept, or act_reading_sign's CUTSCENE_READ_MESSAGE *)
  Definition cut_mf (m m' : mem) : Prop := forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
    Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m b 0
    \/ Mem.load Mint8unsigned m' b 0 = Some (Vint MarioFoot.READ_MESSAGE).

  Lemma gblk_not : forall id b, Genv.find_symbol ge id = Some b ->
    existsb (Pos.eqb id) ws = false -> ~ gblk ge ws b.
  Proof.
    intros id b Hs N (g & Hin & Hg).
    assert (g = id) by (eapply Genv.genv_vars_inj; [exact Hg | exact Hs]). subst g.
    assert (T : existsb (Pos.eqb id) ws = true)
      by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]).
    congruence.
  Qed.

  Theorem hole_keep0 : forall m m' fd vargs t vr,
    fworld lp bm m -> eval_funcall function_entry2 ge m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) ->
    Q2 (LtwFrame.aki lp ws bm) m m' -> AudioInv ge m' -> warp_w ge m' -> cut_w ge m' ->
    existsb (Pos.eqb MarioFoot.TSS) ws = false \/ MarioFoot.tnum_ok ge m m' ->
    existsb (Pos.eqb camera._sObjectCutscene) ws = false \/ cut_mf m m' -> hole0 m m'.
  Proof.
    intros m m' fd vargs t vr Hw Hev Hva HQ AI1 HWW HCT HTM HCM.
    pose proof Hws as Hk. unfold hole_ids_ok in Hk.
    apply andb_true_iff in Hk as [Hk FR]. apply andb_true_iff in FR as [FR FN]. apply negb_true_iff in FN. pose proof (or_introl FN : existsb (Pos.eqb camera._gCameraMovementFlags) ws = false \/ MarioFoot.flg_ok ge m m') as FG. apply andb_true_iff in Hk as [Hk K2]. apply andb_true_iff in Hk as [XGok K1].
    apply negb_true_iff in K1, K2.
    pose proof Hw as (_ & _ & _ & _ & HF9 & _ & HAW9 & HLW9).
    pose proof HF9 as (Hgn & EX & _).
    ffw_unpack EX.
    assert (HAU : aud_w ge m') by (apply AudioInv.aud_w_eq; exact AI1).
    assert (Nmo : bm <> bo) by exact (not_eq_sym D1).
    pose proof (gblk_not _ _ Hbm K1) as NGm. pose proof (gblk_not _ _ Spool K2) as NGo.
    assert (KM : forall ch z, z + size_chunk ch <= 38 \/ 40 <= z ->
               Mem.load ch m' bm z = Mem.load ch m bm z).
    { intros ch z Hz. apply (Q2_load _ _ _ HQ). intros j Hj. split; [exact NGm |].
      intros (_ & Hm). unfold LtwFrame.OFS_INV in Hm. lia. }
    assert (HHX : ffw_hh m' bo oo).
    { destruct HHt as (h & Lh & Hh). exists h. split; [| exact Hh].
      rewrite <- Lh. apply (Q2_load _ _ _ HQ). intros j Hj. split; [exact NGo |].
      intros (E & _). exact (Nmo (eq_sym E)). }
    assert (LD : forall ch b z, ~ HoleX.chg lp ws b -> (b <> bm \/ HoleX.hzi z (size_chunk ch)) ->
               HoleX.ozx bo oo 56 0 b z (size_chunk ch) -> Mem.load ch m' b z = Mem.load ch m b z).
    { intros ch b z Hcg Hz Ho. apply (Q2_load _ _ _ HQ). intros j Hj. split.
      - intros GG. apply Hcg. right. exact GG.
      - intros (-> & Hm). destruct Hz as [N | (_ & Hz)]; [exact (N eq_refl) |].
        unfold LtwFrame.OFS_INV in Hm. lia. }
    assert (PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p) by exact (Q2_perm _ _ _ HQ).
    assert (NBle : Ple (Mem.nextblock m) (Mem.nextblock m')) by exact (proj1 (proj2 HQ)).
    assert (CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp').
    { intros gp0 HC0 HS0 HM0.
      destruct Hva as (g0 & HG & _ & HV).
      pose proof (junion_l gp0 g0) as Jl. pose proof (junion_r gp0 g0 (proj1 HC0) (proj1 HG)) as Jr.
      destruct (funcall_closed ge m _ _ t m' vr (junion gp0 g0) Hev (closed_union _ _ _ HC0 HG)
                  (syms_incr _ _ _ Jl HS0)) as (gp' & I' & HC' & HS' & _).
      { eapply Forall_impl; [| exact HV]. intros v V. exact (vok_incr _ _ _ Jr V). }
      pose proof (inject_incr_trans _ _ _ Jl I') as I.
      exists gp'. split; [| exact (conj HC' HS')].
      intros b Hb'. destruct (gp0 b) as [[b1 d]|] eqn:E0; [| congruence].
      rewrite (I _ _ _ E0). discriminate. }
    assert (LO : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
    assert (OWL : 36 <= 56 /\ 0 <= 0 /\ 56 + 0 <= 56) by lia.
    assert (HG : 40 <= 56 \/ 56 + 0 <= 36) by lia.
    split; [eapply HoleX.hx_fworld with (XG := ws) (m := m) (m' := m') (ob := bo) (oo0 := oo)
                                       (ow := 56) (wl := 0); eassumption |].
    split; [exact KM |].
    split; [intros c Hc; eapply HoleX.hx_cells with (XG := ws) (m := m) (m' := m') (ob := bo)
                                (oo0 := oo) (ow := 56) (wl := 0); eassumption |].
    split; [| eapply HoleX.hx_MFz with (XG := ws) (m := m) (m' := m') (ob := bo) (oo0 := oo) (ow := 56) (wl := 0); eassumption].
    intros (Ffl & Fin & Fnn). apply fresh_mk.
    - intros y fh L1 L2.
      rewrite KM in L1 by (unfold OFS_POSY; cbn [size_chunk]; lia).
      rewrite KM in L2 by (unfold OFS_FLOORH; cbn [size_chunk]; lia).
      destruct (Ffl y fh L1 L2) as (FA & FB). split; [exact FA |].
      rewrite KM by (cbn [size_chunk]; lia). exact FB.
    - refine (inputs_ok_keep bm m m' _ _ Fin); apply KM; unfold WL_OFF; cbn [size_chunk]; lia.
    - refine (floor_nn_keep bm m m' _ Fnn). apply KM. unfold FFW_FLOOR. cbn [size_chunk]. lia.
  Qed.

  Lemma hole_t : forall m m', hole0 m m' -> Q2 (LtwFrame.aki lp ws bm) m m' ->
    existsb (Pos.eqb MarioFoot.TSS) ws = false -> hole m m'.
  Proof.
    intros m m' (A & B & C & D & Z) HQ NT. do 4 (split; [assumption |]). split; [exact Z |].
    intros b S. apply (Q2_load _ _ _ HQ). intros j Hj. split; [exact (gblk_not _ _ S NT) |].
    intros (E & _). subst b. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X. vm_compute in X. discriminate X.
  Qed.

  (* a call walked by AudioWire (afi), naming no warp cell; sObjectCutscene
     either is not named, or cut_w after comes from the caller *)
  Lemma hole_of_afi0 : forall f, afi lp ws f ->
    forallb (fun id => negb (existsb (Pos.eqb id) SfRow.wr_ids)) ws = true ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 ge m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) ->
    existsb (Pos.eqb MarioFoot.TSS) ws = false \/ MarioFoot.tnum_ok ge m m' ->
    existsb (Pos.eqb camera._sObjectCutscene) ws = false \/ (cut_w ge m' /\ cut_mf m m') -> hole0 m m'.
  Proof.
    intros f HA Hwr m m' fd vargs t vr (b & Hs & Hff) Hw Hev Hva HTM HC.
    rewrite Genv.find_funct_find_funct_ptr in Hff.
    pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & HL).
    destruct (HA b fd Hs Hff m vargs t m' vr Hev (proj1 (aud_w_eq ge m) (lvl_w_aud ge m HL))) as (HQ & AI).
    apply (hole_keep0 m m' fd vargs t vr Hw Hev Hva); [| exact AI | | | exact HTM | destruct HC as [Nc | (_ & HC)]; [left; exact Nc | right; exact HC]].
    - exact (Q2_mono _ _ m m' (LtwFrame.aki_ak lp ws bm) HQ).
    - apply (SfRow.warp_w_keep ge m m'); [| exact (proj1 (proj2 (proj2 HL)))].
      intros id b0 ch Hin Hs0. apply (Q2_load _ _ _ HQ). intros i _.
      apply (gblk_not id b0 Hs0). destruct (existsb (Pos.eqb id) ws) eqn:E; [| reflexivity].
      apply existsb_exists in E as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
      pose proof (proj1 (forallb_forall _ _) Hwr id Ix) as N. cbv beta in N. apply negb_true_iff in N.
      assert (T : existsb (Pos.eqb id) SfRow.wr_ids = true)
        by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]). congruence.
    - destruct HC as [Nc | (HC & _)]; [| exact HC].
      apply (HoleX.cut_w_keep ge m m'); [| exact HL]. intros b0 Hs0.
      apply (Q2_load _ _ _ HQ). intros i _. exact (gblk_not _ b0 Hs0 Nc).
  Qed.
  Lemma hole_of_afi : forall f, afi lp ws f ->
    forallb (fun id => negb (existsb (Pos.eqb id) SfRow.wr_ids)) ws = true ->
    existsb (Pos.eqb MarioFoot.TSS) ws = false ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 ge m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) ->
    existsb (Pos.eqb camera._sObjectCutscene) ws = false \/ (cut_w ge m' /\ cut_mf m m') -> hole m m'.
  Proof.
    intros f HA Hwr NT m m' fd vargs t vr Hr Hw Hev Hva HC.
    apply (hole_t m m' (hole_of_afi0 f HA Hwr m m' fd vargs t vr Hr Hw Hev Hva (or_introl NT) HC)); [| exact NT].
    destruct Hr as (b & Hs & Hff). rewrite Genv.find_funct_find_funct_ptr in Hff.
    pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & HL).
    destruct (HA b fd Hs Hff m vargs t m' vr Hev (proj1 (aud_w_eq ge m) (lvl_w_aud ge m HL))) as (HQ & _).
    exact (Q2_mono _ _ m m' (LtwFrame.aki_ak lp ws bm) HQ).
  Qed.
End HK.

(* ---------------------------------------------------------------------- *)
(* 2. The calls.                                                          *)
(* ---------------------------------------------------------------------- *)
Definition snd_ws : list ident :=
  [SI._sMusicVolume; AX._sLowerBackgroundMusicVolume; AX._sSoundBanks;
   AX._sSoundBanksThatLowerBackgroundMusic] ++ cam_aud_ids.
Definition tim_ws : list ident := [OH._gTimeStopState].
Definition gui_ws : list ident :=
  [IG._gDialogID; IG._gDialogBoxType; LU._sTransitionTimer; LU._sTransitionUpdate].

Definition dlg_ws : list ident :=
  [CAL._sObjectCutscene; CAL._sCutsceneDialogResponse; IG._gDialogID; IG._gDialogBoxType].

Section CALLS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Let LOx := linked12_LO_audio_external lp H12.
  Let LOs := linked12_LO_sound_init lp H12.
  Let LOl := linked12_LO_lvl lp H12.
  Let LOh := linked12_LO_object_helpers lp H12.
  Let LOi := linked12_LO_ingame_menu lp H12.
  Let LOf := linked12_LO_save lp H12.

  Ltac ids_ai :=
    let g := fresh "g" in let Hg := fresh "Hg" in
    intros g Hg; cbn [mem_id existsb] in Hg;
    repeat (apply orb_true_iff in Hg as [Hg | Hg]; [ apply Pos.eqb_eq in Hg; subst g; assumption | ]);
    discriminate Hg.
  Ltac hs W q LO f gt ids :=
    refine (afi_of_body lp W q _ f LO _ _);
    [ vm_compute; reflexivity
    | apply (afi_body lp W gt ids f); [ vm_compute; reflexivity | ids_ai ] ].

  Let ns := afi lp snd_ws.
  Lemma ho_to_normal : ns AX._seq_player_fade_to_normal_volume.
  Proof. hs snd_ws AX.prog LOx AX.f_seq_player_fade_to_normal_volume gt_sp (@nil ident). Qed.
  Lemma ho_to_target : ns AX._seq_player_fade_to_target_volume.
  Proof. hs snd_ws AX.prog LOx AX.f_seq_player_fade_to_target_volume gt_sp (@nil ident). Qed.
  Lemma ho_to_pct : ns AX._seq_player_fade_to_percentage_of_volume.
  Proof. hs snd_ws AX.prog LOx AX.f_seq_player_fade_to_percentage_of_volume gt_sp (@nil ident). Qed.
  Lemma ho_bbmf : ns AX._begin_background_music_fade.
  Proof.
    pose proof ho_to_normal. pose proof ho_to_target.
    hs snd_ws AX.prog LOx AX.f_begin_background_music_fade (@nil (ident * ident))
      [AX._seq_player_fade_to_normal_volume; AX._seq_player_fade_to_target_volume].
  Qed.
  Lemma ho_unlower : ns AX._seq_player_unlower_volume.
  Proof.
    pose proof ho_bbmf. pose proof ho_to_normal.
    hs snd_ws AX.prog LOx AX.f_seq_player_unlower_volume (@nil (ident * ident))
      [AX._begin_background_music_fade; AX._seq_player_fade_to_normal_volume].
  Qed.
  Lemma ho_lower : ns AX._seq_player_lower_volume.
  Proof.
    pose proof ho_bbmf. pose proof ho_to_pct.
    hs snd_ws AX.prog LOx AX.f_seq_player_lower_volume (@nil (ident * ident))
      [AX._begin_background_music_fade; AX._seq_player_fade_to_percentage_of_volume].
  Qed.
  Lemma ho_muted : ns AX._set_audio_muted.
  Proof. hs snd_ws AX.prog LOx AX.f_set_audio_muted (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_raise : ns SI._raise_background_noise.
  Proof.
    pose proof ho_unlower. pose proof ho_muted.
    hs snd_ws SI.prog LOs SI.f_raise_background_noise (@nil (ident * ident))
      [AX._seq_player_unlower_volume; AX._set_audio_muted].
  Qed.
  Lemma ho_lower_bgn : ns SI._lower_background_noise.
  Proof.
    pose proof ho_lower. pose proof ho_muted.
    hs snd_ws SI.prog LOs SI.f_lower_background_noise (@nil (ident * ident))
      [AX._seq_player_lower_volume; AX._set_audio_muted].
  Qed.
  Lemma ho_ubmas : ns AX._update_background_music_after_sound.
  Proof.
    pose proof ho_bbmf.
    hs snd_ws AX.prog LOx AX.f_update_background_music_after_sound (@nil (ident * ident))
      [AX._begin_background_music_fade].
  Qed.
  Lemma ho_stop_sound : ns AX._stop_sound.
  Proof.
    pose proof ho_ubmas.
    hs snd_ws AX.prog LOx AX.f_stop_sound (@nil (ident * ident)) [AX._update_background_music_after_sound].
  Qed.

  Let gs := afi lp gui_ws.
  Lemma ho_ets : afi lp tim_ws OH._enable_time_stop.
  Proof. hs tim_ws OH.prog LOh OH.f_enable_time_stop (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_dts : afi lp tim_ws OH._disable_time_stop.
  Proof. hs tim_ws OH.prog LOh OH.f_disable_time_stop (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_cdb : gs IG._create_dialog_box.
  Proof. hs gui_ws IG.prog LOi IG.f_create_dialog_box (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_lst : gs LU._level_set_transition.
  Proof. hs gui_ws LU.prog LOl LU.f_level_set_transition (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_sfgf : gs SF._save_file_get_flags.
  Proof. hs gui_ws SF.prog LOf SF.f_save_file_get_flags (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_sfgsf : gs SF._save_file_get_star_flags.
  Proof. hs gui_ws SF.prog LOf SF.f_save_file_get_star_flags (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_llit : gs LU._load_level_init_text.
  Proof.
    pose proof ho_cdb. pose proof ho_lst. pose proof ho_sfgf. pose proof ho_sfgsf.
    hs gui_ws LU.prog LOl LU.f_load_level_init_text (@nil (ident * ident))
      [IG._create_dialog_box; LU._level_set_transition; SF._save_file_get_flags; SF._save_file_get_star_flags].
  Qed.

  (* the sign's two calls *)
  Let LOc := linked12_LO_camera lp H12.
  Let ds := afi lp dlg_ws.
  Lemma ho_soc : ds CAL._start_object_cutscene_without_focus.
  Proof. hs dlg_ws CAL.prog LOc CAL.f_start_object_cutscene_without_focus (@nil (ident * ident)) (@nil ident). Qed.
  Lemma ho_tcd : ds CAL._trigger_cutscene_dialog.
  Proof.
    pose proof ho_soc.
    hs dlg_ws CAL.prog LOc CAL.f_trigger_cutscene_dialog (@nil (ident * ident)) [CAL._start_object_cutscene_without_focus].
  Qed.
  Lemma ho_cdib : ds IG._create_dialog_inverted_box.
  Proof. hs dlg_ws IG.prog LOi IG.f_create_dialog_inverted_box (@nil (ident * ident)) (@nil ident). Qed.

  Lemma snd_nw : forallb (fun id => negb (existsb (Pos.eqb id) SfRow.wr_ids)) snd_ws = true. Proof. vm_compute. reflexivity. Qed.
  Lemma gui_nw : forallb (fun id => negb (existsb (Pos.eqb id) SfRow.wr_ids)) gui_ws = true. Proof. vm_compute. reflexivity. Qed.
  Lemma dlg_nw : forallb (fun id => negb (existsb (Pos.eqb id) SfRow.wr_ids)) dlg_ws = true. Proof. vm_compute. reflexivity. Qed.
  Lemma snd_nc : existsb (Pos.eqb camera._sObjectCutscene) snd_ws = false. Proof. vm_compute. reflexivity. Qed.
  Lemma gui_nc : existsb (Pos.eqb camera._sObjectCutscene) gui_ws = false. Proof. vm_compute. reflexivity. Qed.
  Lemma snd_ws_ok : hole_ids_ok snd_ws = true. Proof. vm_compute. reflexivity. Qed.
  Lemma gui_ws_ok : hole_ids_ok gui_ws = true. Proof. vm_compute. reflexivity. Qed.
  Lemma ltw_ws_ok : hole_ids_ok LtwFrame.ltw_ws = true. Proof. vm_compute. reflexivity. Qed.

  (* the calls of handlers, whose arguments are integers or addresses the
     caller holds *)
  Theorem snd_hole : forall f, In f [SI._raise_background_noise; SI._lower_background_noise; AX._stop_sound] ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 (lp_ge lp) m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) -> hole lp bm m m'.
  Proof.
    intros f Hf m m' fd vargs t vr Hr Hw Hev Hva.
    assert (HA : afi lp snd_ws f) by (destruct Hf as [<- | [<- | [<- | []]]]; [exact ho_raise | exact ho_lower_bgn | exact ho_stop_sound]).
    exact (hole_of_afi lp bm Hbm snd_ws snd_ws_ok f HA snd_nw eq_refl m m' fd vargs t vr Hr Hw Hev Hva
             (or_introl snd_nc)).
  Qed.
  Theorem gui_hole : forall f, In f [LU._load_level_init_text] ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 (lp_ge lp) m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) -> hole lp bm m m'.
  Proof.
    intros f Hf m m' fd vargs t vr Hr Hw Hev Hva.
    assert (HA : afi lp gui_ws f) by (destruct Hf as [<- | []]; exact ho_llit).
    exact (hole_of_afi lp bm Hbm gui_ws gui_ws_ok f HA gui_nw eq_refl m m' fd vargs t vr Hr Hw Hev Hva
             (or_introl gui_nc)).
  Qed.

  (* sObjectCutscene after the sign's two calls: trigger_cutscene_dialog
     leaves it alone, or start_object_cutscene_without_focus(
     CUTSCENE_READ_MESSAGE) stores 171, no cutscene cut_ok rules out *)
  Notation ge := (lp_ge lp).
  Lemma dm_soc : (prog_defmap CAL.prog) ! CAL._start_object_cutscene_without_focus
    = Some (Gfun (Internal CAL.f_start_object_cutscene_without_focus)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dm_tcd : (prog_defmap CAL.prog) ! CAL._trigger_cutscene_dialog
    = Some (Gfun (Internal CAL.f_trigger_cutscene_dialog)).
  Proof. vm_compute. reflexivity. Qed.

  Lemma ev_glob : forall le m id ty b o bf,
    eval_lvalue ge empty_env le m (Evar id ty) b o bf ->
    Genv.find_symbol ge id = Some b /\ o = Ptrofs.zero /\ bf = Full.
  Proof.
    intros le m id ty b o bf H. inv H.
    - match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end.
    - auto.
  Qed.

  (* disable_time_stop clears the request *)
  Lemma dm_dts : (prog_defmap OH.prog) ! OH._disable_time_stop = Some (Gfun (Internal OH.f_disable_time_stop)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma dts_clear : forall m fd vargs t m' vr, resolves lp OH._disable_time_stop fd ->
    eval_funcall function_entry2 ge m fd vargs t m' vr -> ~ MarioFoot.treq ge m'.
  Proof.
    intros m fd vargs t m' vr Hr Hev. pose proof (resolve_pin_fd lp _ _ _ _ LOh dm_dts Hr) as ->.
    apply ProRows.fc_entry in Hev as (le & le' & t0 & out & _ & Hx); [| reflexivity].
    unfold OH.f_disable_time_stop in Hx. cbn [fn_body] in Hx.
    inv Hx; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, N : _ <> Out_normal |- _ =>
                 inv H; elim N; reflexivity end].
    match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      apply BootMWF.sassign_inv in H as (b1 & o1 & bf1 & v1 & w1 & L1 & E1 & C1 & A1) end.
    apply ev_glob in L1 as (Hb1 & -> & ->).
    apply RenderAnim.ev_binop in E1 as (x & y & _ & Ey & S). cbn [typeof] in S.
    inv Ey; [| match goal with H : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv H end].
    match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RenderAnim.ev_binop in H as (p & q & Ep & Eq & Sp) end.
    apply eval_expr_Econst_int_val in Ep, Eq. subst p q. cbn [typeof] in *.
    vm_compute in Sp. injection Sp as <-.
    match goal with H : sem_unary_operation _ _ _ _ = Some _ |- _ => vm_compute in H; injection H as <- end.
    assert (X : exists n, v1 = Vint (Int.and n (Int.repr (-3)))).
    { destruct x; try (cbn in S; discriminate S). exists i. cbn in S. injection S as <-. reflexivity. }
    destruct X as (n & ->). cbn in C1. injection C1 as <-.
    inv A1; try (match goal with H : access_mode _ = By_copy |- _ => discriminate H end).
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite Ptrofs.unsigned_zero in H;
      pose proof (Mem.load_store_same _ _ _ _ _ _ H) as LS end.
    intros (b & k & Sb & Lk & T). pose proof (eq_trans (eq_sym Hb1) Sb) as X. injection X as <-.
    rewrite LS in Lk. cbn in Lk. injection Lk as <-.
    change (Int.testbit (Int.and n (Int.repr (-3))) 1 = true) in T.
    rewrite Int.bits_and in T by (vm_compute; split; [discriminate | reflexivity]).
    apply andb_prop in T as (_ & T). vm_compute in T. discriminate T.
  Qed.

  (* ... and both calls store a number *)
  Lemma dm_ets : (prog_defmap OH.prog) ! OH._enable_time_stop = Some (Gfun (Internal OH.f_enable_time_stop)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma tim_num : forall f, In f [OH._enable_time_stop; OH._disable_time_stop] ->
    forall m fd vargs t m' vr, resolves lp f fd -> eval_funcall function_entry2 ge m fd vargs t m' vr -> MarioFoot.tnum_ok ge m m'.
  Proof.
    intros f Hf m fd vargs t m' vr Hr Hev b0 n0 S0 _.
    assert (X : exists op c le m1 t1 le1 out, (op = Oor \/ op = Oand) /\ typeof c = tint /\
      exec_stmt function_entry2 ge empty_env le m1 (Sassign (Evar OH._gTimeStopState tuint) (Ebinop op (Etempvar OH._t'1 tuint) c tuint)) t1 le1 m' out).
    { destruct Hf as [<- | [<- | []]]; [ pose proof (resolve_pin_fd lp _ _ _ _ LOh dm_ets Hr) as -> | pose proof (resolve_pin_fd lp _ _ _ _ LOh dm_dts Hr) as -> ];
        (apply ProRows.fc_entry in Hev as (le & le' & t0 & out & _ & Hx); [| reflexivity]);
        [ unfold OH.f_enable_time_stop in Hx | unfold OH.f_disable_time_stop in Hx ]; cbn [fn_body] in Hx;
        (inv Hx; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, N : _ <> Out_normal |- _ => inv H; elim N; reflexivity end]);
        match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => do 7 eexists; split; [ | split; [ | exact H ] ] end; auto. }
    destruct X as (op & c & le & m1 & t1 & le1 & out & Op & Tc & H).
    apply BootMWF.sassign_inv in H as (b1 & o1 & bf1 & v1 & w1 & L1 & E1 & C1 & A1).
    apply ev_glob in L1 as (Hb1 & -> & ->). pose proof (eq_trans (eq_sym S0) Hb1) as X0. injection X0 as <-.
    apply RenderAnim.ev_binop in E1 as (x & y & _ & _ & S). rewrite Tc in S. cbn [typeof] in S.
    assert (X : exists n, v1 = Vint n) by (destruct Op as [-> | ->]; destruct x, y; cbn in S; try discriminate S; injection S as <-; eexists; reflexivity).
    destruct X as (n & ->). cbn in C1. injection C1 as <-.
    inv A1; try (match goal with H : access_mode _ = By_copy |- _ => discriminate H end).
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite Ptrofs.unsigned_zero in H;
      pose proof (Mem.load_store_same _ _ _ _ _ _ H) as LS end.
    exists n. exact LS.
  Qed.
  Theorem tim_hole : forall f, In f [OH._enable_time_stop; OH._disable_time_stop] ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 (lp_ge lp) m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) -> hole0 lp bm m m'.
  Proof.
    intros f Hf m m' fd vargs t vr Hr Hw Hev Hva.
    assert (HA : afi lp tim_ws f) by (destruct Hf as [<- | [<- | []]]; [exact ho_ets | exact ho_dts]).
    exact (hole_of_afi0 lp bm Hbm tim_ws ltac:(vm_compute; reflexivity) f HA ltac:(vm_compute; reflexivity) m m' fd vargs t vr Hr Hw Hev Hva
             (or_intror (tim_num f Hf m fd vargs t m' vr Hr Hev)) (or_introl eq_refl)).
  Qed.

  Lemma soc_cut : forall m t m' vr,
    eval_funcall function_entry2 ge m (Internal CAL.f_start_object_cutscene_without_focus)
      [Vint (Int.repr 171)] t m' vr ->
    forall b, Genv.find_symbol ge CAL._sObjectCutscene = Some b ->
      Mem.load Mint8unsigned m' b 0 = Some (Vint (Int.repr 171)).
  Proof.
    intros m t m' vr Hev b Hb.
    apply ProRows.fc_entry in Hev as (le & le' & t0 & out & Hbd & Hx); [| reflexivity].
    cbn in Hbd. injection Hbd as <-.
    unfold CAL.f_start_object_cutscene_without_focus in Hx. cbn [fn_body] in Hx.
    inv Hx; [| match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, N : _ <> Out_normal |- _ =>
                 inv H; elim N; reflexivity end].
    match goal with H : exec_stmt _ _ _ _ _ (Sassign (Evar CAL._sObjectCutscene _) _) _ _ _ _ |- _ =>
      apply BootMWF.sassign_inv in H as (b1 & o1 & bf1 & v1 & w1 & L1 & E1 & C1 & A1) end.
    apply ev_glob in L1 as (Hb1 & -> & ->). rewrite Hb in Hb1. injection Hb1 as <-.
    inv E1; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end].
    match goal with H : _ ! CAL._cutscene = Some _ |- _ => rewrite PTree.gss in H; injection H as <- end.
    vm_compute in C1. injection C1 as <-.
    inv A1; try (match goal with H : access_mode _ = By_copy |- _ => discriminate H end).
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite Ptrofs.unsigned_zero in H;
      pose proof (Mem.load_store_same _ _ _ _ _ _ H) as LS end.
    vm_compute (Val.load_result _ _) in LS.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename H into Hx end.
    assert (Tl : Mem.load Mint8unsigned m' b 0 = Mem.load Mint8unsigned m1 b 0).
    { inv Hx.
      - match goal with H : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv H end.
        match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          apply BootMWF.sassign_inv in H as (b2 & o2 & bf2 & v2 & w2 & L2 & _ & _ & A2) end.
        apply ev_glob in L2 as (Hb2 & -> & ->).
        inv A2; try (match goal with H : access_mode _ = By_copy |- _ => discriminate H end).
        match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
        match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H;
          rewrite (Mem.load_store_other _ _ _ _ _ _ H); [reflexivity |] end.
        left. refine (Genv.global_addresses_distinct ge _ Hb Hb2). RenderAnim.neq.
      - match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, N : _ <> Out_normal |- _ =>
          inv H; elim N; reflexivity end. }
    rewrite Tl, LS. reflexivity.
  Qed.

  Lemma tcd_cut : forall m vargs t m' vr,
    eval_funcall function_entry2 ge m (Internal CAL.f_trigger_cutscene_dialog) vargs t m' vr ->
    cut_w ge m -> cut_w ge m' /\ cut_mf lp m m'.
  Proof.
    intros m vargs t m' vr Hev HC.
    apply ProRows.fc_entry in Hev as (le & le' & t0 & out & _ & Hx); [| reflexivity].
    unfold CAL.f_trigger_cutscene_dialog in Hx. cbn [fn_body] in Hx.
    Local Ltac s1 := match goal with
      | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H
      | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H
      | H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H
      | H : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv H
      | H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H
      | H : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ => destruct c
      | N : ?x <> ?x |- _ => elim N; reflexivity end.
    repeat s1; try (split; [exact HC | intros b0 _; left; reflexivity]).
    all: match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
      apply SfRow.call_inv in H as (b & fd & va & vres & Hs & Hff & Ha & Hc & _ & Ho); try (elim (fun N => N Ho); assumption) end.
    all: pose proof (resolve_pin_fd lp _ _ _ _ LOc dm_soc (ex_intro _ b (conj Hs Hff))) as ->.
    all: assert (Ev : va = [Vint (Int.repr 171)])
      by (inv Ha; match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end;
          match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_expr_Econst_int_val in H; subst end;
          match goal with H : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in H; injection H as <- end; reflexivity).
    all: subst va; split; intros b0 Hb0; [| right; exact (soc_cut _ _ _ _ Hc b0 Hb0)];
      exists (Int.repr 171); split; [exact (soc_cut _ _ _ _ Hc b0 Hb0) |]; split; vm_compute; discriminate.
  Qed.

  Definition cdib_ws : list ident := [IG._gDialogID; IG._gDialogBoxType].
  Lemma ho_cdib2 : afi lp cdib_ws IG._create_dialog_inverted_box.
  Proof. hs cdib_ws IG.prog LOi IG.f_create_dialog_inverted_box (@nil (ident * ident)) (@nil ident). Qed.

  Lemma dlg_cut : forall f, In f [CAL._trigger_cutscene_dialog; IG._create_dialog_inverted_box] ->
    forall m m' fd vargs t vr, resolves lp f fd -> lvl_w ge m ->
    eval_funcall function_entry2 ge m fd vargs t m' vr -> cut_w ge m' /\ cut_mf lp m m'.
  Proof.
    intros f [<- | [<- | []]] m m' fd vargs t vr Hr HL Hev.
    - pose proof (resolve_pin_fd lp _ _ _ _ LOc dm_tcd Hr) as ->.
      exact (tcd_cut m vargs t m' vr Hev (proj1 (lvl_w_cam _ m HL))).
    - destruct Hr as (b & Hs & Hff). rewrite Genv.find_funct_find_funct_ptr in Hff.
      destruct (ho_cdib2 b fd Hs Hff m vargs t m' vr Hev (proj1 (aud_w_eq _ m) (lvl_w_aud _ m HL))) as (HQ & _).
      assert (K : forall b0, Genv.find_symbol ge camera._sObjectCutscene = Some b0 ->
                Mem.load Mint8unsigned m' b0 0 = Mem.load Mint8unsigned m b0 0);
        [| split; [exact (HoleX.cut_w_keep _ m m' K HL) | intros b0 S; left; exact (K b0 S)]].
      intros b0 Hs0. apply (Q2_load _ _ _ HQ). intros i _. apply (gblk_not lp cdib_ws _ b0 Hs0). vm_compute. reflexivity.
  Qed.

  Lemma dlg_ws_ok : hole_ids_ok dlg_ws = true. Proof. vm_compute. reflexivity. Qed.
  Theorem dlg_hole : forall f, In f [CAL._trigger_cutscene_dialog; IG._create_dialog_inverted_box] ->
    forall m m' fd vargs t vr, resolves lp f fd -> fworld lp bm m ->
    eval_funcall function_entry2 (lp_ge lp) m fd vargs t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0 /\ Forall (vok g0) vargs) -> hole lp bm m m'.
  Proof.
    intros f Hf m m' fd vargs t vr Hr Hw Hev Hva.
    assert (HA : afi lp dlg_ws f) by (destruct Hf as [<- | [<- | []]]; [exact ho_tcd | exact ho_cdib]).
    exact (hole_of_afi lp bm Hbm dlg_ws dlg_ws_ok f HA dlg_nw eq_refl m m' fd vargs t vr Hr Hw Hev Hva
             (or_intror (dlg_cut f Hf m m' fd vargs t vr Hr
                 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hw))))))) Hev))).
  Qed.

  (* level_trigger_warp(m, WARP_OP_DEATH) *)
  Theorem ltw_hole : forall m m' fd t vr, resolves lp LU._level_trigger_warp fd -> fworld lp bm m ->
    eval_funcall function_entry2 (lp_ge lp) m fd [Vptr bm Ptrofs.zero; Vint (Int.repr 18)] t m' vr ->
    (exists g0, closed_by g0 m /\ syms_mapped (lp_ge lp) g0
       /\ Forall (vok g0) [Vptr bm Ptrofs.zero; Vint (Int.repr 18)]) ->
    hole lp bm m m'.
  Proof.
    intros m m' fd t vr Hr Hw Hev Hva.
    pose proof (resolve_pin_fd lp _ _ _ _ LOl SfRow.dm_ltw Hr) as Efd.
    pose proof Hev as Hcall. rewrite Efd in Hcall.
    pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & HL).
    assert (LS : forall id, (prog_defmap LU.prog) ! id <> None -> exists b, Genv.find_symbol (lp_ge lp) id = Some b)
      by exact (SfRow.lu_sym lp H12).
    destruct (LS LU._sDelayedWarpOp ltac:(intros E; vm_compute in E; discriminate E)) as (bo & Hbo).
    destruct (LS LU._sSourceWarpNodeId ltac:(intros E; vm_compute in E; discriminate E)) as (bs & Hbs).
    refine (hole_t lp bm Hbm LtwFrame.ltw_ws m m' _ (LtwFrame.ltw_frame lp H12 bm m _ t m' vr Hcall) eq_refl).
    apply (hole_keep0 lp bm Hbm LtwFrame.ltw_ws ltw_ws_ok m m' _ _ t vr Hw Hev).
    - exact Hva.
    - exact (LtwFrame.ltw_frame lp H12 bm m _ t m' vr Hcall).
    - exact (LtwAudio.ltw_ai lp H12 bm (SfRow.NLm lp bm Hbm) m _ t m' vr Hcall
               (proj1 (aud_w_eq _ m) (lvl_w_aud _ m HL))).
    - exact (LtwFrame.ltw_warp_w lp H12 bm bo bs Hbm Hbo Hbs m (Int.repr 18) t m' vr
               (or_introl eq_refl) Hcall (proj1 (proj2 (proj2 HL)))).
    - apply (HoleX.cut_w_keep _ m m'); [| exact HL]. intros b Hb.
      exact (LtwFrame.ws_keep lp bm Hbm _ _ _ _ _ _ Hb ltac:(vm_compute; reflexivity) ltac:(RenderAnim.neq)
               (LtwFrame.ltw_frame lp H12 bm m _ t m' vr Hcall)).
    - left. vm_compute. reflexivity.
    - left. vm_compute. reflexivity.
  Qed.
End CALLS.
