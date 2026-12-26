(* ====================================================================== *)
(* ScmFoot (GOAL 2, 2026-12-25): where the REAL set_camera_mode writes.   *)
(*                                                                        *)
(* CamFootTable's signatures bound update_camera's whole tree: its FP has *)
(* gMarioStates, the save buffer and sObjectCutscene.  set_camera_mode's  *)
(* own tree (its 17 sModeTransitions targets, all of them, and their      *)
(* callees) is 59 bodies, and it writes far less:                         *)
(*   - scm_FP, camera.c's own state, find_floor's counters and the sound  *)
(*     request queue;                                                     *)
(*   - the first 48 bytes of the Camera (not c->cutscene, at 48).         *)
(* One pin: update_boss_fight_camera stores 0 through                     *)
(* sMarioCamState->cameraEvent.  The other 58 bodies pass with no pin     *)
(* once the read-only parameters are any value (scm_walk loosens          *)
(* CamFootTable's signatures by computation; scm_walk_ok checks the       *)
(* result).                                                               *)
(*                                                                        *)
(* scm_foot: ANY run of the linked set_camera_mode, from any memory where  *)
(* sMarioCamState holds no pointer but into gPlayerCameraState (cam_pins), *)
(* called on a Camera at (cb, co), changes only scm_FP's globals and the   *)
(* Camera's first 48 bytes.  No body assigns the pin (CamFootRo).          *)
(* Next: the world across the call, HoleX with a Camera byte range; it     *)
(* needs PoolData.pool_w (m->floor off the Camera, m->area's camera).      *)
(* ====================================================================== *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs.
From SM64.Generated Require camera math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable CamFootInst ObjTable Unwired.CamFootRo.
From SM64.Proofs.WMotRRequiresA Require StHole.
From SM64.Proofs.WMotRRequiresA Require CamFootSound.
From SM64.Proofs Require CameraModeBody MtxfBody FpuFloor.
Import ListNotations.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition scm_SZ : Z := 48.

Definition scm_FP : list ident := [
  $"sCButtonsPressed"; $"sModeInfo"; $"gCameraMovementFlags"; $"sMarioGeometry"; $"gNumCalls";
  $"sCUpCameraPitch"; $"sCastleEntranceOffset"; $"gCameraZoomDist"; $"sPanDistance"; $"sSoundRequestCount";
  $"sLakituPitch"; $"sSoundRequests"; $"sCameraSoundFlags"; $"sLakituDist"; $"sModeOffsetYaw"; $"sZeroZoomDist";
  $"sSpiralStairsYawOffset"; $"sAreaYaw"; $"gLakituState"; $"sSelectionFlags"; $"gNumFindFloorMisses";
  $"s8DirModeYawOffset"; $"sCSideButtonYaw"; $"gFindFloorIncludeSurfaceIntangible"; $"sStatusFlags";
  $"s8DirModeBaseYaw"; $"sBehindMarioSoundTimer"; $"sFixedModeBasePosition"; $"sZoomAmount"; $"sCameraStoreCUp";
  $"sParTrackTransOff"; $"gCheckingSurfaceCollisionsForCamera"; $"sParTrackPath"; $"sCannonYOffset";
  $"sParTrackIndex"; $"sAreaYawChange"; $"gPlayerCameraState"].
Definition scm_pins : list (ident * fcls) := [($"sMarioCamState", fF)].

Definition scm_ids : list ident := [
  $"find_ceil_from_list"; $"calc_abs_dist"; $"camera_approach_f32_symmetric_bool"; $"rotate_in_xz"; $"vec3f_sub";
  $"find_in_bounds_yaw_wdw_bob_thi"; $"find_floor_from_list"; $"atan2_lookup"; $"clamp_positions_and_find_yaw";
  $"calculate_pitch"; $"update_slide_or_0f_camera"; $"nop_update_water_camera"; $"unused_update_mode_5_camera";
  $"update_mario_camera"; $"update_behind_mario_camera"; $"camera_approach_s16_symmetric_bool"; $"atan2s";
  $"set_camera_yaw_shake"; $"set_camera_pitch_shake"; $"set_camera_roll_shake"; $"update_spiral_stairs_camera";
  $"update_8_directions_camera"; $"update_fixed_camera"; $"update_parallel_tracking_camera"; $"update_in_cannon";
  $"update_c_up"; $"update_outward_radial_camera"; $"update_radial_camera"; $"vec3f_get_dist_and_angle";
  $"approach_f32_asymptotic_bool"; $"offset_rotated"; $"object_pos_to_vec3f"; $"update_boss_fight_camera";
  $"play_sound_cbutton_down"; $"set_mode_c_up"; $"approach_s16_asymptotic_bool"; $"focus_on_mario"; $"lakitu_zoom";
  $"vec3f_set_dist_and_angle"; $"set_environmental_camera_shake"; $"calculate_angles"; $"rotate_in_yz";
  $"play_camera_buzz_if_cdown"; $"play_camera_buzz_if_c_sideways"; $"look_down_slopes"; $"calc_y_to_curr_floor";
  $"calculate_yaw"; $"find_water_level"; $"find_ceil"; $"store_lakitu_cam_info_for_c_up"; $"handle_c_button_movement";
  $"play_sound_cbutton_up"; $"approach_f32"; $"set_camera_mode"; $"play_sound_cbutton_side"; $"pan_ahead_of_player";
  $"play_sound"; $"find_floor"; $"play_sound_button_change_blocked"].

Definition scm_leaf : ftab :=
  [($"sqrtf", ([fA], fA));
   ($"vec3f_copy", ([fFC 12; fA], fFC 12));
   ($"vec3f_set", ([fFC 12; fA; fA; fA], fFC 12));
   ($"vec3f_add", ([fFC 12; fA], fFC 12))].

(* n bytes left of 108 -> bytes left of 48 *)
Definition cut60 (n : Z) : Z := if Z.leb 61 n then n - 60 else n.
Definition ccut (c : fcls) : fcls := match c with fC n => fC (cut60 n) | fFC n => fFC (cut60 n) | _ => c end.
Definition went : Type := (ident * nat * fsig)%type.
Definition wtab (w : list went) : ftab := (map (fun e : went => let '(f, _, s) := e in (f, s)) w ++ scm_leaf)%list.
Definition scm_it : fitab := [(CameraModeBody.trans_ty, ([fC scm_SZ; fFC 44; fFC 32], fN))].
Definition scm_ent_ok (t : ftab) (e : went) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p =>
      match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchk (prog_comp_env p) scm_FP scm_pins t scm_it s f
      | _ => false
      end
  | None => false
  end.
(* loosen each parameter to fA where the body still passes *)
Fixpoint loose (t : ftab) (f : ident) (i : nat) (r : fcls) (done todo : list fcls) : list fcls :=
  match todo with
  | [] => done
  | c :: l => let c' := if scm_ent_ok ((f, ((done ++ fA :: l)%list, r)) :: t) (f, i, ((done ++ fA :: l)%list, r)) then fA else c in
              loose t f i r (done ++ [c'])%list l
  end.
Definition sweep (w : list went) : list went :=
  let t := wtab w in map (fun e : went => let '(f, i, (pcs, r)) := e in (f, i, (loose t f i r [] pcs, r))) w.
Definition scm_walk0 : list went :=
  map (fun e : went => let '(f, i, (pcs, r)) := e in (f, i, (map ccut pcs, ccut r)))
    (filter (fun e : went => mem_idf (fst (fst e)) scm_ids) cf_walk).
Definition scm_walk : list went := Eval vm_compute in Nat.iter 8 sweep scm_walk0.
Definition scm_tab : ftab := wtab scm_walk.

(* THE WALK: all 59 bodies *)
Lemma scm_walk_ok : List.length scm_walk = 59%nat /\ forallb (scm_ent_ok scm_tab) scm_walk = true.
Proof. split; vm_compute; reflexivity. Qed.

(* every sModeTransitions target is walked, at the indirect call's class *)
Lemma scm_trans_fit : forallb (fun id => match ft_find id scm_tab with
    | Some se => ffits se ([fC scm_SZ; fFC 44; fFC 32], fN) | None => false end) CameraModeBody.trans_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the entry: set_camera_mode(the Camera, any mode, any frames) *)
Lemma scm_entry_sig : match ft_find camera._set_camera_mode scm_tab with
    | Some se => ffits se ([fC scm_SZ; fN; fN], fN) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

(* its globals may all be a hole's: no world fact reads them *)
Lemma scm_hole_ids : StHole.hole_ids_ok scm_FP = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* On the link.                                                            *)
(* ---------------------------------------------------------------------- *)
(* the same check, with no assignment to the pin *)
Definition scm_ent_okR (e : went) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p =>
      match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchkR (prog_comp_env p) scm_FP scm_pins scm_tab scm_it s f
      | _ => false
      end
  | None => false
  end.
Lemma scm_walk_okR : forallb scm_ent_okR scm_walk = true.
Proof. vm_compute. reflexivity. Qed.

Section SCM.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Let ge := lp_ge lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + scm_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.

  (* cam_pins' clause for sMarioCamState *)
  Definition mcs_ok (m : mem) : Prop :=
    forall b, Genv.find_symbol ge camera._sMarioCamState = Some b ->
      forall bb oo, Mem.load Mint32 m b 0 = Some (Vptr bb oo) -> Genv.find_symbol ge camera._gPlayerCameraState = Some bb.

  Definition scmLeaf (fd : Clight.fundef) (s : fsig) : Prop :=
    exists fid b, ft_find fid scm_leaf = Some s /\ Genv.find_symbol ge fid = Some b /\
                  Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.

  Lemma mcs_not_fp : mem_idf camera._sMarioCamState scm_FP = false.
  Proof. vm_compute. reflexivity. Qed.
  Lemma pcs_fp : mem_idf camera._gPlayerCameraState scm_FP = true.
  Proof. vm_compute. reflexivity. Qed.

  Section NL.
    Variable nl : block.
    Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
    Hypothesis Hcbnl : Plt cb nl.
    Notation np := (@nil (ident * fcls)).

    Lemma scm_HInv : forall m m', Ple nl (Mem.nextblock m) ->
        Mem.unchanged_on (fun b z => ~ (CamFootSound.FB0 ge scm_FP b \/ Ple nl b \/ (b = cb /\ co <= z < co + scm_SZ)) /\
                                      ~ (exists x c, pin_of x np = Some c /\ Genv.find_symbol ge x = Some b /\ 0 <= z < 4))
          m m' -> mcs_ok m -> mcs_ok m'.
    Proof.
      intros m m' Hnl U H b Hs bb oo Hl. apply (H b Hs bb oo).
      rewrite <- Hl. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - unfold Mem.valid_block. exact (Plt_Ple_trans _ _ _ (HG _ _ Hs) Hnl).
      - intros i _. split.
        + intros [(g & Hg & Hs') | [Hl' | (E & _)]].
          * assert (g = camera._sMarioCamState) by (eapply Genv.genv_vars_inj; eassumption). subst g.
            rewrite mcs_not_fp in Hg. discriminate Hg.
          * exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Hs) Hl')).
          * exact (Hgcb _ _ Hs E).
        + intros (x & c & Hp & _). discriminate Hp.
    Qed.

    Lemma scm_HRp : forall m, mcs_ok m -> forall x c b, pin_of x scm_pins = Some c -> Genv.find_symbol ge x = Some b ->
        forall v, Mem.load Mint32 m b 0 = Some v -> CamFootSound.vokm ge scm_FP cb co scm_SZ nl m c v.
    Proof.
      intros m H x c b Hp Hs v Hl bb oo ->. unfold scm_pins in Hp. cbn [pin_of] in Hp.
      destruct (Pos.eqb $"sMarioCamState" x) eqn:E; [ | discriminate Hp ].
      apply Pos.eqb_eq in E. subst x. injection Hp as <-.
      left. exists camera._gPlayerCameraState. split; [ exact pcs_fp | exact (H b Hs bb oo Hl) ].
    Qed.

    Notation fspecS := (CamFootSound.fspec ge scm_FP np cb co scm_SZ nl [] mcs_ok).
    Let shadow := CamFootSound.shadow_leaf ge scm_FP np cb co scm_SZ nl HSZ HG (np_fp scm_FP) (np_cb ge cb)
                    [] mcs_ok scm_HInv Hcbnl.

    Lemma scm_leaf_ok : forall fd s, scmLeaf fd s -> fspecS fd s.
    Proof.
      intros fd s (fid & b & Hf & Hs & Hff).
      unfold ft_find, scm_leaf in Hf. cbn [find fst] in Hf.
      destruct (Pos.eqb $"sqrtf" fid) eqn:E1.
      { apply Pos.eqb_eq in E1. subst fid. cbv beta iota in Hf; injection Hf as <-.
        intros m vargs t m' vres Hevf _ Hst.
        pose proof (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hevf) as ->.
        split; [ apply CamFootSound.FR_refl | split; [ exact Hst | intros bb oo _; exact I ] ]. }
      destruct (Pos.eqb $"vec3f_copy" fid) eqn:E5.
      { apply Pos.eqb_eq in E5. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_copy" math_util.f_vec3f_copy b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_copy _ _ 12 (ptr_temps math_util.f_vec3f_copy) _ _
                  (match fn_body math_util.f_vec3f_copy with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3f_set" fid) eqn:E6.
      { apply Pos.eqb_eq in E6. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_set" math_util.f_vec3f_set b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_set _ _ 12 (ptr_temps math_util.f_vec3f_set) _ _
                  (match fn_body math_util.f_vec3f_set with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      destruct (Pos.eqb $"vec3f_add" fid) eqn:E7.
      { apply Pos.eqb_eq in E7. subst fid. cbv beta iota in Hf; injection Hf as <-.
        rewrite (math_resolve lp H12 $"vec3f_add" math_util.f_vec3f_add b fd ltac:(vm_compute; reflexivity) Hs Hff).
        refine (shadow math_util.f_vec3f_add _ _ 12 (ptr_temps math_util.f_vec3f_add) _ _
                  (match fn_body math_util.f_vec3f_add with Ssequence _ r => r | _ => Sskip end)
                  eq_refl eq_refl eq_refl _ _ _ _); vm_compute; reflexivity. }
      cbv beta iota in Hf; discriminate Hf.
    Qed.
  End NL.

  Notation GoodS := (Good ge scm_FP scm_pins scm_tab scm_it scmLeaf).

  Lemma scm_tab_good : TabGood ge scm_FP scm_pins scm_tab scm_it scmLeaf.
  Proof.
    intros fid s Hf b fd Hs Hff.
    destruct (ft_find_app fid (map (fun e : went => let '(f, _, s) := e in (f, s)) scm_walk) scm_leaf s Hf) as [Hw | Hl].
    - destruct (ft_find_walk scm_walk _ _ Hw) as (i & Hin).
      pose proof (proj1 (forallb_forall _ _) scm_walk_okR _ Hin) as Hc.
      unfold scm_ent_okR in Hc.
      destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
      destruct ((prog_defmap p) ! fid) as [[[f|ef]|v]|] eqn:Edm; try discriminate Hc.
      left. exists f, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
      + destruct (linkorder_resolves_funct lp _ _ _ (cfLO lp H12 i p Hn) Edm) as (b' & Hs' & Hff').
        unfold ge, lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-.
        rewrite Hff' in Hff. injection Hff as <-. reflexivity.
      + intros id c Hc'. exact (linkorder_comp_env_extends lp p id c (cfLO lp H12 i p Hn) Hc').
    - right. exists fid, b. split; [ exact Hl | split; [ exact Hs | exact Hff ] ].
  Qed.

  Lemma scm_it_good : ItGood ge scm_FP scm_pins scm_tab scm_it scmLeaf.
  Proof.
    intros ty s Hf vf fd Hff Hty.
    destruct (Genv.find_funct_inv _ _ Hff) as (b & ->).
    pose proof Hff as Hfp. rewrite Genv.find_funct_find_funct_ptr in Hfp.
    unfold fit_find, scm_it in Hf. cbn [find fst] in Hf.
    destruct (type_eq CameraModeBody.trans_ty ty) as [<- | N2]; cbv beta iota delta [proj_sumbool] in Hf;
      [ | discriminate Hf ].
    cbv beta iota in Hf; injection Hf as <-.
    destruct (CameraModeBody.trans_fd_ids lp H12 b fd Hfp Hty) as (id & Hid & Hdm).
    destruct (proj1 (Genv.find_def_symbol _ _ _) Hdm) as (b' & Hs' & Hd').
    pose proof (proj1 (forallb_forall _ _) scm_trans_fit id (MtxfBody.mem_id_In _ _ Hid)) as Hfit. cbv beta in Hfit.
    destruct (ft_find id scm_tab) as [se|] eqn:Ese; [ | discriminate Hfit ].
    exists se. split; [ refine (scm_tab_good id se Ese b' fd Hs' _) | exact Hfit ].
    rewrite Genv.find_funct_find_funct_ptr. apply Genv.find_funct_ptr_iff. exact Hd'.
  Qed.

  (* THE RESULT *)
  Theorem scm_foot : forall b fd m c md fr t m' vres,
      Genv.find_symbol ge camera._set_camera_mode = Some b ->
      Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      eval_funcall function_entry2 ge m fd [c; md; fr] t m' vres ->
      (forall bb oo, c = Vptr bb oo -> bb = cb /\ Ptrofs.unsigned oo = co) ->
      (forall bb oo, md <> Vptr bb oo) -> (forall bb oo, fr <> Vptr bb oo) ->
      Plt cb (Mem.nextblock m) ->
      (forall g bg, Genv.find_symbol ge g = Some bg -> Plt bg (Mem.nextblock m)) ->
      mcs_ok m ->
      PK m m'
      /\ Mem.unchanged_on (fun b z => ~ (CamFootSound.FB0 ge scm_FP b \/ (b = cb /\ co <= z < co + scm_SZ))) m m'
      /\ mcs_ok m'.
  Proof.
    intros b fd m c md fr t m' vres Hs Hff Hevf Hc Hmd Hfr Hcb HG Hp.
    set (nl := Mem.nextblock m).
    pose proof scm_entry_sig as Es.
    destruct (ft_find camera._set_camera_mode scm_tab) as [[pcs rc]|] eqn:Ese; [ | discriminate Es ].
    unfold ffits in Es. apply andb_prop in Es as [Epl _].
    pose proof (ro_good_spec ge scm_FP scm_pins cb co scm_SZ nl HSZ HG [] mcs_ok (scm_HInv nl HG)
                  (scm_HRp nl) scm_tab scm_it scmLeaf (scm_leaf_ok nl HG Hcb) scm_tab_good scm_it_good fd _
                  (scm_tab_good _ _ Ese b fd Hs Hff)) as Hsp.
    assert (Hva : Forall2 (CamFootSound.vokm ge scm_FP cb co scm_SZ nl m) pcs [c; md; fr]).
    { refine (CamFootSound.fle_l_forall2 _ _ _ _ _ Epl _).
      - intros x y v H Hv. exact (fle_vok _ _ _ _ _ _ _ H Hv).
      - constructor; [ | constructor; [ apply fvok_np; exact Hmd | constructor; [ apply fvok_np; exact Hfr | constructor ] ] ].
        intros bb oo E. destruct (Hc bb oo E) as (-> & Ho). cbn [fpc].
        split; [ reflexivity | lia ]. }
    assert (P0 : CamFootSound.Pins ge scm_FP [] cb co scm_SZ nl mcs_ok m)
      by (split; [ intros x c0 b0 H; discriminate H | exact Hp ]).
    destruct (Hsp m _ t m' vres Hevf Hva (conj P0 (Ple_refl _))) as ((PKm & U) & ((_ & HP') & _) & _).
    split; [ exact PKm | split; [ | exact HP' ] ].
    eapply Mem.unchanged_on_implies; [ exact U | ].
    intros b0 z N Hv. split; [ | split ].
    - intros [A | [A | A]].
      + apply N. left. exact A.
      + unfold Mem.valid_block in Hv. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Hv A)).
      + apply N. right. exact A.
    - intros (x & c0 & H & _). discriminate H.
    - intros (g & H & _). discriminate H.
  Qed.
End SCM.
