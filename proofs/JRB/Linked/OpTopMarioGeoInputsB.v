(* OpTopMarioGeoInputsB.v — Exact `ClightBigstep` frame lemmas for callees of
   `mario.f_update_mario_geometry_inputs` with byte-range protection on `bm`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario math_util surface_collision level_update area audio_external.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpOutsideSaveCore OpClight0xAActionSafety
  OpClight0xAEvalExprSound OpTopMarioInputs0xA OpTopMarioGeoInputsA.

Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog prog_comp_env.
Module M := mario.
Module SC := surface_collision.
Module LU := level_update.
Module AR := area.
Module AE := audio_external.

(** Exact `WallCollisionData` & `MarioState` geometry field offsets. *)
Lemma tmi_geo_struct_offsets_exact :
  field_offset_of (prog_comp_env SC.prog) SC._WallCollisionData SC._x = Some 0 /\
  field_offset_of (prog_comp_env SC.prog) SC._WallCollisionData SC._y = Some 4 /\
  field_offset_of (prog_comp_env SC.prog) SC._WallCollisionData SC._z = Some 8 /\
  field_offset_of (prog_comp_env SC.prog) SC._WallCollisionData SC._numWalls = Some 22 /\
  field_offset_of (prog_comp_env SC.prog) SC._WallCollisionData SC._walls = Some 24 /\
  field_offset_of mario_ce M._MarioState M._pos = Some 60 /\
  field_offset_of mario_ce M._MarioState M._floor = Some 104 /\
  field_offset_of mario_ce M._MarioState M._ceil = Some 100 /\
  field_offset_of mario_ce M._MarioState M._floorHeight = Some 112 /\
  field_offset_of mario_ce M._MarioState M._ceilHeight = Some 108 /\
  field_offset_of mario_ce M._MarioState M._waterLevel = Some 118 /\
  field_offset_of mario_ce M._MarioState M._floorAngle = Some 116 /\
  field_offset_of mario_ce M._MarioState M._terrainSoundAddend = Some 20 /\
  field_offset_of mario_ce M._MarioState M._invincTimer = Some 38.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Global-block disjointness from `W` for all 15 writable geometry globals. *)
Definition tmi_geo_globals_disj (ge : genv) (W : block -> Z -> Prop) : Prop :=
  forall id b, In id tmi_geo_write_globals -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o.

(** `tmi_linkorder_fun`: resolve an internal function in `lp` from `linkorder`. *)
Lemma tmi_linkorder_fun : forall (q lp : Clight.program) fid fn,
  linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) ->
  forall b, Genv.find_symbol (globalenv lp) fid = Some b ->
  Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal fn).
Proof.
  Local Transparent Linker_program Linker_def Linker_fundef.
  intros q lp fid fn Hlo Hdm b Hs.
  unfold linkorder, Linker_program, linkorder_program in Hlo; destruct Hlo as [LO _].
  destruct (prog_defmap_linkorder _ _ _ _ LO Hdm) as (gd' & Hdm' & Hlo_gd).
  destruct gd' as [fd' |]; [| inv Hlo_gd].
  inversion Hlo_gd as [? ? Hflo |]; subst; inversion Hflo as [? |]; subst.
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hdm'; destruct Hdm' as (b0 & Hs0 & Hd0).
  change (Genv.find_symbol (globalenv lp) fid = Some b0) in Hs0; rewrite Hs in Hs0; inv Hs0.
  unfold Genv.find_funct; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
  exact (proj2 (Genv.find_funct_ptr_iff (Genv.globalenv lp) b0 (Internal fn)) Hd0).
Qed.

(** `tmi_eval_funcall_global_only`: global-only specialization of `A`. *)
Lemma tmi_eval_funcall_global_only :
  forall (ge : genv) m (f : Clight.function) vargs t m' vres av ac (W : block -> Z -> Prop),
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    tmi_stmt_writes_ok av [] [] ac (fn_body f) = true ->
    forallb (fun id => negb (tmi_in_id id (map fst (fn_vars f)))) ac = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1 /\ Mem.nextblock m1 = Mem.nextblock m0) ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m f vargs t m' vres av ac W Hfc Hok Hnl Hval Hsym Hcall.
  eapply tmi_eval_funcall_writes_ok; [exact Hfc | exact Hok | exact Hnl | exact Hval | exact Hsym | intros _ _ _ _ _ [] | exact Hcall].
Qed.

(** `vm_compute` checks for global-only & single-ptr helpers. *)
Lemma tmi_geo_writes_checks :
  tmi_stmt_writes_ok [AR._gWarpTransRed; AR._gWarpTransGreen; AR._gWarpTransBlue; AR._gWarpTransFBSetColor] [] [] [] (fn_body AR.f_set_warp_transition_rgb) = true /\
  tmi_stmt_writes_ok [AR._gWarpTransition] [] [] [AR._set_warp_transition_rgb] (fn_body AR.f_play_transition) = true /\
  tmi_stmt_writes_ok [AE._sSoundRequests; AE._sSoundRequestCount] [] [] [] (fn_body AE.f_play_sound) = true /\
  tmi_stmt_writes_ok [] [SC._pheight] [] [] (fn_body SC.f_find_floor_from_list) = true /\
  tmi_stmt_writes_ok [] [SC._pheight] [] [] (fn_body SC.f_find_ceil_from_list) = true /\
  tmi_stmt_writes_ok [] [SC._data] [SC._y] [] (fn_body SC.f_find_wall_collisions_from_list) = true.
Proof.
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |]. vm_compute; reflexivity. Qed.

(** 1. `set_warp_transition_rgb`, `play_sound`, and `play_transition` preserve ANY `W` disjoint from their globals. *)
Lemma tmi_set_warp_transition_rgb_frame :
  forall (ge : genv) m vargs t m' vres (W : block -> Z -> Prop),
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    eval_funcall function_entry2 ge m (Internal AR.f_set_warp_transition_rgb) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vargs t m' vres W Hval Hgd Hfc.
  eapply tmi_eval_funcall_global_only; [exact Hfc | exact (proj1 tmi_geo_writes_checks) | reflexivity | exact Hval | | intros _ _ _ _ _ _ _ _ []].
  intros id b Hi Hs o; apply Hgd with id; [cbn in Hi; unfold tmi_geo_write_globals; cbn; tauto | exact Hs].
Qed.

Lemma tmi_play_sound_frame :
  forall (ge : genv) m vargs t m' vres (W : block -> Z -> Prop),
    (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj ge W ->
    eval_funcall function_entry2 ge m (Internal AE.f_play_sound) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m vargs t m' vres W Hval Hgd Hfc.
  destruct tmi_geo_writes_checks as (_ & _ & Hps & _).
  eapply tmi_eval_funcall_global_only; [exact Hfc | exact Hps | reflexivity | exact Hval | | intros _ _ _ _ _ _ _ _ []].
  intros id b Hi Hs o; apply Hgd with id; [cbn in Hi; unfold tmi_geo_write_globals; cbn; tauto | exact Hs].
Qed.

(** Generic `Ple`-preserving version of `tmi_exec_writes_ok`: tracks `Ple (Mem.nextblock m) (Mem.nextblock m0)`
    so callees automatically know `forall b o, W b o -> Mem.valid_block m0 b`! *)
Lemma tmi_exec_writes_ok_ple :
  forall (ge : genv) e le m s t le' m' out av ap ff ac (W : block -> Z -> Prop),
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    tmi_stmt_writes_ok av ap ff ac s = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b ty, In id av -> e ! id = Some (b, ty) -> forall o, ~ W b o) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall id b o, In id ap -> le ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid, In fid ac -> e ! fid = None) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m' /\ (forall id, In id ap -> le' ! id = le ! id).
Proof.
  intros ge e le m s t le' m' out av ap ff ac W Hexec.
  induction Hexec; intros Hok Hval Henv Hsym Hptr Hnl Hcall; cbn [tmi_stmt_writes_ok] in Hok; try discriminate.
  - split; [apply Mem.unchanged_on_refl | auto].
  - unfold tmi_lhs_ok in Hok; apply andb_true_iff in Hok as [Hbv Hlhs].
    assert (Hdisj : forall x, ~ W loc x)
      by (eapply tmi_lhs_write_disjoint_W; [unfold tmi_lhs_ok; rewrite Hbv, Hlhs; reflexivity | exact Henv | exact Hsym | exact Hptr | exact H]).
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end.
    + cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hdisj i Hw)] | auto].
    + unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end.
    + match goal with Hst : context [store_bitfield] |- _ => inv Hst end;
      split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hdisj i Hw)] | auto].
  - split; [apply Mem.unchanged_on_refl | intros id0 Hid0].
    apply negb_true_iff in Hok; rewrite PTree.gso; [reflexivity | intro Heq; subst; rewrite (proj2 (tmi_in_id_spec id ap) Hid0) in Hok; discriminate].
  - destruct a; try discriminate; destruct t0; try (rewrite andb_false_r in Hok; discriminate).
    apply andb_true_iff in Hok as [Hopt Hfid]; apply tmi_in_id_spec in Hfid.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [match goal with He : e ! _ = Some _ |- _ => rewrite (Hnl _ Hfid) in He; discriminate end |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => rename Hfp into Hfp0 end.
    match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Hfc into Hfc0 end.
    match goal with Hsy : Genv.find_symbol _ _ = Some _ |- _ => rename Hsy into Hs0 end.
    split; [exact (Hcall _ _ _ _ _ _ _ _ Hfid Hs0 Hfp0 Hval Hfc0) | intros id0 Hid0].
    destruct optid; cbn [set_opttemp]; [rewrite PTree.gso; [reflexivity | intro Heq; subst; apply negb_true_iff in Hopt; rewrite (proj2 (tmi_in_id_spec _ ap) Hid0) in Hopt; discriminate] | reflexivity].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hptr Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 Hk2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hval Henv Hsym Hptr Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHexec H1 Hval Henv Hsym Hptr Hnl Hcall) | exact (IHHexec H2 Hval Henv Hsym Hptr Hnl Hcall)].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - split; [apply Mem.unchanged_on_refl | auto].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hval Henv Hsym Hptr Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hptr Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 Hk2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hval Henv Hsym Hptr Hnl Hcall) as [Hu1 Hk1].
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Hval1 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 Hk2].
    assert (Hval2 : forall b o, W b o -> Mem.valid_block m2 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu2 (Hval1 b o Hw))).
    assert (Hptr2 : forall id b o, In id ap -> le2 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk2 id Hi), (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec3 (proj2 (andb_true_iff _ _) (conj H1 H2)) Hval2 Henv Hsym Hptr2 Hnl Hcall) as [Hu3 Hk3].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | intros id Hi; rewrite (Hk3 id Hi), (Hk2 id Hi), (Hk1 id Hi); reflexivity].
  - exact (IHHexec (tmi_select_switch_writes_ok _ _ _ _ _ _ Hok) Hval Henv Hsym Hptr Hnl Hcall).
Qed.

Lemma tmi_eval_funcall_writes_ok_ple :
  forall (ge : genv) m (f : Clight.function) vargs t m' vres av ap ff ac (W : block -> Z -> Prop),
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    tmi_stmt_writes_ok av ap ff ac (fn_body f) = true ->
    forallb (fun id => negb (tmi_in_id id (map fst (fn_vars f)))) ac = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall le0 id b o,
       bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
       In id ap -> le0 ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1) ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m f vargs t m' vres av ap ff ac W Hfc Hok Hnl_b Hval Hsym Hptr Hcall.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  destruct (tmi_alloc_vars_fresh_unch _ _ _ _ _ _ W Hal0 Hval) as [Hu_a He_a].
  assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_a (Hval b o Hw))).
  assert (Hnl : forall fid, In fid ac -> e ! fid = None)
    by (intros fid Hf; eapply (tmi_alloc_vars_dom _ _ _ _ _ _ fid Hal0 (PTree.gempty _ fid));
        rewrite forallb_forall in Hnl_b; pose proof (Hnl_b fid Hf) as Hb0; apply negb_true_iff in Hb0;
        intro Hin; rewrite (proj2 (tmi_in_id_spec fid _) Hin) in Hb0; discriminate).
  assert (Hfresh : forall id b ty, e ! id = Some (b, ty) -> forall o, ~ W b o)
    by (intros id b ty H0 o Hw; destruct (He_a _ _ _ H0) as [Hm | Hnf]; [rewrite PTree.gempty in Hm; discriminate | exact (Hnf (Hval b o Hw))]).
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hbt into Hbt0 end.
  destruct (tmi_exec_writes_ok_ple _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb0 Hok Hval1
              (fun id b ty _ He => Hfresh id b ty He) Hsym (fun id b o Hi Hl => Hptr _ id b o Hbt0 Hi Hl) Hnl Hcall) as [Hu_b _].
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => pose proof (tmi_free_blocks_of_env_unch ge _ _ _ W Hfresh Hf) as Hu_f end.
  eapply Mem.unchanged_on_trans; [exact Hu_a | eapply Mem.unchanged_on_trans; [exact Hu_b | exact Hu_f]].
Qed.

(** 2. Now `tmi_play_transition_frame` is a 5-line QED! *)
Lemma tmi_play_transition_frame :
  forall (lp : Clight.program) m vargs t m' vres (W : block -> Z -> Prop),
    linkorder AR.prog lp -> (forall b o, W b o -> Mem.valid_block m b) ->
    tmi_geo_globals_disj (globalenv lp) W ->
    eval_funcall function_entry2 (globalenv lp) m (Internal AR.f_play_transition) vargs t m' vres ->
    Mem.unchanged_on W m m'.
Proof.
  intros lp m vargs t m' vres W Hlo Hval Hgd Hfc.
  destruct tmi_geo_writes_checks as (_ & Hpt & _).
  eapply tmi_eval_funcall_writes_ok_ple; [exact Hfc | exact Hpt | vm_compute; reflexivity | exact Hval | | intros _ _ _ _ _ [] |].
  - intros id b [<- | []] Hs o; exact (Hgd AR._gWarpTransition b ltac:(unfold tmi_geo_write_globals; cbn; tauto) Hs o).
  - intros fid b fd va t0 m0 m1 vr [<- | []] Hs Hfp Hval0 Hc.
    pose proof (tmi_linkorder_fun AR.prog lp AR._set_warp_transition_rgb AR.f_set_warp_transition_rgb Hlo ltac:(vm_compute; reflexivity) b Hs) as Hfd.
    rewrite Hfd in Hfp; inv Hfp; exact (tmi_set_warp_transition_rgb_frame _ _ _ _ _ _ W Hval0 Hgd Hc).
Qed.

Local Lemma tmi_ptr_add_4k : forall o k,
  (k = 0 \/ k = 1 \/ k = 2) -> Ptrofs.unsigned o + 12 <= Ptrofs.modulus ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))) = Ptrofs.unsigned o + 4 * k.
Proof.
  intros o k [-> | [-> | ->]] Hm; pose proof (Ptrofs.unsigned_range o) as Hr; change Ptrofs.modulus with 4294967296 in Hm, Hr;
    unfold Ptrofs.add; [replace (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 0)))) with 0 by (vm_compute; reflexivity)
    |replace (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))) with 4 by (vm_compute; reflexivity)
    |replace (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 2)))) with 8 by (vm_compute; reflexivity)];
    rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia.
Qed.

(** 3. `tmi_vec3f_copy_frame`: writes ONLY `dest@[0..12)`, copying `src[0..2]`. *)
Lemma tmi_vec3f_copy_frame :
  forall (ge : genv) m bd od bs os t m' vres (W : block -> Z -> Prop),
    Ptrofs.unsigned od + 12 <= Ptrofs.modulus ->
    Ptrofs.unsigned os + 12 <= Ptrofs.modulus ->
    Mem.valid_block m bd ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall x, Ptrofs.unsigned od <= x < Ptrofs.unsigned od + 12 -> ~ W bd x) ->
    eval_funcall function_entry2 ge m (Internal math_util.f_vec3f_copy) [Vptr bd od; Vptr bs os] t m' vres ->
    Mem.unchanged_on W m m' /\
    (forall vy, (bd <> bs \/ Ptrofs.unsigned os + 8 <= Ptrofs.unsigned od \/ Ptrofs.unsigned od + 4 <= Ptrofs.unsigned os + 4) ->
       Mem.load Mfloat32 m bs (Ptrofs.unsigned os + 4) = Some (Vsingle vy) ->
       Mem.load Mfloat32 m' bd (Ptrofs.unsigned od + 4) = Some (Vsingle vy)).
Proof.
  intros ge m bd od bs os t m' vres W HmodD HmodS Hval_bd Hval Hdisj Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars math_util.f_vec3f_copy] in *; match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  match goal with Hal2 : alloc_variables _ _ _ [] _ _ |- _ => inv Hal2 end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params math_util.f_vec3f_copy bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Ha : Mem.alloc m 0 _ = (?ma, ?ba) |- _ =>
    assert (Hu_a : Mem.unchanged_on W m ma) by (eapply Mem.alloc_unchanged_on; exact Ha);
    assert (Hfresh : ~ Mem.valid_block m ba) by exact (Mem.fresh_block_alloc _ _ _ _ _ Ha);
    rename Ha into Ha0; rename ba into b_loc; rename ma into m_a end.
  assert (Hbd_ne_loc : bd <> b_loc) by (intro Heq; subst; exact (Hfresh Hval_bd)).
  assert (Hu_val : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_a) by (eapply Mem.alloc_unchanged_on; exact Ha0).
  assert (Hld_a : forall ch b0 o0 v, Mem.valid_block m b0 -> Mem.load ch m b0 o0 = Some v -> Mem.load ch m_a b0 o0 = Some v)
    by (intros ch b0 o0 v Hv Hl; eapply Mem.load_unchanged_on; [exact Hu_val | intros ? ?; exact Hv | exact Hl]).
  match goal with Hb : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body math_util.f_vec3f_copy] in Hb; rename Hb into Hbody end.
  assert (Hne_loc : forall o, ~ W b_loc o) by (intros o Hw; exact (Hfresh (Hval b_loc o Hw))).
  assert (Hcopy1 : forall le_s m_s tid_p tid_v k tr le_o m_o out_s,
            (k = 0 \/ k = 1 \/ k = 2) ->
            (PTree.set math_util._dest (b_loc, tptr tfloat) empty_env) ! math_util._dest = Some (b_loc, tptr tfloat) ->
            Mem.load Mptr m_s b_loc 0 = Some (Vptr bd od) ->
            le_s ! math_util._src = Some (Vptr bs os) -> tid_p <> math_util._src -> tid_v <> math_util._src -> tid_v <> tid_p ->
            exec_stmt function_entry2 ge (PTree.set math_util._dest (b_loc, tptr tfloat) empty_env) le_s m_s
              (Ssequence (Sset tid_p (Evar math_util._dest (tptr tfloat)))
                (Ssequence (Sset tid_v (Ederef (Ebinop Oadd (Etempvar math_util._src (tptr tfloat)) (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat))
                  (Sassign (Ederef (Ebinop Oadd (Etempvar tid_p (tptr tfloat)) (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat) (Etempvar tid_v tfloat))))
              tr le_o m_o out_s ->
            out_s = Out_normal /\ le_o ! math_util._src = Some (Vptr bs os) /\
            Mem.unchanged_on W m_s m_o /\ Mem.load Mptr m_o b_loc 0 = Some (Vptr bd od) /\
            (exists v, Mem.load Mfloat32 m_s bs (Ptrofs.unsigned os + 4 * k) = Some v /\
                       Mem.store Mfloat32 m_s bd (Ptrofs.unsigned od + 4 * k) v = Some m_o)).
  { intros le_s m_s tid_p tid_v k tr le_o m_o out_s Hk Henv_l Hloc_l Hsrc Np Nv Nvp Hex.
    inv Hex; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end].
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset tid_p _) _ _ _ _ |- _ => inv H1 end.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [match goal with Heq : _ ! math_util._dest = Some _ |- _ => rewrite Henv_l in Heq; inv Heq end
              | match goal with Hn : _ ! math_util._dest = None |- _ => rewrite Henv_l in Hn; discriminate end] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [tptr tfloat access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    cbn [tptr tfloat Archi.ptr64 access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
    unfold Mem.loadv, Mptr in *; cbn [Archi.ptr64] in *; change (Ptrofs.unsigned Ptrofs.zero) with 0 in *; rewrite Hloc_l in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset tid_v _) _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; congruence end] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset tid_v _) _ _ _ _ |- _ => inv H2 end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar math_util._src _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite PTree.gso in * by (exact (not_eq_sym Np)); rewrite Hsrc in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [tfloat access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    cbn [tfloat access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end); unfold Mem.loadv in *.
    rewrite (tmi_ptr_add_4k _ k Hk HmodS) in *.
    match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Has end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar tid_p _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite PTree.gso in * by (exact (not_eq_sym Nvp));
    rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has; [| cbn [tfloat access_mode] in *; discriminate] end.
    cbn [tfloat access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end); unfold Mem.storev in *.
    rewrite (tmi_ptr_add_4k _ k Hk HmodD) in *.
    match goal with Hev : eval_expr _ _ _ _ (Etempvar tid_v _) _ |- _ => inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tfloat in Hsc; cbn in Hsc; match type of Hsc with context [match ?vv with _ => _ end] => destruct vv; cbn in Hsc; try discriminate end; inv Hsc end.
    match goal with Hst : Mem.store Mfloat32 _ _ _ _ = Some m_o |- _ => rename Hst into H_st end.
    match goal with Hl_s : Mem.load Mfloat32 _ _ _ = Some _ |- _ => rename Hl_s into H_ls end.
    split; [reflexivity | split; [rewrite PTree.gso by (exact (not_eq_sym Nv)); rewrite PTree.gso by (exact (not_eq_sym Np)); exact Hsrc | split;
      [eapply Mem.store_unchanged_on; [exact H_st | intros x Hx; apply Hdisj; cbn in Hx; destruct Hk as [-> | [-> | ->]]; lia]
      | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ H_st Mint32 _ 0 (or_introl (not_eq_sym Hbd_ne_loc))); exact Hloc_l | eexists; exact (conj H_ls H_st)]]]]. }
  assert (Hval_a : forall b o, W b o -> Mem.valid_block m_a b) by (intros b o Hw; exact (Mem.valid_block_alloc _ _ _ _ _ Ha0 _ (Hval b o Hw))).
  (* Step 0: `_dest = dest` *)
  inv Hbody; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H0 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H0 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; inv H | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar math_util._dest _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Has; inv Has; [| cbn [tptr tfloat access_mode] in *; discriminate] end.
  cbn [tptr tfloat Archi.ptr64 access_mode] in *; try (match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end); unfold Mem.storev, Mptr in *; cbn [Archi.ptr64] in *; change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast, tptr in Hsc; cbn [Archi.ptr64] in Hsc; cbn in Hsc; inv Hsc end.
  match goal with Hst0 : Mem.store Mint32 m_a _ 0 _ = Some _ |- _ => rename Hst0 into Hst_0 end.
  match goal with Heq : Some (b_loc, _) = Some (_, _) |- _ => inv Heq end.
  match type of Hst_0 with Mem.store _ _ ?bb _ _ = Some ?mm =>
    assert (Hu_s0 : Mem.unchanged_on W m_a mm) by (eapply Mem.store_unchanged_on; [exact Hst_0 | intros i _ Hw; exact (Hne_loc i Hw)]) end.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_0) as Hloc_s0; cbn [Val.load_result] in Hloc_s0.
  assert (Hsrc0 : (PTree.set math_util._src (Vptr bs os) (PTree.set math_util._dest (Vptr bd od) (create_undef_temps (fn_temps math_util.f_vec3f_copy)))) ! math_util._src = Some (Vptr bs os)) by (rewrite PTree.gss; reflexivity).
  (* Step 1: k = 0 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'5 _) _) _ _ _ _ |- _ => eapply (Hcopy1 _ _ math_util._t'5 math_util._t'6 0) in Hx; [destruct Hx as (Ho & _); congruence | left; reflexivity | exact eq_refl | exact Hloc_s0 | exact Hsrc0 | discriminate | discriminate | discriminate] end] end.
  match goal with Hc0 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'5 _) _) _ _ _ _ |- _ =>
    eapply (Hcopy1 _ _ math_util._t'5 math_util._t'6 0) in Hc0;
      [destruct Hc0 as (_ & Hsrc1 & Hu1 & Hloc1 & (v0 & Hld0 & Hst1)) | left; reflexivity | exact eq_refl | exact Hloc_s0 | exact Hsrc0 | discriminate | discriminate | discriminate] end.
  (* Step 2: k = 1 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'3 _) _) _ _ _ _ |- _ => eapply (Hcopy1 _ _ math_util._t'3 math_util._t'4 1) in Hx; [destruct Hx as (Ho & _); congruence | right; left; reflexivity | exact eq_refl | exact Hloc1 | exact Hsrc1 | discriminate | discriminate | discriminate] end] end.
  match goal with Hc1 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'3 _) _) _ _ _ _ |- _ =>
    eapply (Hcopy1 _ _ math_util._t'3 math_util._t'4 1) in Hc1;
      [destruct Hc1 as (_ & Hsrc2 & Hu2 & Hloc2 & (v1 & Hld1 & Hst2)) | right; left; reflexivity | exact eq_refl | exact Hloc1 | exact Hsrc1 | discriminate | discriminate | discriminate] end.
  (* Step 3: k = 2 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'1 _) _) _ _ _ _ |- _ => eapply (Hcopy1 _ _ math_util._t'1 math_util._t'2 2) in Hx; [destruct Hx as (Ho & _); congruence | right; right; reflexivity | exact eq_refl | exact Hloc2 | exact Hsrc2 | discriminate | discriminate | discriminate] end] end.
  match goal with Hc2 : exec_stmt _ _ _ _ _ (Ssequence (Sset math_util._t'1 _) _) _ _ _ _ |- _ =>
    eapply (Hcopy1 _ _ math_util._t'1 math_util._t'2 2) in Hc2;
      [destruct Hc2 as (_ & _ & Hu3 & _ & (v2 & Hld2 & Hst3)) | right; right; reflexivity | exact eq_refl | exact Hloc2 | exact Hsrc2 | discriminate | discriminate | discriminate] end.
  (* Free local `_dest` *)
  match goal with Hf : Mem.free_list _ _ = Some m' |- _ => rename Hf into Hfr0 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hsq end.
  assert (Hfr_u : Mem.unchanged_on W m2 m'). { eapply tmi_free_blocks_of_env_unch; [| exact Hfr0]. intros id0 b0 ty0 He0; destruct (ident_eq id0 math_util._dest) as [-> | Hni]; [rewrite PTree.gss in He0; inv He0; exact Hne_loc | rewrite PTree.gso in He0 by exact Hni; rewrite PTree.gempty in He0; discriminate]. }
  match type of Hfr0 with Mem.free_list _ (blocks_of_env _ (PTree.set _ (?bl, _) _)) = _ => assert (Hfr_bd : Mem.unchanged_on (fun b _ => b <> bl) m2 m') end.
  { match type of Hfr0 with Mem.free_list _ (blocks_of_env _ (PTree.set _ (?bl, _) _)) = _ => eapply tmi_free_blocks_of_env_unch; [| exact Hfr0]; intros id0 b0 ty0 He0 _ Hne; destruct (ident_eq id0 math_util._dest) as [-> | Hni]; [rewrite PTree.gss in He0; inv He0; exact (Hne eq_refl) | rewrite PTree.gso in He0 by exact Hni; rewrite PTree.gempty in He0; discriminate] end. }
  split; [eapply Mem.unchanged_on_trans; [exact Hu_a | eapply Mem.unchanged_on_trans; [exact Hu_s0 | eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.unchanged_on_trans; [exact Hu3 | exact Hfr_u]]]]] |].
  intros vy Hdisj_sd Hvy.
  assert (Hbs_val : Mem.valid_block m bs) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hvy) (Ptrofs.unsigned os + 4) (ltac:(cbn; lia)))).
  match type of Hst_0 with Mem.store _ _ ?bl _ _ = _ =>
    assert (Hbs_ne_loc : bs <> bl) by (intro Heq; subst; exact (Hfresh Hbs_val)) end.
  assert (Hvy_a : Mem.load Mfloat32 m_a bs (Ptrofs.unsigned os + 4) = Some (Vsingle vy)) by exact (Hld_a Mfloat32 bs _ _ Hbs_val Hvy).
  match type of Hst_0 with Mem.store _ _ _ _ _ = Some ?mm0 => assert (Hvy_0 : Mem.load Mfloat32 mm0 bs (Ptrofs.unsigned os + 4) = Some (Vsingle vy)) end.
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_0 Mfloat32 bs (Ptrofs.unsigned os + 4) (or_introl Hbs_ne_loc)). exact Hvy_a. }
  match type of Hst1 with Mem.store _ _ _ _ _ = Some ?mm1 => assert (Hvy_1 : Mem.load Mfloat32 mm1 bs (Ptrofs.unsigned os + 4) = Some (Vsingle vy)) end.
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 Mfloat32 bs (Ptrofs.unsigned os + 4)). exact Hvy_0. destruct Hdisj_sd as [Hne | [Hl | Hr]]; [left; exact (not_eq_sym Hne) | right; left; cbn; lia | right; right; cbn; lia]. }
  rewrite Z.mul_1_r in Hld1, Hst2; rewrite Hvy_1 in Hld1; inv Hld1.
  match type of Hst2 with Mem.store _ _ _ _ _ = Some ?mm2 => assert (Hld2' : Mem.load Mfloat32 mm2 bd (Ptrofs.unsigned od + 4) = Some (Vsingle vy)) by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as Ls; cbn [Val.load_result] in Ls; exact Ls) end.
  match type of Hst3 with Mem.store _ _ _ _ _ = Some ?mm3 => assert (Hld3' : Mem.load Mfloat32 mm3 bd (Ptrofs.unsigned od + 4) = Some (Vsingle vy)) end.
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 Mfloat32 bd (Ptrofs.unsigned od + 4)); [exact Hld2' | right; left; change (size_chunk Mfloat32) with 4; lia]. }
  exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hfr_bd (fun _ _ => Hbd_ne_loc) Hld3').
Qed.
