(* ======================================================================= *)
(* OpMarioStep.v -- Operational CompCert ClightBigstep Proofs for Lifted   *)
(* -DVERSION_JP=1 SM64.Generated.mario_step:                               *)
(*   1. f_should_strengthen_gravity_for_jump_ascent (pure + 0xA zero)      *)
(*   2. f_apply_twirl_gravity (footprint: vel[1]@76..79 only)              *)
(*   3. f_apply_gravity (0xA footprint + exact IEEE-754 Float32 step for   *)
(*      default 0xA actions, ACT_SLIDE_KICK/ACT_LONG_JUMP, and             *)
(*      ACT_FLAG_METAL_WATER)                                              *)
(*   4. f_apply_vertical_wind (footprint: vel[1]@76..79 only)              *)
(*   5. f_perform_ground_step (fn_vars stack-frame footprint, intendedPos  *)
(*      Float32 formula, return-code remapping 3 -> 2)                     *)
(*   6. f_perform_air_step (fn_vars stack-frame footprint, intendedPos     *)
(*      Float32 formula)                                                   *)
(*                                                                         *)
(* Zero syntactic grep: every footprint, purity, return-code, and IEEE-754 *)
(* Float32 value theorem is proved operationally over ClightBigstep.       *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario_step.
From SM64.Proofs.Linked Require JRBLinkCore.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Composite Layout (vm_compute on lifted mario_step.prog)        *)
(* ----------------------------------------------------------------------- *)

Definition tyMS    : type := Tstruct mario_step._MarioState noattr.
Definition tyMSp   : type := tptr tyMS.
Definition tyMBS   : type := Tstruct mario_step._MarioBodyState noattr.
Definition tyMBSp  : type := tptr tyMBS.
Definition tySurf  : type := Tstruct mario_step._Surface noattr.
Definition tySurfp : type := tptr tySurf.
Definition tyNorm  : type := Tstruct mario_step.__732 noattr.
Definition tyObj   : type := Tstruct mario_step._Object noattr.
Definition tyObjp  : type := tptr tyObj.

Definition ms_ce : composite_env := prog_comp_env mario_step.prog.
Arguments ms_ce : simpl never.

Definition get_members (ce : composite_env) (id : ident) : members :=
  match ce ! id with
  | Some co => co_members co
  | None => nil
  end.

Definition mario_state_members : members := get_members ms_ce mario_step._MarioState.
Definition mario_body_members  : members := get_members ms_ce mario_step._MarioBodyState.
Definition surface_members     : members := get_members ms_ce mario_step._Surface.
Definition norm_members        : members := get_members ms_ce mario_step.__732.
Definition object_members      : members := get_members ms_ce mario_step._Object.
Definition objnode_members     : members := get_members ms_ce mario_step._ObjectNode.
Definition gfxobj_members      : members := get_members ms_ce mario_step._GraphNodeObject.
Arguments mario_state_members : simpl never.
Arguments mario_body_members  : simpl never.
Arguments surface_members     : simpl never.
Arguments norm_members        : simpl never.
Arguments object_members      : simpl never.
Arguments objnode_members     : simpl never.
Arguments gfxobj_members      : simpl never.

Definition cenv_has_struct (ge : Clight.genv) (id : ident) (mems : members) : Prop :=
  exists co,
    (genv_cenv ge) ! id = Some co /\
    co_members co = mems /\
    forall fld d,
      field_offset ms_ce fld mems = OK (d, Full) ->
      field_offset (genv_cenv ge) fld mems = OK (d, Full).

Definition cenv_has_mario_step (ge : Clight.genv) : Prop :=
  cenv_has_struct ge mario_step._MarioState mario_state_members /\
  cenv_has_struct ge mario_step._MarioBodyState mario_body_members /\
  cenv_has_struct ge mario_step._Surface surface_members /\
  cenv_has_struct ge mario_step.__732 norm_members /\
  cenv_has_struct ge mario_step._Object object_members /\
  cenv_has_struct ge mario_step._ObjectNode objnode_members /\
  cenv_has_struct ge mario_step._GraphNodeObject gfxobj_members.

Lemma genv_cenv_globalenv : forall p, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

Lemma genv_cenv_mario_step : genv_cenv (globalenv mario_step.prog) = ms_ce.
Proof. exact (genv_cenv_globalenv mario_step.prog). Qed.

Lemma cenv_has_struct_self :
  forall id,
    match ms_ce ! id with Some _ => true | None => false end = true ->
    cenv_has_struct (globalenv mario_step.prog) id (get_members ms_ce id).
Proof.
  intros id H.
  destruct (ms_ce ! id) as [co|] eqn:E; [| discriminate H].
  exists co. repeat split.
  - rewrite genv_cenv_mario_step. exact E.
  - unfold get_members. rewrite E. reflexivity.
  - intros fld d Hf. rewrite genv_cenv_mario_step. exact Hf.
Qed.

Lemma cenv_has_mario_step_self : cenv_has_mario_step (globalenv mario_step.prog).
Proof.
  unfold cenv_has_mario_step, mario_state_members, mario_body_members,
         surface_members, norm_members, object_members, objnode_members, gfxobj_members.
  repeat split; apply cenv_has_struct_self; vm_compute; reflexivity.
Qed.

Lemma mario_step_struct_sizes :
  sizeof ms_ce tyMS   = 200 /\
  sizeof ms_ce tyMBS  = 40  /\
  sizeof ms_ce tySurf = 48  /\
  sizeof ms_ce tyObj  = 608 /\
  sizeof ms_ce (tarray tfloat 3) = 12.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma ms_offsets_exact :
  field_offset ms_ce mario_step._input              mario_state_members = OK (2, Full)   /\
  field_offset ms_ce mario_step._flags              mario_state_members = OK (4, Full)   /\
  field_offset ms_ce mario_step._action             mario_state_members = OK (12, Full)  /\
  field_offset ms_ce mario_step._terrainSoundAddend mario_state_members = OK (20, Full)  /\
  field_offset ms_ce mario_step._faceAngle          mario_state_members = OK (44, Full)  /\
  field_offset ms_ce mario_step._angleVel           mario_state_members = OK (50, Full)  /\
  field_offset ms_ce mario_step._pos                mario_state_members = OK (60, Full)  /\
  field_offset ms_ce mario_step._vel                mario_state_members = OK (72, Full)  /\
  field_offset ms_ce mario_step._forwardVel         mario_state_members = OK (84, Full)  /\
  field_offset ms_ce mario_step._wall               mario_state_members = OK (96, Full)  /\
  field_offset ms_ce mario_step._floor              mario_state_members = OK (104, Full) /\
  field_offset ms_ce mario_step._marioObj           mario_state_members = OK (136, Full) /\
  field_offset ms_ce mario_step._marioBodyState     mario_state_members = OK (152, Full) /\
  field_offset ms_ce mario_step._peakHeight         mario_state_members = OK (188, Full) /\
  field_offset ms_ce mario_step._gettingBlownGravity mario_state_members = OK (196, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma mbs_surf_obj_offsets_exact :
  field_offset ms_ce mario_step._wingFlutter mario_body_members = OK (7, Full)  /\
  field_offset ms_ce mario_step._type        surface_members    = OK (0, Full)  /\
  field_offset ms_ce mario_step._normal      surface_members    = OK (28, Full) /\
  field_offset ms_ce mario_step._y           norm_members       = OK (4, Full)  /\
  field_offset ms_ce mario_step._header      object_members     = OK (0, Full)  /\
  field_offset ms_ce mario_step._gfx         objnode_members    = OK (0, Full)  /\
  field_offset ms_ce mario_step._angle       gfxobj_members     = OK (26, Full) /\
  field_offset ms_ce mario_step._pos         gfxobj_members     = OK (32, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma ms_ce_eq : ms_ce = prog_comp_env mario_step.prog.
Proof. reflexivity. Qed.

Lemma ms_structs_complete :
  complete_members ms_ce mario_state_members = true /\
  complete_members ms_ce mario_body_members = true /\
  complete_members ms_ce surface_members = true /\
  complete_members ms_ce norm_members = true /\
  complete_members ms_ce object_members = true /\
  complete_members ms_ce objnode_members = true /\
  complete_members ms_ce gfxobj_members = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Global Opaque ms_ce mario_state_members mario_body_members
  surface_members norm_members object_members objnode_members gfxobj_members.

(* ----------------------------------------------------------------------- *)
(* 2. Exact JP Constants & IEEE-754 Float32 Definitions                    *)
(* ----------------------------------------------------------------------- *)

Definition c_INPUT_A_DOWN               : Z := 0x0080.
Definition c_MARIO_WING_CAP             : Z := 0x00000008.
Definition c_MARIO_UNKNOWN_08           : Z := 0x00000100.
Definition c_ACT_FLAG_INTANGIBLE        : Z := 0x00001000.
Definition c_ACT_FLAG_METAL_WATER       : Z := 0x00004000.
Definition c_ACT_FLAG_INVULNERABLE      : Z := 0x00020000.
Definition c_ACT_FLAG_CONTROL_JUMP_HT   : Z := 0x02000000.

Definition c_ACT_TWIRLING               : Z := 0x108008A4.
Definition c_ACT_SHOT_FROM_CANNON       : Z := 0x00880898.
Definition c_ACT_LONG_JUMP              : Z := 0x03000888.
Definition c_ACT_SLIDE_KICK             : Z := 0x018008AA.
Definition c_ACT_BBH_ENTER_SPIN         : Z := 0x00001535.
Definition c_ACT_LAVA_BOOST             : Z := 0x010208B7.
Definition c_ACT_FALL_AFTER_STAR_GRAB   : Z := 0x00001904.
Definition c_ACT_GETTING_BLOWN          : Z := 0x010208B8.
Definition c_ACT_FLYING                 : Z := 0x10880899.
Definition c_ACT_FREEFALL               : Z := 0x0100088C.
Definition c_ACT_DIVE                   : Z := 0x0188088A.
Definition c_ACT_FORWARD_ROLLOUT        : Z := 0x010008A6.
Definition c_ACT_BACKWARD_ROLLOUT       : Z := 0x010008AD.
Definition c_ACT_JUMP_KICK              : Z := 0x018008AC.

Definition f32_0     : float32 := Float32.of_bits (Int.repr 0).
Definition f32_1_6   : float32 := Float32.of_bits (Int.repr 1070386381).
Definition f32_2     : float32 := Float32.of_bits (Int.repr 1073741824).
Definition f32_4     : float32 := Float32.of_bits (Int.repr 1082130432).
Definition f32_16    : float32 := Float32.of_bits (Int.repr 1098907648).
Definition f32_20    : float32 := Float32.of_bits (Int.repr 1101004800).
Definition f32_75    : float32 := Float32.of_bits (Int.repr 1117126656).
Definition f32_neg16 : float32 := Float32.neg f32_16.
Definition f32_neg75 : float32 := Float32.neg f32_75.

(* Exact IEEE-754 Float32 gravity step (matches C including NaN, +-0, inf). *)
Definition f32_grav_step (vy g term : float32) : float32 :=
  let v1 := Float32.sub vy g in
  if Float32.cmp Clt v1 term then term else v1.

Definition f32_ground_intended (p ny v : float32) : float32 :=
  Float32.add p (Float32.mul ny (Float32.div v f32_4)).

Definition f32_air_intended (p v : float32) : float32 :=
  Float32.add p (Float32.div v f32_4).

(* ----------------------------------------------------------------------- *)
(* 3. Memory-Frame & Stack-Variable Footprint Engine                       *)
(* ----------------------------------------------------------------------- *)

Definition in_range (lo sz o : Z) : Prop := lo <= o < lo + sz.

Definition in_ranges (W : list (Z * Z)) (o : Z) : Prop :=
  Exists (fun p => in_range (fst p) (snd p) o) W.

Definition outside_m_ranges_valid (m0 : mem) (bm : block) (W : list (Z * Z))
    (b : block) (o : Z) : Prop :=
  Mem.valid_block m0 b /\ (b <> bm \/ ~ in_ranges W o).

Definition range_subset_b (lo sz : Z) (W : list (Z * Z)) : bool :=
  existsb (fun p => (fst p <=? lo) && (lo + sz <=? fst p + snd p)) W.

Definition ranges_bounded (W : list (Z * Z)) : bool :=
  forallb (fun p => (0 <=? fst p) && (0 <=? snd p) && (fst p + snd p <=? 1024)) W.

Lemma range_subset_b_sound :
  forall lo sz W o,
    range_subset_b lo sz W = true ->
    lo <= o < lo + sz ->
    in_ranges W o.
Proof.
  intros lo sz W o Hsub Ho.
  unfold range_subset_b in Hsub.
  apply existsb_exists in Hsub as [[a s] [Hin Hb]].
  apply andb_prop in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  apply Exists_exists. exists (a, s). split; [exact Hin | unfold in_range; cbn in *; lia].
Qed.

Lemma range_subset_bounded :
  forall lo sz W,
    ranges_bounded W = true ->
    range_subset_b lo sz W = true ->
    0 <= sz ->
    0 <= lo /\ lo + sz <= 1024.
Proof.
  intros lo sz W Hrb Hsub Hsz.
  unfold range_subset_b in Hsub.
  apply existsb_exists in Hsub as [[a s] [Hin Hb]].
  apply andb_prop in Hb as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  unfold ranges_bounded in Hrb. rewrite forallb_forall in Hrb.
  specialize (Hrb (a, s) Hin).
  apply andb_prop in Hrb as [Hrb1 Hrb2].
  apply andb_prop in Hrb1 as [Ha Hs].
  apply Z.leb_le in Ha. apply Z.leb_le in Hs. apply Z.leb_le in Hrb2.
  cbn in *. lia.
Qed.

Lemma int_bounds_exact : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647.
Proof. vm_compute. split; reflexivity. Qed.

Lemma ptrofs_max_unsigned_exact : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma unchanged_on_mono :
  forall (P Q : block -> Z -> Prop) m m',
    (forall b o, P b o -> Q b o) ->
    Mem.unchanged_on Q m m' ->
    Mem.unchanged_on P m m'.
Proof.
  intros P Q m m' Himp [Hnb Hperm Hcont].
  constructor; [exact Hnb | |].
  - intros b ofs k p Hp Hvb. exact (Hperm b ofs k p (Himp b ofs Hp) Hvb).
  - intros b ofs Hp Hperm'. exact (Hcont b ofs (Himp b ofs Hp) Hperm').
Qed.

Lemma unchanged_on_refl_strong :
  forall (P : block -> Z -> Prop) m, Mem.unchanged_on P m m.
Proof. intros P m. apply Mem.unchanged_on_refl. Qed.

Lemma alloc_variables_fresh_env :
  forall ge m0 e m vars e' m',
    alloc_variables ge e m vars e' m' ->
    (forall b, Mem.valid_block m0 b -> Mem.valid_block m b) ->
    (forall id b ty, e ! id = Some (b, ty) -> ~ Mem.valid_block m0 b) ->
    (forall id, ~ In id (map fst vars) -> e ! id = None -> e' ! id = None) /\
    (forall b, Mem.valid_block m0 b -> Mem.valid_block m' b) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m m' /\
    (forall id b ty, e' ! id = Some (b, ty) -> ~ Mem.valid_block m0 b).
Proof.
  intros ge m0 e m vars e' m' Halloc.
  induction Halloc; intros Hm0 Hpre.
  - split; [intros; assumption | split; [exact Hm0 | split; [apply Mem.unchanged_on_refl | exact Hpre]]].
  - assert (Hvb1 : forall b, Mem.valid_block m0 b -> Mem.valid_block m1 b).
    { intros b Hb. eapply Mem.valid_block_alloc; eauto. }
    assert (Hfresh_b1 : ~ Mem.valid_block m0 b1).
    { intros Hv. exact (Mem.fresh_block_alloc _ _ _ _ _ H (Hm0 b1 Hv)). }
    assert (Hpre1 : forall id0 b0 ty0, (PTree.set id (b1, ty) e) ! id0 = Some (b0, ty0) ->
                                       ~ Mem.valid_block m0 b0).
    { intros id0 b0 ty0 Hs.
      destruct (Pos.eq_dec id0 id) as [-> | Hne].
      - rewrite PTree.gss in Hs. inv Hs. exact Hfresh_b1.
      - rewrite PTree.gso in Hs by exact Hne. exact (Hpre id0 b0 ty0 Hs). }
    destruct (IHHalloc Hvb1 Hpre1) as (Hnone2 & Hvb2 & Hu2 & Hfr2).
    assert (Hu1 : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m m1).
    { eapply Mem.alloc_unchanged_on; exact H. }
    split; [| split; [| split]].
    + intros id0 Hnotin Hnone0. cbn in Hnotin.
      apply Hnone2; [intro Hin; apply Hnotin; right; exact Hin |].
      rewrite PTree.gso; [exact Hnone0 | intro Heq; apply Hnotin; left; symmetry; exact Heq].
    + exact Hvb2.
    + eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2].
    + exact Hfr2.
Qed.

Lemma alloc_variables_binds_in :
  forall ge e m vars e' m',
    alloc_variables ge e m vars e' m' ->
    forall id ty,
      In (id, ty) vars ->
      exists b ty', e' ! id = Some (b, ty').
Proof.
  intros ge e m vars e' m' Halloc.
  induction Halloc; intros id0 ty0 Hin.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inv Heq. clear - Halloc.
      assert (Hstay : forall g e0 m0 vs e1 m1', alloc_variables g e0 m0 vs e1 m1' ->
                        forall i, e0 ! i <> None -> e1 ! i <> None).
      { intros g e0 m0 vs e1 m1' Ha. induction Ha; intros i Hi; [exact Hi |].
        apply IHHa. destruct (Pos.eq_dec i id) as [-> | Hne].
        - rewrite PTree.gss. discriminate.
        - rewrite PTree.gso by exact Hne. exact Hi. }
      specialize (Hstay _ _ _ _ _ _ Halloc id0).
      rewrite PTree.gss in Hstay.
      destruct (e2 ! id0) as [[b' ty']|]; [exists b', ty'; reflexivity | exfalso; exact (Hstay ltac:(discriminate) eq_refl)].
    + exact (IHHalloc id0 ty0 Hin).
Qed.

Lemma alloc_variables_binds_in_name :
  forall ge e m vars e' m' id,
    alloc_variables ge e m vars e' m' ->
    In id (map fst vars) ->
    exists b ty, e' ! id = Some (b, ty).
Proof.
  intros ge e m vars e' m' id Halloc Hin.
  apply in_map_iff in Hin as [[i ty] [Heq Hmem]]. cbn in Heq. subst i.
  eapply alloc_variables_binds_in; eauto.
Qed.

Lemma free_list_unchanged_on_pred :
  forall (P : block -> Z -> Prop) l m m',
    Mem.free_list m l = Some m' ->
    (forall b lo hi, In (b, lo, hi) l -> forall o, lo <= o < hi -> ~ P b o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros P l. induction l as [|[[b lo] hi] rest IH]; intros m m' Hfl Hdisj.
  - cbn in Hfl. inv Hfl. apply Mem.unchanged_on_refl.
  - cbn in Hfl. destruct (Mem.free m b lo hi) as [m1|] eqn:Hf; [| discriminate Hfl].
    assert (Hu1 : Mem.unchanged_on P m m1).
    { eapply Mem.free_unchanged_on; [exact Hf |].
      intros o Ho Hp. exact (Hdisj b lo hi (or_introl eq_refl) o Ho Hp). }
    assert (Hu2 : Mem.unchanged_on P m1 m').
    { eapply IH; [exact Hfl |]. intros b' lo' hi' Hin. exact (Hdisj b' lo' hi' (or_intror Hin)). }
    eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2].
Qed.

Lemma blocks_of_env_fresh :
  forall ge m0 e b lo hi,
    (forall id0 b0 ty0, e ! id0 = Some (b0, ty0) -> ~ Mem.valid_block m0 b0) ->
    In (b, lo, hi) (blocks_of_env ge e) ->
    ~ Mem.valid_block m0 b.
Proof.
  intros ge m0 e b lo hi Hfresh Hin.
  unfold blocks_of_env in Hin.
  apply in_map_iff in Hin as [[i [b' ty]] [Heq Hmem]].
  unfold block_of_binding in Heq. inv Heq.
  apply PTree.elements_complete in Hmem.
  exact (Hfresh i b ty Hmem).
Qed.

Lemma function_entry2_fresh_frame :
  forall ge f vargs m0 e le m1,
    function_entry2 ge f vargs m0 e le m1 ->
    (forall id, ~ In id (map fst f.(fn_vars)) -> e ! id = None) /\
    (forall id, In id (map fst f.(fn_vars)) -> exists b ty, e ! id = Some (b, ty) /\ ~ Mem.valid_block m0 b) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m0 m1 /\
    (forall id b ty, e ! id = Some (b, ty) -> ~ Mem.valid_block m0 b).
Proof.
  intros ge f vargs m0 e le m1 Hfe.
  inv Hfe.
  assert (Hempty : forall id b ty, empty_env ! id = Some (b, ty) -> ~ Mem.valid_block m0 b).
  { intros id b ty He. unfold empty_env in He. rewrite PTree.gempty in He. discriminate He. }
  pose proof (alloc_variables_fresh_env ge m0 empty_env m0 f.(fn_vars) e m1 H2 ltac:(auto) Hempty)
    as (Hnone & _ & Hunch & Hfresh).
  split; [| split; [| split]].
  - intros id Hni. apply Hnone; [exact Hni | apply PTree.gempty].
  - intros id Hi.
    destruct (alloc_variables_binds_in_name ge empty_env m0 f.(fn_vars) e m1 id H2 Hi) as (b & ty & Hb).
    exists b, ty. split; [exact Hb | exact (Hfresh id b ty Hb)].
  - exact Hunch.
  - exact Hfresh.
Qed.

Lemma bind_parameter_temps_single_m :
  forall id ty v le le',
    bind_parameter_temps ((id, ty) :: nil) (v :: nil) le = Some le' ->
    le' ! id = Some v.
Proof.
  intros id ty v le le' H. cbn in H. inv H. apply PTree.gss.
Qed.

Lemma bind_parameter_temps_cons_m :
  forall id ty rest v vs le le',
    ~ In id (map fst rest) ->
    bind_parameter_temps ((id, ty) :: rest) (v :: vs) le = Some le' ->
    le' ! id = Some v.
Proof.
  intros id ty rest v vs le le' Hni H. cbn in H.
  assert (Hpres : forall ps al l l',
             bind_parameter_temps ps al l = Some l' ->
             ~ In id (map fst ps) ->
             l' ! id = l ! id).
  { induction ps as [|[p pt] ps' IH]; intros al l l' Hb Hn; cbn in Hb.
    - destruct al; inv Hb. reflexivity.
    - destruct al; [discriminate Hb |]. cbn in Hn.
      rewrite (IH al (PTree.set p v0 l) l' Hb ltac:(tauto)).
      apply PTree.gso. intro Heq; apply Hn; left; symmetry; exact Heq. }
  rewrite (Hpres rest vs (PTree.set id v le) le' H Hni).
  apply PTree.gss.
Qed.

(* Fast ident -> offset lookup backed by ms_offsets_exact. *)
Definition ms_field_offset_fast (fld : ident) : option Z :=
  if Pos.eqb fld mario_step._input then Some 2
  else if Pos.eqb fld mario_step._flags then Some 4
  else if Pos.eqb fld mario_step._action then Some 12
  else if Pos.eqb fld mario_step._terrainSoundAddend then Some 20
  else if Pos.eqb fld mario_step._faceAngle then Some 44
  else if Pos.eqb fld mario_step._angleVel then Some 50
  else if Pos.eqb fld mario_step._pos then Some 60
  else if Pos.eqb fld mario_step._vel then Some 72
  else if Pos.eqb fld mario_step._forwardVel then Some 84
  else if Pos.eqb fld mario_step._wall then Some 96
  else if Pos.eqb fld mario_step._floor then Some 104
  else if Pos.eqb fld mario_step._marioObj then Some 136
  else if Pos.eqb fld mario_step._marioBodyState then Some 152
  else if Pos.eqb fld mario_step._peakHeight then Some 188
  else if Pos.eqb fld mario_step._gettingBlownGravity then Some 196
  else None.

Lemma ms_field_offset_fast_sound :
  forall fld delta,
    ms_field_offset_fast fld = Some delta ->
    field_offset ms_ce fld mario_state_members = OK (delta, Full) /\ 0 <= delta.
Proof.
  intros fld delta H.
  destruct ms_offsets_exact as
    (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  unfold ms_field_offset_fast in H.
  repeat match goal with
  | H : (if Pos.eqb fld ?id then Some ?d else _) = Some delta |- _ =>
      destruct (Pos.eqb fld id) eqn:Heqb;
      [ apply Pos.eqb_eq in Heqb; subst fld; inv H; split; [assumption | lia] | clear Heqb ]
  end.
  discriminate H.
Qed.

(* Safe Sassign destinations: m->fld in W, m->arr[idx] in W, or local[idx] in locals. *)
Definition m_or_local_lhs_ok (W : list (Z * Z)) (locals : list ident) (a : expr) : bool :=
  match a with
  | Efield (Ederef (Etempvar p pty) sty) fld fty =>
      if Pos.eqb p mario_step._m
         && proj_sumbool (type_eq pty tyMSp)
         && proj_sumbool (type_eq sty tyMS)
      then match ms_field_offset_fast fld, access_mode fty with
           | Some delta, By_value ch => range_subset_b delta (size_chunk ch) W
           | _, _ => false
           end
      else false
  | Ederef
      (Ebinop Oadd
         (Efield (Ederef (Etempvar p pty) sty) fld (Tarray ety _ _))
         (Econst_int n ity)
         (Tpointer ety2 _))
      ety3 =>
      if Pos.eqb p mario_step._m
         && proj_sumbool (type_eq pty tyMSp)
         && proj_sumbool (type_eq sty tyMS)
         && proj_sumbool (type_eq ity tint)
         && proj_sumbool (type_eq ety ety2)
         && proj_sumbool (type_eq ety ety3)
      then match ms_field_offset_fast fld, access_mode ety with
           | Some delta, By_value ch =>
               let sz := size_chunk ch in
               let idx := Int.signed n in
               if (0 <=? idx) && (idx <? 16)
               then range_subset_b (delta + sz * idx) sz W
               else false
           | _, _ => false
           end
      else false
  | Ederef
      (Ebinop Oadd
         (Evar lid (Tarray ety _ _))
         (Econst_int n ity)
         (Tpointer ety2 _))
      ety3 =>
      existsb (Pos.eqb lid) locals
      && proj_sumbool (type_eq ity tint)
      && proj_sumbool (type_eq ety ety2)
      && proj_sumbool (type_eq ety ety3)
      && match access_mode ety with By_value _ => true | _ => false end
  | _ => false
  end.

Fixpoint stmt_ms_ok (W : list (Z * Z)) (locals : list ident) (cids : list ident)
    (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id mario_step._m)
  | Sassign lhs _ => m_or_local_lhs_ok W locals lhs
  | Scall optid (Evar fid (Tfunction _ _ _)) _ =>
      (match optid with Some id => negb (Pos.eqb id mario_step._m) | None => true end)
      && existsb (Pos.eqb fid) cids
  | Scall _ _ _ => false
  | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_ms_ok W locals cids s1 && stmt_ms_ok W locals cids s2
  | Slabel _ s1 => stmt_ms_ok W locals cids s1
  | Sswitch _ ls => ls_ms_ok W locals cids ls
  | Sgoto _ => false
  end
with ls_ms_ok (W : list (Z * Z)) (locals : list ident) (cids : list ident)
    (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_ms_ok W locals cids s && ls_ms_ok W locals cids rest
  end.

(* ---- eval_expr / eval_lvalue inversion & construction bricks ---- *)

Lemma eval_expr_Etempvar_inv :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v ->
    le ! id = Some v.
Proof. intros ge e le m id ty v H. inv H; [assumption | inv H0]. Qed.

Lemma eval_expr_Econst_int_inv :
  forall ge e le m n ty v,
    eval_expr ge e le m (Econst_int n ty) v ->
    v = Vint n.
Proof. intros ge e le m n ty v H. inv H; [reflexivity | inv H0]. Qed.

Lemma eval_lvalue_field_from_temp :
  forall ge e le m id mems ptr b0 fld fty delta loc ofs bf,
    cenv_has_struct ge id mems ->
    le ! ptr = Some (Vptr b0 Ptrofs.zero) ->
    field_offset ms_ce fld mems = OK (delta, Full) ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar ptr (tptr (Tstruct id noattr))) (Tstruct id noattr)) fld fty)
      loc ofs bf ->
    loc = b0 /\ Ptrofs.unsigned ofs = delta /\ bf = Full.
Proof.
  intros ge e le m id mems ptr b0 fld fty delta loc ofs bf Hcs Hle Hfo Hrng Hlv.
  destruct Hcs as [co [Hco [Hmems Hfo_agree]]].
  inv Hlv; [| cbn [typeof] in *; discriminate].
  match goal with Hb : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hb end.
  match goal with Hlv0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_expr_Etempvar_inv in Ht; rewrite Hle in Ht; inv Ht end.
  match goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0 end;
    try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; inv H end.
  match goal with Hc : (genv_cenv ge) ! _ = Some ?co' |- _ =>
    assert (co' = co) by congruence; subst co' end.
  try rewrite Hmems in *.
  rewrite (Hfo_agree fld delta Hfo) in *.
  match goal with H1 : OK _ = OK _ |- _ => inv H1 end.
  rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by exact Hrng.
  auto.
Qed.

Lemma eval_lvalue_marray_exact :
  forall ge e le m bm fld ety n a1 a2 idx delta ch loc ofs bf,
    cenv_has_struct ge mario_step._MarioState mario_state_members ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset ms_ce fld mario_state_members = OK (delta, Full) ->
    access_mode ety = By_value ch ->
    0 <= delta -> 0 <= idx < 16 ->
    delta + size_chunk ch * idx <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) fld (Tarray ety n a1))
            (Econst_int (Int.repr idx) tint) (Tpointer ety a2))
         ety) loc ofs bf ->
    loc = bm /\ Ptrofs.unsigned ofs = delta + size_chunk ch * idx /\ bf = Full.
Proof.
  intros ge e le m bm fld ety n a1 a2 idx delta ch loc ofs bf Hcs Hlem Hfo Ham Hd Hidx Hmax Hlv.
  inv Hlv.
  match goal with
  | He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He1 end.
  assert (Hdelta_max : 0 <= delta <= Ptrofs.max_unsigned) by (pose proof (size_chunk_pos ch); nia).
  match goal with
  | Hlvf : eval_lvalue _ _ _ _ (Efield _ _ _) ?lb ?ob ?bfb |- _ =>
      pose proof (eval_lvalue_field_from_temp ge e le m mario_step._MarioState mario_state_members
                    mario_step._m bm fld (Tarray ety n a1) delta lb ob bfb Hcs Hlem Hfo Hdelta_max Hlvf)
        as (Hlb & Hob & Hbfb);
      rewrite Hlb, Hbfb in *;
      replace ob with (Ptrofs.repr delta) in *
        by (rewrite <- (Ptrofs.repr_unsigned ob), Hob; reflexivity);
      clear Hlb Hob Hbfb
  end.
  match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hdf; try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end)
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply eval_expr_Econst_int_inv in He2; subst end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hs;
    cbn [typeof classify_add] in Hs;
    unfold sem_add_ptr_int in Hs;
    cbn [Archi.ptr64] in Hs;
    inv Hs
  end.
  assert (Hsz : sizeof (genv_cenv ge) ety = size_chunk ch).
  { destruct ety; try destruct i; try destruct s; try destruct f; cbn in Ham; inv Ham; reflexivity. }
  rewrite Hsz.
  replace (Ptrofs.of_ints (Int.repr idx)) with (Ptrofs.repr idx).
  2:{ unfold Ptrofs.of_ints. f_equal. rewrite Int.signed_repr; [reflexivity |].
      destruct int_bounds_exact as [Hmin Hmax_i]. rewrite Hmin, Hmax_i. lia. }
  unfold Ptrofs.add, Ptrofs.mul.
  assert (Hch_le : 0 < size_chunk ch <= 8) by (destruct ch; cbn; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch)) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr delta) by (rewrite ptrofs_max_unsigned_exact in *; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch * idx)) by (rewrite ptrofs_max_unsigned_exact in *; nia).
  rewrite Ptrofs.unsigned_repr by (rewrite ptrofs_max_unsigned_exact in *; nia).
  auto.
Qed.

Lemma assign_loc_scalar_unchanged_on :
  forall ge ty m b ofs v m' P ch,
    access_mode ty = By_value ch ->
    assign_loc ge ty m b ofs Full v m' ->
    (forall o, Ptrofs.unsigned ofs <= o < Ptrofs.unsigned ofs + size_chunk ch -> ~ P b o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge ty m b ofs v m' P ch Ham Hal Hdisj.
  inv Hal; try (rewrite Ham in *; discriminate).
  rewrite Ham in *. inv H.
  eapply Mem.store_unchanged_on; [exact H0 |].
  intros i Hi Hp. exact (Hdisj i Hi Hp).
Qed.

Lemma m_or_local_lhs_assign_unchanged_on :
  forall ge e le m0 m bm lhs rhs t le' m' out W locals,
    cenv_has_mario_step ge ->
    ranges_bounded W = true ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    (forall id, In id locals ->
       exists b ty, e ! id = Some (b, ty) /\ ~ Mem.valid_block m0 b) ->
    m_or_local_lhs_ok W locals lhs = true ->
    exec_stmt function_entry2 ge e le m (Sassign lhs rhs) t le' m' out ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m m' /\ le' = le.
Proof.
  intros ge e le m0 m bm lhs rhs t le' m' out W locals Hce Hrb Hlem Hloc Hok Hexec.
  destruct Hce as (Hms & _).
  inv Hexec. split; [| reflexivity].
  unfold m_or_local_lhs_ok in Hok.
  destruct lhs; try discriminate Hok.
  - destruct lhs; try discriminate Hok.
    destruct b; try discriminate Hok.
    destruct lhs1; try discriminate Hok.
    + (* local[idx] *)
      destruct t1; try discriminate Hok;
      destruct lhs2; try discriminate Hok;
      destruct t0; try discriminate Hok.
      repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
      | H : proj_sumbool _ = true |- _ => apply proj_sumbool_true in H; subst
      end.
      match goal with H : existsb _ _ = true |- _ =>
        apply existsb_exists in H as [id [Hin Heq]]; apply Pos.eqb_eq in Heq; subst id
      end.
      match goal with H : (match access_mode ?ety with _ => _ end) = true |- _ =>
        destruct (access_mode ety) as [ch| | |] eqn:Ham; [| discriminate H | discriminate H | discriminate H]
      end.
      destruct (Hloc i Hin) as (bl & tyl & Heb & Hfresh).
      match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
      match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
      inv Hlv0.
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
      end.
      match goal with He1 : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He1 end.
      match goal with Hlv1 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv1; [| congruence] end.
      match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hdf; try (match goal with H : access_mode _ = _ |- _ => cbn [typeof access_mode] in H; discriminate H end)
      end.
      rewrite Heb in *. match goal with H : Some _ = Some _ |- _ => inv H end.
      match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        apply eval_expr_Econst_int_inv in He2; subst end.
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        unfold sem_binary_operation, sem_add in Hs; cbn [typeof classify_add] in Hs;
        unfold sem_add_ptr_int in Hs; cbn [Archi.ptr64] in Hs; inv Hs
      end.
      cbn [typeof] in Hal0.
      eapply assign_loc_scalar_unchanged_on; [exact Ham | exact Hal0 |].
      intros o _ [Hvb _]. exact (Hfresh Hvb).
    + (* m->arr[idx] *)
      repeat match goal with
      | H : (match ?x with Econst_int _ _ => _ | _ => _ end) = true |- _ => destruct x; try discriminate H
      | H : (match ?x with Tvoid => _ | _ => _ end) = true |- _ => destruct x; try discriminate H
      end.
      repeat match goal with
      | H : (if ?c then _ else _) = true |- _ => destruct c eqn:?; [| discriminate H]
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
      | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
      | H : proj_sumbool _ = true |- _ => apply proj_sumbool_true in H; subst
      end.
      match goal with
      | H : (match ms_field_offset_fast ?fld with _ => _ end) = true |- _ =>
          destruct (ms_field_offset_fast fld) as [delta|] eqn:Hfast; [| discriminate H]
      end.
      match goal with
      | H : (match access_mode ?ety with _ => _ end) = true |- _ =>
          destruct (access_mode ety) as [ch| | |] eqn:Ham; [| discriminate H | discriminate H | discriminate H]
      end.
      match goal with
      | H : (if ?c then _ else _) = true |- _ =>
          destruct c eqn:Hidx; [| discriminate H];
          apply andb_prop in Hidx as [Hi0 Hi16]; apply Z.leb_le in Hi0; apply Z.ltb_lt in Hi16
      end.
      destruct (ms_field_offset_fast_sound _ delta Hfast) as [Hfo Hd_nn].
      pose proof (range_subset_bounded _ _ W Hrb Hok (ltac:(pose proof (size_chunk_pos ch); lia))) as Hbd.
      assert (Hptmax : 1024 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
      match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
      match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
      match type of Hlv0 with
      | context [Econst_int ?idx0 _] =>
          replace idx0 with (Int.repr (Int.signed idx0)) in Hlv0 by (apply Int.repr_signed);
          pose proof (eval_lvalue_marray_exact ge e le' m bm _ _ _ _ _ (Int.signed idx0) delta ch _ _ _
                        Hms Hlem Hfo Ham Hd_nn (conj Hi0 Hi16)
                        (ltac:(pose proof (size_chunk_pos ch); lia)) Hlv0)
            as (Hloc0 & Hofs & Hbf)
      end.
      rewrite Hloc0, Hbf in Hal0. cbn [typeof] in Hal0.
      eapply assign_loc_scalar_unchanged_on; [exact Ham | exact Hal0 |].
      intros o Ho [_ [Hne | Hnot]]; [exact (Hne eq_refl) |].
      apply Hnot. rewrite Hofs in Ho. eapply range_subset_b_sound; [exact Hok | exact Ho].
  - (* m->fld *)
    repeat match goal with
    | H : (match ?x with Econst_int _ _ => _ | _ => _ end) = true |- _ => destruct x; try discriminate H
    | H : (match ?x with Tvoid => _ | _ => _ end) = true |- _ => destruct x; try discriminate H
    end.
    repeat match goal with
    | H : (if ?c then _ else _) = true |- _ => destruct c eqn:?; [| discriminate H]
    | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
    | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
    | H : proj_sumbool _ = true |- _ => apply proj_sumbool_true in H; subst
    end.
    match goal with
    | H : (match ms_field_offset_fast ?fld with _ => _ end) = true |- _ =>
        destruct (ms_field_offset_fast fld) as [delta|] eqn:Hfast; [| discriminate H]
    end.
    match goal with
    | H : (match access_mode ?fty with _ => _ end) = true |- _ =>
        destruct (access_mode fty) as [ch| | |] eqn:Ham; [| discriminate H | discriminate H | discriminate H]
    end.
    destruct (ms_field_offset_fast_sound _ delta Hfast) as [Hfo _].
    pose proof (range_subset_bounded _ _ W Hrb Hok (ltac:(pose proof (size_chunk_pos ch); lia))) as Hbd.
    assert (Hptmax : 1024 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
    match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
    pose proof (eval_lvalue_field_from_temp ge e le' m mario_step._MarioState mario_state_members
                  mario_step._m bm _ _ delta _ _ _ Hms Hlem Hfo
                  (ltac:(pose proof (size_chunk_pos ch); lia)) Hlv0)
      as (Hloc0 & Hofs & Hbf).
    rewrite Hloc0, Hbf in Hal0. cbn [typeof] in Hal0.
    eapply assign_loc_scalar_unchanged_on; [exact Ham | exact Hal0 |].
    intros o Ho [_ [Hne | Hnot]]; [exact (Hne eq_refl) |].
    apply Hnot. rewrite Hofs in Ho. eapply range_subset_b_sound; [exact Hok | exact Ho].
Qed.

Definition callees_preserve (ge : Clight.genv) (P : block -> Z -> Prop) (cids : list ident) : Prop :=
  forall fid b fd m0 vargs t m1 vres,
    existsb (Pos.eqb fid) cids = true ->
    Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m0 fd vargs t m1 vres ->
    Mem.unchanged_on P m0 m1.

Lemma ls_ms_ok_select_switch :
  forall W locals cids n ls,
    ls_ms_ok W locals cids ls = true ->
    stmt_ms_ok W locals cids (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros W locals cids n ls H.
  assert (Hseq : forall sl, ls_ms_ok W locals cids sl = true ->
                            stmt_ms_ok W locals cids (seq_of_labeled_statement sl) = true).
  { induction sl; intros Hsl; cbn in *; [reflexivity |].
    apply andb_prop in Hsl as [Hs Hrest]. rewrite Hs, (IHsl Hrest). reflexivity. }
  apply Hseq. unfold select_switch.
  assert (Hcase : forall sl sl', ls_ms_ok W locals cids sl = true ->
                                 select_switch_case n sl = Some sl' ->
                                 ls_ms_ok W locals cids sl' = true).
  { induction sl; intros sl' Hsl Hsc; [cbn in Hsc; discriminate Hsc |].
    cbn in Hsl. apply andb_prop in Hsl as [Hs Hrest].
    cbn [select_switch_case] in Hsc.
    destruct o; [destruct (zeq z n); [inv Hsc; cbn; rewrite Hs, Hrest; reflexivity | exact (IHsl _ Hrest Hsc)]
                | exact (IHsl _ Hrest Hsc)]. }
  assert (Hdef : forall sl, ls_ms_ok W locals cids sl = true ->
                            ls_ms_ok W locals cids (select_switch_default sl) = true).
  { induction sl; intros Hsl; [exact Hsl |].
    cbn in Hsl. apply andb_prop in Hsl as [Hs Hrest].
    cbn [select_switch_default].
    destruct o; [exact (IHsl Hrest) | cbn; rewrite Hs, Hrest; reflexivity]. }
  destruct (select_switch_case n ls) as [sl'|] eqn:Ec.
  - exact (Hcase ls sl' H Ec).
  - exact (Hdef ls H).
Qed.

Theorem exec_stmt_ms_footprint :
  forall ge m0 bm W locals cids,
    cenv_has_mario_step ge ->
    ranges_bounded W = true ->
    callees_preserve ge (outside_m_ranges_valid m0 bm W) cids ->
    forall e le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      (forall id, In id locals ->
         exists b ty, e ! id = Some (b, ty) /\ ~ Mem.valid_block m0 b) ->
      (forall id, existsb (Pos.eqb id) cids = true -> e ! id = None) ->
      le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
      stmt_ms_ok W locals cids s = true ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m m' /\
      le' ! mario_step._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros ge m0 bm W locals cids Hce Hrb Hcal e le m s t le' m' out Hexec.
  induction Hexec; intros Hloc Hcnon Hlem Hok; cbn [stmt_ms_ok] in Hok;
    try discriminate Hok;
    try (split; [apply Mem.unchanged_on_refl | exact Hlem]).
  - (* Sassign *)
    assert (Hex : exec_stmt function_entry2 ge e le m (Sassign a1 a2) E0 le m' Out_normal)
      by (eapply exec_Sassign; eauto).
    pose proof (m_or_local_lhs_assign_unchanged_on ge e le m0 m bm a1 a2 E0 le m' Out_normal
                  W locals Hce Hrb Hlem Hloc Hok Hex) as [Hu _].
    split; [exact Hu | exact Hlem].
  - (* Sset *)
    apply negb_true_iff in Hok. apply Pos.eqb_neq in Hok.
    split; [apply Mem.unchanged_on_refl | rewrite PTree.gso; auto].
  - (* Scall *)
    destruct a; try discriminate Hok.
    destruct t0; try discriminate Hok.
    apply andb_prop in Hok as [Hopt Hmem].
    assert (Hvf : exists b, Genv.find_symbol ge i = Some b /\ vf = Vptr b Ptrofs.zero).
    { match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv end.
      - rewrite (Hcnon i Hmem) in *. congruence.
      - match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
        try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
        match goal with Hsym : Genv.find_symbol _ i = Some ?loc |- _ =>
          exists loc; split; [exact Hsym | reflexivity]
        end. }
    destruct Hvf as (b & Hsym & Hvf_eq). subst vf.
    assert (Hu : Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m m') by (eapply Hcal; eauto).
    split; [exact Hu |].
    destruct optid as [id|]; cbn [set_opttemp]; [| exact Hlem].
    apply negb_true_iff in Hopt. apply Pos.eqb_neq in Hopt.
    rewrite PTree.gso; auto.
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hloc Hcnon Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 Hloc Hcnon Hm1 H2) as [Hu2 Hm2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hm2].
  - apply andb_prop in Hok as [H1 _]. exact (IHHexec Hloc Hcnon Hlem H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct b; [exact (IHHexec Hloc Hcnon Hlem H1) | exact (IHHexec Hloc Hcnon Hlem H2)].
  - apply andb_prop in Hok as [H1 _]. exact (IHHexec Hloc Hcnon Hlem H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hloc Hcnon Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 Hloc Hcnon Hm1 H2) as [Hu2 Hm2].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hm2].
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hloc Hcnon Hlem H1) as [Hu1 Hm1].
    destruct (IHHexec2 Hloc Hcnon Hm1 H2) as [Hu2 Hm2].
    assert (Hloop : stmt_ms_ok W locals cids (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    destruct (IHHexec3 Hloc Hcnon Hm2 Hloop) as [Hu3 Hm3].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | exact Hm3].
  - exact (IHHexec Hloc Hcnon Hlem (ls_ms_ok_select_switch W locals cids n sl Hok)).
Qed.

Theorem eval_funcall_ms_footprint :
  forall ge f m0 bm vargs t m1 vres W cids,
    cenv_has_mario_step ge ->
    ranges_bounded W = true ->
    callees_preserve ge (outside_m_ranges_valid m0 bm W) cids ->
    (forall id, existsb (Pos.eqb id) cids = true -> ~ In id (map fst f.(fn_vars))) ->
    (forall le0 le1,
       bind_parameter_temps f.(fn_params) vargs le0 = Some le1 ->
       le1 ! mario_step._m = Some (Vptr bm Ptrofs.zero)) ->
    stmt_ms_ok W (map fst f.(fn_vars)) cids f.(fn_body) = true ->
    eval_funcall function_entry2 ge m0 (Internal f) vargs t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m0 m1.
Proof.
  intros ge f m0 bm vargs t m1 vres W cids Hce Hrb Hcal Hdisj Hparam Hbody Hcall.
  inv Hcall.
  pose proof (function_entry2_fresh_frame ge f vargs m0 e le1 m2 H0)
    as (Hnone & Hloc & Hu_alloc & Hfresh).
  assert (Hlem : le1 ! mario_step._m = Some (Vptr bm Ptrofs.zero)).
  { inv H0. match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => exact (Hparam _ _ Hb) end. }
  assert (Hcnon : forall id, existsb (Pos.eqb id) cids = true -> e ! id = None).
  { intros id Hid. exact (Hnone id (Hdisj id Hid)). }
  destruct (exec_stmt_ms_footprint ge m0 bm W (map fst f.(fn_vars)) cids
              Hce Hrb Hcal e le1 m2 f.(fn_body) t le2 m3 out H1 Hloc Hcnon Hlem Hbody)
    as [Hu_body _].
  assert (Hu_alloc' : Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m0 m2).
  { eapply unchanged_on_mono; [| exact Hu_alloc]. intros b _ [Hvb _]. exact Hvb. }
  assert (Hu_free : Mem.unchanged_on (outside_m_ranges_valid m0 bm W) m3 m1).
  { eapply free_list_unchanged_on_pred; [exact H4 |].
    intros b lo hi Hin o _ [Hvb _].
    exact (blocks_of_env_fresh ge m0 e b lo hi Hfresh Hin Hvb). }
  eapply Mem.unchanged_on_trans; [exact Hu_alloc' |].
  eapply Mem.unchanged_on_trans; [exact Hu_body | exact Hu_free].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact Field Read / Write Bricks on MarioState                        *)
(* ----------------------------------------------------------------------- *)

Lemma eval_expr_mfield_load :
  forall ge e le m bm fld fty delta ch v,
    cenv_has_struct ge mario_step._MarioState mario_state_members ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset ms_ce fld mario_state_members = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) fld fty) v ->
    Mem.load ch m bm delta = Some v.
Proof.
  intros ge e le m bm fld fty delta ch v Hcs Hlem Hfo Ham Hrng He.
  inv He.
  pose proof (eval_lvalue_field_from_temp ge e le m mario_step._MarioState mario_state_members
                mario_step._m bm fld fty delta _ _ _ Hcs Hlem Hfo Hrng H) as (Hloc & Hofs & Hbf).
  subst loc bf.
  cbn [typeof] in H0.
  inv H0; [rewrite Ham in H1; inv H1 | rewrite Ham in H1; discriminate | rewrite Ham in H1; discriminate].
  try (cbn [Mem.loadv] in H2; rewrite Hofs in H2); exact H2.
Qed.

Lemma eval_expr_marray_load :
  forall ge e le m bm fld ety n a1 a2 idx delta ch v,
    cenv_has_struct ge mario_step._MarioState mario_state_members ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset ms_ce fld mario_state_members = OK (delta, Full) ->
    access_mode ety = By_value ch ->
    0 <= delta -> 0 <= idx < 16 ->
    delta + size_chunk ch * idx <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) fld (Tarray ety n a1))
            (Econst_int (Int.repr idx) tint) (Tpointer ety a2))
         ety) v ->
    Mem.load ch m bm (delta + size_chunk ch * idx) = Some v.
Proof.
  intros ge e le m bm fld ety n a1 a2 idx delta ch v Hcs Hlem Hfo Ham Hd Hidx Hmax He.
  inv He.
  pose proof (eval_lvalue_marray_exact ge e le m bm fld ety n a1 a2 idx delta ch _ _ _
                Hcs Hlem Hfo Ham Hd Hidx Hmax H) as (Hloc & Hofs & Hbf).
  subst loc bf.
  cbn [typeof] in H0.
  inv H0; [rewrite Ham in H1; inv H1 | rewrite Ham in H1; discriminate | rewrite Ham in H1; discriminate].
  try (cbn [Mem.loadv] in H2; rewrite Hofs in H2); exact H2.
Qed.

(* Shorthand for loading scalar fields of MarioState. *)
Lemma eval_expr_action_load :
  forall ge e le m bm v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._action tuint) v ->
    Mem.load Mint32 m bm 12 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_exact as (_ & _ & Hact & _).
  eapply eval_expr_mfield_load; eauto; [reflexivity | rewrite ptrofs_max_unsigned_exact; lia].
Qed.

Lemma eval_expr_flags_load :
  forall ge e le m bm v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._flags tuint) v ->
    Mem.load Mint32 m bm 4 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_exact as (_ & Hfl & _).
  eapply eval_expr_mfield_load; eauto; [reflexivity | rewrite ptrofs_max_unsigned_exact; lia].
Qed.

Lemma eval_expr_input_load :
  forall ge e le m bm v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._input tushort) v ->
    Mem.load Mint16unsigned m bm 2 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_exact as (Hin & _).
  eapply eval_expr_mfield_load; eauto; [reflexivity | rewrite ptrofs_max_unsigned_exact; lia].
Qed.

Lemma eval_expr_vel_load :
  forall ge e le m bm idx v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= idx < 3 ->
    eval_expr ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
            (Econst_int (Int.repr idx) tint) (tptr tfloat))
         tfloat) v ->
    Mem.load Mfloat32 m bm (72 + 4 * idx) = Some v.
Proof.
  intros ge e le m bm idx v [Hms _] Hlem Hidx He.
  destruct ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & Hvel & _).
  change (72 + 4 * idx) with (72 + size_chunk Mfloat32 * idx).
  eapply eval_expr_marray_load; eauto; [reflexivity | lia | lia | rewrite ptrofs_max_unsigned_exact; cbn [size_chunk]; lia].
Qed.

Lemma eval_expr_vel1_load :
  forall ge e le m bm v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
            (Econst_int (Int.repr 1) tint) (tptr tfloat))
         tfloat) v ->
    Mem.load Mfloat32 m bm 76 = Some v.
Proof.
  intros ge e le m bm v Hce Hlem He.
  exact (eval_expr_vel_load ge e le m bm 1 v Hce Hlem ltac:(lia) He).
Qed.

Lemma eval_expr_pos_load :
  forall ge e le m bm idx v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= idx < 3 ->
    eval_expr ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._pos (tarray tfloat 3))
            (Econst_int (Int.repr idx) tint) (tptr tfloat))
         tfloat) v ->
    Mem.load Mfloat32 m bm (60 + 4 * idx) = Some v.
Proof.
  intros ge e le m bm idx v [Hms _] Hlem Hidx He.
  destruct ms_offsets_exact as (_ & _ & _ & _ & _ & _ & Hpos & _).
  change (60 + 4 * idx) with (60 + size_chunk Mfloat32 * idx).
  eapply eval_expr_marray_load; eauto; [reflexivity | lia | lia | rewrite ptrofs_max_unsigned_exact; cbn [size_chunk]; lia].
Qed.

Lemma eval_expr_floor_load :
  forall ge e le m bm v,
    cenv_has_mario_step ge -> le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._floor tySurfp) v ->
    Mem.load Mptr m bm 104 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfl & _).
  eapply eval_expr_mfield_load; eauto; [reflexivity | rewrite ptrofs_max_unsigned_exact; lia].
Qed.

(* Load surface normal.y from any tempvar holding Vptr bfl Ptrofs.zero *)
Lemma eval_expr_surf_ny_load :
  forall ge e le m tid bfl v,
    cenv_has_mario_step ge ->
    le ! tid = Some (Vptr bfl Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield
         (Efield (Ederef (Etempvar tid tySurfp) tySurf) mario_step._normal tyNorm)
         mario_step._y tfloat) v ->
    Mem.load Mfloat32 m bfl 32 = Some v.
Proof.
  intros ge e le m tid bfl v (_ & _ & Hsurf & Hnorm & _) Hle He.
  destruct mbs_surf_obj_offsets_exact as (_ & _ & Hn_off & Hy_off & _).
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate]
  end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ =>
    cbn [typeof] in Ht; unfold tyNorm in Ht; inv Ht
  end.
  match goal with He_in : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv He_in
  end.
  match goal with
  | Hl_in : eval_lvalue _ _ _ _ (Efield (Ederef _ _) _ _) _ _ _,
    Hd_in : deref_loc (typeof (Efield (Ederef _ _) _ _)) _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd_in;
      pose proof (eval_lvalue_field_from_temp ge e le m mario_step._Surface surface_members
                    tid bfl mario_step._normal tyNorm 28 _ _ _
                    Hsurf Hle Hn_off ltac:(rewrite ptrofs_max_unsigned_exact; lia) Hl_in)
        as (Hlb & Hob & Hbfb);
      subst;
      inv Hd_in;
      [ match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate end
      | match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate end
      | idtac ]
  end.
  destruct Hnorm as [coN [HcoN [HmemsN Hfo_agree]]].
  match goal with Hc : (genv_cenv ge) ! _ = Some ?co' |- _ =>
    tryif constr_eq Hc HcoN then fail else (rewrite HcoN in Hc; inv Hc)
  end.
  match goal with Hfo : field_offset _ mario_step._y (co_members _) = OK _ |- _ =>
    rewrite HmemsN in Hfo;
    rewrite (Hfo_agree mario_step._y 4 Hy_off) in Hfo;
    inv Hfo end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd;
    inv Hd;
    [ idtac
    | match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate end
    | match goal with Hx : access_mode _ = _ |- _ => cbn [access_mode] in Hx; discriminate end ]
  end.
  match goal with Ham : access_mode tfloat = By_value _ |- _ =>
    cbn [access_mode] in Ham; inv Ham
  end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld;
    replace (Ptrofs.unsigned (Ptrofs.add _ (Ptrofs.repr 4))) with 32 in Hld;
    [exact Hld |]
  end.
  unfold Ptrofs.add.
  rewrite Hob.
  rewrite (Ptrofs.unsigned_repr 4) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite Ptrofs.unsigned_repr by (rewrite ptrofs_max_unsigned_exact; lia).
  reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Pure & 0xA Proofs: should_strengthen_gravity_for_jump_ascent         *)
(* ----------------------------------------------------------------------- *)

Lemma stmt_ms_ok_strengthen_pure :
  stmt_ms_ok nil nil nil mario_step.f_should_strengthen_gravity_for_jump_ascent.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma m_or_local_lhs_ok_nil : forall a, m_or_local_lhs_ok nil nil a = false.
Proof.
  intros a. unfold m_or_local_lhs_ok, range_subset_b.
  repeat match goal with
  | |- (match ?x with _ => _ end) = false => destruct x; try reflexivity
  | |- (if ?b then _ else _) = false => destruct b; try reflexivity
  end.
Qed.

Ltac inv_funcall_no_vars Hcall :=
  inv Hcall;
  match goal with
  | Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
      inv Hfe;
      match goal with
      | Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars] in Ha; inv Ha
      end;
      match goal with
      | Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params fn_temps create_undef_temps bind_parameter_temps] in Hb; inv Hb
      end
  end;
  match goal with
  | Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn in Hfr; inv Hfr
  end;
  match goal with
  | Ho : outcome_result_value _ (fn_return _) _ _ |- _ =>
      cbn [fn_return mario_step.f_should_strengthen_gravity_for_jump_ascent mario_step.f_apply_gravity] in Ho
  end.

Theorem eval_funcall_should_strengthen_gravity_pure :
  forall ge m0 bm vargs t m1 vres,
    cenv_has_mario_step ge ->
    vargs = (Vptr bm Ptrofs.zero :: nil) ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) vargs t m1 vres ->
    m1 = m0.
Proof.
  intros ge m0 bm vargs t m1 vres Hce -> Hcall.
  assert (Hpure : forall e le m s t0 le' m' out,
             exec_stmt function_entry2 ge e le m s t0 le' m' out ->
             stmt_ms_ok nil nil nil s = true ->
             m' = m).
  { intros e le m s t0 le' m' out Hex. induction Hex; intros Hok; cbn in Hok;
      try discriminate Hok; try reflexivity.
    - rewrite m_or_local_lhs_ok_nil in Hok. discriminate Hok.
    - destruct a; try discriminate Hok;
        match goal with H : match ?ty with Tfunction _ _ _ => _ | _ => _ end = true |- _ =>
          destruct ty; try discriminate H; rewrite andb_false_r in H; discriminate H end.
    - apply andb_prop in Hok as [H1 H2]. rewrite (IHHex2 H2), (IHHex1 H1). reflexivity.
    - apply andb_prop in Hok as [H1 _]. exact (IHHex H1).
    - apply andb_prop in Hok as [H1 H2]. destruct b; [exact (IHHex H1) | exact (IHHex H2)].
    - apply andb_prop in Hok as [H1 _]. exact (IHHex H1).
    - apply andb_prop in Hok as [H1 H2]. rewrite (IHHex2 H2), (IHHex1 H1). reflexivity.
    - apply andb_prop in Hok as [H1 H2].
      rewrite (IHHex3 ltac:(cbn; rewrite H1, H2; reflexivity)), (IHHex2 H2), (IHHex1 H1).
      reflexivity.
    - exact (IHHex (ls_ms_ok_select_switch nil nil nil n sl Hok)). }
  inv_funcall_no_vars Hcall.
  match goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    exact (Hpure _ _ _ _ _ _ _ _ Hex stmt_ms_ok_strengthen_pure)
  end.
Qed.

Ltac pos_neq := intro; cbv; discriminate.

Ltac lookup_m :=
  cbn [set_opttemp];
  repeat (first [apply PTree.gss | rewrite PTree.gso by pos_neq]).

Lemma bool_val_of_bool : forall b m, bool_val (Val.of_bool b) tint m = Some b.
Proof. intros [] m; reflexivity. Qed.

Lemma bool_val_int : forall x sz sg a m,
  bool_val (Vint x) (Tint sz sg a) m = Some (negb (Int.eq x Int.zero)).
Proof. intros x [] sg a m; reflexivity. Qed.

Lemma sem_notbool_int : forall x sz sg a m,
  sem_unary_operation Onotbool (Vint x) (Tint sz sg a) m = Some (Val.of_bool (Int.eq x Int.zero)).
Proof. intros x [] sg a m; unfold sem_unary_operation, sem_notbool, bool_val; cbn; rewrite negb_involutive; reflexivity. Qed.

Lemma sem_cast_tbool_of_bool : forall b m,
  sem_cast (Val.of_bool b) tint tbool m = Some (Val.of_bool b).
Proof. intros [] m; reflexivity. Qed.

Lemma sem_cast_tbool_int : forall x sz sg a m,
  sem_cast (Vint x) (Tint sz sg a) tbool m = Some (Val.of_bool (negb (Int.eq x Int.zero))).
Proof. intros x [] sg a m; unfold sem_cast; cbn; destruct (Int.eq x Int.zero); reflexivity. Qed.

Lemma sem_and_int : forall ce x y sg1 sg2 a1 a2 m,
  sem_binary_operation ce Oand (Vint x) (Tint I32 sg1 a1) (Vint y) (Tint I32 sg2 a2) m = Some (Vint (Int.and x y)).
Proof. intros ce x y [] [] a1 a2 m; reflexivity. Qed.

Lemma sem_and_ushort_int : forall ce x y m,
  sem_binary_operation ce Oand (Vint x) tushort (Vint y) tint m = Some (Vint (Int.and x y)).
Proof. reflexivity. Qed.

Lemma sem_or_int : forall ce x y sg1 sg2 a1 a2 m,
  sem_binary_operation ce Oor (Vint x) (Tint I32 sg1 a1) (Vint y) (Tint I32 sg2 a2) m = Some (Vint (Int.or x y)).
Proof. intros ce x y [] [] a1 a2 m; reflexivity. Qed.

Lemma sem_shl_int : forall ce x y m,
  Int.ltu y Int.iwordsize = true ->
  sem_binary_operation ce Oshl (Vint x) tint (Vint y) tint m = Some (Vint (Int.shl x y)).
Proof. intros ce x y m H. unfold sem_binary_operation, sem_shl, sem_shift. cbn. rewrite H. reflexivity. Qed.

Lemma sem_eq_int : forall ce x y sg1 sg2 a1 a2 m,
  sem_binary_operation ce Oeq (Vint x) (Tint I32 sg1 a1) (Vint y) (Tint I32 sg2 a2) m = Some (Val.of_bool (Int.eq x y)).
Proof. intros ce x y [] [] a1 a2 m; reflexivity. Qed.

Lemma sem_ne_int : forall ce x y sg1 sg2 a1 a2 m,
  sem_binary_operation ce One (Vint x) (Tint I32 sg1 a1) (Vint y) (Tint I32 sg2 a2) m = Some (Val.of_bool (negb (Int.eq x y))).
Proof. intros ce x y [] [] a1 a2 m; reflexivity. Qed.

Lemma sem_gt_single : forall ce x y m,
  sem_binary_operation ce Ogt (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Val.of_bool (Float32.cmp Cgt x y)).
Proof. reflexivity. Qed.

Lemma sem_lt_single : forall ce x y m,
  sem_binary_operation ce Olt (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Val.of_bool (Float32.cmp Clt x y)).
Proof. reflexivity. Qed.

Lemma sem_sub_single : forall ce x y m,
  sem_binary_operation ce Osub (Vsingle x) tfloat (Vsingle y) tfloat m = Some (Vsingle (Float32.sub x y)).
Proof. reflexivity. Qed.

Lemma sem_neg_single : forall x m,
  sem_unary_operation Oneg (Vsingle x) tfloat m = Some (Vsingle (Float32.neg x)).
Proof. reflexivity. Qed.

Ltac step_eval :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_inv in H; cbn [set_opttemp] in H;
      repeat (first [rewrite PTree.gss in H | rewrite PTree.gso in H by pos_neq]);
      inv H
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply eval_expr_Econst_int_inv in H; subst
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
      inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ =>
      inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  | H : sem_unary_operation _ _ (typeof _) _ = Some _ |- _ => cbn [typeof] in H
  | H : sem_binary_operation _ _ _ (typeof _) _ _ _ = Some _ |- _ => cbn [typeof] in H
  | H : sem_binary_operation _ _ _ _ _ (typeof _) _ = Some _ |- _ => cbn [typeof] in H
  | H : sem_cast _ (typeof _) _ _ = Some _ |- _ => cbn [typeof] in H
  | H : sem_cast _ _ (typeof _) _ = Some _ |- _ => cbn [typeof] in H
  | H : bool_val _ (typeof _) _ = Some _ |- _ => cbn [typeof] in H
  | H : sem_unary_operation Onotbool (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite sem_notbool_int in H; inv H
  | H : sem_unary_operation Oneg (Vsingle _) _ _ = Some _ |- _ =>
      rewrite sem_neg_single in H; inv H
  | H : sem_cast (Val.of_bool _) _ tbool _ = Some _ |- _ =>
      unfold tuint, tint, tushort in H; rewrite sem_cast_tbool_of_bool in H; inv H
  | H : sem_cast (Vint _) _ tbool _ = Some _ |- _ =>
      unfold tuint, tint, tushort in H; rewrite sem_cast_tbool_int in H; inv H
  | H : sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ =>
      cbn in H; inv H
  | H : sem_binary_operation _ Oand (Vint _) tushort (Vint _) tint _ = Some _ |- _ =>
      rewrite sem_and_ushort_int in H; inv H
  | H : sem_binary_operation _ Oand (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite sem_and_int in H; inv H
  | H : sem_binary_operation _ Oor (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite sem_or_int in H; inv H
  | H : sem_binary_operation _ Oshl (Vint _) tint (Vint _) tint _ = Some _ |- _ =>
      rewrite sem_shl_int in H by reflexivity; inv H
  | H : sem_binary_operation _ Oeq (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite sem_eq_int in H; inv H
  | H : sem_binary_operation _ One (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite sem_ne_int in H; inv H
  | H : sem_binary_operation _ Ogt (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      rewrite sem_gt_single in H; inv H
  | H : sem_binary_operation _ Olt (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      rewrite sem_lt_single in H; inv H
  | H : sem_binary_operation _ Osub (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      rewrite sem_sub_single in H; inv H
  | H : bool_val (Val.of_bool _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite bool_val_of_bool in H; inv H
  | H : bool_val (Vint _) _ _ = Some _ |- _ =>
      unfold tuint, tint, tushort, tbool in H; rewrite bool_val_int in H; inv H
  end.

Ltac step_seq_set :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence (Sset ?id _) _) _ _ _ _ |- _ =>
      inv H;
      [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset id _) _ _ _ _ |- _ => inv Hs end
      | match goal with Hs : exec_stmt _ _ _ _ _ (Sset id _) _ _ _ _ |- _ => inv Hs; contradiction end ]
  end.

Ltac step_eval_temp := step_eval.

(* Helper: exact evaluation of `eval_expr` for `_t'2` and `(_t'2 & (1<<25)) != 0` *)
Lemma sem_ctrl_jump_ht_zero :
  forall act,
    Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero ->
    Val.of_bool (negb (Int.eq (Int.and act (Int.shl (Int.repr 1) (Int.repr 25))) Int.zero))
    = Vint Int.zero.
Proof.
  intros act H. rewrite H. reflexivity.
Qed.

Theorem eval_funcall_should_strengthen_gravity_0xa_zero :
  forall ge m0 bm flags act vy t m1 vres,
    cenv_has_mario_step ge ->
    Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    (Int.and flags (Int.repr c_MARIO_UNKNOWN_08) = Int.zero \/
     Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                         (Int.shl (Int.repr 1) (Int.repr 17))) <> Int.zero \/
     Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero \/
     Float32.cmp Cgt vy f32_20 = false) ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent)
      (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
    m1 = m0 /\ vres = Vint Int.zero.
Proof.
  intros ge m0 bm flags act vy t m1 vres Hce Hfl Hact Hvy Hcond Hcall.
  split; [eapply eval_funcall_should_strengthen_gravity_pure; eauto |].
  inv_funcall_no_vars Hcall.
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body mario_step.f_should_strengthen_gravity_for_jump_ascent] in Hex;
    inv Hex
  end.
  - (* S1 normal => flags & 0x100 <> 0 *)
    step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._flags _) _ |- _ =>
      eapply eval_expr_flags_load in He; [| exact Hce | lookup_m]; rewrite Hfl in He; inv He
    end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
      inv Hif
    end.
    destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end |].
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    assert (Hfl_nz : Int.and flags (Int.repr 256) <> Int.zero).
    { step_eval.
      match goal with Hb : Int.eq _ Int.zero = false |- _ =>
        intro Hz; rewrite Hz, Int.eq_true in Hb; discriminate Hb
      end. }
    (* S2: action & (INTANGIBLE | INVULNERABLE) *)
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario_step._t'5 _) _) _) _ _ _ _ |- _ =>
      inv H2
    end.
    + (* S2 normal => action & mask = 0 *)
      step_seq_set.
      match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
        eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
      end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
        inv Hif
      end.
      destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end |].
      match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      assert (Hact_ok : Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                                            (Int.shl (Int.repr 1) (Int.repr 17))) = Int.zero).
      { step_eval.
        match goal with Hb : negb (Int.eq _ Int.zero) = false |- _ =>
          apply negb_false_iff in Hb; exact (Int.same_if_eq _ _ Hb)
        end. }
      (* S3: (input & 0x80 == 0 && vel[1] > 20.0f) then return (action & (1<<25)) != 0; else return 0 *)
      match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ _ |- _ =>
        inv H3
      end.
      * (* S3 normal => final return 0 *)
        match goal with
        | Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _,
          Ho : outcome_result_value _ _ _ _ |- _ =>
            inv Hr; step_eval; inv Ho;
            match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end;
            reflexivity
        end.
      * (* S3 abnormal => inside (if _t'1) return (act & (1<<25)) != 0 *)
        match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario_step._t'3 _) _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
          inv H3
        end.
        -- (* Sset _t'3; if ... finished normal, then (if _t'1) returned *)
           match goal with Hif1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'1 _) _ _) _ _ _ _ |- _ =>
             inv Hif1
           end.
           destruct b; [| match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; contradiction end].
           (* Step Sset _t'3; if ... to learn vy > 20.0f and concrete le *)
           match goal with Hseq3 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'3 _) _) _ _ _ _ |- _ =>
             inv Hseq3;
             [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs end
             | match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs; contradiction end ]
           end.
           match goal with Hif_in : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ =>
             inv Hif_in
           end.
           match goal with Hb_in : bool_val _ (typeof (Eunop Onotbool _ _)) _ = Some ?bv |- _ =>
             destruct bv
           end.
           ++ match goal with Hseq4 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'4 _) _) _ _ _ _ |- _ =>
                inv Hseq4;
                [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'4 _) _ _ _ _ |- _ => inv Hs end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'4 _) _ _ _ _ |- _ => inv Hs; contradiction end ]
              end.
              match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
                eapply eval_expr_vel1_load in He; [| exact Hce | lookup_m]; rewrite Hvy in He; inv He
              end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'1 _) _ _ _ _ |- _ => inv Hs end.
              step_eval.
              assert (Hvy_gt : Float32.cmp Cgt vy f32_20 = true) by (unfold f32_20; assumption).
              assert (Hact_no_ctrl : Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero).
              { destruct Hcond as [Hc | [Hc | [Hc | Hc]]];
                  [contradiction | contradiction | exact Hc | rewrite Hvy_gt in Hc; discriminate Hc]. }
              match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'2 _) _) _ _ _ _ |- _ =>
                inv Hseq2;
                [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'2 _) _ _ _ _ |- _ => inv Hs end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'2 _) _ _ _ _ |- _ => inv Hs; contradiction end ]
              end.
              match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
                eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
              end.
              match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
              step_eval.
              rewrite Hact_no_ctrl, Int.eq_true in *.
              match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
                inv Ho; match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; reflexivity
              end.
           ++ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'1 _) _ _ _ _ |- _ => inv Hs end.
              step_eval.
        -- (* Sset _t'3; if ... cannot be abnormal *)
           match goal with Hseq3 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'3 _) _) _ _ _ _ |- _ =>
             inv Hseq3;
             [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs end
             | match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs; contradiction end ]
           end.
           match goal with Hif_in : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ =>
             inv Hif_in
           end.
           match goal with Hb_in : bool_val _ (typeof (Eunop Onotbool _ _)) _ = Some ?bv |- _ =>
             destruct bv
           end.
           ++ match goal with Hseq4 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'4 _) _) _ _ _ _ |- _ =>
                inv Hseq4;
                [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'4 _) _ _ _ _ |- _ => inv Hs end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'4 _) _ _ _ _ |- _ => inv Hs; contradiction end ]
              end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'1 _) _ _ _ _ |- _ => inv Hs; contradiction end.
           ++ match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'1 _) _ _ _ _ |- _ => inv Hs; contradiction end.
    + (* S2 abnormal => returns 0 *)
      step_seq_set.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
        inv Hif
      end.
      destruct b; [| match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with
      | Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _,
        Ho : outcome_result_value _ _ _ _ |- _ =>
          inv Hr; step_eval; inv Ho;
          match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end;
          reflexivity
      end.
  - (* S1 abnormal => returns 0 *)
    step_seq_set.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
      inv Hif
    end.
    destruct b; [| match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with
    | Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _,
      Ho : outcome_result_value _ _ _ _ |- _ =>
        inv Hr; step_eval; inv Ho;
        match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end;
        reflexivity
    end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Operational Footprints: apply_twirl_gravity & apply_vertical_wind    *)
(* ----------------------------------------------------------------------- *)

Lemma stmt_ms_ok_apply_twirl_gravity :
  stmt_ms_ok [(76, 4)] nil nil mario_step.f_apply_twirl_gravity.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma stmt_ms_ok_apply_vertical_wind :
  stmt_ms_ok [(76, 4)] nil [mario_step._play_sound]
    mario_step.f_apply_vertical_wind.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_funcall_apply_twirl_gravity_footprint :
  forall ge m0 bm t m1 vres,
    cenv_has_mario_step ge ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_apply_twirl_gravity)
      (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1.
Proof.
  intros ge m0 bm t m1 vres Hce Hcall.
  eapply (eval_funcall_ms_footprint ge mario_step.f_apply_twirl_gravity m0 bm _ t m1 vres [(76, 4)] nil);
    [exact Hce | vm_compute; reflexivity | | | | exact stmt_ms_ok_apply_twirl_gravity | exact Hcall].
  - intros fid b fd m' va t' m'' vr Hf. discriminate Hf.
  - intros id _ Hin. exact Hin.
  - intros le0 le1 Hb. eapply bind_parameter_temps_single_m; exact Hb.
Qed.

Theorem eval_funcall_apply_vertical_wind_footprint :
  forall ge m0 bm t m1 vres,
    cenv_has_mario_step ge ->
    callees_preserve ge (outside_m_ranges_valid m0 bm [(76, 4)]) [mario_step._play_sound] ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_apply_vertical_wind)
      (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1.
Proof.
  intros ge m0 bm t m1 vres Hce Hcal Hcall.
  eapply (eval_funcall_ms_footprint ge mario_step.f_apply_vertical_wind m0 bm _ t m1 vres [(76, 4)] [mario_step._play_sound]);
    [exact Hce | vm_compute; reflexivity | exact Hcal | | | exact stmt_ms_ok_apply_vertical_wind | exact Hcall].
  - intros id _ Hin. exact Hin.
  - intros le0 le1 Hb. eapply bind_parameter_temps_single_m; exact Hb.
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Operational 0xA Exact Float32 & Footprint Theorems: apply_gravity    *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_no_abrupt (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => stmt_no_abrupt s1 && stmt_no_abrupt s2
  | _ => false
  end.

Lemma exec_stmt_no_abrupt_normal :
  forall ge e le m s t le' m' out,
    stmt_no_abrupt s = true ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hna Hexec.
  induction Hexec; cbn [stmt_no_abrupt] in Hna; try discriminate Hna; try reflexivity.
  - apply andb_prop in Hna as [_ H2]. exact (IHHexec2 H2).
  - apply andb_prop in Hna as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hna as [H1 H2]. destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
Qed.

Ltac step_seq_na :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv H;
      [ idtac
      | match goal with
        | Hx : exec_stmt _ _ _ _ _ _ _ _ _ ?out, Hne : ?out <> Out_normal |- _ =>
            exfalso; eapply exec_stmt_no_abrupt_normal in Hx;
            [exact (Hne Hx) | cbn [stmt_no_abrupt andb]; reflexivity]
        end ]
  end.

(* Compact tactic to step a scalar [vel[1] = vel[1] - g; if (vel[1] < -abs_term) vel[1] = -abs_term;]
   block on CompCert Mem.mem and prove both exact Float32 value AND Mem.unchanged_on. *)
Lemma eval_vel1_sub_clamp :
  forall ge m0 bm le m g abs_term vy,
    cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    forall tid1 tid2,
      tid1 <> mario_step._m -> tid2 <> mario_step._m ->
      forall t le' m' out,
        exec_stmt function_entry2 ge empty_env le m
          (Ssequence
             (Ssequence
                (Sset tid1
                   (Ederef (Ebinop Oadd
                              (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
                              (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
                (Sassign
                   (Ederef (Ebinop Oadd
                              (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
                              (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat)
                   (Ebinop Osub (Etempvar tid1 tfloat) (Econst_single g tfloat) tfloat)))
             (Ssequence
                (Sset tid2
                   (Ederef (Ebinop Oadd
                              (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
                              (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
                (Sifthenelse
                   (Ebinop Olt (Etempvar tid2 tfloat) (Eunop Oneg (Econst_single abs_term tfloat) tfloat) tint)
                   (Sassign
                      (Ederef (Ebinop Oadd
                                 (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
                                 (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat)
                      (Eunop Oneg (Econst_single abs_term tfloat) tfloat))
                   Sskip)))
          t le' m' out ->
        Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m m' /\
        Mem.load Mfloat32 m' bm 76 = Some (Vsingle (f32_grav_step vy g (Float32.neg abs_term))).
Proof.
  intros ge m0 bm le m g abs_term vy Hce Hlem Hvy tid1 tid2 Hne1 Hne2 t le' m' out Hexec.
  assert (Hstore_vel1 : forall mA vres mB,
             assign_loc ge tfloat mA bm (Ptrofs.repr 76) Full (Vsingle vres) mB ->
             Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) mA mB /\
             Mem.load Mfloat32 mB bm 76 = Some (Vsingle vres)).
  { intros mA vres mB Hal. inv Hal; try discriminate.
    match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      split;
      [ eapply Mem.store_unchanged_on; [exact Hst |];
        intros i Hi [_ [Hne | Hnot]]; [exact (Hne eq_refl) |];
        apply Hnot; rewrite Ptrofs.unsigned_repr in Hi by (rewrite ptrofs_max_unsigned_exact; lia);
        apply Exists_exists; exists (76, 4); split; [left; reflexivity | unfold in_range; cbn in *; lia]
      | rewrite Ptrofs.unsigned_repr in Hst by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); reflexivity ]
    end. }
  assert (Hlv_vel1 : forall leA mA loc ofs bf,
             leA ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
             eval_lvalue ge empty_env leA mA
               (Ederef (Ebinop Oadd
                          (Efield (Ederef (Etempvar mario_step._m tyMSp) tyMS) mario_step._vel (tarray tfloat 3))
                          (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat) loc ofs bf ->
             loc = bm /\ ofs = Ptrofs.repr 76 /\ bf = Full).
  { intros leA mA loc ofs bf HlA Hlv.
    destruct Hce as [Hms _].
    destruct ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & Hvel_off & _).
    pose proof (eval_lvalue_marray_exact ge empty_env leA mA bm mario_step._vel tfloat 3 noattr noattr
                  1 72 Mfloat32 loc ofs bf Hms HlA Hvel_off eq_refl ltac:(lia) ltac:(lia)
                  ltac:(rewrite ptrofs_max_unsigned_exact; cbn; lia) Hlv) as (Hl & Ho & Hb).
    split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]]. }
  step_seq_na.
  (* First Ssequence: tid1 = m->vel[1]; m->vel[1] = tid1 - g *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset tid1 _) _) _ _ _ _ |- _ =>
    inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid1 _) _ _ _ _ |- _ => inv Hs; contradiction end]
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid1 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    eapply eval_expr_vel1_load in He; [| exact Hce | exact Hlem]; rewrite Hvy in He; inv He
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ (Ebinop Osub _ _ _)) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply Hlv_vel1 in Hlv; [destruct Hlv as (-> & -> & ->) | rewrite PTree.gso by congruence; exact Hlem]
  end.
  step_eval.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; destruct (Hstore_vel1 _ _ _ Hal) as [Hu1 Hld1]; clear Hal
  end.
  (* Second Ssequence: tid2 = m->vel[1]; if (tid2 < -abs_term) m->vel[1] = -abs_term *)
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset tid2 _) _) _ _ _ _ |- _ =>
    inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid2 _) _ _ _ _ |- _ => inv Hs; contradiction end]
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid2 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    eapply eval_expr_vel1_load in He; [| exact Hce | rewrite PTree.gso by congruence; exact Hlem]; rewrite Hld1 in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval.
  unfold f32_grav_step.
  destruct (Float32.cmp Clt (Float32.sub vy g) (Float32.neg abs_term)) eqn:Ecmp.
  - (* True branch: v1 < -abs_term -> store -abs_term *)
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply Hlv_vel1 in Hlv; [destruct Hlv as (-> & -> & ->) | repeat (rewrite PTree.gso by congruence); exact Hlem]
    end.
    step_eval.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal; destruct (Hstore_vel1 _ _ _ Hal) as [Hu2 Hld2]; clear Hal
    end.
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hld2].
  - (* False branch: v1 >= -abs_term -> skip *)
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    split; [exact Hu1 | exact Hld1].
Qed.

(* Unwind f_apply_gravity past all non-matching action checks, the
   should_strengthen_gravity_for_jump_ascent call, the metal-water check,
   and the 0xA wing-cap guard straight into the default -4.0f / -75.0f block. *)
Theorem apply_gravity_skip_to_default :
  forall ge m0 bm act flags input vy t m1 vres,
    cenv_has_mario_step ge ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    act <> Int.repr c_ACT_TWIRLING ->
    act <> Int.repr c_ACT_SHOT_FROM_CANNON ->
    act <> Int.repr c_ACT_LONG_JUMP ->
    act <> Int.repr c_ACT_SLIDE_KICK ->
    act <> Int.repr c_ACT_BBH_ENTER_SPIN ->
    act <> Int.repr c_ACT_LAVA_BOOST ->
    act <> Int.repr c_ACT_FALL_AFTER_STAR_GRAB ->
    act <> Int.repr c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr c_ACT_FLAG_METAL_WATER) = Int.zero ->
    (Int.and act (Int.repr c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
     Float32.cmp Cgt vy f32_20 = false) ->
    (Int.and flags (Int.repr c_MARIO_WING_CAP) = Int.zero \/
     Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero) ->
    forall b_sg,
      Genv.find_symbol ge mario_step._should_strengthen_gravity_for_jump_ascent = Some b_sg ->
      Genv.find_funct ge (Vptr b_sg Ptrofs.zero) =
        Some (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_apply_gravity)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
      Mem.load Mfloat32 m1 bm 76 = Some (Vsingle (f32_grav_step vy f32_4 f32_neg75)).
Proof.
  intros ge m0 bm act flags input vy t m1 vres Hce Hact Hfl Hin Hvy
         Htw Hsh Hlj Hsk Hbbh Hlb Hfa Hgb Hmw Hctrl Hwing b_sg Hsym_sg Hfd_sg Hcall.
  unfold c_ACT_TWIRLING in Htw; unfold c_ACT_SHOT_FROM_CANNON in Hsh;
  unfold c_ACT_LONG_JUMP in Hlj; unfold c_ACT_SLIDE_KICK in Hsk;
  unfold c_ACT_BBH_ENTER_SPIN in Hbbh; unfold c_ACT_LAVA_BOOST in Hlb;
  unfold c_ACT_FALL_AFTER_STAR_GRAB in Hfa; unfold c_ACT_GETTING_BLOWN in Hgb.
  assert (Hact_ne : forall k, act <> Int.repr k -> Int.eq act (Int.repr k) = false).
  { intros k Hne. apply Int.eq_false. exact Hne. }
  Ltac simp_if :=
    repeat match goal with
    | H : exec_stmt _ _ _ _ _ (if negb true then _ else _) _ _ _ _ |- _ => cbn [negb] in H
    | H : exec_stmt _ _ _ _ _ (if negb false then _ else _) _ _ _ _ |- _ => cbn [negb] in H
    end.
  inv_funcall_no_vars Hcall.
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body mario_step.f_apply_gravity] in Hex
  end.
  (* 1. action == ACT_TWIRLING && vel[1] < 0 -> false *)
  step_seq_na.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Htw) in *.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'8 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'8 _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite Int.eq_true in *. simp_if.
  (* 2. action == ACT_SHOT_FROM_CANNON -> false *)
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hsh) in *.
  (* 3. action == ACT_LONG_JUMP || ACT_SLIDE_KICK || ACT_BBH_ENTER_SPIN -> false *)
  step_seq_na.
  step_seq_na.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hlj) in *.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'6 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'6 _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hsk) in *.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'7 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'7 _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hbbh) in *.
  (* 4. action == ACT_LAVA_BOOST || ACT_FALL_AFTER_STAR_GRAB -> false *)
  step_seq_na.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hlb) in *.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'5 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'5 _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hfa) in *.
  (* 5. action == ACT_GETTING_BLOWN -> false *)
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite (Hact_ne _ Hgb) in *.
  (* 6. should_strengthen_gravity_for_jump_ascent(m) -> returns 0 with m unchanged *)
  step_seq_na.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hvf : eval_expr _ _ _ _ (Evar mario_step._should_strengthen_gravity_for_jump_ascent _) _ |- _ =>
    inv Hvf;
    [ match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlv; [rewrite PTree.gempty in *; discriminate |];
        rewrite Hsym_sg in *;
        match goal with Heq : Some b_sg = Some _ |- _ => inv Heq end
      end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try discriminate end ]
  end.
  rewrite Hfd_sg in *.
  match goal with Heq : Some (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) = Some _ |- _ => inv Heq end.
  match goal with Htf : type_of_fundef (Internal _) = Tfunction _ _ _ |- _ => cbn in Htf; inv Htf end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; step_eval;
    match goal with Hargs2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs2 end;
    match goal with Hcast : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hcast; inv Hcast end
  end.
  assert (Hsg_cond : Int.and flags (Int.repr c_MARIO_UNKNOWN_08) = Int.zero \/
                     Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                                         (Int.shl (Int.repr 1) (Int.repr 17))) <> Int.zero \/
                     Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero \/
                     Float32.cmp Cgt vy f32_20 = false).
  { destruct Hctrl as [Hc | Hc]; [right; right; left; exact Hc | right; right; right; exact Hc]. }
  match goal with Hfc : eval_funcall _ _ _ (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) _ _ _ _ |- _ =>
    destruct (eval_funcall_should_strengthen_gravity_0xa_zero ge _ bm flags act vy _ _ _
                Hce Hfl Hact Hvy Hsg_cond Hfc) as [Hm_sg Hvr_sg]; subst
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'4 _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval. rewrite Int.eq_true in *. simp_if.
  (* 7. action & ACT_FLAG_METAL_WATER -> false *)
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._action _) _ |- _ =>
    eapply eval_expr_action_load in He; [| exact Hce | lookup_m]; rewrite Hact in He; inv He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  step_eval.
  change (Int.shl (Int.repr 1) (Int.repr 14)) with (Int.repr c_ACT_FLAG_METAL_WATER) in *.
  rewrite Hmw, Int.eq_true in *. simp_if.
  (* 8. wingFlutter guard: (flags & 8) && (vel[1] < 0.0f) && (input & 128) -> false *)
  step_seq_na.
  step_seq_na.
  step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._flags _) _ |- _ =>
    eapply eval_expr_flags_load in He; [| exact Hce | lookup_m]; rewrite Hfl in He; inv He
  end.
  match goal with Hif_f : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand (Etempvar mario_step._t'19 _) _ _) _ _) _ _ _ _ |- _ =>
    inv Hif_f
  end.
  step_eval.
  destruct (Int.eq (Int.and flags (Int.repr 8)) Int.zero) eqn:Efl8; simp_if.
  - (* (flags & 8) == 0 -> _t'2 = 0 -> _t'3 = 0 *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'2 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'2 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
    step_eval. rewrite Int.eq_true in *. simp_if.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'3 _) _ _) _ _ _ _ |- _ => inv Hif3 end.
    step_eval. rewrite Int.eq_true in *. simp_if.
    eapply (eval_vel1_sub_clamp ge _ bm _ _ f32_4 f32_75 vy); [.. | eassumption];
      [exact Hce | lookup_m | exact Hvy | pos_neq | pos_neq].
  - (* (flags & 8) <> 0 => by Hwing, (input & 128) = 0 *)
    assert (Hin_zero : Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero).
    { destruct Hwing as [Hf0 | Hi0]; [| exact Hi0].
      unfold c_MARIO_WING_CAP in Hf0. rewrite Hf0, Int.eq_true in Efl8. discriminate Efl8. }
    step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply eval_expr_vel1_load in He; [| exact Hce | lookup_m]; rewrite Hvy in He; inv He
    end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'2 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'2 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
    step_eval.
    destruct (Float32.cmp Clt vy (Float32.of_bits (Int.repr 0))) eqn:Evy0.
    + (* vel[1] < 0 -> checks (input & 128) which is 0 *)
      step_seq_set.
      match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._input _) _ |- _ =>
        eapply eval_expr_input_load in He; [| exact Hce | lookup_m]; rewrite Hin in He; inv He
      end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'3 _) _ _) _ _ _ _ |- _ => inv Hif3 end.
      step_eval.
      unfold c_INPUT_A_DOWN in Hin_zero. rewrite Hin_zero, Int.eq_true in *. simp_if.
      eapply (eval_vel1_sub_clamp ge _ bm _ _ f32_4 f32_75 vy); [.. | eassumption];
        [exact Hce | lookup_m | exact Hvy | pos_neq | pos_neq].
    + (* vel[1] >= 0 -> _t'3 = 0 *)
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_step._t'3 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'3 _) _ _) _ _ _ _ |- _ => inv Hif3 end.
      step_eval. rewrite Int.eq_true in *. simp_if.
      eapply (eval_vel1_sub_clamp ge _ bm _ _ f32_4 f32_75 vy); [.. | eassumption];
        [exact Hce | lookup_m | exact Hvy | pos_neq | pos_neq].
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Operational Stack-Frame Theorems:                                    *)
(*    f_perform_ground_step & f_perform_air_step                           *)
(* ----------------------------------------------------------------------- *)

(* Footprints:
   - f_perform_ground_step directly writes ONLY m->terrainSoundAddend@20..23
     (and local stack array _intendedPos). It NEVER writes vel@72..83 or
     forwardVel@84..87!
   - f_perform_air_step directly writes ONLY m->terrainSoundAddend@20..23,
     m->wall@96..99, and m->peakHeight@188..191 (and local stack array
     _intendedPos). It NEVER writes forwardVel@84..87! *)

Definition ground_step_direct_writes : list (Z * Z) := [(20, 4)].
Definition ground_step_callees : list ident :=
  [mario_step._perform_ground_quarter_step;
   mario_step._mario_get_terrain_sound_addend;
   mario_step._vec3f_copy;
   mario_step._vec3s_set].

Definition air_step_direct_writes : list (Z * Z) := [(20, 4); (96, 4); (188, 4)].
Definition air_step_callees : list ident :=
  [mario_step._perform_air_quarter_step;
   mario_step._mario_get_terrain_sound_addend;
   mario_step._apply_gravity;
   mario_step._apply_vertical_wind;
   mario_step._vec3f_copy;
   mario_step._vec3s_set].

Lemma stmt_ms_ok_perform_ground_step :
  stmt_ms_ok ground_step_direct_writes
    (map fst mario_step.f_perform_ground_step.(fn_vars))
    ground_step_callees
    mario_step.f_perform_ground_step.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma stmt_ms_ok_perform_air_step :
  stmt_ms_ok air_step_direct_writes
    (map fst mario_step.f_perform_air_step.(fn_vars))
    air_step_callees
    mario_step.f_perform_air_step.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_funcall_perform_ground_step_footprint :
  forall ge m0 bm t m1 vres,
    cenv_has_mario_step ge ->
    callees_preserve ge (outside_m_ranges_valid m0 bm ground_step_direct_writes)
      ground_step_callees ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_perform_ground_step)
      (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm ground_step_direct_writes) m0 m1.
Proof.
  intros ge m0 bm t m1 vres Hce Hcal Hcall.
  eapply (eval_funcall_ms_footprint ge mario_step.f_perform_ground_step m0 bm _ t m1 vres ground_step_direct_writes ground_step_callees);
    [exact Hce | vm_compute; reflexivity | exact Hcal | | |
     exact stmt_ms_ok_perform_ground_step | exact Hcall].
  - intros id Hex Hin. cbn in Hin. destruct Hin as [Heq | []]. subst id.
    vm_compute in Hex. discriminate Hex.
  - intros le0 le1 Hb. eapply bind_parameter_temps_single_m; exact Hb.
Qed.

Theorem eval_funcall_perform_air_step_footprint :
  forall ge m0 bm stepArg t m1 vres,
    cenv_has_mario_step ge ->
    callees_preserve ge (outside_m_ranges_valid m0 bm air_step_direct_writes)
      air_step_callees ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_perform_air_step)
      (Vptr bm Ptrofs.zero :: Vint stepArg :: nil) t m1 vres ->
    Mem.unchanged_on (outside_m_ranges_valid m0 bm air_step_direct_writes) m0 m1.
Proof.
  intros ge m0 bm stepArg t m1 vres Hce Hcal Hcall.
  eapply (eval_funcall_ms_footprint ge mario_step.f_perform_air_step m0 bm _ t m1 vres air_step_direct_writes air_step_callees);
    [exact Hce | vm_compute; reflexivity | exact Hcal | | |
     exact stmt_ms_ok_perform_air_step | exact Hcall].
  - intros id Hex Hin. cbn in Hin. destruct Hin as [Heq | []]. subst id.
    vm_compute in Hex. discriminate Hex.
  - intros le0 le1 Hb.
    eapply bind_parameter_temps_cons_m; [| exact Hb].
    cbn; intros [Heq | []]; cbv in Heq; discriminate Heq.
Qed.

(* Concrete Float32 corollaries: intendedPos expressions in perform_ground_step
   and perform_air_step evaluate to exact IEEE-754 Float32 formulas. *)
Lemma eval_ground_intended_expr :
  forall ge e le m p ny v,
    le ! mario_step._t'12 = Some (Vsingle p) ->
    le ! mario_step._t'14 = Some (Vsingle ny) ->
    le ! mario_step._t'15 = Some (Vsingle v) ->
    eval_expr ge e le m
      (Ebinop Oadd (Etempvar mario_step._t'12 tfloat)
         (Ebinop Omul (Etempvar mario_step._t'14 tfloat)
            (Ebinop Odiv (Etempvar mario_step._t'15 tfloat)
               (Econst_single f32_4 tfloat) tfloat) tfloat) tfloat)
      (Vsingle (f32_ground_intended p ny v)).
Proof.
  intros ge e le m p ny v Hp Hny Hv.
  unfold f32_ground_intended.
  repeat (econstructor; eauto).
Qed.

Lemma eval_air_intended_expr :
  forall ge e le m p v,
    le ! mario_step._t'16 = Some (Vsingle p) ->
    le ! mario_step._t'17 = Some (Vsingle v) ->
    eval_expr ge e le m
      (Ebinop Oadd (Etempvar mario_step._t'16 tfloat)
         (Ebinop Odiv (Etempvar mario_step._t'17 tfloat)
            (Econst_single f32_4 tfloat) tfloat) tfloat)
      (Vsingle (f32_air_intended p v)).
Proof.
  intros ge e le m p v Hp Hv.
  unfold f32_air_intended.
  repeat (econstructor; eauto).
Qed.

(* Return-code remap in perform_ground_step: HIT_WALL_STOP_QSTEPS (3) -> HIT_WALL (2). *)
Lemma exec_ground_step_return_remap_no_3 :
  forall ge e le m t le' m' vres,
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Sifthenelse (Ebinop Oeq (Etempvar mario_step._stepResult tuint)
                         (Econst_int (Int.repr 3) tint) tint)
            (Sset mario_step._stepResult (Econst_int (Int.repr 2) tint))
            Sskip)
         (Sreturn (Some (Etempvar mario_step._stepResult tuint))))
      t le' m' (Out_return (Some (Vint vres, tuint))) ->
    vres <> Int.repr 3.
Proof.
  intros ge e le m t le' m' vres Hexec.
  step_seq_na.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with He_c : eval_expr _ _ _ _ (Econst_int (Int.repr 2) tint) _ |- _ =>
      apply eval_expr_Econst_int_inv in He_c; subst
    end.
    match goal with He_r : eval_expr _ _ (PTree.set mario_step._stepResult _ _) _ (Etempvar mario_step._stepResult _) _ |- _ =>
      apply eval_expr_Etempvar_inv in He_r; rewrite PTree.gss in He_r; inv He_r
    end.
    intro Heq.
    assert (Hu : Int.unsigned (Int.repr 2) = Int.unsigned (Int.repr 3)) by (f_equal; exact Heq).
    vm_compute in Hu. discriminate Hu.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with
    | He1 : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _,
      He2 : eval_expr _ _ _ _ (Etempvar mario_step._stepResult _) _ |- _ =>
        inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
        apply eval_expr_Etempvar_inv in He2;
        match goal with He3 : eval_expr _ _ _ _ (Etempvar mario_step._stepResult _) _ |- _ =>
          apply eval_expr_Etempvar_inv in He3; rewrite He2 in He3; inv He3
        end
    end.
    step_eval.
    intro Heq. subst vres. rewrite Int.eq_true in *. discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 9. Linked-Core (`JRBLinkCore.jrb_linked_core lp`) Operational Theorems  *)
(* ----------------------------------------------------------------------- *)

Lemma cenv_has_struct_linked :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall id mems,
      cenv_has_struct (globalenv mario_step.prog) id mems ->
      complete_members ms_ce mems = true ->
      cenv_has_struct (globalenv lp) id mems.
Proof.
  intros lp Hcore id mems [co [Hco [Hmem _]]] Hcomp.
  rewrite genv_cenv_mario_step, ms_ce_eq in Hco.
  rewrite ms_ce_eq in Hcomp.
  exists co. split; [| split].
  - exact (JRBLinkCore.jrb_core_cenv_extends_mario_step lp Hcore id co Hco).
  - exact Hmem.
  - intros fld d Hfo.
    rewrite ms_ce_eq in Hfo.
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_step.prog fld mems
               (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) Hcomp).
    exact Hfo.
Qed.

Theorem cenv_has_mario_step_linked :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_mario_step (globalenv lp).
Proof.
  intros lp Hcore.
  destruct cenv_has_mario_step_self as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  destruct ms_structs_complete as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  repeat split; eapply cenv_has_struct_linked; eassumption.
Qed.

Theorem linked_should_strengthen_gravity_0xa_zero :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm flags act vy t m1 vres,
      Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
      Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
      Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
      (Int.and flags (Int.repr c_MARIO_UNKNOWN_08) = Int.zero \/
       Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                           (Int.shl (Int.repr 1) (Int.repr 17))) <> Int.zero \/
       Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero \/
       Float32.cmp Cgt vy f32_20 = false) ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      m1 = m0 /\ vres = Vint Int.zero.
Proof.
  intros lp Hcore m0 bm flags act vy t m1 vres Hfl Hact Hvy Hcond Hcall.
  eapply eval_funcall_should_strengthen_gravity_0xa_zero;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hfl | exact Hact | exact Hvy | exact Hcond | exact Hcall].
Qed.

Theorem linked_apply_gravity_default :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm act flags input vy t m1 vres,
      Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
      Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
      Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) ->
      Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
      act <> Int.repr c_ACT_TWIRLING ->
      act <> Int.repr c_ACT_SHOT_FROM_CANNON ->
      act <> Int.repr c_ACT_LONG_JUMP ->
      act <> Int.repr c_ACT_SLIDE_KICK ->
      act <> Int.repr c_ACT_BBH_ENTER_SPIN ->
      act <> Int.repr c_ACT_LAVA_BOOST ->
      act <> Int.repr c_ACT_FALL_AFTER_STAR_GRAB ->
      act <> Int.repr c_ACT_GETTING_BLOWN ->
      Int.and act (Int.repr c_ACT_FLAG_METAL_WATER) = Int.zero ->
      (Int.and act (Int.repr c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
       Float32.cmp Cgt vy f32_20 = false) ->
      (Int.and flags (Int.repr c_MARIO_WING_CAP) = Int.zero \/
       Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero) ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_apply_gravity)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
      Mem.load Mfloat32 m1 bm 76 = Some (Vsingle (f32_grav_step vy f32_4 f32_neg75)).
Proof.
  intros lp Hcore m0 bm act flags input vy t m1 vres Hact Hfl Hin Hvy
         Htw Hsh Hlj Hsk Hbbh Hlb Hfa Hgb Hmw Hctrl Hwing Hcall.
  destruct (JRBLinkCore.jrb_core_resolves_should_strengthen_gravity_for_jump_ascent lp Hcore)
    as [b_sg [Hsym_sg Hfd_sg]].
  eapply apply_gravity_skip_to_default;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hact | exact Hfl | exact Hin | exact Hvy |
     exact Htw | exact Hsh | exact Hlj | exact Hsk | exact Hbbh | exact Hlb | exact Hfa | exact Hgb |
     exact Hmw | exact Hctrl | exact Hwing | exact Hsym_sg | exact Hfd_sg | exact Hcall].
Qed.

Theorem linked_apply_twirl_gravity_footprint :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm t m1 vres,
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_apply_twirl_gravity)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1.
Proof.
  intros lp Hcore m0 bm t m1 vres Hcall.
  eapply eval_funcall_apply_twirl_gravity_footprint;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hcall].
Qed.

Theorem linked_apply_vertical_wind_footprint :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm t m1 vres,
      callees_preserve (globalenv lp) (outside_m_ranges_valid m0 bm [(76, 4)]) [mario_step._play_sound] ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_apply_vertical_wind)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1.
Proof.
  intros lp Hcore m0 bm t m1 vres Hcal Hcall.
  eapply eval_funcall_apply_vertical_wind_footprint;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hcal | exact Hcall].
Qed.

Theorem linked_perform_ground_step_footprint :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm t m1 vres,
      callees_preserve (globalenv lp) (outside_m_ranges_valid m0 bm ground_step_direct_writes)
        ground_step_callees ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_perform_ground_step)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm ground_step_direct_writes) m0 m1.
Proof.
  intros lp Hcore m0 bm t m1 vres Hcal Hcall.
  eapply eval_funcall_perform_ground_step_footprint;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hcal | exact Hcall].
Qed.

Theorem linked_perform_air_step_footprint :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm stepArg t m1 vres,
      callees_preserve (globalenv lp) (outside_m_ranges_valid m0 bm air_step_direct_writes)
        air_step_callees ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_perform_air_step)
        (Vptr bm Ptrofs.zero :: Vint stepArg :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm air_step_direct_writes) m0 m1.
Proof.
  intros lp Hcore m0 bm stepArg t m1 vres Hcal Hcall.
  eapply eval_funcall_perform_air_step_footprint;
    [exact (cenv_has_mario_step_linked lp Hcore) | exact Hcal | exact Hcall].
Qed.

(* ----------------------------------------------------------------------- *)
(* 10. Exported Certificate Bundle                                         *)
(* ----------------------------------------------------------------------- *)

Record OpMarioStepCertificate : Prop := {
  oms_cenv_self : cenv_has_mario_step (globalenv mario_step.prog);
  oms_cenv_linked :
    forall lp, JRBLinkCore.jrb_linked_core lp -> cenv_has_mario_step (globalenv lp);
  oms_strengthen_pure :
    forall ge m0 bm vargs t m1 vres,
      cenv_has_mario_step ge ->
      vargs = (Vptr bm Ptrofs.zero :: nil) ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) vargs t m1 vres ->
      m1 = m0;
  oms_strengthen_0xa_zero :
    forall ge m0 bm flags act vy t m1 vres,
      cenv_has_mario_step ge ->
      Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
      Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
      Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
      (Int.and flags (Int.repr c_MARIO_UNKNOWN_08) = Int.zero \/
       Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                           (Int.shl (Int.repr 1) (Int.repr 17))) <> Int.zero \/
       Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero \/
       Float32.cmp Cgt vy f32_20 = false) ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      m1 = m0 /\ vres = Vint Int.zero;
  oms_linked_strengthen_0xa_zero :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      forall m0 bm flags act vy t m1 vres,
        Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
        Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
        Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
        (Int.and flags (Int.repr c_MARIO_UNKNOWN_08) = Int.zero \/
         Int.and act (Int.or (Int.shl (Int.repr 1) (Int.repr 12))
                             (Int.shl (Int.repr 1) (Int.repr 17))) <> Int.zero \/
         Int.and act (Int.shl (Int.repr 1) (Int.repr 25)) = Int.zero \/
         Float32.cmp Cgt vy f32_20 = false) ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent)
          (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
        m1 = m0 /\ vres = Vint Int.zero;
  oms_apply_gravity_default :
    forall ge m0 bm act flags input vy t m1 vres,
      cenv_has_mario_step ge ->
      Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
      Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
      Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) ->
      Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
      act <> Int.repr c_ACT_TWIRLING ->
      act <> Int.repr c_ACT_SHOT_FROM_CANNON ->
      act <> Int.repr c_ACT_LONG_JUMP ->
      act <> Int.repr c_ACT_SLIDE_KICK ->
      act <> Int.repr c_ACT_BBH_ENTER_SPIN ->
      act <> Int.repr c_ACT_LAVA_BOOST ->
      act <> Int.repr c_ACT_FALL_AFTER_STAR_GRAB ->
      act <> Int.repr c_ACT_GETTING_BLOWN ->
      Int.and act (Int.repr c_ACT_FLAG_METAL_WATER) = Int.zero ->
      (Int.and act (Int.repr c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
       Float32.cmp Cgt vy f32_20 = false) ->
      (Int.and flags (Int.repr c_MARIO_WING_CAP) = Int.zero \/
       Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero) ->
      forall b_sg,
        Genv.find_symbol ge mario_step._should_strengthen_gravity_for_jump_ascent = Some b_sg ->
        Genv.find_funct ge (Vptr b_sg Ptrofs.zero) =
          Some (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent) ->
        eval_funcall function_entry2 ge m0
          (Internal mario_step.f_apply_gravity)
          (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
        Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
        Mem.load Mfloat32 m1 bm 76 = Some (Vsingle (f32_grav_step vy f32_4 f32_neg75));
  oms_linked_apply_gravity_default :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      forall m0 bm act flags input vy t m1 vres,
        Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
        Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
        Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) ->
        Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
        act <> Int.repr c_ACT_TWIRLING ->
        act <> Int.repr c_ACT_SHOT_FROM_CANNON ->
        act <> Int.repr c_ACT_LONG_JUMP ->
        act <> Int.repr c_ACT_SLIDE_KICK ->
        act <> Int.repr c_ACT_BBH_ENTER_SPIN ->
        act <> Int.repr c_ACT_LAVA_BOOST ->
        act <> Int.repr c_ACT_FALL_AFTER_STAR_GRAB ->
        act <> Int.repr c_ACT_GETTING_BLOWN ->
        Int.and act (Int.repr c_ACT_FLAG_METAL_WATER) = Int.zero ->
        (Int.and act (Int.repr c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
         Float32.cmp Cgt vy f32_20 = false) ->
        (Int.and flags (Int.repr c_MARIO_WING_CAP) = Int.zero \/
         Int.and input (Int.repr c_INPUT_A_DOWN) = Int.zero) ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal mario_step.f_apply_gravity)
          (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
        Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
        Mem.load Mfloat32 m1 bm 76 = Some (Vsingle (f32_grav_step vy f32_4 f32_neg75));
  oms_twirl_footprint :
    forall ge m0 bm t m1 vres,
      cenv_has_mario_step ge ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_apply_twirl_gravity)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1;
  oms_vwind_footprint :
    forall ge m0 bm t m1 vres,
      cenv_has_mario_step ge ->
      callees_preserve ge (outside_m_ranges_valid m0 bm [(76, 4)]) [mario_step._play_sound] ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_apply_vertical_wind)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1;
  oms_ground_step_footprint :
    forall ge m0 bm t m1 vres,
      cenv_has_mario_step ge ->
      callees_preserve ge (outside_m_ranges_valid m0 bm ground_step_direct_writes)
        ground_step_callees ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_perform_ground_step)
        (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm ground_step_direct_writes) m0 m1;
  oms_linked_ground_step_footprint :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      forall m0 bm t m1 vres,
        callees_preserve (globalenv lp) (outside_m_ranges_valid m0 bm ground_step_direct_writes)
          ground_step_callees ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal mario_step.f_perform_ground_step)
          (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
        Mem.unchanged_on (outside_m_ranges_valid m0 bm ground_step_direct_writes) m0 m1;
  oms_air_step_footprint :
    forall ge m0 bm stepArg t m1 vres,
      cenv_has_mario_step ge ->
      callees_preserve ge (outside_m_ranges_valid m0 bm air_step_direct_writes)
        air_step_callees ->
      eval_funcall function_entry2 ge m0
        (Internal mario_step.f_perform_air_step)
        (Vptr bm Ptrofs.zero :: Vint stepArg :: nil) t m1 vres ->
      Mem.unchanged_on (outside_m_ranges_valid m0 bm air_step_direct_writes) m0 m1;
  oms_linked_air_step_footprint :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      forall m0 bm stepArg t m1 vres,
        callees_preserve (globalenv lp) (outside_m_ranges_valid m0 bm air_step_direct_writes)
          air_step_callees ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal mario_step.f_perform_air_step)
          (Vptr bm Ptrofs.zero :: Vint stepArg :: nil) t m1 vres ->
        Mem.unchanged_on (outside_m_ranges_valid m0 bm air_step_direct_writes) m0 m1;
  oms_ground_step_no_3 :
    forall ge e le m t le' m' vres,
      exec_stmt function_entry2 ge e le m
        (Ssequence
           (Sifthenelse (Ebinop Oeq (Etempvar mario_step._stepResult tuint)
                           (Econst_int (Int.repr 3) tint) tint)
              (Sset mario_step._stepResult (Econst_int (Int.repr 2) tint))
              Sskip)
           (Sreturn (Some (Etempvar mario_step._stepResult tuint))))
        t le' m' (Out_return (Some (Vint vres, tuint))) ->
      vres <> Int.repr 3
}.

Theorem op_mario_step_certified : OpMarioStepCertificate.
Proof.
  exact {|
    oms_cenv_self := cenv_has_mario_step_self;
    oms_cenv_linked := cenv_has_mario_step_linked;
    oms_strengthen_pure := eval_funcall_should_strengthen_gravity_pure;
    oms_strengthen_0xa_zero := eval_funcall_should_strengthen_gravity_0xa_zero;
    oms_linked_strengthen_0xa_zero := linked_should_strengthen_gravity_0xa_zero;
    oms_apply_gravity_default := apply_gravity_skip_to_default;
    oms_linked_apply_gravity_default := linked_apply_gravity_default;
    oms_twirl_footprint := eval_funcall_apply_twirl_gravity_footprint;
    oms_vwind_footprint := eval_funcall_apply_vertical_wind_footprint;
    oms_ground_step_footprint := eval_funcall_perform_ground_step_footprint;
    oms_linked_ground_step_footprint := linked_perform_ground_step_footprint;
    oms_air_step_footprint := eval_funcall_perform_air_step_footprint;
    oms_linked_air_step_footprint := linked_perform_air_step_footprint;
    oms_ground_step_no_3 := exec_ground_step_return_remap_no_3
  |}.
Qed.
