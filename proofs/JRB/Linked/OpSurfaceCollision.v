(* ======================================================================= *)
(* OpSurfaceCollision.v — Operational CompCert ClightBigstep Soundness     *)
(* for SM64.Generated.surface_collision (`-DVERSION_JP=1`, `ppc-eabi`).    *)
(*                                                                          *)
(* Proves real operational `ClightBigstep.eval_funcall` / `exec_stmt`      *)
(* theorems directly on the lifted `-DVERSION_JP=1` Clight ASTs:           *)
(*   1. Struct layout pins (SurfaceNode, Surface, WallCollisionData)       *)
(*   2. `f_find_water_level`:                                              *)
(*      - `op_find_water_level_readonly` (m' = m /\ t = E0 for all runs)   *)
(*      - `op_find_water_level_null` (NULL gEnvironmentRegions -> -11000f) *)
(*      - `op_find_water_level_jrb_exact` (exact IEEE-754 Float32 dispatch *)
(*        on JRB's 3 water boxes: Box 0 = 1024f, Box 1 = -3016f,           *)
(*        Box 51 ignored, exact z = -669.0f dead plane -> -11000f)         *)
(*   3. `f_find_floor` & `f_find_floor_from_list`:                         *)
(*      - `op_find_floor_oob_returns_neg11000` (OOB x/z -> -11000f, NULL)  *)
(*      - `op_find_floor_from_list_nil` (NULL list -> NULL, m' = m)        *)
(*      - `op_find_floor_from_list_on_list` (inductive Sloop proof: every  *)
(*        returned surface is NULL [m'=m] or `on_list m sn surf`, writing  *)
(*        only `*pheight`)                                                  *)
(*   4. `f_find_ceil` & `f_find_ceil_from_list`:                           *)
(*      - `op_find_ceil_oob_returns_20000` (OOB x/z -> 20000f, NULL)       *)
(*      - `op_find_ceil_from_list_nil` (NULL list -> NULL, m' = m)         *)
(*      - `op_find_ceil_from_list_on_list` (inductive Sloop proof: every   *)
(*        returned surface is NULL [m'=m] or `on_list m sn surf`, writing  *)
(*        only `*pheight`)                                                  *)
(*   5. `f_find_wall_collisions` & `f_find_wall_collisions_from_list`:     *)
(*      - `op_find_wall_collisions_oob_returns_0` (OOB -> numWalls=0, 0)   *)
(*      - `op_find_wall_collisions_from_list_nil` (NULL list -> 0, m'=m)   *)
(*                                                                          *)
(* Zero Admitted, zero custom Axiom, zero Parameter.                        *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Events Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.

Module SC := surface_collision.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Struct Layout Pins (`surface_collision.prog`, `ppc-eabi`)      *)
(* ----------------------------------------------------------------------- *)

Definition cenv_has_sc (ge : genv) : Prop :=
  forall id co, (prog_comp_env SC.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

Lemma sc_genv_cenv_has : cenv_has_sc (globalenv SC.prog).
Proof. intros id co H. exact H. Qed.

Definition SN_SIZE : Z := 8.
Definition SN_NEXT : Z := 0.
Definition SN_SURF : Z := 4.

Definition SURF_SIZE : Z := 48.
Definition SURF_TYPE : Z := 0.
Definition SURF_FLAGS : Z := 4.
Definition SURF_NORMAL : Z := 28.
Definition SURF_OO : Z := 40.

Definition WCD_SIZE : Z := 40.
Definition WCD_X : Z := 0.
Definition WCD_Y : Z := 4.
Definition WCD_Z : Z := 8.
Definition WCD_OFFSETY : Z := 12.
Definition WCD_RADIUS : Z := 16.
Definition WCD_NUMWALLS : Z := 22.
Definition WCD_WALLS : Z := 24.

Definition field_off_sc (sid fid : ident) : option Z :=
  match (prog_comp_env SC.prog) ! sid with
  | Some co =>
      match field_offset (prog_comp_env SC.prog) fid (co_members co) with
      | OK (ofs, Full) => Some ofs
      | _ => None
      end
  | None => None
  end.

Definition sizeof_sc (sid : ident) : option Z :=
  match (prog_comp_env SC.prog) ! sid with
  | Some co => Some (co_sizeof co)
  | None => None
  end.

Lemma sc_struct_layouts_exact :
  sizeof_sc SC._SurfaceNode = Some SN_SIZE /\
  field_off_sc SC._SurfaceNode SC._next = Some SN_NEXT /\
  field_off_sc SC._SurfaceNode SC._surface = Some SN_SURF /\
  sizeof_sc SC._Surface = Some SURF_SIZE /\
  field_off_sc SC._Surface SC._type = Some SURF_TYPE /\
  field_off_sc SC._Surface SC._flags = Some SURF_FLAGS /\
  field_off_sc SC._Surface SC._normal = Some SURF_NORMAL /\
  field_off_sc SC._Surface SC._originOffset = Some SURF_OO /\
  sizeof_sc SC._WallCollisionData = Some WCD_SIZE /\
  field_off_sc SC._WallCollisionData SC._x = Some WCD_X /\
  field_off_sc SC._WallCollisionData SC._y = Some WCD_Y /\
  field_off_sc SC._WallCollisionData SC._z = Some WCD_Z /\
  field_off_sc SC._WallCollisionData SC._offsetY = Some WCD_OFFSETY /\
  field_off_sc SC._WallCollisionData SC._radius = Some WCD_RADIUS /\
  field_off_sc SC._WallCollisionData SC._numWalls = Some WCD_NUMWALLS /\
  field_off_sc SC._WallCollisionData SC._walls = Some WCD_WALLS.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition sn_ty : type := Tstruct SC._SurfaceNode noattr.
Definition surf_ty : type := Tstruct SC._Surface noattr.
Definition wcd_ty : type := Tstruct SC._WallCollisionData noattr.

Definition sn_members : members :=
  [Member_plain SC._next (tptr sn_ty);
   Member_plain SC._surface (tptr surf_ty)].

Lemma sn_members_eq :
  match (prog_comp_env SC.prog) ! SC._SurfaceNode with
  | Some co => co_members co | None => nil end = sn_members.
Proof. vm_compute. reflexivity. Qed.

Lemma sn_offsets_ge : forall (ge : genv) co,
  cenv_has_sc ge -> (genv_cenv ge) ! SC._SurfaceNode = Some co ->
  field_offset ge SC._next (co_members co) = OK (SN_NEXT, Full) /\
  field_offset ge SC._surface (co_members co) = OK (SN_SURF, Full).
Proof.
  intros ge co HC H. pose proof sn_members_eq as M.
  destruct ((prog_comp_env SC.prog) ! SC._SurfaceNode) as [co0|] eqn:E0;
    [| discriminate M].
  rewrite (HC _ _ E0) in H. injection H as <-. rewrite M.
  split; reflexivity.
Qed.

Definition wcd_members : members :=
  [Member_plain SC._x tfloat;
   Member_plain SC._y tfloat;
   Member_plain SC._z tfloat;
   Member_plain SC._offsetY tfloat;
   Member_plain SC._radius tfloat;
   Member_plain SC._filler (tarray tuchar 2);
   Member_plain SC._numWalls tshort;
   Member_plain SC._walls (tarray (tptr surf_ty) 4)].

Lemma wcd_members_eq :
  match (prog_comp_env SC.prog) ! SC._WallCollisionData with
  | Some co => co_members co | None => nil end = wcd_members.
Proof. vm_compute. reflexivity. Qed.

Lemma wcd_offsets_ge : forall (ge : genv) co,
  cenv_has_sc ge -> (genv_cenv ge) ! SC._WallCollisionData = Some co ->
  field_offset ge SC._x (co_members co) = OK (WCD_X, Full) /\
  field_offset ge SC._y (co_members co) = OK (WCD_Y, Full) /\
  field_offset ge SC._z (co_members co) = OK (WCD_Z, Full) /\
  field_offset ge SC._offsetY (co_members co) = OK (WCD_OFFSETY, Full) /\
  field_offset ge SC._radius (co_members co) = OK (WCD_RADIUS, Full) /\
  field_offset ge SC._numWalls (co_members co) = OK (WCD_NUMWALLS, Full).
Proof.
  intros ge co HC H. pose proof wcd_members_eq as M.
  destruct ((prog_comp_env SC.prog) ! SC._WallCollisionData) as [co0|] eqn:E0;
    [| discriminate M].
  rewrite (HC _ _ E0) in H. injection H as <-. rewrite M.
  repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Generic Read-Only Statement Soundness                                *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_pure_readonly (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ => true
  | Ssequence s1 s2 => stmt_pure_readonly s1 && stmt_pure_readonly s2
  | Sifthenelse _ s1 s2 => stmt_pure_readonly s1 && stmt_pure_readonly s2
  | Sloop s1 s2 => stmt_pure_readonly s1 && stmt_pure_readonly s2
  | Sswitch _ ls => labeled_pure_readonly ls
  | Slabel _ s1 => stmt_pure_readonly s1
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  end
with labeled_pure_readonly (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_pure_readonly s && labeled_pure_readonly rest
  end.

Lemma labeled_pure_readonly_select : forall n ls,
  labeled_pure_readonly ls = true ->
  stmt_pure_readonly (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros n ls H.
  assert (Hseq : forall l, labeled_pure_readonly l = true ->
                           stmt_pure_readonly (seq_of_labeled_statement l) = true).
  { induction l as [|o s r IH]; simpl; intros Hl; auto.
    apply andb_prop in Hl as [Hs Hr]. rewrite Hs, IH; auto. }
  apply Hseq. unfold select_switch.
  assert (Hcase : forall l sl', labeled_pure_readonly l = true ->
                                select_switch_case n l = Some sl' ->
                                labeled_pure_readonly sl' = true).
  { induction l as [|o s r IH]; simpl; intros sl' Hl Hc; try discriminate.
    apply andb_prop in Hl as [Hs Hr].
    destruct o as [c|]; [destruct (zeq c n); [inv Hc; simpl; rewrite Hs, Hr; auto | eauto] | eauto]. }
  destruct (select_switch_case n ls) eqn:Ec.
  - eapply Hcase; eauto.
  - assert (Hdef : forall l, labeled_pure_readonly l = true ->
                             labeled_pure_readonly (select_switch_default l) = true).
    { induction l as [|o s r IH]; simpl; intros Hl; auto.
      apply andb_prop in Hl as [Hs Hr].
      destruct o; [auto | simpl; rewrite Hs, Hr; auto]. }
    apply Hdef; auto.
Qed.

Lemma exec_stmt_pure_readonly : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  stmt_pure_readonly s = true ->
  m' = m /\ t = E0.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intros Hp; simpl in Hp; try discriminate;
    try (split; reflexivity).
  - apply andb_prop in Hp as [H1 H2].
    destruct (IHHexec1 H1) as [-> ->].
    destruct (IHHexec2 H2) as [-> ->].
    split; reflexivity.
  - apply andb_prop in Hp as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hp as [H1 H2].
    destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
  - apply andb_prop in Hp as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hp as [H1 H2].
    destruct (IHHexec1 H1) as [-> ->].
    destruct (IHHexec2 H2) as [-> ->].
    split; reflexivity.
  - apply andb_prop in Hp as [H1 H2].
    destruct (IHHexec1 H1) as [-> ->].
    destruct (IHHexec2 H2) as [-> ->].
    assert (Hp' : stmt_pure_readonly (Sloop s1 s2) = true) by (simpl; rewrite H1, H2; reflexivity).
    destruct (IHHexec3 Hp') as [-> ->].
    split; reflexivity.
  - apply IHHexec. apply labeled_pure_readonly_select; exact Hp.
Qed.

(* Statements with zero Sreturn can never produce Out_return *)
Fixpoint stmt_no_return (s : statement) : bool :=
  match s with
  | Sreturn _ => false
  | Ssequence s1 s2 => stmt_no_return s1 && stmt_no_return s2
  | Sifthenelse _ s1 s2 => stmt_no_return s1 && stmt_no_return s2
  | Sloop s1 s2 => stmt_no_return s1 && stmt_no_return s2
  | Sswitch _ ls => labeled_no_return ls
  | Slabel _ s1 => stmt_no_return s1
  | _ => true
  end
with labeled_no_return (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s r => stmt_no_return s && labeled_no_return r
  end.

Lemma exec_stmt_no_return : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  stmt_no_return s = true ->
  match out with Out_return _ => False | _ => True end.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intros Hnr; simpl in Hnr; try discriminate; try exact I.
  - apply andb_prop in Hnr as [_ H2]. exact (IHHexec2 H2).
  - apply andb_prop in Hnr as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hnr as [H1 H2]. destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
  - apply andb_prop in Hnr as [H1 _]. pose proof (IHHexec H1) as Hk.
    inv H; simpl in *; auto.
  - apply andb_prop in Hnr as [_ H2]. pose proof (IHHexec2 H2) as Hk.
    inv H0; simpl in *; auto.
  - apply andb_prop in Hnr as [H1 H2]. apply IHHexec3. simpl; rewrite H1, H2; reflexivity.
  - assert (Hout : match out with Out_return _ => False | _ => True end).
    { apply IHHexec.
      assert (Hseq : forall l, labeled_no_return l = true ->
                               stmt_no_return (seq_of_labeled_statement l) = true).
      { induction l as [|o s r IH]; simpl; intros Hl; auto.
        apply andb_prop in Hl as [Hs Hr]. rewrite Hs, IH; auto. }
      apply Hseq. unfold select_switch.
      assert (Hcase : forall l sl', labeled_no_return l = true ->
                                    select_switch_case n l = Some sl' ->
                                    labeled_no_return sl' = true).
      { induction l as [|o s r IH]; simpl; intros sl' Hl Hc; try discriminate.
        apply andb_prop in Hl as [Hs Hr].
        destruct o as [c|]; [destruct (zeq c n); [inv Hc; simpl; rewrite Hs, Hr; auto | eauto] | eauto]. }
      destruct (select_switch_case n sl) eqn:Ec.
      + eapply Hcase; eauto.
      + assert (Hdef : forall l, labeled_no_return l = true ->
                                 labeled_no_return (select_switch_default l) = true).
        { induction l as [|o s r IH]; simpl; intros Hl; auto.
          apply andb_prop in Hl as [Hs Hr].
          destruct o; [auto | simpl; rewrite Hs, Hr; auto]. }
        apply Hdef; auto. }
    destruct out; simpl in *; auto.
Qed.

Lemma exec_sloop_no_return_normal : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out ->
  stmt_no_return s1 = true ->
  stmt_no_return s2 = true ->
  out = Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' out Hexec H1 H2.
  remember (Sloop s1 s2) as sl eqn:Esl.
  induction Hexec; try discriminate.
  - injection Esl as <- <-.
    pose proof (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hexec H1) as Hnr.
    inv H; simpl in Hnr; try contradiction; reflexivity.
  - injection Esl as <- <-.
    pose proof (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hexec2 H2) as Hnr.
    inv H0; simpl in Hnr; try contradiction; reflexivity.
  - exact (IHHexec3 Esl).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. FULL Operational `eval_funcall` for `f_find_water_level`             *)
(* ----------------------------------------------------------------------- *)

Lemma f_find_water_level_pure_readonly :
  stmt_pure_readonly (fn_body SC.f_find_water_level) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem op_find_water_level_readonly : forall ge m vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) vargs t m' vres ->
  m' = m /\ t = E0.
Proof.
  intros ge m vargs t m' vres Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_water_level fn_vars] in Ha; inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (exec_stmt_pure_readonly _ _ _ _ _ _ _ _ _ Hx f_find_water_level_pure_readonly)
      as [-> ->] end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    cbn in Hf; inv Hf end.
  split; reflexivity.
Qed.

Definition f32_z (z : Z) : float32 := Float32.of_int (Int.repr z).

Definition jrb_in_box0_f32 (x z : float32) : bool :=
  Float32.cmp Clt (f32_z (-6304)) x &&
  Float32.cmp Clt x (f32_z 7992) &&
  Float32.cmp Clt (f32_z (-669)) z &&
  Float32.cmp Clt z (f32_z 7814).

Definition jrb_in_box1_f32 (x z : float32) : bool :=
  Float32.cmp Clt (f32_z 4433) x &&
  Float32.cmp Clt x (f32_z 5969) &&
  Float32.cmp Clt (f32_z (-4253)) z &&
  Float32.cmp Clt z (f32_z (-669)).

Definition jrb_water_level_f32 (x z : float32) : float32 :=
  if jrb_in_box0_f32 x z then f32_z 1024
  else if jrb_in_box1_f32 x z then f32_z (-3016)
  else f32_z (-11000).

Definition env_regions_null (ge : genv) (m : mem) : Prop :=
  exists b_env,
    Genv.find_symbol ge SC._gEnvironmentRegions = Some b_env /\
    Mem.loadv Mint32 m (Vptr b_env Ptrofs.zero) = Some Vnullptr.

Definition jrb_env_shorts : list Z :=
  [ 3;
    0;  -6304; -669; 7992; 7814;  1024;
    1;   4433; -4253; 5969; -669; -3016;
    51; -7818; -1125; 9055; 7814;  1229 ].

Definition shorts_at (m : mem) (b : block) (ofs : ptrofs) (vals : list Z) : Prop :=
  forall k v,
    nth_error vals k = Some v ->
    Mem.loadv Mint16signed m (Vptr b (Ptrofs.add ofs (Ptrofs.repr (2 * Z.of_nat k)))) =
      Some (Vint (Int.sign_ext 16 (Int.repr v))).

Definition jrb_env_regions_in_mem (ge : genv) (m : mem) : Prop :=
  exists b_env b_arr ofs_arr,
    Genv.find_symbol ge SC._gEnvironmentRegions = Some b_env /\
    Mem.loadv Mint32 m (Vptr b_env Ptrofs.zero) = Some (Vptr b_arr ofs_arr) /\
    shorts_at m b_arr ofs_arr jrb_env_shorts.

Ltac inv_eexpr :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  end.

Lemma sign_ext_16_small : forall v,
  -32768 <= v <= 32767 -> Int.sign_ext 16 (Int.repr v) = Int.repr v.
Proof.
  intros v Hv.
  pose proof (Int.eqmod_sign_ext 16 (Int.repr v)
    ltac:(change Int.zwordsize with 32; lia)) as [k Hk].
  pose proof (Int.sign_ext_range 16 (Int.repr v)
    ltac:(change Int.zwordsize with 32; lia)) as Hrng.
  change (Zpower.two_p 16) with 65536 in Hk.
  change (Zpower.two_p (16 - 1)) with 32768 in Hrng.
  rewrite Int.unsigned_repr_eq in Hk.
  change Int.modulus with 4294967296 in Hk.
  assert (Hs : Int.signed (Int.sign_ext 16 (Int.repr v)) = v).
  { destruct (Z_le_gt_dec 0 v).
    - rewrite Z.mod_small in Hk by lia. lia.
    - replace (v mod 4294967296) with (v + 4294967296) in Hk.
      + lia.
      + apply (Z.mod_unique v 4294967296 (-1) (v + 4294967296)); lia. }
  rewrite <- (Int.repr_signed (Int.sign_ext 16 (Int.repr v))), Hs.
  reflexivity.
Qed.

Lemma ptrofs_add_2 : forall ofs,
  Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1))) =
  Ptrofs.add ofs (Ptrofs.repr 2).
Proof.
  intro ofs. f_equal.
Qed.

Lemma ptrofs_add_repr_2 : forall ofs k,
  Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr k)) (Ptrofs.repr 2) =
  Ptrofs.add ofs (Ptrofs.repr (k + 2)).
Proof.
  intros ofs k. rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Ltac kill_non_normal_set :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; contradiction
  | H : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; contradiction
  | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; kill_non_normal_set
  end.

Ltac step_seq_pair :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ |- _ => inv H
  end.

Ltac step_seq_set_id id :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence (Sset id _) _) _ _ _ _ |- _ =>
      inv H;
      [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset id _) _ _ _ Out_normal |- _ =>
          inv Hs; inv_eexpr end
      | kill_non_normal_set ]
  end.

Ltac inv_deref_short :=
  match goal with
  | H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv H;
      match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
      inv_eexpr;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd; cbn [typeof tshort tptr tfloat tint access_mode Mptr Archi.ptr64 Mem.loadv] in *; try discriminate end;
      repeat match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end
  end.

Ltac inv_global_ptr :=
  match goal with
  | H : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      inv H;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
      [ rewrite PTree.gempty in *; discriminate
      | match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
          inv Hd; cbn [typeof tshort tptr tfloat tint access_mode Mptr Archi.ptr64 Mem.loadv] in *; try discriminate end;
        repeat match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end ]
  end.

Ltac clean_some :=
  repeat match goal with
  | H : Some _ = Some _ |- _ => inv H
  | H : Vptr _ _ = Vptr _ _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  end.

(* Reusable lemma for executing one `*p++` short-pop pattern:
     t_ptr = p; p = t_ptr + 1; t_val = *t_ptr; dst = (ty)t_val *)
Lemma exec_pop_short_float : forall ge e le m p_id tptr_id tval_id dst_id b ofs v t le' m' out,
  p_id <> tptr_id -> p_id <> tval_id -> p_id <> dst_id ->
  tptr_id <> tval_id -> tptr_id <> dst_id -> tval_id <> dst_id ->
  le ! p_id = Some (Vptr b ofs) ->
  Mem.loadv Mint16signed m (Vptr b ofs) = Some (Vint (Int.repr v)) ->
  -32768 <= v <= 32767 ->
  exec_stmt function_entry2 ge e le m
    (Ssequence
      (Ssequence
        (Sset tptr_id (Etempvar p_id (tptr tshort)))
        (Sset p_id (Ebinop Oadd (Etempvar tptr_id (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort))))
      (Ssequence
        (Sset tval_id (Ederef (Etempvar tptr_id (tptr tshort)) tshort))
        (Sset dst_id (Ecast (Etempvar tval_id tshort) tfloat))))
    t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' = PTree.set dst_id (Vsingle (f32_z v))
         (PTree.set tval_id (Vint (Int.repr v))
           (PTree.set p_id (Vptr b (Ptrofs.add ofs (Ptrofs.repr 2)))
             (PTree.set tptr_id (Vptr b ofs) le))).
Proof.
  intros ge e le m p_id tptr_id tval_id dst_id b ofs v t le' m' out
    H1 H2 H3 H4 H5 H6 Hp Hl Hv Hexec.
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id tptr_id. rewrite Hp in *. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset p_id _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int sizeof] in Hbin;
    simpl in Hbin; inv Hbin end.
  rewrite ptrofs_add_2 in *.
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset tval_id _) _ _ _ _ |- _ =>
    inv Hs; inv_deref_short end.
  rewrite PTree.gso in * by congruence. rewrite PTree.gss in *. clean_some.
  cbn [Mem.loadv] in Hl. rewrite Hl in *. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst_id _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast] in Hc; inv Hc end.
  try (rewrite sign_ext_16_small by lia).
  repeat split; reflexivity.
Qed.

Lemma exec_pop_short_short : forall ge e le m p_id tptr_id tval_id dst_id b ofs v t le' m' out,
  p_id <> tptr_id -> p_id <> tval_id -> p_id <> dst_id ->
  tptr_id <> tval_id -> tptr_id <> dst_id -> tval_id <> dst_id ->
  le ! p_id = Some (Vptr b ofs) ->
  Mem.loadv Mint16signed m (Vptr b ofs) = Some (Vint (Int.repr v)) ->
  -32768 <= v <= 32767 ->
  exec_stmt function_entry2 ge e le m
    (Ssequence
      (Ssequence
        (Sset tptr_id (Etempvar p_id (tptr tshort)))
        (Sset p_id (Ebinop Oadd (Etempvar tptr_id (tptr tshort)) (Econst_int (Int.repr 1) tint) (tptr tshort))))
      (Ssequence
        (Sset tval_id (Ederef (Etempvar tptr_id (tptr tshort)) tshort))
        (Sset dst_id (Ecast (Etempvar tval_id tshort) tshort))))
    t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' = PTree.set dst_id (Vint (Int.repr v))
         (PTree.set tval_id (Vint (Int.repr v))
           (PTree.set p_id (Vptr b (Ptrofs.add ofs (Ptrofs.repr 2)))
             (PTree.set tptr_id (Vptr b ofs) le))).
Proof.
  intros ge e le m p_id tptr_id tval_id dst_id b ofs v t le' m' out
    H1 H2 H3 H4 H5 H6 Hp Hl Hv Hexec.
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id tptr_id. rewrite Hp in *. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset p_id _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int sizeof] in Hbin;
    simpl in Hbin; inv Hbin end.
  rewrite ptrofs_add_2 in *.
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset tval_id _) _ _ _ _ |- _ =>
    inv Hs; inv_deref_short end.
  rewrite PTree.gso in * by congruence. rewrite PTree.gss in *. clean_some.
  cbn [Mem.loadv] in Hl. rewrite Hl in *. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst_id _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast] in Hc; inv Hc end.
  try (rewrite sign_ext_16_small by lia).
  repeat split; reflexivity.
Qed.

Lemma int_neg_11000 : Int.neg (Int.repr 11000) = Int.repr (-11000).
Proof. vm_compute. reflexivity. Qed.

Theorem op_find_water_level_null : forall ge m x z t m' vres,
  env_regions_null ge m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000)).
Proof.
  intros ge m x z t m' vres (b_env & Hsym & Hload) Hfun.
  pose proof (op_find_water_level_readonly _ _ _ _ _ _ Hfun) as [Hm' Ht].
  subst m' t. repeat split; try reflexivity.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_water_level fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_water_level fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_water_level] in Hx end.
  step_seq_set_id SC._waterLevel. cbn [Cop.sem_unary_operation Cop.sem_cast] in *. clean_some.
  step_seq_set_id SC._p. inv_global_ptr. rewrite Hsym in *. clean_some.
  cbn [Mem.loadv] in Hload. rewrite Hload in *. clean_some.
  unfold Vnullptr in *.
  step_seq_pair.
  - match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [Cop.sem_cast typeof tint tptr tvoid] in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn [Archi.ptr64 Cop.sem_cast typeof tint tptr tshort tvoid
           Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp
           Val.cmpu Val.cmpu_bool Int.cmpu Val.of_bool negb] in Hcmp;
      simpl in Hcmp; inv Hcmp end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      cbn [Cop.bool_val tint] in Hbv; try rewrite Int.eq_true in Hbv; simpl in Hbv; inv Hbv end.
    match goal with Hsk : exec_stmt _ _ _ _ _ (if ?c then _ else Sskip) _ _ _ _ |- _ =>
      assert (Hc : c = false) by (vm_compute; reflexivity); rewrite Hc in Hsk; inv Hsk end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hr; inv_eexpr end.
    rewrite PTree.gso in * by discriminate. rewrite PTree.gss in *. clean_some.
    match goal with Hn : Cop.sem_neg _ _ = Some _ |- _ =>
      cbn [Cop.sem_neg Cop.classify_neg tint] in Hn; inv Hn end.
    match goal with Hc : Cop.sem_cast _ tint tfloat _ = Some _ |- _ =>
      cbn [Cop.sem_cast Cop.classify_cast tint tfloat] in Hc; inv Hc end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
      cbn [outcome_result_value fn_return SC.f_find_water_level] in Ho;
      destruct Ho as [_ Hc2]; cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc2; inv Hc2 end.
    unfold f32_z. rewrite int_neg_11000. reflexivity.
  - match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [Cop.sem_cast typeof tint tptr tvoid] in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn [Archi.ptr64 Cop.sem_cast typeof tint tptr tshort tvoid
           Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp
           Val.cmpu Val.cmpu_bool Int.cmpu Val.of_bool negb] in Hcmp;
      simpl in Hcmp; inv Hcmp end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      cbn [Cop.bool_val tint] in Hbv; try rewrite Int.eq_true in Hbv; simpl in Hbv; inv Hbv end.
    match goal with Hsk : exec_stmt _ _ _ _ _ (if ?c then _ else Sskip) _ _ _ _ |- _ =>
      assert (Hc : c = false) by (vm_compute; reflexivity); rewrite Hc in Hsk; inv Hsk end.
    contradiction.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact Operational `eval_funcall` for JRB's 3 Water Boxes             *)
(* ----------------------------------------------------------------------- *)

Definition fwl_loop_body : statement :=
  match fn_body SC.f_find_water_level with
  | Ssequence _ (Ssequence _ (Ssequence (Sifthenelse _ (Ssequence _ (Ssequence _ (Sloop b _))) _) _)) => b
  | _ => Sskip
  end.

Definition fwl_loop_incr : statement :=
  match fn_body SC.f_find_water_level with
  | Ssequence _ (Ssequence _ (Ssequence (Sifthenelse _ (Ssequence _ (Ssequence _ (Sloop _ inc))) _) _)) => inc
  | _ => Sskip
  end.

Lemma negb_int_eq_one_zero : negb (Int.eq Int.one Int.zero) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma negb_int_eq_zero_zero : negb (Int.eq Int.zero Int.zero) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma bool_val_of_bool_tint : forall b0 m b1,
  Cop.bool_val (Val.of_bool b0) tint m = Some b1 -> b1 = b0.
Proof. intros [] m b1 H; unfold Cop.bool_val, Cop.classify_bool, Val.of_bool, Vtrue, Vfalse in H;
  simpl in H; rewrite ?negb_int_eq_one_zero, ?negb_int_eq_zero_zero in H; inv H; reflexivity. Qed.

Lemma sem_cast_of_bool_tbool : forall b0 m v,
  Cop.sem_cast (Val.of_bool b0) tint tbool m = Some v -> v = Val.of_bool b0.
Proof. intros [] m v H; unfold Cop.sem_cast, Cop.classify_cast, Cop.bool_val, Cop.classify_bool,
  Val.of_bool, Vtrue, Vfalse in H; simpl in H;
  rewrite ?negb_int_eq_one_zero, ?negb_int_eq_zero_zero in H; inv H; reflexivity. Qed.

Lemma exec_ite_set_bool : forall ge e le m cond dst e_true b_cond b_true t le' m' out,
  (forall v, eval_expr ge e le m cond v -> v = Val.of_bool b_cond) ->
  typeof cond = tint ->
  (forall v, eval_expr ge e le m e_true v -> v = Val.of_bool b_true) ->
  typeof e_true = tint ->
  exec_stmt function_entry2 ge e le m
    (Sifthenelse cond
       (Sset dst (Ecast e_true tbool))
       (Sset dst (Econst_int (Int.repr 0) tint)))
    t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' = PTree.set dst (Val.of_bool (b_cond && b_true)) le.
Proof.
  intros ge e le m cond dst e_true b_cond b_true t le' m' out Hc Htc He Hte Hexec.
  inv Hexec.
  match goal with H1 : eval_expr _ _ _ _ cond _ |- _ =>
    pose proof (Hc _ H1) as -> end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    rewrite Htc in Hb; pose proof (bool_val_of_bool_tint _ _ _ Hb) as -> end.
  destruct b_cond.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst _) _ _ _ _ |- _ =>
      inv Hs; inv_eexpr end.
    match goal with H2 : eval_expr _ _ _ _ e_true _ |- _ =>
      pose proof (He _ H2) as -> end.
    match goal with Hk : Cop.sem_cast _ _ tbool _ = Some _ |- _ =>
      rewrite Hte in Hk; pose proof (sem_cast_of_bool_tbool _ _ _ Hk) as -> end.
    repeat split; reflexivity.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst _) _ _ _ _ |- _ =>
      inv Hs; inv_eexpr end.
    repeat split; reflexivity.
Qed.

Lemma eval_f32_lt : forall ge e le m a_id b_id a b v,
  le ! a_id = Some (Vsingle a) ->
  le ! b_id = Some (Vsingle b) ->
  eval_expr ge e le m (Ebinop Olt (Etempvar a_id tfloat) (Etempvar b_id tfloat) tint) v ->
  v = Val.of_bool (Float32.cmp Clt a b).
Proof.
  intros ge e le m a_id b_id a b v Ha Hb Hev.
  inv_eexpr. rewrite Ha, Hb in *. clean_some.
  match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp tfloat Val.cmpfs Val.cmpfs_bool] in Hc;
    inv Hc; reflexivity end.
Qed.

Lemma eval_temp_bool : forall ge e le m id b v,
  le ! id = Some (Val.of_bool b) ->
  eval_expr ge e le m (Etempvar id tint) v ->
  v = Val.of_bool b.
Proof.
  intros ge e le m id b v Hid Hev.
  inv_eexpr. rewrite Hid in *. clean_some. reflexivity.
Qed.

Lemma eval_short_lt50 : forall ge e le m id val v,
  le ! id = Some (Vint (Int.repr val)) ->
  -32768 <= val <= 32767 ->
  eval_expr ge e le m (Ebinop Olt (Etempvar id tshort) (Econst_int (Int.repr 50) tint) tint) v ->
  v = Val.of_bool (val <? 50).
Proof.
  intros ge e le m id val v Hid Hv Hev.
  inv_eexpr. rewrite Hid in *. clean_some.
  match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    rename Hc into Hcmp end.
  change (Cop.sem_binary_operation ge Olt (Vint (Int.repr val))
            (typeof (Etempvar id tshort)) (Vint (Int.repr 50))
            (typeof (Econst_int (Int.repr 50) tint)) m)
    with (Some (Val.of_bool (Int.lt (Int.repr val) (Int.repr 50)))) in Hcmp.
  unfold Int.lt in Hcmp.
  rewrite !Int.signed_repr in Hcmp by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  destruct (zlt val 50);
    [assert (Hlt : (val <? 50) = true) by (apply Z.ltb_lt; lia); rewrite Hlt
    | assert (Hlt : (val <? 50) = false) by (apply Z.ltb_ge; lia); rewrite Hlt];
    inv Hcmp; reflexivity.
Qed.

Lemma fwl_loop_one_iter : forall ge e le m b_arr ofs_k x z i n val loX loZ hiX hiZ y t le' m' out,
  le ! SC._x = Some (Vsingle x) ->
  le ! SC._z = Some (Vsingle z) ->
  le ! SC._i = Some (Vint (Int.repr i)) ->
  le ! SC._numRegions = Some (Vint (Int.repr n)) ->
  le ! SC._p = Some (Vptr b_arr ofs_k) ->
  0 <= i < n -> n < 100 ->
  Mem.loadv Mint16signed m (Vptr b_arr ofs_k) = Some (Vint (Int.sign_ext 16 (Int.repr val))) ->
  Mem.loadv Mint16signed m (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 2))) = Some (Vint (Int.sign_ext 16 (Int.repr loX))) ->
  Mem.loadv Mint16signed m (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 4))) = Some (Vint (Int.sign_ext 16 (Int.repr loZ))) ->
  Mem.loadv Mint16signed m (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 6))) = Some (Vint (Int.sign_ext 16 (Int.repr hiX))) ->
  Mem.loadv Mint16signed m (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 8))) = Some (Vint (Int.sign_ext 16 (Int.repr hiZ))) ->
  Mem.loadv Mint16signed m (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 10))) = Some (Vint (Int.sign_ext 16 (Int.repr y))) ->
  -32768 <= val <= 32767 -> -32768 <= loX <= 32767 -> -32768 <= loZ <= 32767 ->
  -32768 <= hiX <= 32767 -> -32768 <= hiZ <= 32767 -> -32768 <= y <= 32767 ->
  exec_stmt function_entry2 ge e le m fwl_loop_body t le' m' out ->
  m' = m /\ t = E0 /\
  let hit :=
    Float32.cmp Clt (f32_z loX) x &&
    Float32.cmp Clt x (f32_z hiX) &&
    Float32.cmp Clt (f32_z loZ) z &&
    Float32.cmp Clt z (f32_z hiZ) &&
    (val <? 50) in
  if hit then
    out = Out_break /\ le' ! SC._waterLevel = Some (Vsingle (f32_z y))
  else
    out = Out_normal /\
    le' ! SC._x = Some (Vsingle x) /\
    le' ! SC._z = Some (Vsingle z) /\
    le' ! SC._i = Some (Vint (Int.repr i)) /\
    le' ! SC._numRegions = Some (Vint (Int.repr n)) /\
    le' ! SC._p = Some (Vptr b_arr (Ptrofs.add ofs_k (Ptrofs.repr 12))) /\
    le' ! SC._waterLevel = le ! SC._waterLevel.
Proof.
  intros ge e le m b_arr ofs_k x z i n val loX loZ hiX hiZ y t le' m' out
    Hx Hz Hi Hn Hp Hin Hn100 Hl0 Hl1 Hl2 Hl3 Hl4 Hl5
    Hv Hlx Hlz Hhx Hhz Hy Hexec.
  rewrite (sign_ext_16_small val Hv) in Hl0.
  rewrite (sign_ext_16_small loX Hlx) in Hl1.
  rewrite (sign_ext_16_small loZ Hlz) in Hl2.
  rewrite (sign_ext_16_small hiX Hhx) in Hl3.
  rewrite (sign_ext_16_small hiZ Hhz) in Hl4.
  rewrite (sign_ext_16_small y Hy) in Hl5.
  assert (Hro : stmt_pure_readonly fwl_loop_body = true) by (vm_compute; reflexivity).
  destruct (exec_stmt_pure_readonly _ _ _ _ _ _ _ _ _ Hexec Hro) as [-> ->].
  split; [reflexivity | split; [reflexivity |]].
  unfold fwl_loop_body in Hexec; cbn [fn_body SC.f_find_water_level] in Hexec.
  (* Helper to evaluate `if (i < numRegions) skip else break` *)
  assert (Hcmp_in : forall v b,
    Cop.sem_binary_operation ge Olt (Vint (Int.repr i)) tint (Vint (Int.repr n)) tint m = Some v ->
    Cop.bool_val v tint m = Some b -> b = true).
  { intros v b Hc Hb.
    change (Cop.sem_binary_operation ge Olt (Vint (Int.repr i)) tint (Vint (Int.repr n)) tint m)
      with (Some (Val.of_bool (Int.lt (Int.repr i) (Int.repr n)))) in Hc.
    unfold Int.lt in Hc.
    rewrite !Int.signed_repr in Hc by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    destruct (zlt i n); [| lia]. inv Hc.
    exact (bool_val_of_bool_tint true m b Hb). }
  (* 1. if (i < numRegions) skip else break *)
  step_seq_pair.
  2:{ match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hi0; inv_eexpr end.
      rewrite Hi, Hn in *. clean_some.
      match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _,
                      Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (Hcmp_in _ _ Hc Hb) as -> end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      contradiction. }
  match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
    inv Hi0; inv_eexpr end.
  rewrite Hi, Hn in *. clean_some.
  match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _,
                  Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (Hcmp_in _ _ Hc Hb) as -> end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  (* Helper tactic to pop 1 short *)
  Ltac pop_s Hlem Hld Hbd :=
    match goal with
    | H : exec_stmt _ _ _ _ _ (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
        inv H;
        [ match goal with
          | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
              eapply Hlem in Ha;
              [ idtac
              | discriminate | discriminate | discriminate
              | discriminate | discriminate | discriminate
              | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); (reflexivity || eassumption)
              | exact Hld | exact Hbd ];
              destruct Ha as [_ [? [? ?]]]; subst
          end
        | match goal with
          | Ha : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
              eapply Hlem in Ha;
              [ idtac
              | discriminate | discriminate | discriminate
              | discriminate | discriminate | discriminate
              | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); (reflexivity || eassumption)
              | exact Hld | exact Hbd ];
              destruct Ha as [Hout_n _]; rewrite Hout_n in *; contradiction
          end ]
    end.
  (* Pop val, loX, loZ, hiX, hiZ *)
  pop_s exec_pop_short_short Hl0 Hv.
  pop_s exec_pop_short_float Hl1 Hlx.
  rewrite ptrofs_add_repr_2 in *.
  pop_s exec_pop_short_float Hl2 Hlz.
  rewrite ptrofs_add_repr_2 in *.
  pop_s exec_pop_short_float Hl3 Hhx.
  rewrite ptrofs_add_repr_2 in *.
  pop_s exec_pop_short_float Hl4 Hhz.
  rewrite ptrofs_add_repr_2 in *.
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence ?Hcond ?Hbr) ?Hpinc) _ _ _ _ |- _ =>
      set (s_cond := Hcond) in H; set (s_br := Hbr) in H; set (s_pinc := Hpinc) in H
  end.
  assert (Hcond_step : forall lec0 mc0 tc0 lec1 mc1 outc1,
    lec0 ! SC._x = Some (Vsingle x) ->
    lec0 ! SC._z = Some (Vsingle z) ->
    lec0 ! SC._loX = Some (Vsingle (f32_z loX)) ->
    lec0 ! SC._hiX = Some (Vsingle (f32_z hiX)) ->
    lec0 ! SC._loZ = Some (Vsingle (f32_z loZ)) ->
    lec0 ! SC._hiZ = Some (Vsingle (f32_z hiZ)) ->
    lec0 ! SC._val = Some (Vint (Int.repr val)) ->
    exec_stmt function_entry2 ge e lec0 mc0 s_cond tc0 lec1 mc1 outc1 ->
    outc1 = Out_normal /\ mc1 = mc0 /\ tc0 = E0 /\
    lec1 ! SC._t'10 = Some (Val.of_bool (Float32.cmp Clt (f32_z loX) x &&
                                         Float32.cmp Clt x (f32_z hiX) &&
                                         Float32.cmp Clt (f32_z loZ) z &&
                                         Float32.cmp Clt z (f32_z hiZ) &&
                                         (val <? 50))) /\
    (forall id, id <> SC._t'7 -> id <> SC._t'8 -> id <> SC._t'9 -> id <> SC._t'10 ->
      lec1 ! id = lec0 ! id)).
  { intros lec0 mc0 tc0 lec1 mc1 outc1 Hx0 Hz0 Hlx0 Hhx0 Hlz0 Hhz0 Hval0 Hc.
    unfold s_cond in Hc.
    (* Peel the 4 nested sequences directly with exec_ite_set_bool *)
    step_seq_pair.
    2:{ step_seq_pair.
        - match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
            inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
              destruct bb; inv Hs; contradiction end end.
        - step_seq_pair.
          + match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'8 _) _) _ _ _ _ |- _ =>
              inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                destruct bb; inv Hs; contradiction end end.
          + match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
              inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                destruct bb; inv Hs; contradiction end end. }
    step_seq_pair.
    2:{ step_seq_pair.
        - match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'8 _) _) _ _ _ _ |- _ =>
            inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
              destruct bb; inv Hs; contradiction end end.
        - match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
            inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
              destruct bb; inv Hs; contradiction end end. }
    step_seq_pair.
    2:{ match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
          inv Hx; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; inv Hs; contradiction end end. }
    (* Step 1: _t'7 *)
    match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
      eapply exec_ite_set_bool in Hx;
      [ idtac
      | intros v Hev; exact (eval_f32_lt _ _ _ _ _ _ _ _ v Hlx0 Hx0 Hev)
      | reflexivity
      | intros v Hev; exact (eval_f32_lt _ _ _ _ _ _ _ _ v Hx0 Hhx0 Hev)
      | reflexivity ];
      destruct Hx as (_ & -> & -> & ->) end.
    (* Step 2: _t'8 *)
    match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'8 _) _) _ _ _ _ |- _ =>
      eapply exec_ite_set_bool in Hx;
      [ idtac
      | intros v Hev; eapply eval_temp_bool in Hev; [exact Hev | rewrite PTree.gss; reflexivity]
      | reflexivity
      | intros v Hev; eapply eval_f32_lt in Hev; [exact Hev | rewrite PTree.gso by discriminate; exact Hlz0 | rewrite PTree.gso by discriminate; exact Hz0]
      | reflexivity ];
      destruct Hx as (_ & -> & -> & ->) end.
    (* Step 3: _t'9 *)
    match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
      eapply exec_ite_set_bool in Hx;
      [ idtac
      | intros v Hev; eapply eval_temp_bool in Hev; [exact Hev | rewrite PTree.gss; reflexivity]
      | reflexivity
      | intros v Hev; eapply eval_f32_lt in Hev; [exact Hev | rewrite !PTree.gso by discriminate; exact Hz0 | rewrite !PTree.gso by discriminate; exact Hhz0]
      | reflexivity ];
      destruct Hx as (_ & -> & -> & ->) end.
    (* Step 4: _t'10 *)
    match goal with Hx : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'10 _) _) _ _ _ _ |- _ =>
      eapply exec_ite_set_bool in Hx;
      [ idtac
      | intros v Hev; eapply eval_temp_bool in Hev; [exact Hev | rewrite PTree.gss; reflexivity]
      | reflexivity
      | intros v Hev; eapply eval_short_lt50 in Hev; [exact Hev | rewrite !PTree.gso by discriminate; exact Hval0 | exact Hv]
      | reflexivity ];
      destruct Hx as (-> & -> & -> & ->) end.
    repeat split; try reflexivity.
    - rewrite PTree.gss. reflexivity.
    - intros id Hn7 Hn8 Hn9 Hn10. rewrite !PTree.gso by auto. reflexivity. }
  Ltac apply_cond_step Hcond_step sc :=
    match goal with
    | Hc : exec_stmt _ _ _ _ _ sc _ _ _ _ |- _ =>
        eapply Hcond_step in Hc;
        [ idtac
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); eassumption
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); eassumption
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity ]
    end.
  (* Now dispatch on whether hit = true or false *)
  step_seq_pair.
  - (* Ssequence (s_cond; s_br) finished Out_normal -> hit must be false! *)
    step_seq_pair; [| contradiction].
    apply_cond_step Hcond_step s_cond.
    match goal with Hc : _ /\ _ /\ _ /\ _ /\ _ |- _ => destruct Hc as (_ & -> & -> & Ht10 & Hpres) end.
    unfold s_br, s_pinc in *.
    match goal with
    | Hb : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'10 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hb; inv_eexpr; rewrite Ht10 in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end;
        destruct (Float32.cmp Clt (f32_z loX) x && Float32.cmp Clt x (f32_z hiX) &&
                  Float32.cmp Clt (f32_z loZ) z && Float32.cmp Clt z (f32_z hiZ) && (val <? 50)) eqn:Ehit;
        [ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ Out_normal |- _ =>
            inv Hs; [match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbr end
                    | contradiction] end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ]
    end.
    (* Execute p = p + 1 *)
    match goal with
    | Hpinc : exec_stmt _ _ _ _ _ (Sset SC._p _) _ _ _ _ |- _ =>
        inv Hpinc; inv_eexpr;
        rewrite Hpres in * by discriminate;
        repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate));
        clean_some;
        match goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
          cbn [Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int sizeof] in Hbin;
          simpl in Hbin; inv Hbin end;
        rewrite ptrofs_add_2, ptrofs_add_repr_2 in *
    end.
    repeat split; try reflexivity;
      try (rewrite PTree.gss; reflexivity);
      try (rewrite PTree.gso by discriminate);
      try (rewrite Hpres by discriminate);
      repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); assumption || reflexivity.
  - (* Ssequence (s_cond; s_br) finished non-normal -> hit must be true & Out_break! *)
    step_seq_pair.
    + apply_cond_step Hcond_step s_cond.
      match goal with Hc : _ /\ _ /\ _ /\ _ /\ _ |- _ => destruct Hc as (_ & -> & -> & Ht10 & Hpres) end.
      unfold s_br in *.
      match goal with
      | Hb : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'10 tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hb; inv_eexpr; rewrite Ht10 in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end;
          destruct (Float32.cmp Clt (f32_z loX) x && Float32.cmp Clt x (f32_z hiX) &&
                    Float32.cmp Clt (f32_z loZ) z && Float32.cmp Clt z (f32_z hiZ) && (val <? 50)) eqn:Ehit;
          [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end]
      end.
      (* Load *p = y and Sbreak *)
      step_seq_pair; [| kill_non_normal_set].
      step_seq_pair; [| kill_non_normal_set].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'11 _) _ _ _ _ |- _ =>
        inv Hs; inv_deref_short end.
      rewrite Hpres in * by discriminate.
      repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
      clean_some.
      replace (2 + 2 + 2 + 2 + 2) with 10 in * by lia.
      cbn [Mem.loadv] in Hl5. rewrite Hl5 in *. clean_some.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._waterLevel _) _ _ _ _ |- _ =>
        inv Hs; inv_eexpr end.
      rewrite PTree.gss in *. clean_some.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast tshort tfloat] in Hc; inv Hc end.
      match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
      split; [reflexivity | rewrite PTree.gss; reflexivity].
    + apply_cond_step Hcond_step s_cond.
      match goal with Hc : ?o = Out_normal /\ _ |- _ => destruct Hc as [Hout_n _]; rewrite Hout_n in *; contradiction end.
Qed.

Lemma fwl_loop_exit_ge : forall ge e le m i n t le' m' out,
  le ! SC._i = Some (Vint (Int.repr i)) ->
  le ! SC._numRegions = Some (Vint (Int.repr n)) ->
  0 <= n <= i -> i < 100 ->
  exec_stmt function_entry2 ge e le m fwl_loop_body t le' m' out ->
  out = Out_break /\ le' = le /\ m' = m /\ t = E0.
Proof.
  intros ge e le m i n t le' m' out Hi Hn Hge Hi100 Hexec.
  unfold fwl_loop_body in Hexec; cbn [fn_body SC.f_find_water_level] in Hexec.
  assert (Hcmp_ge : forall v b,
    Cop.sem_binary_operation ge Olt (Vint (Int.repr i)) tint (Vint (Int.repr n)) tint m = Some v ->
    Cop.bool_val v tint m = Some b -> b = false).
  { intros v b Hc Hb.
    change (Cop.sem_binary_operation ge Olt (Vint (Int.repr i)) tint (Vint (Int.repr n)) tint m)
      with (Some (Val.of_bool (Int.lt (Int.repr i) (Int.repr n)))) in Hc.
    unfold Int.lt in Hc.
    rewrite !Int.signed_repr in Hc by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    destruct (zlt i n); [lia |]. inv Hc.
    exact (bool_val_of_bool_tint false m b Hb). }
  step_seq_pair.
  - match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi0; inv_eexpr end.
    rewrite Hi, Hn in *. clean_some.
    match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _,
                    Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (Hcmp_ge _ _ Hc Hb) as -> end.
    match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbr end.
  - match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi0; inv_eexpr end.
    rewrite Hi, Hn in *. clean_some.
    match goal with Hc : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _,
                    Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (Hcmp_ge _ _ Hc Hb) as -> end.
    match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
    repeat split; reflexivity.
Qed.

Lemma fwl_incr_step : forall ge e le m i t le' m' out,
  le ! SC._i = Some (Vint (Int.repr i)) ->
  0 <= i < 100 ->
  exec_stmt function_entry2 ge e le m fwl_loop_incr t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' = PTree.set SC._i (Vint (Int.repr (i + 1))) le.
Proof.
  intros ge e le m i t le' m' out Hi Hbd Hexec.
  unfold fwl_loop_incr in Hexec; cbn [fn_body SC.f_find_water_level] in Hexec.
  inv Hexec. inv_eexpr. rewrite Hi in *. clean_some.
  match goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ ?m0 = Some _ |- _ =>
    change (Cop.sem_binary_operation ge Oadd (Vint (Int.repr i))
              (typeof (Etempvar SC._i tint)) (Vint (Int.repr 1))
              (typeof (Econst_int (Int.repr 1) tint)) m0)
      with (Some (Vint (Int.add (Int.repr i) (Int.repr 1)))) in Hbin;
    inv Hbin end.
  rewrite Int.add_signed.
  rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  repeat split; reflexivity.
Qed.

Lemma fwl_loop_jrb_3boxes : forall ge e le0 m b_arr ofs_arr x z t le' m' out,
  le0 ! SC._x = Some (Vsingle x) ->
  le0 ! SC._z = Some (Vsingle z) ->
  le0 ! SC._i = Some (Vint (Int.repr 0)) ->
  le0 ! SC._numRegions = Some (Vint (Int.repr 3)) ->
  le0 ! SC._p = Some (Vptr b_arr (Ptrofs.add ofs_arr (Ptrofs.repr 2))) ->
  le0 ! SC._waterLevel = Some (Vsingle (f32_z (-11000))) ->
  shorts_at m b_arr ofs_arr jrb_env_shorts ->
  exec_stmt function_entry2 ge e le0 m (Sloop fwl_loop_body fwl_loop_incr) t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' ! SC._waterLevel = Some (Vsingle (jrb_water_level_f32 x z)).
Proof.
  intros ge e le0 m b_arr ofs_arr x z t le' m' out Hx0 Hz0 Hi0 Hn0 Hp0 Hwl0 Hsh Hloop.
  assert (Hro_l : stmt_pure_readonly (Sloop fwl_loop_body fwl_loop_incr) = true) by (vm_compute; reflexivity).
  destruct (exec_stmt_pure_readonly _ _ _ _ _ _ _ _ _ Hloop Hro_l) as [-> ->].
  assert (Hnr_b : stmt_no_return fwl_loop_body = true) by (vm_compute; reflexivity).
  assert (Hnr_i : stmt_no_return fwl_loop_incr = true) by (vm_compute; reflexivity).
  pose proof (exec_sloop_no_return_normal _ _ _ _ _ _ _ _ _ _ Hloop Hnr_b Hnr_i) as ->.
  repeat split; try reflexivity.
  (* Extract shorts 1..18 from Hsh *)
  pose proof (Hsh 1%nat 0 eq_refl) as Hs1.
  pose proof (Hsh 2%nat (-6304) eq_refl) as Hs2.
  pose proof (Hsh 3%nat (-669) eq_refl) as Hs3.
  pose proof (Hsh 4%nat 7992 eq_refl) as Hs4.
  pose proof (Hsh 5%nat 7814 eq_refl) as Hs5.
  pose proof (Hsh 6%nat 1024 eq_refl) as Hs6.
  pose proof (Hsh 7%nat 1 eq_refl) as Hs7.
  pose proof (Hsh 8%nat 4433 eq_refl) as Hs8.
  pose proof (Hsh 9%nat (-4253) eq_refl) as Hs9.
  pose proof (Hsh 10%nat 5969 eq_refl) as Hs10.
  pose proof (Hsh 11%nat (-669) eq_refl) as Hs11.
  pose proof (Hsh 12%nat (-3016) eq_refl) as Hs12.
  pose proof (Hsh 13%nat 51 eq_refl) as Hs13.
  pose proof (Hsh 14%nat (-7818) eq_refl) as Hs14.
  pose proof (Hsh 15%nat (-1125) eq_refl) as Hs15.
  pose proof (Hsh 16%nat 9055 eq_refl) as Hs16.
  pose proof (Hsh 17%nat 7814 eq_refl) as Hs17.
  pose proof (Hsh 18%nat 1229 eq_refl) as Hs18.
  cbn [Z.of_nat Z.mul] in Hs1, Hs2, Hs3, Hs4, Hs5, Hs6, Hs7, Hs8, Hs9, Hs10, Hs11, Hs12, Hs13, Hs14, Hs15, Hs16, Hs17, Hs18.
  assert (Hadd : forall k d, Ptrofs.add (Ptrofs.add ofs_arr (Ptrofs.repr k)) (Ptrofs.repr d) =
                             Ptrofs.add ofs_arr (Ptrofs.repr (k + d))).
  { intros k d. rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.add.
    apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. }
  (* Helper to step one iteration of Sloop given fwl_loop_one_iter *)
  Ltac step_iter Hloop_h i_v val_v loX_v loZ_v hiX_v hiZ_v y_v Hx_h Hz_h Hi_h Hn_h Hp_h H0 H1 H2 H3 H4 H5 Hadd Hres_out :=
    inv Hloop_h;
    match goal with
    | Hb1 : exec_stmt _ _ _ _ _ fwl_loop_body _ _ _ _ |- _ =>
        eapply (fwl_loop_one_iter _ _ _ _ _ _ _ _ i_v 3 val_v loX_v loZ_v hiX_v hiZ_v y_v) in Hb1;
        [ idtac
        | exact Hx_h | exact Hz_h | exact Hi_h | exact Hn_h | exact Hp_h
        | lia | lia
        | exact H0 | rewrite Hadd; exact H1 | rewrite Hadd; exact H2
        | rewrite Hadd; exact H3 | rewrite Hadd; exact H4 | rewrite Hadd; exact H5
        | lia | lia | lia | lia | lia | lia ];
        destruct Hb1 as (? & ? & Hres_out); subst
    end.
  (* Iteration 0: Box 0 *)
  unfold jrb_water_level_f32, jrb_in_box0_f32.
  step_iter Hloop 0 0 (-6304) (-669) 7992 7814 1024 Hx0 Hz0 Hi0 Hn0 Hp0 Hs1 Hs2 Hs3 Hs4 Hs5 Hs6 Hadd Hres0.
  - cbn [Z.ltb] in Hres0. rewrite Bool.andb_true_r in Hres0.
    destruct (Float32.cmp Clt (f32_z (-6304)) x && Float32.cmp Clt x (f32_z 7992) &&
              Float32.cmp Clt (f32_z (-669)) z && Float32.cmp Clt z (f32_z 7814));
      [destruct Hres0 as [_ Hwl]; exact Hwl
      | destruct Hres0 as [-> _]; match goal with H : out_break_or_return _ _ |- _ => inv H end].
  - cbn [Z.ltb] in Hres0. rewrite Bool.andb_true_r in Hres0.
    destruct (Float32.cmp Clt (f32_z (-6304)) x && Float32.cmp Clt x (f32_z 7992) &&
              Float32.cmp Clt (f32_z (-669)) z && Float32.cmp Clt z (f32_z 7814));
      [destruct Hres0 as [-> _]; match goal with H : out_normal_or_continue _ |- _ => inv H end
      | destruct Hres0 as [_ (_ & _ & Hi1 & _)];
        match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
          destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi1 ltac:(lia) Hinc) as [-> _];
          match goal with H : out_break_or_return _ _ |- _ => inv H end end].
  - cbn [Z.ltb] in Hres0. rewrite Bool.andb_true_r in Hres0.
    destruct (Float32.cmp Clt (f32_z (-6304)) x && Float32.cmp Clt x (f32_z 7992) &&
              Float32.cmp Clt (f32_z (-669)) z && Float32.cmp Clt z (f32_z 7814));
      [destruct Hres0 as [-> _]; match goal with H : out_normal_or_continue _ |- _ => inv H end |].
    destruct Hres0 as [_ (Hx1 & Hz1 & Hi1 & Hn1 & Hp1 & Hwl1)].
    rewrite Hadd in Hp1. cbn [Z.add] in Hp1.
    match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
      destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi1 ltac:(lia) Hinc) as (_ & -> & -> & ->) end.
    cbn [Z.add] in *.
    match goal with Hnext : exec_stmt _ _ _ ?leA _ (Sloop fwl_loop_body fwl_loop_incr) _ _ _ _ |- _ =>
      rename Hnext into Hloop1;
      assert (Hx1' : leA ! SC._x = Some (Vsingle x)) by (rewrite PTree.gso by discriminate; exact Hx1);
      assert (Hz1' : leA ! SC._z = Some (Vsingle z)) by (rewrite PTree.gso by discriminate; exact Hz1);
      assert (Hi1' : leA ! SC._i = Some (Vint (Int.repr 1))) by (rewrite PTree.gss; reflexivity);
      assert (Hn1' : leA ! SC._numRegions = Some (Vint (Int.repr 3))) by (rewrite PTree.gso by discriminate; exact Hn1);
      assert (Hp1' : leA ! SC._p = Some (Vptr b_arr (Ptrofs.add ofs_arr (Ptrofs.repr 14)))) by (rewrite PTree.gso by discriminate; exact Hp1) end.
    (* Iteration 1: Box 1 *)
    unfold jrb_in_box1_f32.
    step_iter Hloop1 1 1 4433 (-4253) 5969 (-669) (-3016) Hx1' Hz1' Hi1' Hn1' Hp1' Hs7 Hs8 Hs9 Hs10 Hs11 Hs12 Hadd Hres1.
    + cbn [Z.ltb] in Hres1. rewrite Bool.andb_true_r in Hres1.
      destruct (Float32.cmp Clt (f32_z 4433) x && Float32.cmp Clt x (f32_z 5969) &&
                Float32.cmp Clt (f32_z (-4253)) z && Float32.cmp Clt z (f32_z (-669)));
        [destruct Hres1 as [_ Hwl]; exact Hwl
        | destruct Hres1 as [-> _]; match goal with H : out_break_or_return _ _ |- _ => inv H end].
    + cbn [Z.ltb] in Hres1. rewrite Bool.andb_true_r in Hres1.
      destruct (Float32.cmp Clt (f32_z 4433) x && Float32.cmp Clt x (f32_z 5969) &&
                Float32.cmp Clt (f32_z (-4253)) z && Float32.cmp Clt z (f32_z (-669)));
        [destruct Hres1 as [-> _]; match goal with H : out_normal_or_continue _ |- _ => inv H end
        | destruct Hres1 as [_ (_ & _ & Hi2 & _)];
          match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
            destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi2 ltac:(lia) Hinc) as [-> _];
            match goal with H : out_break_or_return _ _ |- _ => inv H end end].
    + cbn [Z.ltb] in Hres1. rewrite Bool.andb_true_r in Hres1.
      destruct (Float32.cmp Clt (f32_z 4433) x && Float32.cmp Clt x (f32_z 5969) &&
                Float32.cmp Clt (f32_z (-4253)) z && Float32.cmp Clt z (f32_z (-669)));
        [destruct Hres1 as [-> _]; match goal with H : out_normal_or_continue _ |- _ => inv H end |].
      destruct Hres1 as [_ (Hx2 & Hz2 & Hi2 & Hn2 & Hp2 & Hwl2)].
      rewrite Hadd in Hp2. cbn [Z.add] in Hp2.
      match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
        destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi2 ltac:(lia) Hinc) as (_ & -> & -> & ->) end.
      cbn [Z.add] in *.
      match goal with Hnext : exec_stmt _ _ _ ?leB _ (Sloop fwl_loop_body fwl_loop_incr) _ _ _ _ |- _ =>
        rename Hnext into Hloop2;
        assert (Hx2' : leB ! SC._x = Some (Vsingle x)) by (rewrite PTree.gso by discriminate; exact Hx2);
        assert (Hz2' : leB ! SC._z = Some (Vsingle z)) by (rewrite PTree.gso by discriminate; exact Hz2);
        assert (Hi2' : leB ! SC._i = Some (Vint (Int.repr 2))) by (rewrite PTree.gss; reflexivity);
        assert (Hn2' : leB ! SC._numRegions = Some (Vint (Int.repr 3))) by (rewrite PTree.gso by discriminate; exact Hn2);
        assert (Hp2' : leB ! SC._p = Some (Vptr b_arr (Ptrofs.add ofs_arr (Ptrofs.repr 26)))) by (rewrite PTree.gso by discriminate; exact Hp2) end.
      (* Iteration 2: Box 51 (val = 51 >= 50 -> hit is ALWAYS false!) *)
      step_iter Hloop2 2 51 (-7818) (-1125) 9055 7814 1229 Hx2' Hz2' Hi2' Hn2' Hp2' Hs13 Hs14 Hs15 Hs16 Hs17 Hs18 Hadd Hres2.
      * cbn [Z.ltb] in Hres2. rewrite Bool.andb_false_r in Hres2.
        destruct Hres2 as [-> _]. match goal with H : out_break_or_return _ _ |- _ => inv H end.
      * cbn [Z.ltb] in Hres2. rewrite Bool.andb_false_r in Hres2.
        destruct Hres2 as [_ (_ & _ & Hi3 & _)].
        match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
          destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi3 ltac:(lia) Hinc) as [-> _];
          match goal with H : out_break_or_return _ _ |- _ => inv H end end.
      * cbn [Z.ltb] in Hres2. rewrite Bool.andb_false_r in Hres2.
        destruct Hres2 as [_ (_ & _ & Hi3 & Hn3 & _ & Hwl3)].
        match goal with Hinc : exec_stmt _ _ _ _ _ fwl_loop_incr _ _ _ _ |- _ =>
          destruct (fwl_incr_step _ _ _ _ _ _ _ _ _ Hi3 ltac:(lia) Hinc) as (_ & -> & -> & ->) end.
        cbn [Z.add] in *.
        (* Iteration 3: i = 3 >= 3 -> exits immediately with Out_break! *)
        match goal with Hnext : exec_stmt _ _ _ _ _ (Sloop fwl_loop_body fwl_loop_incr) _ _ _ _ |- _ =>
          inv Hnext end;
        match goal with Hb3 : exec_stmt _ _ _ _ _ fwl_loop_body _ _ _ _ |- _ =>
          eapply fwl_loop_exit_ge in Hb3;
          [ idtac | rewrite PTree.gss; reflexivity | rewrite PTree.gso by discriminate; exact Hn3 | lia | lia ];
          destruct Hb3 as (Ho3 & Hle3 & _ & _) end;
        [ subst le'; rewrite PTree.gso by discriminate; rewrite Hwl3;
          rewrite PTree.gso by discriminate; rewrite Hwl2;
          rewrite PTree.gso by discriminate; rewrite Hwl1; exact Hwl0
        | subst; match goal with H : out_normal_or_continue _ |- _ => inv H end
        | subst; match goal with H : out_normal_or_continue _ |- _ => inv H end ].
Qed.

Lemma ptr_ne_null_true : forall ge m b ofs v bv,
  Cop.sem_binary_operation ge One (Vptr b ofs) (tptr tshort) (Vint (Int.repr 0)) (tptr tvoid) m = Some v ->
  Cop.bool_val v tint m = Some bv ->
  bv = true.
Proof.
  intros ge m b ofs v bv Hcmp Hbv.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp,
    Cop.cmp_ptr, Val.cmpu, Val.cmpu_bool in Hcmp.
  simpl in Hcmp.
  destruct Archi.ptr64; [discriminate |].
  destruct (Int.eq (Int.repr 0) Int.zero &&
            (Mem.valid_pointer m b (Ptrofs.unsigned ofs)
             || Mem.valid_pointer m b (Ptrofs.unsigned ofs - 1))); [| discriminate].
  simpl in Hcmp; inv Hcmp.
  exact (bool_val_of_bool_tint true m bv Hbv).
Qed.

(** FULL operational `ClightBigstep.eval_funcall` soundness of `f_find_water_level`
    on JRB Area 1's exact 3-water-box `gEnvironmentRegions` array! *)
Theorem op_find_water_level_jrb_exact : forall ge m x z t m' vres,
  jrb_env_regions_in_mem ge m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (jrb_water_level_f32 x z).
Proof.
  intros ge m x z t m' vres (b_env & b_arr & ofs_arr & Hsym & Hload & Hsh) Hfun.
  pose proof (op_find_water_level_readonly _ _ _ _ _ _ Hfun) as [Hm' Ht].
  subst m' t. repeat split; try reflexivity.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_water_level fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_water_level fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_water_level] in Hx end.
  (* waterLevel = -11000.0f *)
  step_seq_set_id SC._waterLevel.
  match goal with Hn : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hn; inv Hn end.
  match goal with Hc : Cop.sem_cast _ _ tfloat _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  (* p = gEnvironmentRegions *)
  step_seq_set_id SC._p. inv_global_ptr. rewrite Hsym in *. clean_some.
  cbn [Mem.loadv] in Hload. rewrite Hload in *. clean_some.
  (* Helper: pop numRegions = 3 and i = 0 then execute Sloop *)
  pose proof (Hsh 0%nat 3 eq_refl) as Hs0. rewrite Ptrofs.add_zero in Hs0.
  rewrite sign_ext_16_small in Hs0 by lia.
  step_seq_pair.
  - (* Sifthenelse finished Out_normal *)
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hi; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
      cbn [Cop.sem_cast Cop.classify_cast typeof tint tptr tvoid] in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _,
                    Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      rename Hcmp into Hcmp_p; rename Hbv into Hbv_p end.
    cbn [typeof tptr tshort tvoid tint Cop.sem_cast Cop.classify_cast] in Hcmp_p, Hbv_p.
    pose proof (ptr_ne_null_true _ _ _ _ _ _ Hcmp_p Hbv_p) as ->.
    (* Pop numRegions = *p++ = 3 *)
    step_seq_pair; [| kill_non_normal_set].
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'1 _) _) _) _ _ _ _ |- _ =>
      inv H; [| kill_non_normal_set] end.
    step_seq_set_id SC._t'1. rewrite PTree.gss in *. clean_some.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._p _) _ _ _ _ |- _ =>
      inv Hs; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    match goal with Hbin : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn [Cop.sem_binary_operation Cop.sem_add Cop.sem_add_ptr_int sizeof] in Hbin;
      simpl in Hbin; inv Hbin end.
    rewrite ptrofs_add_2 in *.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numRegions _) _ _ _ _ |- _ =>
      inv Hs; inv_deref_short end.
    rewrite PTree.gso in * by discriminate. rewrite PTree.gss in *. clean_some.
    cbn [Mem.loadv] in Hs0. rewrite Hs0 in *. clean_some.
    (* i = 0 *)
    step_seq_set_id SC._i.
    (* Sloop *)
    match goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
      change (Sloop _ _) with (Sloop fwl_loop_body fwl_loop_incr) in Hl;
      eapply fwl_loop_jrb_3boxes in Hl;
      [ idtac
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
      | rewrite PTree.gss; reflexivity
      | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
      | rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); unfold f32_z; rewrite int_neg_11000; reflexivity
      | exact Hsh ];
      destruct Hl as (_ & -> & -> & Hwl_res) end.
    (* return waterLevel *)
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hr; inv_eexpr end.
    rewrite Hwl_res in *. clean_some.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
      cbn [outcome_result_value fn_return SC.f_find_water_level] in Ho;
      destruct Ho as [_ Hc2]; cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc2; inv Hc2 end.
    reflexivity.
  - (* Sifthenelse cannot exit non-normal because body has no Sreturn *)
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      inv Hi; inv_eexpr end.
    match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else Sskip) _ _ _ _ |- _ =>
      destruct bb; [| inv Hb; contradiction] end.
    step_seq_pair; [| kill_non_normal_set].
    step_seq_pair; [| kill_non_normal_set].
    match goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
      assert (Hnr_b : stmt_no_return fwl_loop_body = true) by (vm_compute; reflexivity);
      assert (Hnr_i : stmt_no_return fwl_loop_incr = true) by (vm_compute; reflexivity);
      change (Sloop _ _) with (Sloop fwl_loop_body fwl_loop_incr) in Hl;
      pose proof (exec_sloop_no_return_normal _ _ _ _ _ _ _ _ _ _ Hl Hnr_b Hnr_i);
      contradiction end.
Qed.

(** Corollary: Exact `z = -669.0f` dead plane between Box 0 (`z > -669`) and Box 1 (`z < -669`)! *)
Corollary op_find_water_level_jrb_seam_neg669 : forall ge m x t m' vres,
  jrb_env_regions_in_mem ge m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle (f32_z (-669))] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000)).
Proof.
  intros ge m x t m' vres Henv Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as [-> [-> ->]].
  repeat split; try reflexivity. f_equal.
  unfold jrb_water_level_f32, jrb_in_box0_f32, jrb_in_box1_f32.
  assert (Hlt : Float32.cmp Clt (f32_z (-669)) (f32_z (-669)) = false) by (vm_compute; reflexivity).
  rewrite Hlt, !Bool.andb_false_r, Bool.andb_false_l. reflexivity.
Qed.

(** Corollary: Box 51 (`val = 51 >= 50`, `Y = 1229`) is ignored over the Ocean Cave! *)
Corollary op_find_water_level_jrb_box51_ignored : forall ge m t m' vres,
  jrb_env_regions_in_mem ge m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle (f32_z (-1800)); Vsingle (f32_z (-1700))] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000)).
Proof.
  intros ge m t m' vres Henv Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as [-> [-> ->]].
  split; [reflexivity | split; [reflexivity | f_equal; vm_compute; reflexivity]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Operational `eval_funcall` for `f_find_floor_from_list` & OOB Floor  *)
(* ----------------------------------------------------------------------- *)

(** Reachability of a `Surface*` along a `SurfaceNode` linked list in memory. *)
Inductive on_list (m : mem) : val -> val -> Prop :=
  | ol_here : forall bn on s,
      Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_SURF))) = Some s ->
      on_list m (Vptr bn on) s
  | ol_next : forall bn on nx s,
      Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx ->
      on_list m nx s ->
      on_list m (Vptr bn on) s.

Lemma not_on_list_null : forall m s, ~ on_list m Vnullptr s.
Proof. intros m s H. inv H. Qed.

(** Pure read-only + temp-preservation + outcome-class checker for straight-line
    filter prefixes (`Sskip`, `Sset`, `Ssequence`, `Sifthenelse`, `Scontinue`). *)
Fixpoint stmt_filter_prefix (keep : ident -> bool) (s : statement) : bool :=
  match s with
  | Sskip | Scontinue => true
  | Sset id _ => negb (keep id)
  | Ssequence s1 s2 => stmt_filter_prefix keep s1 && stmt_filter_prefix keep s2
  | Sifthenelse _ s1 s2 => stmt_filter_prefix keep s1 && stmt_filter_prefix keep s2
  | _ => false
  end.

Lemma exec_stmt_filter_prefix : forall keep ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  stmt_filter_prefix keep s = true ->
  m' = m /\ t = E0 /\
  (out = Out_normal \/ out = Out_continue) /\
  (forall id, keep id = true -> le' ! id = le ! id).
Proof.
  intros keep ge e le m s t le' m' out Hexec.
  induction Hexec; intros Hfp; simpl in Hfp; try discriminate.
  - repeat split; auto.
  - repeat split; auto.
    intros id0 Hk. rewrite PTree.gso; [reflexivity |].
    intro Heq. subst id0. rewrite Hk in Hfp. discriminate.
  - apply Bool.andb_true_iff in Hfp as [H1 H2].
    destruct (IHHexec1 H1) as (-> & -> & _ & Hk1).
    destruct (IHHexec2 H2) as (-> & -> & Ho2 & Hk2).
    repeat split; auto. intros id Hk. rewrite (Hk2 id Hk), (Hk1 id Hk). reflexivity.
  - apply Bool.andb_true_iff in Hfp as [H1 _].
    destruct (IHHexec H1) as (-> & -> & Ho1 & Hk1).
    repeat split; auto.
  - apply Bool.andb_true_iff in Hfp as [H1 H2].
    destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
  - repeat split; auto.
Qed.

(** Generic composite field-offset checker (quantified over `env` so `Qed` never
    unfolds `prog_comp_env SC.prog`), transferred to any `cenv_has_sc ge`. *)
Definition fo_chk_env (env : composite_env) (sid f : ident) (d : Z) : bool :=
  match env ! sid with
  | Some co => complete_members env (co_members co) &&
      match field_offset env f (co_members co) with
      | OK (d', Full) => Z.eqb d' d | _ => false end
  | None => false end.

Lemma fo_chk_env_ge : forall (env : composite_env) (ge : genv) sid f d,
  (forall id co, env ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo_chk_env env sid f d = true ->
  forall co, (genv_cenv ge) ! sid = Some co ->
    field_offset ge f (co_members co) = OK (d, Full).
Proof.
  intros env ge sid f d HC K co H. unfold fo_chk_env in K.
  destruct (env ! sid) as [co0|] eqn:E0; [| discriminate K].
  apply Bool.andb_true_iff in K as [K1 K2].
  rewrite (HC _ _ E0) in H. injection H as <-.
  rewrite (field_offset_stable env ge HC f _ K1).
  destruct (field_offset env f (co_members co0)) as [[d' []]|]; try discriminate K2.
  apply Z.eqb_eq in K2. subst. reflexivity.
Qed.

Definition fo_ok_sc (ge : genv) (sid f : ident) (d : Z) : Prop :=
  forall co, (genv_cenv ge) ! sid = Some co -> field_offset ge f (co_members co) = OK (d, Full).

Lemma fo_surf_all_chk :
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._normal 28 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._originOffset 40 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC.__732 SC._x 0 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC.__732 SC._y 4 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC.__732 SC._z 8 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma fo_surf_normal : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._normal 28.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 fo_surf_all_chk)). Qed.
Lemma fo_surf_oo : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._originOffset 40.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 fo_surf_all_chk))). Qed.
Lemma fo_vec3f_x : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC.__732 SC._x 0.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 fo_surf_all_chk)))). Qed.
Lemma fo_vec3f_y : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC.__732 SC._y 4.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 fo_surf_all_chk))))). Qed.
Lemma fo_vec3f_z : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC.__732 SC._z 8.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj2 (proj2 (proj2 (proj2 fo_surf_all_chk))))). Qed.

Definition surf_pty : type := tptr surf_ty.
Definition vec3f_ty : type := Tstruct SC.__732 noattr.

Lemma eval_sn_field : forall (ge : genv) e le m fld ty v nd d,
  cenv_has_sc ge ->
  fo_ok_sc ge SC._SurfaceNode fld d ->
  access_mode ty = By_value Mint32 ->
  le ! SC._surfaceNode = Some nd ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar SC._surfaceNode (tptr sn_ty)) sn_ty) fld ty) v ->
  exists bn on, nd = Vptr bn on /\
    Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr d))) = Some v.
Proof.
  intros ge e le m fld ty v nd d HC Hfo Ham Hle H.
  inv H.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *. unfold sn_ty in *.
  match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  inv_eexpr. rewrite Hle in *. clean_some.
  match goal with Hc : (genv_cenv ge) ! _ = Some _, Hf : field_offset _ _ _ = OK _ |- _ =>
    rewrite (Hfo _ Hc) in Hf; inv Hf end.
  eexists _, _. split; [reflexivity |].
  match goal with Hd : deref_loc ty _ _ _ _ _ |- _ => inv Hd end; congruence.
Qed.

Lemma eval_surf_normal_comp : forall (ge : genv) e le m c d v s,
  cenv_has_sc ge ->
  fo_ok_sc ge SC.__732 c d ->
  le ! SC._surf = Some s ->
  eval_expr ge e le m
    (Efield (Efield (Ederef (Etempvar SC._surf surf_pty) surf_ty) SC._normal vec3f_ty) c tfloat) v ->
  exists bs os, s = Vptr bs os /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr (28 + d)))) = Some v.
Proof.
  intros ge e le m c d v s HC Hfo Hs H.
  inv H.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ c tfloat) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  cbn [typeof] in *. unfold vec3f_ty in *.
  match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
  match goal with Hc : (genv_cenv ge) ! SC.__732 = Some _, Hf : field_offset _ c _ = OK _ |- _ =>
    rewrite (Hfo _ Hc) in Hf; inv Hf end.
  match goal with Ha : eval_expr _ _ _ _ (Efield _ SC._normal _) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._normal _) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  cbn [typeof] in *. unfold surf_ty in *.
  match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
  match goal with Hc : (genv_cenv ge) ! SC._Surface = Some _, Hf : field_offset _ SC._normal _ = OK _ |- _ =>
    rewrite (fo_surf_normal ge HC _ Hc) in Hf; inv Hf end.
  match goal with Hd : deref_loc (Tstruct SC.__732 noattr) _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *. unfold surf_ty in *.
  match goal with Hd : deref_loc (Tstruct SC._Surface noattr) _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  inv_eexpr. rewrite Hs in *. clean_some.
  match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ => inv Hd end;
    cbn [tfloat access_mode] in *; try discriminate.
  match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end.
  eexists _, _. split; [reflexivity |].
  rewrite Ptrofs.add_assoc in *.
  match goal with |- context [Ptrofs.repr (28 + ?dd)] =>
    replace (Ptrofs.add (Ptrofs.repr 28) (Ptrofs.repr dd)) with (Ptrofs.repr (28 + dd)) in * end.
  - eassumption.
  - symmetry. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_surf_oo : forall (ge : genv) e le m v s,
  cenv_has_sc ge ->
  le ! SC._surf = Some s ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar SC._surf surf_pty) surf_ty) SC._originOffset tfloat) v ->
  exists bs os, s = Vptr bs os /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some v.
Proof.
  intros ge e le m v s HC Hs H.
  inv H.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._originOffset _) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  cbn [typeof] in *. unfold surf_ty in *.
  match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
  match goal with Hc : (genv_cenv ge) ! SC._Surface = Some _, Hf : field_offset _ SC._originOffset _ = OK _ |- _ =>
    rewrite (fo_surf_oo ge HC _ Hc) in Hf; inv Hf end.
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *. unfold surf_ty in *.
  match goal with Hd : deref_loc (Tstruct SC._Surface noattr) _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  inv_eexpr. rewrite Hs in *. clean_some.
  match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ => inv Hd end;
    cbn [tfloat access_mode] in *; try discriminate.
  match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end.
  eexists _, _. split; [reflexivity | eassumption].
Qed.

(** Exact IEEE-754 `Float32` plane evaluation used in both `find_floor_from_list`
    and `find_ceil_from_list`. *)
Definition surface_plane_h_f32 (x z : int) (nx ny nz oo : float32) : float32 :=
  Float32.div
    (Float32.neg
      (Float32.add
        (Float32.add (Float32.mul (Float32.of_int x) nx)
                     (Float32.mul nz (Float32.of_int z)))
        oo))
    ny.

Definition c78_f32 : float32 := Float32.of_bits (Int.repr 1117519872). (* 78.0f *)

Definition floor_height_ok_f32 (yv : val) (h : float32) : Prop :=
  exists yi, yv = Vint yi /\
    Float32.cmp Clt
      (Float32.sub (Float32.of_int yi) (Float32.add h (Float32.neg c78_f32)))
      Float32.zero = false.

Definition ceil_height_ok_f32 (yv : val) (h : float32) : Prop :=
  exists yi, yv = Vint yi /\
    Float32.cmp Cgt
      (Float32.sub (Float32.of_int yi) (Float32.sub h (Float32.neg c78_f32)))
      Float32.zero = false.

(* Float32 arithmetic expression inversion helpers *)
Lemma sem_mul_int_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Omul a tint b tfloat m = Some w ->
  exists i j, a = Vint i /\ b = Vsingle j /\ w = Vsingle (Float32.mul (Float32.of_int i) j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists i, f. repeat split.
  change (Cop.sem_binary_operation ge Omul (Vint i) tint (Vsingle f) tfloat m)
    with (Some (Vsingle (Float32.mul (Float32.of_int i) f))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_mul_f32_int : forall ge a b w m,
  Cop.sem_binary_operation ge Omul a tfloat b tint m = Some w ->
  exists i j, a = Vsingle i /\ b = Vint j /\ w = Vsingle (Float32.mul i (Float32.of_int j)).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, i. repeat split.
  change (Cop.sem_binary_operation ge Omul (Vsingle f) tfloat (Vint i) tint m)
    with (Some (Vsingle (Float32.mul f (Float32.of_int i)))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_add_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Oadd a tfloat b tfloat m = Some w ->
  exists i j, a = Vsingle i /\ b = Vsingle j /\ w = Vsingle (Float32.add i j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, f0. repeat split.
  change (Cop.sem_binary_operation ge Oadd (Vsingle f) tfloat (Vsingle f0) tfloat m)
    with (Some (Vsingle (Float32.add f f0))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_sub_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Osub a tfloat b tfloat m = Some w ->
  exists i j, a = Vsingle i /\ b = Vsingle j /\ w = Vsingle (Float32.sub i j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, f0. repeat split.
  change (Cop.sem_binary_operation ge Osub (Vsingle f) tfloat (Vsingle f0) tfloat m)
    with (Some (Vsingle (Float32.sub f f0))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_sub_int_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Osub a tint b tfloat m = Some w ->
  exists i j, a = Vint i /\ b = Vsingle j /\ w = Vsingle (Float32.sub (Float32.of_int i) j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists i, f. repeat split.
  change (Cop.sem_binary_operation ge Osub (Vint i) tint (Vsingle f) tfloat m)
    with (Some (Vsingle (Float32.sub (Float32.of_int i) f))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_div_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Odiv a tfloat b tfloat m = Some w ->
  exists i j, a = Vsingle i /\ b = Vsingle j /\ w = Vsingle (Float32.div i j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, f0. repeat split.
  change (Cop.sem_binary_operation ge Odiv (Vsingle f) tfloat (Vsingle f0) tfloat m)
    with (Some (Vsingle (Float32.div f f0))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_neg_f32 : forall a w m,
  Cop.sem_unary_operation Oneg a tfloat m = Some w ->
  exists f, a = Vsingle f /\ w = Vsingle (Float32.neg f).
Proof.
  intros a w m H.
  destruct a; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f. repeat split.
  change (Cop.sem_unary_operation Oneg (Vsingle f) tfloat m)
    with (Some (Vsingle (Float32.neg f))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_cmp_f32 : forall ge op c a b w m,
  (op = Oeq /\ c = Ceq \/ op = Olt /\ c = Clt \/ op = Ogt /\ c = Cgt) ->
  Cop.sem_binary_operation ge op a tfloat b tfloat m = Some w ->
  exists i j, a = Vsingle i /\ b = Vsingle j /\ w = Val.of_bool (Float32.cmp c i j).
Proof.
  intros ge op c a b w m Hop H.
  destruct Hop as [[-> ->] | [[-> ->] | [-> ->]]];
    destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]);
    exists f, f0; repeat split;
    [ change (Cop.sem_binary_operation ge Oeq (Vsingle f) tfloat (Vsingle f0) tfloat m)
        with (Some (Val.of_bool (Float32.cmp Ceq f f0))) in H
    | change (Cop.sem_binary_operation ge Olt (Vsingle f) tfloat (Vsingle f0) tfloat m)
        with (Some (Val.of_bool (Float32.cmp Clt f f0))) in H
    | change (Cop.sem_binary_operation ge Ogt (Vsingle f) tfloat (Vsingle f0) tfloat m)
        with (Some (Val.of_bool (Float32.cmp Cgt f f0))) in H ];
    inv H; reflexivity.
Qed.

Definition plane_height_expr : expr :=
  Ebinop Odiv
    (Eunop Oneg
      (Ebinop Oadd
        (Ebinop Oadd
          (Ebinop Omul (Etempvar SC._x tint) (Etempvar SC._nx tfloat) tfloat)
          (Ebinop Omul (Etempvar SC._nz tfloat) (Etempvar SC._z tint) tfloat) tfloat)
        (Etempvar SC._oo tfloat) tfloat) tfloat)
    (Etempvar SC._ny tfloat) tfloat.

Lemma eval_plane_height_expr : forall ge e le m xv zv nx ny nz oo v,
  le ! SC._x = Some xv ->
  le ! SC._z = Some zv ->
  le ! SC._nx = Some (Vsingle nx) ->
  le ! SC._ny = Some (Vsingle ny) ->
  le ! SC._nz = Some (Vsingle nz) ->
  le ! SC._oo = Some (Vsingle oo) ->
  eval_expr ge e le m plane_height_expr v ->
  exists X Z, xv = Vint X /\ zv = Vint Z /\ v = Vsingle (surface_plane_h_f32 X Z nx ny nz oo).
Proof.
  intros ge e le m xv zv nx ny nz oo v Hx Hz Hnx Hny Hnz Hoo Hev.
  unfold plane_height_expr in Hev. inv_eexpr. cbn [typeof] in *.
  rewrite Hx, Hz, Hnx, Hny, Hnz, Hoo in *. clean_some.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Omul _ tint _ tfloat _ = Some _ |- _ =>
      destruct (sem_mul_int_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tint _ = Some _ |- _ =>
      destruct (sem_mul_f32_int _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Odiv _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_div_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  end.
  eexists _, _. repeat split.
Qed.

(** Hit postcondition shared by `find_floor_from_list` and `find_ceil_from_list`. *)
Definition surface_list_hit (is_floor : bool) (m : mem) (sn xv yv zv ph : val) (m' : mem) (vres : val) : Prop :=
  exists bs os X Z nx ny nz oo h,
    vres = Vptr bs os /\
    on_list m sn (Vptr bs os) /\
    xv = Vint X /\ zv = Vint Z /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) /\
    Float32.cmp Ceq ny Float32.zero = false /\
    h = surface_plane_h_f32 X Z nx ny nz oo /\
    (if is_floor then floor_height_ok_f32 yv h else ceil_height_ok_f32 yv h) /\
    Mem.storev Mfloat32 m ph (Vsingle h) = Some m'.

(** Loop-body extractor & filter-prefix checker for `f_find_floor_from_list`. *)
Definition ffl_loop : statement :=
  match fn_body SC.f_find_floor_from_list with
  | Ssequence _ (Ssequence l _) => l | _ => Sskip end.

Definition ffl_loop_s1 : statement :=
  match ffl_loop with Sloop s1 _ => s1 | _ => Sskip end.

Definition keep_ffl_temps (id : ident) : bool :=
  Pos.eqb id SC._surfaceNode || Pos.eqb id SC._surf || Pos.eqb id SC._floor ||
  Pos.eqb id SC._pheight || Pos.eqb id SC._x || Pos.eqb id SC._y || Pos.eqb id SC._z.

Definition split_is_nx (s : statement) : bool :=
  match s with Sset id _ => Pos.eqb id SC._nx | _ => false end.

(** Split the inner body of `f_find_floor_from_list` / `f_find_ceil_from_list`
    right before `_nx = surf->normal.x`. *)
Fixpoint split_at_nx (s : statement) : statement * statement :=
  match s with
  | Ssequence s1 rest =>
      if split_is_nx s1 then (Sskip, Ssequence s1 rest)
      else let '(p, r) := split_at_nx rest in (Ssequence s1 p, r)
  | _ => (s, Sskip)
  end.

Lemma exec_split_seq : forall ge e le m s p r t le' m' out,
  split_at_nx s = (p, r) ->
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  (exists t1 le1 m1 t2,
     t = t1 ** t2 /\
     exec_stmt function_entry2 ge e le m p t1 le1 m1 Out_normal /\
     exec_stmt function_entry2 ge e le1 m1 r t2 le' m' out) \/
  (out <> Out_normal /\ exec_stmt function_entry2 ge e le m p t le' m' out).
Proof.
  intros ge e le m s. revert le m.
  assert (Htriv : forall le m s0 t le' m' out,
    exec_stmt function_entry2 ge e le m s0 t le' m' out ->
    (exists t1 le1 m1 t2,
       t = t1 ** t2 /\
       exec_stmt function_entry2 ge e le m s0 t1 le1 m1 Out_normal /\
       exec_stmt function_entry2 ge e le1 m1 Sskip t2 le' m' out) \/
    (out <> Out_normal /\ exec_stmt function_entry2 ge e le m s0 t le' m' out)).
  { intros le m s0 t le' m' out Hexec.
    destruct out; try (right; split; [discriminate | exact Hexec]).
    left. exists t, le', m', E0. rewrite E0_right. repeat split; [exact Hexec | constructor]. }
  induction s; intros le m p r t le' m' out Hsp Hexec; simpl in Hsp;
    try (inv Hsp; exact (Htriv _ _ _ _ _ _ _ Hexec)).
  destruct (split_is_nx s1).
  - inv Hsp. left. exists E0, le, m, t. repeat split; [constructor | exact Hexec].
  - destruct (split_at_nx s2) as [p2 r2] eqn:Esp2. inv Hsp.
    inv Hexec.
    + match goal with
      | H1 : exec_stmt _ _ _ _ _ s1 ?tA _ _ Out_normal,
        H2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
          rename H1 into Hs1; rename H2 into Hs2 end.
      destruct (IHs2 _ _ _ _ _ _ _ _ eq_refl Hs2) as [(t1' & le1' & m1' & t2' & -> & Hp2 & Hr2) | (Hne & Hp2)].
      * left. exists (t1 ** t1'), le1', m1', t2'. split; [rewrite Eapp_assoc; reflexivity | split; [eapply exec_Sseq_1; eauto | exact Hr2]].
      * right. split; [exact Hne | eapply exec_Sseq_1; eauto].
    + right; split; [assumption | eapply exec_Sseq_2; eauto].
Qed.

(** Extract the check prefix & plane-height suffix of `f_find_floor_from_list`. *)
Definition ffl_after_pop : statement :=
  match ffl_loop_s1 with
  | Ssequence _ (Ssequence _ (Ssequence _ s)) => s | _ => Sskip end.

Definition ffl_prefix : statement := fst (split_at_nx ffl_after_pop).
Definition ffl_suffix : statement := snd (split_at_nx ffl_after_pop).

Lemma ffl_prefix_is_filter : stmt_filter_prefix keep_ffl_temps ffl_prefix = true.
Proof. vm_compute. reflexivity. Qed.

(** Reusable proof of the plane-height + check + store-and-break suffix of
    `f_find_floor_from_list`! *)
Lemma exec_ffl_suffix : forall ge e le m sn xv yv zv ph surf t le' m' out,
  cenv_has_sc ge ->
  on_list m sn surf ->
  le ! SC._surf = Some surf ->
  le ! SC._floor = Some (Vint Int.zero) ->
  le ! SC._pheight = Some ph ->
  le ! SC._x = Some xv ->
  le ! SC._y = Some yv ->
  le ! SC._z = Some zv ->
  exec_stmt function_entry2 ge e le m ffl_suffix t le' m' out ->
  (out = Out_continue /\ m' = m /\ t = E0 /\
   le' ! SC._surfaceNode = le ! SC._surfaceNode /\
   le' ! SC._floor = Some (Vint Int.zero) /\
   le' ! SC._pheight = Some ph /\
   le' ! SC._x = Some xv /\ le' ! SC._y = Some yv /\ le' ! SC._z = Some zv) \/
  (out = Out_break /\ t = E0 /\
   le' ! SC._floor = Some surf /\
   surface_list_hit true m sn xv yv zv ph m' surf).
Proof.
  intros ge e le m sn xv yv zv ph surf t le' m' out HC Hon Hsurf Hfl Hph Hx Hy Hz Hexec.
  unfold ffl_suffix in Hexec.
  cbn [split_at_nx split_is_nx Pos.eqb ffl_after_pop ffl_loop_s1 ffl_loop Swhile
       fn_body SC.f_find_floor_from_list fst snd
       SC._nx SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 SC._t'1 SC._t'2 SC._t'3] in Hexec.
  fold SC._nx in Hexec.
  (* 1. nx = surf->normal.x *)
  step_seq_set_id SC._nx.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
    rename He into He_nx end.
  destruct (eval_surf_normal_comp _ _ _ _ SC._x 0 _ surf HC (fo_vec3f_x ge HC) Hsurf He_nx)
    as (bs & os & -> & Hnx_ld).
  (* 2. ny = surf->normal.y *)
  step_seq_set_id SC._ny.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._y tfloat) _ |- _ =>
    rename He into He_ny end.
  eapply eval_surf_normal_comp in He_ny;
    [ destruct He_ny as (bs1 & os1 & E1 & Hny_ld); inv E1
    | exact HC | exact (fo_vec3f_y ge HC) | rewrite PTree.gso by discriminate; exact Hsurf ].
  (* 3. nz = surf->normal.z *)
  step_seq_set_id SC._nz.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
    rename He into He_nz end.
  eapply eval_surf_normal_comp in He_nz;
    [ destruct He_nz as (bs2 & os2 & E2 & Hnz_ld); inv E2
    | exact HC | exact (fo_vec3f_z ge HC) | rewrite !PTree.gso by discriminate; exact Hsurf ].
  (* 4. oo = surf->originOffset *)
  step_seq_set_id SC._oo.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._originOffset tfloat) _ |- _ =>
    rename He into He_oo end.
  eapply eval_surf_oo in He_oo;
    [ destruct He_oo as (bs3 & os3 & E3 & Hoo_ld); inv E3
    | exact HC | rewrite !PTree.gso by discriminate; exact Hsurf ].
  (* 5. if (ny == 0.0f) continue *)
  step_seq_pair.
  2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ _ |- _ =>
          destruct bb; [inv Hb | inv Hb; contradiction] end end.
      left. repeat split; try reflexivity; rewrite !PTree.gso by discriminate; assumption || reflexivity. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr end.
  rewrite !PTree.gso in * by discriminate. rewrite PTree.gss in *. clean_some.
  match goal with Hc : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _,
                  Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    rename Hc into Hc_ny; rename Hbv into Hbv_ny end.
  cbn [typeof] in Hc_ny, Hbv_ny.
  destruct (sem_cmp_f32 _ Oeq Ceq _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hc_ny)
    as (ny_f & z0 & Eny & Ez0 & ->); inv Ez0; subst.
  pose proof (bool_val_of_bool_tint _ _ _ Hbv_ny) as ->.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?cc then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct cc eqn:Eny0; [inv Hsk | inv Hsk] end.
  (* 6. height = -(x*nx + nz*z + oo)/ny *)
  step_seq_set_id SC._height.
  cbn [typeof] in *.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hx, Hz in *. clean_some.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Omul _ tint _ tfloat _ = Some _ |- _ =>
      destruct (sem_mul_int_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tint _ = Some _ |- _ =>
      destruct (sem_mul_f32_int _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Odiv _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_div_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  end.
  (* 7. if (y - (height + -78.0f) < 0.0f) continue *)
  step_seq_pair.
  2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ _ |- _ =>
          destruct bb; [inv Hb | inv Hb; contradiction] end end.
      left. repeat split; try reflexivity; rewrite !PTree.gso by discriminate; assumption || reflexivity. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; cbn [typeof] in * end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hy in *. clean_some.
  repeat match goal with
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Osub _ tint _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_int_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Olt _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_cmp_f32 _ Olt Clt _ _ _ _ (or_intror (or_introl (conj eq_refl eq_refl))) H)
        as (? & ? & ? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?cc then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct cc eqn:Ehok; [inv Hsk | inv Hsk] end.
  (* 8. *pheight = height; floor = surf; break *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl; inv_eexpr end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hph in *. clean_some.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof access_mode tfloat] in *; try discriminate end.
  match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end.
  step_seq_set_id SC._floor.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hsurf in *. clean_some.
  match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
  right. repeat split; try reflexivity.
  - rewrite PTree.gss. reflexivity.
  - unfold surface_list_hit.
    do 9 eexists.
    repeat split; try reflexivity; try eassumption.
    + unfold floor_height_ok_f32, c78_f32. eexists. split; [reflexivity | exact Ehok].
Qed.

Lemma ffl_loop_inv : forall ge e le0 m sn xv yv zv ph t0 le1 m1 out1,
  cenv_has_sc ge ->
  exec_stmt function_entry2 ge e le0 m ffl_loop t0 le1 m1 out1 ->
  (exists nd,
     le0 ! SC._surfaceNode = Some nd /\
     (forall s, on_list m nd s -> on_list m sn s) /\
     le0 ! SC._floor = Some (Vint Int.zero) /\
     le0 ! SC._pheight = Some ph /\
     le0 ! SC._x = Some xv /\
     le0 ! SC._y = Some yv /\
     le0 ! SC._z = Some zv) ->
  out1 = Out_normal /\ t0 = E0 /\
  ((le1 ! SC._floor = Some (Vint Int.zero) /\ m1 = m) \/
   (exists fl, le1 ! SC._floor = Some fl /\ surface_list_hit true m sn xv yv zv ph m1 fl)).
Proof.
  intros ge e le0 m sn xv yv zv ph t0 le1 m1 out1 HC Hlp.
  remember ffl_loop as sl eqn:Esl.
  induction Hlp; try discriminate; intros (nd & Hnd & Hon_nd & Hfl & Hph & Hx & Hy & Hz).
  - (* Loop exited on body (Out_break) *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. left. split; assumption || reflexivity. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with ffl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ ffl_after_pop ffl_prefix ffl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_ffl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hfl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & _) | (-> & -> & Hfl_res & Hhit)].
      * match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
      * match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. right. exists surf_v. split; assumption.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & [-> | ->] & _); [contradiction |].
      match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
  - (* s2 = Sskip cannot break or return *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
  - (* Loop continued to next iteration *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next; set (nx_v := vnx) in * end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match type of Hnext_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_nx : forall s, on_list m_c nx_v s -> on_list m_c sn s)
        by (intros s Hs; apply Hon_nd; eapply ol_next; [exact Hnext_ld | exact Hs]) end.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with ffl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ ffl_after_pop ffl_prefix ffl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_ffl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hfl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & -> & -> & Hsn_eq & Hfl' & Hph' & Hx' & Hy' & Hz') | (-> & _)].
      * destruct (IHHlp3 eq_refl) as (Ho & -> & Hres);
          [ exists nx_v; repeat split; try assumption;
            rewrite Hsn_eq, Hkeep by reflexivity; rewrite PTree.gss; reflexivity
          | subst; repeat split; assumption ].
      * match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & [-> | ->] & Hkeep); [contradiction |].
      destruct (IHHlp3 eq_refl) as (Ho & -> & Hres);
        [ exists nx_v; repeat split; try exact Hon_nx;
          rewrite Hkeep by reflexivity; try (rewrite PTree.gss; reflexivity);
          rewrite !PTree.gso by discriminate; assumption || reflexivity
        | subst; repeat split; assumption ].
Qed.

Lemma cast_ptr_same : forall v t1 t2 m v',
  Cop.sem_cast v (tptr t1) (tptr t2) m = Some v' -> v' = v.
Proof.
  intros v t1 t2 m v' H.
  unfold Cop.sem_cast, Cop.classify_cast in H; simpl in H.
  destruct Archi.ptr64; destruct v; try discriminate; inv H; reflexivity.
Qed.

(** Full operational `ClightBigstep.eval_funcall` soundness for `f_find_floor_from_list`! *)
Theorem op_find_floor_from_list_on_list : forall ge m sn xv yv zv ph t m' vres,
  cenv_has_sc ge ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list)
    [sn; xv; yv; zv; ph] t m' vres ->
  (vres = Vnullptr /\ m' = m /\ t = E0) \/
  (t = E0 /\ surface_list_hit true m sn xv yv zv ph m' vres).
Proof.
  intros ge m sn xv yv zv ph t m' vres HC Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_floor_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_floor_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_floor_from_list] in Hx end.
  (* floor = NULL *)
  step_seq_set_id SC._floor.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  (* Apply ffl_loop_inv to the body of f_find_floor_from_list *)
  step_seq_pair.
  2:{ match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        change (Swhile _ _) with ffl_loop in Hl;
        destruct (ffl_loop_inv _ _ _ _ sn xv yv zv ph _ _ _ _ HC Hl) as [Ho _];
        [ exists sn; repeat split; try (intros s Hs; exact Hs);
          repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | rewrite Ho in *; contradiction ] end. }
  match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    change (Swhile _ _) with ffl_loop in Hl;
    destruct (ffl_loop_inv _ _ _ _ sn xv yv zv ph _ _ _ _ HC Hl) as (_ & -> & Hres);
    [ exists sn; repeat split; try (intros s Hs; exact Hs);
      repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity |] end.
  (* Return floor *)
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    inv Hr; inv_eexpr end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_floor_from_list] in Ho;
    destruct Ho as [_ Hc2]; apply cast_ptr_same in Hc2; subst vres end.
  destruct Hres as [(Hfl_z & ->) | (fl & Hfl_s & Hhit)].
  - rewrite Hfl_z in *. clean_some.
    left. repeat split; reflexivity.
  - rewrite Hfl_s in *. clean_some.
    right. split; [reflexivity | exact Hhit].
Qed.

Corollary op_find_floor_from_list_nil : forall ge m xv yv zv ph t m' vres,
  cenv_has_sc ge ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list)
    [Vnullptr; xv; yv; zv; ph] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vnullptr.
Proof.
  intros ge m xv yv zv ph t m' vres HC Hfun.
  destruct (op_find_floor_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfun)
    as [(-> & -> & ->) | (_ & bs & os & _ & _ & _ & _ & _ & _ & _ & _ & Hon & _)].
  - repeat split.
  - exfalso. exact (not_on_list_null _ _ Hon).
Qed.

(** Cell-wide list-scan invariant transfer (`#144`): any property `P m surf`
    holding over all surfaces reachable in a partition cell transfers directly
    to any floor returned by `find_floor_from_list`, and memory outside `*pheight`
    is completely unchanged. *)
Corollary op_find_floor_from_list_cell_inv :
  forall (P : mem -> val -> Prop) ge m sn xv yv zv b_ph o_ph t m' vres,
    cenv_has_sc ge ->
    (forall s, on_list m sn s -> P m s) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] t m' vres ->
    (vres = Vnullptr /\ m' = m /\ t = E0) \/
    (P m vres /\ t = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres).
Proof.
  intros P ge m sn xv yv zv b_ph o_ph t m' vres HC Hall Hfun.
  destruct (op_find_floor_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfun)
    as [Hmiss | (Ht & Hhit)].
  - left. exact Hmiss.
  - right.
    destruct Hhit as (bs & os & X & Z & nx & ny & nz & oo & h &
      -> & Hon & HX & HZ & Hnx & Hny & Hnz & Hoo & Hny0 & Hh & Hok & Hst).
    split; [exact (Hall _ Hon) | split; [exact Ht | split]].
    + cbn [Mem.storev] in Hst.
      apply (Mem.store_unchanged_on (fun b _ => b <> b_ph) _ _ _ _ _ _ Hst).
      intros i _ Hne; exact (Hne eq_refl).
    + unfold surface_list_hit. exists bs, os, X, Z, nx, ny, nz, oo, h. repeat split; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Operational `eval_funcall` for `f_find_ceil_from_list`               *)
(* ----------------------------------------------------------------------- *)

Definition fcl_loop : statement :=
  match fn_body SC.f_find_ceil_from_list with
  | Ssequence _ (Ssequence _ (Ssequence l _)) => l | _ => Sskip end.

Definition fcl_loop_s1 : statement :=
  match fcl_loop with Sloop s1 _ => s1 | _ => Sskip end.

Definition keep_fcl_temps (id : ident) : bool :=
  Pos.eqb id SC._surfaceNode || Pos.eqb id SC._surf || Pos.eqb id SC._ceil ||
  Pos.eqb id SC._pheight || Pos.eqb id SC._x || Pos.eqb id SC._y || Pos.eqb id SC._z.

Definition fcl_after_pop : statement :=
  match fcl_loop_s1 with
  | Ssequence _ (Ssequence _ (Ssequence _ s)) => s | _ => Sskip end.

Definition fcl_prefix : statement := fst (split_at_nx fcl_after_pop).
Definition fcl_suffix : statement := snd (split_at_nx fcl_after_pop).

Lemma fcl_prefix_is_filter : stmt_filter_prefix keep_fcl_temps fcl_prefix = true.
Proof. vm_compute. reflexivity. Qed.

Lemma exec_fcl_suffix : forall ge e le m sn xv yv zv ph surf t le' m' out,
  cenv_has_sc ge ->
  on_list m sn surf ->
  le ! SC._surf = Some surf ->
  le ! SC._ceil = Some (Vint Int.zero) ->
  le ! SC._pheight = Some ph ->
  le ! SC._x = Some xv ->
  le ! SC._y = Some yv ->
  le ! SC._z = Some zv ->
  exec_stmt function_entry2 ge e le m fcl_suffix t le' m' out ->
  (out = Out_continue /\ m' = m /\ t = E0 /\
   le' ! SC._surfaceNode = le ! SC._surfaceNode /\
   le' ! SC._ceil = Some (Vint Int.zero) /\
   le' ! SC._pheight = Some ph /\
   le' ! SC._x = Some xv /\ le' ! SC._y = Some yv /\ le' ! SC._z = Some zv) \/
  (out = Out_break /\ t = E0 /\
   le' ! SC._ceil = Some surf /\
   surface_list_hit false m sn xv yv zv ph m' surf).
Proof.
  intros ge e le m sn xv yv zv ph surf t le' m' out HC Hon Hsurf Hcl Hph Hx Hy Hz Hexec.
  unfold fcl_suffix in Hexec.
  cbn [split_at_nx split_is_nx Pos.eqb fcl_after_pop fcl_loop_s1 fcl_loop Swhile
       fn_body SC.f_find_ceil_from_list fst snd
       SC._nx SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 SC._t'1 SC._t'2 SC._t'3] in Hexec.
  fold SC._nx in Hexec.
  (* 1. nx = surf->normal.x *)
  step_seq_set_id SC._nx.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
    rename He into He_nx end.
  destruct (eval_surf_normal_comp _ _ _ _ SC._x 0 _ surf HC (fo_vec3f_x ge HC) Hsurf He_nx)
    as (bs & os & -> & Hnx_ld).
  (* 2. ny = surf->normal.y *)
  step_seq_set_id SC._ny.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._y tfloat) _ |- _ =>
    rename He into He_ny end.
  eapply eval_surf_normal_comp in He_ny;
    [ destruct He_ny as (bs1 & os1 & E1 & Hny_ld); inv E1
    | exact HC | exact (fo_vec3f_y ge HC) | rewrite PTree.gso by discriminate; exact Hsurf ].
  (* 3. nz = surf->normal.z *)
  step_seq_set_id SC._nz.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
    rename He into He_nz end.
  eapply eval_surf_normal_comp in He_nz;
    [ destruct He_nz as (bs2 & os2 & E2 & Hnz_ld); inv E2
    | exact HC | exact (fo_vec3f_z ge HC) | rewrite !PTree.gso by discriminate; exact Hsurf ].
  (* 4. oo = surf->originOffset *)
  step_seq_set_id SC._oo.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._originOffset tfloat) _ |- _ =>
    rename He into He_oo end.
  eapply eval_surf_oo in He_oo;
    [ destruct He_oo as (bs3 & os3 & E3 & Hoo_ld); inv E3
    | exact HC | rewrite !PTree.gso by discriminate; exact Hsurf ].
  (* 5. if (ny == 0.0f) continue *)
  step_seq_pair.
  2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ _ |- _ =>
          destruct bb; [inv Hb | inv Hb; contradiction] end end.
      left. repeat split; try reflexivity; rewrite !PTree.gso by discriminate; assumption || reflexivity. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr end.
  rewrite !PTree.gso in * by discriminate. rewrite PTree.gss in *. clean_some.
  match goal with Hc : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _,
                  Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    rename Hc into Hc_ny; rename Hbv into Hbv_ny end.
  cbn [typeof] in Hc_ny, Hbv_ny.
  destruct (sem_cmp_f32 _ Oeq Ceq _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hc_ny)
    as (ny_f & z0 & Eny & Ez0 & ->); inv Ez0; subst.
  pose proof (bool_val_of_bool_tint _ _ _ Hbv_ny) as ->.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?cc then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct cc eqn:Eny0; [inv Hsk | inv Hsk] end.
  (* 6. height = -(x*nx + nz*z + oo)/ny *)
  step_seq_set_id SC._height.
  cbn [typeof] in *.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hx, Hz in *. clean_some.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Omul _ tint _ tfloat _ = Some _ |- _ =>
      destruct (sem_mul_int_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tint _ = Some _ |- _ =>
      destruct (sem_mul_f32_int _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Odiv _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_div_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  end.
  (* 7. if (y - (height - -78.0f) > 0.0f) continue *)
  step_seq_pair.
  2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ _ |- _ =>
          destruct bb; [inv Hb | inv Hb; contradiction] end end.
      left. repeat split; try reflexivity; rewrite !PTree.gso by discriminate; assumption || reflexivity. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; cbn [typeof] in * end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hy in *. clean_some.
  repeat match goal with
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Osub _ tint _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_int_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) H)
        as (? & ? & ? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  | H : Vint _ = Vint _ |- _ => inv H
  end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?cc then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct cc eqn:Ehok; [inv Hsk | inv Hsk] end.
  (* 8. *pheight = height; ceil = surf; break *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl; inv_eexpr end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hph in *. clean_some.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof access_mode tfloat] in *; try discriminate end.
  match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end.
  step_seq_set_id SC._ceil.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hsurf in *. clean_some.
  match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
  right. repeat split; try reflexivity.
  - rewrite PTree.gss. reflexivity.
  - unfold surface_list_hit.
    do 9 eexists.
    repeat split; try reflexivity; try eassumption.
    + unfold ceil_height_ok_f32, c78_f32. eexists. split; [reflexivity | exact Ehok].
Qed.

Lemma fcl_loop_inv : forall ge e le0 m sn xv yv zv ph t0 le1 m1 out1,
  cenv_has_sc ge ->
  exec_stmt function_entry2 ge e le0 m fcl_loop t0 le1 m1 out1 ->
  (exists nd,
     le0 ! SC._surfaceNode = Some nd /\
     (forall s, on_list m nd s -> on_list m sn s) /\
     le0 ! SC._ceil = Some (Vint Int.zero) /\
     le0 ! SC._pheight = Some ph /\
     le0 ! SC._x = Some xv /\
     le0 ! SC._y = Some yv /\
     le0 ! SC._z = Some zv) ->
  out1 = Out_normal /\ t0 = E0 /\
  ((le1 ! SC._ceil = Some (Vint Int.zero) /\ m1 = m) \/
   (exists cl, le1 ! SC._ceil = Some cl /\ surface_list_hit false m sn xv yv zv ph m1 cl)).
Proof.
  intros ge e le0 m sn xv yv zv ph t0 le1 m1 out1 HC Hlp.
  remember fcl_loop as sl eqn:Esl.
  induction Hlp; try discriminate; intros (nd & Hnd & Hon_nd & Hcl & Hph & Hx & Hy & Hz).
  - (* Loop exited on body (Out_break) *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. left. split; assumption || reflexivity. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with fcl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ fcl_after_pop fcl_prefix fcl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_fcl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hcl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & _) | (-> & -> & Hcl_res & Hhit)].
      * match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
      * match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. right. exists surf_v. split; assumption.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & [-> | ->] & _); [contradiction |].
      match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
  - (* s2 = Sskip cannot break or return *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
  - (* Loop continued to next iteration *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next; set (nx_v := vnx) in * end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match type of Hnext_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_nx : forall s, on_list m_c nx_v s -> on_list m_c sn s)
        by (intros s Hs; apply Hon_nd; eapply ol_next; [exact Hnext_ld | exact Hs]) end.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with fcl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ fcl_after_pop fcl_prefix fcl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_fcl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hcl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & -> & -> & Hsn_eq & Hcl' & Hph' & Hx' & Hy' & Hz') | (-> & _)].
      * destruct (IHHlp3 eq_refl) as (Ho & -> & Hres);
          [ exists nx_v; repeat split; try assumption;
            rewrite Hsn_eq, Hkeep by reflexivity; rewrite PTree.gss; reflexivity
          | subst; repeat split; assumption ].
      * match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & [-> | ->] & Hkeep); [contradiction |].
      destruct (IHHlp3 eq_refl) as (Ho & -> & Hres);
        [ exists nx_v; repeat split; try exact Hon_nx;
          rewrite Hkeep by reflexivity; try (rewrite PTree.gss; reflexivity);
          rewrite !PTree.gso by discriminate; assumption || reflexivity
        | subst; repeat split; assumption ].
Qed.

(** Full operational `ClightBigstep.eval_funcall` soundness for `f_find_ceil_from_list`! *)
Theorem op_find_ceil_from_list_on_list : forall ge m sn xv yv zv ph t m' vres,
  cenv_has_sc ge ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
    [sn; xv; yv; zv; ph] t m' vres ->
  (vres = Vnullptr /\ m' = m /\ t = E0) \/
  (t = E0 /\ surface_list_hit false m sn xv yv zv ph m' vres).
Proof.
  intros ge m sn xv yv zv ph t m' vres HC Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_ceil_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_ceil_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_ceil_from_list] in Hx end.
  (* ceil = NULL (twice in Clight AST) *)
  step_seq_set_id SC._ceil.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  step_seq_set_id SC._ceil.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  step_seq_pair.
  2:{ match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        change (Swhile _ _) with fcl_loop in Hl;
        destruct (fcl_loop_inv _ _ _ _ sn xv yv zv ph _ _ _ _ HC Hl) as [Ho _];
        [ exists sn; repeat split; try (intros s Hs; exact Hs);
          repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | rewrite Ho in *; contradiction ] end. }
  match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    change (Swhile _ _) with fcl_loop in Hl;
    destruct (fcl_loop_inv _ _ _ _ sn xv yv zv ph _ _ _ _ HC Hl) as (_ & -> & Hres);
    [ exists sn; repeat split; try (intros s Hs; exact Hs);
      repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity |] end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    inv Hr; inv_eexpr end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_ceil_from_list] in Ho;
    destruct Ho as [_ Hc2]; apply cast_ptr_same in Hc2; subst vres end.
  destruct Hres as [(Hcl_z & ->) | (cl & Hcl_s & Hhit)].
  - rewrite Hcl_z in *. clean_some. left. repeat split; reflexivity.
  - rewrite Hcl_s in *. clean_some. right. split; [reflexivity | exact Hhit].
Qed.

Corollary op_find_ceil_from_list_nil : forall ge m xv yv zv ph t m' vres,
  cenv_has_sc ge ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
    [Vnullptr; xv; yv; zv; ph] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vnullptr.
Proof.
  intros ge m xv yv zv ph t m' vres HC Hfun.
  destruct (op_find_ceil_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfun)
    as [(-> & -> & ->) | (_ & bs & os & _ & _ & _ & _ & _ & _ & _ & _ & Hon & _)].
  - repeat split.
  - exfalso. exact (not_on_list_null _ _ Hon).
Qed.

Corollary op_find_ceil_from_list_cell_inv :
  forall (P : mem -> val -> Prop) ge m sn xv yv zv b_ph o_ph t m' vres,
    cenv_has_sc ge ->
    (forall s, on_list m sn s -> P m s) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] t m' vres ->
    (vres = Vnullptr /\ m' = m /\ t = E0) \/
    (P m vres /\ t = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit false m sn xv yv zv (Vptr b_ph o_ph) m' vres).
Proof.
  intros P ge m sn xv yv zv b_ph o_ph t m' vres HC Hall Hfun.
  destruct (op_find_ceil_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfun)
    as [Hmiss | (Ht & Hhit)].
  - left. exact Hmiss.
  - right.
    destruct Hhit as (bs & os & X & Z & nx & ny & nz & oo & h &
      -> & Hon & HX & HZ & Hnx & Hny & Hnz & Hoo & Hny0 & Hh & Hok & Hst).
    split; [exact (Hall _ Hon) | split; [exact Ht | split]].
    + cbn [Mem.storev] in Hst.
      apply (Mem.store_unchanged_on (fun b _ => b <> b_ph) _ _ _ _ _ _ Hst).
      intros i _ Hne; exact (Hne eq_refl).
    + unfold surface_list_hit. exists bs, os, X, Z, nx, ny, nz, oo, h. repeat split; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Operational OOB Guards (`find_floor`, `find_ceil`, `find_wall_*`)    *)
(*    & Empty-List Wall Collision Soundness                                *)
(* ----------------------------------------------------------------------- *)

Definition f32_to_s16_Z (f : float32) : option Z :=
  match Float32.to_int f with
  | Some i => Some (Int.signed (Int.sign_ext 16 i))
  | None => None
  end.

Lemma f32_to_s16_range : forall f z,
  f32_to_s16_Z f = Some z -> -32768 <= z <= 32767.
Proof.
  intros f z H. unfold f32_to_s16_Z in H.
  destruct (Float32.to_int f) as [i|]; [| discriminate]. inv H.
  pose proof (Int.sign_ext_range 16 i ltac:(change Int.zwordsize with 32; lia)) as Hrng.
  change (Zpower.two_p (16 - 1)) with 32768 in Hrng. lia.
Qed.

Lemma sem_cast_f32_to_s16 : forall f z m v,
  f32_to_s16_Z f = Some z ->
  Cop.sem_cast (Vsingle f) tfloat tshort m = Some v ->
  v = Vint (Int.repr z).
Proof.
  intros f z m v Hf Hc. unfold f32_to_s16_Z in Hf.
  change (Cop.sem_cast (Vsingle f) tfloat tshort m)
    with (match Float32.to_int f with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end) in Hc.
  destruct (Float32.to_int f) as [i|]; [| discriminate].
  inv Hf. inv Hc. f_equal.
  rewrite Int.repr_signed. reflexivity.
Qed.

Lemma sem_cast_s16_s16 : forall v m w,
  -32768 <= v <= 32767 ->
  Cop.sem_cast (Vint (Int.repr v)) tshort tshort m = Some w ->
  w = Vint (Int.repr v).
Proof.
  intros v m w Hv Hc.
  change (Cop.sem_cast (Vint (Int.repr v)) tshort tshort m)
    with (Some (Vint (Int.sign_ext 16 (Int.repr v)))) in Hc.
  rewrite sign_ext_16_small in Hc by lia. inv Hc. reflexivity.
Qed.

Lemma sem_cast_0_s16 : forall m w,
  Cop.sem_cast (Vint (Int.repr 0)) tint tshort m = Some w ->
  w = Vint (Int.repr 0).
Proof.
  intros m w Hc.
  change (Cop.sem_cast (Vint (Int.repr 0)) tint tshort m)
    with (Some (Vint (Int.sign_ext 16 (Int.repr 0)))) in Hc.
  rewrite sign_ext_16_small in Hc by lia. inv Hc. reflexivity.
Qed.

Lemma exec_oob_guard_s16 : forall ge e le m id tid v t le' m' out,
  le ! id = Some (Vint (Int.repr v)) ->
  -32768 <= v <= 32767 ->
  exec_stmt function_entry2 ge e le m
    (Sifthenelse
       (Ebinop Ole (Etempvar id tshort) (Eunop Oneg (Econst_int (Int.repr 8192) tint) tint) tint)
       (Sset tid (Econst_int (Int.repr 1) tint))
       (Sset tid (Ecast (Ebinop Oge (Etempvar id tshort) (Econst_int (Int.repr 8192) tint) tint) tbool)))
    t le' m' out ->
  out = Out_normal /\ m' = m /\ t = E0 /\
  le' = PTree.set tid (Val.of_bool ((v <=? -8192) || (8192 <=? v))) le.
Proof.
  intros ge e le m id tid v t le' m' out Hid Hv Hexec.
  inv Hexec. inv_eexpr. rewrite Hid in *. clean_some.
  match goal with Hn : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hn; inv Hn end.
  match goal with Hc : Cop.sem_binary_operation _ Ole _ _ _ _ _ = Some _,
                  Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    rename Hc into Hle; rename Hbv into Hbv_le end.
  assert (Hneg8192 : Int.neg (Int.repr 8192) = Int.repr (-8192)) by (vm_compute; reflexivity).
  rewrite Hneg8192 in Hle.
  change (Cop.sem_binary_operation ge Ole (Vint (Int.repr v)) (typeof (Etempvar id tshort))
            (Vint (Int.repr (-8192))) (typeof (Eunop Oneg (Econst_int (Int.repr 8192) tint) tint)) m)
    with (Some (Val.of_bool (negb (Int.lt (Int.repr (-8192)) (Int.repr v))))) in Hle.
  unfold Int.lt in Hle.
  rewrite !Int.signed_repr in Hle by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  destruct (zlt (-8192) v) eqn:Ez1; inv Hle; cbn [typeof negb] in Hbv_le.
  - (* v > -8192 -> check v >= 8192 *)
    pose proof (bool_val_of_bool_tint false _ _ Hbv_le) as ->.
    assert (Hle_f : (v <=? -8192) = false) by (apply Z.leb_gt; lia). rewrite Hle_f. simpl.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid _) _ _ _ _ |- _ =>
      inv Hs; inv_eexpr end.
    rewrite Hid in *. clean_some.
    match goal with Hge : Cop.sem_binary_operation _ Oge _ _ _ _ _ = Some _,
                    Hc : Cop.sem_cast _ _ tbool _ = Some _ |- _ =>
      rename Hge into Hge_op; rename Hc into Hcast_b end.
    match type of Hge_op with Cop.sem_binary_operation _ _ _ _ _ _ ?m0 = _ =>
      change (Cop.sem_binary_operation ge Oge (Vint (Int.repr v)) (typeof (Etempvar id tshort))
                (Vint (Int.repr 8192)) (typeof (Econst_int (Int.repr 8192) tint)) m0)
        with (Some (Val.of_bool (negb (Int.lt (Int.repr v) (Int.repr 8192))))) in Hge_op end.
    unfold Int.lt in Hge_op.
    rewrite !Int.signed_repr in Hge_op by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    destruct (zlt v 8192); inv Hge_op; cbn [typeof negb] in Hcast_b;
      [ pose proof (sem_cast_of_bool_tbool false _ _ Hcast_b) as ->;
        assert (Hge_f : (8192 <=? v) = false) by (apply Z.leb_gt; lia); rewrite Hge_f
      | pose proof (sem_cast_of_bool_tbool true _ _ Hcast_b) as ->;
        assert (Hge_t : (8192 <=? v) = true) by (apply Z.leb_le; lia); rewrite Hge_t ];
      repeat split; reflexivity.
  - (* v <= -8192 -> tid = 1 *)
    pose proof (bool_val_of_bool_tint true _ _ Hbv_le) as ->.
    assert (Hle_t : (v <=? -8192) = true) by (apply Z.leb_le; lia). rewrite Hle_t. simpl.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid _) _ _ _ _ |- _ =>
      inv Hs; inv_eexpr end.
    repeat split; reflexivity.
Qed.

Ltac split_oob_seq tid :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ (Sset tid _) _) _) _ _ _ _ |- _ => inv H
  end.

Ltac step_oob_guard tid Hrng :=
  match goal with
  | Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset tid _) _) _ _ _ _ |- _ =>
      eapply exec_oob_guard_s16 in Hg;
      [ idtac
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
      | exact Hrng ];
      destruct Hg as (? & ? & ? & ?); subst
  end.

Ltac kill_oob_guard tid Hrng :=
  match goal with
  | Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset tid _) _) _ _ _ _ |- _ =>
      eapply exec_oob_guard_s16 in Hg;
      [ idtac
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
      | exact Hrng ];
      destruct Hg as [? _]; subst; contradiction
  end.

Lemma free_two_fresh_unchanged : forall m m2 m3 m4 b1 b2 (P : block -> Z -> Prop),
  (forall b i, P b i -> Mem.valid_block m b) ->
  ~ Mem.valid_block m b1 ->
  ~ Mem.valid_block m b2 ->
  Mem.unchanged_on P m m2 ->
  Mem.unchanged_on P m2 m3 ->
  Mem.free_list m3 [(b1, 0, 4); (b2, 0, 4)] = Some m4 ->
  Mem.unchanged_on P m m4.
Proof.
  intros m m2 m3 m4 b1 b2 P Hval Hnv1 Hnv2 Hu1 Hu2 Hfl.
  cbn [Mem.free_list] in Hfl.
  destruct (Mem.free m3 b1 0 4) as [m3b|] eqn:Hf1; [| discriminate].
  destruct (Mem.free m3b b2 0 4) as [m4'|] eqn:Hf2; [| discriminate].
  inv Hfl.
  eapply Mem.unchanged_on_trans; [exact Hu1 |].
  eapply Mem.unchanged_on_trans; [exact Hu2 |].
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.free_unchanged_on; [exact Hf1 | intros i _ Hp; exact (Hnv1 (Hval _ _ Hp))]
    | eapply Mem.free_unchanged_on; [exact Hf2 | intros i _ Hp; exact (Hnv2 (Hval _ _ Hp))] ].
Qed.

(** FULL operational `eval_funcall` for `f_find_floor` out-of-bounds early return (`-11000.0f`). *)
Theorem op_find_floor_oob_returns_neg11000 : forall ge m xPos yPos zPos b_pf o_pf sx sz t m' vres,
  Mem.valid_block m b_pf ->
  f32_to_s16_Z xPos = Some sx ->
  f32_to_s16_Z zPos = Some sz ->
  (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor)
    [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] t m' vres ->
  t = E0 /\
  vres = Vsingle (f32_z (-11000)) /\
  Mem.loadv Mint32 m' (Vptr b_pf o_pf) = Some Vnullptr /\
  Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m'.
Proof.
  intros ge m xPos yPos zPos b_pf o_pf sx sz t m' vres Hvb Hsx Hsz Hoob Hfun.
  pose proof (f32_to_s16_range _ _ Hsx) as Hrx.
  pose proof (f32_to_s16_range _ _ Hsz) as Hrz.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_floor fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_floor fn_params] in Hb; inv Hb end.
  match goal with
  | A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB
  end.
  cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD)
    by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD)
    by (intro Heq; subst bD; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpf : bH <> b_pf) by (intro Heq; subst; exact (HnvH Hvb)).
  assert (HneDpf : bD <> b_pf) by (intro Heq; subst; exact (HnvD Hvb)).
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_floor] in Hx end.
  (* 1. height = -11000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._height _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *; try discriminate;
    match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hn : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hn; inv Hn end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  rewrite int_neg_11000 in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tfloat access_mode] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH end end.
  (* 2. dynamicHeight = -11000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gss in *; try discriminate;
    match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hn : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hn; inv Hn end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tfloat access_mode] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD end end.
  (* 3. x = (s16)xPos; y = (s16)yPos; z = (s16)zPos *)
  step_seq_set_id SC._x.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle xPos) _ tshort _ = Some ?vx1,
                  Hc2 : Cop.sem_cast ?vx1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrx Hc2) as -> end.
  step_seq_set_id SC._y.
  step_seq_set_id SC._z.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle zPos) _ tshort _ = Some ?vz1,
                  Hc2 : Cop.sem_cast ?vz1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsz Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrz Hc2) as -> end.
  (* 4. *pfloor = NULL *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; inv_eexpr end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  match goal with Heq : Some (Vptr ?b0 ?o0) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0,
                  Hc2 : Cop.sem_cast ?v0 _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1;
    apply cast_ptr_same in Hc2; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tptr access_mode Mptr Archi.ptr64] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some _ |- _ => rename Hs into HstPF end end.
  (* Load facts on m_pf *)
  assert (HldH : forall mX,
    Mem.storev Mfloat32 mB (Vptr bH Ptrofs.zero) (Vsingle (f32_z (-11000))) = Some mX ->
    forall mY, Mem.storev Mfloat32 mX (Vptr bD Ptrofs.zero) (Vsingle (Float32.of_int (Int.neg (Int.repr 11000)))) = Some mY ->
    forall mZ, Mem.storev Mint32 mY (Vptr b_pf o_pf) (Vint (Int.repr 0)) = Some mZ ->
    Mem.loadv Mfloat32 mZ (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\
    Mem.loadv Mint32 mZ (Vptr b_pf o_pf) = Some Vnullptr /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB mZ).
  { intros mX Hst1 mY Hst2 mZ Hst3.
    cbn [Mem.storev Mem.loadv] in *.
    split; [| split].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (left; exact HneHpf).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact HneHD).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1). reflexivity.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3). reflexivity.
    - eapply Mem.unchanged_on_trans;
        [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) _ _ _ _ _ _ Hst1);
          intros i _ [Hv _]; exact (HnvH Hv) |].
      eapply Mem.unchanged_on_trans;
        [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) _ _ _ _ _ _ Hst2);
          intros i _ [Hv _]; exact (HnvD Hv) |].
      apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) _ _ _ _ _ _ Hst3);
        intros i _ [_ Hne]; exact (Hne eq_refl). }
  destruct (HldH _ HstH _ HstD _ HstPF) as (HloadH & HloadPF & Hunc_pf).
  (* Helper to conclude once Sreturn (Some (Etempvar tid tfloat)) runs after loading _height *)
  assert (Hfinish : forall mZ leZ t_ret le_f m_f out_f tid,
    Mem.loadv Mfloat32 mZ (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) ->
    Mem.loadv Mint32 mZ (Vptr b_pf o_pf) = Some Vnullptr ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB mZ ->
    exec_stmt function_entry2 ge
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      leZ mZ
      (Ssequence (Sset tid (Evar SC._height tfloat)) (Sreturn (Some (Etempvar tid tfloat))))
      t_ret le_f m_f out_f ->
    Mem.free_list m_f (blocks_of_env ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))) = Some m' ->
    outcome_result_value out_f (fn_return SC.f_find_floor) vres m_f ->
    t_ret = E0 /\ vres = Vsingle (f32_z (-11000)) /\
    Mem.loadv Mint32 m' (Vptr b_pf o_pf) = Some Vnullptr /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m').
  { intros mZ leZ t_ret le_f m_f out_f tid HlH HlPF Hunc Hret Hfl_m Horv.
    step_seq_set_id tid.
    match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
        inv Hl; [ rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *;
                  match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end
                | rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *; discriminate ] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd; cbn [typeof tfloat access_mode] in *; try discriminate;
        match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end end.
    rewrite HlH in *. clean_some.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hr; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    cbn [outcome_result_value fn_return SC.f_find_floor] in Horv.
    destruct Horv as [_ Hc_ret]. cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc_ret. inv Hc_ret.
    assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m mB)
      by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
    match type of Hfl_m with Mem.free_list ?mm _ = Some m' =>
      first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl_m
            | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl_m ] end.
    match type of Hfl_m with Mem.free_list ?mm [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      split; [reflexivity | split; [reflexivity | split]];
      [ cbn [Mem.free_list] in Hfl_m;
        destruct (Mem.free mm b1 0 4) as [mZ1|] eqn:F1; [| discriminate];
        destruct (Mem.free mZ1 b2 0 4) as [mZ2|] eqn:F2; [| discriminate]; inv Hfl_m;
        cbn [Mem.loadv] in *;
        erewrite Mem.load_free; [| exact F2 | left; congruence];
        erewrite Mem.load_free; [| exact F1 | left; congruence];
        exact HlPF
      | eapply (free_two_fresh_unchanged _ _ _ _ b1 b2);
          [ intros b i [Hv _]; exact Hv | assumption | assumption | exact HuAB | exact Hunc | exact Hfl_m ] ] end. }
  (* 5. Now run x OOB guard *)
  destruct ( (sx <=? -8192) || (8192 <=? sx) ) eqn:Ex_oob.
  - (* x is OOB -> early return! *)
    step_seq_pair.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        step_seq_set_id SC._t'17;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'17 _) _) _ _ _ _,
                      Hfl_m : Mem.free_list _ _ = Some m',
                      Horv : outcome_result_value _ _ _ _ |- _ =>
        destruct (Hfinish _ _ _ _ _ _ SC._t'17 HloadH HloadPF Hunc_pf Hr Hfl_m Horv)
          as (-> & -> & Hpf' & Hunc'); split; [reflexivity | split; [reflexivity | split; assumption]] end.
  - (* x is in-bounds -> z MUST be OOB! *)
    assert (Ez_oob : ((sz <=? -8192) || (8192 <=? sz)) = true).
    { apply Bool.orb_false_iff in Ex_oob as [Ex1 Ex2].
      apply Z.leb_gt in Ex1; apply Z.leb_gt in Ex2.
      apply Bool.orb_true_iff.
      destruct Hoob as [? | [? | [Hz1 | Hz2]]];
        [ lia | lia | left; apply Z.leb_le; lia | right; apply Z.leb_le; lia ]. }
    step_seq_pair.
    2:{ split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
        step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
          match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
    split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
    step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    (* Now z OOB guard fires! *)
    step_seq_pair.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        step_seq_set_id SC._t'16;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'16 _) _) _ _ _ _,
                      Hfl_m : Mem.free_list _ _ = Some m',
                      Horv : outcome_result_value _ _ _ _ |- _ =>
        destruct (Hfinish _ _ _ _ _ _ SC._t'16 HloadH HloadPF Hunc_pf Hr Hfl_m Horv)
          as (-> & -> & Hpf' & Hunc'); split; [reflexivity | split; [reflexivity | split; assumption]] end.
Qed.

(** FULL operational `eval_funcall` for `f_find_ceil` out-of-bounds early return (`20000.0f`). *)
Theorem op_find_ceil_oob_returns_20000 : forall ge m xPos yPos zPos b_pc o_pc sx sz t m' vres,
  Mem.valid_block m b_pc ->
  f32_to_s16_Z xPos = Some sx ->
  f32_to_s16_Z zPos = Some sz ->
  (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_ceil)
    [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] t m' vres ->
  t = E0 /\
  vres = Vsingle (f32_z 20000) /\
  Mem.loadv Mint32 m' (Vptr b_pc o_pc) = Some Vnullptr /\
  Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m'.
Proof.
  intros ge m xPos yPos zPos b_pc o_pc sx sz t m' vres Hvb Hsx Hsz Hoob Hfun.
  pose proof (f32_to_s16_range _ _ Hsx) as Hrx.
  pose proof (f32_to_s16_range _ _ Hsz) as Hrz.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_ceil fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_ceil fn_params] in Hb; inv Hb end.
  match goal with
  | A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB
  end.
  cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD)
    by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD)
    by (intro Heq; subst bD; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpc : bH <> b_pc) by (intro Heq; subst; exact (HnvH Hvb)).
  assert (HneDpc : bD <> b_pc) by (intro Heq; subst; exact (HnvD Hvb)).
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_ceil] in Hx end.
  (* 1. height = 20000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._height _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *; try discriminate;
    match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tfloat access_mode] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH end end.
  (* 2. dynamicHeight = 20000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gss in *; try discriminate;
    match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tfloat access_mode] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD end end.
  (* 3. x, y, z *)
  step_seq_set_id SC._x.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle xPos) _ tshort _ = Some ?vx1,
                  Hc2 : Cop.sem_cast ?vx1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrx Hc2) as -> end.
  step_seq_set_id SC._y.
  step_seq_set_id SC._z.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle zPos) _ tshort _ = Some ?vz1,
                  Hc2 : Cop.sem_cast ?vz1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsz Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrz Hc2) as -> end.
  (* 4. *pceil = NULL *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; inv_eexpr end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  match goal with Heq : Some (Vptr ?b0 ?o0) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0,
                  Hc2 : Cop.sem_cast ?v0 _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1;
    apply cast_ptr_same in Hc2; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tptr access_mode Mptr Archi.ptr64] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some _ |- _ => rename Hs into HstPC end end.
  assert (HldH : forall mX,
    Mem.storev Mfloat32 mB (Vptr bH Ptrofs.zero) (Vsingle (f32_z 20000)) = Some mX ->
    forall mY, Mem.storev Mfloat32 mX (Vptr bD Ptrofs.zero) (Vsingle (f32_z 20000)) = Some mY ->
    forall mZ, Mem.storev Mint32 mY (Vptr b_pc o_pc) (Vint (Int.repr 0)) = Some mZ ->
    Mem.loadv Mfloat32 mZ (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\
    Mem.loadv Mint32 mZ (Vptr b_pc o_pc) = Some Vnullptr /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB mZ).
  { intros mX Hst1 mY Hst2 mZ Hst3.
    cbn [Mem.storev Mem.loadv] in *.
    split; [| split].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (left; exact HneHpc).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact HneHD).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1). reflexivity.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3). reflexivity.
    - eapply Mem.unchanged_on_trans;
        [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) _ _ _ _ _ _ Hst1);
          intros i _ [Hv _]; exact (HnvH Hv) |].
      eapply Mem.unchanged_on_trans;
        [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) _ _ _ _ _ _ Hst2);
          intros i _ [Hv _]; exact (HnvD Hv) |].
      apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) _ _ _ _ _ _ Hst3);
        intros i _ [_ Hne]; exact (Hne eq_refl). }
  destruct (HldH _ HstH _ HstD _ HstPC) as (HloadH & HloadPC & Hunc_pc).
  assert (Hfinish : forall mZ leZ t_ret le_f m_f out_f tid,
    Mem.loadv Mfloat32 mZ (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000)) ->
    Mem.loadv Mint32 mZ (Vptr b_pc o_pc) = Some Vnullptr ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB mZ ->
    exec_stmt function_entry2 ge
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      leZ mZ
      (Ssequence (Sset tid (Evar SC._height tfloat)) (Sreturn (Some (Etempvar tid tfloat))))
      t_ret le_f m_f out_f ->
    Mem.free_list m_f (blocks_of_env ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))) = Some m' ->
    outcome_result_value out_f (fn_return SC.f_find_ceil) vres m_f ->
    t_ret = E0 /\ vres = Vsingle (f32_z 20000) /\
    Mem.loadv Mint32 m' (Vptr b_pc o_pc) = Some Vnullptr /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m').
  { intros mZ leZ t_ret le_f m_f out_f tid HlH HlPC Hunc Hret Hfl_m Horv.
    step_seq_set_id tid.
    match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
        inv Hl; [ rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *;
                  match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end
                | rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *; discriminate ] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd; cbn [typeof tfloat access_mode] in *; try discriminate;
        match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end end.
    rewrite HlH in *. clean_some.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
      inv Hr; inv_eexpr end.
    rewrite PTree.gss in *. clean_some.
    cbn [outcome_result_value fn_return SC.f_find_ceil] in Horv.
    destruct Horv as [_ Hc_ret]. cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc_ret. inv Hc_ret.
    assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m mB)
      by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
    match type of Hfl_m with Mem.free_list ?mm _ = Some m' =>
      first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl_m
            | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl_m ] end.
    match type of Hfl_m with Mem.free_list ?mm [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      split; [reflexivity | split; [reflexivity | split]];
      [ cbn [Mem.free_list] in Hfl_m;
        destruct (Mem.free mm b1 0 4) as [mZ1|] eqn:F1; [| discriminate];
        destruct (Mem.free mZ1 b2 0 4) as [mZ2|] eqn:F2; [| discriminate]; inv Hfl_m;
        cbn [Mem.loadv] in *;
        erewrite Mem.load_free; [| exact F2 | left; congruence];
        erewrite Mem.load_free; [| exact F1 | left; congruence];
        exact HlPC
      | eapply (free_two_fresh_unchanged _ _ _ _ b1 b2);
          [ intros b i [Hv _]; exact Hv | assumption | assumption | exact HuAB | exact Hunc | exact Hfl_m ] ] end. }
  (* 5. Now run x / z OOB guards *)
  destruct ( (sx <=? -8192) || (8192 <=? sx) ) eqn:Ex_oob.
  - step_seq_pair.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        step_seq_set_id SC._t'11;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'11 _) _) _ _ _ _,
                      Hfl_m : Mem.free_list _ _ = Some m',
                      Horv : outcome_result_value _ _ _ _ |- _ =>
        destruct (Hfinish _ _ _ _ _ _ SC._t'11 HloadH HloadPC Hunc_pc Hr Hfl_m Horv)
          as (-> & -> & Hpc' & Hunc'); split; [reflexivity | split; [reflexivity | split; assumption]] end.
  - assert (Ez_oob : ((sz <=? -8192) || (8192 <=? sz)) = true).
    { apply Bool.orb_false_iff in Ex_oob as [Ex1 Ex2].
      apply Z.leb_gt in Ex1; apply Z.leb_gt in Ex2.
      apply Bool.orb_true_iff.
      destruct Hoob as [? | [? | [Hz1 | Hz2]]];
        [ lia | lia | left; apply Z.leb_le; lia | right; apply Z.leb_le; lia ]. }
    step_seq_pair.
    2:{ split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
        step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
          match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
    split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
    step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    step_seq_pair.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        step_seq_set_id SC._t'10;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'10 _) _) _ _ _ _,
                      Hfl_m : Mem.free_list _ _ = Some m',
                      Horv : outcome_result_value _ _ _ _ |- _ =>
        destruct (Hfinish _ _ _ _ _ _ SC._t'10 HloadH HloadPC Hunc_pc Hr Hfl_m Horv)
          as (-> & -> & Hpc' & Hunc'); split; [reflexivity | split; [reflexivity | split; assumption]] end.
Qed.

Lemma nullptr_ne_null_false : forall ge m ty v bv,
  Cop.sem_binary_operation ge One Vnullptr (tptr ty) (Vint (Int.repr 0)) (tptr tvoid) m = Some v ->
  Cop.bool_val v tint m = Some bv ->
  bv = false.
Proof.
  intros ge m ty v bv Hcmp Hbv.
  unfold Vnullptr, Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp,
    Cop.cmp_ptr, Val.cmpu, Val.cmpu_bool, Int.cmpu in Hcmp.
  destruct Archi.ptr64; simpl in Hcmp; [discriminate |].
  inv Hcmp. cbn [Cop.bool_val tint] in Hbv.
  rewrite Int.eq_true in Hbv. inv Hbv. reflexivity.
Qed.

(** FULL operational `eval_funcall` for `f_find_wall_collisions_from_list` on `NULL` list (`0`, `m' = m`). *)
Theorem op_find_wall_collisions_from_list_nil : forall ge m data t m' vres,
  eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
    [Vnullptr; data] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vint Int.zero.
Proof.
  intros ge m data t m' vres Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions_from_list] in Hx end.
  (* 4 pure read-only Sset steps: _radius, _x, (_t'45; _t'46; _y), _z *)
  step_seq_set_id SC._radius.
  step_seq_set_id SC._x.
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id SC._t'45.
  step_seq_set_id SC._t'46.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ => inv Hs end.
  step_seq_set_id SC._z.
  (* numCols = 0 *)
  step_seq_set_id SC._numCols.
  (* if (radius > 200.0f) radius = 200.0f — pure read-only, preserves _surfaceNode and _numCols *)
  step_seq_pair.
  2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._radius _) Sskip) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; inv Hb; contradiction end end. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._radius _) Sskip) _ _ _ Out_normal |- _ =>
    assert (Hfp_r : stmt_filter_prefix (fun id => Pos.eqb id SC._surfaceNode || Pos.eqb id SC._numCols)
                      (Sifthenelse (Ebinop Ogt (Etempvar SC._radius tfloat) (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tint)
                        (Sset SC._radius (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat)) Sskip) = true)
      by (vm_compute; reflexivity);
    destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hi Hfp_r) as (-> & -> & _ & Hkeep_r) end.
  (* Swhile (surfaceNode != NULL) breaks immediately because surfaceNode = Vnullptr! *)
  assert (Hsn_null : forall leX,
    leX ! SC._surfaceNode = Some Vnullptr ->
    forall mX tX leY mY outX,
    exec_stmt function_entry2 ge empty_env leX mX
      (Sifthenelse
         (Ebinop One (Etempvar SC._surfaceNode (tptr sn_ty))
            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
         Sskip Sbreak) tX leY mY outX ->
    outX = Out_break /\ leY = leX /\ mY = mX /\ tX = E0).
  { intros leX Hsn mX tX leY mY outX Hite.
    inv Hite. inv_eexpr. rewrite Hsn in *. clean_some.
    match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
      cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _,
                    Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hcmp, Hbv;
      pose proof (nullptr_ne_null_false _ _ _ _ _ Hcmp Hbv) as -> end.
    match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
    repeat split; reflexivity. }
  step_seq_pair.
  2:{ match goal with Hl : exec_stmt _ _ _ ?leW _ (Swhile _ _) _ _ _ _ |- _ =>
        rename Hl into Hwhile_bad;
        assert (HsnW : leW ! SC._surfaceNode = Some Vnullptr)
          by (rewrite Hkeep_r by reflexivity; repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity) end.
      cbn [Swhile] in Hwhile_bad. inv Hwhile_bad;
      (step_seq_pair;
      [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
          destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as [Hbo _]; discriminate Hbo end
      | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as (Hbo & Hle_eq & Hm_eq & Ht_eq); subst;
          match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho; contradiction
                        | Hc : out_normal_or_continue Out_break |- _ => inv Hc end end ]). }
  match goal with Hl : exec_stmt _ _ _ ?leW _ (Swhile _ _) _ _ _ Out_normal |- _ =>
    rename Hl into Hwhile_ok;
    assert (HsnW : leW ! SC._surfaceNode = Some Vnullptr)
      by (rewrite Hkeep_r by reflexivity; repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity);
    assert (HncW : leW ! SC._numCols = Some (Vint Int.zero))
      by (rewrite Hkeep_r by reflexivity; repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity) end.
  cbn [Swhile] in Hwhile_ok. inv Hwhile_ok.
  2,3:(step_seq_pair;
        [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
            destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as [Hbo _]; discriminate Hbo end
        | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
            destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as (Hbo & _); subst;
            match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end end ]).
  step_seq_pair.
  { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as [Hbo _]; discriminate Hbo end. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
    destruct (Hsn_null _ HsnW _ _ _ _ _ Hi) as (Hbo & Hle_eq & Hm_eq & Ht_eq); subst end.
  (* Return numCols = 0 *)
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
    inv Hr; inv_eexpr end.
  rewrite HncW in *. clean_some.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_wall_collisions_from_list] in Ho;
    destruct Ho as [_ Hc2]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc2; inv Hc2 end.
  repeat split; reflexivity.
Qed.

(** FULL operational `eval_funcall` for `f_find_wall_collisions` out-of-bounds early return (`numWalls = 0`, returns `0`). *)
Theorem op_find_wall_collisions_oob_returns_0 : forall ge m b_cd o_cd xPos zPos sx sz t m' vres,
  cenv_has_sc ge ->
  Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_X))) = Some (Vsingle xPos) ->
  Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_Z))) = Some (Vsingle zPos) ->
  f32_to_s16_Z xPos = Some sx ->
  f32_to_s16_Z zPos = Some sz ->
  (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions)
    [Vptr b_cd o_cd] t m' vres ->
  t = E0 /\
  vres = Vint Int.zero /\
  Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_NUMWALLS))) = Some (Vint Int.zero) /\
  Mem.unchanged_on (fun b _ => b <> b_cd) m m'.
Proof.
  intros ge m b_cd o_cd xPos zPos sx sz t m' vres HC Hlx Hlz Hsx Hsz Hoob Hfun.
  pose proof (f32_to_s16_range _ _ Hsx) as Hrx.
  pose proof (f32_to_s16_range _ _ Hsz) as Hrz.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions] in Hx end.
  (* Helper to read float field of colData *)
  assert (Hread_wcd : forall m_in le0 fid ofs v0,
    le0 ! SC._colData = Some (Vptr b_cd o_cd) ->
    (forall co, (genv_cenv ge) ! SC._WallCollisionData = Some co ->
      field_offset ge fid (co_members co) = OK (ofs, Full)) ->
    eval_expr ge empty_env le0 m_in
      (Efield (Ederef (Etempvar SC._colData (tptr wcd_ty)) wcd_ty) fid tfloat) v0 ->
    Mem.loadv Mfloat32 m_in (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr ofs))) = Some v0).
  { intros m_in le0 fid ofs v0 Hcd Hfo Hev.
    inv Hev.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end; [| cbn in *; discriminate].
    match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    cbn [typeof] in *. unfold wcd_ty in *.
    match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd end; cbn [access_mode] in *; try discriminate.
    inv_eexpr. rewrite Hcd in *. clean_some.
    match goal with Hc : (genv_cenv ge) ! _ = Some _, Hf : field_offset _ _ _ = OK _ |- _ =>
      rewrite (Hfo _ Hc) in Hf; inv Hf end.
    match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ => inv Hd end; cbn [tfloat access_mode] in *; try discriminate.
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end.
    eassumption. }
  (* 1. numCollisions = 0 *)
  step_seq_set_id SC._numCollisions.
  (* 2. x = (s16)colData->x *)
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id SC._t'7.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._x tfloat) _ |- _ =>
    eapply (Hread_wcd _ _ SC._x WCD_X) in He;
    [ idtac
    | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
    | exact (fun co Hc => proj1 (wcd_offsets_ge ge co HC Hc)) ];
    rename He into Hx_ld end.
  rewrite Hlx in Hx_ld. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc : Cop.sem_cast (Vsingle xPos) _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hc; pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsx Hc) as -> end end.
  (* 3. z = (s16)colData->z *)
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id SC._t'6.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._z tfloat) _ |- _ =>
    eapply (Hread_wcd _ _ SC._z WCD_Z) in He;
    [ idtac
    | rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity
    | exact (fun co Hc => proj1 (proj2 (proj2 (wcd_offsets_ge ge co HC Hc)))) ];
    rename He into Hz_ld end.
  rewrite Hlz in Hz_ld. clean_some.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ =>
    inv Hs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc : Cop.sem_cast (Vsingle zPos) _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hc; pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsz Hc) as -> end end.
  (* 4. colData->numWalls = 0 *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ => inv Hl end; [| cbn in *; discriminate].
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *. unfold wcd_ty in *.
  match goal with H5 : Tstruct _ _ = Tstruct _ _ |- _ => inv H5 end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd end; cbn [access_mode] in *; try discriminate.
  inv_eexpr. repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  match goal with Heq : Some (Vptr b_cd o_cd) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Hc : (genv_cenv ge) ! _ = Some _, Hf : field_offset _ SC._numWalls _ = OK _ |- _ =>
    rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (wcd_offsets_ge ge _ HC Hc)))))) in Hf; inv Hf end.
  match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc; pose proof (sem_cast_0_s16 _ _ Hc) as -> end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [tshort access_mode] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint16signed _ _ _ = Some _ |- _ => rename Hs into HstNW end end.
  assert (HldNW : forall m_in mW,
    Mem.storev Mint16signed m_in (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_NUMWALLS))) (Vint (Int.repr 0)) = Some mW ->
    Mem.loadv Mint16signed mW (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_NUMWALLS))) = Some (Vint Int.zero) /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m_in mW).
  { intros m_in mW Hst. cbn [Mem.storev Mem.loadv] in *. split.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst).
      cbn [Val.load_result]. rewrite sign_ext_16_small by lia. reflexivity.
    - apply (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst).
      intros i _ Hne; exact (Hne eq_refl). }
  destruct (HldNW _ _ HstNW) as (HloadNW & HuncNW).
  (* 5. Now x / z OOB guards *)
  destruct ((sx <=? -8192) || (8192 <=? sx)) eqn:Ex_oob.
  - step_seq_pair.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
        inv Hr; inv_eexpr end.
      repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
      match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
      match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
        cbn [outcome_result_value fn_return SC.f_find_wall_collisions] in Ho;
        destruct Ho as [_ Hc2]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc2; inv Hc2 end.
      split; [reflexivity | split; [reflexivity | split; assumption]].
  - assert (Ez_oob : ((sz <=? -8192) || (8192 <=? sz)) = true).
    { apply Bool.orb_false_iff in Ex_oob as [Ex1 Ex2].
      apply Z.leb_gt in Ex1; apply Z.leb_gt in Ex2.
      apply Bool.orb_true_iff.
      destruct Hoob as [? | [? | [Hz1 | Hz2]]];
        [ lia | lia | left; apply Z.leb_le; lia | right; apply Z.leb_le; lia ]. }
    step_seq_pair.
    2:{ split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
        step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
          match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
    split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
    step_oob_guard SC._t'1 Hrx. rewrite Ex_oob in *.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    step_seq_pair.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end;
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end end.
    + split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_oob in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
        inv Hr; inv_eexpr end.
      repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)). clean_some.
      match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
      match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
        cbn [outcome_result_value fn_return SC.f_find_wall_collisions] in Ho;
        destruct Ho as [_ Hc2]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc2; inv Hc2 end.
      split; [reflexivity | split; [reflexivity | split; assumption]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Master Export Certificate (`OpSurfaceCollisionCertificate`)          *)
(* ----------------------------------------------------------------------- *)

Definition OpSurfaceCollisionCertificate : Prop :=
  (* 1. Exact CompCert ppc-eabi struct layouts *)
  (sizeof_sc SC._SurfaceNode = Some SN_SIZE /\
   field_off_sc SC._SurfaceNode SC._next = Some SN_NEXT /\
   field_off_sc SC._SurfaceNode SC._surface = Some SN_SURF /\
   sizeof_sc SC._Surface = Some SURF_SIZE /\
   field_off_sc SC._Surface SC._type = Some SURF_TYPE /\
   field_off_sc SC._Surface SC._flags = Some SURF_FLAGS /\
   field_off_sc SC._Surface SC._normal = Some SURF_NORMAL /\
   field_off_sc SC._Surface SC._originOffset = Some SURF_OO /\
   sizeof_sc SC._WallCollisionData = Some WCD_SIZE /\
   field_off_sc SC._WallCollisionData SC._x = Some WCD_X /\
   field_off_sc SC._WallCollisionData SC._y = Some WCD_Y /\
   field_off_sc SC._WallCollisionData SC._z = Some WCD_Z /\
   field_off_sc SC._WallCollisionData SC._offsetY = Some WCD_OFFSETY /\
   field_off_sc SC._WallCollisionData SC._radius = Some WCD_RADIUS /\
   field_off_sc SC._WallCollisionData SC._numWalls = Some WCD_NUMWALLS /\
   field_off_sc SC._WallCollisionData SC._walls = Some WCD_WALLS) /\
  (* 2. Operational f_find_water_level: readonly, NULL, exact JRB 3-box dispatch, seam, Box 51 *)
  (forall ge m vargs t m' vres,
     eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) vargs t m' vres ->
     m' = m /\ t = E0) /\
  (forall ge m x z t m' vres,
     env_regions_null ge m ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) [Vsingle x; Vsingle z] t m' vres ->
     m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000))) /\
  (forall ge m x z t m' vres,
     jrb_env_regions_in_mem ge m ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) [Vsingle x; Vsingle z] t m' vres ->
     m' = m /\ t = E0 /\ vres = Vsingle (jrb_water_level_f32 x z)) /\
  (forall ge m x t m' vres,
     jrb_env_regions_in_mem ge m ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) [Vsingle x; Vsingle (f32_z (-669))] t m' vres ->
     m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000))) /\
  (forall ge m t m' vres,
     jrb_env_regions_in_mem ge m ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) [Vsingle (f32_z (-1800)); Vsingle (f32_z (-1700))] t m' vres ->
     m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000))) /\
  (* 3. Operational f_find_floor_from_list & f_find_floor OOB *)
  (forall ge m sn xv yv zv ph t m' vres,
     cenv_has_sc ge ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list) [sn; xv; yv; zv; ph] t m' vres ->
     (vres = Vnullptr /\ m' = m /\ t = E0) \/
     (t = E0 /\ surface_list_hit true m sn xv yv zv ph m' vres)) /\
  (forall ge m xPos yPos zPos b_pf o_pf sx sz t m' vres,
     Mem.valid_block m b_pf ->
     f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
     (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_floor)
       [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] t m' vres ->
     t = E0 /\ vres = Vsingle (f32_z (-11000)) /\
     Mem.loadv Mint32 m' (Vptr b_pf o_pf) = Some Vnullptr /\
     Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m') /\
  (* 4. Operational f_find_ceil_from_list & f_find_ceil OOB *)
  (forall ge m sn xv yv zv ph t m' vres,
     cenv_has_sc ge ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list) [sn; xv; yv; zv; ph] t m' vres ->
     (vres = Vnullptr /\ m' = m /\ t = E0) \/
     (t = E0 /\ surface_list_hit false m sn xv yv zv ph m' vres)) /\
  (forall ge m xPos yPos zPos b_pc o_pc sx sz t m' vres,
     Mem.valid_block m b_pc ->
     f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
     (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_ceil)
       [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] t m' vres ->
     t = E0 /\ vres = Vsingle (f32_z 20000) /\
     Mem.loadv Mint32 m' (Vptr b_pc o_pc) = Some Vnullptr /\
     Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m') /\
  (* 5. Operational f_find_wall_collisions_from_list (nil) & f_find_wall_collisions OOB *)
  (forall ge m data t m' vres,
     eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list) [Vnullptr; data] t m' vres ->
     m' = m /\ t = E0 /\ vres = Vint Int.zero) /\
  (forall ge m b_cd o_cd xPos zPos sx sz t m' vres,
     cenv_has_sc ge ->
     Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_X))) = Some (Vsingle xPos) ->
     Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_Z))) = Some (Vsingle zPos) ->
     f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
     (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192) ->
     eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr b_cd o_cd] t m' vres ->
     t = E0 /\ vres = Vint Int.zero /\
     Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr WCD_NUMWALLS))) = Some (Vint Int.zero) /\
     Mem.unchanged_on (fun b _ => b <> b_cd) m m').

Theorem op_surface_collision_certified : OpSurfaceCollisionCertificate.
Proof.
  refine (conj sc_struct_layouts_exact
         (conj op_find_water_level_readonly
         (conj op_find_water_level_null
         (conj op_find_water_level_jrb_exact
         (conj op_find_water_level_jrb_seam_neg669
         (conj op_find_water_level_jrb_box51_ignored
         (conj op_find_floor_from_list_on_list
         (conj op_find_floor_oob_returns_neg11000
         (conj op_find_ceil_from_list_on_list
         (conj op_find_ceil_oob_returns_20000
         (conj op_find_wall_collisions_from_list_nil
               op_find_wall_collisions_oob_returns_0))))))))))).
Qed.
