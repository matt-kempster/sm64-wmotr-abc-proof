(* ======================================================================= *)
(* OpSurfaceLoad.v — Stage 2 Operational `ClightBigstep` Soundness on      *)
(* `surface_load.c` -> `surface_collision.c` 16x16 Spatial Partition Seam  *)
(* directly inside `jrb_linked_core` (`SM64.Generated.surface_load`).      *)
(*                                                                          *)
(* Proves directly inside Coq (ZERO `Admitted`, ZERO custom axioms, ZERO   *)
(* `Parameter`s, ZERO unpinned constants):                                 *)
(*   1. `linked_core_preserves_surface_load`: `linkorder`, `cenv_extends`  *)
(*      (exact `ppc-eabi` `Surface`/`SurfaceNode` offsets & sizes), and    *)
(*      symbol resolution for `load_area_terrain`,                         *)
(*      `load_object_collision_model`, `add_surface`,                      *)
(*      `add_surface_to_cell`, `read_surface_data`,                        *)
(*      `clear_dynamic_surfaces`, `lower_cell_index`, `upper_cell_index`,  *)
(*      `clear_spatial_partition`, `gStaticSurfacePartition`, and          *)
(*      `gDynamicSurfacePartition` inside `jrb_linked_core lp`.            *)
(*   2. FULL `eval_funcall` operational bounds on `f_lower_cell_index` &   *)
(*      `f_upper_cell_index`: for EVERY `coord ∈ [-8192, 8192]`            *)
(*      (`LEVEL_BOUNDARY_MAX = 8192`, `CELL_SIZE = 1024`, `NUM_CELLS = 16`),*)
(*      both functions terminate cleanly with `t = E0 /\ m' = m` and       *)
(*      return `Vint idx` with **`0 <= Int.signed idx <= 15`**!            *)
(*      Plus `vm_compute` check that ALL 535 static JRB Area 1 tris and    *)
(*      ALL 164 dynamic mesh tris lie strictly inside `[-8192, 8192]`.     *)
(*   3. Operational `exec_stmt` normal classification & static/dynamic     *)
(*      partition routing on `f_add_surface_to_cell`:                      *)
(*      - `ny > 0.01` -> `SPATIAL_PARTITION_FLOORS (0)`, `sortDir = +1`;   *)
(*      - `ny < -0.01` -> `SPATIAL_PARTITION_CEILS (1)`, `sortDir = -1`;   *)
(*      - otherwise -> `SPATIAL_PARTITION_WALLS (2)`, `sortDir = 0`;       *)
(*      - `dynamic == 0` routes strictly into `gStaticSurfacePartition`,   *)
(*        `dynamic <> 0` routes strictly into `gDynamicSurfacePartition`.  *)
(*   4. FULL `eval_funcall` operational framing on                         *)
(*      `f_clear_spatial_partition` & `f_clear_dynamic_surfaces`:          *)
(*      `clear_spatial_partition(Vptr b_target _)` writes ONLY `b_target`; *)
(*      `clear_dynamic_surfaces()` preserves EVERY byte outside            *)
(*      `{gSurfacesAllocated, gSurfaceNodesAllocated, gDynamicSurfacePartition}`,*)
(*      hence NEVER mutates `gStaticSurfacePartition` or `gSaveBuffer`!    *)
(*   5. Exhaustive `vm_compute` AST audit over ALL 22 internal functions   *)
(*      in `surface_load.prog`: `0 / 22` reference `gSaveBuffer`, and the  *)
(*      entire dynamic pipeline (`clear_dynamic_surfaces`,                 *)
(*      `transform_object_vertices`, `load_object_surfaces`,               *)
(*      `load_object_collision_model`) NEVER references                    *)
(*      `gStaticSurfacePartition` and passes literal `dynamic = 1` to      *)
(*      `add_surface`!                                                     *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_load save_file.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBDynamicMesh.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 0. Shared Substatement Pinning, ClightBigstep Tactics & Cop Helpers     *)
(* ======================================================================= *)

Inductive sub_stmt : statement -> statement -> Prop :=
| sub_refl   : forall s, sub_stmt s s
| sub_seq_l  : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Ssequence s1 s2)
| sub_seq_r  : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Ssequence s1 s2)
| sub_if_t   : forall s c s1 s2, sub_stmt s s1 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_if_e   : forall s c s1 s2, sub_stmt s s2 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_loop_1 : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Sloop s1 s2)
| sub_loop_2 : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Sloop s1 s2)
| sub_sw     : forall s e ls, sub_ls s ls -> sub_stmt s (Sswitch e ls)
with sub_ls : statement -> labeled_statements -> Prop :=
| sub_ls_hd  : forall s lbl st ls, sub_stmt s st -> sub_ls s (LScons lbl st ls)
| sub_ls_tl  : forall s lbl st ls, sub_ls s ls -> sub_ls s (LScons lbl st ls).

Ltac fast_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac resolve_temp_lookup :=
  match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      repeat (rewrite PTree.gso in E by fast_id_neq);
      rewrite PTree.gss in E;
      injection E as <-; clear E
  end.

Ltac clean_typeof :=
  repeat match goal with
  | H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : typeof _ = Tunion _ _  |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : deref_loc (typeof _) _ _ _ _ _ |- _ => cbn [typeof] in H
  | H : assign_loc _ (typeof _) _ _ _ _ _ _ |- _ => cbn [typeof] in H
  end.

Ltac inv_deref H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
  end.

Ltac inv_deref_any :=
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.

Ltac inv_assign H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hsv : Mem.storev _ _ (Vptr _ _) _ = _ |- _ => cbn [Mem.storev] in Hsv
  end.

Lemma sl_co_field_check_ok : forall ce fid ms ofs,
    match field_offset ce fid ms with
    | OK (z, Full) => Z.eqb z ofs
    | _ => false
    end = true ->
    field_offset ce fid ms = OK (ofs, Full).
Proof.
  intros ce fid ms ofs H.
  destruct (field_offset ce fid ms) as [[z [|]]|] eqn:E; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma sl_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma sl_ptrofs_add_unsigned : forall o z,
    0 <= Ptrofs.unsigned o + z <= Ptrofs.max_unsigned ->
    0 <= z <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr z)) = Ptrofs.unsigned o + z.
Proof.
  intros o z Hsum Hz. unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr z Hz).
  apply Ptrofs.unsigned_repr. exact Hsum.
Qed.

Lemma sl_int_sign_ext_16_id : forall z,
    -32768 <= z <= 32767 ->
    Int.sign_ext 16 (Int.repr z) = Int.repr z.
Proof.
  intros z Hz.
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_sign_ext by lia.
  destruct (zlt i 16); [ reflexivity | ].
  change (16 - 1) with 15.
  rewrite !Int.testbit_repr by lia.
  destruct (Z_lt_ge_dec z 0).
  - assert (H15 : Z.testbit z 15 = true).
    { rewrite Z.testbit_true by lia.
      replace (z / 2 ^ 15) with (-1) by (change (2 ^ 15) with 32768; symmetry; apply Zdiv_unique with (z + 32768); lia).
      reflexivity. }
    assert (Hi1 : Z.testbit z i = true).
    { rewrite Z.testbit_true by lia.
      assert (Hpow : 32768 <= 2 ^ i).
      { change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
      replace (z / 2 ^ i) with (-1) by (symmetry; apply Zdiv_unique with (z + 2 ^ i); lia).
      reflexivity. }
    rewrite H15, Hi1. reflexivity.
  - assert (H15 : Z.testbit z 15 = false).
    { rewrite Z.testbit_false by lia.
      replace (z / 2 ^ 15) with 0 by (change (2 ^ 15) with 32768; symmetry; apply Z.div_small; lia).
      reflexivity. }
    assert (Hi0 : Z.testbit z i = false).
    { rewrite Z.testbit_false by lia.
      assert (Hpow : 32768 <= 2 ^ i).
      { change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
      replace (z / 2 ^ i) with 0 by (symmetry; apply Z.div_small; lia).
      reflexivity. }
    rewrite H15, Hi0. reflexivity.
Qed.

Lemma sl_int_signed_repr_16 : forall z,
    -32768 <= z <= 32767 ->
    Int.signed (Int.repr z) = z.
Proof.
  intros z Hz. apply Int.signed_repr.
  unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia.
Qed.

(** One-line exact `Cop` operational helpers for `surface_load.v`. *)
Lemma sl_sem_add_tshort_tint : forall ge a b m,
    sem_binary_operation ge Oadd (Vint a) tshort (Vint b) tint m = Some (Vint (Int.add a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_sub_tshort_tint : forall ge a b m,
    sem_binary_operation ge Osub (Vint a) tshort (Vint b) tint m = Some (Vint (Int.sub a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_sub_tint_tint : forall ge a b m,
    sem_binary_operation ge Osub (Vint a) tint (Vint b) tint m = Some (Vint (Int.sub a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_mul_tint_tint : forall ge a b m,
    sem_binary_operation ge Omul (Vint a) tint (Vint b) tint m = Some (Vint (Int.mul a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_shl_1_10 : forall ge m,
    sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint m =
    Some (Vint (Int.repr 1024)).
Proof. intros; vm_compute; reflexivity. Qed.

Lemma sl_sem_shl_1_6 : forall ge m,
    sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 6)) tint m =
    Some (Vint (Int.repr 64)).
Proof. intros; vm_compute; reflexivity. Qed.

Lemma sl_sem_div_1024 : forall ge a m,
    sem_binary_operation ge Odiv (Vint a) tshort (Vint (Int.repr 1024)) tint m =
    Some (Vint (Int.divs a (Int.repr 1024))).
Proof.
  intros ge a m.
  unfold sem_binary_operation, sem_div, sem_binarith, classify_binarith,
         binarith_type, sem_cast, classify_cast, tshort, tint.
  destruct Archi.ptr64; simpl;
  assert (H0 : Int.eq (Int.repr 1024) Int.zero = false) by (vm_compute; reflexivity);
  assert (H1 : Int.eq (Int.repr 1024) Int.mone = false) by (vm_compute; reflexivity);
  rewrite H0, H1, Bool.andb_false_r; reflexivity.
Qed.

Lemma sl_sem_mod_1024 : forall ge a m,
    sem_binary_operation ge Omod (Vint a) tshort (Vint (Int.repr 1024)) tint m =
    Some (Vint (Int.mods a (Int.repr 1024))).
Proof.
  intros ge a m.
  unfold sem_binary_operation, sem_mod, sem_binarith, classify_binarith,
         binarith_type, sem_cast, classify_cast, tshort, tint.
  destruct Archi.ptr64; simpl;
  assert (H0 : Int.eq (Int.repr 1024) Int.zero = false) by (vm_compute; reflexivity);
  assert (H1 : Int.eq (Int.repr 1024) Int.mone = false) by (vm_compute; reflexivity);
  rewrite H0, H1, Bool.andb_false_r; reflexivity.
Qed.

Lemma sl_sem_lt_tshort_tint : forall ge a b m,
    sem_binary_operation ge Olt (Vint a) tshort (Vint b) tint m = Some (Val.of_bool (Int.lt a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_lt_tint_tint : forall ge a b m,
    sem_binary_operation ge Olt (Vint a) tint (Vint b) tint m = Some (Val.of_bool (Int.lt a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_gt_tshort_tint : forall ge a b m,
    sem_binary_operation ge Ogt (Vint a) tshort (Vint b) tint m = Some (Val.of_bool (Int.lt b a)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_gt_tint_tint : forall ge a b m,
    sem_binary_operation ge Ogt (Vint a) tint (Vint b) tint m = Some (Val.of_bool (Int.lt b a)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_cast_tint_tshort : forall a m,
    sem_cast (Vint a) tint tshort m = Some (Vint (Int.sign_ext 16 a)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_cast_tshort_tshort : forall a m,
    sem_cast (Vint a) tshort tshort m = Some (Vint (Int.sign_ext 16 a)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_cast_ptr_ptr : forall b ofs t1 t2 m,
    sem_cast (Vptr b ofs) (tptr t1) (tptr t2) m = Some (Vptr b ofs).
Proof. intros; unfold sem_cast, classify_cast; destruct Archi.ptr64; reflexivity. Qed.

Lemma sl_sem_gt_tfloat_tdouble : forall ge s d m,
    sem_binary_operation ge Ogt (Vsingle s) tfloat (Vfloat d) tdouble m =
    Some (Val.of_bool (Float.cmp Cgt (Float.of_single s) d)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_lt_tfloat_tdouble : forall ge s d m,
    sem_binary_operation ge Olt (Vsingle s) tfloat (Vfloat d) tdouble m =
    Some (Val.of_bool (Float.cmp Clt (Float.of_single s) d)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_neg_tdouble : forall d m,
    sem_unary_operation Oneg (Vfloat d) tdouble m = Some (Vfloat (Float.neg d)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_and_tuint_tint : forall ge a b m,
    sem_binary_operation ge Oand (Vint a) tuint (Vint b) tint m = Some (Vint (Int.and a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_notbool_tuint : forall a m,
    sem_unary_operation Onotbool (Vint a) tuint m = Some (Val.of_bool (Int.eq a Int.zero)).
Proof.
  intros a m. unfold sem_unary_operation, sem_notbool, bool_val.
  cbn [classify_bool]. destruct (Int.eq a Int.zero); reflexivity.
Qed.

Lemma sl_sem_add_array_int : forall ge b ofs ty n idx m,
    sem_binary_operation ge Oadd (Vptr b ofs) (tarray ty n) (Vint idx) tint m =
    Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints idx)))).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_add_array_tshort : forall ge b ofs ty n idx m,
    sem_binary_operation ge Oadd (Vptr b ofs) (tarray ty n) (Vint idx) tshort m =
    Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints idx)))).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_add_ptr_int : forall ge b ofs ty idx m,
    sem_binary_operation ge Oadd (Vptr b ofs) (tptr ty) (Vint idx) tint m =
    Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints idx)))).
Proof. intros; reflexivity. Qed.

Lemma sl_bool_val_of_bool : forall c ty m bv,
    classify_bool ty = bool_case_i ->
    bool_val (Val.of_bool c) ty m = Some bv ->
    bv = c.
Proof.
  intros [] ty m bv Hc H; unfold bool_val in H; rewrite Hc in H; cbn in H;
    [ rewrite (Int.eq_false Int.one Int.zero) in H by (intro E; discriminate E)
    | rewrite Int.eq_true in H ];
    injection H as <-; reflexivity.
Qed.

Lemma sl_bool_val_int : forall n ty m bv,
    classify_bool ty = bool_case_i ->
    bool_val (Vint n) ty m = Some bv ->
    bv = negb (Int.eq n Int.zero).
Proof.
  intros n ty m bv Hc H. unfold bool_val in H. rewrite Hc in H.
  cbn in H. injection H as <-. reflexivity.
Qed.

(* ======================================================================= *)
(* 1. Linked-Core Preservation, Exact `ppc-eabi` Layout & Resolution       *)
(* ======================================================================= *)

Definition SL_CE : composite_env := prog_comp_env surface_load.prog.

Definition SURF_FLAGS_OFF      : Z := 4.
Definition SURF_NORMAL_OFF     : Z := 28.
Definition VEC3F_X_OFF         : Z := 0.
Definition VEC3F_Y_OFF         : Z := 4.
Definition SURF_NORMAL_Y_OFF   : Z := 32. (* 28 + 4 *)
Definition SURFNODE_NEXT_OFF   : Z := 0.
Definition SURFNODE_SIZE       : Z := 8.

Lemma sl_ce_offsets_exact :
  exists co_surf co_vec co_node,
    SL_CE ! surface_load._Surface = Some co_surf /\
    field_offset SL_CE surface_load._flags  (co_members co_surf) = OK (SURF_FLAGS_OFF, Full) /\
    field_offset SL_CE surface_load._normal (co_members co_surf) = OK (SURF_NORMAL_OFF, Full) /\
    SL_CE ! surface_load.__732 = Some co_vec /\
    field_offset SL_CE surface_load._x (co_members co_vec) = OK (VEC3F_X_OFF, Full) /\
    field_offset SL_CE surface_load._y (co_members co_vec) = OK (VEC3F_Y_OFF, Full) /\
    SL_CE ! surface_load._SurfaceNode = Some co_node /\
    field_offset SL_CE surface_load._next (co_members co_node) = OK (SURFNODE_NEXT_OFF, Full) /\
    sizeof SL_CE (Tstruct surface_load._SurfaceNode noattr) = SURFNODE_SIZE.
Proof.
  assert (H : match SL_CE ! surface_load._Surface, SL_CE ! surface_load.__732, SL_CE ! surface_load._SurfaceNode with
              | Some cs, Some cv, Some cn =>
                  (match field_offset SL_CE surface_load._flags  (co_members cs) with OK (z, Full) => Z.eqb z SURF_FLAGS_OFF | _ => false end) &&
                  (match field_offset SL_CE surface_load._normal (co_members cs) with OK (z, Full) => Z.eqb z SURF_NORMAL_OFF | _ => false end) &&
                  (match field_offset SL_CE surface_load._x (co_members cv) with OK (z, Full) => Z.eqb z VEC3F_X_OFF | _ => false end) &&
                  (match field_offset SL_CE surface_load._y (co_members cv) with OK (z, Full) => Z.eqb z VEC3F_Y_OFF | _ => false end) &&
                  (match field_offset SL_CE surface_load._next (co_members cn) with OK (z, Full) => Z.eqb z SURFNODE_NEXT_OFF | _ => false end) &&
                  Z.eqb (sizeof SL_CE (Tstruct surface_load._SurfaceNode noattr)) SURFNODE_SIZE
              | _, _, _ => false
              end = true) by (vm_compute; reflexivity).
  destruct (SL_CE ! surface_load._Surface) as [cs|] eqn:E1; [ | discriminate H ].
  destruct (SL_CE ! surface_load.__732) as [cv|] eqn:E2; [ | discriminate H ].
  destruct (SL_CE ! surface_load._SurfaceNode) as [cn|] eqn:E3; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as (((((H1 & H2) & H3) & H4) & H5) & H6).
  exists cs, cv, cn. repeat split;
    first [ apply sl_co_field_check_ok; assumption
          | apply Z.eqb_eq; exact H6
          | reflexivity ].
Qed.

Lemma sl_ce_members_complete :
  match SL_CE ! surface_load._Surface, SL_CE ! surface_load.__732, SL_CE ! surface_load._SurfaceNode with
  | Some cs, Some cv, Some cn =>
      complete_members SL_CE (co_members cs) &&
      complete_members SL_CE (co_members cv) &&
      complete_members SL_CE (co_members cn) &&
      complete_type SL_CE (Tstruct surface_load._SurfaceNode noattr)
  | _, _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma SL_CE_eq : SL_CE = prog_comp_env surface_load.prog.
Proof. reflexivity. Qed.

Opaque SL_CE.

Lemma sl_genv_cenv_globalenv : forall p, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

Definition cenv_has_surface_load (ce : composite_env) : Prop :=
  (exists co_surf,
     ce ! surface_load._Surface = Some co_surf /\
     field_offset ce surface_load._flags  (co_members co_surf) = OK (SURF_FLAGS_OFF, Full) /\
     field_offset ce surface_load._normal (co_members co_surf) = OK (SURF_NORMAL_OFF, Full)) /\
  (exists co_vec,
     ce ! surface_load.__732 = Some co_vec /\
     field_offset ce surface_load._x (co_members co_vec) = OK (VEC3F_X_OFF, Full) /\
     field_offset ce surface_load._y (co_members co_vec) = OK (VEC3F_Y_OFF, Full)) /\
  (exists co_node,
     ce ! surface_load._SurfaceNode = Some co_node /\
     field_offset ce surface_load._next (co_members co_node) = OK (SURFNODE_NEXT_OFF, Full) /\
     sizeof ce (Tstruct surface_load._SurfaceNode noattr) = SURFNODE_SIZE).

Theorem jrb_linked_core_has_surface_load_cenv : forall lp,
    jrb_linked_core lp ->
    cenv_has_surface_load (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  rewrite sl_genv_cenv_globalenv.
  assert (Hext : forall id co, SL_CE ! id = Some co -> (prog_comp_env lp) ! id = Some co).
  { intros id co Hco.
    pose proof (linkorder_genv_cenv_extends lp surface_load.prog id co (jrb_core_LO_surface_load lp Hcore)) as Hext0.
    rewrite sl_genv_cenv_globalenv in Hext0.
    rewrite SL_CE_eq in Hco. exact (Hext0 Hco). }
  destruct sl_ce_offsets_exact as (cs & cv & cn & Hs & Hf & Hn & Hv & Hx & Hy & Hnd & Hnx & Hsz).
  pose proof sl_ce_members_complete as Hcomp.
  rewrite Hs, Hv, Hnd in Hcomp. rewrite !andb_true_iff in Hcomp.
  destruct Hcomp as (((Hcs & Hcv) & Hcn) & Hct).
  unfold cenv_has_surface_load. repeat split.
  - exists cs. repeat split.
    + exact (Hext _ _ Hs).
    + rewrite (field_offset_stable _ _ Hext _ _ Hcs). exact Hf.
    + rewrite (field_offset_stable _ _ Hext _ _ Hcs). exact Hn.
  - exists cv. repeat split.
    + exact (Hext _ _ Hv).
    + rewrite (field_offset_stable _ _ Hext _ _ Hcv). exact Hx.
    + rewrite (field_offset_stable _ _ Hext _ _ Hcv). exact Hy.
  - exists cn. repeat split.
    + exact (Hext _ _ Hnd).
    + rewrite (field_offset_stable _ _ Hext _ _ Hcn). exact Hnx.
    + rewrite (sizeof_stable _ _ Hext _ Hct). exact Hsz.
Qed.

(** **LINKED-CORE RESOLUTION THEOREM 1 (`linked_core_preserves_surface_load`)**:
    In EVERY linked core program `lp` (`jrb_linked_core lp`):
    - `linkorder surface_load.prog lp` and `cenv_has_surface_load (genv_cenv (globalenv lp))`,
    - ALL 9 `surface_load` functions (`load_area_terrain`, `load_object_collision_model`,
      `add_surface`, `add_surface_to_cell`, `read_surface_data`, `clear_dynamic_surfaces`,
      `lower_cell_index`, `upper_cell_index`, `clear_spatial_partition`) resolve identically
      to their lifted `-DVERSION_JP=1` `Internal` Clight definitions in `globalenv lp`, AND
    - Both `gStaticSurfacePartition` and `gDynamicSurfacePartition` resolve in `globalenv lp`! *)
Theorem linked_core_preserves_surface_load : forall lp,
    jrb_linked_core lp ->
    linkorder surface_load.prog lp /\
    cenv_has_surface_load (genv_cenv (globalenv lp)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._load_area_terrain = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_load_area_terrain)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._load_object_collision_model = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_load_object_collision_model)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._add_surface = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_add_surface)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._add_surface_to_cell = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_add_surface_to_cell)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._read_surface_data = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_read_surface_data)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._clear_dynamic_surfaces = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_clear_dynamic_surfaces)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._lower_cell_index = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_lower_cell_index)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._upper_cell_index = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_upper_cell_index)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._clear_spatial_partition = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_load.f_clear_spatial_partition)) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._gStaticSurfacePartition = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) surface_load._gDynamicSurfacePartition = Some b).
Proof.
  intros lp Hcore.
  pose proof (jrb_core_LO_surface_load lp Hcore) as LO.
  split; [ exact LO | ].
  split; [ exact (jrb_linked_core_has_surface_load_cenv lp Hcore) | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact LO | vm_compute; reflexivity ] | ].
  split; [ eapply SymbolicLinking.linkorder_resolves_symbol; [ exact LO | vm_compute; reflexivity ]
         | eapply SymbolicLinking.linkorder_resolves_symbol; [ exact LO | vm_compute; reflexivity ] ].
Qed.

(* ======================================================================= *)
(* 2. FULL `eval_funcall` Bounds on `lower_cell_index` & `upper_cell_index`*)
(* ======================================================================= *)

(** Exact integer arithmetic helper for `Int.divs (Int.repr c) (Int.repr 1024)`
    and `Int.mods (Int.repr c) (Int.repr 1024)` over `0 <= c <= 16384`. *)
Lemma sl_divs_1024_nonneg : forall c,
    0 <= c <= 16384 ->
    Int.divs (Int.repr c) (Int.repr 1024) = Int.repr (c / 1024) /\
    Int.mods (Int.repr c) (Int.repr 1024) = Int.repr (c mod 1024).
Proof.
  intros c Hc.
  unfold Int.divs, Int.mods.
  rewrite (sl_int_signed_repr_16 c ltac:(lia)).
  rewrite (sl_int_signed_repr_16 1024 ltac:(lia)).
  rewrite Z.quot_div_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  split; reflexivity.
Qed.

Lemma sl_int_add_repr : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma sl_int_sub_repr : forall a b, Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof.
  intros a b. unfold Int.sub. apply Int.eqm_samerepr.
  apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

(** **FULL `eval_funcall` THEOREM 2a (`op_lower_cell_index_bounds`)**:
    For ANY `coord ∈ [-8192, 8192]` (`LEVEL_BOUNDARY_MAX = 8192`, `CELL_SIZE = 1024`),
    FULL `eval_funcall` on `surface_load.f_lower_cell_index` is pure (`t = E0 /\ m' = m`)
    and returns `Vint idx` with **`0 <= Int.signed idx <= 15`**!
    (Even at the boundary `coord = +8192`: `16384 / 1024 = 16`, `16384 mod 1024 = 0 < 50`,
    so `index--` yields `15 <= 15`!) *)
Theorem op_lower_cell_index_bounds :
  forall ge m coord t m' vres,
    -8192 <= coord <= 8192 ->
    eval_funcall function_entry2 ge m (Internal surface_load.f_lower_cell_index)
      [Vint (Int.repr coord)] t m' vres ->
    exists idx,
      t = E0 /\ m' = m /\ vres = Vint idx /\ 0 <= Int.signed idx <= 15.
Proof.
  intros ge m coord t m' vres Hcoord Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars surface_load.f_lower_cell_index) with (@nil (ident * type)) in *.
  change (fn_params surface_load.f_lower_cell_index) with ((surface_load._coord, tshort) :: nil) in *.
  change (fn_return surface_load.f_lower_cell_index) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [surface_load.f_lower_cell_index fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  (* Step 1: coord = (s16)(coord + 8192) *)
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._coord _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 8192) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite sl_sem_add_tshort_tint in Ha; injection Ha as <- end.
  match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
  rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (coord + 8192) ltac:(lia)) in *.
  set (c := coord + 8192) in *.
  assert (Hc_bnd : 0 <= c <= 16384) by (unfold c; lia).
  (* Step 2: if (coord < 0) coord = 0 -> always false since c >= 0! *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
               inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                 destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hc0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; rewrite sl_sem_lt_tshort_tint in Hlt; injection Hlt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  assert (Hlt_f : Int.lt (Int.repr c) (Int.repr 0) = false)
    by (unfold Int.lt; rewrite !sl_int_signed_repr_16 by lia; destruct (zlt c 0); [ lia | reflexivity ]).
  rewrite Hlt_f in *.
  match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
  (* Step 3: index = (s16)(coord / (1 << 10)) *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._index _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with Hd : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hd; rewrite sl_sem_div_1024 in Hd; injection Hd as <- end.
  destruct (sl_divs_1024_nonneg c Hc_bnd) as [Hdiv Hmod].
  rewrite Hdiv in *.
  assert (Hq_bnd : 0 <= c / 1024 <= 16).
  { split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia ]. }
  match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
  rewrite (sl_int_sign_ext_16_id (c / 1024) ltac:(lia)) in *.
  set (q := c / 1024) in *.
  (* Step 4: if (coord % 1024 < 50) index = index - 1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
               inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                 destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : eval_expr _ _ _ _ (Ebinop Omod _ _ _) _ |- _ =>
    inv Hm; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with Hmo : sem_binary_operation _ Omod _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hmo; rewrite sl_sem_mod_1024 in Hmo; injection Hmo as <- end.
  rewrite Hmod in *.
  match goal with H50 : eval_expr _ _ _ _ (Econst_int (Int.repr 50) _) _ |- _ =>
    inv H50; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; rewrite sl_sem_lt_tint_tint in Hlt; injection Hlt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  set (r := c mod 1024) in *.
  assert (Hr_bnd : 0 <= r < 1024) by (unfold r; apply Z_mod_lt; lia).
  assert (Hdivmod : c = 1024 * q + r) by (unfold q, r; apply Z.div_mod; lia).
  set (q1 := if zlt r 50 then q - 1 else q).
  assert (Hq1_bnd : -1 <= q1 <= 15).
  { unfold q1. destruct (zlt r 50); lia. }
  match goal with
  | Hbr : exec_stmt _ _ _ _ ?m0 (if ?b then _ else _) ?tA ?leA ?mA Out_normal,
    Hrest0 : exec_stmt _ _ _ ?leA ?mA (Ssequence (Sifthenelse _ _ _) (Sreturn _)) ?tB ?leB ?mB ?out0 |- _ =>
    assert (Hstep4 : exists le_s4,
              le_s4 ! surface_load._index = Some (Vint (Int.repr q1)) /\
              tA = E0 /\ mA = m0 /\
              exec_stmt function_entry2 ge empty_env le_s4 m0
                (Ssequence
                  (Sifthenelse (Ebinop Olt (Etempvar surface_load._index tshort)
                                 (Econst_int (Int.repr 0) tint) tint)
                    (Sset surface_load._index (Ecast (Econst_int (Int.repr 0) tint) tshort))
                    Sskip)
                  (Sreturn (Some (Etempvar surface_load._index tshort))))
                tB leB mB out0)
  end.
  { unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    unfold q1. destruct (zlt r 50).
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hc1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hs; rewrite sl_sem_sub_tshort_tint in Hs; injection Hs as <- end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      rewrite sl_int_sub_repr, (sl_int_sign_ext_16_id (q - 1) ltac:(lia)) in *.
      eexists; repeat split; [ | eassumption ]; rewrite PTree.gss; reflexivity.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      eexists; repeat split; [ | eassumption ]; rewrite PTree.gss; reflexivity. }
  destruct Hstep4 as (le_s4 & Hidx4 & -> & -> & Hrest).
  (* Step 5: if (index < 0) index = 0; return index *)
  inv Hrest; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                 inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                   destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ].
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hidx4 in *. match goal with E : Some (Vint (Int.repr q1)) = Some _ |- _ => injection E as <- end.
  match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; rewrite sl_sem_lt_tshort_tint in Hlt; injection Hlt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  destruct (zlt q1 0).
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tshort_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
    exists (Int.repr 0). repeat split; try reflexivity; rewrite sl_int_signed_repr_16 by lia; lia.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hidx4 in *. match goal with E : Some (Vint (Int.repr q1)) = Some _ |- _ => injection E as <- end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tshort_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id q1 ltac:(lia)) in *.
    exists (Int.repr q1). repeat split; try reflexivity; rewrite sl_int_signed_repr_16 by lia; lia.
Qed.

(** Helper: evaluate `((2 * 8192) / (1 << 10)) - 1 = 15` directly in `f_upper_cell_index`. *)
Lemma eval_num_cells_index_15 : forall ge le m v,
    eval_expr ge empty_env le m
      (Ebinop Osub
        (Ebinop Odiv
          (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
        (Econst_int (Int.repr 1) tint) tint) v ->
    v = Vint (Int.repr 15).
Proof.
  intros ge le m v H.
  inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ].
  match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv Hd; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
    inv Hm; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
    inv H2; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H8 : eval_expr _ _ _ _ (Econst_int (Int.repr 8192) _) _ |- _ =>
    inv H8; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1' : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1'; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_mul_tint_tint in Hs; injection Hs as <- end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    assert (Hdiv16 : sem_binary_operation ge Odiv (Vint (Int.mul (Int.repr 2) (Int.repr 8192))) tint
                       (Vint (Int.repr 1024)) tint m = Some (Vint (Int.repr 16))) by (vm_compute; reflexivity);
    cbn [typeof] in Hs; rewrite Hdiv16 in Hs; injection Hs as <- end.
  match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_sub_tint_tint in Hs; injection Hs as <- end.
  rewrite sl_int_sub_repr. reflexivity.
Qed.

(** **FULL `eval_funcall` THEOREM 2b (`op_upper_cell_index_bounds`)**:
    For ANY `coord ∈ [-8192, 8192]`, FULL `eval_funcall` on
    `surface_load.f_upper_cell_index` is pure (`t = E0 /\ m' = m`) and returns
    `Vint idx` with **`0 <= Int.signed idx <= 15`**! *)
Theorem op_upper_cell_index_bounds :
  forall ge m coord t m' vres,
    -8192 <= coord <= 8192 ->
    eval_funcall function_entry2 ge m (Internal surface_load.f_upper_cell_index)
      [Vint (Int.repr coord)] t m' vres ->
    exists idx,
      t = E0 /\ m' = m /\ vres = Vint idx /\ 0 <= Int.signed idx <= 15.
Proof.
  intros ge m coord t m' vres Hcoord Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars surface_load.f_upper_cell_index) with (@nil (ident * type)) in *.
  change (fn_params surface_load.f_upper_cell_index) with ((surface_load._coord, tshort) :: nil) in *.
  change (fn_return surface_load.f_upper_cell_index) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [surface_load.f_upper_cell_index fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  (* Step 1: coord = (s16)(coord + 8192) *)
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._coord _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 8192) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite sl_sem_add_tshort_tint in Ha; injection Ha as <- end.
  match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
  rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (coord + 8192) ltac:(lia)) in *.
  set (c := coord + 8192) in *.
  assert (Hc_bnd : 0 <= c <= 16384) by (unfold c; lia).
  (* Step 2: if (coord < 0) coord = 0 -> always false since c >= 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
               inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                 destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hc0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; rewrite sl_sem_lt_tshort_tint in Hlt; injection Hlt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  assert (Hlt_f : Int.lt (Int.repr c) (Int.repr 0) = false)
    by (unfold Int.lt; rewrite !sl_int_signed_repr_16 by lia; destruct (zlt c 0); [ lia | reflexivity ]).
  rewrite Hlt_f in *.
  match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
  (* Step 3: index = (s16)(coord / 1024) *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._index _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with Hd : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hd; rewrite sl_sem_div_1024 in Hd; injection Hd as <- end.
  destruct (sl_divs_1024_nonneg c Hc_bnd) as [Hdiv Hmod].
  rewrite Hdiv in *.
  assert (Hq_bnd : 0 <= c / 1024 <= 16).
  { split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia ]. }
  match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
  rewrite (sl_int_sign_ext_16_id (c / 1024) ltac:(lia)) in *.
  set (q := c / 1024) in *.
  (* Step 4: if (coord % 1024 > 1024 - 50) index = index + 1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
               inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                 destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : eval_expr _ _ _ _ (Ebinop Omod _ _ _) _ |- _ =>
    inv Hm; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._coord _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with Hmo : sem_binary_operation _ Omod _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hmo; rewrite sl_sem_mod_1024 in Hmo; injection Hmo as <- end.
  rewrite Hmod in *.
  match goal with Hsub : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv Hsub; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H10 : eval_expr _ _ _ _ (Econst_int (Int.repr 10) _) _ |- _ =>
    inv H10; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_shl_1_10 in Hs; injection Hs as <- end.
  match goal with H50 : eval_expr _ _ _ _ (Econst_int (Int.repr 50) _) _ |- _ =>
    inv H50; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite sl_sem_sub_tint_tint in Hs; injection Hs as <- end.
  rewrite sl_int_sub_repr in *.
  match goal with Hgt : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hgt; rewrite sl_sem_gt_tint_tint in Hgt; injection Hgt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  set (r := c mod 1024) in *.
  assert (Hr_bnd : 0 <= r < 1024) by (unfold r; apply Z_mod_lt; lia).
  set (q1 := if zlt 974 r then q + 1 else q).
  assert (Hq1_bnd : 0 <= q1 <= 17).
  { unfold q1. destruct (zlt 974 r); lia. }
  match goal with
  | Hbr : exec_stmt _ _ _ _ ?m0 (if ?b then _ else _) ?tA ?leA ?mA Out_normal,
    Hrest0 : exec_stmt _ _ _ ?leA ?mA (Ssequence (Sifthenelse _ _ _) (Sreturn _)) ?tB ?leB ?mB ?out0 |- _ =>
    assert (Hstep4 : exists le_s4,
              le_s4 ! surface_load._index = Some (Vint (Int.repr q1)) /\
              tA = E0 /\ mA = m0 /\
              exec_stmt function_entry2 ge empty_env le_s4 m0
                (Ssequence
                  (Sifthenelse
                    (Ebinop Ogt (Etempvar surface_load._index tshort)
                      (Ebinop Osub
                        (Ebinop Odiv
                          (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
                          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
                        (Econst_int (Int.repr 1) tint) tint) tint)
                    (Sset surface_load._index
                      (Ecast
                        (Ebinop Osub
                          (Ebinop Odiv
                            (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
                          (Econst_int (Int.repr 1) tint) tint) tshort))
                    Sskip)
                  (Sreturn (Some (Etempvar surface_load._index tshort))))
                tB leB mB out0)
  end.
  { unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    unfold q1. destruct (zlt 974 r).
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hc1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hs; rewrite sl_sem_add_tshort_tint in Hs; injection Hs as <- end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (q + 1) ltac:(lia)) in *.
      eexists; repeat split; [ | eassumption ]; rewrite PTree.gss; reflexivity.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      eexists; repeat split; [ | eassumption ]; rewrite PTree.gss; reflexivity. }
  destruct Hstep4 as (le_s4 & Hidx4 & -> & -> & Hrest).
  (* Step 5: if (index > 15) index = 15; return index *)
  inv Hrest; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                 inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                   destruct b; [ inv Hb; congruence | inv Hb; congruence ] end end ].
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hidx4 in *. match goal with E : Some (Vint (Int.repr q1)) = Some _ |- _ => injection E as <- end.
  match goal with H15 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    apply eval_num_cells_index_15 in H15; subst end.
  match goal with Hgt : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hgt; rewrite sl_sem_gt_tshort_tint in Hgt; injection Hgt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  destruct (zlt 15 q1).
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._index _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with H15 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      apply eval_num_cells_index_15 in H15; subst end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 15 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tshort_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 15 ltac:(lia)) in *.
    exists (Int.repr 15). repeat split; try reflexivity; rewrite sl_int_signed_repr_16 by lia; lia.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._index _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hidx4 in *. match goal with E : Some (Vint (Int.repr q1)) = Some _ |- _ => injection E as <- end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tshort_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id q1 ltac:(lia)) in *.
    exists (Int.repr q1). repeat split; try reflexivity; rewrite sl_int_signed_repr_16 by lia; lia.
Qed.

(** Direct `vm_compute` check that ALL 535 static tris in `JRBGeometry.jrb_area1_tris`
    AND ALL 164 local tris of the 3 JRB dynamic meshes (`sliding_box_tris`,
    `floating_platform_tris`, `ship3_tris`) have X/Z strictly inside `[-8192, 8192]`. *)
Definition tri_xz_in_level_bounds (t : tri) : bool :=
  (-8192 <=? tri_min_x t) && (tri_max_x t <=? 8192) &&
  (-8192 <=? tri_min_z t) && (tri_max_z t <=? 8192).

Theorem jrb_all_static_and_dynamic_tris_in_level_bounds :
  forallb tri_xz_in_level_bounds jrb_area1_tris = true /\
  forallb tri_xz_in_level_bounds sliding_box_tris = true /\
  forallb tri_xz_in_level_bounds floating_platform_tris = true /\
  forallb tri_xz_in_level_bounds ship3_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 3. Operational `exec_stmt` Normal Classification & Partition Routing    *)
(* ======================================================================= *)

Definition f64_001 : float := Float.of_bits (Int64.repr 4576918229304087675).

(** Exact substatement extraction from `surface_load.f_add_surface_to_cell`:
    - `s_classify_surface_normal`: `if (ny > 0.01) { listIndex=0; sortDir=1; } else if (ny < -0.01) { listIndex=1; sortDir=-1; } else { listIndex=2; sortDir=0; ... }`
    - `s_select_partition`: `if (dynamic) list = &gDynamicSurfacePartition[cellZ][cellX][listIndex]; else list = &gStaticSurfacePartition[cellZ][cellX][listIndex];` *)
Definition s_classify_surface_normal : statement :=
  match surface_load.f_add_surface_to_cell.(fn_body) with
  | Ssequence _ (Ssequence sc _) => sc
  | _ => Sskip
  end.

Definition s_select_partition : statement :=
  match surface_load.f_add_surface_to_cell.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sp _)))) => sp
  | _ => Sskip
  end.

Lemma s_add_surface_to_cell_parts_pinned :
  sub_stmt s_classify_surface_normal surface_load.f_add_surface_to_cell.(fn_body) /\
  sub_stmt s_select_partition surface_load.f_add_surface_to_cell.(fn_body).
Proof.
  split.
  - cbv [s_classify_surface_normal surface_load.f_add_surface_to_cell fn_body].
    apply sub_seq_r. apply sub_seq_l. apply sub_refl.
  - cbv [s_select_partition surface_load.f_add_surface_to_cell fn_body].
    do 4 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

(** Helper: evaluate `surface->normal.y` lvalue in `f_add_surface_to_cell`. *)
Lemma eval_surf_normal_y : forall ge le m bs os ny v,
    cenv_has_surface_load (genv_cenv ge) ->
    le ! surface_load._surface = Some (Vptr bs os) ->
    Ptrofs.unsigned os + 48 <= Ptrofs.max_unsigned ->
    Mem.load Mfloat32 m bs (Ptrofs.unsigned os + SURF_NORMAL_Y_OFF) = Some (Vsingle ny) ->
    eval_expr ge empty_env le m
      (Efield
        (Efield
          (Ederef (Etempvar surface_load._surface (tptr (Tstruct surface_load._Surface noattr)))
            (Tstruct surface_load._Surface noattr))
          surface_load._normal (Tstruct surface_load.__732 noattr))
        surface_load._y tfloat) v ->
    v = Vsingle ny.
Proof.
  intros ge le m bs os ny v Hce Hle Hos Hny He.
  destruct Hce as ((co_s & Hcos & _ & Hfn) & (co_v & Hcov & _ & Hfy) & _).
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ surface_load._y _) _ _ _ |- _ =>
    inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ surface_load._normal _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ surface_load._normal _) _ _ _ |- _ =>
    inv Hl1; clean_typeof end.
  match goal with He2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He2; inv_deref_any end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._surface _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite Ptrofs.add_assoc in *.
  assert (Hsum : Ptrofs.add (Ptrofs.repr SURF_NORMAL_OFF) (Ptrofs.repr VEC3F_Y_OFF) = Ptrofs.repr SURF_NORMAL_Y_OFF)
    by (vm_compute; reflexivity).
  rewrite Hsum in *.
  match goal with Hos' : Ptrofs.unsigned ?o + 48 <= Ptrofs.max_unsigned |- _ =>
    pose proof (Ptrofs.unsigned_range o);
    rewrite (sl_ptrofs_add_unsigned o SURF_NORMAL_Y_OFF ltac:(unfold SURF_NORMAL_Y_OFF; lia)
               ltac:(unfold SURF_NORMAL_Y_OFF; rewrite sl_ptrofs_max_unsigned; lia)) in * end.
  rewrite Hny in *.
  match goal with E : Some (Vsingle ny) = Some _ |- _ => injection E as <- end.
  reflexivity.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3a (`op_add_surface_normal_classification`)**:
    On `s_classify_surface_normal` (directly inside `surface_load.f_add_surface_to_cell`):
    1. **Floor** (`ny > 0.01`): `listIndex = 0` (`SPATIAL_PARTITION_FLOORS`), `sortDir = +1`, `m' = m`;
    2. **Ceiling** (`~(ny > 0.01) /\ ny < -0.01`): `listIndex = 1` (`SPATIAL_PARTITION_CEILS`), `sortDir = -1`, `m' = m`;
    3. **Wall** (`~(ny > 0.01) /\ ~(ny < -0.01)`): `listIndex = 2` (`SPATIAL_PARTITION_WALLS`), `sortDir = 0`! *)
Theorem op_add_surface_normal_classification :
  forall ge le m bs os ny t le' m' out,
    cenv_has_surface_load (genv_cenv ge) ->
    le ! surface_load._surface = Some (Vptr bs os) ->
    Ptrofs.unsigned os + 48 <= Ptrofs.max_unsigned ->
    Mem.load Mfloat32 m bs (Ptrofs.unsigned os + SURF_NORMAL_Y_OFF) = Some (Vsingle ny) ->
    exec_stmt function_entry2 ge empty_env le m s_classify_surface_normal t le' m' out ->
    t = E0 /\ out = Out_normal /\
    (Float.cmp Cgt (Float.of_single ny) f64_001 = true ->
       m' = m /\
       le' ! surface_load._listIndex = Some (Vint (Int.repr 0)) /\
       le' ! surface_load._sortDir = Some (Vint (Int.repr 1))) /\
    (Float.cmp Cgt (Float.of_single ny) f64_001 = false ->
     Float.cmp Clt (Float.of_single ny) (Float.neg f64_001) = true ->
       m' = m /\
       le' ! surface_load._listIndex = Some (Vint (Int.repr 1)) /\
       le' ! surface_load._sortDir = Some (Vint (Int.repr (-1)))) /\
    (Float.cmp Cgt (Float.of_single ny) f64_001 = false ->
     Float.cmp Clt (Float.of_single ny) (Float.neg f64_001) = false ->
       le' ! surface_load._listIndex = Some (Vint (Int.repr 2)) /\
       le' ! surface_load._sortDir = Some (Vint (Int.repr 0))).
Proof.
  intros ge le m bs os ny t le' m' out Hce Hle Hos Hny Hexec.
  cbv [s_classify_surface_normal surface_load.f_add_surface_to_cell fn_body] in Hexec.
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._t'9 _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Efield _ surface_load._y _) _ |- _ =>
    pose proof (eval_surf_normal_y _ _ _ _ _ _ _ Hce Hle Hos Hny He) as ->; clear He end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._t'9 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_float _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hgt : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hgt; rewrite sl_sem_gt_tfloat_tdouble in Hgt; injection Hgt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
  change (Float.of_bits (Int64.repr 4576918229304087675)) with f64_001 in *.
  destruct (Float.cmp Cgt (Float.of_single ny) f64_001) eqn:Egt.
  - (* Branch 1: Floor (listIndex = 0, sortDir = 1) *)
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._listIndex _) _) _ _ _ _ |- _ =>
      inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset surface_load._listIndex _) _ _ _ _ |- _ => inv H1 end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset surface_load._sortDir _) _ _ _ _ |- _ => inv H2 end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
      inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
    rewrite (sl_int_sign_ext_16_id 1 ltac:(lia)) in *.
    repeat split; try reflexivity; intros; try discriminate;
      repeat split; try reflexivity;
      [ rewrite PTree.gso by fast_id_neq | ]; rewrite PTree.gss; reflexivity.
  - (* Branch 2 & 3: Ceiling or Wall *)
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'10 _) _) _ _ _ _ |- _ =>
      inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Sset surface_load._t'10 _) _ _ _ _ |- _ => inv H1 end.
    assert (Hle' : (PTree.set surface_load._t'9 (Vsingle ny) le) ! surface_load._surface = Some (Vptr bs os))
      by (rewrite PTree.gso by fast_id_neq; exact Hle).
    match goal with He : eval_expr _ _ _ _ (Efield _ surface_load._y _) _ |- _ =>
      pose proof (eval_surf_normal_y _ _ _ _ _ _ _ Hce Hle' Hos Hny He) as ->; clear He end.
    match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi2 end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._t'10 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
      inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_float _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hn; rewrite sl_sem_neg_tdouble in Hn; injection Hn as <- end.
    match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hlt; rewrite sl_sem_lt_tfloat_tdouble in Hlt; injection Hlt as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      apply sl_bool_val_of_bool in Hb; [ subst | reflexivity ] end.
    change (Float.of_bits (Int64.repr 4576918229304087675)) with f64_001 in *.
    destruct (Float.cmp Clt (Float.of_single ny) (Float.neg f64_001)) eqn:Elt.
    + (* Branch 2: Ceiling (listIndex = 1, sortDir = -1) *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._listIndex _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Sset surface_load._listIndex _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with H1c : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv H1c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      rewrite (sl_int_sign_ext_16_id 1 ltac:(lia)) in *.
      match goal with H2 : exec_stmt _ _ _ _ _ (Sset surface_load._sortDir _) _ _ _ _ |- _ => inv H2 end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
        inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with H1c : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv H1c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
        cbn [typeof sem_unary_operation sem_neg classify_neg] in Hn; injection Hn as <- end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      assert (Hneg1 : Int.sign_ext 16 (Int.neg (Int.repr 1)) = Int.repr (-1)) by (vm_compute; reflexivity).
      rewrite Hneg1 in *.
      repeat split; try reflexivity; intros; try discriminate;
        repeat split; try reflexivity;
        [ rewrite PTree.gso by fast_id_neq | ]; rewrite PTree.gss; reflexivity.
    + (* Branch 3: Wall (listIndex = 2, sortDir = 0; remaining tail only sets _t'12/_t'13/_t'2/_t'11 and flags) *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._listIndex _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Sset surface_load._listIndex _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with H2c : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
        inv H2c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      rewrite (sl_int_sign_ext_16_id 2 ltac:(lia)) in *.
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._sortDir _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Sset surface_load._sortDir _) _ _ _ _ |- _ => inv H2 end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with H0c : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv H0c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hcast : sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hcast; rewrite sl_sem_cast_tint_tshort in Hcast; injection Hcast as <- end.
      rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
      (* Show the remaining X-projection flag statement never writes _listIndex or _sortDir,
         never emits trace events, and always exits Out_normal! *)
      assert (Htail_pres : forall le0 m0 t_tail le_tail m_tail out_tail,
                le0 ! surface_load._listIndex = Some (Vint (Int.repr 2)) ->
                le0 ! surface_load._sortDir = Some (Vint (Int.repr 0)) ->
                exec_stmt function_entry2 ge empty_env le0 m0
                  (Ssequence
                    (Ssequence
                      (Sset surface_load._t'12
                        (Efield (Efield (Ederef (Etempvar surface_load._surface (tptr (Tstruct surface_load._Surface noattr)))
                                          (Tstruct surface_load._Surface noattr))
                                  surface_load._normal (Tstruct surface_load.__732 noattr)) surface_load._x tfloat))
                      (Sifthenelse
                        (Ebinop Olt (Etempvar surface_load._t'12 tfloat)
                          (Eunop Oneg (Econst_float (Float.of_bits (Int64.repr 4604543309418378297)) tdouble) tdouble) tint)
                        (Sset surface_load._t'2 (Econst_int (Int.repr 1) tint))
                        (Ssequence
                          (Sset surface_load._t'13
                            (Efield (Efield (Ederef (Etempvar surface_load._surface (tptr (Tstruct surface_load._Surface noattr)))
                                              (Tstruct surface_load._Surface noattr))
                                      surface_load._normal (Tstruct surface_load.__732 noattr)) surface_load._x tfloat))
                          (Sset surface_load._t'2
                            (Ecast
                              (Ebinop Ogt (Etempvar surface_load._t'13 tfloat)
                                (Econst_float (Float.of_bits (Int64.repr 4604543309418378297)) tdouble) tint) tbool)))))
                    (Sifthenelse (Etempvar surface_load._t'2 tint)
                      (Ssequence
                        (Sset surface_load._t'11
                          (Efield (Ederef (Etempvar surface_load._surface (tptr (Tstruct surface_load._Surface noattr)))
                                    (Tstruct surface_load._Surface noattr)) surface_load._flags tschar))
                        (Sassign
                          (Efield (Ederef (Etempvar surface_load._surface (tptr (Tstruct surface_load._Surface noattr)))
                                    (Tstruct surface_load._Surface noattr)) surface_load._flags tschar)
                          (Ebinop Oor (Etempvar surface_load._t'11 tschar)
                            (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 3) tint) tint) tint)))
                      Sskip))
                  t_tail le_tail m_tail out_tail ->
                t_tail = E0 /\ out_tail = Out_normal /\
                le_tail ! surface_load._listIndex = Some (Vint (Int.repr 2)) /\
                le_tail ! surface_load._sortDir = Some (Vint (Int.repr 0))).
      { intros le_t0 m_t0 t_tail le_tail m_tail out_tail Hli Hsd Htx.
        inv Htx.
        - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'12 _) _) _ _ _ _ |- _ =>
            inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'12 _) _ _ _ _ |- _ => inv Hs end.
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
          match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end;
          [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'2 _) _ _ _ _ |- _ => inv Hs end
          | match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'13 _) _) _ _ _ _ |- _ =>
              inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end;
            match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'13 _) _ _ _ _ |- _ => inv Hs end;
            match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'2 _) _ _ _ _ |- _ => inv Hs end ];
          (match goal with Hfl : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar surface_load._t'2 _) _ _) _ _ _ _ |- _ => inv Hfl end;
           match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end;
           [ match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'11 _) _) _ _ _ _ |- _ =>
               inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end;
             match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'11 _) _ _ _ _ |- _ => inv Hs end;
             match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end;
             repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); assumption
           | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
             repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); assumption ]).
        - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'12 _) _) _ _ _ _ |- _ =>
            inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'12 _) _ _ _ _ |- _ => inv Hs end.
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
          match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
          + match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'2 _) _ _ _ _ |- _ => inv Hs; congruence end.
          + match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'13 _) _) _ _ _ _ |- _ =>
              inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
            match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'2 _) _ _ _ _ |- _ => inv Hs; congruence end. }
      match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset surface_load._t'12 _) _) _) _ _ _ _ |- _ =>
        rename Hx into Hx_tail end.
      apply Htail_pres in Hx_tail;
        [ destruct Hx_tail as (Ht_fin & Hout_fin & Hli_fin & Hsd_fin)
        | rewrite PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity
        | rewrite PTree.gss; reflexivity ].
      subst.
      repeat split; try reflexivity; intros; try discriminate; repeat split; assumption.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3b (`op_add_surface_partition_routing`)**:
    On `s_select_partition` (directly inside `surface_load.f_add_surface_to_cell`):
    - When `dynamic == 0` (`Int.zero`), `list` is set strictly to `Vptr b_static _`
      (pointing into `gStaticSurfacePartition`)!
    - When `dynamic <> 0` (`Int.eq dyn Int.zero = false`), `list` is set strictly
      to `Vptr b_dyn _` (pointing into `gDynamicSurfacePartition`)! *)
Theorem op_add_surface_partition_routing :
  forall (ge : genv) le m b_static b_dyn dyn cx cz li t le' m' out,
    Genv.find_symbol ge surface_load._gStaticSurfacePartition = Some b_static ->
    Genv.find_symbol ge surface_load._gDynamicSurfacePartition = Some b_dyn ->
    le ! surface_load._dynamic = Some (Vint dyn) ->
    le ! surface_load._cellX = Some (Vint cx) ->
    le ! surface_load._cellZ = Some (Vint cz) ->
    le ! surface_load._listIndex = Some (Vint li) ->
    exec_stmt function_entry2 ge empty_env le m s_select_partition t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    (dyn = Int.zero -> exists ofs, le' ! surface_load._list = Some (Vptr b_static ofs)) /\
    (Int.eq dyn Int.zero = false -> exists ofs, le' ! surface_load._list = Some (Vptr b_dyn ofs)).
Proof.
  intros ge le m b_static b_dyn dyn cx cz li t le' m' out
         Hsym_st Hsym_dy Hdyn Hcx Hcz Hli Hexec.
  cbv [s_select_partition surface_load.f_add_surface_to_cell fn_body] in Hexec.
  inv Hexec.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._dynamic _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hdyn in *. match goal with E : Some (Vint dyn) = Some _ |- _ => injection E as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_int in Hb; [ subst | reflexivity ] end.
  destruct (Int.eq dyn Int.zero) eqn:Eeq.
  - (* Static branch: dynamic == 0 -> &gStaticSurfacePartition[cellZ][cellX][listIndex] *)
    cbn [negb] in *.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._list _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._listIndex _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (Tstruct surface_load._SurfaceNode noattr) 3)) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (Tstruct surface_load._SurfaceNode noattr) 3)) _ _ _ |- _ =>
      inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._cellX _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (tarray (Tstruct surface_load._SurfaceNode noattr) 3) 16)) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (tarray (Tstruct surface_load._SurfaceNode noattr) 3) 16)) _ _ _ |- _ =>
      inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._cellZ _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Evar surface_load._gStaticSurfacePartition _) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._gStaticSurfacePartition _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hsym_st in *. match goal with E : Some b_static = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cellZ _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hcz in *. match goal with E : Some (Vint cz) = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cellX _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hcx in *. match goal with E : Some (Vint cx) = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._listIndex _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hli in *. match goal with E : Some (Vint li) = Some _ |- _ => injection E as <- end.
    repeat match goal with Hadd : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
      cbn [typeof] in Hadd; rewrite sl_sem_add_array_tshort in Hadd; injection Hadd as <- end.
    repeat split; try reflexivity.
    + intros _. eexists. rewrite PTree.gss. reflexivity.
    + intro Hne. discriminate Hne.
  - (* Dynamic branch: dynamic <> 0 -> &gDynamicSurfacePartition[cellZ][cellX][listIndex] *)
    cbn [negb] in *.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._list _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._listIndex _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (Tstruct surface_load._SurfaceNode noattr) 3)) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (Tstruct surface_load._SurfaceNode noattr) 3)) _ _ _ |- _ =>
      inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._cellX _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (tarray (Tstruct surface_load._SurfaceNode noattr) 3) 16)) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (tarray (Tstruct surface_load._SurfaceNode noattr) 3) 16)) _ _ _ |- _ =>
      inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar surface_load._cellZ _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Evar surface_load._gDynamicSurfacePartition _) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._gDynamicSurfacePartition _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hsym_dy in *. match goal with E : Some b_dyn = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cellZ _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hcz in *. match goal with E : Some (Vint cz) = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cellX _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hcx in *. match goal with E : Some (Vint cx) = Some _ |- _ => injection E as <- end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._listIndex _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hli in *. match goal with E : Some (Vint li) = Some _ |- _ => injection E as <- end.
    repeat match goal with Hadd : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
      cbn [typeof] in Hadd; rewrite sl_sem_add_array_tshort in Hadd; injection Hadd as <- end.
    repeat split; try reflexivity.
    + intro Hz. subst. rewrite Int.eq_true in Eeq. discriminate Eeq.
    + intros _. eexists. rewrite PTree.gss. reflexivity.
Qed.

(* ======================================================================= *)
(* 4. FULL `eval_funcall` Framing on `clear_spatial_partition` &           *)
(*    `clear_dynamic_surfaces` (Preserves `gStaticSurfacePartition` &      *)
(*    `gSaveBuffer`!)                                                      *)
(* ======================================================================= *)

(** Helper: `assign_loc` at block `b_target` preserves all blocks `b <> b_target`. *)
Lemma assign_loc_unchanged_other_blocks : forall ce ty m b_target ofs bf v m',
    assign_loc ce ty m b_target ofs bf v m' ->
    Mem.unchanged_on (fun b _ => b <> b_target) m m'.
Proof.
  intros ce ty m b_target ofs bf v m' Ha.
  inv Ha.
  - cbn [Mem.storev] in *. eapply Mem.store_unchanged_on; [ eassumption | ].
    intros i _ Hneq. exact (Hneq eq_refl).
  - eapply Mem.storebytes_unchanged_on; [ eassumption | ].
    intros i _ Hneq. exact (Hneq eq_refl).
  - match goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end.
    cbn [Mem.storev] in *.
    eapply Mem.store_unchanged_on; [ eassumption | ].
    intros i _ Hneq. exact (Hneq eq_refl).
Qed.

(** Helper: executing one `( *cells)[k].next = NULL` assignment only writes `b_target`. *)
Lemma exec_clear_cell_slot_unchanged : forall ge le m b_target ofs k t le' m' out,
    cenv_has_surface_load (genv_cenv ge) ->
    le ! surface_load._cells = Some (Vptr b_target ofs) ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign
        (Efield
          (Ederef
            (Ebinop Oadd
              (Ederef
                (Etempvar surface_load._cells (tptr (tarray (Tstruct surface_load._SurfaceNode noattr) 3)))
                (tarray (Tstruct surface_load._SurfaceNode noattr) 3))
              (Econst_int (Int.repr k) tint)
              (tptr (Tstruct surface_load._SurfaceNode noattr)))
            (Tstruct surface_load._SurfaceNode noattr))
          surface_load._next
          (tptr (Tstruct surface_load._SurfaceNode noattr)))
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
      t le' m' out ->
    t = E0 /\ le' = le /\ out = Out_normal /\
    Mem.unchanged_on (fun b _ => b <> b_target) m m'.
Proof.
  intros ge le m b_target ofs k t le' m' out Hce Hcells Hexec.
  inv Hexec.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ surface_load._next _) _ _ _ |- _ =>
    inv Hl; clean_typeof end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ (Tstruct surface_load._SurfaceNode noattr)) _ |- _ =>
    inv He; inv_deref_any end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (Tstruct surface_load._SurfaceNode noattr)) _ _ _ |- _ =>
    inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Etempvar surface_load._cells _) _) _ |- _ =>
    inv He; inv_deref_any end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Etempvar surface_load._cells _) _) _ _ _ |- _ =>
    inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cells _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hcells in *. match goal with E : Some (Vptr b_target ofs) = Some _ |- _ => injection E as <- end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr k) _) _ |- _ =>
    inv Hk; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite sl_sem_add_array_int in Ha; injection Ha as <- end.
  refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
  eapply assign_loc_unchanged_other_blocks; eassumption.
Qed.

(** Generic `exec_Sloop` invariant induction principle (pure `ClightBigstep` induction!). *)
Lemma exec_Sloop_skip_preserves_inv :
  forall ge e s1 (I : temp_env -> mem -> Prop) (R : mem -> mem -> Prop),
    (forall m, R m m) ->
    (forall m1 m2 m3, R m1 m2 -> R m2 m3 -> R m1 m3) ->
    (forall le m t le' m' out,
       I le m ->
       exec_stmt function_entry2 ge e le m s1 t le' m' out ->
       t = E0 /\ R m m' /\
       ((out = Out_normal \/ out = Out_continue) -> I le' m') /\
       (out = Out_normal \/ out = Out_continue \/ out = Out_break)) ->
    forall le m t le' m' out,
      exec_stmt function_entry2 ge e le m (Sloop s1 Sskip) t le' m' out ->
      I le m ->
      t = E0 /\ R m m' /\ out = Out_normal.
Proof.
  intros ge e s1 I R Hrefl Htrans Hstep.
  remember (Sloop s1 Sskip) as sloop eqn:Eloop.
  intros le m t le' m' out Hexec.
  induction Hexec; try discriminate Eloop; injection Eloop as -> ->; intro HI.
  - (* exec_Sloop_stop1: s1 exits with out_break_or_return out1 out -> must be Out_break -> out = Out_normal! *)
    destruct (Hstep _ _ _ _ _ _ HI Hexec) as (Ht & HR & _ & Hout).
    destruct Hout as [-> | [-> | ->]]; inv H.
    exact (conj eq_refl (conj HR eq_refl)).
  - (* exec_Sloop_stop2: Sskip exits with out_break_or_return -> impossible! *)
    inv Hexec2; inv H0.
  - (* exec_Sloop_loop: s1 continues, Sskip runs, loop continues *)
    destruct (Hstep _ _ _ _ _ _ HI Hexec1) as (Ht1 & HR1 & HI1 & _).
    assert (HI_mid : I le1 m1) by (apply HI1; inv H; auto).
    inv Hexec2.
    match goal with
    | IH : Sloop _ _ = Sloop _ _ -> _ |- _ =>
        destruct (IH eq_refl HI_mid) as (Ht3 & HR3 & Hout3)
    | IH : _ -> Sloop _ _ = Sloop _ _ -> _ |- _ =>
        destruct (IH Hstep eq_refl HI_mid) as (Ht3 & HR3 & Hout3)
    end.
    subst. exact (conj eq_refl (conj (Htrans _ _ _ HR1 HR3) eq_refl)).
Qed.

(** **FULL `eval_funcall` FRAMING THEOREM 4a (`op_clear_spatial_partition_only_writes_target_block`)**:
    In ANY linked program `ge` with `cenv_has_surface_load (genv_cenv ge)`,
    FULL `eval_funcall` on `surface_load.f_clear_spatial_partition(Vptr b_target ofs0)`
    writes **ONLY** to block `b_target`:
      `t = E0 /\ vres = Vundef /\ Mem.unchanged_on (fun b _ => b <> b_target) m m'`! *)
Theorem op_clear_spatial_partition_only_writes_target_block :
  forall ge m b_target ofs0 t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    eval_funcall function_entry2 ge m (Internal surface_load.f_clear_spatial_partition)
      [Vptr b_target ofs0] t m' vres ->
    t = E0 /\ vres = Vundef /\
    Mem.unchanged_on (fun b _ => b <> b_target) m m'.
Proof.
  intros ge m b_target ofs0 t m' vres Hce Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars surface_load.f_clear_spatial_partition) with (@nil (ident * type)) in *.
  change (fn_params surface_load.f_clear_spatial_partition) with
    ((surface_load._cells, tptr (tarray (Tstruct surface_load._SurfaceNode noattr) 3)) :: nil) in *.
  change (fn_return surface_load.f_clear_spatial_partition) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [surface_load.f_clear_spatial_partition fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  (* Step 1: Sset _i ... (only touches _i, leaves _cells = Vptr b_target ofs0 and m unchanged!) *)
  match goal with Hset : exec_stmt _ _ _ _ _ (Sset surface_load._i _) _ _ _ _ |- _ => inv Hset end.
  (* Step 2: Apply exec_Sloop_skip_preserves_inv with invariant `exists ofs, le ! _cells = Some (Vptr b_target ofs)` *)
  set (Inv := fun (le0 : temp_env) (_ : mem) => exists ofs, le0 ! surface_load._cells = Some (Vptr b_target ofs)).
  set (Rel := fun m0 m1 => Mem.unchanged_on (fun b _ => b <> b_target) m0 m1).
  match goal with Hloop : exec_stmt _ _ _ _ _ (Sloop ?s_loop Sskip) _ _ _ _ |- _ =>
    pose proof (exec_Sloop_skip_preserves_inv ge empty_env s_loop Inv Rel
                  (fun m0 => Mem.unchanged_on_refl _ m0)
                  (fun m0 m1 m2 H1 H2 => Mem.unchanged_on_trans _ _ _ _ H1 H2)) as Hlp end.
  assert (Hstep : forall le0 m0 t0 le1 m1 out0,
            Inv le0 m0 ->
            exec_stmt function_entry2 ge empty_env le0 m0
              (match surface_load.f_clear_spatial_partition.(fn_body) with
               | Ssequence _ (Sloop s1 Sskip) => s1
               | _ => Sskip
               end) t0 le1 m1 out0 ->
            t0 = E0 /\ Rel m0 m1 /\
            ((out0 = Out_normal \/ out0 = Out_continue) -> Inv le1 m1) /\
            (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)).
  { intros le_l0 m_l0 t_l0 le_l1 m_l1 out_l0 [ofs Hcells] Hbody.
    cbv [surface_load.f_clear_spatial_partition fn_body] in Hbody.
    inv Hbody.
    - (* Loop guard passed (i-- was nonzero) -> 3 slot clears + cells++ *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset surface_load._t'1 _) _) _) _ _ _ _ |- _ =>
        inv Hg; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'1 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._i _) _ _ _ _ |- _ => inv H3; congruence end
                            | match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'1 _) _) _ _ _ _ |- _ =>
        inv H2; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3 end.
      match goal with H4 : exec_stmt _ _ _ _ _ (Sset surface_load._i _) _ _ _ _ |- _ => inv H4 end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ => inv Hi end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end;
      [ match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end
      | match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr; congruence end ].
      match goal with Hseq : exec_stmt _ _ _ ?le_mid _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        assert (Hcells1 : le_mid ! surface_load._cells = Some (Vptr b_target ofs))
          by (repeat (rewrite PTree.gso by fast_id_neq); exact Hcells) end.
      (* Slot 0 *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 0 _ _ _ _ Hce Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 0 _ _ _ _ Hce Hcells1 Ha) as (-> & -> & _ & Hu0); clear Ha end.
      (* Slot 1 *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 1 _ _ _ _ Hce Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 1 _ _ _ _ Hce Hcells1 Ha) as (-> & -> & _ & Hu1); clear Ha end.
      (* Slot 2 *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 2 _ _ _ _ Hce Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_unchanged _ _ _ _ _ 2 _ _ _ _ Hce Hcells1 Ha) as (-> & -> & _ & Hu2); clear Ha end.
      (* cells++ stays in b_target! *)
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._cells _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_load._cells _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Hcells1 in *. match goal with E : Some (Vptr b_target ofs) = Some _ |- _ => injection E as <- end.
      match goal with H1c : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv H1c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Ha; rewrite sl_sem_add_ptr_int in Ha; injection Ha as <- end.
      split; [ reflexivity | split; [ | split ] ].
      + unfold Rel. eapply Mem.unchanged_on_trans; [ exact Hu0 | ].
        eapply Mem.unchanged_on_trans; [ exact Hu1 | exact Hu2 ].
      + intros _. eexists. rewrite PTree.gss. reflexivity.
      + left. reflexivity.
    - (* Loop guard exited via Sbreak -> m unchanged! *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset surface_load._t'1 _) _) _) _ _ _ _ |- _ =>
        inv Hg; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'1 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._i _) _ _ _ _ |- _ => inv H3; congruence end
                            | match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'1 _) _) _ _ _ _ |- _ =>
        inv H2; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H3 end.
      match goal with H4 : exec_stmt _ _ _ _ _ (Sset surface_load._i _) _ _ _ _ |- _ => inv H4 end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ => inv Hi end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end;
      [ match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end
      | match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end ].
      split; [ reflexivity | split; [ | split ] ].
      + apply Mem.unchanged_on_refl.
      + intros [Habs | Habs]; discriminate Habs.
      + right; right; reflexivity. }
  cbv [surface_load.f_clear_spatial_partition fn_body] in Hstep.
  match goal with Hloop : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
    rename Hloop into Hloop_fin end.
  destruct (Hlp Hstep _ _ _ _ _ _ Hloop_fin) as (Ht_lp & Hunch & Hout_lp).
  { exists ofs0. rewrite PTree.gso by fast_id_neq. rewrite PTree.gss. reflexivity. }
  subst.
  match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  exact (conj eq_refl (conj eq_refl Hunch)).
Qed.

(** **FULL `eval_funcall` FRAMING THEOREM 4b (`op_clear_dynamic_surfaces_preserves_static_and_save`)**:
    In ANY linked program `ge` with `cenv_has_surface_load (genv_cenv ge)` and
    resolved `clear_spatial_partition` / `gDynamicSurfacePartition` /
    `gSurfacesAllocated` / `gSurfaceNodesAllocated`, FULL `eval_funcall` on
    `surface_load.f_clear_dynamic_surfaces`:
    - Always terminates with `t = E0 /\ vres = Vundef`;
    - Preserves EVERY byte outside `{b_surf_alloc, b_node_alloc, b_dyn}`:
      **`Mem.unchanged_on (fun b _ => b <> b_surf_alloc /\ b <> b_node_alloc /\ b <> b_dyn) m m'`**,
      which in particular preserves EVERY byte of **`gStaticSurfacePartition`**
      and **`gSaveBuffer`** (since distinct global symbols occupy distinct CompCert blocks)! *)
Theorem op_clear_dynamic_surfaces_preserves_static_and_save :
  forall ge m b_sa b_na b_dyn b_clr t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    Genv.find_symbol ge surface_load._gSurfacesAllocated = Some b_sa ->
    Genv.find_symbol ge surface_load._gSurfaceNodesAllocated = Some b_na ->
    Genv.find_symbol ge surface_load._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge surface_load._clear_spatial_partition = Some b_clr ->
    Genv.find_funct_ptr ge b_clr = Some (Internal surface_load.f_clear_spatial_partition) ->
    eval_funcall function_entry2 ge m (Internal surface_load.f_clear_dynamic_surfaces) nil t m' vres ->
    t = E0 /\ vres = Vundef /\
    Mem.unchanged_on (fun b _ => b <> b_sa /\ b <> b_na /\ b <> b_dyn) m m'.
Proof.
  intros ge m b_sa b_na b_dyn b_clr t m' vres Hce Hsa Hna Hdyn Hclr Hfp_clr Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars surface_load.f_clear_dynamic_surfaces) with (@nil (ident * type)) in *.
  change (fn_params surface_load.f_clear_dynamic_surfaces) with (@nil (ident * type)) in *.
  change (fn_return surface_load.f_clear_dynamic_surfaces) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [surface_load.f_clear_dynamic_surfaces fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset surface_load._t'1 _) _ _ _ _ |- _ => inv H end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hi end.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
  - (* Time-stop NOT active: copy 2 counts + clear_spatial_partition(&gDynamicSurfacePartition[0][0]) *)
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset surface_load._t'3 _) _) _) _ _ _ _ |- _ =>
      inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'3 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                            | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end ] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'3 _) _) _ _ _ _ |- _ =>
      inv H2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'3 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar surface_load._gSurfacesAllocated _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._gSurfacesAllocated _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hsa in *. match goal with E : Some b_sa = Some _ |- _ => injection E as <- end.
    match goal with Hla : assign_loc _ _ _ b_sa _ _ _ _ |- _ =>
      pose proof (assign_loc_unchanged_other_blocks _ _ _ _ _ _ _ _ Hla) as Hu_sa; clear Hla end.
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset surface_load._t'2 _) _) _) _ _ _ _ |- _ =>
      inv Hseq; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'2 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                            | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end ] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset surface_load._t'2 _) _) _ _ _ _ |- _ =>
      inv H2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset surface_load._t'2 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar surface_load._gSurfaceNodesAllocated _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._gSurfaceNodesAllocated _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hna in *. match goal with E : Some b_na = Some _ |- _ => injection E as <- end.
    match goal with Hla : assign_loc _ _ _ b_na _ _ _ _ |- _ =>
      pose proof (assign_loc_unchanged_other_blocks _ _ _ _ _ _ _ _ Hla) as Hu_na; clear Hla end.
    (* Call to clear_spatial_partition(&gDynamicSurfacePartition[0][0]) *)
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
    match goal with He : eval_expr _ _ _ _ (Evar surface_load._clear_spatial_partition _) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._clear_spatial_partition _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hclr in *. match goal with E : Some b_clr = Some _ |- _ => injection E as <- end.
    rewrite Genv.find_funct_find_funct_ptr, Hfp_clr in *.
    match goal with E : Some (Internal surface_load.f_clear_spatial_partition) = Some _ |- _ =>
      injection E; intros; subst end.
    match goal with Hel : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hel end.
    match goal with Hel : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with He : eval_expr _ _ _ _ (Evar surface_load._gDynamicSurfacePartition _) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar surface_load._gDynamicSurfacePartition _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hdyn in *. match goal with E : Some b_dyn = Some _ |- _ => injection E as <- end.
    repeat match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    repeat match goal with Ha : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
      cbn [typeof] in Ha; rewrite sl_sem_add_array_int in Ha; injection Ha as <- end.
    match goal with Htf : type_of_fundef (Internal surface_load.f_clear_spatial_partition) = Tfunction _ _ _ |- _ =>
      cbv [type_of_fundef type_of_function surface_load.f_clear_spatial_partition fn_params fn_return fn_callconv type_of_params] in Htf;
      injection Htf; intros; subst end.
    match goal with Hc : sem_cast (Vptr b_dyn _) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hc; rewrite sl_sem_cast_ptr_ptr in Hc; injection Hc as <- end.
    match goal with Hfcall : eval_funcall _ _ _ (Internal surface_load.f_clear_spatial_partition) _ _ _ _ |- _ =>
      destruct (op_clear_spatial_partition_only_writes_target_block _ _ _ _ _ _ _ Hce Hfcall) as (-> & _ & Hu_dyn) end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    refine (conj eq_refl (conj eq_refl _)).
    eapply Mem.unchanged_on_trans.
    + eapply Mem.unchanged_on_implies; [ exact Hu_sa | intros b _ (Hne1 & _ & _) _; exact Hne1 ].
    + eapply Mem.unchanged_on_trans.
      * eapply Mem.unchanged_on_implies; [ exact Hu_na | intros b _ (_ & Hne2 & _) _; exact Hne2 ].
      * eapply Mem.unchanged_on_implies; [ exact Hu_dyn | intros b _ (_ & _ & Hne3) _; exact Hne3 ].
  - (* Time-stop active -> Sskip -> exact no-op *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    exact (conj eq_refl (conj eq_refl (Mem.unchanged_on_refl _ _))).
Qed.

(* ======================================================================= *)
(* 5. Exhaustive `vm_compute` AST Audit Across ALL 22 `surface_load` Fns   *)
(* ======================================================================= *)

Fixpoint expr_mentions_ident (id : ident) (e : expr) : bool :=
  match e with
  | Evar x _ => Pos.eqb x id
  | Etempvar x _ => Pos.eqb x id
  | Ederef e1 _ => expr_mentions_ident id e1
  | Eaddrof e1 _ => expr_mentions_ident id e1
  | Eunop _ e1 _ => expr_mentions_ident id e1
  | Ebinop _ e1 e2 _ => expr_mentions_ident id e1 || expr_mentions_ident id e2
  | Ecast e1 _ => expr_mentions_ident id e1
  | Efield e1 _ _ => expr_mentions_ident id e1
  | _ => false
  end.

Fixpoint stmt_mentions_ident (id : ident) (s : statement) : bool :=
  match s with
  | Sassign e1 e2 => expr_mentions_ident id e1 || expr_mentions_ident id e2
  | Sset _ e1 => expr_mentions_ident id e1
  | Scall _ e1 args => expr_mentions_ident id e1 || existsb (expr_mentions_ident id) args
  | Sbuiltin _ _ _ args => existsb (expr_mentions_ident id) args
  | Ssequence s1 s2 => stmt_mentions_ident id s1 || stmt_mentions_ident id s2
  | Sifthenelse e1 s1 s2 =>
      expr_mentions_ident id e1 || stmt_mentions_ident id s1 || stmt_mentions_ident id s2
  | Sloop s1 s2 => stmt_mentions_ident id s1 || stmt_mentions_ident id s2
  | Sreturn (Some e1) => expr_mentions_ident id e1
  | Sswitch e1 ls => expr_mentions_ident id e1 || ls_mentions_ident id ls
  | Slabel _ s1 => stmt_mentions_ident id s1
  | _ => false
  end
with ls_mentions_ident (id : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_mentions_ident id s || ls_mentions_ident id rest
  end.

(** Check that every `add_surface(surf, dyn)` call inside `s` passes literal `Econst_int (Int.repr 1)`! *)
Fixpoint stmt_all_add_surface_dynamic_true (s : statement) : bool :=
  match s with
  | Scall _ (Evar fn _) args =>
      if Pos.eqb fn surface_load._add_surface then
        match args with
        | _ :: Econst_int n _ :: nil => Z.eqb (Int.signed n) 1
        | _ => false
        end
      else true
  | Ssequence s1 s2 => stmt_all_add_surface_dynamic_true s1 && stmt_all_add_surface_dynamic_true s2
  | Sifthenelse _ s1 s2 => stmt_all_add_surface_dynamic_true s1 && stmt_all_add_surface_dynamic_true s2
  | Sloop s1 s2 => stmt_all_add_surface_dynamic_true s1 && stmt_all_add_surface_dynamic_true s2
  | Sswitch _ ls => ls_all_add_surface_dynamic_true ls
  | Slabel _ s1 => stmt_all_add_surface_dynamic_true s1
  | _ => true
  end
with ls_all_add_surface_dynamic_true (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_all_add_surface_dynamic_true s && ls_all_add_surface_dynamic_true rest
  end.

Definition sl_internal_fns : list (ident * function) :=
  flat_map (fun gd => match gd with
                      | (id, Gfun (Internal f)) => [(id, f)]
                      | _ => []
                      end) (prog_defs surface_load.prog).

(** **EXHAUSTIVE `surface_load.prog` AST FRAMING THEOREM 5 (`surface_load_dynamic_path_framing_exact`)**:
    Verified directly by `vm_compute` across ALL 22 internal functions of
    `SM64.Generated.surface_load`:
    1. Exact count = 22 internal functions.
    2. **ZERO (`0 / 22`)** functions in `surface_load.prog` mention `gSaveBuffer`.
    3. `gStaticSurfacePartition` is mentioned ONLY in `clear_static_surfaces`
       and `add_surface_to_cell` (its `dynamic == 0` branch).
    4. The entire per-frame dynamic collision pipeline
       (`clear_dynamic_surfaces`, `transform_object_vertices`,
        `load_object_surfaces`, `load_object_collision_model`) NEVER mentions
       `gStaticSurfacePartition`, `clear_static_surfaces`, or `load_area_terrain`,
       AND EVERY `add_surface` call inside `load_object_surfaces` and
       `load_object_collision_model` passes literal `dynamic = 1` (`TRUE`)! *)
Theorem surface_load_dynamic_path_framing_exact :
  length sl_internal_fns = 22%nat /\
  forallb (fun p => negb (stmt_mentions_ident save_file._gSaveBuffer (fn_body (snd p)))) sl_internal_fns = true /\
  map fst (filter (fun p => stmt_mentions_ident surface_load._gStaticSurfacePartition (fn_body (snd p))) sl_internal_fns) =
    [surface_load._clear_static_surfaces; surface_load._add_surface_to_cell] /\
  forallb (fun f =>
    negb (stmt_mentions_ident surface_load._gStaticSurfacePartition (fn_body f)) &&
    negb (stmt_mentions_ident surface_load._clear_static_surfaces (fn_body f)) &&
    negb (stmt_mentions_ident surface_load._load_area_terrain (fn_body f)) &&
    stmt_all_add_surface_dynamic_true (fn_body f))
    [ surface_load.f_clear_dynamic_surfaces;
      surface_load.f_transform_object_vertices;
      surface_load.f_load_object_surfaces;
      surface_load.f_load_object_collision_model ] = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 6. Unified Export Certificate for Stage 2 Capstone                      *)
(* ======================================================================= *)

Definition op_surface_load_certified :=
  ( jrb_linked_core_has_surface_load_cenv,
    linked_core_preserves_surface_load,
    op_lower_cell_index_bounds,
    op_upper_cell_index_bounds,
    jrb_all_static_and_dynamic_tris_in_level_bounds,
    s_add_surface_to_cell_parts_pinned,
    op_add_surface_normal_classification,
    op_add_surface_partition_routing,
    op_clear_spatial_partition_only_writes_target_block,
    op_clear_dynamic_surfaces_preserves_static_and_save,
    surface_load_dynamic_path_framing_exact ).
