(* ======================================================================= *)
(* OpFindFloorCeilFull.v — Stage 2 Full In-Bounds Operational `eval_funcall`*)
(* Proofs for `SC.f_find_floor` and `SC.f_find_ceil` over `jrb_linked_core` *)
(* (`SM64.Proofs.Linked.OpFindFloorCeilFull`).                             *)
(*                                                                         *)
(* Closes the complete operational chain inside `jrb_linked_core lp`:      *)
(*   `find_floor` / `find_ceil`                                            *)
(*     -> `(s16)posX, (s16)posZ` in-bounds guard bypass                    *)
(*     -> exact `cellX = point_cell_index sx`, `cellZ = point_cell_index sz`*)
(*     -> `gDynamicSurfacePartition[cellZ][cellX][slot].next`              *)
(*     -> `find_{floor,ceil}_from_list` (dynamic)                          *)
(*     -> `gStaticSurfacePartition[cellZ][cellX][slot].next`               *)
(*     -> `find_{floor,ceil}_from_list` (static)                           *)
(*     -> `gFindFloorIncludeSurfaceIntangible` re-scan & `gNumFindFloorMisses`*)
(*     -> `dynamicHeight > height` / `dynamicHeight < height` merge        *)
(*     -> `*pfloor = floor` / `*pceil = ceil` + `gNumCalls.{floor,ceil}++` *)
(*     -> `return height`                                                  *)
(*                                                                         *)
(* Instantiates directly with `OpRegionPartition` to certify:              *)
(*   1. Star 3 / Treasure Chest cells (`5 <= cx <= 7, 5 <= cz <= 6`):      *)
(*      `eval_funcall ... SC.f_find_floor` unconditionally returns         *)
(*      `Vsingle h` with `Float32.cmp Cle h (f32_z (-2812)) = true`!       *)
(*   2. Cave interior cells (`cz <= 5 \/ (cz = 6 /\ cx >= 5)`):            *)
(*      `eval_funcall ... SC.f_find_floor` unconditionally returns         *)
(*      `h <= -2761.0f` (static) and `h <= -2527.0f` (all 1,219 tris)!     *)
(*   3. Tunnel airlock (`4638 <= sx <= 5662, -700 <= sz <= -669`, cells    *)
(*      `(12,7)` / `(13,7)`, empty dynamic list certified by               *)
(*      `dynamic_platforms_disjoint_from_cave_and_tunnel`):                *)
(*      `eval_funcall ... SC.f_find_ceil` returns either `20000.0f` (miss) *)
(*      or `Vsingle h` with `B2R h - 160 < -3712 < -3116`!                 *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom, zero Parameter.                       *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.

From Flocq Require Import IEEE754.Binary Core.Raux.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  IEEE754_extra Values Memory Events Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin JRBSeamProof.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBDynamicMesh
  OpSurfaceCollision OpRegionPartition.

Module SC := SM64.Generated.surface_collision.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Shared Partition-Lookup, Cell-Index, List-Disjointness, & Float32    *)
(*    Operational Helpers                                                  *)
(* ======================================================================= *)

(** Standard CompCert global-block validity: all global symbols live in valid
    blocks of `m` (so newly stack-allocated locals `bH, bD` never alias them). *)
Definition globals_valid (ge : genv) (m : mem) : Prop :=
  forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b.

(** Exact byte offset of `g{Static,Dynamic}SurfacePartition[cz][cx][slot].next`
    where `sizeof(SurfaceNode) = 8`, `_next = 0`, 3 slots/cell, 16 cells/row. *)
Definition part_slot_ofs (cz cx slot : Z) : Z :=
  (cz * 16 + cx) * 24 + slot * 8.

Definition part_arr_ty : type :=
  tarray (tarray (tarray sn_ty 3) 16) 16.

Definition ntc_ty : type := Tstruct SC._NumTimesCalled noattr.

Ltac kill_access_mode :=
  match goal with
  | H : access_mode _ = _ |- _ =>
      cbn [typeof tfloat tshort tint tptr access_mode Mptr Archi.ptr64] in H;
      try discriminate H
  end.

Ltac kill_some_none :=
  match goal with
  | H : Some _ = None |- _ => discriminate H
  | H : None = Some _ |- _ => discriminate H
  end.

Ltac id_neq :=
  let H := fresh "Hneq" in intro H; discriminate H.

(** Exact `ppc-eabi` `sizeof(SurfaceNode) = 8`, `_next = 0`, and
    `_NumTimesCalled.{_floor = 0, _ceil = 2}` lifted into any `cenv_has_sc ge`. *)
Lemma sn_sizeof_sc :
  match (prog_comp_env SC.prog) ! SC._SurfaceNode with
  | Some co => co_sizeof co | None => 0 end = 8.
Proof. vm_compute. reflexivity. Qed.

Lemma sn_sizeof_of_env : forall (env : composite_env) (ge : genv),
  (forall id co, env ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  match env ! SC._SurfaceNode with Some co => co_sizeof co | None => 0 end = 8 ->
  sizeof ge sn_ty = 8.
Proof.
  intros env ge HC Hsz.
  destruct (env ! SC._SurfaceNode) as [co0|] eqn:E0; [| discriminate Hsz].
  change (sizeof ge sn_ty) with
    (match (genv_cenv ge) ! SC._SurfaceNode with Some co => co_sizeof co | None => 0 end).
  rewrite (HC _ _ E0). exact Hsz.
Qed.

Lemma sn_sizeof_and_next_ge : forall ge,
  cenv_has_sc ge ->
  sizeof ge sn_ty = 8 /\
  (forall co, (genv_cenv ge) ! SC._SurfaceNode = Some co ->
     field_offset ge SC._next (co_members co) = OK (0, Full)).
Proof.
  intros ge HC. split.
  - exact (sn_sizeof_of_env (prog_comp_env SC.prog) ge HC sn_sizeof_sc).
  - intros co Hco. exact (proj1 (sn_offsets_ge ge co HC Hco)).
Qed.

(** All `SurfaceNode` and `Surface` blocks reachable from linked list `sn` in `m`
    are distinct from `b0` (e.g., caller's `&floor` / `&ceil` stack block). *)
Inductive list_disjoint_from (b0 : block) (m : mem) : val -> Prop :=
| ldf_nil : list_disjoint_from b0 m Vnullptr
| ldf_cons : forall b o nxt s,
    b <> b0 ->
    Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nxt ->
    Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_SURF))) = Some s ->
    (forall bs os, s = Vptr bs os -> bs <> b0) ->
    list_disjoint_from b0 m nxt ->
    list_disjoint_from b0 m (Vptr b o).

(** Every `SurfaceNode` and `Surface` pointer reachable from `sn` lives in a
    valid block of `m` (trivially true for every SM64 surface list in `m`). *)
Inductive list_valid_in (m : mem) : val -> Prop :=
| lvi_nil : list_valid_in m Vnullptr
| lvi_cons : forall b o nxt s,
    Mem.valid_block m b ->
    Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nxt ->
    Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_SURF))) = Some s ->
    (forall bs os, s = Vptr bs os -> Mem.valid_block m bs) ->
    list_valid_in m nxt ->
    list_valid_in m (Vptr b o).

Lemma unchanged_on_loadv : forall (Q : block -> Z -> Prop) ch m1 m2 b ofs v,
  Mem.unchanged_on Q m1 m2 ->
  (forall i, Ptrofs.unsigned ofs <= i < Ptrofs.unsigned ofs + size_chunk ch -> Q b i) ->
  Mem.loadv ch m1 (Vptr b ofs) = Some v ->
  Mem.loadv ch m2 (Vptr b ofs) = Some v.
Proof.
  intros Q ch m1 m2 b ofs v Hunc HQ Hld.
  cbn [Mem.loadv] in *.
  eapply Mem.load_unchanged_on; eassumption.
Qed.

Lemma unchanged_on_loadv_rev : forall (Q : block -> Z -> Prop) ch m1 m2 b ofs v,
  Mem.unchanged_on Q m1 m2 ->
  Mem.valid_block m1 b ->
  (forall i, Ptrofs.unsigned ofs <= i < Ptrofs.unsigned ofs + size_chunk ch -> Q b i) ->
  Mem.loadv ch m2 (Vptr b ofs) = Some v ->
  Mem.loadv ch m1 (Vptr b ofs) = Some v.
Proof.
  intros Q ch m1 m2 b ofs v Hunc Hvb HQ Hld.
  cbn [Mem.loadv] in *.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm Halign].
  assert (Hperm1 : Mem.range_perm m1 b (Ptrofs.unsigned ofs)
                     (Ptrofs.unsigned ofs + size_chunk ch) Cur Readable).
  { intros i Hi. eapply (Mem.unchanged_on_perm _ _ _ Hunc); [exact (HQ i Hi) | exact Hvb | exact (Hperm i Hi)]. }
  destruct (Mem.valid_access_load m1 ch b (Ptrofs.unsigned ofs) (conj Hperm1 Halign)) as [v1 Hld1].
  pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hunc HQ Hld1) as Hld2.
  congruence.
Qed.

Lemma list_valid_disjoint_unchanged : forall (Q : block -> Z -> Prop) b0 m1 m2 sn,
  Mem.unchanged_on Q m1 m2 ->
  (forall b i, Mem.valid_block m1 b -> b <> b0 -> Q b i) ->
  list_valid_in m1 sn ->
  list_disjoint_from b0 m1 sn ->
  (forall s, on_list m2 sn s -> on_list m1 sn s) /\
  (forall s bs os, on_list m1 sn s -> s = Vptr bs os -> Mem.valid_block m1 bs /\ bs <> b0).
Proof.
  intros Q b0 m1 m2 sn Hunc HQ Hval Hdisj.
  induction Hdisj as [| b o nxt s Hne Hnxt Hsf Hsne Hrest IH].
  - split.
    + intros s Hon. exfalso. exact (not_on_list_null _ _ Hon).
    + intros s bs os Hon. exfalso. exact (not_on_list_null _ _ Hon).
  - inversion Hval as [| ? ? nxt0 s0 Hvb0 Hnxt0 Hsf0 Hsvb0 Hval0]; subst.
    rewrite Hnxt in Hnxt0. injection Hnxt0 as <-.
    rewrite Hsf in Hsf0. injection Hsf0 as <-.
    destruct (IH Hval0) as [IHrev IHvb].
    assert (Hnxt2 : Mem.loadv Mint32 m2 (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nxt)
      by (eapply unchanged_on_loadv; [exact Hunc | intros; exact (HQ b _ Hvb0 Hne) | exact Hnxt]).
    assert (Hsf2 : Mem.loadv Mint32 m2 (Vptr b (Ptrofs.add o (Ptrofs.repr SN_SURF))) = Some s)
      by (eapply unchanged_on_loadv; [exact Hunc | intros; exact (HQ b _ Hvb0 Hne) | exact Hsf]).
    split.
    + intros s1 Hon2. inversion Hon2 as [? ? ? Hld | ? ? ? ? Hld Htl]; subst.
      * rewrite Hsf2 in Hld. injection Hld as <-. eapply ol_here; exact Hsf.
      * rewrite Hnxt2 in Hld. injection Hld as <-. eapply ol_next; [exact Hnxt | exact (IHrev _ Htl)].
    + intros s1 bs os Hon1 Heq. subst s1.
      inversion Hon1 as [? ? ? Hld | ? ? ? ? Hld Htl]; subst.
      * rewrite Hsf in Hld. injection Hld as Hs_eq.
        split; [exact (Hsvb0 bs os Hs_eq) | exact (Hsne bs os Hs_eq)].
      * rewrite Hnxt in Hld. injection Hld as <-. exact (IHvb _ bs os Htl eq_refl).
Qed.

(** Exact Float32 integer monotonicity & transitivity on `[-16777216, 16777216]`. *)
Section Float32ZBound.
Local Transparent Float32.cmp Float32.compare Float32.of_int.

Lemma f32_z_exact : forall n,
  -16777216 <= n <= 16777216 ->
  B2R 24 128 (f32_z n) = IZR n /\
  is_finite 24 128 (f32_z n) = true.
Proof.
  intros n Hn.
  unfold f32_z, Float32.of_int.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (Hrep : integer_representable 24 128 n).
  { apply (integer_representable_n 24 128 eq_refl eq_refl n). change (2 ^ 24) with 16777216. lia. }
  destruct (BofZ_representable 24 128 eq_refl eq_refl n Hrep) as (Hr & Hf & _).
  exact (conj Hr Hf).
Qed.

Lemma f32_cmp_le_trans_z : forall h a b,
  Float32.cmp Cle h (f32_z a) = true ->
  -16777216 <= a <= 16777216 ->
  -16777216 <= b <= 16777216 ->
  a <= b ->
  Float32.cmp Cle h (f32_z b) = true.
Proof.
  intros h a b Hha Ha Hb Hab.
  destruct (f32_z_exact a Ha) as [Hra Hfa].
  destruct (f32_z_exact b Hb) as [Hrb Hfb].
  unfold Float32.cmp, Float32.compare in *.
  destruct h as [sh | sh | s pl Hpl | sh mh eh Heh].
  - rewrite Bcompare_correct in * by (try assumption; reflexivity).
    rewrite Hra, Hrb in *. cbn [cmp_of_comparison] in *.
    destruct (Rcompare_spec (B2R 24 128 (B754_zero 24 128 sh)) (IZR a)); try discriminate Hha;
    destruct (Rcompare_spec (B2R 24 128 (B754_zero 24 128 sh)) (IZR b)); try reflexivity;
      pose proof (IZR_le a b Hab); lra.
  - destruct sh.
    + destruct (f32_z b) as [sb | sb | | sb mb eb Heb] eqn:Eb; try discriminate Hfb; reflexivity.
    + destruct (f32_z a) as [sa | sa | | sa ma ea Hea] eqn:Ea; try discriminate Hfa; discriminate Hha.
  - discriminate Hha.
  - rewrite Bcompare_correct in * by (try assumption; reflexivity).
    rewrite Hra, Hrb in *. cbn [cmp_of_comparison] in *.
    destruct (Rcompare_spec (B2R 24 128 (B754_finite 24 128 sh mh eh Heh)) (IZR a)); try discriminate Hha;
    destruct (Rcompare_spec (B2R 24 128 (B754_finite 24 128 sh mh eh Heh)) (IZR b)); try reflexivity;
      pose proof (IZR_le a b Hab); lra.
Qed.

End Float32ZBound.

(** Operational evaluation of SM64's cell-index expression
    `(s16)(((coord + 8192) / (1 << 10)) & ((2 * 8192) / (1 << 10) - 1))`
    inside `f_find_floor` and `f_find_ceil` for any in-bounds `-8191 <= s <= 8191`. *)
Lemma sem_div_1024 : forall ge m n v,
  0 <= n <= 20000 ->
  Cop.sem_binary_operation ge Odiv (Vint (Int.repr n)) tint (Vint (Int.repr 1024)) tint m = Some v ->
  v = Vint (Int.repr (n / 1024)).
Proof.
  intros ge m n v Hn H.
  unfold Cop.sem_binary_operation, Cop.sem_div, Cop.sem_binarith,
    Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast in H.
  cbn [tint Cop.binarith_type] in H.
  destruct Archi.ptr64; cbn [cast_int_int] in H;
  (destruct (Int.eq (Int.repr 1024) Int.zero ||
             Int.eq (Int.repr n) (Int.repr Int.min_signed) && Int.eq (Int.repr 1024) Int.mone);
    [discriminate | inv H]);
  f_equal; unfold Int.divs;
  rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
  rewrite Z.quot_div_nonneg by lia; reflexivity.
Qed.

Lemma eval_cell_index_expr : forall ge e le m vid s v,
  le ! vid = Some (Vint (Int.repr s)) ->
  -8191 <= s <= 8191 ->
  eval_expr ge e le m
    (Ecast
      (Ebinop Oand
        (Ebinop Odiv
          (Ebinop Oadd (Etempvar vid tshort) (Econst_int (Int.repr 8192) tint) tint)
          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
        (Ebinop Osub
          (Ebinop Odiv
            (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
            (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
          (Econst_int (Int.repr 1) tint) tint) tint) tshort) v ->
  v = Vint (Int.repr (point_cell_index s)).
Proof.
  intros ge e le m vid s v Hvid Hrng Hev.
  inv_eexpr. rewrite Hvid in *. clean_some.
  cbn [typeof] in *.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint m)
        with (Some (Vint (Int.repr 1024))) in H; inv H
  | H : Cop.sem_binary_operation _ Omul (Vint (Int.repr 2)) tint (Vint (Int.repr 8192)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Omul (Vint (Int.repr 2)) tint (Vint (Int.repr 8192)) tint m)
        with (Some (Vint (Int.repr 16384))) in H; inv H
  | H : Cop.sem_binary_operation _ Odiv (Vint (Int.repr 16384)) tint (Vint (Int.repr 1024)) tint _ = Some _ |- _ =>
      pose proof (sem_div_1024 _ _ 16384 _ ltac:(lia) H) as ->;
      change (16384 / 1024) with 16 in *
  | H : Cop.sem_binary_operation _ Osub (Vint (Int.repr 16)) tint (Vint (Int.repr 1)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Osub (Vint (Int.repr 16)) tint (Vint (Int.repr 1)) tint m)
        with (Some (Vint (Int.repr 15))) in H; inv H
  end.
  match goal with
  | H : Cop.sem_binary_operation _ Oadd (Vint (Int.repr s)) tshort (Vint (Int.repr 8192)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Oadd (Vint (Int.repr s)) tshort (Vint (Int.repr 8192)) tint m)
        with (Some (Vint (Int.add (Int.repr s) (Int.repr 8192)))) in H; inv H
  end.
  rewrite Int.add_signed in *.
  rewrite !Int.signed_repr in * by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  match goal with
  | H : Cop.sem_binary_operation _ Odiv (Vint (Int.repr (s + 8192))) tint (Vint (Int.repr 1024)) tint _ = Some _ |- _ =>
      pose proof (sem_div_1024 _ _ (s + 8192) _ ltac:(lia) H) as ->
  end.
  match goal with
  | H : Cop.sem_binary_operation _ Oand (Vint (Int.repr ((s + 8192) / 1024))) tint (Vint (Int.repr 15)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Oand (Vint (Int.repr ((s + 8192) / 1024))) tint (Vint (Int.repr 15)) tint m)
        with (Some (Vint (Int.and (Int.repr ((s + 8192) / 1024)) (Int.repr 15)))) in H; inv H
  end.
  assert (Hq : 0 <= (s + 8192) / 1024 < 16)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hand : Int.and (Int.repr ((s + 8192) / 1024)) (Int.repr 15) = Int.repr (point_cell_index s)).
  { unfold Int.and, point_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, NUM_CELLS_INDEX.
    rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    reflexivity. }
  rewrite Hand in *.
  match goal with
  | H : Cop.sem_cast (Vint (Int.repr (point_cell_index s))) tint tshort _ = Some _ |- _ =>
      cbn [tint tshort Cop.sem_cast Cop.classify_cast] in H; inv H
  end.
  destruct (point_cell_index_in_bounds s ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ [Hlo Hhi]].
  unfold NUM_CELLS_INDEX in Hhi.
  rewrite sign_ext_16_small by lia. reflexivity.
Qed.

(** Operational evaluation of `g{Static,Dynamic}SurfacePartition[cellZ][cellX][slot].next`
    inside `f_find_floor` (`slot = 0`) and `f_find_ceil` (`slot = 1`). *)
Lemma eval_partition_slot_load : forall ge e le m pid b_part cz cx slot v,
  cenv_has_sc ge ->
  e ! pid = None ->
  Genv.find_symbol ge pid = Some b_part ->
  le ! SC._cellZ = Some (Vint (Int.repr cz)) ->
  le ! SC._cellX = Some (Vint (Int.repr cx)) ->
  0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
  eval_expr ge e le m
    (Efield
      (Ederef
        (Ebinop Oadd
          (Ederef
            (Ebinop Oadd
              (Ederef
                (Ebinop Oadd
                  (Evar pid part_arr_ty)
                  (Etempvar SC._cellZ tshort)
                  (tptr (tarray (tarray sn_ty 3) 16)))
                (tarray (tarray sn_ty 3) 16))
              (Etempvar SC._cellX tshort)
              (tptr (tarray sn_ty 3)))
            (tarray sn_ty 3))
          (Econst_int (Int.repr slot) tint)
          (tptr sn_ty))
        sn_ty)
      SC._next (tptr sn_ty)) v ->
  Mem.loadv Mint32 m (Vptr b_part (Ptrofs.repr (part_slot_ofs cz cx slot))) = Some v.
Proof.
  intros ge e le m pid b_part cz cx slot v HC Henone Hsym Hcz Hcx Hrcz Hrcx Hrslot Hev.
  destruct (sn_sizeof_and_next_ge ge HC) as [Hsn_sz Hsn_next].
  assert (Hsz3 : sizeof ge (tarray sn_ty 3) = 24)
    by (cbn [sizeof tarray]; rewrite Hsn_sz; reflexivity).
  assert (Hsz16 : sizeof ge (tarray (tarray sn_ty 3) 16) = 384)
    by (cbn [sizeof tarray]; rewrite Hsn_sz; reflexivity).
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._next _) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ sn_ty) _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ sn_ty) _ _ _ |- _ => inv Hl end.
  cbn [typeof] in *.
  match goal with Hc : sn_ty = Tstruct _ _ |- _ => unfold sn_ty in Hc; inv Hc end.
  match goal with Hd : deref_loc sn_ty _ _ _ _ _ |- _ => inv Hd; cbn [sn_ty access_mode] in *; try discriminate end.
  match goal with Hc : (genv_cenv ge) ! SC._SurfaceNode = Some _, Hf : field_offset _ SC._next _ = OK _ |- _ =>
    rewrite (Hsn_next _ Hc) in Hf; inv Hf end.
  match goal with Hd : deref_loc (tptr sn_ty) _ _ _ _ _ |- _ =>
    inv Hd; cbn [tptr access_mode Mptr Archi.ptr64] in *; try discriminate;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
  inv_eexpr.
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ (tarray sn_ty 3)) _ |- _ => inv Ha end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray sn_ty 3)) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc (tarray sn_ty 3) _ _ _ _ _ |- _ => inv Hd; cbn [tarray access_mode] in *; try discriminate end.
  inv_eexpr.
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ (tarray (tarray sn_ty 3) 16)) _ |- _ => inv Ha end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (tarray sn_ty 3) 16)) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc (tarray (tarray sn_ty 3) 16) _ _ _ _ _ |- _ => inv Hd; cbn [tarray access_mode] in *; try discriminate end.
  inv_eexpr.
  match goal with Ha : eval_expr _ _ _ _ (Evar pid part_arr_ty) _ |- _ => inv Ha end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar pid part_arr_ty) _ _ _ |- _ => inv Hl end;
    [rewrite Henone in *; discriminate |].
  rewrite Hsym in *. clean_some.
  match goal with Hd : deref_loc part_arr_ty _ _ _ _ _ |- _ => inv Hd; cbn [part_arr_ty tarray access_mode] in *; try discriminate end.
  rewrite Hcz, Hcx in *. clean_some.
  match goal with
  | Hadd1 : Cop.sem_binary_operation _ Oadd (Vptr _ Ptrofs.zero) _ (Vint (Int.repr cz)) _ _ = Some _ |- _ =>
      change part_arr_ty with (Tarray (tarray (tarray sn_ty 3) 16) 16 noattr) in Hadd1;
      unfold tshort in Hadd1;
      cbn [Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int ptrofs_of_int Archi.ptr64] in Hadd1;
      rewrite Hsz16 in Hadd1; inv Hadd1
  end.
  match goal with
  | Hadd2 : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr cx)) _ _ = Some _ |- _ =>
      change (tarray (tarray sn_ty 3) 16) with (Tarray (tarray sn_ty 3) 16 noattr) in Hadd2;
      unfold tshort in Hadd2;
      cbn [Cop.sem_binary_operation Cop.sem_add Cop.classify_add typeconv Cop.sem_add_ptr_int ptrofs_of_int Archi.ptr64] in Hadd2;
      rewrite Hsz3 in Hadd2; inv Hadd2
  end.
  match goal with
  | Hadd3 : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr slot)) _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_add in Hadd3;
      change (Cop.classify_add (tarray sn_ty 3) tint) with (Cop.add_case_pi sn_ty Signed) in Hadd3;
      cbn [Cop.sem_add_ptr_int ptrofs_of_int Archi.ptr64] in Hadd3;
      rewrite Hsn_sz in Hadd3; inv Hadd3
  end.
  assert (Hofs :
    Ptrofs.add
      (Ptrofs.add
        (Ptrofs.add
          (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 384) (Ptrofs.of_ints (Int.repr cz))))
          (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_ints (Int.repr cx))))
        (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr slot))))
      (Ptrofs.repr 0) =
    Ptrofs.repr (part_slot_ofs cz cx slot)).
  { unfold Ptrofs.of_ints, part_slot_ofs.
    rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite Ptrofs.add_zero_l, Ptrofs.add_zero.
    assert (Hmax : 65536 <= Ptrofs.max_unsigned)
      by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
          destruct Archi.ptr64; cbn; lia).
    unfold Ptrofs.mul, Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr 384) by lia.
    rewrite (Ptrofs.unsigned_repr 24) by lia.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr cz) by lia.
    rewrite (Ptrofs.unsigned_repr cx) by lia.
    rewrite (Ptrofs.unsigned_repr slot) by lia.
    rewrite (Ptrofs.unsigned_repr (384 * cz)) by lia.
    rewrite (Ptrofs.unsigned_repr (24 * cx)) by lia.
    rewrite (Ptrofs.unsigned_repr (8 * slot)) by lia.
    rewrite (Ptrofs.unsigned_repr (384 * cz + 24 * cx)) by lia.
    f_equal. lia. }
  match goal with Hld : Mem.loadv Mint32 m (Vptr _ _) = Some v |- _ =>
    rewrite Hofs in Hld; exact Hld end.
Qed.

(** Shared helper for `gNumCalls.{floor,ceil}++` at the end of `f_find_floor`/`f_find_ceil`. *)
Lemma exec_gNumCalls_inc : forall ge e le m fld tid t le' m' out,
  e ! SC._gNumCalls = None ->
  exec_stmt function_entry2 ge e le m
    (Ssequence
      (Sset tid (Efield (Evar SC._gNumCalls ntc_ty) fld tshort))
      (Sassign (Efield (Evar SC._gNumCalls ntc_ty) fld tshort)
        (Ebinop Oadd (Etempvar tid tshort) (Econst_int (Int.repr 1) tint) tint)))
    t le' m' out ->
  t = E0 /\ out = Out_normal /\
  exists b_nc,
    Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
    Mem.unchanged_on (fun b _ => b <> b_nc) m m'.
Proof.
  intros ge e le m fld tid t le' m' out Henone Hexec.
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset tid _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield (Evar SC._gNumCalls _) _ _) _ _ _ |- _ =>
    inv Hl; [| cbn in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Evar SC._gNumCalls _) _ |- _ => inv He end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gNumCalls _) _ _ _ |- _ =>
    inv Hl; [rewrite Henone in *; discriminate |] end.
  match goal with Hd : deref_loc ntc_ty _ _ _ _ _ |- _ =>
    inv Hd; cbn [ntc_ty access_mode] in *; try discriminate end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cbn [typeof tshort access_mode] in *; try discriminate end.
  - split; [reflexivity | split; [reflexivity |]].
    match goal with Hsym : Genv.find_symbol _ SC._gNumCalls = Some ?bnc |- _ =>
      exists bnc; split; [exact Hsym |] end.
    match goal with Hst : Mem.storev _ _ (Vptr _ _) _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hne; exact (Hne eq_refl)] end.
  - match goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end.
    split; [reflexivity | split; [reflexivity |]].
    match goal with Hsym : Genv.find_symbol _ SC._gNumCalls = Some ?bnc |- _ =>
      exists bnc; split; [exact Hsym |] end.
    match goal with Hst : Mem.storev _ _ (Vptr _ _) _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hne; exact (Hne eq_refl)] end.
Qed.

(** Shared helper for `dynamicHeight > height` (`f_find_floor`) /
    `dynamicHeight < height` (`f_find_ceil`) merge block. *)
Lemma exec_height_merge : forall ge bH bD le m op tid1 tid2 tid3 vid_cur vid_dyn
                                 h_stat h_dyn s_stat s_dyn t le' m' out,
  bH <> bD ->
  tid1 <> vid_cur -> tid2 <> vid_cur -> tid3 <> vid_cur ->
  tid1 <> vid_dyn -> tid2 <> vid_dyn ->
  le ! vid_cur = Some s_stat ->
  le ! vid_dyn = Some s_dyn ->
  Mem.loadv Mfloat32 m (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat) ->
  Mem.loadv Mfloat32 m (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) ->
  exec_stmt function_entry2 ge
    (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
    le m
    (Ssequence
      (Sset tid1 (Evar SC._dynamicHeight tfloat))
      (Ssequence
        (Sset tid2 (Evar SC._height tfloat))
        (Sifthenelse (Ebinop op (Etempvar tid1 tfloat) (Etempvar tid2 tfloat) tint)
          (Ssequence
            (Sset vid_cur (Etempvar vid_dyn (tptr surf_ty)))
            (Ssequence
              (Sset tid3 (Evar SC._dynamicHeight tfloat))
              (Sassign (Evar SC._height tfloat) (Etempvar tid3 tfloat))))
          Sskip)))
    t le' m' out ->
  t = E0 /\ out = Out_normal /\
  Mem.unchanged_on (fun b _ => b <> bH) m m' /\
  ((Mem.loadv Mfloat32 m' (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat) /\
    le' ! vid_cur = Some s_stat) \/
   (Mem.loadv Mfloat32 m' (Vptr bH Ptrofs.zero) = Some (Vsingle h_dyn) /\
    le' ! vid_cur = Some s_dyn)) /\
  (forall v, v <> tid1 -> v <> tid2 -> v <> tid3 -> v <> vid_cur -> le' ! v = le ! v).
Proof.
  intros ge bH bD le m op tid1 tid2 tid3 vid_cur vid_dyn
         h_stat h_dyn s_stat s_dyn t le' m' out
         HneHD Ht1c Ht2c Ht3c Ht1d Ht2d Hcur Hdyn HlH HlD Hexec.
  assert (Hload_D : forall m0 le0 v0,
    Mem.loadv Mfloat32 m0 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) ->
    eval_expr ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      le0 m0 (Evar SC._dynamicHeight tfloat) v0 ->
    v0 = Vsingle h_dyn).
  { intros m0 le0 v0 Hl0 Hev. inv Hev. cbn [typeof] in *.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
      inv Hl; rewrite PTree.gss in *; try discriminate;
      match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end.
    match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ =>
      inv Hd; cbn [tfloat access_mode] in *; try discriminate;
      match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
    congruence. }
  assert (Hload_H : forall m0 le0 v0,
    Mem.loadv Mfloat32 m0 (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat) ->
    eval_expr ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      le0 m0 (Evar SC._height tfloat) v0 ->
    v0 = Vsingle h_stat).
  { intros m0 le0 v0 Hl0 Hev. inv Hev. cbn [typeof] in *.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
      inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try discriminate;
      match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
    match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ =>
      inv Hd; cbn [tfloat access_mode] in *; try discriminate;
      match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
    congruence. }
  step_seq_set_id tid1.
  match goal with He : eval_expr _ _ _ _ (Evar SC._dynamicHeight tfloat) _ |- _ =>
    pose proof (Hload_D _ _ _ HlD He) as -> end.
  step_seq_set_id tid2.
  match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
    pose proof (Hload_H _ _ _ HlH He) as -> end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hi end.
  match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else Sskip) _ _ _ _ |- _ =>
    destruct bb end.
  - step_seq_set_id vid_cur.
    rewrite !PTree.gso in * by congruence. rewrite Hdyn in *. clean_some.
    step_seq_set_id tid3.
    match goal with He : eval_expr _ _ _ _ (Evar SC._dynamicHeight tfloat) _ |- _ =>
      pose proof (Hload_D _ _ _ HlD He) as -> end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._height _) _) _ _ _ _ |- _ =>
      inv Ha; inv_eexpr end.
    cbn [typeof] in *.
    rewrite PTree.gss in *. clean_some.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
      inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try discriminate;
      match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
    match goal with Hc : Cop.sem_cast (Vsingle h_dyn) _ tfloat _ = Some _ |- _ =>
      cbn [typeof tfloat Cop.sem_cast Cop.classify_cast] in Hc; inv Hc end.
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [tfloat access_mode] in *; try discriminate;
      match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
      match goal with Hs : Mem.storev Mfloat32 _ (Vptr bH Ptrofs.zero) (Vsingle h_dyn) = Some _ |- _ =>
        rename Hs into HstH end end.
    split; [reflexivity | split; [reflexivity | split]].
    + cbn [Mem.storev] in HstH.
      eapply Mem.store_unchanged_on; [exact HstH | intros i _ Hne; exact (Hne eq_refl)].
    + split.
      * right. split.
        -- cbn [Mem.storev Mem.loadv] in *.
           rewrite (Mem.load_store_same _ _ _ _ _ _ HstH). reflexivity.
        -- rewrite PTree.gso by congruence. rewrite PTree.gss. reflexivity.
      * intros vid Hn1 Hn2 Hn3 Hn4. rewrite !PTree.gso by congruence. reflexivity.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    split; [reflexivity | split; [reflexivity | split]].
    + apply Mem.unchanged_on_refl.
    + split.
      * left. split; [exact HlH | rewrite !PTree.gso by congruence; exact Hcur].
      * intros vid Hn1 Hn2 Hn3 Hn4. rewrite !PTree.gso by congruence. reflexivity.
Qed.

(** Shared helper for `f_find_floor`'s intangible re-scan + miss-counter block
    (lines 3230-3296 of `generated/surface_collision.v`). *)
Lemma exec_floor_intangible_and_miss :
  forall lp (P_stat : mem -> val -> float32 -> Prop) bH bD b_pf le m m2 sn_stat sx sz
         h_stat0 s_stat0 tr le' m' out,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    ~ Mem.valid_block m bH -> ~ Mem.valid_block m bD -> bH <> bD ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m2 ->
    list_valid_in m sn_stat ->
    list_disjoint_from b_pf m sn_stat ->
    (forall s bs os nx ny nz oo,
       on_list m sn_stat s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false ->
       P_stat m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    le ! SC._surfaceList = Some sn_stat ->
    le ! SC._x = Some (Vint (Int.repr sx)) ->
    le ! SC._z = Some (Vint (Int.repr sz)) ->
    le ! SC._floor = Some s_stat0 ->
    Mem.loadv Mfloat32 m2 (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat0) ->
    (h_stat0 = f32_z (-11000) \/ exists s, on_list m sn_stat s /\ P_stat m s h_stat0) ->
    exec_stmt function_entry2 (globalenv lp)
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      le m2
      (Ssequence
        (Ssequence
          (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
          (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
            (Ssequence
              (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty))
                             (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                (Ssequence
                  (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
                  (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
                (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
              (Sifthenelse (Etempvar SC._t'6 tint)
                (Ssequence
                  (Ssequence
                    (Sset SC._t'14 (Evar SC._height tfloat))
                    (Scall (Some SC._t'5)
                      (Evar SC._find_floor_from_list
                        (Tfunction ((tptr sn_ty) :: tint :: tint :: tint :: (tptr tfloat) :: nil) (tptr surf_ty) cc_default))
                      ((Etempvar SC._surfaceList (tptr sn_ty)) ::
                       (Etempvar SC._x tshort) ::
                       (Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat)
                                (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint) ::
                       (Etempvar SC._z tshort) ::
                       (Eaddrof (Evar SC._height tfloat) (tptr tfloat)) :: nil)))
                  (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty))))
                Sskip))
            (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))))
        (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          (Ssequence
            (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
            (Sassign (Evar SC._gNumFindFloorMisses tint)
              (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
          Sskip))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! SC._dynamicFloor = le ! SC._dynamicFloor /\
    le' ! SC._pfloor = le ! SC._pfloor /\
    (exists s_fin h_fin,
       le' ! SC._floor = Some s_fin /\
       Mem.loadv Mfloat32 m' (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin) /\
       (h_fin = f32_z (-11000) \/ exists s, on_list m sn_stat s /\ P_stat m s h_fin)) /\
    Mem.unchanged_on (fun b _ => b <> bH /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gFindFloorIncludeSurfaceIntangible /\
         id <> SC._gNumFindFloorMisses)) m2 m'.
Proof.
  intros lp P_stat bH bD b_pf le m m2 sn_stat sx sz h_stat0 s_stat0 tr le' m' out
         Hcore Hgv HnvH HnvD HneHD HuncM2 Hval0 Hdisj0 HP Hsl Hx Hz Hfl HlH0 Hh0 Hexec.
  destruct (list_valid_disjoint_unchanged _ b_pf m m2 sn_stat HuncM2
              (fun b _ Hv Hne => conj Hv Hne) Hval0 Hdisj0)
    as (Hon_rev & Hsvb0).
  assert (Hmiss : forall leM mM tM leF mF outF sM hM,
    leM ! SC._floor = Some sM ->
    Mem.loadv Mfloat32 mM (Vptr bH Ptrofs.zero) = Some (Vsingle hM) ->
    exec_stmt function_entry2 (globalenv lp)
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      leM mM
      (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
        (Ssequence
          (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
          (Sassign (Evar SC._gNumFindFloorMisses tint)
            (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
        Sskip) tM leF mF outF ->
    tM = E0 /\ outF = Out_normal /\
    leF ! SC._floor = Some sM /\
    leF ! SC._dynamicFloor = leM ! SC._dynamicFloor /\
    leF ! SC._pfloor = leM ! SC._pfloor /\
    Mem.loadv Mfloat32 mF (Vptr bH Ptrofs.zero) = Some (Vsingle hM) /\
    Mem.unchanged_on (fun b _ => b <> bH /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gFindFloorIncludeSurfaceIntangible /\
         id <> SC._gNumFindFloorMisses)) mM mF).
  { intros leM mM tM leF mF outF sM hM HflM HlHM Hite.
    inv Hite. match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else Sskip) _ _ _ _ |- _ => destruct bb end.
    - step_seq_pair; [| kill_non_normal_set].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'12 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
      match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gNumFindFloorMisses _) _ _ _ |- _ =>
        inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Has; kill_access_mode;
        match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
      match goal with Hsym : Genv.find_symbol _ SC._gNumFindFloorMisses = Some ?bm,
                      Hst : Mem.storev Mint32 ?m0 (Vptr ?bm _) _ = Some ?m1 |- _ =>
        assert (Hne_bm_H : bm <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym)));
        assert (HuncM : Mem.unchanged_on (fun b _ => b <> bm) m0 m1)
          by (cbn [Mem.storev] in Hst;
              eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hne; exact (Hne eq_refl)]);
        split; [reflexivity | split; [reflexivity | split; [rewrite PTree.gso by id_neq; exact HflM |
        split; [rewrite PTree.gso by id_neq; reflexivity |
        split; [rewrite PTree.gso by id_neq; reflexivity | split]]]]] ;
        [ eapply unchanged_on_loadv; [exact HuncM | intros; congruence | exact HlHM]
        | eapply Mem.unchanged_on_implies; [exact HuncM |
            intros b _ [_ Hall] _ Heq; subst; exact (proj2 (Hall _ Hsym) eq_refl)] ] end.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      split; [reflexivity | split; [reflexivity | split; [exact HflM |
      split; [reflexivity | split; [reflexivity | split; [exact HlHM | apply Mem.unchanged_on_refl]]]]]]. }
  assert (Hint : forall tI leI mI outI,
    exec_stmt function_entry2 (globalenv lp)
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      le m2
      (Ssequence
        (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
        (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty))
                           (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
              (Ssequence
                (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
                (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
              (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
            (Sifthenelse (Etempvar SC._t'6 tint)
              (Ssequence
                (Ssequence
                  (Sset SC._t'14 (Evar SC._height tfloat))
                  (Scall (Some SC._t'5)
                    (Evar SC._find_floor_from_list
                      (Tfunction ((tptr sn_ty) :: tint :: tint :: tint :: (tptr tfloat) :: nil) (tptr surf_ty) cc_default))
                    ((Etempvar SC._surfaceList (tptr sn_ty)) ::
                     (Etempvar SC._x tshort) ::
                     (Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat)
                              (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint) ::
                     (Etempvar SC._z tshort) ::
                     (Eaddrof (Evar SC._height tfloat) (tptr tfloat)) :: nil)))
                (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty))))
              Sskip))
          (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))))
      tI leI mI outI ->
    tI = E0 /\ outI = Out_normal /\
    leI ! SC._dynamicFloor = le ! SC._dynamicFloor /\
    leI ! SC._pfloor = le ! SC._pfloor /\
    (exists sI hI,
       leI ! SC._floor = Some sI /\
       Mem.loadv Mfloat32 mI (Vptr bH Ptrofs.zero) = Some (Vsingle hI) /\
       (hI = f32_z (-11000) \/ exists s, on_list m sn_stat s /\ P_stat m s hI)) /\
    Mem.unchanged_on (fun b _ => b <> bH /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gFindFloorIncludeSurfaceIntangible /\
         id <> SC._gNumFindFloorMisses)) m2 mI).
  { intros tI leI mI outI HstI.
    step_seq_pair; [| kill_non_normal_set].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'13 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb end.
    - step_seq_pair.
      2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ =>
            inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
              destruct bb; [step_seq_pair; [| kill_non_normal_set];
                match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hs; contradiction end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hs; contradiction end] end end. }
      match goal with
      | Hi1 : exec_stmt _ _ _ _ ?m2_cur (Sifthenelse (Ebinop One _ _ _) _ _) ?t1 ?leM ?mM Out_normal,
        Hite2 : exec_stmt _ _ _ ?leM ?mM (Sifthenelse (Etempvar SC._t'6 tint) _ Sskip) _ _ _ _ |- _ =>
          assert (Hmid : t1 = E0 /\ mM = m2_cur /\
            leM ! SC._surfaceList = Some sn_stat /\
            leM ! SC._x = Some (Vint (Int.repr sx)) /\
            leM ! SC._z = Some (Vint (Int.repr sz)) /\
            leM ! SC._floor = Some s_stat0 /\
            leM ! SC._dynamicFloor = le ! SC._dynamicFloor /\
            leM ! SC._pfloor = le ! SC._pfloor);
          [ inv Hi1; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
              destruct bb;
              [ step_seq_set_id SC._t'15;
                match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal |- _ => inv Hs end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal |- _ => inv Hs end ];
              repeat split; try reflexivity;
              rewrite !PTree.gso by id_neq; assumption || reflexivity end
          | destruct Hmid as (-> & -> & HslM & HxM & HzM & HflM & HdfM & HpfM);
            clear Hi1; inv Hite2 ] end.
      match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else Sskip) _ _ _ _ |- _ => destruct bb end.
      + step_seq_pair.
        2:{ step_seq_pair; [| kill_non_normal_set].
            match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end. }
        step_seq_set_id SC._t'14.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'5) _ _) _ _ _ Out_normal |- _ => inv Hc end.
        cbn [set_opttemp] in *.
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._floor _) _ _ _ _ |- _ => inv Hs; inv_eexpr end.
        rewrite PTree.gss in *. clean_some.
        destruct (jrb_core_resolves_find_floor_from_list lp Hcore) as (b_ffl & Hsym_ffl & Hfd_ffl).
        match goal with Hf : eval_expr _ _ _ _ (Evar SC._find_floor_from_list _) _ |- _ =>
          inv Hf;
          match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_floor_from_list _) _ _ _ |- _ =>
            inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end;
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; kill_access_mode end end.
        rewrite Hsym_ffl in *. clean_some.
        rewrite Hfd_ffl in *. clean_some.
        match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs; inv_eexpr; rewrite !PTree.gso in * by id_neq; rewrite HslM in *; clean_some;
          match goal with Hc1 : Cop.sem_cast _ (typeof (Etempvar SC._surfaceList _)) _ _ = Some _ |- _ =>
            cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs; inv_eexpr; rewrite !PTree.gso in * by id_neq; rewrite HxM in *; clean_some;
            match goal with Hc2 : Cop.sem_cast (Vint (Int.repr sx)) _ tint _ = Some _ |- _ =>
              cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc2; inv Hc2 end;
            match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
              inv Hargs;
              match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
                inv Hargs; inv_eexpr; rewrite !PTree.gso in * by id_neq; rewrite HzM in *; clean_some;
                match goal with Hc4 : Cop.sem_cast (Vint (Int.repr sz)) _ tint _ = Some _ |- _ =>
                  cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc4; inv Hc4 end;
                match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
                  inv Hargs;
                  match goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar SC._height tfloat) _) _ |- _ =>
                    inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
                    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
                      inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try kill_some_none;
                      match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end end;
                  match goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ =>
                    cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
                  match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end end.
        match goal with Hcall : eval_funcall _ _ _ (Internal SC.f_find_floor_from_list) (?sn :: _ :: _ :: _ :: _ :: nil) _ _ _ |- _ =>
          destruct (op_find_floor_from_list_cell_inv (fun _ s => on_list m sn s)
                      _ _ _ _ _ _ _ _ _ _ _ (linked_core_cenv_has_sc lp Hcore) Hon_rev Hcall)
            as [(-> & -> & ->) | (Hon0 & -> & HuncH & Hhit)] end.
        * split; [reflexivity | split; [reflexivity | split; [repeat (rewrite PTree.gso by id_neq); exact HdfM |
          split; [repeat (rewrite PTree.gso by id_neq); exact HpfM | split]]]].
          -- exists Vnullptr, h_stat0. split; [repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | exact (conj HlH0 Hh0)].
          -- apply Mem.unchanged_on_refl.
        * destruct Hhit as (bs & os & X & Z & nx & ny & nz & oo & h2 &
            -> & _ & HX & HZ & Hnx1 & Hny1 & Hnz1 & Hoo1 & Hny0 & -> & _ & Hst2).
          injection HX as <-. injection HZ as <-.
          destruct (Hsvb0 _ bs os Hon0 eq_refl) as [Hvb_bs Hne_bspf].
          assert (Hnx0 : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx))
            by (eapply unchanged_on_loadv_rev; [exact HuncM2 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnx1]).
          assert (Hny0_ld : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny))
            by (eapply unchanged_on_loadv_rev; [exact HuncM2 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hny1]).
          assert (Hnz0 : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz))
            by (eapply unchanged_on_loadv_rev; [exact HuncM2 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnz1]).
          assert (Hoo0 : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo))
            by (eapply unchanged_on_loadv_rev; [exact HuncM2 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hoo1]).
          pose proof (HP _ bs os nx ny nz oo Hon0 eq_refl Hnx0 Hny0_ld Hnz0 Hoo0 Hny0) as HP2.
          split; [reflexivity | split; [reflexivity | split; [repeat (rewrite PTree.gso by id_neq); exact HdfM |
          split; [repeat (rewrite PTree.gso by id_neq); exact HpfM | split]]]].
          -- eexists (Vptr bs os), _. split; [repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | split].
             ++ cbn [Mem.storev Mem.loadv] in *.
                rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). reflexivity.
             ++ right. exists (Vptr bs os). exact (conj Hon0 HP2).
          -- eapply Mem.unchanged_on_implies; [exact HuncH | intros b _ [Hne _] _; exact Hne].
      + match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
        split; [reflexivity | split; [reflexivity | split; [exact HdfM | split; [exact HpfM | split]]]].
        * exists s_stat0, h_stat0. exact (conj HflM (conj HlH0 Hh0)).
        * apply Mem.unchanged_on_refl.
    - match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
      match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gFindFloorIncludeSurfaceIntangible _) _ _ _ |- _ =>
        inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Has; kill_access_mode;
        match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end.
      match goal with Hsym : Genv.find_symbol _ SC._gFindFloorIncludeSurfaceIntangible = Some ?bi,
                      Hst : Mem.storev Mint16signed ?m0 (Vptr ?bi _) _ = Some ?m1 |- _ =>
        assert (Hne_bi_H : bi <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym)));
        assert (HuncI : Mem.unchanged_on (fun b _ => b <> bi) m0 m1)
          by (cbn [Mem.storev] in Hst;
              eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hne; exact (Hne eq_refl)]);
        split; [reflexivity | split; [reflexivity | split; [rewrite PTree.gso by id_neq; reflexivity |
        split; [rewrite PTree.gso by id_neq; reflexivity | split]]]];
        [ exists s_stat0, h_stat0; split; [rewrite PTree.gso by id_neq; exact Hfl | split;
          [ eapply unchanged_on_loadv; [exact HuncI | intros; congruence | exact HlH0]
          | exact Hh0 ]]
        | eapply Mem.unchanged_on_implies; [exact HuncI |
            intros b _ [_ Hall] _ Heq; subst; exact (proj1 (Hall _ Hsym) eq_refl)] ] end. }
  step_seq_pair.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'13 _) _) _ _ _ _ |- _ =>
        destruct (Hint _ _ _ _ Hs) as (_ & Ho & _); contradiction end. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'13 _) _) _ _ _ Out_normal,
                  Hm : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _ _ _ _ |- _ =>
    destruct (Hint _ _ _ _ Hs) as (-> & _ & HdfI & HpfI & (sI & hI & HflI & HlHI & HhI) & HuncI);
    destruct (Hmiss _ _ _ _ _ _ sI hI HflI HlHI Hm) as (-> & -> & HflF & HdfF & HpfF & HlHF & HuncM) end.
  split; [reflexivity | split; [reflexivity | split; [congruence | split; [congruence | split]]]].
  - exists sI, hI. exact (conj HflF (conj HlHF HhI)).
  - eapply Mem.unchanged_on_trans; [exact HuncI | exact HuncM].
Qed.

Lemma free_two_fresh_unchanged_gen : forall (Q : block -> Z -> Prop) m mB mZ m' b1 b2,
  (forall b i, Q b i -> Mem.valid_block m b) ->
  ~ Mem.valid_block m b1 -> ~ Mem.valid_block m b2 ->
  Mem.unchanged_on Q m mB ->
  Mem.unchanged_on Q mB mZ ->
  Mem.free_list mZ [(b1, 0, 4); (b2, 0, 4)] = Some m' ->
  Mem.unchanged_on Q m m'.
Proof.
  intros Q m mB mZ m' b1 b2 HQ Hnv1 Hnv2 Hu1 Hu2 Hfl.
  cbn [Mem.free_list] in Hfl.
  destruct (Mem.free mZ b1 0 4) as [mZ1|] eqn:F1; [| discriminate].
  destruct (Mem.free mZ1 b2 0 4) as [mZ2|] eqn:F2; [| discriminate].
  inv Hfl.
  eapply Mem.unchanged_on_trans; [exact Hu1 |].
  eapply Mem.unchanged_on_trans; [exact Hu2 |].
  eapply Mem.unchanged_on_trans;
    [ apply (Mem.free_unchanged_on Q _ _ _ _ _ F1); intros i _ Hq; exact (Hnv1 (HQ _ _ Hq))
    | apply (Mem.free_unchanged_on Q _ _ _ _ _ F2); intros i _ Hq; exact (Hnv2 (HQ _ _ Hq)) ].
Qed.

(* ======================================================================= *)
(* 2. Full In-Bounds Operational `eval_funcall` for `SC.f_find_floor`      *)
(* ======================================================================= *)

(** **FULL IN-BOUNDS OPERATIONAL `eval_funcall` FOR `SC.f_find_floor`** over any
    linked core program `lp` (`jrb_linked_core lp`)! *)
Theorem op_find_floor_inbounds_general :
  forall lp (P_stat P_dyn : mem -> val -> float32 -> Prop)
         m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_dyn ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_dyn -> list_disjoint_from b_pf m sn_dyn ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
    (forall s bs os nx ny nz oo,
       on_list m sn_dyn s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false ->
       P_dyn m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    (forall s bs os nx ny nz oo,
       on_list m sn_stat s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false ->
       P_stat m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\
      (h = f32_z (-11000) \/
       (exists s, on_list m sn_stat s /\ P_stat m s h) \/
       (exists s, on_list m sn_dyn s /\ P_dyn m s h))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gNumCalls /\
         id <> SC._gNumFindFloorMisses /\
         id <> SC._gFindFloorIncludeSurfaceIntangible)) m m'.
Proof.
  intros lp P_stat P_dyn m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_pfd Hne_pfs
         Hld_d Hld_s Hval_d Hdisj_d Hval_s Hdisj_s HP_d HP_s Hfun.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  assert (Hrx : -32768 <= sx <= 32767) by lia.
  assert (Hrz : -32768 <= sz <= 32767) by lia.
  destruct (point_cell_index_in_bounds sx ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx_rng].
  destruct (point_cell_index_in_bounds sz ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz_rng].
  unfold NUM_CELLS_INDEX in Hcx_rng, Hcz_rng.
  set (cx := point_cell_index sx) in *.
  set (cz := point_cell_index sz) in *.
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
    inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try kill_some_none;
    match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hu : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hu; inv Hu end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  rewrite int_neg_11000 in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end end.
  (* 2. dynamicHeight = -11000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gss in *; try kill_some_none;
    match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hu : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hu; inv Hu end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  rewrite int_neg_11000 in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end end.
  (* 3. x, y, z *)
  step_seq_set_id SC._x.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle xPos) _ tshort _ = Some ?vx1,
                  Hc2 : Cop.sem_cast ?vx1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrx Hc2) as -> end.
  step_seq_set_id SC._y.
  step_seq_set_id SC._z.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)). clean_some.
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
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)).
  match goal with Heq : Some (Vptr ?b0 ?o0) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0,
                  Hc2 : Cop.sem_cast ?v0 _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1;
    apply cast_ptr_same in Hc2; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some ?mZ |- _ =>
      rename Hs into HstPF0; rename mZ into m_f0 end end.
  assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mB)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
  assert (Hm0_props :
    Mem.loadv Mfloat32 m_f0 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\
    Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m_f0 /\
    Mem.loadv Mint32 m_f0 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_dyn /\
    Mem.loadv Mint32 m_f0 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_stat).
  { cbn [Mem.storev] in HstH0, HstD0, HstPF0.
    match type of HstH0 with Mem.store _ mB _ _ _ = Some ?mH0 =>
      match type of HstD0 with Mem.store _ mH0 _ _ _ = Some ?mD0 =>
        assert (HuBD0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b) mB mD0)
          by (eapply Mem.unchanged_on_trans;
              [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ _ HstH0);
                intros i _ Hv; exact (HnvH Hv)
              | apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ _ HstD0);
                intros i _ Hv; exact (HnvD Hv) ]);
        assert (HuPF : Mem.unchanged_on (fun b _ => b <> b_pf) mD0 m_f0)
          by (apply (Mem.store_unchanged_on (fun b _ => b <> b_pf) _ _ _ _ _ _ HstPF0);
              intros i _ Hne; exact (Hne eq_refl)) end end.
    assert (HuB0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) mB m_f0)
      by (eapply Mem.unchanged_on_trans;
          [ eapply Mem.unchanged_on_implies; [exact HuBD0 | intros b _ [Hv _] _; exact Hv]
          | eapply Mem.unchanged_on_implies; [exact HuPF | intros b _ [_ Hne] _; exact Hne] ]).
    assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f0)
      by (eapply Mem.unchanged_on_trans;
          [ eapply Mem.unchanged_on_implies; [exact HuAB | intros b _ [Hv _] _; exact Hv]
          | exact HuB0 ]).
    split; [| split; [| split; [exact HuM0 | split; [exact HuB0 | split]]]].
    - cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ HstPF0) by (left; exact HneHpf).
      rewrite (Mem.load_store_other _ _ _ _ _ _ HstD0) by (left; exact HneHD).
      rewrite (Mem.load_store_same _ _ _ _ _ _ HstH0). reflexivity.
    - cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ HstPF0) by (left; exact HneDpf).
      rewrite (Mem.load_store_same _ _ _ _ _ _ HstD0). reflexivity.
    - eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_d) | congruence] | exact Hld_d].
    - eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]. }
  destruct Hm0_props as (HlH0 & HlD0 & HuM0 & HuB0 & Hld_d0 & Hld_s0).
  destruct (list_valid_disjoint_unchanged _ b_pf m m_f0 sn_dyn HuM0
              (fun b _ Hv Hne => conj Hv Hne) Hval_d Hdisj_d) as (Hrev_d0 & Hsv_d0).
  (* 5. In-bounds x and z OOB guards -> Sskip *)
  assert (Ex_inb : ((sx <=? -8192) || (8192 <=? sx)) = false)
    by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  assert (Ez_inb : ((sz <=? -8192) || (8192 <=? sz)) = false)
    by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  step_seq_pair.
  2:{ split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_inb in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
  split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
  step_oob_guard SC._t'1 Hrx. rewrite Ex_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  step_seq_pair.
  2:{ split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_inb in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
  split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
  step_oob_guard SC._t'2 Hrz. rewrite Ez_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  (* 6. cellX = point_cell_index sx, cellZ = point_cell_index sz *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellX _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_cell_index_expr _ _ _ _ SC._x sx) in He;
      [ subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | exact Hinx ] end end.
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellZ _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_cell_index_expr _ _ _ _ SC._z sz) in He;
      [ subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | exact Hinz ] end end.
  (* 7. surfaceList = gDynamicSurfacePartition[cellZ][cellX][0].next *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_partition_slot_load _ _ _ _ SC._gDynamicSurfacePartition b_dyn cz cx 0) in He;
      [ idtac | exact HC | rewrite !PTree.gso by id_neq; reflexivity | exact Hsym_d
      | rewrite PTree.gss; reflexivity | rewrite PTree.gso by id_neq; rewrite PTree.gss; reflexivity
      | exact Hcz_rng | exact Hcx_rng | lia ];
      rewrite Hld_d0 in He; clean_some end end.
  (* 8. dynamicFloor = find_floor_from_list(sn_dyn, x, y, z, &dynamicHeight) *)
  step_seq_pair.
  2:{ step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicFloor _) _ _ _ _ |- _ => inv Hs; contradiction end. }
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'3) _ _) _ _ _ Out_normal |- _ => inv Hc end.
        cbn [set_opttemp] in *.
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicFloor _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  destruct (jrb_core_resolves_find_floor_from_list lp Hcore) as (b_ffl & Hsym_ffl & Hfd_ffl).
  match goal with Hf : eval_expr _ _ _ _ (Evar SC._find_floor_from_list _) _ |- _ =>
    inv Hf;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_floor_from_list _) _ _ _ |- _ =>
      inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; kill_access_mode end end.
  rewrite Hsym_ffl in *. clean_some.
  rewrite Hfd_ffl in *. clean_some.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc1 : Cop.sem_cast _ (typeof (Etempvar SC._surfaceList _)) _ _ = Some _ |- _ =>
      cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
      match goal with Hc2 : Cop.sem_cast (Vint (Int.repr sx)) _ tint _ = Some _ |- _ =>
        cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc2; inv Hc2 end;
      match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs;
        match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
          match goal with Hc4 : Cop.sem_cast (Vint (Int.repr sz)) _ tint _ = Some _ |- _ =>
            cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc4; inv Hc4 end;
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs;
            match goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar SC._dynamicHeight tfloat) _) _ |- _ =>
              inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
              match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight tfloat) _ _ _ |- _ =>
                inv Hl; rewrite PTree.gss in *; try kill_some_none;
                match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end end;
            match goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ =>
              cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
            match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end end.
  match goal with Hcall : eval_funcall _ _ ?m_in (Internal SC.f_find_floor_from_list) (?sn_in :: _ :: _ :: _ :: _ :: nil) _ ?mD1 ?sD1 |- _ =>
    try rename m_in into m_f0; try rename sn_in into sn_dyn;
    rename mD1 into m_f1; rename sD1 into s_dyn;
    pose proof (op_find_floor_from_list_cell_inv (fun _ s => on_list m sn_dyn s)
                  _ _ _ _ _ _ _ _ _ _ _ HC Hrev_d0 Hcall) as HresD end.
  assert (Hm1_props :
    Mem.unchanged_on (fun b _ => b <> bD) m_f0 m_f1 /\
    Mem.loadv Mfloat32 m_f1 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z (-11000))) /\
    exists h_dyn,
      Mem.loadv Mfloat32 m_f1 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) /\
      (h_dyn = f32_z (-11000) \/ exists s, on_list m sn_dyn s /\ P_dyn m s h_dyn)).
  { destruct HresD as [(-> & -> & ->) | (Hon_d & _ & HuncD & HhitD)].
    - split; [apply Mem.unchanged_on_refl | split; [exact HlH0 |]].
      exists (f32_z (-11000)). split; [exact HlD0 | left; reflexivity].
    - destruct HhitD as (bs & os & X & Z & nx & ny & nz & oo & hd &
        -> & _ & HX & HZ & Hnx0 & Hny0 & Hnz0 & Hoo0 & Hnyz & -> & _ & HstD).
      injection HX as <-. injection HZ as <-.
      destruct (Hsv_d0 _ bs os Hon_d eq_refl) as [Hvb_bs Hne_bspf].
      assert (Hnx : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnx0]).
      assert (Hny : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hny0]).
      assert (Hnz : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnz0]).
      assert (Hoo : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hoo0]).
      pose proof (HP_d _ bs os nx ny nz oo Hon_d eq_refl Hnx Hny Hnz Hoo Hnyz) as HPd.
      split; [exact HuncD | split].
      + eapply unchanged_on_loadv; [exact HuncD | intros; exact HneHD | exact HlH0].
      + eexists _. split; [cbn [Mem.storev Mem.loadv] in *; rewrite (Mem.load_store_same _ _ _ _ _ _ HstD); reflexivity |].
        right. exists (Vptr bs os). exact (conj Hon_d HPd). }
  match type of HresD with
  | (_ /\ _ /\ ?tD = E0) \/ _ =>
      assert (HtD_E0 : tD = E0) by (destruct HresD as [(_ & _ & ->) | (_ & -> & _)]; reflexivity);
      subst tD
  end.
  clear HresD.
  destruct Hm1_props as (Hunc01 & HlH1 & h_dyn & HlD1 & Hhdyn_ok).
  assert (Hunc01_m : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m_f0 m_f1)
    by (eapply Mem.unchanged_on_implies; [exact Hunc01 | intros b _ Hv _ Heq; subst; exact (HnvD Hv)]).
  assert (HuncM1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f1)
    by (eapply Mem.unchanged_on_trans; [exact HuM0 | eapply Mem.unchanged_on_implies; [exact Hunc01_m | intros b _ [Hv _] _; exact Hv]]).
  assert (Hld_s1 : Mem.loadv Mint32 m_f1 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 0))) = Some sn_stat)
    by (eapply unchanged_on_loadv; [exact Hunc01_m | intros; exact (Hgv _ _ Hsym_s) | exact Hld_s0]).
  destruct (list_valid_disjoint_unchanged _ b_pf m m_f1 sn_stat HuncM1
              (fun b _ Hv Hne => conj Hv Hne) Hval_s Hdisj_s) as (Hrev_s1 & Hsv_s1).
  (* 9. surfaceList = gStaticSurfacePartition[cellZ][cellX][0].next *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_partition_slot_load _ _ _ _ SC._gStaticSurfacePartition b_stat cz cx 0) in He;
      [ idtac | exact HC | rewrite !PTree.gso by id_neq; reflexivity | exact Hsym_s
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity
      | exact Hcz_rng | exact Hcx_rng | lia ];
      rewrite Hld_s1 in He; clean_some end end.
  (* 10. floor = find_floor_from_list(sn_stat, x, y, z, &height) *)
  step_seq_pair.
  2:{ step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._floor _) _ _ _ _ |- _ => inv Hs; contradiction end. }
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'4) _ _) _ _ _ Out_normal |- _ => inv Hc end.
        cbn [set_opttemp] in *.
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._floor _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hf : eval_expr _ _ _ _ (Evar SC._find_floor_from_list _) _ |- _ =>
    inv Hf;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_floor_from_list _) _ _ _ |- _ =>
      inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; kill_access_mode end end.
  rewrite Hsym_ffl in *. clean_some.
  rewrite Hfd_ffl in *. clean_some.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc1 : Cop.sem_cast _ (typeof (Etempvar SC._surfaceList _)) _ _ = Some _ |- _ =>
      cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
      match goal with Hc2 : Cop.sem_cast (Vint (Int.repr sx)) _ tint _ = Some _ |- _ =>
        cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc2; inv Hc2 end;
      match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs;
        match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
          match goal with Hc4 : Cop.sem_cast (Vint (Int.repr sz)) _ tint _ = Some _ |- _ =>
            cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc4; inv Hc4 end;
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs;
            match goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar SC._height tfloat) _) _ |- _ =>
              inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
              match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
                inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try kill_some_none;
                match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end end;
            match goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ =>
              cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
            match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end end.
  match goal with Hcall : eval_funcall _ _ ?m_in (Internal SC.f_find_floor_from_list) (?sn_in :: _ :: _ :: _ :: _ :: nil) _ ?mS2 ?sS2 |- _ =>
    try rename m_in into m_f1; try rename sn_in into sn_stat;
    rename mS2 into m_f2; rename sS2 into s_stat0;
    pose proof (op_find_floor_from_list_cell_inv (fun _ s => on_list m sn_stat s)
                  _ _ _ _ _ _ _ _ _ _ _ HC Hrev_s1 Hcall) as HresS end.
  assert (Hm2_props :
    Mem.unchanged_on (fun b _ => b <> bH) m_f1 m_f2 /\
    Mem.loadv Mfloat32 m_f2 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) /\
    exists h_stat0,
      Mem.loadv Mfloat32 m_f2 (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat0) /\
      (h_stat0 = f32_z (-11000) \/ exists s, on_list m sn_stat s /\ P_stat m s h_stat0)).
  { destruct HresS as [(-> & -> & ->) | (Hon_s & _ & HuncS & HhitS)].
    - split; [apply Mem.unchanged_on_refl | split; [exact HlD1 |]].
      exists (f32_z (-11000)). split; [exact HlH1 | left; reflexivity].
    - destruct HhitS as (bs & os & X & Z & nx & ny & nz & oo & hs &
        -> & _ & HX & HZ & Hnx1 & Hny1 & Hnz1 & Hoo1 & Hnyz & -> & _ & HstH).
      injection HX as <-. injection HZ as <-.
      destruct (Hsv_s1 _ bs os Hon_s eq_refl) as [Hvb_bs Hne_bspf].
      assert (Hnx : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnx1]).
      assert (Hny : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hny1]).
      assert (Hnz : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hnz1]).
      assert (Hoo : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspf) | exact Hoo1]).
      pose proof (HP_s _ bs os nx ny nz oo Hon_s eq_refl Hnx Hny Hnz Hoo Hnyz) as HPs.
      split; [exact HuncS | split].
      + eapply unchanged_on_loadv; [exact HuncS | intros; congruence | exact HlD1].
      + eexists _. split; [cbn [Mem.storev Mem.loadv] in *; rewrite (Mem.load_store_same _ _ _ _ _ _ HstH); reflexivity |].
        right. exists (Vptr bs os). exact (conj Hon_s HPs). }
  match type of HresS with
  | (_ /\ _ /\ ?tS = E0) \/ _ =>
      assert (HtS_E0 : tS = E0) by (destruct HresS as [(_ & _ & ->) | (_ & -> & _)]; reflexivity);
      subst tS
  end.
  clear HresS.
  destruct Hm2_props as (Hunc12 & HlD2 & h_stat0 & HlH2 & Hhs0_ok).
  assert (Hunc12_m : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m_f1 m_f2)
    by (eapply Mem.unchanged_on_implies; [exact Hunc12 | intros b _ Hv _ Heq; subst; exact (HnvH Hv)]).
  assert (HuncM2 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m m_f2)
    by (eapply Mem.unchanged_on_trans; [exact HuncM1 | eapply Mem.unchanged_on_implies; [exact Hunc12_m | intros b _ [Hv _] _; exact Hv]]).
  (* 11. Intangible check + miss counter *)
  match goal with Hrem : exec_stmt _ _ _ ?le_cur m_f2
      (Ssequence (Ssequence (Sset SC._t'13 _) _) (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _)) _ _ _ _ |- _ =>
    inv Hrem;
    [ match goal with Hs1 : exec_stmt _ _ _ le_cur m_f2 (Ssequence (Sset SC._t'13 _) _) _ _ _ Out_normal,
                      Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _) _ _ _ _ |- _ =>
        inv Hs2;
        [ match goal with Hm1 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _ _ _ Out_normal,
                          Htail : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'9 _) _) _) _ _ _ _ |- _ =>
            assert (Hboth : exec_stmt function_entry2 (globalenv lp)
              (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
              le_cur m_f2
              (Ssequence (Ssequence (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
                 (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
                   (Ssequence
                     (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                       (Ssequence
                         (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
                         (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
                       (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
                     (Sifthenelse (Etempvar SC._t'6 tint)
                       (Ssequence
                         (Ssequence
                           (Sset SC._t'14 (Evar SC._height tfloat))
                           (Scall (Some SC._t'5)
                             (Evar SC._find_floor_from_list
                               (Tfunction ((tptr sn_ty) :: tint :: tint :: tint :: (tptr tfloat) :: nil) (tptr surf_ty) cc_default))
                             ((Etempvar SC._surfaceList (tptr sn_ty)) ::
                              (Etempvar SC._x tshort) ::
                              (Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat)
                                       (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint) ::
                              (Etempvar SC._z tshort) ::
                              (Eaddrof (Evar SC._height tfloat) (tptr tfloat)) :: nil)))
                         (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty))))
                       Sskip))
                   (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))))
                 (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                   (Ssequence (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
                     (Sassign (Evar SC._gNumFindFloorMisses tint) (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
                   Sskip)) _ _ _ Out_normal)
              by (eapply exec_Sseq_1; [exact Hs1 | exact Hm1]);
            destruct (exec_floor_intangible_and_miss lp P_stat bH bD b_pf le_cur m m_f2 sn_stat sx sz
                        h_stat0 s_stat0 _ _ _ _ Hcore Hgv HnvH HnvD HneHD HuncM2 Hval_s Hdisj_s HP_s
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(rewrite PTree.gss; reflexivity) HlH2 Hhs0_ok Hboth)
              as (HtrI & _ & HdfI & HpfI & (s_stat1 & h_stat1 & HflI & HlH3 & Hhs1_ok) & Hunc23);
            rewrite !PTree.gso in HdfI, HpfI by id_neq;
            rewrite PTree.gss in HdfI;
            repeat (rewrite PTree.gss in HpfI || (rewrite PTree.gso in HpfI by id_neq));
            assert (HtrI_split : forall tA tB, Eapp tA tB = E0 -> tA = E0 /\ tB = E0)
              by (intros tA tB He; destruct tA; destruct tB; try (exfalso; discriminate He); split; reflexivity);
            apply HtrI_split in HtrI as [-> ->]; clear HtrI_split Hs1 Hm1 Hboth
          end
        | match goal with Hs1' : exec_stmt _ _ _ le_cur m_f2 (Ssequence (Sset SC._t'13 _) _) _ _ _ Out_normal,
                          Hm2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _ _ _ _ |- _ =>
            assert (Hboth : exec_stmt function_entry2 (globalenv lp)
              (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
              le_cur m_f2
              (Ssequence (Ssequence (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
                 (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
                   (Ssequence
                     (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                       (Ssequence
                         (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
                         (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
                       (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
                     (Sifthenelse (Etempvar SC._t'6 tint)
                       (Ssequence
                         (Ssequence
                           (Sset SC._t'14 (Evar SC._height tfloat))
                           (Scall (Some SC._t'5)
                             (Evar SC._find_floor_from_list
                               (Tfunction ((tptr sn_ty) :: tint :: tint :: tint :: (tptr tfloat) :: nil) (tptr surf_ty) cc_default))
                             ((Etempvar SC._surfaceList (tptr sn_ty)) ::
                              (Etempvar SC._x tshort) ::
                              (Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat)
                                       (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint) ::
                              (Etempvar SC._z tshort) ::
                              (Eaddrof (Evar SC._height tfloat) (tptr tfloat)) :: nil)))
                         (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty))))
                       Sskip))
                   (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))))
                 (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                   (Ssequence (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
                     (Sassign (Evar SC._gNumFindFloorMisses tint) (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
                   Sskip)) _ _ _ _)
              by (eapply exec_Sseq_1; [exact Hs1' | exact Hm2]);
            destruct (exec_floor_intangible_and_miss lp P_stat bH bD b_pf le_cur m m_f2 sn_stat sx sz
                        h_stat0 s_stat0 _ _ _ _ Hcore Hgv HnvH HnvD HneHD HuncM2 Hval_s Hdisj_s HP_s
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                        ltac:(rewrite PTree.gss; reflexivity) HlH2 Hhs0_ok Hboth)
              as (_ & Ho & _); contradiction end ] end
    | match goal with Hs1 : exec_stmt _ _ _ le_cur m_f2 (Ssequence (Sset SC._t'13 _) _) _ _ _ _ |- _ =>
        assert (Hboth : exec_stmt function_entry2 (globalenv lp)
          (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
          le_cur m_f2
          (Ssequence (Ssequence (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
             (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
               (Ssequence
                 (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
                   (Ssequence
                     (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
                     (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
                   (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
                 (Sifthenelse (Etempvar SC._t'6 tint)
                   (Ssequence
                     (Ssequence
                       (Sset SC._t'14 (Evar SC._height tfloat))
                       (Scall (Some SC._t'5)
                         (Evar SC._find_floor_from_list
                           (Tfunction ((tptr sn_ty) :: tint :: tint :: tint :: (tptr tfloat) :: nil) (tptr surf_ty) cc_default))
                         ((Etempvar SC._surfaceList (tptr sn_ty)) ::
                          (Etempvar SC._x tshort) ::
                          (Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat)
                                   (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint) ::
                          (Etempvar SC._z tshort) ::
                          (Eaddrof (Evar SC._height tfloat) (tptr tfloat)) :: nil)))
                     (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty))))
                   Sskip))
               (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))))
             (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
               (Ssequence (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
                 (Sassign (Evar SC._gNumFindFloorMisses tint) (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
               Sskip)) _ _ _ _)
          by (eapply exec_Sseq_2; [exact Hs1 | assumption]);
        destruct (exec_floor_intangible_and_miss lp P_stat bH bD b_pf le_cur m m_f2 sn_stat sx sz
                    h_stat0 s_stat0 _ _ _ _ Hcore Hgv HnvH HnvD HneHD HuncM2 Hval_s Hdisj_s HP_s
                    ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                    ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                    ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                    ltac:(rewrite PTree.gss; reflexivity) HlH2 Hhs0_ok Hboth)
          as (_ & Ho & _); contradiction end ] end.
  assert (HlD3 : Mem.loadv Mfloat32 _ (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn))
    by (eapply unchanged_on_loadv; [exact Hunc23 |
          intros; split; [congruence | intros id Hsb; exfalso; exact (HnvD (Hgv _ _ Hsb))] | exact HlD2]).
  (* 12. Merge: if (dynamicHeight > height) { floor = dynamicFloor; height = dynamicHeight; } *)
  step_seq_pair.
  2:{ match goal with Hmrg : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
        destruct (exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor
                    h_stat1 h_dyn s_stat1 s_dyn _ _ _ _ HneHD
                    ltac:(id_neq) ltac:(id_neq) ltac:(id_neq)
                    ltac:(id_neq) ltac:(id_neq) HflI HdfI HlH3 HlD3 Hmrg)
          as (_ & Ho & _); contradiction end. }
  match goal with Hmrg : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ Out_normal |- _ =>
    destruct (exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor
                h_stat1 h_dyn s_stat1 s_dyn _ _ _ _ HneHD
                ltac:(id_neq) ltac:(id_neq) ltac:(id_neq)
                ltac:(id_neq) ltac:(id_neq) HflI HdfI HlH3 HlD3 Hmrg)
      as (-> & _ & Hunc34 & Hmrg_res & Hkeep_mrg); clear Hmrg end.
  assert (Hpf4 : _ ! SC._pfloor = Some (Vptr b_pf o_pf))
    by (rewrite Hkeep_mrg by id_neq; exact HpfI).
  match type of Hunc34 with Mem.unchanged_on _ _ ?m_mrg =>
  assert (Hmrg_h : exists h_fin,
    Mem.loadv Mfloat32 m_mrg (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin) /\
    (h_fin = f32_z (-11000) \/
     (exists s, on_list m sn_stat s /\ P_stat m s h_fin) \/
     (exists s, on_list m sn_dyn s /\ P_dyn m s h_fin)));
  [ destruct Hmrg_res as [[HlH4 _] | [HlH4 _]];
    [ exists h_stat1; split; [exact HlH4 | destruct Hhs1_ok as [H1_ | H2_]; [left; exact H1_ | right; left; exact H2_]]
    | exists h_dyn; split; [exact HlH4 | destruct Hhdyn_ok as [H1_ | H2_]; [left; exact H1_ | right; right; exact H2_]] ]
  | ] end.
  destruct Hmrg_h as (h_fin & HlH4 & Hhfin_ok).
  (* 13. *pfloor = floor *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; inv_eexpr end.
  rewrite Hpf4 in *.
  match goal with Heq : Some (Vptr b_pf o_pf) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 ?m_pre (Vptr b_pf o_pf) _ = Some ?m_post |- _ =>
      assert (Hunc45 : Mem.unchanged_on (fun b _ => b <> b_pf) m_pre m_post)
        by (cbn [Mem.storev] in Hs;
            eapply Mem.store_unchanged_on; [exact Hs | intros i _ Hne; exact (Hne eq_refl)]) end end.
  assert (HlH5 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin))
    by (eapply unchanged_on_loadv; [exact Hunc45 | intros; exact HneHpf | exact HlH4]).
  (* 14. gNumCalls.floor++ *)
  step_seq_pair.
  2:{ match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ _ |- _ =>
        eapply exec_gNumCalls_inc in Hnc;
        [ destruct Hnc as (_ & Ho & _); contradiction
        | rewrite !PTree.gso by id_neq; reflexivity ] end. }
  match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ Out_normal |- _ =>
    eapply exec_gNumCalls_inc in Hnc;
    [ destruct Hnc as (-> & _ & b_nc & Hsym_nc & Hunc56)
    | rewrite !PTree.gso by id_neq; reflexivity ] end.
  assert (Hne_nc_H : b_nc <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym_nc))).
  assert (HlH6 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin))
    by (eapply unchanged_on_loadv; [exact Hunc56 | intros; congruence | exact HlH5]).
  (* 15. return height + free_list *)
  step_seq_set_id SC._t'7.
  match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *;
               match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end
              | rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; discriminate ] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; kill_access_mode;
      match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end end.
  rewrite HlH6 in *. clean_some.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_floor] in Horv;
    destruct Horv as [_ Hc_ret]; cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc_ret; inv Hc_ret end.
  split; [reflexivity | split; [exists h_fin; split; [reflexivity | exact Hhfin_ok] |]].
  set (Q := fun (b : block) (_ : Z) => Mem.valid_block m b /\ b <> b_pf /\
    (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)).
  assert (Hu_mB : Mem.unchanged_on Q m mB)
    by (eapply Mem.unchanged_on_implies; [exact HuAB | intros b _ [Hv _] _; exact Hv]).
  match type of Hunc56 with Mem.unchanged_on _ _ ?m_fin =>
  assert (Hu_B6 : Mem.unchanged_on Q mB m_fin);
  [ eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact HuB0 | intros b _ [Hv [Hne _]] _; exact (conj Hv Hne)] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc01_m | intros b _ [Hv _] _; exact Hv] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc12_m | intros b _ [Hv _] _; exact Hv] |];
    eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc23 |
          intros b _ [Hv [_ Hall]] _; split; [intro Heq; subst; exact (HnvH Hv) | intros id Hsb; destruct (Hall id Hsb) as (_ & Ha_ & Hb_); exact (conj Hb_ Ha_)]] |];
    eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc34 | intros b _ [Hv _] _ Heq; subst; exact (HnvH Hv)] |];
    eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc45 | intros b _ [_ [Hne _]] _; exact Hne] |];
    eapply Mem.unchanged_on_implies; [exact Hunc56 |
      intros b _ [_ [_ Hall]] _ Heq; subst; exact (proj1 (Hall _ Hsym_nc) eq_refl)]
  | ] end.
  match goal with Hfl_m : Mem.free_list ?mm _ = Some m' |- _ =>
    first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl_m
          | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl_m ];
    match type of Hfl_m with Mem.free_list mm [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      eapply (free_two_fresh_unchanged_gen Q _ _ _ _ b1 b2);
      [ intros b _ [Hv _]; exact Hv | assumption | assumption | exact Hu_mB | exact Hu_B6 | exact Hfl_m ] end end.
Qed.

(** Representation predicate linking a cell's floor list to a JRB triangle set
    with bounded plane height `h <= tri_max_y t`. *)
Definition cell_floor_plane_sound
    (tris : list tri) (cx cz : Z) (m : mem) (sn : val) (X Z : int) : Prop :=
  forall s, on_list m sn s ->
    exists t,
      In t tris /\
      tri_ny_sign_floor t = true /\
      tri_in_cell cx cz t = true /\
      -16777216 <= tri_max_y t <= 16777216 /\
      surf_from_tri m s t /\
      (forall bs os nx ny nz oo,
         s = Vptr bs os ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
         Float32.cmp Ceq ny Float32.zero = false ->
         Float32.cmp Cle (surface_plane_h_f32 X Z nx ny nz oo) (f32_z (tri_max_y t)) = true).

(** **DIRECT INSTANTIATION 1 (Star 3 / Treasure Chest Cells `5 <= cx <= 7, 5 <= cz <= 6`)**:
    In ANY Star 3 or Treasure Chest cell with empty dynamic list (certified by
    `dynamic_platforms_disjoint_from_cave_and_tunnel`), FULL `eval_funcall` of
    `SC.f_find_floor` UNCONDITIONALLY returns `Vsingle h` with `h <= -2812.0f`! *)
Theorem op_find_floor_star3_chest_le_neg2812 :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
    cell_floor_plane_sound jrb_all_1219_tris (point_cell_index sx) (point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2812)) = true).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  set (P_bound := fun (_ : mem) (_ : val) (h : float32) => Float32.cmp Cle h (f32_z (-2812)) = true).
  assert (HP_s : forall s bs os nx ny nz oo,
    on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false ->
    P_bound m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hrng_t & _ & Hpl).
    pose proof (star3_chest_cells_all1219_floors_le_neg2812 _ _ t Hcell Hin Hfl Htic) as Hle.
    unfold P_bound, chest_floor_y in *.
    eapply f32_cmp_le_trans_z; [exact (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) | exact Hrng_t | lia | exact Hle]. }
  destruct (op_find_floor_inbounds_general lp P_bound (fun _ _ _ => False)
              m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon))
              HP_s Hfun) as (Htr & (h & Hv & Hcases) & _).
  split; [exact Htr | exists h; split; [exact Hv |]].
  destruct Hcases as [-> | [(s_ & _ & Hpb) | (s_ & _ & [])]].
  - vm_compute; reflexivity.
  - exact Hpb.
Qed.

(** **DIRECT INSTANTIATION 2 (Cave Interior Cells — Static Geometry, `h <= -2761.0f`)**. *)
Theorem op_find_floor_cave_static_le_neg2761 :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
    cell_floor_plane_sound jrb_area1_tris (point_cell_index sx) (point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2761)) = true).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  set (P_bound := fun (_ : mem) (_ : val) (h : float32) => Float32.cmp Cle h (f32_z (-2761)) = true).
  assert (HP_s : forall s bs os nx ny nz oo,
    on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false ->
    P_bound m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hrng_t & _ & Hpl).
    pose proof (cave_interior_static_floors_le_neg2761 _ _ t Hcell Hin Hfl Htic) as Hle.
    unfold P_bound.
    eapply f32_cmp_le_trans_z; [exact (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) | exact Hrng_t | lia | exact Hle]. }
  destruct (op_find_floor_inbounds_general lp P_bound (fun _ _ _ => False)
              m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon))
              HP_s Hfun) as (Htr & (h & Hv & Hcases) & _).
  split; [exact Htr | exists h; split; [exact Hv |]].
  destruct Hcases as [-> | [(s_ & _ & Hpb) | (s_ & _ & [])]].
  - vm_compute; reflexivity.
  - exact Hpb.
Qed.

(** **DIRECT INSTANTIATION 3 (Cave Interior Cells — All 1,219 Tris = Static + Rocks + Pillars, `h <= -2527.0f`)**. *)
Theorem op_find_floor_cave_all1219_le_neg2527 :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
    cell_floor_plane_sound jrb_all_1219_tris (point_cell_index sx) (point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2527)) = true).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  set (P_bound := fun (_ : mem) (_ : val) (h : float32) => Float32.cmp Cle h (f32_z (-2527)) = true).
  assert (HP_s : forall s bs os nx ny nz oo,
    on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false ->
    P_bound m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hrng_t & _ & Hpl).
    pose proof (cave_interior_all1219_floors_le_neg2527 _ _ t Hcell Hin Hfl Htic) as Hle.
    unfold P_bound.
    eapply f32_cmp_le_trans_z; [exact (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) | exact Hrng_t | lia | exact Hle]. }
  destruct (op_find_floor_inbounds_general lp P_bound (fun _ _ _ => False)
              m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon))
              HP_s Hfun) as (Htr & (h & Hv & Hcases) & _).
  split; [exact Htr | exists h; split; [exact Hv |]].
  destruct Hcases as [-> | [(s_ & _ & Hpb) | (s_ & _ & [])]].
  - vm_compute; reflexivity.
  - exact Hpb.
Qed.

(* ======================================================================= *)
(* 3. Full In-Bounds Operational `eval_funcall` for `SC.f_find_ceil`       *)
(* ======================================================================= *)

(** **FULL IN-BOUNDS OPERATIONAL `eval_funcall` FOR `SC.f_find_ceil`** over any
    linked core program `lp` (`jrb_linked_core lp`)! *)
Theorem op_find_ceil_inbounds_general :
  forall lp (P_stat P_dyn : mem -> val -> float32 -> Prop)
         m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pc ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pc <> b_dyn -> b_pc <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_dyn ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_stat ->
    list_valid_in m sn_dyn -> list_disjoint_from b_pc m sn_dyn ->
    list_valid_in m sn_stat -> list_disjoint_from b_pc m sn_stat ->
    (forall s bs os nx ny nz oo,
       on_list m sn_dyn s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false ->
       P_dyn m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    (forall s bs os nx ny nz oo,
       on_list m sn_stat s -> s = Vptr bs os ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
       Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
       Float32.cmp Ceq ny Float32.zero = false ->
       P_stat m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\
      (h = f32_z 20000 \/
       (exists s, on_list m sn_stat s /\ P_stat m s h) \/
       (exists s, on_list m sn_dyn s /\ P_dyn m s h))) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gNumCalls)) m m'.
Proof.
  intros lp P_stat P_dyn m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_dyn sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hsym_d Hsym_s Hne_pcd Hne_pcs
         Hld_d Hld_s Hval_d Hdisj_d Hval_s Hdisj_s HP_d HP_s Hfun.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  assert (Hrx : -32768 <= sx <= 32767) by lia.
  assert (Hrz : -32768 <= sz <= 32767) by lia.
  destruct (point_cell_index_in_bounds sx ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx_rng].
  destruct (point_cell_index_in_bounds sz ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz_rng].
  unfold NUM_CELLS_INDEX in Hcx_rng, Hcz_rng.
  set (cx := point_cell_index sx) in *.
  set (cz := point_cell_index sz) in *.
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
    inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try kill_some_none;
    match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end end.
  (* 2. dynamicHeight = 20000.0f *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; rewrite PTree.gss in *; try kill_some_none;
    match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end end.
  (* 3. x, y, z *)
  step_seq_set_id SC._x.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)). clean_some.
  match goal with Hc1 : Cop.sem_cast (Vsingle xPos) _ tshort _ = Some ?vx1,
                  Hc2 : Cop.sem_cast ?vx1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as ->;
    pose proof (sem_cast_s16_s16 _ _ _ Hrx Hc2) as -> end.
  step_seq_set_id SC._y.
  step_seq_set_id SC._z.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)). clean_some.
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
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)).
  match goal with Heq : Some (Vptr ?b0 ?o0) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0,
                  Hc2 : Cop.sem_cast ?v0 _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; inv Hc1;
    apply cast_ptr_same in Hc2; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some ?mZ |- _ =>
      rename Hs into HstPC0; rename mZ into m_f0 end end.
  assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mB)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
  assert (Hm0_props :
    Mem.loadv Mfloat32 m_f0 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\
    Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m_f0 /\
    Mem.loadv Mint32 m_f0 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_dyn /\
    Mem.loadv Mint32 m_f0 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_stat).
  { cbn [Mem.storev] in HstH0, HstD0, HstPC0.
    match type of HstH0 with Mem.store _ mB _ _ _ = Some ?mH0 =>
      match type of HstD0 with Mem.store _ mH0 _ _ _ = Some ?mD0 =>
        assert (HuBD0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b) mB mD0)
          by (eapply Mem.unchanged_on_trans;
              [ apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ _ HstH0);
                intros i _ Hv; exact (HnvH Hv)
              | apply (Mem.store_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ _ HstD0);
                intros i _ Hv; exact (HnvD Hv) ]);
        assert (HuPC : Mem.unchanged_on (fun b _ => b <> b_pc) mD0 m_f0)
          by (apply (Mem.store_unchanged_on (fun b _ => b <> b_pc) _ _ _ _ _ _ HstPC0);
              intros i _ Hne; exact (Hne eq_refl)) end end.
    assert (HuB0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) mB m_f0)
      by (eapply Mem.unchanged_on_trans;
          [ eapply Mem.unchanged_on_implies; [exact HuBD0 | intros b _ [Hv _] _; exact Hv]
          | eapply Mem.unchanged_on_implies; [exact HuPC | intros b _ [_ Hne] _; exact Hne] ]).
    assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f0)
      by (eapply Mem.unchanged_on_trans;
          [ eapply Mem.unchanged_on_implies; [exact HuAB | intros b _ [Hv _] _; exact Hv]
          | exact HuB0 ]).
    split; [| split; [| split; [exact HuM0 | split; [exact HuB0 | split]]]].
    - cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ HstPC0) by (left; exact HneHpc).
      rewrite (Mem.load_store_other _ _ _ _ _ _ HstD0) by (left; exact HneHD).
      rewrite (Mem.load_store_same _ _ _ _ _ _ HstH0). reflexivity.
    - cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ HstPC0) by (left; exact HneDpc).
      rewrite (Mem.load_store_same _ _ _ _ _ _ HstD0). reflexivity.
    - eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_d) | congruence] | exact Hld_d].
    - eapply unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv _ _ Hsym_s) | congruence] | exact Hld_s]. }
  destruct Hm0_props as (HlH0 & HlD0 & HuM0 & HuB0 & Hld_d0 & Hld_s0).
  destruct (list_valid_disjoint_unchanged _ b_pc m m_f0 sn_dyn HuM0
              (fun b _ Hv Hne => conj Hv Hne) Hval_d Hdisj_d) as (Hrev_d0 & Hsv_d0).
  (* 5. In-bounds x and z OOB guards -> Sskip *)
  assert (Ex_inb : ((sx <=? -8192) || (8192 <=? sx)) = false)
    by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  assert (Ez_inb : ((sz <=? -8192) || (8192 <=? sz)) = false)
    by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  step_seq_pair.
  2:{ split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
      step_oob_guard SC._t'1 Hrx. rewrite Ex_inb in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
  split_oob_seq SC._t'1; [| kill_oob_guard SC._t'1 Hrx].
  step_oob_guard SC._t'1 Hrx. rewrite Ex_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  step_seq_pair.
  2:{ split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
      step_oob_guard SC._t'2 Hrz. rewrite Ez_inb in *.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end. }
  split_oob_seq SC._t'2; [| kill_oob_guard SC._t'2 Hrz].
  step_oob_guard SC._t'2 Hrz. rewrite Ez_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  (* 6. cellX, cellZ *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellX _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_cell_index_expr _ _ _ _ SC._x sx) in He;
      [ subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | exact Hinx ] end end.
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellZ _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_cell_index_expr _ _ _ _ SC._z sz) in He;
      [ subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity | exact Hinz ] end end.
  (* 7. surfaceList = gDynamicSurfacePartition[cellZ][cellX][1].next *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_partition_slot_load _ _ _ _ SC._gDynamicSurfacePartition b_dyn cz cx 1) in He;
      [ idtac | exact HC | rewrite !PTree.gso by id_neq; reflexivity | exact Hsym_d
      | rewrite PTree.gss; reflexivity | rewrite PTree.gso by id_neq; rewrite PTree.gss; reflexivity
      | exact Hcz_rng | exact Hcx_rng | lia ];
      rewrite Hld_d0 in He; clean_some end end.
  (* 8. dynamicCeil = find_ceil_from_list(sn_dyn, x, y, z, &dynamicHeight) *)
  step_seq_pair.
  2:{ step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicCeil _) _ _ _ _ |- _ => inv Hs; contradiction end. }
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'3) _ _) _ _ _ Out_normal |- _ => inv Hc end.
        cbn [set_opttemp] in *.
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicCeil _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  destruct (jrb_core_resolves_find_ceil_from_list lp Hcore) as (b_fcl & Hsym_fcl & Hfd_fcl).
  match goal with Hf : eval_expr _ _ _ _ (Evar SC._find_ceil_from_list _) _ |- _ =>
    inv Hf;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_ceil_from_list _) _ _ _ |- _ =>
      inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; kill_access_mode end end.
  rewrite Hsym_fcl in *. clean_some.
  rewrite Hfd_fcl in *. clean_some.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc1 : Cop.sem_cast _ (typeof (Etempvar SC._surfaceList _)) _ _ = Some _ |- _ =>
      cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
      match goal with Hc2 : Cop.sem_cast (Vint (Int.repr sx)) _ tint _ = Some _ |- _ =>
        cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc2; inv Hc2 end;
      match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs;
        match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
          match goal with Hc4 : Cop.sem_cast (Vint (Int.repr sz)) _ tint _ = Some _ |- _ =>
            cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc4; inv Hc4 end;
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs;
            match goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar SC._dynamicHeight tfloat) _) _ |- _ =>
              inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
              match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight tfloat) _ _ _ |- _ =>
                inv Hl; rewrite PTree.gss in *; try kill_some_none;
                match goal with Heq : Some (bD, _) = Some (?l, _) |- _ => injection Heq as <- end end end;
            match goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ =>
              cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
            match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end end.
  match goal with Hcall : eval_funcall _ _ ?m_in (Internal SC.f_find_ceil_from_list) (?sn_in :: _ :: _ :: _ :: _ :: nil) _ ?mD1 ?sD1 |- _ =>
    try rename m_in into m_f0; try rename sn_in into sn_dyn;
    rename mD1 into m_f1; rename sD1 into s_dyn;
    pose proof (op_find_ceil_from_list_cell_inv (fun _ s => on_list m sn_dyn s)
                  _ _ _ _ _ _ _ _ _ _ _ HC Hrev_d0 Hcall) as HresD end.
  assert (Hm1_props :
    Mem.unchanged_on (fun b _ => b <> bD) m_f0 m_f1 /\
    Mem.loadv Mfloat32 m_f1 (Vptr bH Ptrofs.zero) = Some (Vsingle (f32_z 20000)) /\
    exists h_dyn,
      Mem.loadv Mfloat32 m_f1 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) /\
      (h_dyn = f32_z 20000 \/ exists s, on_list m sn_dyn s /\ P_dyn m s h_dyn)).
  { destruct HresD as [(-> & -> & ->) | (Hon_d & _ & HuncD & HhitD)].
    - split; [apply Mem.unchanged_on_refl | split; [exact HlH0 |]].
      exists (f32_z 20000). split; [exact HlD0 | left; reflexivity].
    - destruct HhitD as (bs & os & X & Z & nx & ny & nz & oo & hd &
        -> & _ & HX & HZ & Hnx0 & Hny0 & Hnz0 & Hoo0 & Hnyz & -> & _ & HstD).
      injection HX as <-. injection HZ as <-.
      destruct (Hsv_d0 _ bs os Hon_d eq_refl) as [Hvb_bs Hne_bspc].
      assert (Hnx : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hnx0]).
      assert (Hny : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hny0]).
      assert (Hnz : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hnz0]).
      assert (Hoo : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo))
        by (eapply unchanged_on_loadv_rev; [exact HuM0 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hoo0]).
      pose proof (HP_d _ bs os nx ny nz oo Hon_d eq_refl Hnx Hny Hnz Hoo Hnyz) as HPd.
      split; [exact HuncD | split].
      + eapply unchanged_on_loadv; [exact HuncD | intros; exact HneHD | exact HlH0].
      + eexists _. split; [cbn [Mem.storev Mem.loadv] in *; rewrite (Mem.load_store_same _ _ _ _ _ _ HstD); reflexivity |].
        right. exists (Vptr bs os). exact (conj Hon_d HPd). }
  match type of HresD with
  | (_ /\ _ /\ ?tD = E0) \/ _ =>
      assert (HtD_E0 : tD = E0) by (destruct HresD as [(_ & _ & ->) | (_ & -> & _)]; reflexivity);
      subst tD
  end.
  clear HresD.
  destruct Hm1_props as (Hunc01 & HlH1 & h_dyn & HlD1 & Hhdyn_ok).
  assert (Hunc01_m : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m_f0 m_f1)
    by (eapply Mem.unchanged_on_implies; [exact Hunc01 | intros b _ Hv _ Heq; subst; exact (HnvD Hv)]).
  assert (HuncM1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc) m m_f1)
    by (eapply Mem.unchanged_on_trans; [exact HuM0 | eapply Mem.unchanged_on_implies; [exact Hunc01_m | intros b _ [Hv _] _; exact Hv]]).
  assert (Hld_s1 : Mem.loadv Mint32 m_f1 (Vptr b_stat (Ptrofs.repr (part_slot_ofs cz cx 1))) = Some sn_stat)
    by (eapply unchanged_on_loadv; [exact Hunc01_m | intros; exact (Hgv _ _ Hsym_s) | exact Hld_s0]).
  destruct (list_valid_disjoint_unchanged _ b_pc m m_f1 sn_stat HuncM1
              (fun b _ Hv Hne => conj Hv Hne) Hval_s Hdisj_s) as (Hrev_s1 & Hsv_s1).
  (* 9. surfaceList = gStaticSurfacePartition[cellZ][cellX][1].next *)
  step_seq_pair; [| kill_non_normal_set].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (eval_partition_slot_load _ _ _ _ SC._gStaticSurfacePartition b_stat cz cx 1) in He;
      [ idtac | exact HC | rewrite !PTree.gso by id_neq; reflexivity | exact Hsym_s
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity
      | repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity
      | exact Hcz_rng | exact Hcx_rng | lia ];
      rewrite Hld_s1 in He; clean_some end end.
  (* 10. ceil = find_ceil_from_list(sn_stat, x, y, z, &height) *)
  step_seq_pair.
  2:{ step_seq_pair; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._ceil _) _ _ _ _ |- _ => inv Hs; contradiction end. }
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'4) _ _) _ _ _ Out_normal |- _ => inv Hc end.
        cbn [set_opttemp] in *.
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._ceil _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Hf : eval_expr _ _ _ _ (Evar SC._find_ceil_from_list _) _ |- _ =>
    inv Hf;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_ceil_from_list _) _ _ _ |- _ =>
      inv Hl; [rewrite !PTree.gso in * by id_neq; discriminate |] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; kill_access_mode end end.
  rewrite Hsym_fcl in *. clean_some.
  rewrite Hfd_fcl in *. clean_some.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; inv_eexpr; rewrite PTree.gss in *; clean_some;
    match goal with Hc1 : Cop.sem_cast _ (typeof (Etempvar SC._surfaceList _)) _ _ = Some _ |- _ =>
      cbn [typeof] in Hc1; apply cast_ptr_same in Hc1; subst end;
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
      match goal with Hc2 : Cop.sem_cast (Vint (Int.repr sx)) _ tint _ = Some _ |- _ =>
        cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc2; inv Hc2 end;
      match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs;
        match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs; inv_eexpr; repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by id_neq)); clean_some;
          match goal with Hc4 : Cop.sem_cast (Vint (Int.repr sz)) _ tint _ = Some _ |- _ =>
            cbn [typeof tshort tint Cop.sem_cast Cop.classify_cast cast_int_int] in Hc4; inv Hc4 end;
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs;
            match goal with Ha : eval_expr _ _ _ _ (Eaddrof (Evar SC._height tfloat) _) _ |- _ =>
              inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
              match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
                inv Hl; rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; try kill_some_none;
                match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end end end;
            match goal with Hc5 : Cop.sem_cast (Vptr _ Ptrofs.zero) _ (tptr tfloat) _ = Some _ |- _ =>
              cbn [typeof] in Hc5; apply cast_ptr_same in Hc5; subst end;
            match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end end end end end end.
  match goal with Hcall : eval_funcall _ _ ?m_in (Internal SC.f_find_ceil_from_list) (?sn_in :: _ :: _ :: _ :: _ :: nil) _ ?mS2 ?sS2 |- _ =>
    try rename m_in into m_f1; try rename sn_in into sn_stat;
    rename mS2 into m_f2; rename sS2 into s_stat0;
    pose proof (op_find_ceil_from_list_cell_inv (fun _ s => on_list m sn_stat s)
                  _ _ _ _ _ _ _ _ _ _ _ HC Hrev_s1 Hcall) as HresS end.
  assert (Hm2_props :
    Mem.unchanged_on (fun b _ => b <> bH) m_f1 m_f2 /\
    Mem.loadv Mfloat32 m_f2 (Vptr bD Ptrofs.zero) = Some (Vsingle h_dyn) /\
    exists h_stat0,
      Mem.loadv Mfloat32 m_f2 (Vptr bH Ptrofs.zero) = Some (Vsingle h_stat0) /\
      (h_stat0 = f32_z 20000 \/ exists s, on_list m sn_stat s /\ P_stat m s h_stat0)).
  { destruct HresS as [(-> & -> & ->) | (Hon_s & _ & HuncS & HhitS)].
    - split; [apply Mem.unchanged_on_refl | split; [exact HlD1 |]].
      exists (f32_z 20000). split; [exact HlH1 | left; reflexivity].
    - destruct HhitS as (bs & os & X & Z & nx & ny & nz & oo & hs &
        -> & _ & HX & HZ & Hnx1 & Hny1 & Hnz1 & Hoo1 & Hnyz & -> & _ & HstH).
      injection HX as <-. injection HZ as <-.
      destruct (Hsv_s1 _ bs os Hon_s eq_refl) as [Hvb_bs Hne_bspc].
      assert (Hnx : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hnx1]).
      assert (Hny : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hny1]).
      assert (Hnz : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hnz1]).
      assert (Hoo : Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo))
        by (eapply unchanged_on_loadv_rev; [exact HuncM1 | exact Hvb_bs | intros; exact (conj Hvb_bs Hne_bspc) | exact Hoo1]).
      pose proof (HP_s _ bs os nx ny nz oo Hon_s eq_refl Hnx Hny Hnz Hoo Hnyz) as HPs.
      split; [exact HuncS | split].
      + eapply unchanged_on_loadv; [exact HuncS | intros; congruence | exact HlD1].
      + eexists _. split; [cbn [Mem.storev Mem.loadv] in *; rewrite (Mem.load_store_same _ _ _ _ _ _ HstH); reflexivity |].
        right. exists (Vptr bs os). exact (conj Hon_s HPs). }
  match type of HresS with
  | (_ /\ _ /\ ?tS = E0) \/ _ =>
      assert (HtS_E0 : tS = E0) by (destruct HresS as [(_ & _ & ->) | (_ & -> & _)]; reflexivity);
      subst tS
  end.
  clear HresS.
  destruct Hm2_props as (Hunc12 & HlD2 & h_stat0 & HlH2 & Hhs0_ok).
  assert (Hunc12_m : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m_f1 m_f2)
    by (eapply Mem.unchanged_on_implies; [exact Hunc12 | intros b _ Hv _ Heq; subst; exact (HnvH Hv)]).
  (* 11. Merge: if (dynamicHeight < height) { ceil = dynamicCeil; height = dynamicHeight; } *)
  step_seq_pair.
  2:{ match goal with Hmrg : exec_stmt _ _ _ ?le_m _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
        destruct (exec_height_merge _ bH bD le_m _ Olt SC._t'7 SC._t'8 SC._t'9 SC._ceil SC._dynamicCeil
                    h_stat0 h_dyn s_stat0 s_dyn _ _ _ _ HneHD
                    ltac:(id_neq) ltac:(id_neq) ltac:(id_neq)
                    ltac:(id_neq) ltac:(id_neq)
                    ltac:(rewrite PTree.gss; reflexivity)
                    ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                    HlH2 HlD2 Hmrg)
          as (_ & Ho & _); contradiction end. }
  match goal with Hmrg : exec_stmt _ _ _ ?le_m _ (Ssequence (Sset SC._t'7 _) _) _ _ _ Out_normal |- _ =>
    destruct (exec_height_merge _ bH bD le_m _ Olt SC._t'7 SC._t'8 SC._t'9 SC._ceil SC._dynamicCeil
                h_stat0 h_dyn s_stat0 s_dyn _ _ _ _ HneHD
                ltac:(id_neq) ltac:(id_neq) ltac:(id_neq)
                ltac:(id_neq) ltac:(id_neq)
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity)
                HlH2 HlD2 Hmrg)
      as (-> & _ & Hunc23 & Hmrg_res & Hkeep_mrg); clear Hmrg end.
  assert (Hpc3 : _ ! SC._pceil = Some (Vptr b_pc o_pc))
    by (rewrite Hkeep_mrg by id_neq; repeat (rewrite PTree.gss || (rewrite PTree.gso by id_neq)); reflexivity).
  match type of Hunc23 with Mem.unchanged_on _ _ ?m_mrg =>
  assert (Hmrg_h : exists h_fin,
    Mem.loadv Mfloat32 m_mrg (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin) /\
    (h_fin = f32_z 20000 \/
     (exists s, on_list m sn_stat s /\ P_stat m s h_fin) \/
     (exists s, on_list m sn_dyn s /\ P_dyn m s h_fin)));
  [ destruct Hmrg_res as [[HlH3 _] | [HlH3 _]];
    [ exists h_stat0; split; [exact HlH3 | destruct Hhs0_ok as [H1_ | H2_]; [left; exact H1_ | right; left; exact H2_]]
    | exists h_dyn; split; [exact HlH3 | destruct Hhdyn_ok as [H1_ | H2_]; [left; exact H1_ | right; right; exact H2_]] ]
  | ] end.
  destruct Hmrg_h as (h_fin & HlH3 & Hhfin_ok).
  (* 12. *pceil = ceil *)
  step_seq_pair; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end].
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl; inv_eexpr end.
  rewrite Hpc3 in *.
  match goal with Heq : Some (Vptr b_pc o_pc) = Some (Vptr ?l ?o) |- _ => injection Heq as <- <- end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; kill_access_mode;
    match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end;
    match goal with Hs : Mem.storev Mint32 ?m_pre (Vptr b_pc o_pc) _ = Some ?m_post |- _ =>
      assert (Hunc34 : Mem.unchanged_on (fun b _ => b <> b_pc) m_pre m_post)
        by (cbn [Mem.storev] in Hs;
            eapply Mem.store_unchanged_on; [exact Hs | intros i _ Hne; exact (Hne eq_refl)]) end end.
  assert (HlH4 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin))
    by (eapply unchanged_on_loadv; [exact Hunc34 | intros; exact HneHpc | exact HlH3]).
  (* 13. gNumCalls.ceil++ *)
  step_seq_pair.
  2:{ match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ =>
        eapply exec_gNumCalls_inc in Hnc;
        [ destruct Hnc as (_ & Ho & _); contradiction
        | rewrite !PTree.gso by id_neq; reflexivity ] end. }
  match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ Out_normal |- _ =>
    eapply exec_gNumCalls_inc in Hnc;
    [ destruct Hnc as (-> & _ & b_nc & Hsym_nc & Hunc45)
    | rewrite !PTree.gso by id_neq; reflexivity ] end.
  assert (Hne_nc_H : b_nc <> bH) by (intro Heq; subst; exact (HnvH (Hgv _ _ Hsym_nc))).
  assert (HlH5 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle h_fin))
    by (eapply unchanged_on_loadv; [exact Hunc45 | intros; congruence | exact HlH4]).
  (* 14. return height + free_list *)
  step_seq_set_id SC._t'5.
  match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *;
               match goal with Heq : Some (bH, _) = Some (?l, _) |- _ => injection Heq as <- end
              | rewrite PTree.gso in * by id_neq; rewrite PTree.gss in *; discriminate ] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; kill_access_mode;
      match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end end end.
  rewrite HlH5 in *. clean_some.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
  rewrite PTree.gss in *. clean_some.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_ceil] in Horv;
    destruct Horv as [_ Hc_ret]; cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc_ret; inv Hc_ret end.
  split; [reflexivity | split; [exists h_fin; split; [reflexivity | exact Hhfin_ok] |]].
  set (Q := fun (b : block) (_ : Z) => Mem.valid_block m b /\ b <> b_pc /\
    (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)).
  assert (Hu_mB : Mem.unchanged_on Q m mB)
    by (eapply Mem.unchanged_on_implies; [exact HuAB | intros b _ [Hv _] _; exact Hv]).
  match type of Hunc45 with Mem.unchanged_on _ _ ?m_fin =>
  assert (Hu_B5 : Mem.unchanged_on Q mB m_fin);
  [ eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact HuB0 | intros b _ [Hv [Hne _]] _; exact (conj Hv Hne)] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc01_m | intros b _ [Hv _] _; exact Hv] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc12_m | intros b _ [Hv _] _; exact Hv] |];
    eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc23 | intros b _ [Hv _] _ Heq; subst; exact (HnvH Hv)] |];
    eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc34 | intros b _ [_ [Hne _]] _; exact Hne] |];
    eapply Mem.unchanged_on_implies; [exact Hunc45 |
      intros b _ [_ [_ Hall]] _ Heq; subst; exact (Hall _ Hsym_nc eq_refl)]
  | ] end.
  match goal with Hfl_m : Mem.free_list ?mm _ = Some m' |- _ =>
    first [ change (Mem.free_list mm [(bD, 0, 4); (bH, 0, 4)] = Some m') in Hfl_m
          | change (Mem.free_list mm [(bH, 0, 4); (bD, 0, 4)] = Some m') in Hfl_m ];
    match type of Hfl_m with Mem.free_list mm [(?b1, 0, 4); (?b2, 0, 4)] = Some m' =>
      eapply (free_two_fresh_unchanged_gen Q _ _ _ _ b1 b2);
      [ intros b _ [Hv _]; exact Hv | assumption | assumption | exact Hu_mB | exact Hu_B5 | exact Hfl_m ] end end.
Qed.

(** Representation predicate linking a tunnel airlock ceiling list (`min_y < -1500`)
    to `jrb_all_1219_tris` with exact plane height matching `tri_plane_y_R` / `tri_max_y`. *)
Definition cell_tunnel_ceil_plane_sound
    (cx cz : Z) (m : mem) (sn : val) (sx sz : Z) : Prop :=
  forall s, on_list m sn s ->
    exists t,
      In t jrb_all_1219_tris /\
      tri_ny_sign_ceil t = true /\
      tri_in_cell cx cz t = true /\
      tri_min_y t < -1500 /\
      surf_from_tri m s t /\
      (forall bs os nx ny nz oo,
         s = Vptr bs os ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
         Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
         Float32.cmp Ceq ny Float32.zero = false ->
         let h := surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo in
         is_finite 24 128 h = true /\
         (In t tunnel_mouth_ceils ->
            (IZR (tri_min_x t) <= IZR sx <= IZR (tri_max_x t))%R /\
            (B2R 24 128 h <= tri_plane_y_R t (IZR sx) (IZR sz))%R) /\
         (In t tunnel_lower_ceils ->
            (B2R 24 128 h <= IZR (tri_max_y t))%R)).

(** **DIRECT INSTANTIATION 4 (Tunnel Airlock `4638 <= sx <= 5662, -700 <= sz <= -669`)**:
    Automatically maps `(sx, sz)` to `(12, 7)` or `(13, 7)` via
    `tunnel_airlock_maps_to_cells_12_7_and_13_7`, uses empty dynamic list
    (certified by `dynamic_platforms_disjoint_from_cave_and_tunnel`), and proves
    FULL `eval_funcall` of `SC.f_find_ceil` returns either `20000.0f` (miss)
    or a finite ceiling height `h` forcing `B2R h - 160 < -3712 < -3116`! *)
Theorem op_find_ceil_tunnel_airlock_sealed :
  forall lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres,
    jrb_linked_core lp ->
    globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pc ->
    f32_to_s16_Z xPos = Some sx ->
    f32_to_s16_Z zPos = Some sz ->
    4638 <= sx <= 5662 ->
    -700 <= sz <= -669 ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pc <> b_dyn -> b_pc <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_stat ->
    list_valid_in m sn_stat -> list_disjoint_from b_pc m sn_stat ->
    cell_tunnel_ceil_plane_sound (point_cell_index sx) (point_cell_index sz) m sn_stat sx sz ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
    tr = E0 /\
    (exists h, vres = Vsingle h /\
      (h = f32_z 20000 \/
       (is_finite 24 128 h = true /\
        (B2R 24 128 h - 160 < -3712)%R /\ (-3712 < -3116)%R))).
Proof.
  intros lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hrx_t Hrz_t Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  destruct (tunnel_airlock_maps_to_cells_12_7_and_13_7 sx sz Hrx_t Hrz_t) as [Hcx123 Hcz7].
  assert (Hcell : is_tunnel_airlock_cell (point_cell_index sx) (point_cell_index sz) = true).
  { unfold is_tunnel_airlock_cell. rewrite Hcz7. destruct Hcx123 as [-> | ->]; reflexivity. }
  set (P_seal := fun (_ : mem) (_ : val) (h : float32) =>
    is_finite 24 128 h = true /\ (B2R 24 128 h - 160 < -3712)%R /\ (-3712 < -3116)%R).
  assert (HP_s : forall s bs os nx ny nz oo,
    on_list m sn_stat s -> s = Vptr bs os ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) ->
    Float32.cmp Ceq ny Float32.zero = false ->
    P_seal m s (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo)).
  { intros s bs os nx ny nz oo Hon Heq Hnx Hny Hnz Hoo Hny0.
    destruct (Hsound s Hon) as (t & Hin & Hcl & Htic & Hsub & _ & Hpl).
    destruct (Hpl _ _ _ _ _ _ Heq Hnx Hny Hnz Hoo Hny0) as (Hfin & Hm_pl & Hl_pl).
    pose proof (tunnel_airlock_subroof_ceils_classified _ _ t Hcell Hin Hcl Htic Hsub) as Hta.
    destruct (tunnel_airlock_ceils_seal_submerged t Hta) as [[Hm Hmb] | [Hl (Hmax & _ & _)]].
    - destruct (Hm_pl Hm) as [Hxb Hle].
      assert (HzR : (-700 <= IZR sz <= -669)%R).
      { split; [change (-700)%R with (IZR (-700)); apply IZR_le; lia
               | change (-669)%R with (IZR (-669)); apply IZR_le; lia]. }
      pose proof (Hmb (IZR sx) (IZR sz) Hxb HzR) as Hlt.
      unfold P_seal. split; [exact Hfin | lra].
    - pose proof (Hl_pl Hl) as Hle.
      assert (HmaxR : (IZR (tri_max_y t) - 160 <= -4050)%R).
      { assert (H1 : (IZR (tri_max_y t - 160) <= IZR (-4050))%R) by (apply IZR_le; exact Hmax).
        rewrite minus_IZR in H1. exact H1. }
      unfold P_seal. split; [exact Hfin | lra]. }
  destruct (op_find_ceil_inbounds_general lp P_seal (fun _ _ _ => False)
              m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat Vnullptr sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz ltac:(lia) ltac:(lia) Hsym_d Hsym_s Hne_d Hne_s Hld_d Hld_s
              (lvi_nil _) (ldf_nil _ _) Hval_s Hdisj_s
              (fun s _ _ _ _ _ _ Hon => False_ind _ (not_on_list_null _ _ Hon))
              HP_s Hfun) as (Htr & (h & Hv & Hcases) & _).
  split; [exact Htr | exists h; split; [exact Hv |]].
  destruct Hcases as [-> | [(s_ & _ & Hps) | (s_ & _ & [])]].
  - left; reflexivity.
  - right; exact Hps.
Qed.

(* ======================================================================= *)
(* 4. Master Export Certificate (`OpFindFloorCeilFullCertificate`)         *)
(* ======================================================================= *)

Record OpFindFloorCeilFullCertificate : Prop := mkOpFindFloorCeilFullCert {
  offc_star3_chest_floor :
    forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
      jrb_linked_core lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
      f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
      Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
      b_pf <> b_dyn -> b_pf <> b_stat ->
      Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
      Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
      list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
      cell_floor_plane_sound jrb_all_1219_tris (point_cell_index sx) (point_cell_index sz)
        m sn_stat (Int.repr sx) (Int.repr sz) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
        [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
      tr = E0 /\ (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2812)) = true);
  offc_cave_static_floor :
    forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
      jrb_linked_core lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
      f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
      Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
      b_pf <> b_dyn -> b_pf <> b_stat ->
      Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
      Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
      list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
      cell_floor_plane_sound jrb_area1_tris (point_cell_index sx) (point_cell_index sz)
        m sn_stat (Int.repr sx) (Int.repr sz) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
        [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
      tr = E0 /\ (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2761)) = true);
  offc_cave_all1219_floor :
    forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
      jrb_linked_core lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
      f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
      Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
      b_pf <> b_dyn -> b_pf <> b_stat ->
      Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some Vnullptr ->
      Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_stat ->
      list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat ->
      cell_floor_plane_sound jrb_all_1219_tris (point_cell_index sx) (point_cell_index sz)
        m sn_stat (Int.repr sx) (Int.repr sz) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
        [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
      tr = E0 /\ (exists h, vres = Vsingle h /\ Float32.cmp Cle h (f32_z (-2527)) = true);
  offc_tunnel_airlock_ceil :
    forall lp m xPos yPos zPos b_pc o_pc sx sz b_dyn b_stat sn_stat tr m' vres,
      jrb_linked_core lp -> globals_valid (globalenv lp) m -> Mem.valid_block m b_pc ->
      f32_to_s16_Z xPos = Some sx -> f32_to_s16_Z zPos = Some sz ->
      4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
      Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
      b_pc <> b_dyn -> b_pc <> b_stat ->
      Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some Vnullptr ->
      Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_stat ->
      list_valid_in m sn_stat -> list_disjoint_from b_pc m sn_stat ->
      cell_tunnel_ceil_plane_sound (point_cell_index sx) (point_cell_index sz) m sn_stat sx sz ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil)
        [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pc o_pc] tr m' vres ->
      tr = E0 /\
      (exists h, vres = Vsingle h /\
        (h = f32_z 20000 \/
         (is_finite 24 128 h = true /\
          (B2R 24 128 h - 160 < -3712)%R /\ (-3712 < -3116)%R)))
}.

Theorem op_find_floor_ceil_full_certified : OpFindFloorCeilFullCertificate.
Proof.
  constructor.
  - exact op_find_floor_star3_chest_le_neg2812.
  - exact op_find_floor_cave_static_le_neg2761.
  - exact op_find_floor_cave_all1219_le_neg2527.
  - exact op_find_ceil_tunnel_airlock_sealed.
Qed.
