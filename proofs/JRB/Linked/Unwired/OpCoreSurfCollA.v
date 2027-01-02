(* OpCoreSurfCollA.v -- 70-TU `surface_collision.c` Part A: 70-TU link/cenv/resolves,
   `find_water_level`, `+78u` Flocq gate, & `find_floor` intangible/miss helper. <=250L. *)
From Coq Require Import Bool ZArith Reals List Lia Lra Psatz. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Ulp Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision mario_actions_submerged.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBDynamicMesh OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull OpWallCollisionPushout OpMarioStep OpPerformStepLoops.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog mario_actions_submerged.prog prog_comp_env jrb_linked_full_70.
Module SC := surface_collision. Module MS := mario_step. Module M := mario. Module MAS := mario_actions_submerged.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
(* 1. 70-TU Linkorder, Composite-Env & Function Resolution Bundle *)
Lemma jrb_full70_LO_core_tu : forall lp q, jrb_linked_full_70 lp -> In q jrb_core_tus -> linkorder q lp.
Proof. intros lp q H70 Hq; destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69); exact (linkorder_trans _ _ _ (jrb_full_LO_core_member lp69 q H69 Hq) Hlo69). Qed.
Lemma jrb_full70_LO_sc : forall lp, jrb_linked_full_70 lp -> linkorder SC.prog lp.
Proof. intros lp H; eapply jrb_full70_LO_core_tu; [exact H | unfold jrb_core_tus, jrb_core_rest; cbn [In]; do 11 right; left; reflexivity]. Qed.
Lemma jrb_full70_LO_mario : forall lp, jrb_linked_full_70 lp -> linkorder M.prog lp.
Proof. intros lp H; eapply jrb_full70_LO_core_tu; [exact H | unfold jrb_core_tus; left; reflexivity]. Qed.
Lemma jrb_full70_LO_mario_step : forall lp, jrb_linked_full_70 lp -> linkorder MS.prog lp.
Proof. intros lp H; eapply jrb_full70_LO_core_tu; [exact H | unfold jrb_core_tus, jrb_core_rest; cbn [In]; do 10 right; left; reflexivity]. Qed.
Lemma jrb_full70_LO_math_util : forall lp, jrb_linked_full_70 lp -> linkorder math_util.prog lp.
Proof. intros lp H; eapply jrb_full70_LO_core_tu; [exact H | unfold jrb_core_tus, jrb_core_rest; cbn [In]; do 28 right; left; reflexivity]. Qed.
Lemma jrb_full70_LO_submerged : forall lp, jrb_linked_full_70 lp -> linkorder MAS.prog lp.
Proof. intros lp H; eapply jrb_full70_LO_core_tu; [exact H | unfold jrb_core_tus, jrb_core_rest; cbn [In]; do 4 right; left; reflexivity]. Qed.
Lemma jrb_full70_cenv_has_sc : forall lp, jrb_linked_full_70 lp -> cenv_has_sc (globalenv lp).
Proof. intros lp H70 id co H; exact (linkorder_genv_cenv_extends lp SC.prog id co (jrb_full70_LO_sc lp H70) H). Qed.
Lemma jrb_full70_cenv_has_struct_ms : forall lp id mems,
  jrb_linked_full_70 lp -> cenv_has_struct (globalenv MS.prog) id mems ->
  complete_members ms_ce mems = true -> cenv_has_struct (globalenv lp) id mems.
Proof.
  intros lp id mems H70 [co [Hco [Hmem _]]] Hcomp; rewrite genv_cenv_mario_step, ms_ce_eq in Hco; rewrite ms_ce_eq in Hcomp; pose proof (jrb_full70_LO_mario_step lp H70) as Hlo.
  exists co; split; [exact (linkorder_genv_cenv_extends lp MS.prog id co Hlo Hco) | split; [exact Hmem | intros fld d Hfo; rewrite ms_ce_eq in Hfo; rewrite (linkorder_field_offset_agree_ge lp MS.prog fld mems Hlo Hcomp); exact Hfo]].
Qed.
Lemma jrb_full70_cenv_has_mario_step : forall lp, jrb_linked_full_70 lp -> cenv_has_mario_step (globalenv lp).
Proof. intros lp H70; destruct cenv_has_mario_step_self as (S1&S2&S3&S4&S5&S6&S7); destruct ms_structs_complete as (C1&C2&C3&C4&C5&C6&C7); repeat split; eapply jrb_full70_cenv_has_struct_ms; eassumption. Qed.

Lemma jrb_full70_resolves_sc_fns : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp SC._find_floor (Internal SC.f_find_floor) /\
  resolves_lp lp SC._find_floor_from_list (Internal SC.f_find_floor_from_list) /\
  resolves_lp lp SC._find_ceil (Internal SC.f_find_ceil) /\
  resolves_lp lp SC._find_ceil_from_list (Internal SC.f_find_ceil_from_list) /\
  resolves_lp lp SC._find_wall_collisions (Internal SC.f_find_wall_collisions) /\
  resolves_lp lp SC._find_wall_collisions_from_list (Internal SC.f_find_wall_collisions_from_list) /\
  resolves_lp lp SC._find_water_level (Internal SC.f_find_water_level).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_sc lp H70) as Hlo;
    repeat match goal with |- _ /\ _ => split end;
    [ eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_floor))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_floor_from_list))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_ceil))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_ceil_from_list))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_wall_collisions))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_wall_collisions_from_list))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal SC.f_find_water_level))))] ].
Qed.

Lemma jrb_full70_resolves_mario_coll_fns : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp M._resolve_and_return_wall_collisions (Internal M.f_resolve_and_return_wall_collisions) /\
  resolves_lp lp M._vec3f_find_ceil (Internal M.f_vec3f_find_ceil).
Proof.
  intros lp H70; pose proof (jrb_full70_LO_mario lp H70) as Hlo; split;
    [ eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal M.f_resolve_and_return_wall_collisions))))]
    | eapply linkorder_resolves_funct; [exact Hlo | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal M.f_vec3f_find_ceil))))] ].
Qed.

(* 2. 70-TU `find_water_level`: Exact JRB Water Boxes (1024 / -3016 / -11000) *)
Theorem op_core70_find_water_level : forall lp m x z t m' vres,
  jrb_linked_full_70 lp -> jrb_env_regions_in_mem (globalenv lp) m ->
  eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_water_level) [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (jrb_water_level_f32 x z) /\
  (jrb_in_box0_f32 x z = true -> vres = Vsingle (f32_z 1024)) /\
  (jrb_in_box0_f32 x z = false -> jrb_in_box1_f32 x z = true -> vres = Vsingle (f32_z (-3016))) /\
  (jrb_in_box0_f32 x z = false -> jrb_in_box1_f32 x z = false -> vres = Vsingle (f32_z (-11000))).
Proof.
  intros lp m x z t m' vres _ Henv Hfc; destruct (op_find_water_level_jrb_exact (globalenv lp) m x z t m' vres Henv Hfc) as (Hm & Ht & Hv).
  unfold jrb_water_level_f32 in Hv; repeat split; try assumption; intros; subst vres; repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity.
Qed.
(* 3. Exact Flocq Soundness of `find_floor_from_list`'s `+78u` Gate *)

Local Transparent Float32.neg Float32.add Float32.sub Float32.cmp Float32.compare.
Lemma floor_height_ok_excludes_high : forall sy h,
  -32768 <= sy <= 32767 -> f32_fin h -> (-15000 <= f32_R h <= 15000)%R ->
  floor_height_ok_f32 (Vint (Int.repr sy)) h -> (f32_R h <= IZR sy + 78 + 1 / 64)%R.
Proof.
  intros sy h Hsy Hfh Hhr (yi & Eyi & Hcmp); inv Eyi.
  pose proof (f32_z_exact sy ltac:(lia)) as [Hry Hfy]; unfold f32_z in Hry, Hfy.
  assert (Hf78 : f32_fin (Float32.neg c78_f32) /\ f32_R (Float32.neg c78_f32) = (-78)%R)
    by (split; [vm_compute; reflexivity | unfold Float32.neg, c78_f32; rewrite Binary.B2R_Bopp; change (Float32.of_bits (Int.repr 1117519872)) with (IEEE754.Bits.b32_of_bits 1117519872); compute; lra]).
  destruct Hf78 as [Hf78 Hr78].
  pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE h (Float32.neg c78_f32) Hfh Hf78) as Hbp.
  set (a := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R h + f32_R (Float32.neg c78_f32))%R) in Hbp.
  pose proof (f32_round_err_le_half_ulp (f32_R h + f32_R (Float32.neg c78_f32))%R) as Ea.
  change (FLT.FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Ea; change Round_NE.ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Ea; fold a in Ea.
  rewrite Hr78 in Ea; assert (Hab : (Rabs (a - (f32_R h + -78)) <= 1 / 512)%R)
    by (apply Ea with (M := 16384%R); [lra | apply Rabs_le; lra | change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite f32_ulp_16384; lra]).
  assert (Hb128 : (1000000 < bpow radix2 128)%R)
    by (eapply Rlt_le_trans with (bpow radix2 20); [compute; lra | apply bpow_le; lia]).
  assert (Hlt_a : Rlt_bool (Rabs a) (bpow radix2 128) = true)
    by (apply Rlt_bool_true; apply Rabs_le_inv in Hab; unfold Rabs; destruct (Rcase_abs a); lra).
  rewrite Hlt_a in Hbp; destruct Hbp as (HaR & Hfa & _).
  set (w := Float32.add h (Float32.neg c78_f32)) in *;
  assert (HwR : f32_R w = a) by exact HaR; assert (Hfw : f32_fin w) by exact Hfa.
  pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.of_int (Int.repr sy)) w Hfy Hfw) as Hbm.
  set (d := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.of_int (Int.repr sy)) - f32_R w)%R) in Hbm.
  pose proof (f32_round_err_le_half_ulp (f32_R (Float32.of_int (Int.repr sy)) - f32_R w)%R) as Ed.
  change (FLT.FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Ed; fold d in Ed.
  assert (HsyR : (-32768 <= IZR sy <= 32767)%R) by (split; [change (-32768)%R with (IZR (-32768)); apply IZR_le; lia | change 32767%R with (IZR 32767); apply IZR_le; lia]).
  apply Rabs_le_inv in Hab; assert (Hdb : (Rabs (d - (IZR sy - a)) <= 1 / 128)%R).
  { rewrite Hry, HwR in Ed; apply Ed with (M := 65536%R); [lra | apply Rabs_le; lra |].
    rewrite Ulp.ulp_neq_0 by lra; unfold Generic_fmt.cexp, SpecFloat.fexp, FLT.FLT_exp.
    replace (Raux.mag radix2 65536 : Z) with 17 by (symmetry; apply Raux.mag_unique; rewrite Rabs_pos_eq by lra; split; compute; lra); compute; lra. }
  assert (Hlt_d : Rlt_bool (Rabs d) (bpow radix2 128) = true)
    by (apply Rlt_bool_true; apply Rabs_le_inv in Hdb; unfold Rabs; destruct (Rcase_abs d); lra).
  rewrite Hlt_d in Hbm; destruct Hbm as (HdR & Hfd & _).
  assert (HsubR : f32_R (Float32.sub (Float32.of_int (Int.repr sy)) w) = d) by exact HdR;
  assert (Hsubf : f32_fin (Float32.sub (Float32.of_int (Int.repr sy)) w)) by exact Hfd.
  assert (Hge0 : (0 <= d)%R).
  { destruct (Rle_lt_dec 0 d); [exact r | exfalso].
    assert (Htrue : Float32.cmp Clt (Float32.sub (Float32.of_int (Int.repr sy)) w) Float32.zero = true).
    { unfold Float32.cmp, Float32.compare, cmp_of_comparison; rewrite Binary.Bcompare_correct by (assumption || reflexivity); rewrite HsubR; cbn [f32_R]; rewrite Rcompare_Lt by exact r; reflexivity. }
    congruence. }
  apply Rabs_le_inv in Hdb; lra.
Qed.
Local Opaque Float32.neg Float32.add Float32.sub Float32.cmp Float32.compare.

Corollary floor_height_ok_excludes_neg2812 : forall sy h,
  -32768 <= sy <= -2891 -> f32_fin h -> (-2812 <= f32_R h <= 15000)%R -> ~ floor_height_ok_f32 (Vint (Int.repr sy)) h.
Proof. intros sy h Hsy Hfh Hhr Hok; pose proof (floor_height_ok_excludes_high sy h ltac:(lia) Hfh ltac:(lra) Hok) as Hle; assert (HsyR : (IZR sy <= -2891)%R) by (change (-2891)%R with (IZR (-2891)); apply IZR_le; lia); lra. Qed.
(* 4. `find_floor` Intangible-Skip & Miss-Counter Helper (No `type == 18`) *)
Definition no_intangible_on_list (m : mem) (sn : val) : Prop :=
  forall bs os ty, on_list m sn (Vptr bs os) -> Mem.loadv Mint16signed m (Vptr bs os) = Some (Vint ty) -> Int.eq ty (Int.repr 18) = false.
Lemma jrb_area1_no_intangible : forall t, In t jrb_area1_tris -> t_type t <> 18.
Proof. assert (Hchk : forallb (fun t => negb (t_type t =? 18)) jrb_area1_tris = true) by (vm_compute; reflexivity); intros t Hin Heq; pose proof (proj1 (forallb_forall _ _) Hchk t Hin) as H; cbn in H; rewrite Heq in H; discriminate. Qed.

Local Ltac sc_inv_e :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  end.
Local Ltac sc_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Definition s_floor_intang : statement :=
  Ssequence (Sset SC._t'13 (Evar SC._gFindFloorIncludeSurfaceIntangible tshort))
    (Sifthenelse (Eunop Onotbool (Etempvar SC._t'13 tshort) tint)
      (Ssequence
        (Sifthenelse (Ebinop One (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          (Ssequence (Sset SC._t'15 (Efield (Ederef (Etempvar SC._floor (tptr surf_ty)) surf_ty) SC._type tshort))
            (Sset SC._t'6 (Ecast (Ebinop Oeq (Etempvar SC._t'15 tshort) (Econst_int (Int.repr 18) tint) tint) tbool)))
          (Sset SC._t'6 (Econst_int (Int.repr 0) tint)))
        (Sifthenelse (Etempvar SC._t'6 tint)
          (Ssequence (Ssequence (Sset SC._t'14 (Evar SC._height tfloat))
            (Scall (Some SC._t'5) (Evar SC._find_floor_from_list (Tfunction (tptr sn_ty :: tint :: tint :: tint :: tptr tfloat :: nil) (tptr surf_ty) cc_default))
              (Etempvar SC._surfaceList (tptr sn_ty) :: Etempvar SC._x tshort :: Ecast (Ebinop Osub (Etempvar SC._t'14 tfloat) (Econst_single (Float32.of_bits (Int.repr 1128792064)) tfloat) tfloat) tint :: Etempvar SC._z tshort :: Eaddrof (Evar SC._height tfloat) (tptr tfloat) :: nil)))
            (Sset SC._floor (Etempvar SC._t'5 (tptr surf_ty)))) Sskip))
      (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible tshort) (Econst_int (Int.repr 0) tint))).

Definition s_floor_miss : statement :=
  Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr surf_ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Ssequence (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
      (Sassign (Evar SC._gNumFindFloorMisses tint) (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint))) Sskip.

Lemma exec_floor_intangible_and_miss_70 :
  forall ge m b_pf bH bD sn_stat leX mX s_st tX leY mY outX,
    cenv_has_sc ge -> globals_valid ge m -> ~ Mem.valid_block m bH -> ~ Mem.valid_block m bD ->
    list_valid_in m sn_stat -> list_disjoint_from b_pf m sn_stat -> no_intangible_on_list m sn_stat ->
    leX ! SC._floor = Some s_st -> (s_st = Vnullptr \/ on_list m sn_stat s_st) ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf) m mX ->
    exec_stmt function_entry2 ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env)) leX mX
      (Ssequence s_floor_intang s_floor_miss) tX leY mY outX ->
    tX = E0 /\ outX = Out_normal /\
    (forall v, v <> SC._t'12 -> v <> SC._t'13 -> v <> SC._t'15 -> v <> SC._t'6 -> leY ! v = leX ! v) /\
    Mem.unchanged_on (fun b _ => b = bH \/ b = bD \/ (Mem.valid_block m b /\
      forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) mX mY.
Proof.
  intros ge m b_pf bH bD sn_stat leX mX s_st tX leY mY outX HC Hgv HnvH HnvD Hvs Hds Hnoint HflX HstX HuX Hex.
  destruct (list_valid_disjoint_unchanged _ b_pf m mX sn_stat HuX (fun _ _ Hv Hn => conj Hv Hn) Hvs Hds) as (_ & Hsv).
  assert (Hstep1 : forall t1 le1 m1 out1,
    exec_stmt function_entry2 ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env)) leX mX s_floor_intang t1 le1 m1 out1 ->
    t1 = E0 /\ out1 = Out_normal /\
    (forall v, v <> SC._t'13 -> v <> SC._t'15 -> v <> SC._t'6 -> le1 ! v = leX ! v) /\
    Mem.unchanged_on (fun b _ => b = bH \/ b = bD \/ (Mem.valid_block m b /\
      forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) mX m1).
  { intros t1 le1 m1 out1 H1; unfold s_floor_intang in H1; inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'13 _) _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end.
    match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hb end.
    - lazymatch goal with Hi1 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ Out_normal,
                          Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'6 tint) _ Sskip) _ _ _ _ |- _ =>
        inv Hi1; sc_inv_e; rewrite PTree.gso in * by sc_id_neq; rewrite HflX in *;
        lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b1 then _ else _) _ _ _ Out_normal |- _ => destruct b1 end end.
      + destruct HstX as [-> | HonX].
        * unfold Vnullptr in *; lazymatch goal with Hs : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ => cbn in Hs; inv Hs end;
          lazymatch goal with Hc : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _, Hbv : Cop.bool_val _ _ _ = Some true |- _ => cbn in Hc; inv Hc; cbn in Hbv; inv Hbv end.
        * lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'15 _) _) _ _ _ Out_normal |- _ =>
            inv Hbr; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
          lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sset SC._t'15 _) _ _ _ Out_normal, Hs2 : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal |- _ =>
            inv Hs1; inv Hs2; sc_inv_e end.
          lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef _ _) SC._type tshort) _ |- _ =>
            inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| discriminate] end;
            lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; sc_inv_e end end end.
          rewrite PTree.gso in * by sc_id_neq; rewrite HflX in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end; destruct (Hsv _ _ _ HonX eq_refl) as [Hvbs Hnepf].
          lazymatch goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof surf_ty] in Ht; inv Ht end.
          lazymatch goal with Hco : (genv_cenv _) ! SC._Surface = Some ?co, Hfo : field_offset _ SC._type _ = OK (_, _) |- _ => rewrite (wcp_fo_surf_type _ HC co Hco) in Hfo; inv Hfo end.
          lazymatch goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => inv Hd; cbn [typeof surf_ty access_mode] in *; try discriminate end.
          lazymatch goal with Hd : deref_loc _ _ _ (Ptrofs.add _ (Ptrofs.repr 0)) Full _ |- _ => inv Hd; cbn [typeof tshort access_mode] in *; try discriminate; try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end); try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end) end.
          change (Ptrofs.repr 0) with Ptrofs.zero in *; rewrite Ptrofs.add_zero in *; rewrite PTree.gss in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end.
          lazymatch goal with Lty : Mem.loadv Mint16signed _ (Vptr ?bs ?os) = Some ?vt, Hbin : Cop.sem_binary_operation _ Oeq ?vt _ _ _ _ = Some _, Hsc : Cop.sem_cast _ _ tbool _ = Some _ |- _ =>
            destruct vt as [| ty | | | |]; cbn [typeof] in Hbin; try (cbn in Hbin; discriminate);
            change (Cop.sem_binary_operation ge Oeq (Vint ty) tshort (Vint (Int.repr 18)) tint _) with (Some (Val.of_bool (Int.eq ty (Int.repr 18)))) in Hbin;
            pose proof (Hnoint bs os ty HonX (unchanged_on_loadv_rev _ _ _ _ _ _ _ HuX Hvbs (fun _ _ => conj Hvbs Hnepf) Lty)) as Hneq18;
            rewrite Hneq18 in Hbin; inv Hbin; cbn in Hsc; rewrite ?Int.eq_true in Hsc; inv Hsc end.
          lazymatch goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'6 tint) _ Sskip) _ _ _ _ |- _ => inv Hi2; sc_inv_e; rewrite PTree.gss in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end; lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => cbn in Hbv; rewrite ?Int.eq_true in Hbv; inv Hbv end; lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
          split; [cbn [Eapp E0]; reflexivity | split; [reflexivity | split; [intros vid A B C; repeat (rewrite PTree.gso by congruence); reflexivity | apply Mem.unchanged_on_refl]]].
      + lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal, Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'6 tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hbr; sc_inv_e; inv Hi2; sc_inv_e; rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
          lazymatch goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => cbn in Hbv; rewrite ?Int.eq_true in Hbv; inv Hbv end;
          lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end;
        split; [cbn [Eapp E0]; reflexivity | split; [reflexivity | split; [intros vid A B C; repeat (rewrite PTree.gso by congruence); reflexivity | apply Mem.unchanged_on_refl]]].
    - match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb2 : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ => destruct c;
          [inv Hb2; [match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs2; contradiction end | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; contradiction end]
          |inv Hb2; contradiction] end end.
    - lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gFindFloorIncludeSurfaceIntangible _) _ _ _ |- _ => inv Hl; [repeat (rewrite PTree.gso in * by sc_id_neq); discriminate |] end;
      lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cbn [typeof tshort access_mode] in *; try discriminate; try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end); try (match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end) end;
      lazymatch goal with Hsym : Genv.find_symbol _ SC._gFindFloorIncludeSurfaceIntangible = Some ?bi, Hst : Mem.storev Mint16signed _ (Vptr ?bi _) _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; split; [cbn [Eapp E0]; reflexivity | split; [reflexivity | split;
        [ intros vid A _ _; rewrite PTree.gso by congruence; reflexivity
        | eapply Mem.store_unchanged_on; [exact Hst | intros _ _ [-> | [-> | [_ Hall]]]; [exact (HnvH (Hgv _ _ Hsym)) | exact (HnvD (Hgv _ _ Hsym)) | exact (proj2 (Hall _ Hsym) eq_refl)]] ]]] end. }
  inv Hex; [| match goal with H1 : exec_stmt _ _ _ _ _ s_floor_intang _ _ _ _ |- _ => destruct (Hstep1 _ _ _ _ H1) as (_ & Ho & _); contradiction end].
  match goal with H1 : exec_stmt _ _ _ _ _ s_floor_intang _ _ _ Out_normal, Hi : exec_stmt _ _ _ _ _ s_floor_miss _ _ _ _ |- _ =>
    destruct (Hstep1 _ _ _ _ H1) as (-> & _ & Hle1 & Hu1); unfold s_floor_miss in Hi; inv Hi;
    match goal with Hb : exec_stmt _ _ _ _ _ (if ?c then _ else Sskip) _ _ _ _ |- _ => destruct c; inv Hb end end.
  - lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'12 _) _ _ _ Out_normal, Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Hs; inv Ha; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gNumFindFloorMisses _) _ _ _ |- _ => inv Hl; [repeat (rewrite PTree.gso in * by sc_id_neq); discriminate |] end;
      lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; cbn [typeof tint access_mode] in *; try discriminate; try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end); try (match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end) end;
      lazymatch goal with Hsym : Genv.find_symbol _ SC._gNumFindFloorMisses = Some ?bm, Hst : Mem.storev Mint32 _ (Vptr ?bm _) _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; split; [cbn [Eapp E0]; reflexivity | split; [reflexivity | split;
        [ intros vid A B C D; rewrite PTree.gso by congruence; exact (Hle1 vid B C D)
        | eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.store_unchanged_on; [exact Hst | intros _ _ [-> | [-> | [_ Hall]]]; [exact (HnvH (Hgv _ _ Hsym)) | exact (HnvD (Hgv _ _ Hsym)) | exact (proj1 (Hall _ Hsym) eq_refl)]]] ]]] end end.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end.
  - split; [cbn [Eapp E0]; reflexivity | split; [reflexivity | split; [intros vid _ B C D; exact (Hle1 vid B C D) | exact Hu1]]].
Qed.
