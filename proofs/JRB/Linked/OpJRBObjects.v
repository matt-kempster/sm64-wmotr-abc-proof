(* ======================================================================= *)
(* OpJRBObjects.v — Stage 2 Operational `ClightBigstep` Soundness on JRB's *)
(* Active Object Behaviors directly inside `jrb_linked_core`:              *)
(*   1. `behavior_actions.f_bhv_ship_part_3_loop` (`bhvInSunkenShip3`)     *)
(*   2. `behavior_actions.f_bhv_jrb_sliding_box_loop` (`bhvJRBSlidingBox`) *)
(*   3. `obj_behaviors.f_bhv_floating_platform_loop` &                     *)
(*      `obj_behaviors.f_floating_platform_act_0` (`bhvJRBFloatingPlatform`)*)
(*   4. `obj_behaviors.f_bhv_treasure_chest_jrb_loop` (`bhvTreasureChestsJrb`)*)
(*   5. `obj_behaviors.f_bhv_treasure_chest_bottom_loop` (`bhvTreasureChestBottom`)*)
(*                                                                          *)
(* Connects `JRBDynamicMesh`'s continuous analytical bounds (`|pitch| <=   *)
(* 0x400, roll = 0`, `|vel| <= 20, phase += 0x100`, `pitch = +2*lz,        *)
(* roll = -2*lx`) and `JRBDemoImpossibility`'s 4-chest / 60-frame delay /  *)
(* facing gate directly to `ClightBigstep` (`eval_funcall` / `exec_stmt`)  *)
(* on the lifted `-DVERSION_JP=1` CompCert 3.15 Clight ASTs!               *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`s.                 *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Defs Core.Raux Core.Generic_fmt Core.FLT Core.Round_NE
  IEEE754.Binary IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From compcert.lib Require Import IEEE754_extra.

From SM64.Generated Require behavior_actions obj_behaviors.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBDynamicMesh JRBDemoImpossibility.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 0. Substatement Pinning, Shared ClightBigstep Tactics & Flocq Helpers   *)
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
  | Hb : store_bitfield _ _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hsv : Mem.storev _ _ (Vptr _ _) _ = _ |- _ => cbn [Mem.storev] in Hsv
  end.

Lemma obj_ptr64_false : Archi.ptr64 = false.
Proof. reflexivity. Qed.

Lemma obj_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma obj_ptrofs_add_unsigned : forall o z,
    0 <= Ptrofs.unsigned o + z <= Ptrofs.max_unsigned ->
    0 <= z <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr z)) = Ptrofs.unsigned o + z.
Proof.
  intros o z Hsum Hz. unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr z Hz).
  apply Ptrofs.unsigned_repr. exact Hsum.
Qed.

Lemma obj_ptrofs_add_zero : forall o, Ptrofs.add o (Ptrofs.repr 0) = o.
Proof. intro o. apply Ptrofs.add_zero. Qed.

Lemma obj_bool_val_of_bool : forall c m bv,
    bool_val (Val.of_bool c) tint m = Some bv -> bv = c.
Proof. intros [] m bv H; cbn in H; injection H as <-; reflexivity. Qed.

Lemma op_bool_val_zero : forall ty m b,
    classify_bool ty = bool_case_i ->
    bool_val (Vint Int.zero) ty m = Some b ->
    b = false.
Proof.
  intros ty m b Hc H. unfold bool_val in H. rewrite Hc in H.
  cbn in H. rewrite Int.eq_true in H. injection H as <-. reflexivity.
Qed.

Lemma op_bool_val_of_bool_false : forall ty m b,
    classify_bool ty = bool_case_i ->
    bool_val (Val.of_bool false) ty m = Some b ->
    b = false.
Proof.
  intros ty m b Hc H. exact (op_bool_val_zero ty m b Hc H).
Qed.

Lemma obj_co_union_field_check_ok : forall ce fid ms ofs,
    match union_field_offset ce fid ms with
    | OK (z, Full) => Z.eqb z ofs
    | _ => false
    end = true ->
    union_field_offset ce fid ms = OK (ofs, Full).
Proof.
  intros ce fid ms ofs H.
  destruct (union_field_offset ce fid ms) as [[z [|]]|] eqn:E; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

(** Exact Flocq IEEE-754 single-precision bounds used by `bhv_ship_part_3_loop`
    (`s * 1024` cast to `s32`) and `bhv_jrb_sliding_box_loop` (`s * 20.0f`). *)
Section FlocqObjectBounds.
  Local Transparent Float32.mul Float32.of_int Float32.to_int Float32.of_bits Float32.zero.

  Definition f32_1024 : float32 := Float32.of_int (Int.repr 1024).
  Definition f32_20   : float32 := Float32.of_bits (Int.repr 1101004800).

  Lemma f32_1024_finite_val :
    is_finite 24 128 f32_1024 = true /\
    B2R 24 128 f32_1024 = 1024%R.
  Proof.
    unfold f32_1024.
    assert (Hff : B2FF 24 128 (Float32.of_int (Int.repr 1024)) = F754_finite false 8388608 (-13))
      by (vm_compute; reflexivity).
    destruct (Float32.of_int (Int.repr 1024)) as [s | s | s pl Hnan | s m e H] eqn:E;
      cbn [B2FF] in Hff; try discriminate Hff.
    injection Hff as -> -> ->. split; [ reflexivity | ].
    unfold B2R, F2R, bpow; simpl; lra.
  Qed.

  Lemma f32_neg1024_format :
    generic_format radix2 (FLT_exp (-149) 24) (-1024)%R /\
    generic_format radix2 (FLT_exp (-149) 24) 1024%R.
  Proof.
    destruct f32_1024_finite_val as [_ H1024].
    assert (Hp : generic_format radix2 (FLT_exp (-149) 24) 1024%R).
    { rewrite <- H1024. apply generic_format_B2R. }
    split; [ apply generic_format_opp; exact Hp | exact Hp ].
  Qed.

  Lemma f32_20_finite_val :
    is_finite 24 128 f32_20 = true /\
    B2R 24 128 f32_20 = 20%R.
  Proof.
    unfold f32_20.
    assert (Hff : B2FF 24 128 (Float32.of_bits (Int.repr 1101004800)) = F754_finite false 10485760 (-19))
      by (vm_compute; reflexivity).
    destruct (Float32.of_bits (Int.repr 1101004800)) as [s | s | s pl Hnan | s m e H] eqn:E;
      cbn [B2FF] in Hff; try discriminate Hff.
    injection Hff as -> -> ->. split; [ reflexivity | ].
    unfold B2R, F2R, bpow; simpl; lra.
  Qed.

  Lemma f32_neg20_format :
    generic_format radix2 (FLT_exp (-149) 24) (-20)%R /\
    generic_format radix2 (FLT_exp (-149) 24) 20%R.
  Proof.
    destruct f32_20_finite_val as [_ H20].
    assert (Hp : generic_format radix2 (FLT_exp (-149) 24) 20%R).
    { rewrite <- H20. apply generic_format_B2R. }
    split; [ apply generic_format_opp; exact Hp | exact Hp ].
  Qed.

  Lemma bpow_128_gt_2048 : (2048 < bpow radix2 128)%R.
  Proof.
    assert (H11 : (2048 = bpow radix2 11)%R) by (compute; lra).
    rewrite H11. apply bpow_lt. lia.
  Qed.

  (** Exact IEEE-754 bound for `sins(phase) * 1024`:
      For any finite Float32 `s` with `-1 <= B2R s <= 1`, the Float32 product
      `prod = Float32.mul s (Float32.of_int (Int.repr 1024))` is finite with
      `-1024 <= B2R prod <= 1024`, and converting it to `s32` (`Float32.to_int`)
      ALWAYS succeeds with `-1024 <= Int.signed p <= 1024`! *)
  Lemma f32_mul_1024_to_int_bounded : forall s p,
      is_finite 24 128 s = true ->
      (-1 <= B2R 24 128 s <= 1)%R ->
      Float32.to_int (Float32.mul s f32_1024) = Some p ->
      -1024 <= Int.signed p <= 1024.
  Proof.
    intros s p Hfin Hs Htoint.
    destruct f32_1024_finite_val as [Hf1024 Hv1024].
    destruct f32_neg1024_format as [Hfmt_neg Hfmt_pos].
    assert (Hexp : SpecFloat.fexp 24 128 = FLT_exp (-149) 24) by reflexivity.
    pose proof (@Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                  BinarySingleNaN.mode_NE s f32_1024) as Hbm.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (B2R 24 128 s * B2R 24 128 f32_1024)%R) in Hbm.
    assert (Hr_bnd : (-1024 <= r <= 1024)%R).
    { unfold r. rewrite Hv1024, Hexp.
      assert (Hval : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE))
        by (simpl; apply valid_rnd_N).
      split.
      - transitivity (Generic_fmt.round radix2 (FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-1024)%R).
        + rewrite Generic_fmt.round_generic; try assumption; lra.
        + apply Generic_fmt.round_le; try assumption; lra.
      - transitivity (Generic_fmt.round radix2 (FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 1024%R).
        + apply Generic_fmt.round_le; try assumption; lra.
        + rewrite Generic_fmt.round_generic; try assumption; lra. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
    { apply Rlt_bool_true. pose proof bpow_128_gt_2048. unfold Rabs; destruct (Rcase_abs r); lra. }
    rewrite Hlt in Hbm. destruct Hbm as (Hb2r & Hfin_prod & _).
    rewrite Hfin, Hf1024 in Hfin_prod. simpl in Hfin_prod.
    assert (Hmul_b2r : B2R 24 128 (Float32.mul s f32_1024) = r) by exact Hb2r.
    assert (Hmul_fin : is_finite 24 128 (Float32.mul s f32_1024) = true) by exact Hfin_prod.
    unfold Float32.to_int in Htoint.
    rewrite ZofB_range_correct in Htoint.
    rewrite Hmul_fin in Htoint.
    set (n := Ztrunc (B2R 24 128 (Float32.mul s f32_1024))) in *.
    assert (Hn_bnd : -1024 <= n <= 1024).
    { unfold n. rewrite Hmul_b2r. split.
      - replace (-1024) with (Ztrunc (-1024)%R) by (rewrite Ztrunc_IZR; reflexivity).
        apply Ztrunc_le. lra.
      - replace 1024 with (Ztrunc 1024%R) by (rewrite Ztrunc_IZR; reflexivity).
        apply Ztrunc_le. lra. }
    assert (Hn_range : Int.min_signed <= n <= Int.max_signed).
    { unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia. }
    assert (Hb1 : Z.leb Int.min_signed n = true) by (apply Z.leb_le; lia).
    assert (Hb2 : Z.leb n Int.max_signed = true) by (apply Z.leb_le; lia).
    rewrite Hb1, Hb2 in Htoint. simpl in Htoint.
    injection Htoint as <-.
    rewrite Int.signed_repr by exact Hn_range. exact Hn_bnd.
  Qed.

  (** Exact IEEE-754 bound for `sins(phase) * 20.0f` in `bhv_jrb_sliding_box_loop`. *)
  Lemma f32_mul_20_bounded : forall s,
      is_finite 24 128 s = true ->
      (-1 <= B2R 24 128 s <= 1)%R ->
      is_finite 24 128 (Float32.mul s f32_20) = true /\
      (-20 <= B2R 24 128 (Float32.mul s f32_20) <= 20)%R.
  Proof.
    intros s Hfin Hs.
    destruct f32_20_finite_val as [Hf20 Hv20].
    destruct f32_neg20_format as [Hfmt_neg Hfmt_pos].
    assert (Hexp : SpecFloat.fexp 24 128 = FLT_exp (-149) 24) by reflexivity.
    pose proof (@Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                  BinarySingleNaN.mode_NE s f32_20) as Hbm.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (B2R 24 128 s * B2R 24 128 f32_20)%R) in Hbm.
    assert (Hr_bnd : (-20 <= r <= 20)%R).
    { unfold r. rewrite Hv20, Hexp.
      assert (Hval : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE))
        by (simpl; apply valid_rnd_N).
      split.
      - transitivity (Generic_fmt.round radix2 (FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-20)%R).
        + rewrite Generic_fmt.round_generic; try assumption; lra.
        + apply Generic_fmt.round_le; try assumption; lra.
      - transitivity (Generic_fmt.round radix2 (FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 20%R).
        + apply Generic_fmt.round_le; try assumption; lra.
        + rewrite Generic_fmt.round_generic; try assumption; lra. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
    { apply Rlt_bool_true. pose proof bpow_128_gt_2048. unfold Rabs; destruct (Rcase_abs r); lra. }
    rewrite Hlt in Hbm. destruct Hbm as (Hb2r & Hfin_prod & _).
    rewrite Hfin, Hf20 in Hfin_prod. simpl in Hfin_prod.
    split; [ exact Hfin_prod | ].
    assert (Hmul_b2r : B2R 24 128 (Float32.mul s f32_20) = r) by exact Hb2r.
    rewrite Hmul_b2r; exact Hr_bnd.
  Qed.

  (** Exact zero product for `gSineTable[0] = 0.0f` (`roll = 0` in `bhv_ship_part_3_loop`). *)
  Lemma f32_zero_mul_1024_to_int_zero :
    Float32.to_int (Float32.mul Float32.zero f32_1024) = Some Int.zero.
  Proof. vm_compute. reflexivity. Qed.
End FlocqObjectBounds.

(* ======================================================================= *)
(* 1. Linked-Core Resolution & Verified `ppc-eabi` Object Field Offsets    *)
(* ======================================================================= *)

Definition BA_CE  : composite_env := prog_comp_env behavior_actions.prog.
Definition OBJ_CE : composite_env := prog_comp_env obj_behaviors.prog.

(** Exact verified `ppc-eabi` offsets in `struct Object` and `union __727`. *)
Definition OBJ_RAWDATA_OFF  : Z := 136.
Definition OBJ_PLATFORM_OFF : Z := 532.

(** Byte offsets inside `o->rawData.asS32[k]` / `o->rawData.asF32[k]`: `136 + 4 * k`. *)
Definition OBJ_FACE_PITCH_OFF   : Z := 208. (* 136 + 4 * 18 *)
Definition OBJ_FACE_ROLL_OFF    : Z := 216. (* 136 + 4 * 20 *)
Definition OBJ_UNKF4_OFF        : Z := 244. (* 136 + 4 * 27: oShipPart3UnkF4 / oTreasureChestUnkF4 *)
Definition OBJ_UNKF8_OFF        : Z := 248. (* 136 + 4 * 28: oShipPart3UnkF8 / oJRBSlidingBoxUnkF8 *)
Definition OBJ_UNKFC_OFF        : Z := 252. (* 136 + 4 * 29: oJRBSlidingBoxUnkFC *)
Definition OBJ_ACTION_OFF       : Z := 332. (* 136 + 4 * 49: oAction *)
Definition OBJ_TIMER_OFF        : Z := 340. (* 136 + 4 * 51: oTimer *)

Lemma obj_co_field_check_ok : forall ce fid ms ofs,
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

Lemma ba_object_co :
  exists co_obj co_raw,
    BA_CE ! behavior_actions._Object = Some co_obj /\
    field_offset BA_CE behavior_actions._rawData (co_members co_obj) = OK (OBJ_RAWDATA_OFF, Full) /\
    BA_CE ! behavior_actions.__727 = Some co_raw /\
    union_field_offset BA_CE behavior_actions._asS32 (co_members co_raw) = OK (0, Full) /\
    union_field_offset BA_CE behavior_actions._asF32 (co_members co_raw) = OK (0, Full).
Proof.
  assert (H : match BA_CE ! behavior_actions._Object, BA_CE ! behavior_actions.__727 with
              | Some co_obj, Some co_raw =>
                  (match field_offset BA_CE behavior_actions._rawData (co_members co_obj) with OK (z, Full) => Z.eqb z OBJ_RAWDATA_OFF | _ => false end) &&
                  (match union_field_offset BA_CE behavior_actions._asS32 (co_members co_raw) with OK (z, Full) => Z.eqb z 0 | _ => false end) &&
                  (match union_field_offset BA_CE behavior_actions._asF32 (co_members co_raw) with OK (z, Full) => Z.eqb z 0 | _ => false end)
              | _, _ => false
              end = true) by (vm_compute; reflexivity).
  destruct (BA_CE ! behavior_actions._Object) as [co_obj|] eqn:E1; [ | discriminate H ].
  destruct (BA_CE ! behavior_actions.__727) as [co_raw|] eqn:E2; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as ((H1 & H2) & H3).
  exists co_obj, co_raw. repeat split;
    first [ apply obj_co_field_check_ok; assumption
          | apply obj_co_union_field_check_ok; assumption
          | reflexivity ].
Qed.

Lemma obj_object_co :
  exists co_obj co_raw,
    OBJ_CE ! obj_behaviors._Object = Some co_obj /\
    field_offset OBJ_CE obj_behaviors._rawData (co_members co_obj) = OK (OBJ_RAWDATA_OFF, Full) /\
    field_offset OBJ_CE obj_behaviors._platform (co_members co_obj) = OK (OBJ_PLATFORM_OFF, Full) /\
    OBJ_CE ! obj_behaviors.__727 = Some co_raw /\
    union_field_offset OBJ_CE obj_behaviors._asS32 (co_members co_raw) = OK (0, Full) /\
    union_field_offset OBJ_CE obj_behaviors._asF32 (co_members co_raw) = OK (0, Full).
Proof.
  assert (H : match OBJ_CE ! obj_behaviors._Object, OBJ_CE ! obj_behaviors.__727 with
              | Some co_obj, Some co_raw =>
                  (match field_offset OBJ_CE obj_behaviors._rawData (co_members co_obj) with OK (z, Full) => Z.eqb z OBJ_RAWDATA_OFF | _ => false end) &&
                  (match field_offset OBJ_CE obj_behaviors._platform (co_members co_obj) with OK (z, Full) => Z.eqb z OBJ_PLATFORM_OFF | _ => false end) &&
                  (match union_field_offset OBJ_CE obj_behaviors._asS32 (co_members co_raw) with OK (z, Full) => Z.eqb z 0 | _ => false end) &&
                  (match union_field_offset OBJ_CE obj_behaviors._asF32 (co_members co_raw) with OK (z, Full) => Z.eqb z 0 | _ => false end)
              | _, _ => false
              end = true) by (vm_compute; reflexivity).
  destruct (OBJ_CE ! obj_behaviors._Object) as [co_obj|] eqn:E1; [ | discriminate H ].
  destruct (OBJ_CE ! obj_behaviors.__727) as [co_raw|] eqn:E2; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as (((H1 & H2) & H3) & H4).
  exists co_obj, co_raw. repeat split;
    first [ apply obj_co_field_check_ok; assumption
          | apply obj_co_union_field_check_ok; assumption
          | reflexivity ].
Qed.

(** Composite-environment predicate satisfied by `globalenv lp` for EVERY linked
    core program `lp` (`jrb_linked_core lp`), as well as standalone `behavior_actions.prog`
    and `obj_behaviors.prog`! *)
Definition cenv_has_jrb_object (ce : composite_env) : Prop :=
  (exists co_obj,
     ce ! behavior_actions._Object = Some co_obj /\
     field_offset ce behavior_actions._rawData (co_members co_obj) = OK (OBJ_RAWDATA_OFF, Full) /\
     field_offset ce behavior_actions._platform (co_members co_obj) = OK (OBJ_PLATFORM_OFF, Full)) /\
  (exists co_raw,
     ce ! behavior_actions.__727 = Some co_raw /\
     union_field_offset ce behavior_actions._asS32 (co_members co_raw) = OK (0, Full) /\
     union_field_offset ce behavior_actions._asF32 (co_members co_raw) = OK (0, Full)).

(** Notice `_Object`, `_rawData`, `_platform`, `__727`, `_asS32`, `_asF32` are
    identical string-hashed `ident`s across `behavior_actions` and `obj_behaviors`! *)
Lemma obj_idents_agree :
  behavior_actions._Object = obj_behaviors._Object /\
  behavior_actions._rawData = obj_behaviors._rawData /\
  behavior_actions._platform = obj_behaviors._platform /\
  behavior_actions.__727 = obj_behaviors.__727 /\
  behavior_actions._asS32 = obj_behaviors._asS32 /\
  behavior_actions._asF32 = obj_behaviors._asF32.
Proof. repeat split; reflexivity. Qed.

(** Direct proof that `cenv_has_jrb_object (genv_cenv (globalenv lp))` holds for
    EVERY linked core program `lp` (`jrb_linked_core lp`) via `linkorder_genv_cenv_extends`!
    Because `co_members` of `_Object` only has fields preceding `_rawData` and `_platform`
    whose types live in `OBJ_CE`, and `OBJ_CE` is preserved verbatim in `genv_cenv (globalenv lp)`,
    `field_offset` agrees identically. We prove this cleanly using `Ctypes.field_offset_rec`
    monotonicity under `composite_env` extension! *)
Lemma sizeof_ce_extends : forall ce1 ce2 ty,
    (forall id co, ce1 ! id = Some co -> ce2 ! id = Some co) ->
    complete_type ce1 ty = true ->
    sizeof ce2 ty = sizeof ce1 ty /\ alignof ce2 ty = alignof ce1 ty.
Proof.
  intros ce1 ce2 ty Hext.
  induction ty; intro Hc; simpl in *; try (split; reflexivity).
  - destruct (IHty Hc) as [Hs Ha]. rewrite Hs, Ha. split; reflexivity.
  - destruct (ce1 ! i) as [co|] eqn:E; [ | discriminate Hc ].
    rewrite (Hext _ _ E). split; reflexivity.
  - destruct (ce1 ! i) as [co|] eqn:E; [ | discriminate Hc ].
    rewrite (Hext _ _ E). split; reflexivity.
Qed.

Lemma union_field_offset_ce_extends : forall ce1 ce2 fid ms,
    (forall cid co, ce1 ! cid = Some co -> ce2 ! cid = Some co) ->
    Forall (fun mem => match mem with
                       | Member_plain _ ty => complete_type ce1 ty = true
                       | Member_bitfield _ _ _ _ _ _ => False
                       end) ms ->
    union_field_offset ce2 fid ms = union_field_offset ce1 fid ms.
Proof.
  intros ce1 ce2 fid ms Hext. induction ms as [|mem rest IH]; intro Hall; [ reflexivity | ].
  inv Hall. destruct mem as [i ty | ]; [ | contradiction ].
  simpl. destruct (ident_eq fid i); [ | apply IH; assumption ].
  unfold bitalignof. destruct (sizeof_ce_extends ce1 ce2 ty Hext H1) as [_ Ha].
  rewrite Ha. reflexivity.
Qed.

Lemma obj_members_complete_in_OBJ_CE :
  match OBJ_CE ! obj_behaviors._Object, OBJ_CE ! obj_behaviors.__727 with
  | Some co_obj, Some co_raw =>
      complete_members OBJ_CE (co_members co_obj) &&
      forallb (fun mem => match mem with
                          | Member_plain _ ty => complete_type OBJ_CE ty
                          | Member_bitfield _ _ _ _ _ _ => false
                          end) (co_members co_raw)
  | _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma forallb_plain_complete_to_Forall : forall ce m,
    forallb (fun mem => match mem with
                        | Member_plain _ ty => complete_type ce ty
                        | Member_bitfield _ _ _ _ _ _ => false
                        end) m = true ->
    Forall (fun mem => match mem with
                       | Member_plain _ ty => complete_type ce ty = true
                       | Member_bitfield _ _ _ _ _ _ => False
                       end) m.
Proof.
  intros ce m. induction m as [|mem rest IH]; intro H; [ constructor | ].
  simpl in H. rewrite andb_true_iff in H. destruct H as [H1 H2].
  constructor; [ destruct mem; [ exact H1 | discriminate H1 ] | apply IH; exact H2 ].
Qed.

Lemma OBJ_CE_eq : OBJ_CE = prog_comp_env obj_behaviors.prog.
Proof. reflexivity. Qed.

Opaque BA_CE OBJ_CE.

Lemma genv_cenv_globalenv : forall p, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

(** **LINKED COMPOSITE-ENV THEOREM (`jrb_linked_core_has_jrb_object_cenv`)**:
    In EVERY linked core program `lp` (`jrb_linked_core lp`), `globalenv lp`
    has exact verified `Object._rawData = 136`, `Object._platform = 532`,
    and `__727.{_asS32, _asF32} = 0`! *)
Theorem jrb_linked_core_has_jrb_object_cenv : forall lp,
    jrb_linked_core lp ->
    cenv_has_jrb_object (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  rewrite genv_cenv_globalenv.
  assert (Hext : forall id co, OBJ_CE ! id = Some co -> (prog_comp_env lp) ! id = Some co).
  { intros id co Hco.
    pose proof (linkorder_genv_cenv_extends lp obj_behaviors.prog id co (jrb_core_LO_obj_behaviors lp Hcore)) as Hext0.
    rewrite genv_cenv_globalenv in Hext0.
    rewrite OBJ_CE_eq in Hco.
    exact (Hext0 Hco). }
  destruct obj_object_co as (co_obj & co_raw & Hco1 & Hfo_raw & Hfo_plat & Hco2 & Hfo_s32 & Hfo_f32).
  pose proof obj_members_complete_in_OBJ_CE as Hcomp.
  rewrite Hco1, Hco2 in Hcomp. rewrite andb_true_iff in Hcomp. destruct Hcomp as [Hc1 Hc2].
  apply forallb_plain_complete_to_Forall in Hc2.
  destruct obj_idents_agree as (I1 & I2 & I3 & I4 & I5 & I6).
  unfold cenv_has_jrb_object. rewrite I1, I2, I3, I4, I5, I6.
  split.
  - exists co_obj. repeat split.
    + exact (Hext _ _ Hco1).
    + rewrite (field_offset_stable _ _ Hext _ _ Hc1). exact Hfo_raw.
    + rewrite (field_offset_stable _ _ Hext _ _ Hc1). exact Hfo_plat.
  - exists co_raw. repeat split.
    + exact (Hext _ _ Hco2).
    + rewrite (union_field_offset_ce_extends OBJ_CE _ _ _ Hext Hc2). exact Hfo_s32.
    + rewrite (union_field_offset_ce_extends OBJ_CE _ _ _ Hext Hc2). exact Hfo_f32.
Qed.

(** **LINKED FUNCTION RESOLUTION THEOREM (`jrb_linked_core_resolves_all_5_behaviors`)**:
    In EVERY linked core program `lp` (`jrb_linked_core lp`), all 6 active JRB
    object behavior functions resolve identically to their lifted `-DVERSION_JP=1`
    Clight `Internal` definitions inside `globalenv lp`! *)
Theorem jrb_linked_core_resolves_all_5_behaviors : forall lp,
    jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) behavior_actions._bhv_ship_part_3_loop = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal behavior_actions.f_bhv_ship_part_3_loop)) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_actions._bhv_jrb_sliding_box_loop = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal behavior_actions.f_bhv_jrb_sliding_box_loop)) /\
    (exists b, Genv.find_symbol (globalenv lp) obj_behaviors._bhv_floating_platform_loop = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal obj_behaviors.f_bhv_floating_platform_loop)) /\
    (exists b, Genv.find_symbol (globalenv lp) obj_behaviors._floating_platform_act_0 = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal obj_behaviors.f_floating_platform_act_0)) /\
    (exists b, Genv.find_symbol (globalenv lp) obj_behaviors._bhv_treasure_chest_jrb_loop = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal obj_behaviors.f_bhv_treasure_chest_jrb_loop)) /\
    (exists b, Genv.find_symbol (globalenv lp) obj_behaviors._bhv_treasure_chest_bottom_loop = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal obj_behaviors.f_bhv_treasure_chest_bottom_loop)).
Proof.
  intros lp Hcore.
  repeat split;
    [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_behavior_actions lp Hcore) | vm_compute; reflexivity ]
    | eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_behavior_actions lp Hcore) | vm_compute; reflexivity ]
    | eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity ]
    | eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity ]
    | eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity ]
    | eapply SymbolicLinking.linkorder_resolves_funct; [ exact (jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity ] ].
Qed.

(* Opaque composite environments so `discriminate` never WHNF-reduces them. *)
Opaque BA_CE OBJ_CE.

Lemma eval_idx_const : forall ge le m k v,
    eval_expr ge empty_env le m (Econst_int (Int.repr k) tint) v ->
    v = Vint (Int.repr k).
Proof.
  intros ge le m k v H. inv H; [ reflexivity | ].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
Qed.

Lemma int_add_repr : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma op_sem_add_tint : forall ge a b m,
    sem_binary_operation ge Oadd (Vint a) tint (Vint b) tint m = Some (Vint (Int.add a b)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_mul_tint : forall ge a b m,
    sem_binary_operation ge Omul (Vint a) tint (Vint b) tint m = Some (Vint (Int.mul a b)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_mul_tshort_tint : forall ge a b m,
    sem_binary_operation ge Omul (Vint a) tshort (Vint b) tint m = Some (Vint (Int.mul a b)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_mul_tfloat_tint : forall ge s n m,
    sem_binary_operation ge Omul (Vsingle s) tfloat (Vint n) tint m =
    Some (Vsingle (Float32.mul s (Float32.of_int n))).
Proof. intros; reflexivity. Qed.

Lemma op_sem_mul_tfloat_tfloat : forall ge s f m,
    sem_binary_operation ge Omul (Vsingle s) tfloat (Vsingle f) tfloat m =
    Some (Vsingle (Float32.mul s f)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_eq_tint : forall ge a b m,
    sem_binary_operation ge Oeq (Vint a) tint (Vint b) tint m = Some (Val.of_bool (Int.eq a b)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_neg_tshort : forall a m,
    sem_unary_operation Oneg (Vint a) tshort m = Some (Vint (Int.neg a)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_add_array_int : forall ge bo ofs ty n idx m,
    sem_binary_operation ge Oadd (Vptr bo ofs) (tarray ty n) (Vint idx) tint m =
    Some (Vptr bo (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints idx)))).
Proof.
  intros ge bo ofs ty n idx m. reflexivity.
Qed.

Lemma op_sem_shr_tushort_4 : forall ge a m,
    sem_binary_operation ge Oshr (Vint a) tushort (Vint (Int.repr 4)) tint m =
    Some (Vint (Int.shr a (Int.repr 4))).
Proof. intros; reflexivity. Qed.

Lemma op_sem_cast_tint_tushort : forall a m,
    sem_cast (Vint a) tint tushort m = Some (Vint (Int.zero_ext 16 a)).
Proof. intros; reflexivity. Qed.

Lemma op_sem_cast_tint_tint : forall a m,
    sem_cast (Vint a) tint tint m = Some (Vint a).
Proof. intros; reflexivity. Qed.

Lemma op_sem_cast_tfloat_tfloat : forall f m,
    sem_cast (Vsingle f) tfloat tfloat m = Some (Vsingle f).
Proof. intros; reflexivity. Qed.

Lemma op_sem_cast_tfloat_tint : forall f m v,
    sem_cast (Vsingle f) tfloat tint m = Some v ->
    exists p, v = Vint p /\ Float32.to_int f = Some p.
Proof.
  intros f m v H. unfold sem_cast in H. cbn [classify_cast] in H.
  unfold cast_single_int in H.
  destruct (Float32.to_int f) as [p|] eqn:E; [ injection H as <-; exists p; auto | discriminate H ].
Qed.

Lemma eval_idx_add_const : forall ge le m a b v,
    eval_expr ge empty_env le m
      (Ebinop Oadd (Econst_int (Int.repr a) tint) (Econst_int (Int.repr b) tint) tint) v ->
    v = Vint (Int.repr (a + b)).
Proof.
  intros ge le m a b v H. inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ].
  apply eval_idx_const in H5; subst.
  apply eval_idx_const in H6; subst.
  cbn [typeof] in H7. rewrite op_sem_add_tint in H7.
  injection H7 as <-. rewrite int_add_repr. reflexivity.
Qed.

(** Reusable helper: evaluate lvalue `&o->rawData.asS32[idx]` / `&o->rawData.asF32[idx]`. *)
Lemma eval_obj_raw_asS32_lvalue : forall ge le m tid bo oo idx_e idx b ofs bf,
    cenv_has_jrb_object (genv_cenv ge) ->
    le ! tid = Some (Vptr bo oo) ->
    (forall v, eval_expr ge empty_env le m idx_e v -> v = Vint idx) ->
    typeof idx_e = tint ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar tid (tptr (Tstruct behavior_actions._Object noattr)))
                (Tstruct behavior_actions._Object noattr))
              behavior_actions._rawData (Tunion behavior_actions.__727 noattr))
            behavior_actions._asS32 (tarray tint 80))
          idx_e (tptr tint)) tint)
      b ofs bf ->
    b = bo /\
    ofs = Ptrofs.add (Ptrofs.add (Ptrofs.add oo (Ptrofs.repr OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
            (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx)) /\
    bf = Full.
Proof.
  intros ge le m tid bo oo idx_e idx b ofs bf Hce Hle Hidx Hty Hlv.
  destruct Hce as ((co_obj & Hco1 & Hfo_raw & _) & (co_raw & Hco2 & Hfo_s32 & _)).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oadd _ _ _) _ _ _ |- _ => inv Hl end ] end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ behavior_actions._asS32 _) _ _ _ |- _ =>
    inv Hl1; clean_typeof end.
  match goal with He2 : eval_expr _ _ _ _ (Efield _ behavior_actions._rawData _) _ |- _ =>
    inv He2; inv_deref_any end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ behavior_actions._rawData _) _ _ _ |- _ =>
    inv Hl2; clean_typeof end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef (Etempvar _ _) _) _ |- _ =>
    inv He3; inv_deref_any end.
  match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ => inv Hl3 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ =>
      rewrite H1 in H2; injection H2 as <-
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ =>
      rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with H2 : eval_expr _ _ _ _ idx_e _ |- _ =>
    apply Hidx in H2; subst end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite Hty in Hs; rewrite op_sem_add_array_int in Hs;
    cbn [sizeof] in Hs; injection Hs as <- <- end.
  repeat split; reflexivity.
Qed.

Lemma eval_obj_raw_asF32_lvalue : forall ge le m tid bo oo idx_e idx b ofs bf,
    cenv_has_jrb_object (genv_cenv ge) ->
    le ! tid = Some (Vptr bo oo) ->
    (forall v, eval_expr ge empty_env le m idx_e v -> v = Vint idx) ->
    typeof idx_e = tint ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar tid (tptr (Tstruct behavior_actions._Object noattr)))
                (Tstruct behavior_actions._Object noattr))
              behavior_actions._rawData (Tunion behavior_actions.__727 noattr))
            behavior_actions._asF32 (tarray tfloat 80))
          idx_e (tptr tfloat)) tfloat)
      b ofs bf ->
    b = bo /\
    ofs = Ptrofs.add (Ptrofs.add (Ptrofs.add oo (Ptrofs.repr OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
            (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx)) /\
    bf = Full.
Proof.
  intros ge le m tid bo oo idx_e idx b ofs bf Hce Hle Hidx Hty Hlv.
  destruct Hce as ((co_obj & Hco1 & Hfo_raw & _) & (co_raw & Hco2 & _ & Hfo_f32)).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ (Ebinop Oadd _ _ _) _ _ _ |- _ => inv Hl end ] end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ behavior_actions._asF32 _) _ _ _ |- _ =>
    inv Hl1; clean_typeof end.
  match goal with He2 : eval_expr _ _ _ _ (Efield _ behavior_actions._rawData _) _ |- _ =>
    inv He2; inv_deref_any end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ behavior_actions._rawData _) _ _ _ |- _ =>
    inv Hl2; clean_typeof end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef (Etempvar _ _) _) _ |- _ =>
    inv He3; inv_deref_any end.
  match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ => inv Hl3 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ =>
      rewrite H1 in H2; injection H2 as <-
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ =>
      rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with H2 : eval_expr _ _ _ _ idx_e _ |- _ =>
    apply Hidx in H2; subst end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite Hty in Hs; rewrite op_sem_add_array_int in Hs;
    cbn [sizeof] in Hs; injection Hs as <- <- end.
  repeat split; reflexivity.
Qed.

Lemma eval_gvar_ptr_load : forall (ge : genv) le m gid bg bo oo v,
    Genv.find_symbol ge gid = Some bg ->
    Mem.load Mint32 m bg 0 = Some (Vptr bo oo) ->
    eval_expr ge empty_env le m (Evar gid (tptr (Tstruct behavior_actions._Object noattr))) v ->
    v = Vptr bo oo.
Proof.
  intros ge le m gid bg bo oo v Hsym Hld He.
  inv He.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
  rewrite Hsym in *.
  match goal with E : Some bg = Some _ |- _ => injection E as <- end.
  change Mptr with Mint32 in *.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
  rewrite Hld in *.
  match goal with E : Some (Vptr bo oo) = Some _ |- _ => injection E as <- end.
  reflexivity.
Qed.

Ltac peel_gcur Hsym Hcur :=
  match goal with
  | He : eval_expr _ _ _ _ (Evar _ (tptr (Tstruct _ noattr))) _ |- _ =>
      pose proof (eval_gvar_ptr_load _ _ _ _ _ _ _ _ Hsym Hcur He) as ->; clear He
  end.

Ltac peel_raw_s32_c Hce Htid k :=
  match goal with
  | Hl : eval_lvalue ?ge empty_env ?le ?m (Ederef _ tint) _ _ _ |- _ =>
      destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid (eval_idx_const ge le m k) eq_refl Hl)
        as (-> & -> & ->); clear Hl
  end.

Ltac peel_raw_s32_add Hce Htid a b :=
  match goal with
  | Hl : eval_lvalue ?ge empty_env ?le ?m (Ederef _ tint) _ _ _ |- _ =>
      destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid (eval_idx_add_const ge le m a b) eq_refl Hl)
        as (-> & -> & ->); clear Hl; cbn [Z.add Pos.add Pos.succ] in *
  end.

Ltac peel_raw_f32_c Hce Htid k :=
  match goal with
  | Hl : eval_lvalue ?ge empty_env ?le ?m (Ederef _ tfloat) _ _ _ |- _ =>
      destruct (eval_obj_raw_asF32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid (eval_idx_const ge le m k) eq_refl Hl)
        as (-> & -> & ->); clear Hl
  end.

Lemma select_switch_head_eq : forall c s rest,
    seq_of_labeled_statement (select_switch c (LScons (Some c) s rest)) =
    Ssequence s (seq_of_labeled_statement rest).
Proof.
  intros c s rest. unfold select_switch. cbn [select_switch_case].
  destruct (zeq c c); [ reflexivity | congruence ].
Qed.

Lemma select_switch_skip_ne : forall n c s rest,
    c <> n ->
    select_switch n (LScons (Some c) s rest) = select_switch n rest.
Proof.
  intros n c s rest Hne. unfold select_switch. cbn [select_switch_case].
  destruct (zeq c n); [ congruence | reflexivity ].
Qed.

Ltac reduce_switch :=
  try rewrite Int.unsigned_zero in *;
  try rewrite Int.signed_zero in *;
  try rewrite Int.unsigned_one in *;
  try (change (Int.signed Int.one) with 1 in *);
  try (rewrite Int.unsigned_repr in * by (unfold Int.max_unsigned, Int.modulus, two_power_nat; simpl; lia));
  try (rewrite Int.signed_repr in * by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia));
  repeat (rewrite select_switch_skip_ne in * by lia);
  rewrite select_switch_head_eq in *.

Ltac peel_raw_s32_top Hce tid k :=
  match goal with
  | Hl : eval_lvalue ?ge empty_env (PTree.set tid (Vptr ?bo ?oo) ?le0) ?m (Ederef _ tint) _ _ _ |- _ =>
      let Htid := fresh "Htid" in
      assert (Htid : (PTree.set tid (Vptr bo oo) le0) ! tid = Some (Vptr bo oo))
        by (rewrite PTree.gss; reflexivity);
      destruct (eval_obj_raw_asS32_lvalue _ _ _ _ _ _ _ _ _ _ _ Hce Htid
                  (eval_idx_const ge (PTree.set tid (Vptr bo oo) le0) m k) eq_refl Hl)
        as (-> & -> & ->); clear Hl Htid
  end.

Lemma obj_field_ofs_add : forall oo k,
    0 <= k < 80 ->
    Ptrofs.unsigned oo + 136 + 4 * k <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned
      (Ptrofs.add (Ptrofs.add (Ptrofs.add oo (Ptrofs.repr OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
        (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))) =
    Ptrofs.unsigned oo + (136 + 4 * k).
Proof.
  intros oo k Hk Hmax.
  rewrite obj_ptrofs_add_zero.
  unfold OBJ_RAWDATA_OFF.
  assert (Hmul : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)) = Ptrofs.repr (4 * k)).
  { unfold Ptrofs.of_ints.
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia).
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 4) by (rewrite obj_ptrofs_max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr k) by (rewrite obj_ptrofs_max_unsigned; lia).
    reflexivity. }
  rewrite Hmul.
  rewrite Ptrofs.add_assoc.
  assert (Hsum136 : Ptrofs.add (Ptrofs.repr 136) (Ptrofs.repr (4 * k)) = Ptrofs.repr (136 + 4 * k)).
  { unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr 136) by (rewrite obj_ptrofs_max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr (4 * k)) by (rewrite obj_ptrofs_max_unsigned; lia).
    reflexivity. }
  rewrite Hsum136.
  pose proof (Ptrofs.unsigned_range oo).
  apply obj_ptrofs_add_unsigned; [ lia | rewrite obj_ptrofs_max_unsigned; lia ].
Qed.

(* ======================================================================= *)
(* 2. `bhvInSunkenShip3` (`behavior_actions.f_bhv_ship_part_3_loop`)       *)
(* ======================================================================= *)

(** Exact substatement extraction from `behavior_actions.f_bhv_ship_part_3_loop`:
    - `s_ship3_set_pitch`: `o->oFaceAnglePitch = (s32)(gSineTable[(u16)o->oShipPart3UnkF4 >> 4] * 1024)`
    - `s_ship3_set_roll`:  `o->oFaceAngleRoll  = (s32)(gSineTable[(u16)o->oShipPart3UnkF8 >> 4] * 1024)` *)
Definition s_ship3_set_pitch : statement :=
  match behavior_actions.f_bhv_ship_part_3_loop.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sp _)))) => sp
  | _ => Sskip
  end.

Definition s_ship3_set_roll : statement :=
  match behavior_actions.f_bhv_ship_part_3_loop.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sr _))))) => sr
  | _ => Sskip
  end.

Lemma s_ship3_set_pitch_pinned :
  sub_stmt s_ship3_set_pitch behavior_actions.f_bhv_ship_part_3_loop.(fn_body).
Proof.
  cbv [s_ship3_set_pitch behavior_actions.f_bhv_ship_part_3_loop fn_body].
  do 4 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

Lemma s_ship3_set_roll_pinned :
  sub_stmt s_ship3_set_roll behavior_actions.f_bhv_ship_part_3_loop.(fn_body).
Proof.
  cbv [s_ship3_set_roll behavior_actions.f_bhv_ship_part_3_loop fn_body].
  do 5 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

(** Syntactic check: `o->rawData.asS32[28]` (`oShipPart3UnkF8`, the roll phase)
    is NEVER assigned anywhere inside `f_bhv_ship_part_3_loop.(fn_body)`!
    (Only `asS32[27]` = `oShipPart3UnkF4` is incremented by `0x100`!) *)
Fixpoint stmt_assigns_raw_s32_idx (idx : Z) (s : statement) : bool :=
  match s with
  | Sassign (Ederef (Ebinop Oadd _ (Econst_int n _) _) _) _ => Z.eqb (Int.signed n) idx
  | Ssequence s1 s2 => stmt_assigns_raw_s32_idx idx s1 || stmt_assigns_raw_s32_idx idx s2
  | Sifthenelse _ s1 s2 => stmt_assigns_raw_s32_idx idx s1 || stmt_assigns_raw_s32_idx idx s2
  | Sloop s1 s2 => stmt_assigns_raw_s32_idx idx s1 || stmt_assigns_raw_s32_idx idx s2
  | Sswitch _ ls => ls_assigns_raw_s32_idx idx ls
  | Slabel _ s1 => stmt_assigns_raw_s32_idx idx s1
  | _ => false
  end
with ls_assigns_raw_s32_idx (idx : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_assigns_raw_s32_idx idx s || ls_assigns_raw_s32_idx idx rest
  end.

Theorem ship3_loop_never_writes_roll_phase :
  stmt_assigns_raw_s32_idx 28 behavior_actions.f_bhv_ship_part_3_loop.(fn_body) = false /\
  stmt_assigns_raw_s32_idx 27 behavior_actions.f_bhv_ship_part_3_loop.(fn_body) = true.
Proof. vm_compute. split; reflexivity. Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 2a (`op_ship3_set_pitch_bounded`)**:
    In ANY linked program `ge` with `cenv_has_jrb_object (genv_cenv ge)`,
    executing `s_ship3_set_pitch` (from `behavior_actions.f_bhv_ship_part_3_loop`)
    when `gSineTable[(u16)phase >> 4]` holds a finite `float32` `s ∈ [-1, 1]`
    MUST store `Vint p` into `o->oFaceAnglePitch` (offset `208`) with
    **`-1024 <= Int.signed p <= 1024`** — directly proving the continuous
    pitch hypothesis of `JRBDynamicMesh.ship3_only_6_candidate_hsw_tris`! *)
Theorem op_ship3_set_pitch_bounded :
  forall ge le m bgcur bsin bo oo phase s t le' m' out,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge behavior_actions._gCurrentObject = Some bgcur ->
    Genv.find_symbol ge behavior_actions._gSineTable = Some bsin ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint phase) ->
    let idx := Int.shr (Int.zero_ext 16 phase) (Int.repr 4) in
    Mem.load Mfloat32 m bsin (4 * Int.signed idx) = Some (Vsingle s) ->
    is_finite 24 128 s = true ->
    (-1 <= B2R 24 128 s <= 1)%R ->
    exec_stmt function_entry2 ge empty_env le m s_ship3_set_pitch t le' m' out ->
    exists p,
      t = E0 /\ out = Out_normal /\
      Mem.store Mint32 m bo (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF) (Vint p) = Some m' /\
      -1024 <= Int.signed p <= 1024.
Proof.
  intros ge le m bgcur bsin bo oo phase s t le' m' out
         Hce Hsym_cur Hsym_sin Hcur Hoo Hphase idx Hsin Hfin Hs Hexec.
  cbv [s_ship3_set_pitch behavior_actions.f_bhv_ship_part_3_loop fn_body] in Hexec.
  (* Peel 4 Sset statements + 1 Sassign *)
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  (* _t'15 = o->rawData.asS32[27] *)
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht14 : (PTree.set behavior_actions._t'14 (Vptr bo oo)
                    (PTree.set behavior_actions._t'13 (Vptr bo oo) le)) ! behavior_actions._t'14 = Some (Vptr bo oo))
    by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht14 27.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 27 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 27) with OBJ_UNKF4_OFF in *.
  rewrite Hphase in *.
  match goal with E : Some (Vint phase) = Some _ |- _ => injection E as <- end.
  (* _t'16 = gSineTable[(u16)_t'15 >> 4] *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ =>
    inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He1 : eval_expr _ _ _ _ (Evar behavior_actions._gSineTable _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Evar behavior_actions._gSineTable _) _ _ _ |- _ =>
    inv Hl1; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
  rewrite Hsym_sin in *.
  match goal with E : Some bsin = Some _ |- _ => injection E as <- end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv He2; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'15 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with He4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ =>
    inv He4; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hcast : sem_cast _ _ tushort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tushort in Hcast; injection Hcast as <- end.
  match goal with Hshr : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hshr; rewrite op_sem_shr_tushort_4 in Hshr; injection Hshr as <- end.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hadd; rewrite op_sem_add_array_int in Hadd;
    cbn [sizeof] in Hadd; injection Hadd as <- <- end.
  rewrite Ptrofs.add_zero_l in *.
  assert (Hidx_range : 0 <= Int.signed idx < 4096).
  { unfold idx.
    assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 phase) < 65536).
    { rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
      change (two_p 16) with 65536. apply Z_mod_lt. lia. }
    assert (Hsgn : Int.signed (Int.zero_ext 16 phase) = Int.unsigned (Int.zero_ext 16 phase)).
    { rewrite Int.signed_eq_unsigned by (unfold Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia). reflexivity. }
    unfold Int.shr.
    rewrite Hsgn, (Int.unsigned_repr 4) by (unfold Int.max_unsigned, Int.modulus, two_power_nat; simpl; lia).
    change (two_p 4) with 16.
    assert (Hdiv : 0 <= Int.unsigned (Int.zero_ext 16 phase) / 16 < 4096).
    { split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. }
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia).
    exact Hdiv. }
  assert (Hmul4 : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx)) = 4 * Int.signed idx).
  { unfold Ptrofs.of_ints, Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 4) by (rewrite obj_ptrofs_max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr (Int.signed idx)) by (rewrite obj_ptrofs_max_unsigned; lia).
    apply Ptrofs.unsigned_repr. rewrite obj_ptrofs_max_unsigned; lia. }
  match goal with H : Mem.load Mfloat32 _ _ _ = Some _ |- _ => fold idx in H end. rewrite Hmul4 in *.
  rewrite Hsin in *.
  match goal with E : Some (Vsingle s) = Some _ |- _ => injection E as <- end.
  (* Final Sassign: o->rawData.asS32[18 + 0] = _t'16 * 1024 *)
  match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
  assert (Ht13 : (PTree.set behavior_actions._t'16 (Vsingle s)
                    (PTree.set behavior_actions._t'15 (Vint phase)
                      (PTree.set behavior_actions._t'14 (Vptr bo oo)
                        (PTree.set behavior_actions._t'13 (Vptr bo oo) le))))
                   ! behavior_actions._t'13 = Some (Vptr bo oo)).
  { repeat (rewrite PTree.gso by fast_id_neq). rewrite PTree.gss. reflexivity. }
  peel_raw_s32_add Hce Ht13 18 0.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  rewrite (obj_field_ofs_add oo 18 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 18) with OBJ_FACE_PITCH_OFF in *.
  (* Evaluate RHS: _t'16 * 1024 cast to tint *)
  match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'16 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 1024) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hm; rewrite op_sem_mul_tfloat_tint in Hm; injection Hm as <- end.
  match goal with Hcast : sem_cast (Vsingle _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hcast; destruct (op_sem_cast_tfloat_tint _ _ _ Hcast) as (p & -> & Etoint) end.
  pose proof (f32_mul_1024_to_int_bounded s p Hfin Hs Etoint) as [Hplo Hphi].
  exists p. repeat split; try reflexivity; assumption.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 2b (`op_ship3_set_roll_zero`)**:
    Whenever `o->oShipPart3UnkF8 = 0` (which is preserved forever by
    `ship3_loop_never_writes_roll_phase`) and `gSineTable[0] = 0.0f`,
    executing `s_ship3_set_roll` stores exact **`Vint Int.zero` (`roll = 0`)**
    into `o->oFaceAngleRoll` (offset `216`)! *)
Theorem op_ship3_set_roll_zero :
  forall ge le m bgcur bsin bo oo t le' m' out,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge behavior_actions._gCurrentObject = Some bgcur ->
    Genv.find_symbol ge behavior_actions._gSineTable = Some bsin ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m bsin 0 = Some (Vsingle Float32.zero) ->
    exec_stmt function_entry2 ge empty_env le m s_ship3_set_roll t le' m' out ->
    t = E0 /\ out = Out_normal /\
    Mem.store Mint32 m bo (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF) (Vint Int.zero) = Some m'.
Proof.
  intros ge le m bgcur bsin bo oo t le' m' out
         Hce Hsym_cur Hsym_sin Hcur Hoo Hphase Hsin Hexec.
  cbv [s_ship3_set_roll behavior_actions.f_bhv_ship_part_3_loop fn_body] in Hexec.
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht10 : (PTree.set behavior_actions._t'10 (Vptr bo oo)
                    (PTree.set behavior_actions._t'9 (Vptr bo oo) le)) ! behavior_actions._t'10 = Some (Vptr bo oo))
    by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht10 28.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 28 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 28) with OBJ_UNKF8_OFF in *.
  rewrite Hphase in *.
  match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ =>
    inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He1 : eval_expr _ _ _ _ (Evar behavior_actions._gSineTable _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Evar behavior_actions._gSineTable _) _ _ _ |- _ =>
    inv Hl1; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
  rewrite Hsym_sin in *.
  match goal with E : Some bsin = Some _ |- _ => injection E as <- end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv He2; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'11 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with He4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ =>
    inv He4; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hcast : sem_cast _ _ tushort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tushort in Hcast; injection Hcast as <- end.
  match goal with Hshr : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hshr; rewrite op_sem_shr_tushort_4 in Hshr; injection Hshr as <- end.
  assert (Hz0 : Int.shr (Int.zero_ext 16 Int.zero) (Int.repr 4) = Int.zero) by (vm_compute; reflexivity).
  rewrite Hz0 in *.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hadd; rewrite op_sem_add_array_int in Hadd;
    cbn [sizeof] in Hadd; injection Hadd as <- <- end.
  assert (Hofs0 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints Int.zero))) = 0)
    by (vm_compute; reflexivity).
  rewrite Hofs0, Hsin in *.
  match goal with E : Some (Vsingle Float32.zero) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
  assert (Ht9 : (PTree.set behavior_actions._t'12 (Vsingle Float32.zero)
                   (PTree.set behavior_actions._t'11 (Vint Int.zero)
                     (PTree.set behavior_actions._t'10 (Vptr bo oo)
                       (PTree.set behavior_actions._t'9 (Vptr bo oo) le))))
                  ! behavior_actions._t'9 = Some (Vptr bo oo)).
  { repeat (rewrite PTree.gso by fast_id_neq). rewrite PTree.gss. reflexivity. }
  peel_raw_s32_add Hce Ht9 18 2.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  rewrite (obj_field_ofs_add oo 20 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 20) with OBJ_FACE_ROLL_OFF in *.
  match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'12 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 1024) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hm; rewrite op_sem_mul_tfloat_tint in Hm; injection Hm as <- end.
  match goal with Hcast : sem_cast (Vsingle _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hcast; destruct (op_sem_cast_tfloat_tint _ _ _ Hcast) as (p & -> & Etoint);
    change (Float32.of_int (Int.repr 1024)) with f32_1024 in Etoint;
    rewrite f32_zero_mul_1024_to_int_zero in Etoint;
    injection Etoint as <- end.
  repeat split; try reflexivity; assumption.
Qed.

(* ======================================================================= *)
(* 3. `bhvJRBSlidingBox` (`behavior_actions.f_bhv_jrb_sliding_box_loop`)   *)
(* ======================================================================= *)

Definition s_sbox_vel_step : statement :=
  match behavior_actions.f_bhv_jrb_sliding_box_loop.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sv _)))))) => sv
  | _ => Sskip
  end.

Definition s_sbox_phase_step : statement :=
  match behavior_actions.f_bhv_jrb_sliding_box_loop.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence sp _))))))) => sp
  | _ => Sskip
  end.

Lemma s_sbox_vel_and_phase_pinned :
  sub_stmt s_sbox_vel_step behavior_actions.f_bhv_jrb_sliding_box_loop.(fn_body) /\
  sub_stmt s_sbox_phase_step behavior_actions.f_bhv_jrb_sliding_box_loop.(fn_body).
Proof.
  split.
  - cbv [s_sbox_vel_step behavior_actions.f_bhv_jrb_sliding_box_loop fn_body].
    do 6 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
  - cbv [s_sbox_phase_step behavior_actions.f_bhv_jrb_sliding_box_loop fn_body].
    do 7 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3a (`op_sbox_vel_step_bounded`)**:
    Executing `s_sbox_vel_step` from `behavior_actions.f_bhv_jrb_sliding_box_loop`
    stores `o->oJRBSlidingBoxUnkFC = Float32.mul s 20.0f` (`-20 <= B2R vel <= 20`)
    at offset `252`! *)
Theorem op_sbox_vel_step_bounded :
  forall ge le m bgcur bsin bo oo phase s t le' m' out,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge behavior_actions._gCurrentObject = Some bgcur ->
    Genv.find_symbol ge behavior_actions._gSineTable = Some bsin ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint phase) ->
    let idx := Int.shr (Int.zero_ext 16 phase) (Int.repr 4) in
    Mem.load Mfloat32 m bsin (4 * Int.signed idx) = Some (Vsingle s) ->
    is_finite 24 128 s = true ->
    (-1 <= B2R 24 128 s <= 1)%R ->
    exec_stmt function_entry2 ge empty_env le m s_sbox_vel_step t le' m' out ->
    t = E0 /\ out = Out_normal /\
    Mem.store Mfloat32 m bo (Ptrofs.unsigned oo + OBJ_UNKFC_OFF) (Vsingle (Float32.mul s f32_20)) = Some m' /\
    is_finite 24 128 (Float32.mul s f32_20) = true /\
    (-20 <= B2R 24 128 (Float32.mul s f32_20) <= 20)%R.
Proof.
  intros ge le m bgcur bsin bo oo phase s t le' m' out
         Hce Hsym_cur Hsym_sin Hcur Hoo Hphase idx Hsin Hfin Hs Hexec.
  cbv [s_sbox_vel_step behavior_actions.f_bhv_jrb_sliding_box_loop fn_body] in Hexec.
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht24 : (PTree.set behavior_actions._t'24 (Vptr bo oo)
                    (PTree.set behavior_actions._t'23 (Vptr bo oo) le)) ! behavior_actions._t'24 = Some (Vptr bo oo))
    by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht24 28.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 28 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 28) with OBJ_UNKF8_OFF in *.
  rewrite Hphase in *.
  match goal with E : Some (Vint phase) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tfloat) _ |- _ =>
    inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with He1 : eval_expr _ _ _ _ (Evar behavior_actions._gSineTable _) _ |- _ =>
    inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Evar behavior_actions._gSineTable _) _ _ _ |- _ =>
    inv Hl1; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
  rewrite Hsym_sin in *.
  match goal with E : Some bsin = Some _ |- _ => injection E as <- end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv He2; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'25 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with He4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ =>
    inv He4; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hcast : sem_cast _ _ tushort _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tushort in Hcast; injection Hcast as <- end.
  match goal with Hshr : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hshr; rewrite op_sem_shr_tushort_4 in Hshr; injection Hshr as <- end.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hadd; rewrite op_sem_add_array_int in Hadd;
    cbn [sizeof] in Hadd; injection Hadd as <- <- end.
  rewrite Ptrofs.add_zero_l in *.
  assert (Hidx_range : 0 <= Int.signed idx < 4096).
  { unfold idx.
    assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 phase) < 65536).
    { rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
      change (two_p 16) with 65536. apply Z_mod_lt. lia. }
    assert (Hsgn : Int.signed (Int.zero_ext 16 phase) = Int.unsigned (Int.zero_ext 16 phase)).
    { rewrite Int.signed_eq_unsigned by (unfold Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia). reflexivity. }
    unfold Int.shr.
    rewrite Hsgn, (Int.unsigned_repr 4) by (unfold Int.max_unsigned, Int.modulus, two_power_nat; simpl; lia).
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16.
    assert (Hdiv : 0 <= Int.unsigned (Int.zero_ext 16 phase) / 16 < 4096).
    { split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. }
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; simpl; lia).
    exact Hdiv. }
  assert (Hmul4 : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx)) = 4 * Int.signed idx).
  { unfold Ptrofs.of_ints, Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr 4) by (rewrite obj_ptrofs_max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr (Int.signed idx)) by (rewrite obj_ptrofs_max_unsigned; lia).
    apply Ptrofs.unsigned_repr. rewrite obj_ptrofs_max_unsigned; lia. }
  match goal with H : Mem.load Mfloat32 _ _ _ = Some _ |- _ => fold idx in H end. rewrite Hmul4, Hsin in *.
  match goal with E : Some (Vsingle s) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
  assert (Ht23 : (PTree.set behavior_actions._t'26 (Vsingle s)
                    (PTree.set behavior_actions._t'25 (Vint phase)
                      (PTree.set behavior_actions._t'24 (Vptr bo oo)
                        (PTree.set behavior_actions._t'23 (Vptr bo oo) le))))
                   ! behavior_actions._t'23 = Some (Vptr bo oo)).
  { repeat (rewrite PTree.gso by fast_id_neq). rewrite PTree.gss. reflexivity. }
  peel_raw_f32_c Hce Ht23 29.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  rewrite (obj_field_ofs_add oo 29 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 29) with OBJ_UNKFC_OFF in *.
  match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'26 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hm; rewrite op_sem_mul_tfloat_tfloat in Hm; injection Hm as <- end.
  match goal with Hcast : sem_cast (Vsingle _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite op_sem_cast_tfloat_tfloat in Hcast; injection Hcast as <- end.
  destruct (f32_mul_20_bounded s Hfin Hs) as (Hf20 & Hb20lo & Hb20hi).
  change (Float32.of_bits (Int.repr 1101004800)) with f32_20 in *.
  repeat split; try reflexivity; assumption.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3b (`op_sbox_phase_step_exact`)**:
    Executing `s_sbox_phase_step` advances `o->oJRBSlidingBoxUnkF8` (offset `248`)
    by exact **`Int.add phase (Int.repr 256)`** (period 256 in `u16`)! *)
Theorem op_sbox_phase_step_exact :
  forall ge le m bgcur bo oo phase t le' m' out,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge behavior_actions._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF8_OFF) = Some (Vint phase) ->
    exec_stmt function_entry2 ge empty_env le m s_sbox_phase_step t le' m' out ->
    t = E0 /\ out = Out_normal /\
    Mem.store Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF8_OFF)
      (Vint (Int.add phase (Int.repr 256))) = Some m'.
Proof.
  intros ge le m bgcur bo oo phase t le' m' out Hce Hsym_cur Hcur Hoo Hphase Hexec.
  cbv [s_sbox_phase_step behavior_actions.f_bhv_jrb_sliding_box_loop fn_body] in Hexec.
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht21 : (PTree.set behavior_actions._t'21 (Vptr bo oo)
                    (PTree.set behavior_actions._t'20 (Vptr bo oo) le)) ! behavior_actions._t'21 = Some (Vptr bo oo))
    by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht21 28.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 28 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 28) with OBJ_UNKF8_OFF in *.
  rewrite Hphase in *.
  match goal with E : Some (Vint phase) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
  assert (Ht20 : (PTree.set behavior_actions._t'22 (Vint phase)
                    (PTree.set behavior_actions._t'21 (Vptr bo oo)
                      (PTree.set behavior_actions._t'20 (Vptr bo oo) le)))
                   ! behavior_actions._t'20 = Some (Vptr bo oo)).
  { repeat (rewrite PTree.gso by fast_id_neq). rewrite PTree.gss. reflexivity. }
  peel_raw_s32_c Hce Ht20 28.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  rewrite (obj_field_ofs_add oo 28 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 28) with OBJ_UNKF8_OFF in *.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_actions._t'22 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 256) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite op_sem_add_tint in Ha; injection Ha as <- end.
  match goal with Hcast : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tint in Hcast; injection Hcast as <- end.
  repeat split; try reflexivity; assumption.
Qed.

(* ======================================================================= *)
(* 4. `bhvJRBFloatingPlatform` (`f_bhv_floating_platform_loop` & `_act_0`) *)
(* ======================================================================= *)

(** Exact substatement from `obj_behaviors.f_floating_platform_act_0`:
    the two self-tilt assignments inside `if (gMarioObject->platform == o)`:
      `o->oFaceAnglePitch = sp4 * 2; o->oFaceAngleRoll = (-sp6) * 2;` *)
Definition s_fplat_self_tilt_pitch : statement :=
  match obj_behaviors.f_floating_platform_act_0.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence sp _) _)))) _)) => sp
  | _ => Sskip
  end.

Definition s_fplat_self_tilt_roll : statement :=
  match obj_behaviors.f_floating_platform_act_0.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence sr _)) _)))) _)) => sr
  | _ => Sskip
  end.

Lemma s_fplat_self_tilt_pinned :
  sub_stmt s_fplat_self_tilt_pitch obj_behaviors.f_floating_platform_act_0.(fn_body) /\
  sub_stmt s_fplat_self_tilt_roll obj_behaviors.f_floating_platform_act_0.(fn_body).
Proof.
  split.
  - cbv [s_fplat_self_tilt_pitch obj_behaviors.f_floating_platform_act_0 fn_body].
    do 2 apply sub_seq_r. apply sub_seq_l. do 3 apply sub_seq_r. apply sub_if_t. apply sub_seq_l. apply sub_refl.
  - cbv [s_fplat_self_tilt_roll obj_behaviors.f_floating_platform_act_0 fn_body].
    do 2 apply sub_seq_r. apply sub_seq_l. do 3 apply sub_seq_r. apply sub_if_t. apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 4a (`op_fplat_self_tilt_exact_signs`)**:
    On the `gMarioObject->platform == gCurrentObject` branch of
    `obj_behaviors.f_floating_platform_act_0`:
    1. `s_fplat_self_tilt_pitch` writes exact **`o->oFaceAnglePitch = sp4 * 2`** (`+2 * lz`),
    2. `s_fplat_self_tilt_roll`  writes exact **`o->oFaceAngleRoll  = (-sp6) * 2`** (`-2 * lx`),
    operationally confirming the exact sign-flipped tilt law proved in
    `JRBDynamicMesh.floating_platform_self_tilt_overhang` (`ny_world < 0`)! *)
Theorem op_fplat_self_tilt_exact_signs :
  (forall ge le m bgcur bo oo sp4 t le' m' out,
     cenv_has_jrb_object (genv_cenv ge) ->
     Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
     Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
     Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
     le ! obj_behaviors._sp4 = Some (Vint sp4) ->
     exec_stmt function_entry2 ge empty_env le m s_fplat_self_tilt_pitch t le' m' out ->
     t = E0 /\ out = Out_normal /\
     Mem.store Mint32 m bo (Ptrofs.unsigned oo + OBJ_FACE_PITCH_OFF)
       (Vint (Int.mul sp4 (Int.repr 2))) = Some m') /\
  (forall ge le m bgcur bo oo sp6 t le' m' out,
     cenv_has_jrb_object (genv_cenv ge) ->
     Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
     Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
     Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
     le ! obj_behaviors._sp6 = Some (Vint sp6) ->
     exec_stmt function_entry2 ge empty_env le m s_fplat_self_tilt_roll t le' m' out ->
     t = E0 /\ out = Out_normal /\
     Mem.store Mint32 m bo (Ptrofs.unsigned oo + OBJ_FACE_ROLL_OFF)
       (Vint (Int.mul (Int.neg sp6) (Int.repr 2))) = Some m').
Proof.
  split.
  - intros ge le m bgcur bo oo sp4 t le' m' out Hce Hsym_cur Hcur Hoo Hsp4 Hexec.
    cbv [s_fplat_self_tilt_pitch obj_behaviors.f_floating_platform_act_0 fn_body] in Hexec.
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    peel_gcur Hsym_cur Hcur.
    match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
    assert (Ht46 : (PTree.set obj_behaviors._t'46 (Vptr bo oo) le) ! obj_behaviors._t'46 = Some (Vptr bo oo))
      by (rewrite PTree.gss; reflexivity).
    peel_raw_s32_add Hce Ht46 18 0.
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
    rewrite (obj_field_ofs_add oo 18 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 18) with OBJ_FACE_PITCH_OFF in *.
    match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._sp4 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite PTree.gso in * by fast_id_neq. rewrite Hsp4 in *.
    match goal with E : Some (Vint sp4) = Some _ |- _ => injection E as <- end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hm;
      first [ rewrite op_sem_mul_tshort_tint in Hm | rewrite op_sem_mul_tint in Hm ];
      injection Hm as <- end.
    match goal with Hcast : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tint in Hcast; injection Hcast as <- end.
    repeat split; try reflexivity; assumption.
  - intros ge le m bgcur bo oo sp6 t le' m' out Hce Hsym_cur Hcur Hoo Hsp6 Hexec.
    cbv [s_fplat_self_tilt_roll obj_behaviors.f_floating_platform_act_0 fn_body] in Hexec.
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    peel_gcur Hsym_cur Hcur.
    match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
    assert (Ht45 : (PTree.set obj_behaviors._t'45 (Vptr bo oo) le) ! obj_behaviors._t'45 = Some (Vptr bo oo))
      by (rewrite PTree.gss; reflexivity).
    peel_raw_s32_add Hce Ht45 18 2.
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
    rewrite (obj_field_ofs_add oo 20 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 20) with OBJ_FACE_ROLL_OFF in *.
    match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
      inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._sp6 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite PTree.gso in * by fast_id_neq. rewrite Hsp6 in *.
    match goal with E : Some (Vint sp6) = Some _ |- _ => injection E as <- end.
    match goal with Hn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hn; rewrite op_sem_neg_tshort in Hn; injection Hn as <- end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hm;
      first [ rewrite op_sem_mul_tshort_tint in Hm | rewrite op_sem_mul_tint in Hm ];
      injection Hm as <- end.
    match goal with Hcast : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hcast; rewrite op_sem_cast_tint_tint in Hcast; injection Hcast as <- end.
    repeat split; try reflexivity; assumption.
Qed.

(** Exact dispatch switch substatement from `obj_behaviors.f_bhv_floating_platform_loop`. *)
Definition s_fplat_loop_switch : statement :=
  match obj_behaviors.f_bhv_floating_platform_loop.(fn_body) with
  | Ssequence _ (Ssequence _ ssw) => ssw
  | _ => Sskip
  end.

Lemma s_fplat_loop_switch_pinned :
  sub_stmt s_fplat_loop_switch obj_behaviors.f_bhv_floating_platform_loop.(fn_body).
Proof.
  cbv [s_fplat_loop_switch obj_behaviors.f_bhv_floating_platform_loop fn_body].
  do 2 apply sub_seq_r. apply sub_refl.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 4b (`op_fplat_loop_action0_calls_act0`)**:
    When `o->oAction == 0` (offset `332`), executing `s_fplat_loop_switch` inside
    `f_bhv_floating_platform_loop` MUST call `obj_behaviors.f_floating_platform_act_0`! *)
Theorem op_fplat_loop_action0_calls_act0 :
  forall ge le m bgcur bo oo b_act0 t le' m' out,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
    Genv.find_symbol ge obj_behaviors._floating_platform_act_0 = Some b_act0 ->
    Genv.find_funct_ptr ge b_act0 = Some (Internal obj_behaviors.f_floating_platform_act_0) ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_ACTION_OFF) = Some (Vint Int.zero) ->
    exec_stmt function_entry2 ge empty_env le m s_fplat_loop_switch t le' m' out ->
    exists vres,
      out = Out_normal /\
      eval_funcall function_entry2 ge m (Internal obj_behaviors.f_floating_platform_act_0) nil t m' vres.
Proof.
  intros ge le m bgcur bo oo b_act0 t le' m' out
         Hce Hsym_cur Hsym_act0 Hfp_act0 Hcur Hoo Hact Hexec.
  cbv [s_fplat_loop_switch obj_behaviors.f_bhv_floating_platform_loop fn_body] in Hexec.
  inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht2 : (PTree.set obj_behaviors._t'2 (Vptr bo oo) le) ! obj_behaviors._t'2 = Some (Vptr bo oo))
    by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht2 49.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 49 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 49) with OBJ_ACTION_OFF in *.
  rewrite Hact in *.
  match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv H end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'3 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hs : sem_switch_arg (Vint Int.zero) _ = Some _ |- _ =>
    cbn [typeof sem_switch_arg] in Hs; injection Hs as <- end.
  reduce_switch.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) Sbreak) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) Sbreak) _ _ _ _ |- _ => inv H2 end ] end.
  - (* Case where Ssequence (Scall ... Sbreak) terminated with Out_normal — impossible since Sbreak returns Out_break *)
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) Sbreak) _ _ _ _ |- _ =>
      inv H2; [ match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; congruence end | ] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end.
  - (* Normal path: Scall executes, then Sbreak yields Out_break -> outcome_switch Out_break = Out_normal *)
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
    match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    match goal with He : eval_expr _ _ _ _ (Evar obj_behaviors._floating_platform_act_0 _) _ |- _ =>
      inv He; inv_deref_any end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar obj_behaviors._floating_platform_act_0 _) _ _ _ |- _ =>
      inv Hl; [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ] end.
    rewrite Hsym_act0 in *.
    match goal with E : Some b_act0 = Some _ |- _ => injection E as <- end.
    rewrite Genv.find_funct_find_funct_ptr in *.
    rewrite Hfp_act0 in *.
    match goal with E : Some (Internal _) = Some _ |- _ => injection E; intros; subst end.
    match goal with Hel : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel end.
    eexists. split; [ reflexivity | ].
    rewrite !E0_left, E0_right. eassumption.
  - (* Impossible: Scall cannot exit with out <> Out_normal *)
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end.
Qed.

(* ======================================================================= *)
(* 5. `bhvTreasureChestsJrb` — FULL `eval_funcall` on `f_bhv_treasure_chest_jrb_loop` *)
(* ======================================================================= *)

(** **FULL `eval_funcall` OPERATIONAL THEOREM 5a (`op_chest_jrb_loop_case0_incomplete_noop`)**:
    In ANY linked program `ge` with `cenv_has_jrb_object (genv_cenv ge)`,
    when `o->oAction = 0` (`rawData.asS32[49] = 0`) and `o->oTreasureChestUnkF4 <> 5`
    (`rawData.asS32[27] <> 5`, i.e., fewer than all 4 chests opened in exact sequence),
    executing the ENTIRE function `obj_behaviors.f_bhv_treasure_chest_jrb_loop`
    is a strict NO-OP (`t = E0 /\ m' = m /\ vres = Vundef`) — ZERO puzzle jingle,
    ZERO state transition, ZERO Star 3 spawn! *)
Theorem op_chest_jrb_loop_case0_incomplete_noop :
  forall ge m bgcur bo oo cnt t m' vres,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_ACTION_OFF) = Some (Vint Int.zero) ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_UNKF4_OFF) = Some (Vint cnt) ->
    Int.eq cnt (Int.repr 5) = false ->
    eval_funcall function_entry2 ge m (Internal obj_behaviors.f_bhv_treasure_chest_jrb_loop) nil t m' vres ->
    t = E0 /\ m' = m /\ vres = Vundef.
Proof.
  intros ge m bgcur bo oo cnt t m' vres Hce Hsym_cur Hcur Hoo Hact Hcnt Hne5 Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_params obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_return obj_behaviors.f_bhv_treasure_chest_jrb_loop) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [obj_behaviors.f_bhv_treasure_chest_jrb_loop fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht1 : (PTree.set obj_behaviors._t'1 (Vptr bo oo)
                   (create_undef_temps (fn_temps obj_behaviors.f_bhv_treasure_chest_jrb_loop)))
                  ! obj_behaviors._t'1 = Some (Vptr bo oo)) by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht1 49.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 49 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 49) with OBJ_ACTION_OFF in *.
  rewrite Hact in *.
  match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv H end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'2 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hs : sem_switch_arg (Vint Int.zero) _ = Some _ |- _ =>
    cbn [typeof sem_switch_arg] in Hs; injection Hs as <- end.
  reduce_switch.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ Sbreak) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ => inv H2 end ] end.
  - match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
      inv H2; [ match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; congruence end | congruence ] end.
  - (* Normal path: case 0 body evaluates condition = false -> Sskip -> Sbreak -> Out_normal *)
    match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    peel_gcur Hsym_cur Hcur.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
      inv He end.
    peel_raw_s32_top Hce obj_behaviors._t'6 27.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
    rewrite (obj_field_ofs_add oo 27 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 27) with OBJ_UNKF4_OFF in *.
    rewrite Hcnt in *.
    match goal with E : Some (Vint cnt) = Some _ |- _ => injection E as <- end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'7 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 5) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Heq : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Heq; rewrite op_sem_eq_tint in Heq; rewrite Hne5 in Heq; injection Heq as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      apply op_bool_val_of_bool_false in Hb; [ subst; cbn in * | reflexivity ] end.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    try match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    repeat split; try reflexivity; assumption.
  - (* Case where Ssequence before Sbreak exited with out <> Out_normal — impossible since cond is false -> Sskip *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    peel_gcur Hsym_cur Hcur.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
      inv He end.
    peel_raw_s32_top Hce obj_behaviors._t'6 27.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
    rewrite (obj_field_ofs_add oo 27 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 27) with OBJ_UNKF4_OFF in *.
    rewrite Hcnt in *.
    match goal with E : Some (Vint cnt) = Some _ |- _ => injection E as <- end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'7 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 5) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Heq : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Heq; rewrite op_sem_eq_tint in Heq; rewrite Hne5 in Heq; injection Heq as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      apply op_bool_val_of_bool_false in Hb; [ subst; cbn in * | reflexivity ] end.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end.
Qed.

(** **FULL `eval_funcall` OPERATIONAL THEOREM 5b (`op_chest_jrb_loop_case1_wait_timer_noop`)**:
    When `o->oAction = 1` (`rawData.asS32[49] = 1`) and `o->oTimer <> 60`
    (`rawData.asS32[51] <> 60`), executing the ENTIRE `f_bhv_treasure_chest_jrb_loop`
    is a strict NO-OP (`t = E0 /\ m' = m /\ vres = Vundef`) — operationally
    verifying the exact 60-frame post-Chest-4 Star 3 spawn delay used in
    `JRBTitleDemo` and `JRBDemoImpossibility`! *)
Theorem op_chest_jrb_loop_case1_wait_timer_noop :
  forall ge m bgcur bo oo tim t m' vres,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_ACTION_OFF) = Some (Vint Int.one) ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_TIMER_OFF) = Some (Vint tim) ->
    Int.eq tim (Int.repr 60) = false ->
    eval_funcall function_entry2 ge m (Internal obj_behaviors.f_bhv_treasure_chest_jrb_loop) nil t m' vres ->
    t = E0 /\ m' = m /\ vres = Vundef.
Proof.
  intros ge m bgcur bo oo tim t m' vres Hce Hsym_cur Hcur Hoo Hact Htim Hne60 Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_params obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_return obj_behaviors.f_bhv_treasure_chest_jrb_loop) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [obj_behaviors.f_bhv_treasure_chest_jrb_loop fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht1 : (PTree.set obj_behaviors._t'1 (Vptr bo oo)
                   (create_undef_temps (fn_temps obj_behaviors.f_bhv_treasure_chest_jrb_loop)))
                  ! obj_behaviors._t'1 = Some (Vptr bo oo)) by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht1 49.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 49 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 49) with OBJ_ACTION_OFF in *.
  rewrite Hact in *.
  match goal with E : Some (Vint Int.one) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv H end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'2 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hs : sem_switch_arg (Vint Int.one) _ = Some _ |- _ =>
    cbn [typeof sem_switch_arg] in Hs; injection Hs as <- end.
  reduce_switch.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ Sbreak) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ => inv H2 end ] end.
  - match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
      inv H2; [ match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; congruence end | congruence ] end.
  - match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    peel_gcur Hsym_cur Hcur.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
      inv He end.
    peel_raw_s32_top Hce obj_behaviors._t'3 51.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
    rewrite (obj_field_ofs_add oo 51 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 51) with OBJ_TIMER_OFF in *.
    rewrite Htim in *.
    match goal with E : Some (Vint tim) = Some _ |- _ => injection E as <- end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'4 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 60) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Heq : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Heq; rewrite op_sem_eq_tint in Heq; rewrite Hne60 in Heq; injection Heq as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      apply op_bool_val_of_bool_false in Hb; [ subst; cbn in * | reflexivity ] end.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    try match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    repeat split; try reflexivity; assumption.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    peel_gcur Hsym_cur Hcur.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end ] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
      inv He end.
    peel_raw_s32_top Hce obj_behaviors._t'3 51.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
    rewrite (obj_field_ofs_add oo 51 ltac:(lia) ltac:(lia)) in *.
    change (136 + 4 * 51) with OBJ_TIMER_OFF in *.
    rewrite Htim in *.
    match goal with E : Some (Vint tim) = Some _ |- _ => injection E as <- end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'4 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 60) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Heq : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Heq; rewrite op_sem_eq_tint in Heq; rewrite Hne60 in Heq; injection Heq as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      apply op_bool_val_of_bool_false in Hb; [ subst; cbn in * | reflexivity ] end.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end.
Qed.

(** **FULL `eval_funcall` OPERATIONAL THEOREM 5c (`op_chest_jrb_loop_case2_done_noop`)**:
    When `o->oAction = 2`, executing `f_bhv_treasure_chest_jrb_loop` is a strict NO-OP. *)
Theorem op_chest_jrb_loop_case2_done_noop :
  forall ge m bgcur bo oo t m' vres,
    cenv_has_jrb_object (genv_cenv ge) ->
    Genv.find_symbol ge obj_behaviors._gCurrentObject = Some bgcur ->
    Mem.load Mint32 m bgcur 0 = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_ACTION_OFF) = Some (Vint (Int.repr 2)) ->
    eval_funcall function_entry2 ge m (Internal obj_behaviors.f_bhv_treasure_chest_jrb_loop) nil t m' vres ->
    t = E0 /\ m' = m /\ vres = Vundef.
Proof.
  intros ge m bgcur bo oo t m' vres Hce Hsym_cur Hcur Hoo Hact Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_params obj_behaviors.f_bhv_treasure_chest_jrb_loop) with (@nil (ident * type)) in *.
  change (fn_return obj_behaviors.f_bhv_treasure_chest_jrb_loop) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [obj_behaviors.f_bhv_treasure_chest_jrb_loop fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  peel_gcur Hsym_cur Hcur.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    inv H; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end ] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ tint) _ |- _ =>
    inv He end.
  assert (Ht1 : (PTree.set obj_behaviors._t'1 (Vptr bo oo)
                   (create_undef_temps (fn_temps obj_behaviors.f_bhv_treasure_chest_jrb_loop)))
                  ! obj_behaviors._t'1 = Some (Vptr bo oo)) by (rewrite PTree.gss; reflexivity).
  peel_raw_s32_c Hce Ht1 49.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.
  rewrite (obj_field_ofs_add oo 49 ltac:(lia) ltac:(lia)) in *.
  change (136 + 4 * 49) with OBJ_ACTION_OFF in *.
  rewrite Hact in *.
  match goal with E : Some (Vint (Int.repr 2)) = Some _ |- _ => injection E as <- end.
  match goal with H : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv H end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'2 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hs : sem_switch_arg (Vint (Int.repr 2)) _ = Some _ |- _ =>
    cbn [typeof sem_switch_arg] in Hs; injection Hs as <- end.
  reduce_switch.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence Sbreak _) _ _ _ _ |- _ =>
    inv H; [ match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; congruence end | ] end.
  match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
  try match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  repeat split; try reflexivity; assumption.
Qed.

(* ======================================================================= *)
(* 6. `bhvTreasureChestBottom` (`f_bhv_treasure_chest_bottom_loop`)        *)
(* ======================================================================= *)

(** Extract the exact short-circuit facing/radius/order gate from `case 0` of
    `obj_behaviors.f_bhv_treasure_chest_bottom_loop` right after
    `obj_check_if_facing_toward_angle` sets `_t'1`. *)
Definition s_chest_bottom_facing_gate : statement :=
  match obj_behaviors.f_bhv_treasure_chest_bottom_loop.(fn_body) with
  | Ssequence
      (Ssequence _ (Ssequence _ (Sswitch _
        (LScons (Some 0)
          (Ssequence
            (Ssequence
              (Ssequence (Ssequence _ s_if1) s_if2)
              s_if3)
            Sbreak)
          _))))
      _ => Ssequence (Ssequence s_if1 s_if2) s_if3
  | _ => Sskip
  end.

Lemma s_chest_bottom_facing_gate_parts_pinned :
  match obj_behaviors.f_bhv_treasure_chest_bottom_loop.(fn_body) with
  | Ssequence
      (Ssequence _ (Ssequence _ (Sswitch _
        (LScons (Some 0)
          (Ssequence
            (Ssequence
              (Ssequence (Ssequence _ s_if1) s_if2)
              s_if3)
            Sbreak)
          _))))
      _ =>
      sub_stmt s_if1 obj_behaviors.f_bhv_treasure_chest_bottom_loop.(fn_body) /\
      sub_stmt s_if2 obj_behaviors.f_bhv_treasure_chest_bottom_loop.(fn_body) /\
      sub_stmt s_if3 obj_behaviors.f_bhv_treasure_chest_bottom_loop.(fn_body)
  | _ => False
  end.
Proof.
  cbv [obj_behaviors.f_bhv_treasure_chest_bottom_loop fn_body].
  repeat split.
  - apply sub_seq_l. do 2 apply sub_seq_r. apply sub_sw. apply sub_ls_hd.
    do 3 apply sub_seq_l. apply sub_seq_r. apply sub_refl.
  - apply sub_seq_l. do 2 apply sub_seq_r. apply sub_sw. apply sub_ls_hd.
    do 2 apply sub_seq_l. apply sub_seq_r. apply sub_refl.
  - apply sub_seq_l. do 2 apply sub_seq_r. apply sub_sw. apply sub_ls_hd.
    apply sub_seq_l. apply sub_seq_r. apply sub_refl.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 6 (`op_chest_bottom_wrong_facing_skips_open`)**:
    When `obj_check_if_facing_toward_angle(oMoveAngleYaw, gMarioObject->angle[1] + 0x8000, 0x3000)`
    returns `0` (`le ! _t'1 = Some (Vint Int.zero)`), executing the ENTIRE
    short-circuit chest-open/reset block `s_chest_bottom_facing_gate` from
    `obj_behaviors.f_bhv_treasure_chest_bottom_loop` leaves memory and trace
    completely UNCHANGED (`t = E0 /\ m' = m /\ out = Out_normal`) — zero chest
    increment, zero `oAction` change! *)
Theorem op_chest_bottom_wrong_facing_skips_open :
  forall ge le m t le' m' out,
    le ! obj_behaviors._t'1 = Some (Vint Int.zero) ->
    exec_stmt function_entry2 ge empty_env le m s_chest_bottom_facing_gate t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros ge le m t le' m' out Ht1 Hexec.
  cbv [s_chest_bottom_facing_gate obj_behaviors.f_bhv_treasure_chest_bottom_loop fn_body] in Hexec.
  (* Step 1: Ssequence (Ssequence s_if1 s_if2) s_if3 *)
  inv Hexec.
  - (* s_if1; s_if2 finished normally -> then s_if3 *)
    match goal with H12 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _) _ _ _ _ |- _ =>
      inv H12 end.
    + (* s_if1: _t'1 = 0 -> else branch sets _t'2 = 0 *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'1 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Ht1 in *.
      match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      (* s_if2: _t'2 = 0 -> else branch sets _t'4 = 0 *)
      match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'2 _) _ _) _ _ _ _ |- _ => inv H2 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'2 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hb : bool_val (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
        change (Int.repr 0) with Int.zero in Hb;
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs4 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'4 _) _ _ _ _ |- _ => inv Hs4 end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      (* s_if3: _t'4 = 0 -> else branch is Sskip! *)
      match goal with H3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'4 _) _ _) _ _ _ _ |- _ => inv H3 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'4 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hb : bool_val (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
        change (Int.repr 0) with Int.zero in Hb;
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      repeat split; reflexivity.
    + (* Impossible: s_if1 sets _t'2 = 0 (Out_normal), cannot exit with out <> Out_normal *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'1 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Ht1 in *.
      match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'2 _) _ _ _ _ |- _ => inv Hs2; congruence end.
  - (* Impossible: s_if1; s_if2 always returns Out_normal *)
    match goal with H12 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _) _ _ _ _ |- _ =>
      inv H12 end.
    + match goal with H1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'1 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Ht1 in *.
      match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'2 _) _ _) _ _ _ _ |- _ => inv H2 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'2 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hb : bool_val (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
        change (Int.repr 0) with Int.zero in Hb;
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs4 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'4 _) _ _ _ _ |- _ => inv Hs4; congruence end.
    + match goal with H1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar obj_behaviors._t'1 _) _ _) _ _ _ _ |- _ => inv H1 end.
      match goal with He : eval_expr _ _ _ _ (Etempvar obj_behaviors._t'1 _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Ht1 in *.
      match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E as <- end.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        apply op_bool_val_zero in Hb; [ subst; cbn in * | reflexivity ] end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset obj_behaviors._t'2 _) _ _ _ _ |- _ => inv Hs2; congruence end.
Qed.

(* ======================================================================= *)
(* 7. Master Export Certificate Connecting Operational Clight to Stage 2B/D*)
(* ======================================================================= *)

Definition op_jrb_objects_certified :=
  ( jrb_linked_core_has_jrb_object_cenv,
    jrb_linked_core_resolves_all_5_behaviors,
    s_ship3_set_pitch_pinned,
    s_ship3_set_roll_pinned,
    ship3_loop_never_writes_roll_phase,
    op_ship3_set_pitch_bounded,
    op_ship3_set_roll_zero,
    s_sbox_vel_and_phase_pinned,
    op_sbox_vel_step_bounded,
    op_sbox_phase_step_exact,
    s_fplat_self_tilt_pinned,
    op_fplat_self_tilt_exact_signs,
    s_fplat_loop_switch_pinned,
    op_fplat_loop_action0_calls_act0,
    op_chest_jrb_loop_case0_incomplete_noop,
    op_chest_jrb_loop_case1_wait_timer_noop,
    op_chest_jrb_loop_case2_done_noop,
    s_chest_bottom_facing_gate_parts_pinned,
    op_chest_bottom_wrong_facing_skips_open,
    JRBDynamicMesh.jrb_dynamic_mesh_certified,
    JRBDemoImpossibility.jrb_demo_impossibility_certified ).
