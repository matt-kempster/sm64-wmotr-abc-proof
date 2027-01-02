(* ======================================================================= *)
(* OpGSineTable.v — Verbatim `math_util.v_gSineTable` Resolution,          *)
(* `Genv.init_mem` Soundness, and Exact IEEE-754 Verification of ALL       *)
(* 5,120 Entries Directly from `-DVERSION_JP=1` CompCert Clight.           *)
(*                                                                         *)
(* Proves directly inside Coq (ZERO Admitted, ZERO custom axioms):         *)
(*   1. `jrb_linked_core_resolves_gSineTable`: verbatim `v_gSineTable`     *)
(*      in `globalenv lp` for every `jrb_linked_core lp`.                  *)
(*   2. `init_mem_gSineTable_intact`: `Genv.init_mem` loads every entry    *)
(*      `0 <= k < 5120` as `Mfloat32` at offset `4 * k`.                   *)
(*   3. `gSineTable_all_in_unit_interval`: ALL 5,120 entries are finite    *)
(*      IEEE-754 `float32` values with `-1 <= B2R s <= 1`, and entry `0`   *)
(*      is exact `Float32.zero`.                                           *)
(*   4. `gSineTable_ship3_pitch_trig_bounds`: for EVERY `p ∈ [-1024,1024]`,*)
(*      letting `idx = (u16)p >> 4`, `gSineTable[idx] ∈ [-981/10000,       *)
(*      +981/10000]` and `gSineTable[1024 + idx] ∈ [9951/10000, 1]`.       *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Ctypes Clight Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop
  IEEE754.Binary.
From SM64.Generated Require behavior_actions math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore.

Import ListNotations.
Local Open Scope Z_scope.

Lemma ship3_sine_ident_eq : behavior_actions._gSineTable = math_util._gSineTable.
Proof. reflexivity. Qed.

Theorem jrb_linked_core_resolves_gSineTable :
  forall lp,
    jrb_linked_core lp ->
    exists bsin,
      Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin /\
      Genv.find_def (globalenv lp) bsin = Some (Gvar math_util.v_gSineTable).
Proof.
  intros lp Hcore.
  eapply JRBLinkCore.linkorder_resolves_gvar_definite.
  - exact (jrb_core_LO_math_util lp Hcore).
  - vm_cast_no_check (eq_refl (Some (@Gvar fundef type math_util.v_gSineTable))).
  - reflexivity.
Qed.

(** Runtime memory predicate: `bsin` holds the exact 5,120 IEEE-754 `float32`
    entries of `math_util.v_gSineTable`. *)
Definition gSineTable_intact (m : mem) (bsin : block) : Prop :=
  forall k s,
    0 <= k < 5120 ->
    nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k) = Some (Init_float32 s) ->
    Mem.load Mfloat32 m bsin (4 * k) = Some (Vsingle s).

Lemma gSineTable_intact_unchanged :
  forall m m' bsin,
    Mem.unchanged_on (fun b _ => b = bsin) m m' ->
    gSineTable_intact m bsin ->
    gSineTable_intact m' bsin.
Proof.
  intros m m' bsin Hu Hi k s Hk Hnth.
  eapply Mem.load_unchanged_on; [exact Hu | intros ? _; reflexivity | exact (Hi k s Hk Hnth)].
Qed.

Lemma load_store_init_data_f32_nth :
  forall F V (ge : Genv.t F V) m b base l,
    forallb (fun d => match d with Init_float32 _ => true | _ => false end) l = true ->
    Genv.load_store_init_data ge m b base l ->
    forall n s,
      nth_error l n = Some (Init_float32 s) ->
      Mem.load Mfloat32 m b (base + 4 * Z.of_nat n) = Some (Vsingle s).
Proof.
  intros F V ge m b base l. revert base.
  induction l as [| d l' IH]; intros base Hall Hls n s Hnth.
  - destruct n; discriminate Hnth.
  - destruct d; cbn [forallb] in Hall; try discriminate Hall.
    cbn [Genv.load_store_init_data] in Hls; destruct Hls as [Hld Hrest].
    destruct n as [| n'].
    + cbn [nth_error] in Hnth; injection Hnth as <-.
      replace (base + 4 * Z.of_nat 0) with base by lia; exact Hld.
    + cbn [nth_error] in Hnth.
      pose proof (IH (base + 4) Hall Hrest n' s Hnth) as Hrec.
      replace (base + 4 * Z.of_nat (S n')) with (base + 4 + 4 * Z.of_nat n') by lia.
      exact Hrec.
Qed.

Lemma gSineTable_all_init_f32 :
  forallb (fun d => match d with Init_float32 _ => true | _ => false end)
    (gvar_init math_util.v_gSineTable) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem init_mem_gSineTable_intact :
  forall lp m0 bsin,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    Genv.init_mem (program_of_program lp) = Some m0 ->
    gSineTable_intact m0 bsin.
Proof.
  intros lp m0 bsin Hcore Hsym Hinit.
  destruct (jrb_linked_core_resolves_gSineTable lp Hcore) as (bsin' & Hsym' & Hdef').
  rewrite Hsym in Hsym'; injection Hsym' as <-.
  assert (Hvi : Genv.find_var_info (Genv.globalenv (program_of_program lp)) bsin = Some math_util.v_gSineTable).
  { unfold Genv.find_var_info. exact (eq_trans (f_equal (fun o => match o with Some (Gvar v) => Some v | _ => None end) Hdef') eq_refl). }
  destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (_ & _ & Hls & _).
  specialize (Hls eq_refl).
  intros k s Hk Hnth.
  pose proof (load_store_init_data_f32_nth _ _ _ _ _ _ _ gSineTable_all_init_f32 Hls (Z.to_nat k) s Hnth) as Hld.
  rewrite Z2Nat.id in Hld by lia.
  replace (4 * k) with (0 + 4 * k) by lia; exact Hld.
Qed.

(** Exact integer-arithmetic checker for `is_finite 24 128 f = true` and
    `IZR lo_num / IZR den <= B2R 24 128 f <= IZR hi_num / IZR den` (`den > 0`). *)
Definition f32_in_rat_bounds (f : float32) (lo_num hi_num den : Z) : bool :=
  match B2FF 24 128 f with
  | F754_zero _ => (lo_num <=? 0) && (0 <=? hi_num)
  | F754_finite s m e =>
      let M := cond_Zopp s (Z.pos m) in
      if 0 <=? e then
        let lhs := Z.shiftl (M * den) e in
        (lo_num <=? lhs) && (lhs <=? hi_num)
      else
        let k := - e in
        let lhs := M * den in
        (Z.shiftl lo_num k <=? lhs) && (lhs <=? Z.shiftl hi_num k)
  | _ => false
  end.

Lemma f32_in_rat_bounds_sound :
  forall f lo_num hi_num den,
    0 < den ->
    f32_in_rat_bounds f lo_num hi_num den = true ->
    is_finite 24 128 f = true /\
    (IZR lo_num / IZR den <= B2R 24 128 f <= IZR hi_num / IZR den)%R.
Proof.
  intros f lo_num hi_num den Hden Hchk.
  assert (HdenR : (0 < IZR den)%R) by (apply IZR_lt; lia).
  assert (Hinvd : (0 < / IZR den)%R) by (apply Rinv_0_lt_compat; exact HdenR).
  unfold f32_in_rat_bounds in Hchk.
  destruct f as [s | s | s pl Hnan | s m e H] eqn:Ef;
    cbn [B2FF] in Hchk; try discriminate Hchk.
  - (* Zero *)
    apply andb_true_iff in Hchk; destruct Hchk as [Hlo Hhi].
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    split; [reflexivity |].
    cbn [B2R].
    assert (HloR : (IZR lo_num <= 0)%R) by (apply IZR_le; lia).
    assert (HhiR : (0 <= IZR hi_num)%R) by (apply IZR_le; lia).
    unfold Rdiv; nra.
  - (* Finite *)
    split; [reflexivity |].
    cbn [B2R]; unfold F2R; cbn [Fnum Fexp].
    set (M := cond_Zopp s (Z.pos m)) in *.
    destruct (0 <=? e) eqn:He.
    + apply Z.leb_le in He.
      apply andb_true_iff in Hchk; destruct Hchk as [Hlo Hhi].
      apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
      rewrite Z.shiftl_mul_pow2 in Hlo, Hhi by lia.
      assert (Hbp : bpow radix2 e = IZR (2 ^ e))
        by (rewrite <- IZR_Zpower by lia; reflexivity).
      rewrite Hbp.
      apply IZR_le in Hlo; apply IZR_le in Hhi; rewrite !mult_IZR in Hlo, Hhi.
      replace (IZR M * IZR (2 ^ e))%R
        with ((IZR M * IZR den * IZR (2 ^ e)) * / IZR den)%R by (field; lra).
      unfold Rdiv; split; apply Rmult_le_compat_r; lra.
    + apply Z.leb_gt in He.
      apply andb_true_iff in Hchk; destruct Hchk as [Hlo Hhi].
      apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
      rewrite Z.shiftl_mul_pow2 in Hlo, Hhi by lia.
      assert (Hbp : bpow radix2 e = (/ IZR (2 ^ (- e)))%R).
      { replace (IZR (2 ^ (- e))) with (bpow radix2 (- e)) by (rewrite <- IZR_Zpower by lia; reflexivity).
        rewrite <- bpow_opp; f_equal; lia. }
      assert (Hpow_pos : (0 < IZR (2 ^ (- e)))%R)
        by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
      assert (Hinvp : (0 < / IZR (2 ^ (- e)))%R)
        by (apply Rinv_0_lt_compat; exact Hpow_pos).
      rewrite Hbp.
      apply IZR_le in Hlo; apply IZR_le in Hhi; rewrite !mult_IZR in Hlo, Hhi.
      replace (IZR M * / IZR (2 ^ (- e)))%R
        with ((IZR M * IZR den) * (/ IZR den * / IZR (2 ^ (- e))))%R by (field; lra).
      replace (IZR lo_num / IZR den)%R
        with ((IZR lo_num * IZR (2 ^ (- e))) * (/ IZR den * / IZR (2 ^ (- e))))%R by (field; lra).
      replace (IZR hi_num / IZR den)%R
        with ((IZR hi_num * IZR (2 ^ (- e))) * (/ IZR den * / IZR (2 ^ (- e))))%R by (field; lra).
      assert (Hpp : (0 <= / IZR den * / IZR (2 ^ (- e)))%R) by nra.
      split; apply Rmult_le_compat_r; lra.
Qed.

Definition init_f32_in_bounds (lo_num hi_num den : Z) (d : init_data) : bool :=
  match d with
  | Init_float32 f => f32_in_rat_bounds f lo_num hi_num den
  | _ => false
  end.

Lemma gSineTable_length :
  Z.of_nat (length (gvar_init math_util.v_gSineTable)) = 5120.
Proof. vm_cast_no_check (eq_refl 5120). Qed.

Lemma gSineTable_entry0_zero :
  nth_error (gvar_init math_util.v_gSineTable) 0 = Some (Init_float32 Float32.zero).
Proof. vm_cast_no_check (eq_refl (Some (Init_float32 Float32.zero))). Qed.

Lemma gSineTable_all_unit_chk :
  forallb (init_f32_in_bounds (-1) 1 1) (gvar_init math_util.v_gSineTable) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem gSineTable_all_in_unit_interval :
  forall k,
    0 <= k < 5120 ->
    exists s,
      nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k) = Some (Init_float32 s) /\
      is_finite 24 128 s = true /\
      (-1 <= B2R 24 128 s <= 1)%R.
Proof.
  intros k Hk.
  assert (Hlt : (Z.to_nat k < length (gvar_init math_util.v_gSineTable))%nat)
    by (pose proof gSineTable_length; lia).
  destruct (nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k)) as [d |] eqn:Hnth;
    [| apply nth_error_None in Hnth; lia].
  pose proof (proj1 (forallb_forall _ _) gSineTable_all_unit_chk d (nth_error_In _ _ Hnth)) as Hc.
  destruct d; cbn [init_f32_in_bounds] in Hc; try discriminate Hc.
  destruct (f32_in_rat_bounds_sound f (-1) 1 1 ltac:(lia) Hc) as [Hfin Hbnd].
  exists f; split; [reflexivity | split; [exact Hfin |]].
  replace (IZR (-1)) with (-1)%R in Hbnd by reflexivity;
    replace (IZR 1) with 1%R in Hbnd by reflexivity; lra.
Qed.

Definition check_range_b (f : Z -> bool) (start : Z) (cnt : nat) : bool :=
  forallb f (map (fun n => start + Z.of_nat n) (seq 0 cnt)).

Lemma check_range_b_sound :
  forall f start cnt k,
    check_range_b f start cnt = true ->
    start <= k < start + Z.of_nat cnt ->
    f k = true.
Proof.
  intros f start cnt k Hchk Hk.
  unfold check_range_b in Hchk.
  apply (proj1 (forallb_forall _ _) Hchk).
  apply in_map_iff; exists (Z.to_nat (k - start)); split; [lia | apply in_seq; lia].
Qed.

Definition ship3_trig_idx_ok (idx : Z) : bool :=
  match nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat idx),
        nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (1024 + idx)) with
  | Some dsin, Some dcos =>
      init_f32_in_bounds (-981) 981 10000 dsin &&
      init_f32_in_bounds 9951 10000 10000 dcos
  | _, _ => false
  end.

Lemma ship3_trig_idx_pos_ok : check_range_b ship3_trig_idx_ok 0 65 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma ship3_trig_idx_neg_ok : check_range_b ship3_trig_idx_ok 4032 64 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma ship3_pitch_idx_range :
  forall p : Z,
    -1024 <= p <= 1024 ->
    let idx := Int.signed (Int.shr (Int.zero_ext 16 (Int.repr p)) (Int.repr 4)) in
    (0 <= idx < 65 \/ 4032 <= idx < 4096).
Proof.
  intros p Hp idx. unfold idx.
  assert (Hz : Int.unsigned (Int.zero_ext 16 (Int.repr p)) = (p mod 65536)).
  { rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
    change (two_p 16) with 65536.
    rewrite Int.unsigned_repr_eq.
    change Int.modulus with (65536 * 65536).
    rewrite Z.rem_mul_r by lia.
    replace (p mod 65536 + 65536 * ((p / 65536) mod 65536)) with (p mod 65536 + ((p / 65536) mod 65536) * 65536) by lia.
    rewrite Z_mod_plus_full, Zmod_mod; reflexivity. }
  assert (Hmod : (0 <= p <= 1024 /\ p mod 65536 = p) \/ (-1024 <= p < 0 /\ p mod 65536 = p + 65536)).
  { destruct (Z_le_gt_dec 0 p).
    - left; split; [lia | apply Z.mod_small; lia].
    - right; split; [lia | rewrite <- (Z_mod_plus_full p 1 65536); apply Z.mod_small; lia]. }
  assert (Hlu : 0 <= Int.unsigned (Int.zero_ext 16 (Int.repr p)) < 65536) by (rewrite Hz; lia).
  unfold Int.shr.
  rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 (Int.repr p)))
    by (unfold Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; cbn; lia).
  rewrite (Int.unsigned_repr 4) by (unfold Int.max_unsigned, Int.modulus, two_power_nat; cbn; lia).
  rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 4) with 16; rewrite Hz.
  destruct Hmod as [[H1 E1] | [H1 E1]]; rewrite E1.
  - assert (Hd : 0 <= p / 16 < 65) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; cbn; lia).
    left; exact Hd.
  - assert (Hd : 4032 <= (p + 65536) / 16 < 4096)
      by (split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, Int.half_modulus, Int.modulus, two_power_nat; cbn; lia).
    right; exact Hd.
Qed.

Theorem gSineTable_ship3_pitch_trig_bounds :
  forall p : Z,
    -1024 <= p <= 1024 ->
    let idx := Int.signed (Int.shr (Int.zero_ext 16 (Int.repr p)) (Int.repr 4)) in
    exists sin_f cos_f,
      0 <= idx < 4096 /\
      nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat idx) = Some (Init_float32 sin_f) /\
      nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (1024 + idx)) = Some (Init_float32 cos_f) /\
      is_finite 24 128 sin_f = true /\
      is_finite 24 128 cos_f = true /\
      (- (981 / 10000) <= B2R 24 128 sin_f <= 981 / 10000)%R /\
      (9951 / 10000 <= B2R 24 128 cos_f <= 1)%R.
Proof.
  intros p Hp idx.
  pose proof (ship3_pitch_idx_range p Hp) as Hr. fold idx in Hr.
  assert (Hok : ship3_trig_idx_ok idx = true).
  { destruct Hr as [H1 | H2].
    - eapply check_range_b_sound; [exact ship3_trig_idx_pos_ok | cbn; lia].
    - eapply check_range_b_sound; [exact ship3_trig_idx_neg_ok | cbn; lia]. }
  unfold ship3_trig_idx_ok in Hok.
  destruct (nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat idx)) as [dsin |] eqn:Es; try discriminate.
  destruct (nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (1024 + idx))) as [dcos |] eqn:Ec; try discriminate.
  apply andb_true_iff in Hok; destruct Hok as [Hsin Hcos].
  destruct dsin; cbn [init_f32_in_bounds] in Hsin; try discriminate.
  destruct dcos; cbn [init_f32_in_bounds] in Hcos; try discriminate.
  destruct (f32_in_rat_bounds_sound f (-981) 981 10000 ltac:(lia) Hsin) as [Hfs Hbs].
  destruct (f32_in_rat_bounds_sound f0 9951 10000 10000 ltac:(lia) Hcos) as [Hfc Hbc].
  cbv zeta in Hr; destruct Hbs, Hbc; exists f, f0; repeat split;
    first [reflexivity | exact Hfs | exact Hfc | lia | lra].
Qed.
