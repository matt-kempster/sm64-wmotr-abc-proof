(* ======================================================================= *)
(*  OpTopMarioInputs0xA.v                                                  *)
(*                                                                         *)
(*  Stub #4 (`Remaining_4_UpdateMarioInputs_Hardware0xA_And_Hazards`,      *)
(*  board #391/#392/#393/#394) operational audit & Clight discharge:       *)
(*                                                                         *)
(*    1. Exact 32-bit CompCert struct field offsets (`vm_compute`):        *)
(*       - `MarioState._input = 2`, `_flags = 4`, `_action = 12`,          *)
(*         `_framesSinceA = 40`, `_framesSinceB = 41`, `_usedObj = 128`,   *)
(*         `_marioObj = 136`, `_controller = 156` (NOT 128!).              *)
(*       - `Object._rawData = 136` => `oInteractStatus` (`asS32[43]`)      *)
(*         sits at byte offset `136 + 4 * 43 = 308`.                       *)
(*                                                                         *)
(*    2. Exact AST audit of `mario.f_update_mario_inputs` and all 5 of     *)
(*       its callees (`vm_compute`):                                       *)
(*       - Resets `m->input = 0` before calling any helper.                *)
(*       - Callees: `{update_mario_button_inputs,                          *)
(*         update_mario_joystick_inputs, update_mario_geometry_inputs,     *)
(*         debug_print_speed_action_normal, stub_mario_step_1}`.           *)
(*       - `stub_mario_step_1` is `External (EF_external ...)` (JP no-op). *)
(*       - Every `m->input |= k` across all 5 functions is in              *)
(*         `{1,4,8,16,32,64,512,8192,16384,32768}` (ALL disjoint from      *)
(*         `1410 = 130 | 1280 = 0x0582`) except the 4 gated bits:          *)
(*         `2` & `128` (`update_mario_button_inputs`),                     *)
(*         `256` (`update_mario_geometry_inputs`, `find_poison_gas_level`),*)
(*         `1024` (`update_mario_inputs`, `oInteractStatus & 0x13`).       *)
(*                                                                         *)
(*    3. `ClightBigstep` `eval_funcall` soundness for                      *)
(*       `mario.f_update_mario_button_inputs` under hardware 0xA           *)
(*       (`bp & 32768 = 0`, `bd & 32768 = 0`, `bm@156 = Vptr bc oc`)       *)
(*       plus `zero_ext 16 (inp | k)` preservation of `inp & 1410 = 0`     *)
(*       for all 10 non-A, non-hazard input bits.                          *)
(*                                                                         *)
(*    4. Reuses `OpClightMarioInputs` (32-TU input exclusivity, JRB Area 1 *)
(*       water boxes `[0;1;51]` zero poison gas, `find_poison_gas_level`   *)
(*       guards, `INPUT_STOMPED` guard `oInteractStatus & 0x13`).          *)
(*                                                                         *)
(*    Honest spec note (#392/#393/#394): `UpdateMarioInputs0xAHyp` in      *)
(*    `JRBTopAssembly.v` needs the 3 missing preconditions (crs=3,         *)
(*    `oInteractStatus & 19 = 0`, `gEnvironmentRegions` 0-poison-gas) and  *)
(*    `bm@156` instead of `bm@128` for `MarioState._controller`.           *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia String.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario surface_collision.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge OpClightMarioInputs.

Local Open Scope Z_scope.
Local Opaque mario.prog prog_comp_env.

(* ----------------------------------------------------------------------- *)
(* 1. Exact 32-bit CompCert Struct Offsets                                 *)
(* ----------------------------------------------------------------------- *)

Lemma tmi_mario_state_offsets_exact :
  field_offset_of mario_ce mario._MarioState mario._input = Some 2 /\
  field_offset_of mario_ce mario._MarioState mario._flags = Some 4 /\
  field_offset_of mario_ce mario._MarioState mario._action = Some 12 /\
  field_offset_of mario_ce mario._MarioState mario._framesSinceA = Some 40 /\
  field_offset_of mario_ce mario._MarioState mario._framesSinceB = Some 41 /\
  field_offset_of mario_ce mario._MarioState mario._usedObj = Some 128 /\
  field_offset_of mario_ce mario._MarioState mario._marioObj = Some 136 /\
  field_offset_of mario_ce mario._MarioState mario._controller = Some 156 /\
  field_offset_of mario_ce mario._MarioState mario._controller <> Some 128.
Proof.
  repeat split; vm_compute; (reflexivity || discriminate).
Qed.

Lemma tmi_object_interact_status_offset_exact :
  field_offset_of mario_ce mario._Object mario._rawData = Some 136 /\
  136 + 4 * 43 = 308.
Proof.
  split; [vm_compute; reflexivity | lia].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Bitmask Arithmetic for `1410 = 130 | 1280`                     *)
(* ----------------------------------------------------------------------- *)

Definition TMI_MASK_0xA : Z := 130.        (* 0x0082 = INPUT_A_DOWN | INPUT_A_PRESSED *)
Definition TMI_MASK_HAZARD : Z := 1280.    (* 0x0500 = INPUT_IN_POISON_GAS | INPUT_STOMPED *)
Definition TMI_MASK_ALL : Z := 1410.       (* 0x0582 = 130 | 1280 *)

Definition tmi_safe_input_bits : list Z :=
  [1; 4; 8; 16; 32; 64; 512; 8192; 16384; 32768].

Lemma tmi_masks_match_constants :
  TMI_MASK_0xA = TRUE_INPUT_0xA_MASK_Z /\
  TMI_MASK_HAZARD = Z.lor TRUE_INPUT_IN_POISON_GAS TRUE_INPUT_STOMPED /\
  TMI_MASK_ALL = Z.lor TMI_MASK_0xA TMI_MASK_HAZARD.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Lemma tmi_safe_bits_disjoint_from_1410 :
  forallb (fun k => Z.eqb (Z.land k TMI_MASK_ALL) 0) tmi_safe_input_bits = true.
Proof. vm_compute; reflexivity. Qed.

Lemma tmi_zero_split_130_1280 :
  forall inp : int,
    Int.and inp (Int.repr TMI_MASK_ALL) = Int.zero <->
    Int.and inp (Int.repr TMI_MASK_0xA) = Int.zero /\
    Int.and inp (Int.repr TMI_MASK_HAZARD) = Int.zero.
Proof.
  intro inp; split.
  - intro Hall; split; apply Int.same_bits_eq; intros i Hi;
      rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr by exact Hi;
      pose proof (f_equal (fun x => Int.testbit x i) Hall) as Hb;
      cbn in Hb; rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi.
    + destruct (Int.testbit inp i) eqn:Hti; cbn in *; [| reflexivity].
      destruct (Z.testbit TMI_MASK_0xA i) eqn:Ht; [| reflexivity].
      assert (Himpl : Z.testbit TMI_MASK_ALL i = true).
      { assert (Hz : Z.testbit (Z.lor TMI_MASK_0xA TMI_MASK_HAZARD) i = true)
          by (rewrite Z.lor_spec; apply Bool.orb_true_iff; left; exact Ht).
        exact Hz. }
      rewrite Himpl in Hb; discriminate.
    + destruct (Int.testbit inp i) eqn:Hti; cbn in *; [| reflexivity].
      destruct (Z.testbit TMI_MASK_HAZARD i) eqn:Ht; [| reflexivity].
      assert (Himpl : Z.testbit TMI_MASK_ALL i = true).
      { assert (Hz : Z.testbit (Z.lor TMI_MASK_0xA TMI_MASK_HAZARD) i = true)
          by (rewrite Z.lor_spec; apply Bool.orb_true_iff; right; exact Ht).
        exact Hz. }
      rewrite Himpl in Hb; discriminate.
  - intros [HA HH]; apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr by exact Hi.
    assert (HbA : andb (Int.testbit inp i) (Z.testbit TMI_MASK_0xA i) = false).
    { pose proof (f_equal (fun x => Int.testbit x i) HA) as Hb; cbn in Hb;
        rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi; exact Hb. }
    assert (HbH : andb (Int.testbit inp i) (Z.testbit TMI_MASK_HAZARD i) = false).
    { pose proof (f_equal (fun x => Int.testbit x i) HH) as Hb; cbn in Hb;
        rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi; exact Hb. }
    change TMI_MASK_ALL with (Z.lor TMI_MASK_0xA TMI_MASK_HAZARD).
    rewrite Z.lor_spec, Bool.andb_orb_distrib_r, HbA, HbH; reflexivity.
Qed.

Lemma tmi_or_safe_bit_preserves_1410_zero :
  forall (inp : int) (k : Z),
    Int.and inp (Int.repr TMI_MASK_ALL) = Int.zero ->
    In k tmi_safe_input_bits ->
    Int.and (Int.zero_ext 16 (Int.or inp (Int.repr k))) (Int.repr TMI_MASK_ALL) = Int.zero.
Proof.
  intros inp k Hz Hk.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, Int.bits_zero, Int.bits_zero_ext, Int.testbit_repr by (exact Hi || lia).
  destruct (zlt i 16) as [Hlt | Hge]; [| cbn; reflexivity].
  rewrite Int.bits_or, Int.testbit_repr by (exact Hi || lia).
  assert (Hbi : andb (Int.testbit inp i) (Z.testbit TMI_MASK_ALL i) = false).
  { pose proof (f_equal (fun x => Int.testbit x i) Hz) as Hb; cbn in Hb;
      rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi; exact Hb. }
  assert (Hdk : Z.land k TMI_MASK_ALL = 0).
  { pose proof tmi_safe_bits_disjoint_from_1410 as Hall.
    rewrite forallb_forall in Hall.
    apply Z.eqb_eq; exact (Hall k Hk). }
  assert (Hbk : andb (Z.testbit k i) (Z.testbit TMI_MASK_ALL i) = false).
  { pose proof (f_equal (fun z => Z.testbit z i) Hdk) as Hb.
    cbv beta in Hb.
    rewrite Z.land_spec, Z.bits_0 in Hb; exact Hb. }
  rewrite Bool.andb_orb_distrib_l, Hbi, Hbk; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact AST Audit of `mario.f_update_mario_inputs` & Callees           *)
(* ----------------------------------------------------------------------- *)

Fixpoint tmi_collect_callees (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      tmi_collect_callees s1 ++ tmi_collect_callees s2
  | Slabel _ s1 => tmi_collect_callees s1
  | _ => []
  end.

Fixpoint tmi_collect_input_ors (s : statement) : list Z :=
  match s with
  | Sassign lhs (Ebinop Oor _ (Econst_int n _) _) =>
      if is_ms_input_lval lhs then [Int.unsigned n] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      tmi_collect_input_ors s1 ++ tmi_collect_input_ors s2
  | Slabel _ s1 => tmi_collect_input_ors s1
  | _ => []
  end.

Definition tmi_starts_with_input_zero (s : statement) : bool :=
  match s with
  | Ssequence (Sassign _ _) (Ssequence (Sassign lhs (Econst_int n _)) _) =>
      is_ms_input_lval lhs && Z.eqb (Int.unsigned n) 0
  | _ => false
  end.

Lemma tmi_update_mario_inputs_resets_zero_first :
  tmi_starts_with_input_zero (fn_body mario.f_update_mario_inputs) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma tmi_update_mario_inputs_callees_exact :
  tmi_collect_callees (fn_body mario.f_update_mario_inputs) =
    [mario._update_mario_button_inputs;
     mario._update_mario_joystick_inputs;
     mario._update_mario_geometry_inputs;
     mario._debug_print_speed_action_normal;
     mario._stub_mario_step_1].
Proof. vm_compute; reflexivity. Qed.

Lemma tmi_all_5_input_or_masks_exact :
  tmi_collect_input_ors (fn_body mario.f_update_mario_inputs) = [16; 32; 1024] /\
  tmi_collect_input_ors (fn_body mario.f_update_mario_button_inputs) = [2; 128; 8192; 16384; 32768] /\
  tmi_collect_input_ors (fn_body mario.f_update_mario_joystick_inputs) = [1] /\
  tmi_collect_input_ors (fn_body mario.f_update_mario_geometry_inputs) = [8; 64; 4; 512; 256] /\
  tmi_collect_input_ors (fn_body mario.f_debug_print_speed_action_normal) = [].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Lemma tmi_all_5_fn_vars_nil :
  fn_vars mario.f_update_mario_inputs = [] /\
  fn_vars mario.f_update_mario_button_inputs = [] /\
  fn_vars mario.f_update_mario_joystick_inputs = [] /\
  fn_vars mario.f_update_mario_geometry_inputs = [] /\
  fn_vars mario.f_debug_print_speed_action_normal = [].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Definition tmi_is_external_named (id : ident) (name : string) : bool :=
  existsb (fun p =>
    match p with
    | (i, Gfun (External (EF_external s _) _ _ _)) =>
        Pos.eqb i id && String.eqb s name
    | _ => false
    end) (prog_defs mario.prog).

Lemma tmi_stub_mario_step_1_is_external_noop :
  tmi_is_external_named mario._stub_mario_step_1 "stub_mario_step_1"%string = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. `ClightBigstep` Soundness for `update_mario_button_inputs` (0xA)     *)
(* ----------------------------------------------------------------------- *)

Lemma tmi_button_inputs_preserves_noA_156 :
  forall lp bm om bc oc bp bd m t m' vres,
    jrb_linked_core lp ->
    Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Mem.load Mptr m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
    Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
    Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
    ms_input_noA bm om m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_update_mario_button_inputs) [Vptr bm om] t m' vres ->
    exists inp,
      Mem.load Mint16unsigned m' bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint inp) /\
      Int.and inp (Int.repr TMI_MASK_0xA) = Int.zero.
Proof.
  intros lp bm om bc oc bp bd m t m' vres Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA Hcall.
  destruct (update_mario_button_inputs_preserves_noA
              lp bm om bc oc bp bd m t m' vres
              Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA Hcall) as (inp & Hld & Hna).
  exists inp; split; [exact Hld |].
  exact (proj1 (a_used_0xA_true_iff_and_zero inp) Hna).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Certificate (Stub #4: `OpTopMarioInputs0xA`)                  *)
(* ----------------------------------------------------------------------- *)

Record OpTopMarioInputs0xACertificate : Prop := {
  tmi_cert_offsets :
    field_offset_of mario_ce mario._MarioState mario._input = Some 2 /\
    field_offset_of mario_ce mario._MarioState mario._flags = Some 4 /\
    field_offset_of mario_ce mario._MarioState mario._action = Some 12 /\
    field_offset_of mario_ce mario._MarioState mario._framesSinceA = Some 40 /\
    field_offset_of mario_ce mario._MarioState mario._framesSinceB = Some 41 /\
    field_offset_of mario_ce mario._MarioState mario._usedObj = Some 128 /\
    field_offset_of mario_ce mario._MarioState mario._marioObj = Some 136 /\
    field_offset_of mario_ce mario._MarioState mario._controller = Some 156 /\
    field_offset_of mario_ce mario._MarioState mario._controller <> Some 128;
  tmi_cert_interact_ofs :
    field_offset_of mario_ce mario._Object mario._rawData = Some 136 /\
    136 + 4 * 43 = 308;
  tmi_cert_resets_zero :
    tmi_starts_with_input_zero (fn_body mario.f_update_mario_inputs) = true;
  tmi_cert_callees :
    tmi_collect_callees (fn_body mario.f_update_mario_inputs) =
      [mario._update_mario_button_inputs;
       mario._update_mario_joystick_inputs;
       mario._update_mario_geometry_inputs;
       mario._debug_print_speed_action_normal;
       mario._stub_mario_step_1];
  tmi_cert_or_masks :
    tmi_collect_input_ors (fn_body mario.f_update_mario_inputs) = [16; 32; 1024] /\
    tmi_collect_input_ors (fn_body mario.f_update_mario_button_inputs) = [2; 128; 8192; 16384; 32768] /\
    tmi_collect_input_ors (fn_body mario.f_update_mario_joystick_inputs) = [1] /\
    tmi_collect_input_ors (fn_body mario.f_update_mario_geometry_inputs) = [8; 64; 4; 512; 256] /\
    tmi_collect_input_ors (fn_body mario.f_debug_print_speed_action_normal) = [];
  tmi_cert_safe_bits_disjoint :
    forallb (fun k => Z.eqb (Z.land k TMI_MASK_ALL) 0) tmi_safe_input_bits = true;
  tmi_cert_stub_ext :
    tmi_is_external_named mario._stub_mario_step_1 "stub_mario_step_1"%string = true;
  tmi_cert_button_noA_156 :
    forall lp bm om bc oc bp bd m t m' vres,
      jrb_linked_core lp ->
      Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
      Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
      Mem.load Mptr m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
      Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
      Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
      Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
      ms_input_noA bm om m ->
      eval_funcall function_entry2 (globalenv lp) m
        (Internal mario.f_update_mario_button_inputs) [Vptr bm om] t m' vres ->
      exists inp,
        Mem.load Mint16unsigned m' bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint inp) /\
        Int.and inp (Int.repr TMI_MASK_0xA) = Int.zero;
  tmi_cert_jrb_no_gas :
    jrb_area1_water_box_ids = [0; 1; 51] /\
    forallb (fun v => negb (is_poison_gas_box_id v)) jrb_area1_water_box_ids = true /\
    (forall v, In v jrb_area1_water_box_ids -> v < 50 \/ Z.rem v 10 <> 0);
  tmi_cert_gas_guards :
    stmt_has_gas_guards (fn_body surface_collision.f_find_poison_gas_level) = (true, true, true);
  tmi_cert_stomped_guard :
    find_stomped_guard (fn_body mario.f_update_mario_inputs) = Some (19, TRUE_INPUT_STOMPED);
  tmi_cert_32tu_excl :
    forall id ws,
      In (id, ws) jrb_core_32_input_writers ->
      (In (Some TRUE_INPUT_IN_POISON_GAS) ws -> id = mario._update_mario_geometry_inputs) /\
      (In (Some TRUE_INPUT_STOMPED) ws -> id = mario._update_mario_inputs) /\
      (In (Some TRUE_INPUT_A_PRESSED_Z) ws -> id = mario._update_mario_button_inputs) /\
      (In (Some TRUE_INPUT_A_DOWN_Z) ws ->
         id = mario._update_mario_button_inputs \/
         id = mario_actions_cutscene._jumbo_star_cutscene_falling \/
         id = mario_actions_cutscene._end_peach_cutscene_mario_falling)
}.

Theorem op_top_mario_inputs_0xA_certified : OpTopMarioInputs0xACertificate.
Proof.
  exact {|
    tmi_cert_offsets            := tmi_mario_state_offsets_exact;
    tmi_cert_interact_ofs       := tmi_object_interact_status_offset_exact;
    tmi_cert_resets_zero        := tmi_update_mario_inputs_resets_zero_first;
    tmi_cert_callees            := tmi_update_mario_inputs_callees_exact;
    tmi_cert_or_masks           := tmi_all_5_input_or_masks_exact;
    tmi_cert_safe_bits_disjoint := tmi_safe_bits_disjoint_from_1410;
    tmi_cert_stub_ext           := tmi_stub_mario_step_1_is_external_noop;
    tmi_cert_button_noA_156     := tmi_button_inputs_preserves_noA_156;
    tmi_cert_jrb_no_gas         := jrb_area1_water_boxes_zero_poison_gas;
    tmi_cert_gas_guards         := find_poison_gas_level_guards_exact;
    tmi_cert_stomped_guard      := update_mario_inputs_stomped_guard_exact;
    tmi_cert_32tu_excl          := input_writers_bit_exclusivity
  |}.
Qed.
