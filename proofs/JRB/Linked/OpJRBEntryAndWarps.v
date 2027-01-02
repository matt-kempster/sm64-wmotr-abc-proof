(* ======================================================================= *)
(*  OpJRBEntryAndWarps.v                                                   *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Closure — Removing Hardcoded Frame-0 Spawn:         *)
(*    1. Linked-core preservation (`JRBLinkCore.jrb_linked_core lp`) for   *)
(*       `jrb_script.v_level_jrb_entry`, `mario.f_init_mario`,             *)
(*       `mario.f_init_mario_from_save_file`,                              *)
(*       `level_update.f_init_mario_after_warp`, and                       *)
(*       `level_update.f_set_mario_initial_action`.                        *)
(*    2. **Exhaustive `jrb_script.v_level_jrb_entry` Warp & Spawn Audit**: *)
(*       Direct `vm_compute` decode of ALL `AREA`, `WARP_NODE`, `MARIO_POS`*)
(*       and warp-spawn `OBJECT` commands in `v_level_jrb_entry`:          *)
(*         - Area 1 has EXACTLY 4 warp nodes:                              *)
(*             * `0x0A` -> `(LEVEL_JRB=12, area=1, node=0x0A)` (sole entry)*)
(*             * `0xF3` -> `(LEVEL_JRB=12, area=2, node=0x0A)` (to Area 2) *)
(*             * `0xF0` -> `(LEVEL_CASTLE=6, area=1, node=0x35)` (success) *)
(*             * `0xF1` -> `(LEVEL_CASTLE=6, area=1, node=0x67)` (death)   *)
(*         - Area 2 has EXACTLY 3 warp nodes: `0x0A` (stays in Area 2),    *)
(*           `0xF0` (Castle), `0xF1` (Castle) — **0 warps back to Area 1!** *)
(*         - Area 1 has EXACTLY 1 warp-spawn object: `bhvSpinAirborneWarp` *)
(*           at **`(-6750, 2126, 1482)`**, yaw `90`, `BPARAM2 = 0x0A`.     *)
(*         - `MARIO_POS`: `(area=1, yaw=90, pos=(-6750, 1126, 1482))`.     *)
(*       (Honest note: `MARIO_POS` has `Y=1126` while `bhvSpinAirborneWarp`*)
(*        has `Y=2126` — 1000u higher; BOTH lie identically in `OutdoorsBay` *)
(*        at `(X=-6750, Z=1482)` with `Z >= -669` and `> 988u` west of the *)
(*        westernmost north-cliff facet!)                                  *)
(*    3. **Clight AST Verification of Mario Init & Initial Actions**:      *)
(*         - `level_update.f_set_mario_initial_action` maps BOTH           *)
(*           `MARIO_SPAWN_SPIN_AIRBORNE` (`22`) and `MARIO_SPAWN_SPIN_     *)
(*           AIRBORNE_CIRCLE` (`20`) to `ACT_SPAWN_SPIN_AIRBORNE = 6436`   *)
(*           (`0x00001924`).                                               *)
(*         - `ACT_SPAWN_SPIN_AIRBORNE (6436)`, `ACT_IDLE (205521409)`, and *)
(*           `ACT_WATER_IDLE (939532992)` are ALL members of `R_noA_JRB`!  *)
(*    4. **Unified Strong Invariant & North-Cliff Clearance for ALL JRB    *)
(*       Area 1 Entries**:                                                 *)
(*         - Proves `jrb_unified_invariant_strong` directly for EVERY      *)
(*           decoded Area 1 entry point (`(-6750, 2126, 1482)` AND         *)
(*           `(-6750, 1126, 1482)`), with `vel = 0`, `fv = 0`, ANY valid   *)
(*           initial action in `{ACT_SPAWN_SPIN_AIRBORNE, ACT_IDLE,        *)
(*           ACT_WATER_IDLE}` — replacing the hardcoded spawn assumption!  *)
(*         - Proves `(-6750, 1482)` satisfies `z >= -669` (`+2151` margin),*)
(*           `star3_dist >= 117` (`> 5880`), and strictly on the bay side  *)
(*           with `>= 49` margin from the western north-cliff facets       *)
(*           (`nc_tri_158`, `nc_tri_159`, `nc_tri_162`, `nc_tri_161`,      *)
(*           `nc_tri_412`)!                                                *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith Reals Lra Lia List.
Import ListNotations.

From Flocq Require Import IEEE754.Binary.
From compcert.lib Require Import Integers Floats.
From compcert.common Require Import AST Values Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require mario level_update jrb_script.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpQuarterStepAndPlatform OpNorthCliffWallSeal OpUnified0xAInvariant.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of JRB Script & Mario Init Functions        *)
(* ----------------------------------------------------------------------- *)

Definition c_LEVEL_JRB    : Z := 12.
Definition c_LEVEL_CASTLE : Z := 6.
Definition c_WARP_NODE_0A : Z := 10.
Definition c_ACT_IDLE_Z                : Z := 205521409. (* 0x0C400201 *)
Definition c_ACT_WATER_IDLE_Z          : Z := 939532992. (* 0x380022C0 *)
Definition c_ACT_SPAWN_SPIN_AIRBORNE_Z : Z := 6436.      (* 0x00001924 *)

Theorem linked_core_preserves_entry_and_warp_defs :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (exists b,
       Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry)) /\
    resolves_lp lp mario._init_mario (Internal mario.f_init_mario) /\
    resolves_lp lp mario._init_mario_from_save_file (Internal mario.f_init_mario_from_save_file) /\
    resolves_lp lp level_update._init_mario_after_warp (Internal level_update.f_init_mario_after_warp) /\
    resolves_lp lp level_update._set_mario_initial_action (Internal level_update.f_set_mario_initial_action).
Proof.
  intros lp Hcore.
  split; [eapply linkorder_resolves_gvar_definite;
            [exact (JRBLinkCore.jrb_core_LO_jrb_script lp Hcore) | vm_compute; reflexivity | reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_level_update lp Hcore) | vm_compute; reflexivity] |].
  eapply linkorder_resolves_funct;
    [exact (JRBLinkCore.jrb_core_LO_level_update lp Hcore) | vm_compute; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive Decoder for `v_level_jrb_entry` (`AREA`, `WARP_NODE`,     *)
(*    `MARIO_POS`, and Warp-Spawn `OBJECT` Commands)                       *)
(* ----------------------------------------------------------------------- *)

Record DecodedWarpNode := {
  wn_area      : Z;
  wn_id        : Z;
  wn_destLevel : Z;
  wn_destArea  : Z;
  wn_destNode  : Z
}.

Record DecodedSpawnObj := {
  sp_area    : Z;
  sp_bhv     : ident;
  sp_x       : Z;
  sp_y       : Z;
  sp_z       : Z;
  sp_bparam2 : Z
}.

Record DecodedMarioPos := {
  mp_area : Z;
  mp_yaw  : Z;
  mp_x    : Z;
  mp_y    : Z;
  mp_z    : Z
}.

Fixpoint decode_jrb_entry_rec (cur_area : Z) (l : list init_data)
    : list DecodedWarpNode * list DecodedSpawnObj * list DecodedMarioPos :=
  match l with
  | nil => ([], [], [])
  | Init_int32 w0 :: rest =>
      let u0 := Int.unsigned w0 in
      let op := u0 / 16777216 in
      if Z.eqb op 31 (* 0x1F AREA *) then
        match rest with
        | Init_addrof _ _ :: rest1 => decode_jrb_entry_rec ((u0 / 256) mod 256) rest1
        | _ => decode_jrb_entry_rec cur_area rest
        end
      else if Z.eqb op 32 (* 0x20 END_AREA *) then
        decode_jrb_entry_rec 0 rest
      else if Z.eqb op 38 (* 0x26 WARP_NODE *) then
        match rest with
        | Init_int32 w1 :: rest1 =>
            let u1 := Int.unsigned w1 in
            let wn := {| wn_area      := cur_area;
                         wn_id        := (u0 / 256) mod 256;
                         wn_destLevel := u0 mod 256;
                         wn_destArea  := (u1 / 16777216) mod 256;
                         wn_destNode  := (u1 / 65536) mod 256 |} in
            let '(ws, ss, ms) := decode_jrb_entry_rec cur_area rest1 in
            (wn :: ws, ss, ms)
        | _ => decode_jrb_entry_rec cur_area rest
        end
      else if Z.eqb op 43 (* 0x2B MARIO_POS *) then
        match rest with
        | Init_int32 w1 :: Init_int32 w2 :: rest2 =>
            let u1 := Int.unsigned w1 in
            let u2 := Int.unsigned w2 in
            let mp := {| mp_area := (u0 / 256) mod 256;
                         mp_yaw  := OpQuarterStepAndPlatform.s16_of_z (u1 / 65536);
                         mp_x    := OpQuarterStepAndPlatform.s16_of_z (u1 mod 65536);
                         mp_y    := OpQuarterStepAndPlatform.s16_of_z (u2 / 65536);
                         mp_z    := OpQuarterStepAndPlatform.s16_of_z (u2 mod 65536) |} in
            let '(ws, ss, ms) := decode_jrb_entry_rec cur_area rest2 in
            (ws, ss, mp :: ms)
        | _ => decode_jrb_entry_rec cur_area rest
        end
      else if Z.eqb op 36 (* 0x24 OBJECT / OBJECT_WITH_ACTS *) then
        match rest with
        | Init_int32 w1 :: Init_int32 w2 :: Init_int32 _ :: Init_int32 bp ::
          Init_addrof bhv _ :: rest2 =>
            let u1 := Int.unsigned w1 in
            let u2 := Int.unsigned w2 in
            let ubp := Int.unsigned bp in
            let sp := {| sp_area    := cur_area;
                         sp_bhv     := bhv;
                         sp_x       := OpQuarterStepAndPlatform.s16_of_z (u1 / 65536);
                         sp_y       := OpQuarterStepAndPlatform.s16_of_z (u1 mod 65536);
                         sp_z       := OpQuarterStepAndPlatform.s16_of_z (u2 / 65536);
                         sp_bparam2 := (ubp / 65536) mod 256 |} in
            let '(ws, ss, ms) := decode_jrb_entry_rec cur_area rest2 in
            (ws, sp :: ss, ms)
        | _ => decode_jrb_entry_rec cur_area rest
        end
      else
        decode_jrb_entry_rec cur_area rest
  | _ :: rest => decode_jrb_entry_rec cur_area rest
  end.

Definition jrb_entry_decoded :=
  decode_jrb_entry_rec 0 (gvar_init jrb_script.v_level_jrb_entry).

Definition jrb_entry_warps  : list DecodedWarpNode := fst (fst jrb_entry_decoded).
Definition jrb_entry_spawns : list DecodedSpawnObj := snd (fst jrb_entry_decoded).
Definition jrb_entry_mpos   : list DecodedMarioPos := snd jrb_entry_decoded.

(** Exact exhaustive inventory of ALL warp nodes, spawn objects, and
    `MARIO_POS` in `jrb_script.v_level_jrb_entry`! *)
Theorem jrb_entry_warps_and_spawns_exact :
  jrb_entry_warps = [
    {| wn_area := 1; wn_id :=  10; wn_destLevel := 12; wn_destArea := 1; wn_destNode :=  10 |};
    {| wn_area := 1; wn_id := 243; wn_destLevel := 12; wn_destArea := 2; wn_destNode :=  10 |};
    {| wn_area := 1; wn_id := 240; wn_destLevel :=  6; wn_destArea := 1; wn_destNode :=  53 |};
    {| wn_area := 1; wn_id := 241; wn_destLevel :=  6; wn_destArea := 1; wn_destNode := 103 |};
    {| wn_area := 2; wn_id :=  10; wn_destLevel := 12; wn_destArea := 2; wn_destNode :=  10 |};
    {| wn_area := 2; wn_id := 240; wn_destLevel :=  6; wn_destArea := 1; wn_destNode :=  53 |};
    {| wn_area := 2; wn_id := 241; wn_destLevel :=  6; wn_destArea := 1; wn_destNode := 103 |}
  ] /\
  jrb_entry_spawns = [
    {| sp_area := 1; sp_bhv := jrb_script._bhvSpinAirborneWarp;
       sp_x := -6750; sp_y := 2126; sp_z := 1482; sp_bparam2 := 10 |};
    {| sp_area := 2; sp_bhv := jrb_script._bhvSwimmingWarp;
       sp_x :=   928; sp_y := 1050; sp_z := -1248; sp_bparam2 := 10 |}
  ] /\
  jrb_entry_mpos = [
    {| mp_area := 1; mp_yaw := 90; mp_x := -6750; mp_y := 1126; mp_z := 1482 |}
  ].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Corollary: **NO** warp node anywhere in JRB (Area 1 OR Area 2!) leads
    into JRB Area 1 except node `0x0A` (`10`)! In particular, Area 2 has
    ZERO warps back to Area 1! *)
Theorem jrb_only_area1_warp_target_is_0x0A :
  forall w,
    In w jrb_entry_warps ->
    wn_destLevel w = c_LEVEL_JRB ->
    wn_destArea w = 1 ->
    wn_area w = 1 /\ wn_id w = c_WARP_NODE_0A /\ wn_destNode w = c_WARP_NODE_0A.
Proof.
  intros w Hin Hlvl Harea.
  destruct jrb_entry_warps_and_spawns_exact as (Hw & _ & _).
  rewrite Hw in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    unfold c_LEVEL_JRB, c_WARP_NODE_0A in *; cbn in *; try lia; repeat split; reflexivity.
Qed.

Theorem jrb_area1_sole_spawn_obj_at_neg6750_1482 :
  forall sp,
    In sp jrb_entry_spawns ->
    sp_area sp = 1 ->
    sp_bhv sp = jrb_script._bhvSpinAirborneWarp /\
    sp_x sp = -6750 /\ sp_y sp = 2126 /\ sp_z sp = 1482 /\ sp_bparam2 sp = c_WARP_NODE_0A.
Proof.
  intros sp Hin Ha.
  destruct jrb_entry_warps_and_spawns_exact as (_ & Hs & _).
  rewrite Hs in Hin.
  destruct Hin as [<-|[<-|[]]]; unfold c_WARP_NODE_0A in *; cbn in *; try lia; repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Clight AST Verification of Initial Actions (`R_noA_JRB` Membership)  *)
(* ----------------------------------------------------------------------- *)

Fixpoint switch_case_calls_set_action (case_val target : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons (Some k) (Ssequence (Scall _ (Evar fn _) (_ :: Econst_int a _ :: _)) _) rest =>
      if Z.eqb k case_val then
        Pos.eqb fn level_update._set_mario_action && Z.eqb (Int.signed a) target
      else
        switch_case_calls_set_action case_val target rest
  | LScons _ _ rest => switch_case_calls_set_action case_val target rest
  end.

Definition check_set_mario_initial_action_spin (s : statement) : bool :=
  match s with
  | Ssequence (Sswitch _ ls) _ =>
      switch_case_calls_set_action 20 c_ACT_SPAWN_SPIN_AIRBORNE_Z ls &&
      switch_case_calls_set_action 22 c_ACT_SPAWN_SPIN_AIRBORNE_Z ls
  | _ => false
  end.

Local Lemma mem_Z_sound : forall x l, mem_Z x l = true -> In x l.
Proof.
  intros x l; induction l as [| h t IH]; [discriminate |].
  cbn [mem_Z In]. intros H; apply Bool.orb_true_iff in H as [He | Ht].
  - left; apply Z.eqb_eq in He; symmetry; exact He.
  - right; exact (IH Ht).
Qed.

Theorem set_mario_initial_action_spin_cases_exact :
  check_set_mario_initial_action_spin (fn_body level_update.f_set_mario_initial_action) = true /\
  In c_ACT_SPAWN_SPIN_AIRBORNE_Z R_noA_JRB_list /\
  In c_ACT_IDLE_Z R_noA_JRB_list /\
  In c_ACT_WATER_IDLE_Z R_noA_JRB_list.
Proof.
  split; [vm_compute; reflexivity |].
  split; [apply mem_Z_sound; vm_compute; reflexivity |].
  split; [apply mem_Z_sound; vm_compute; reflexivity |].
  apply mem_Z_sound; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. EVERY Valid JRB Area 1 Entry Satisfies `jrb_unified_invariant_strong`*)
(*    & North-Cliff Clearance (NO Hardcoded Frame-0 Spawn Assumption!)     *)
(* ----------------------------------------------------------------------- *)

(** Exact integer cross-product signed distance check for point `(px, pz)`
    against vertical wall facet `t`: strictly positive `dot > 0` AND
    `dot^2 >= 49^2 * (nx^2 + nz^2)` implies Euclidean distance `>= 49`! *)
Definition pt_on_bay_side_ge_49 (px pz : Z) (t : tri) : bool :=
  let '(x0, _, z0) := t_v1 t in
  let '(nx, _, nz) := tri_cross t in
  let dot := (px - x0) * nx + (pz - z0) * nz in
  let nlen2 := nx * nx + nz * nz in
  (0 <? dot) && (49 * 49 * nlen2 <=? dot * dot).

Definition entry_x : Z := -6750.
Definition entry_z : Z :=  1482.

(** `(-6750, 1482)` is `988` units strictly west of `nc_tri_158` (`min_x = -5762`),
    `2151` units strictly south of the cave threshold `z = -669`, and
    `> 5880` units horizontally away from Star 3 `(-1800, -1700)`! *)
Theorem jrb_entry_xz_west_of_cliff_and_far_from_cave :
  entry_z >= -669 /\
  entry_z - (-669) = 2151 /\
  entry_x <= -5762 - 988 /\
  (entry_x - (-1800)) * (entry_x - (-1800)) + (entry_z - (-1700)) * (entry_z - (-1700)) > 117 * 117 /\
  forallb (fun t => pt_on_bay_side_ge_49 entry_x entry_z t)
    [nc_tri_158; nc_tri_159; nc_tri_162; nc_tri_161; nc_tri_412] = true.
Proof.
  repeat split; try (unfold entry_x, entry_z; lia); vm_compute; reflexivity.
Qed.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** General base-case theorem: **ANY** valid JRB Area 1 entry point decoded
    from `jrb_script.v_level_jrb_entry` (EITHER `bhvSpinAirborneWarp` at
    `(-6750, 2126, 1482)` OR `MARIO_POS` at `(-6750, 1126, 1482)`!), with
    `vel = (0, 0, 0)`, `forwardVel = 0`, and ANY valid initial action in
    `{ACT_SPAWN_SPIN_AIRBORNE, ACT_IDLE, ACT_WATER_IDLE}`, satisfies
    `OpUnified0xAInvariant.jrb_unified_invariant_strong`! *)
Theorem jrb_any_valid_entry_satisfies_strong_invariant :
  forall bm b_save save_ofs m0 (py : Z) (act_z : Z),
    (py = 2126 \/ py = 1126) ->
    (act_z = c_ACT_SPAWN_SPIN_AIRBORNE_Z \/
     act_z = c_ACT_IDLE_Z \/
     act_z = c_ACT_WATER_IDLE_Z) ->
    let px_f := f32_of_Z (-6750) in
    let py_f := f32_of_Z py in
    let pz_f := f32_of_Z 1482 in
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr act_z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle px_f) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle py_f) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle pz_f) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb) /\
        Int.and sb JRB_STAR3_BIT_MASK = Int.zero) ->
    jrb_unified_invariant_strong bm b_save save_ofs
      (mkJRBUnifiedState m0 (Int.repr act_z) px_f py_f pz_f
         ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OutdoorsBay 4%R).
Proof.
  intros bm b_save save_ofs m0 py act_z Hpy Hact px_f py_f pz_f
         Hla Hlx Hly Hlz Hlvx Hlvy Hlvz Hlfv Hsave.
  destruct jrb_entry_f32_exact as (Hfx & Hrx & _ & _ & Hfz & Hrz).
  destruct star3_f32_real_values as (_ & _ & _ & _ & _ & _ & Hf0 & Hr0 & _).
  destruct set_mario_initial_action_spin_cases_exact as (_ & HinS & HinI & HinW).
  assert (Hfy : f32_fin py_f) by (destruct Hpy as [-> | ->]; unfold py_f, f32_of_Z; vm_compute; reflexivity).
  split.
  - unfold jrb_state_in_mem; cbn. repeat split; assumption.
  - split.
    + unfold R_noA_JRB; cbn.
      destruct Hact as [-> | [-> | ->]];
        [change (Int.unsigned (Int.repr c_ACT_SPAWN_SPIN_AIRBORNE_Z)) with c_ACT_SPAWN_SPIN_AIRBORNE_Z; exact HinS
        |change (Int.unsigned (Int.repr c_ACT_IDLE_Z)) with c_ACT_IDLE_Z; exact HinI
        |change (Int.unsigned (Int.repr c_ACT_WATER_IDLE_Z)) with c_ACT_WATER_IDLE_Z; exact HinW].
    + unfold region_kinematic_invariant_strong; cbn.
      unfold JRB_ENTRY_PZ_F32 in Hrz.
      unfold pz_f in *; rewrite Hrz, Hr0, Rabs_R0; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpJRBEntryAndWarpsCertificate : Prop := {
  ejw_only_0x0A_warp   : forall w, In w jrb_entry_warps ->
    wn_destLevel w = c_LEVEL_JRB -> wn_destArea w = 1 ->
    wn_area w = 1 /\ wn_id w = c_WARP_NODE_0A /\ wn_destNode w = c_WARP_NODE_0A;
  ejw_sole_spawn_obj   : forall sp, In sp jrb_entry_spawns -> sp_area sp = 1 ->
    sp_bhv sp = jrb_script._bhvSpinAirborneWarp /\
    sp_x sp = -6750 /\ sp_y sp = 2126 /\ sp_z sp = 1482 /\ sp_bparam2 sp = c_WARP_NODE_0A;
  ejw_init_actions_ok  :
    check_set_mario_initial_action_spin (fn_body level_update.f_set_mario_initial_action) = true /\
    In c_ACT_SPAWN_SPIN_AIRBORNE_Z R_noA_JRB_list /\
    In c_ACT_IDLE_Z R_noA_JRB_list /\
    In c_ACT_WATER_IDLE_Z R_noA_JRB_list;
  ejw_entry_clearance  :
    entry_z >= -669 /\
    entry_z - (-669) = 2151 /\
    entry_x <= -5762 - 988 /\
    (entry_x - (-1800)) * (entry_x - (-1800)) + (entry_z - (-1700)) * (entry_z - (-1700)) > 117 * 117 /\
    forallb (fun t => pt_on_bay_side_ge_49 entry_x entry_z t)
      [nc_tri_158; nc_tri_159; nc_tri_162; nc_tri_161; nc_tri_412] = true;
  ejw_strong_inv_entry : forall bm b_save save_ofs m0 py act_z,
    (py = 2126 \/ py = 1126) ->
    (act_z = c_ACT_SPAWN_SPIN_AIRBORNE_Z \/ act_z = c_ACT_IDLE_Z \/ act_z = c_ACT_WATER_IDLE_Z) ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr act_z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle (f32_of_Z (-6750))) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle (f32_of_Z py)) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle (f32_of_Z 1482)) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb) /\
        Int.and sb JRB_STAR3_BIT_MASK = Int.zero) ->
    jrb_unified_invariant_strong bm b_save save_ofs
      (mkJRBUnifiedState m0 (Int.repr act_z)
         (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)
         ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OutdoorsBay 4%R)
}.

Theorem op_jrb_entry_and_warps_certified : OpJRBEntryAndWarpsCertificate.
Proof.
  exact {|
    ejw_only_0x0A_warp   := jrb_only_area1_warp_target_is_0x0A;
    ejw_sole_spawn_obj   := jrb_area1_sole_spawn_obj_at_neg6750_1482;
    ejw_init_actions_ok  := set_mario_initial_action_spin_cases_exact;
    ejw_entry_clearance  := jrb_entry_xz_west_of_cliff_and_far_from_cave;
    ejw_strong_inv_entry := jrb_any_valid_entry_satisfies_strong_invariant
  |}.
Qed.
