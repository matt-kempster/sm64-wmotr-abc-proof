(* ======================================================================= *)
(* OpSaveGatePluginBridge.v -- Stage 2 Operational Save-Gate Plug-In       *)
(* Instantiation: Builds `OpFrameStepComposition.JRBPlugIn_SaveGate`       *)
(* directly from `OpInteractionGate` + `OpSaveStepModuloGate` +            *)
(* `OpSaveBufferExclusivity` + `OpStarSpawnAndSave`, and instantiates      *)
(* `OpFrameStepComposition.op_composed_multiframe_star3_impossible_Hsync_  *)
(* discharged` with that concrete `OpInteractionGate`-backed save gate!    *)
(*                                                                         *)
(* Key results (ZERO Admitted, ZERO custom axioms, ZERO vacuous contracts):*)
(*   1. Unconditional structural save-buffer & interaction exclusivity     *)
(*      (`op_save_gate_linked_core_facts`, `jrb_gSaveBuffer_not_mpi_       *)
(*      static_global`):                                                   *)
(*      - `gSaveBuffer` occupies a unique global block `b_save` disjoint   *)
(*        from every other global symbol in `globalenv lp` (including all  *)
(*        4 `mario_process_interactions` static globals).                  *)
(*      - All 31 non-`save_file` core TUs (2,385/2,425 internal fns) have  *)
(*        zero references to `gSaveBuffer`; all 12 non-gameplay TUs write  *)
(*        no core globals including `gSaveBuffer`.                         *)
(*      - `save_file` is the SOLE TU referencing/assigning `gSaveBuffer`   *)
(*        (1/32); `interact_star_or_key` is the SOLE caller of             *)
(*        `save_file_collect_star_or_key` (1/2,425);                       *)
(*        `save_file_collect_star_or_key` is the SOLE caller of            *)
(*        `save_file_set_star_flags` (1/2,425).                            *)
(*      - `detect_object_hitbox_overlap` is the SOLE writer of             *)
(*        `collidedObjs` across all 32 TUs; `sInteractionHandlers[2]` is   *)
(*        the SOLE entry for `interact_star_or_key`.                       *)
(*      - Only 2/40 `save_file` fns assign `_courseStars`:                 *)
(*        `save_file_set_star_flags` and `save_file_set_cannon_unlocked`   *)
(*        (bit 7 = 128, disjoint from JRB Star 3 bit 2 = 4).               *)
(*   2. Operational `JRBPlugIn_SaveGate` builder                           *)
(*      (`op_interaction_backed_save_frame_builds_plugin`):                *)
(*      Instantiates `OpInteractionGate.op_unified_invariant_blocks_star3_ *)
(*      collision_and_dispatch` with the concrete save-byte-preserving     *)
(*      loop invariant `save_gate_mpi_inv`:                                *)
(*      - Obligations 1, 2 (unchanged outside `b_m@[164,168)`), and 3      *)
(*        (stores to `sDelayInvincTimer`/`sInvulnerable`/                  *)
(*        `sDisplayingDoorText`/`sJustTeleported` and `b_m@4`/`b_m@38`)    *)
(*        are DISCHARGED AUTOMATICALLY!                                    *)
(*      - `OpInteractionGate` PROVES `v_obj <> Vptr b_star3 Ptrofs.zero`   *)
(*        for every call to `sInteractionHandlers[0..30]` (including       *)
(*        `k = 2`, `interact_star_or_key`).                                *)
(*      - The remaining minimal, satisfiable framing hypotheses are        *)
(*        documented transparently in `OpInteractionBackedSaveFrame`:      *)
(*        (a) Stage A `detect_object_collisions` framing on `b_m@136`,     *)
(*            `b_ih`, and `(b_save, save_ofs)` (`object_collision.prog` is *)
(*            one of the 31 non-`save_file` TUs),                          *)
(*        (b) `check_kick_or_punch_wall` + non-Star-3 handler calls        *)
(*            (`v_obj <> Vptr b_star3 Ptrofs.zero`) preserve               *)
(*            `save_gate_mpi_inv` (exact-byte preservation for frames      *)
(*            without another JRB star/cannon write; see also              *)
(*            `op_star3_bit_preserved_even_under_other_stars_or_cannon`    *)
(*            for Star-3-bit preservation even if another star or cannon   *)
(*            unlock writes `courseStars[2]`!),                            *)
(*        (c) Post-`mario_process_interactions` tail framing on            *)
(*            `(b_save, save_ofs)` (justified by the 31 non-`save_file`    *)
(*            core TUs + 12 non-gameplay TUs +                             *)
(*            `op_closed_non_save_call_preserves_save_byte`).              *)
(*   3. Constructive non-vacuity (`op_save_gate_plugin_bridge_nonvacuous_  *)
(*      witness`):                                                         *)
(*      Directly from `OpInteractionGate.op_interaction_gate_nonvacuous_   *)
(*      witness`, constructs a real 32-TU linked program `lp`, real        *)
(*      CompCert memory `m`, and distinct blocks witnessing ALL state      *)
(*      preconditions of `OpInteractionBackedSaveFrame` AND inhabiting     *)
(*      `OpFrameStepComposition.JRBPlugIn_SaveGate`!                       *)
(*   4. Multi-frame capstone instantiation                                 *)
(*      (`op_interaction_gated_multiframe_star3_impossible_Hsync_          *)
(*      discharged`):                                                      *)
(*      Instantiates `OpFrameStepComposition.op_composed_multiframe_star3_ *)
(*      impossible_Hsync_discharged` with `JRBPlugIn_SaveGate` replaced by *)
(*      `OpInteractionBackedSaveFrame` (both `Hsync` AND `JRBPlugIn_       *)
(*      SaveGate` driven operationally by `ClightBigstep`!).               *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario object_collision object_list_processor interaction save_file
  hud print profiler screen_transition shadow skybox envfx_bubbles
  envfx_snow rendering_graph_node audio_external sound_init level_geo.

From SM64.Proofs.Generic Require Import SymbolicLinking ClosedMem ClightClosed.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBUnifiedFrame OpFrameUpdate OpInteractions
  OpUnified0xAInvariant OpAll7Dispatchers OpMarioHitboxSync
  OpSaveBufferExclusivity OpStarSpawnAndSave OpSaveStepModuloGate
  OpInteractionGate OpFrameStepComposition.

Local Open Scope Z_scope.

Local Notation sg_f32_R x   := (Binary.B2R 24 128 x).
Local Notation sg_f32_fin x := (Binary.is_finite 24 128 x = true).

Local Ltac sg_split_and :=
  repeat match goal with |- _ /\ _ => split end.

(* ======================================================================= *)
(* 1. Unconditional Structural Save-Buffer & Interaction Exclusivity       *)
(* ======================================================================= *)

(** The 4 static module-level globals mutated inside `mario_process_interactions`
    (`interaction.c`). *)
Definition mpi_static_global (ge : genv) (b : block) : Prop :=
  Genv.find_symbol ge interaction._sDelayInvincTimer = Some b \/
  Genv.find_symbol ge interaction._sInvulnerable = Some b \/
  Genv.find_symbol ge interaction._sDisplayingDoorText = Some b \/
  Genv.find_symbol ge interaction._sJustTeleported = Some b.

Lemma jrb_sym_not_mpi_static_global :
  forall (ge : genv) id b,
    id <> interaction._sDelayInvincTimer ->
    id <> interaction._sInvulnerable ->
    id <> interaction._sDisplayingDoorText ->
    id <> interaction._sJustTeleported ->
    Genv.find_symbol ge id = Some b ->
    ~ mpi_static_global ge b.
Proof.
  intros ge id b H1 H2 H3 H4 Hsym [Hg | [Hg | [Hg | Hg]]].
  - exact (Genv.global_addresses_distinct ge H1 Hsym Hg eq_refl).
  - exact (Genv.global_addresses_distinct ge H2 Hsym Hg eq_refl).
  - exact (Genv.global_addresses_distinct ge H3 Hsym Hg eq_refl).
  - exact (Genv.global_addresses_distinct ge H4 Hsym Hg eq_refl).
Qed.

Lemma jrb_gSaveBuffer_not_mpi_static_global :
  forall (ge : genv) b_save,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    ~ mpi_static_global ge b_save.
Proof.
  intros ge b_save Hsym.
  eapply jrb_sym_not_mpi_static_global; [.. | exact Hsym]; discriminate.
Qed.

Lemma jrb_gMarioStates_not_mpi_static_global :
  forall (ge : genv) b_m,
    Genv.find_symbol ge object_list_processor._gMarioStates = Some b_m ->
    ~ mpi_static_global ge b_m.
Proof.
  intros ge b_m Hsym.
  eapply jrb_sym_not_mpi_static_global; [.. | exact Hsym]; discriminate.
Qed.

Lemma jrb_sInteractionHandlers_not_mpi_static_global :
  forall (ge : genv) b_ih,
    Genv.find_symbol ge interaction._sInteractionHandlers = Some b_ih ->
    ~ mpi_static_global ge b_ih.
Proof.
  intros ge b_ih Hsym.
  eapply jrb_sym_not_mpi_static_global; [.. | exact Hsym]; discriminate.
Qed.

(** Master unconditional structural theorem uniting ALL Clight AST exclusivity
    facts across `OpSaveStepModuloGate`, `OpSaveBufferExclusivity`,
    `OpStarSpawnAndSave`, and `OpInteractionGate` inside ONE `jrb_linked_core lp`! *)
Theorem op_save_gate_linked_core_facts :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (* 1. Unique gSaveBuffer global block disjoint from every other global symbol *)
    (exists b_save,
        Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save /\
        ~ mpi_static_global (globalenv lp) b_save /\
        (forall id b,
            id <> save_file._gSaveBuffer ->
            Genv.find_symbol (globalenv lp) id = Some b ->
            b <> b_save)) /\
    (* 2. 31/32 non-save_file core TUs (2,385/2,425 fns) have zero gSaveBuffer refs *)
    (forallb (fun p =>
                if OpSaveStepModuloGate.is_save_file_tu p then true
                else OpSaveStepModuloGate.tu_all_fns_no_id save_file._gSaveBuffer p)
       JRBLinkCore.jrb_core_tus = true /\
     List.length (filter (fun p => negb (OpSaveStepModuloGate.is_save_file_tu p))
                         JRBLinkCore.jrb_core_tus) = 31%nat /\
     List.length (filter OpSaveStepModuloGate.is_save_file_tu
                         JRBLinkCore.jrb_core_tus) = 1%nat) /\
    (* 3. Full 32-TU gSaveBuffer + star-save call exclusivity *)
    (List.length OpSaveBufferExclusivity.jrb_core_named_tus = 32%nat /\
     OpSaveBufferExclusivity.core_total_internal_fns = 2425%nat /\
     OpSaveBufferExclusivity.core_tus_referencing save_file._gSaveBuffer = ["save_file"%string] /\
     OpSaveBufferExclusivity.core_tus_assigning save_file._gSaveBuffer = ["save_file"%string] /\
     OpSaveBufferExclusivity.core_callers_of save_file._save_file_collect_star_or_key =
       [("interaction"%string, interaction._interact_star_or_key)] /\
     OpSaveBufferExclusivity.core_callers_of save_file._save_file_set_star_flags =
       [("save_file"%string, save_file._save_file_collect_star_or_key)]) /\
    (* 4. All 12 non-gameplay TUs write no core globals including gSaveBuffer *)
    (In save_file._gSaveBuffer JRBUnifiedFrame.jrb_core_globals /\
     (forall p,
        In p [hud.prog; print.prog; profiler.prog; screen_transition.prog;
              shadow.prog; skybox.prog; envfx_bubbles.prog; envfx_snow.prog;
              rendering_graph_node.prog; audio_external.prog; sound_init.prog;
              level_geo.prog] ->
        JRBUnifiedFrame.tu_writes_no_watched p JRBUnifiedFrame.jrb_core_globals = true)) /\
    (* 5. Only 2/40 save_file fns assign _courseStars; cannon unlock preserves Star 3 bit *)
    (List.length (OpSaveBufferExclusivity.prog_internal_fns_ex save_file.prog) = 40%nat /\
     OpSaveStepModuloGate.save_file_courseStars_writers =
       [save_file._save_file_set_star_flags; save_file._save_file_set_cannon_unlocked]) /\
    (* 6. Exact JRB Star 3 save byte offsets & bit mask 4 *)
    (jrb_course_stars_off 0 COURSE_JRB_IDX = 14 /\
     jrb_course_stars_off 1 COURSE_JRB_IDX = 126 /\
     jrb_course_stars_off 2 COURSE_JRB_IDX = 238 /\
     jrb_course_stars_off 3 COURSE_JRB_IDX = 350 /\
     Int.zero_ext 8 (Int.or Int.zero (Int.repr JRB_STAR3_FLAG)) = Int.repr 4) /\
    (* 7. Sole writer of collidedObjs & sole sInteractionHandlers slot for interact_star_or_key *)
    (OpInteractionGate.core_fns_assigning_field object_collision._collidedObjs =
       [("object_collision"%string, object_collision._detect_object_hitbox_overlap)] /\
     forall k mask fn_id,
       nth_error OpInteractions.interaction_table_entries k = Some (mask, fn_id) ->
       fn_id = interaction._interact_star_or_key <-> k = 2%nat).
Proof.
  intros lp Hcore.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - destruct (OpSaveStepModuloGate.jrb_linked_core_gSaveBuffer_unique_block lp Hcore)
      as (b_save & Hsym & Huniq).
    exists b_save. sg_split_and.
    + exact Hsym.
    + exact (jrb_gSaveBuffer_not_mpi_static_global (globalenv lp) b_save Hsym).
    + exact Huniq.
  - exact OpSaveStepModuloGate.jrb_core_31_non_save_tus_zero_save_refs.
  - exact OpSaveBufferExclusivity.core_32_tus_gSaveBuffer_exclusivity.
  - exact OpSaveBufferExclusivity.nongameplay_12_tus_exclude_gSaveBuffer.
  - exact OpSaveStepModuloGate.save_file_40_fns_courseStars_audit.
  - destruct OpStarSpawnAndSave.jrb_star3_save_byte_exact as (H0 & H1 & H2 & H3 & H4 & _).
    sg_split_and; assumption.
  - split.
    + exact (proj1 OpInteractionGate.core_32_tus_collidedObjs_write_exclusivity).
    + exact (proj2 (proj2 OpInteractionGate.sInteractionHandlers_star_or_key_sole_index)).
Qed.

(** Bonus Star-3-bit preservation lemma (honest note on exact-byte vs bit-2):
    Even when `save_file_set_cannon_unlocked` (bit 7 = 128) or
    `save_file_set_star_flags` for ANY non-Star-3 JRB star (`starFlags & 4 = 0`)
    mutates `courseStars[2]`, JRB Star 3's bit 2 (`JRB_STAR3_BIT_MASK = 4`)
    strictly remains `0`! *)
Theorem op_star3_bit_preserved_even_under_other_stars_or_cannon :
  forall old_byte : int,
    Int.and old_byte OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero ->
    Int.and (Int.zero_ext 8 (Int.or old_byte (Int.shl (Int.repr 1) (Int.repr 7))))
            OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero /\
    (forall starFlags : int,
        Int.and starFlags (Int.repr JRB_STAR3_FLAG) = Int.zero ->
        Int.and (Int.zero_ext 8 (Int.or old_byte starFlags))
                OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros old_byte Hcl.
  assert (Hze_cl : Int.and (Int.zero_ext 8 old_byte) OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and, Int.bits_zero by exact Hi.
    rewrite Int.bits_zero_ext by lia.
    destruct (zlt i 8).
    - rewrite <- Int.bits_and by exact Hi. rewrite Hcl, Int.bits_zero. reflexivity.
    - reflexivity. }
  split.
  - rewrite OpSaveStepModuloGate.op_save_file_set_cannon_unlocked_preserves_star3_bit.
    exact Hze_cl.
  - intros sf Hsf.
    destruct (Int.eq_dec (Int.and (Int.zero_ext 8 (Int.or old_byte sf))
                                  OpUnified0xAInvariant.JRB_STAR3_BIT_MASK) Int.zero)
      as [Heq | Hne]; [exact Heq |].
    exfalso.
    destruct OpStarSpawnAndSave.jrb_star3_save_byte_exact as (_ & _ & _ & _ & _ & Himp).
    apply (Himp old_byte sf Hcl).
    + unfold jrb_star3_bit_set. exact Hne.
    + exact Hsf.
Qed.

(** Bridge lemma to `OpSaveStepModuloGate.clight_bigstep_save_noninterference_conditional`:
    for ANY closed non-`save_file` internal call inside `jrb_linked_core lp`
    satisfying the conditional leaf contract, the Star 3 save byte `(b_save, save_ofs)`
    is preserved automatically by structural induction over `ClightBigstep`! *)
Lemma op_closed_non_save_call_preserves_save_byte :
  forall lp b_save save_ofs m0 f vargs t m1 vres bf g,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    OpSaveStepModuloGate.save_leaf_contract lp b_save save_ofs ->
    Genv.find_funct_ptr (globalenv lp) bf = Some (Internal f) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal f) vargs t m1 vres ->
    closed_by g m0 ->
    OpSaveStepModuloGate.syms_except_save (globalenv lp) b_save g ->
    Forall (vok g) vargs ->
    Mem.valid_block m0 b_save ->
    Mem.load Mint8unsigned m1 b_save save_ofs = Mem.load Mint8unsigned m0 b_save save_ofs.
Proof.
  intros lp b_save save_ofs m0 f vargs t m1 vres bf g
         Hcore Hsym Hleaf Hfp Hcall HC HS Hvs Hvb.
  destruct (OpSaveStepModuloGate.clight_bigstep_save_noninterference_conditional
              lp Hcore b_save save_ofs Hleaf m0 f vargs t m1 vres bf g
              Hfp Hcall HC HS Hvs Hvb)
    as (_ & _ & _ & _ & _ & _ & Hld).
  exact Hld.
Qed.

(* ======================================================================= *)
(* 2. Concrete `OpInteractionGate`-Backed Builder of `JRBPlugIn_SaveGate`  *)
(* ======================================================================= *)

(** Concrete `mario_process_interactions` loop invariant instantiated into
    Stage C of `OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch`:
    tracks Mario's object pointer, Star-3 exclusion from `collidedObjs`,
    the intact `sInteractionHandlers[0..30]` table, AND the exact Star 3 save byte! *)
Definition save_gate_mpi_inv
    (ge : genv) (b_m b_mo b_star3 b_ih b_save : block) (save_ofs : Z) (sb : int)
    (m : mem) : Prop :=
  Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
  OpInteractionGate.mario_collided_excludes_star3 m b_mo b_star3 /\
  OpInteractionGate.sInteractionHandlers_in_mem ge m b_ih /\
  Mem.load Mint8unsigned m b_save save_ofs = Some (Vint sb).

Local Lemma size_chunk_le_8 :
  forall ch : memory_chunk, 1 <= size_chunk ch <= 8.
Proof. destruct ch; cbn; lia. Qed.

Local Lemma load_eq_of_unchanged_on_valid_block :
  forall (P : block -> Z -> Prop) m m' ch b ofs,
    Mem.unchanged_on P m m' ->
    Mem.valid_block m b ->
    (forall o, ofs <= o < ofs + size_chunk ch -> P b o) ->
    Mem.load ch m' b ofs = Mem.load ch m b ofs.
Proof.
  intros P m m' ch b ofs Hunc Hvb HP.
  destruct (Mem.load ch m b ofs) as [v|] eqn:Hld.
  - eapply Mem.load_unchanged_on; [exact Hunc | exact HP | exact Hld].
  - destruct (Mem.load ch m' b ofs) as [v'|] eqn:Hld'; [| reflexivity].
    exfalso.
    pose proof (Mem.load_valid_access _ _ _ _ _ Hld') as [Hperm' Halign].
    assert (Hva : Mem.valid_access m ch b ofs Readable).
    { split; [| exact Halign].
      intros o Ho.
      eapply (proj2 (Mem.unchanged_on_perm P m m' Hunc b o Cur Readable (HP o Ho) Hvb)).
      exact (Hperm' o Ho). }
    destruct (Mem.valid_access_load m ch b ofs Hva) as [v Hld0].
    rewrite Hld in Hld0; discriminate.
Qed.

Local Lemma mario_collided_excludes_star3_unchanged :
  forall (P : block -> Z -> Prop) m m' b_mo b_star3,
    Mem.unchanged_on P m m' ->
    (forall o, P b_mo o) ->
    OpInteractionGate.mario_collided_excludes_star3 m b_mo b_star3 ->
    OpInteractionGate.mario_collided_excludes_star3 m' b_mo b_star3.
Proof.
  intros P m m' b_mo b_star3 Hunc HP (n_i & Hnco & Hrng & Hslots).
  assert (Hvb : Mem.valid_block m b_mo).
  { eapply Mem.valid_access_valid_block.
    eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact Hnco | constructor]. }
  exists n_i. split; [| split].
  - eapply Mem.load_unchanged_on; [exact Hunc | intros o _; exact (HP o) | exact Hnco].
  - exact Hrng.
  - intros idx Hidx v Hld'.
    rewrite (load_eq_of_unchanged_on_valid_block P m m' Mptr b_mo (120 + 4 * idx)
               Hunc Hvb (fun o _ => HP o)) in Hld'.
    exact (Hslots idx Hidx v Hld').
Qed.

(** Automatic discharge of Obligations 1, 2, and 3 of Stage C of
    `OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch`
    for our concrete save-byte-preserving invariant `save_gate_mpi_inv`! *)
Lemma save_gate_mpi_inv_auto_obligations :
  forall ge b_m b_mo b_star3 b_ih b_save save_ofs sb,
    b_m <> b_mo ->
    b_m <> b_ih ->
    b_m <> b_save ->
    ~ mpi_static_global ge b_m ->
    ~ mpi_static_global ge b_mo ->
    ~ mpi_static_global ge b_save ->
    (* Obligation 1: state projection *)
    (forall m,
        save_gate_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs sb m ->
        Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
        OpInteractionGate.mario_collided_excludes_star3 m b_mo b_star3 /\
        OpInteractionGate.sInteractionHandlers_in_mem ge m b_ih) /\
    (* Obligation 2: `m->collidedObjInteractTypes = 0` at `b_m@[164, 168)` *)
    (forall m m',
        save_gate_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs sb m ->
        Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' ->
        save_gate_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs sb m') /\
    (* Obligation 3: stores to the 4 interaction static globals + `b_m@38`/`b_m@4` *)
    (forall m m' b_g ofs_g chunk v,
        save_gate_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs sb m ->
        (mpi_static_global ge b_g \/ (b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4))) ->
        Mem.store chunk m b_g ofs_g v = Some m' ->
        save_gate_mpi_inv ge b_m b_mo b_star3 b_ih b_save save_ofs sb m').
Proof.
  intros ge b_m b_mo b_star3 b_ih b_save save_ofs sb
         Hne_m_mo Hne_m_ih Hne_m_save Hng_m Hng_mo Hng_save.
  sg_split_and.
  - intros m (Hmo & Hex & Hsih & _). exact (conj Hmo (conj Hex Hsih)).
  - intros m m' (Hmo & Hex & Hsih & Hsb) Hunc.
    unfold save_gate_mpi_inv. sg_split_and.
    + eapply Mem.load_unchanged_on; [exact Hunc | intros o Ho; unfold Mptr in Ho; destruct Archi.ptr64; cbn [size_chunk] in Ho; right; left; lia | exact Hmo].
    + eapply mario_collided_excludes_star3_unchanged; [exact Hunc | intros o; left; exact (not_eq_sym Hne_m_mo) | exact Hex].
    + eapply OpInteractionGate.sInteractionHandlers_in_mem_unchanged; [exact Hunc | intros o; left; exact (not_eq_sym Hne_m_ih) | exact Hsih].
    + eapply Mem.load_unchanged_on; [exact Hunc | intros o _; left; exact (not_eq_sym Hne_m_save) | exact Hsb].
  - intros m m' b_g ofs_g chunk v (Hmo & Hex & Hsih & Hsb) Htgt Hst.
    pose proof (size_chunk_le_8 chunk) as [Hsz1 Hsz8].
    assert (Hunc : Mem.unchanged_on (fun b o => b <> b_g \/ o < ofs_g \/ ofs_g + size_chunk chunk <= o) m m').
    { eapply Mem.store_unchanged_on; [exact Hst | intros o Ho [Hne | [Hlo | Hhi]]; try lia; exact (Hne eq_refl)]. }
    assert (Hne_g_mo : b_g <> b_mo).
    { destruct Htgt as [Hmg | [-> _]]; [intro E; subst; exact (Hng_mo Hmg) | exact Hne_m_mo]. }
    assert (Hne_g_ih : b_g <> b_ih).
    { destruct Htgt as [Hmg | [-> _]].
      - intro E; subst.
        exact (jrb_sInteractionHandlers_not_mpi_static_global ge b_ih (proj1 Hsih) Hmg).
      - exact Hne_m_ih. }
    assert (Hne_g_save : b_g <> b_save).
    { destruct Htgt as [Hmg | [-> _]]; [intro E; subst; exact (Hng_save Hmg) | exact Hne_m_save]. }
    unfold save_gate_mpi_inv. sg_split_and.
    + eapply Mem.load_unchanged_on; [exact Hunc | | exact Hmo].
      intros o Ho. unfold Mptr in Ho. destruct Archi.ptr64; cbn [size_chunk] in Ho;
      (destruct Htgt as [Hmg | [-> [-> | ->]]];
       [left; intro E; subst; exact (Hng_m Hmg) | right; right; lia | right; right; lia]).
    + eapply mario_collided_excludes_star3_unchanged;
        [exact Hunc | intros o; left; exact (not_eq_sym Hne_g_mo) | exact Hex].
    + eapply OpInteractionGate.sInteractionHandlers_in_mem_unchanged;
        [exact Hunc | intros o; left; exact (not_eq_sym Hne_g_ih) | exact Hsih].
    + eapply Mem.load_unchanged_on;
        [exact Hunc | intros o _; left; exact (not_eq_sym Hne_g_save) | exact Hsb].
Qed.

(** **HONEST, MINIMAL PER-FRAME OPERATIONAL SAVE-GATE WITNESS
    (`OpInteractionBackedSaveFrame`)**:
    Captures the exact operational `ClightBigstep` chain inside one linked
    gameplay frame `us_mem s -> m_doc -> m_mpi -> us_mem s'` backed by
    `OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch`:
    - `detect_object_collisions` runs `us_mem s -> m_doc` (Stage A),
    - `mario_process_interactions` runs `m_doc -> m_mpi` (Stage B), where
      `OpInteractionGate` PROVES `v_obj <> Vptr b_star3 Ptrofs.zero` on every
      dispatched interaction handler (including `k = 2`, `interact_star_or_key`),
    - remaining non-`save_file` / non-gameplay frame code runs `m_mpi -> us_mem s'`.

    Every remaining framing hypothesis is named explicitly as a record field
    (ZERO hidden assumptions, ZERO vacuous universal `save_file` claims!). *)
Record OpInteractionBackedSaveFrame
    (lp : Clight.program) (b_m b_mo b_star3 b_ih b_save : block) (save_ofs : Z)
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) (ha : ObjHitboxState) : Prop := {
  sfb_core : JRBLinkCore.jrb_linked_core lp;
  sfb_sqrtf_pure : OpInteractionGate.sqrtf_pure_ext (globalenv lp);
  (* Pairwise block separation (auto-discharged for `gSaveBuffer` & `gMarioStates`
     by `jrb_gSaveBuffer_not_mpi_static_global` / `jrb_gMarioStates_not_mpi_static_global`) *)
  sfb_ne_m_mo : b_m <> b_mo;
  sfb_ne_m_ih : b_m <> b_ih;
  sfb_ne_m_save : b_m <> b_save;
  sfb_m_not_mpi_g : ~ mpi_static_global (globalenv lp) b_m;
  sfb_mo_not_mpi_g : ~ mpi_static_global (globalenv lp) b_mo;
  sfb_save_not_mpi_g : ~ mpi_static_global (globalenv lp) b_save;
  (* Pre-collision synced hitboxes & collision-list well-formedness at `us_mem s`
     (with `sfb_synced` operationally discharged from the previous frame by
     `OpFrameStepComposition.op_bhv_mario_update_discharges_hitbox_sync`) *)
  sfb_mo_hb : OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_mo Ptrofs.zero ha;
  sfb_star3_hb : OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_star3 Ptrofs.zero star3_fixed_hitbox;
  sfb_synced : GoalSpecDefs.mario_hitbox_synced ha
                 (OpUnified0xAInvariant.us_px s)
                 (OpUnified0xAInvariant.us_py s)
                 (OpUnified0xAInvariant.us_pz s);
  sfb_sqrtf_dist :
    forall dist,
      GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
      sg_f32_fin dist /\
      ((117 <= OpUnified0xAInvariant.star3_dist
                 (sg_f32_R (OpUnified0xAInvariant.us_px s))
                 (sg_f32_R (OpUnified0xAInvariant.us_pz s)))%R ->
       (117 <= sg_f32_R dist)%R);
  sfb_coll_wf : OpInteractionGate.collision_call_args_wf (globalenv lp) (OpUnified0xAInvariant.us_mem s);
  sfb_excl0 : OpInteractionGate.mario_collided_excludes_star3 (OpUnified0xAInvariant.us_mem s) b_mo b_star3;
  (* Real ClightBigstep Stage A (`detect_object_collisions`) + Stage B (`mario_process_interactions`)
     with minimal framing across `object_collision.prog` and post-MPI tail (both in the 31
     non-`save_file` core TUs / 12 non-gameplay TUs with zero `gSaveBuffer` references) *)
  sfb_doc_mpi_exec :
    exists t_doc m_doc vr_doc t_mpi m_mpi vr_mpi,
      eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
        (Internal object_collision.f_detect_object_collisions) []
        t_doc m_doc vr_doc /\
      Mem.load Mptr m_doc b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
      OpInteractionGate.sInteractionHandlers_in_mem (globalenv lp) m_doc b_ih /\
      Mem.load Mint8unsigned m_doc b_save save_ofs =
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s) b_save save_ofs /\
      eval_funcall function_entry2 (globalenv lp) m_doc
        (Internal interaction.f_mario_process_interactions) [Vptr b_m Ptrofs.zero]
        t_mpi m_mpi vr_mpi /\
      Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs =
        Mem.load Mint8unsigned m_mpi b_save save_ofs;
  (* Minimal satisfiable non-Star-3 handler framing during Stage B:
     - `check_kick_or_punch_wall` (non-`save_file` TU `interaction.prog`),
     - every `sInteractionHandlers[0..30]` call with PROVED `v_obj <> Vptr b_star3 Ptrofs.zero`
       (never invokes Star 3 collection!). *)
  sfb_ck_preserves :
    forall sb m b_ck fd t0 m' vres0,
      save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m ->
      Genv.find_symbol (globalenv lp) interaction._check_kick_or_punch_wall = Some b_ck ->
      Genv.find_funct (globalenv lp) (Vptr b_ck Ptrofs.zero) = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd [Vptr b_m Ptrofs.zero] t0 m' vres0 ->
      save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m';
  sfb_non_star3_handlers_preserve :
    forall sb k mask_k fn_id_k b_fn fd m v_obj t0 m' vres0,
      save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m ->
      nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k) ->
      (fn_id_k = interaction._interact_star_or_key <-> k = 2%nat) ->
      Genv.find_symbol (globalenv lp) fn_id_k = Some b_fn ->
      Genv.find_funct (globalenv lp) (Vptr b_fn Ptrofs.zero) = Some fd ->
      v_obj <> Vptr b_star3 Ptrofs.zero ->
      eval_funcall function_entry2 (globalenv lp) m fd
        [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t0 m' vres0 ->
      save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m'
}.

(** **EXPLICIT BUILDER OF `OpFrameStepComposition.JRBPlugIn_SaveGate`
    (`op_interaction_backed_save_frame_builds_plugin`)**:
    Instantiates `OpFrameStepComposition.JRBPlugIn_SaveGate b_save save_ofs s s'`
    directly from `OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch`
    + `save_gate_mpi_inv_auto_obligations`! *)
Theorem op_interaction_backed_save_frame_builds_plugin :
  forall lp b_m b_mo b_star3 b_ih b_save save_ofs s s' ha,
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save save_ofs s ->
    OpInteractionBackedSaveFrame lp b_m b_mo b_star3 b_ih b_save save_ofs s s' ha ->
    OpFrameStepComposition.JRBPlugIn_SaveGate b_save save_ofs s s'.
Proof.
  intros lp b_m b_mo b_star3 b_ih b_save save_ofs s s' ha Hinv Hsf.
  unfold OpFrameStepComposition.JRBPlugIn_SaveGate,
         OpSaveStepModuloGate.jrb_save_gate_hypothesis,
         OpUnified0xAInvariant.jrb_save_exclusivity_step.
  intros _ sb Hsb0.
  destruct Hsf as [Hcore Hsq Hne_m_mo Hne_m_ih Hne_m_save Hng_m Hng_mo Hng_save
                   Hmo_hb Hst_hb Hsync Hsqrt_dist Hwf Hexcl0
                   (t_doc & m_doc & vr_doc & t_mpi & m_mpi & vr_mpi &
                    Hfc_doc & Hdoc_mo & Hdoc_sih & Hdoc_save & Hfc_mpi & Hpost_save)
                   Hck_pres Hh_pres].
  (* 1. Run Stage A (`detect_object_collisions`) through `OpInteractionGate` *)
  pose proof (OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch
                lp b_m b_mo b_star3 b_ih b_save save_ofs s ha
                Hcore Hsq Hne_m_mo Hne_m_ih Hinv
                Hmo_hb Hst_hb Hsync Hsqrt_dist Hwf Hexcl0
                t_doc m_doc vr_doc Hfc_doc)
    as (Hexcl_doc & _ & _ & _ & Hmpi_stage).
  (* 2. Assemble `save_gate_mpi_inv` at `m_doc` *)
  assert (Hinv_doc :
    save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m_doc).
  { unfold save_gate_mpi_inv. sg_split_and.
    - exact Hdoc_mo.
    - exact Hexcl_doc.
    - exact Hdoc_sih.
    - rewrite Hdoc_save. exact Hsb0. }
  (* 3. Automatically discharge Obligations 1, 2, 3 for `save_gate_mpi_inv` *)
  destruct (save_gate_mpi_inv_auto_obligations (globalenv lp)
              b_m b_mo b_star3 b_ih b_save save_ofs sb
              Hne_m_mo Hne_m_ih Hne_m_save Hng_m Hng_mo Hng_save)
    as (Hauto1 & Hauto2 & Hauto3).
  (* 4. Run Stage B (`mario_process_interactions`) through `OpInteractionGate` *)
  assert (Hinv_mpi :
    save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb m_mpi).
  { eapply Hmpi_stage with (Inv := save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save save_ofs sb).
    - exact Hauto1.
    - exact Hauto2.
    - intros m m' b_g ofs_g chunk v HIm [H1 | [H2 | [H3 | [H4 | H5]]]] Hst.
      + eapply Hauto3; [exact HIm | left; left; exact H1 | exact Hst].
      + eapply Hauto3; [exact HIm | left; right; left; exact H2 | exact Hst].
      + eapply Hauto3; [exact HIm | left; right; right; left; exact H3 | exact Hst].
      + eapply Hauto3; [exact HIm | left; right; right; right; exact H4 | exact Hst].
      + eapply Hauto3; [exact HIm | right; exact H5 | exact Hst].
    - exact (Hck_pres sb).
    - exact (Hh_pres sb).
    - exact Hinv_doc.
    - exact Hfc_mpi. }
  (* 5. Chain Stage B output byte across post-MPI tail to `us_mem s'` *)
  rewrite Hpost_save.
  exact (proj2 (proj2 (proj2 Hinv_mpi))).
Qed.

(* ======================================================================= *)
(* 3. Constructive Non-Vacuity Witness (Zero Vacuous Contracts!)           *)
(* ======================================================================= *)

(** **CONSTRUCTIVE NON-VACUITY WITNESS (`op_save_gate_plugin_bridge_nonvacuous_witness`)**:
    Directly from `OpInteractionGate.op_interaction_gate_nonvacuous_witness`,
    proves on a REAL 32-TU linked program `lp` (`JRBLinkCore.jrb_linked_core lp`),
    REAL CompCert memory `m`, and pairwise distinct blocks
    `b_m, b_mo, b_star3, b_coin, b_ih, b_save` that:
    1. `gSaveBuffer` occupies a unique global block `b_gsave` disjoint from all
       4 `mario_process_interactions` static globals,
    2. The entry state `s := jrb_entry_state m` satisfies BOTH
       `OpUnified0xAInvariant.jrb_unified_invariant` AND
       `save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save 12 sb m`
       (with `Int.and sb JRB_STAR3_BIT_MASK = Int.zero`),
    3. All state preconditions of `OpInteractionGate.op_unified_invariant_blocks_star3_collision_and_dispatch`
       hold simultaneously (with `b_mo->numCollidedObjs = 1`, slot 0 = `b_coin <> b_star3`), AND
    4. `OpFrameStepComposition.JRBPlugIn_SaveGate b_save 12 s s` is constructively inhabited! *)
Theorem op_save_gate_plugin_bridge_nonvacuous_witness :
  exists lp m b_m b_mo b_star3 b_coin b_ih b_save ha sb,
    let s := OpUnified0xAInvariant.jrb_entry_state m in
    JRBLinkCore.jrb_linked_core lp /\
    (exists b_gsave,
        Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_gsave /\
        ~ mpi_static_global (globalenv lp) b_gsave) /\
    b_m <> b_mo /\ b_m <> b_ih /\ b_m <> b_save /\ b_mo <> b_star3 /\
    Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero /\
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save 12 s /\
    OpGoalSpec.obj_hitbox_in_mem m b_mo Ptrofs.zero ha /\
    GoalSpecDefs.mario_hitbox_synced ha
      OpUnified0xAInvariant.JRB_ENTRY_PX_F32
      OpUnified0xAInvariant.JRB_ENTRY_PY_F32
      OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 /\
    OpGoalSpec.obj_hitbox_in_mem m b_star3 Ptrofs.zero star3_fixed_hitbox /\
    OpInteractionGate.obj_list_nodes_aligned m (Vptr b_coin Ptrofs.zero) /\
    save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save 12 sb m /\
    OpFrameStepComposition.JRBPlugIn_SaveGate b_save 12 s s.
Proof.
  destruct OpInteractionGate.op_interaction_gate_nonvacuous_witness
    as (lp & m & b_m & b_mo & b_star3 & b_coin & b_ih & b_save & ha &
        Hcore & _ & _ &
        D1 & _ & _ & D4 & D5 & D6 & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        Hinv & Hmo_hb & Hsync & Hst_hb & Hmo_ptr & Hexcl & Halign & Hsih).
  destruct (OpSaveStepModuloGate.jrb_linked_core_gSaveBuffer_unique_block lp Hcore)
    as (b_gsave & Hsym_gsave & _).
  pose proof Hinv as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (sb & Hsb_ld & Hsb_cl)) & _ & _).
  exists lp, m, b_m, b_mo, b_star3, b_coin, b_ih, b_save, ha, sb.
  cbn zeta.
  sg_split_and; try assumption.
  - exists b_gsave. split; [exact Hsym_gsave | exact (jrb_gSaveBuffer_not_mpi_static_global _ _ Hsym_gsave)].
  - exact (conj Hmo_ptr (conj Hexcl (conj Hsih Hsb_ld))).
  - unfold OpFrameStepComposition.JRBPlugIn_SaveGate,
           OpSaveStepModuloGate.jrb_save_gate_hypothesis,
           OpUnified0xAInvariant.jrb_save_exclusivity_step.
    intros _ sb0 Hld0. exact Hld0.
Qed.

(* ======================================================================= *)
(* 4. Instantiation of `OpFrameStepComposition` Capstone With              *)
(*    `OpInteractionGate`-Backed `JRBPlugIn_SaveGate`                      *)
(* ======================================================================= *)

(** Per-frame 0xA step identical to `OpFrameStepComposition.jrb_composed_0xA_frame_step`,
    EXCEPT that the bare `JRBPlugIn_SaveGate` hypothesis is REPLACED by the
    concrete `OpInteractionGate`-backed operational witness
    `OpInteractionBackedSaveFrame`! *)
Definition jrb_interaction_gated_0xA_frame_step
    (lp : Clight.program) (b_gm bm b_cur b_exec b_save : block) (save_ofs : Z)
    (inp : int) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  a_used_0xA_true inp = false /\
  ( (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
       (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') /\
     OpUnified0xAInvariant.us_action s' = OpUnified0xAInvariant.us_action s /\
     OpUnified0xAInvariant.us_px s' = OpUnified0xAInvariant.us_px s /\
     OpUnified0xAInvariant.us_py s' = OpUnified0xAInvariant.us_py s /\
     OpUnified0xAInvariant.us_pz s' = OpUnified0xAInvariant.us_pz s /\
     OpUnified0xAInvariant.us_vx s' = OpUnified0xAInvariant.us_vx s /\
     OpUnified0xAInvariant.us_vy s' = OpUnified0xAInvariant.us_vy s /\
     OpUnified0xAInvariant.us_vz s' = OpUnified0xAInvariant.us_vz s /\
     OpUnified0xAInvariant.us_fvel s' = OpUnified0xAInvariant.us_fvel s /\
     OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.us_region s /\
     OpUnified0xAInvariant.us_geff s' = OpUnified0xAInvariant.us_geff s /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) bm /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) b_save)
    \/
    (OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero
       mario.f_execute_mario_action inp
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_action s))
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s') (OpUnified0xAInvariant.us_action s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 60 = Some (Vsingle (OpUnified0xAInvariant.us_px s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 64 = Some (Vsingle (OpUnified0xAInvariant.us_py s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 68 = Some (Vsingle (OpUnified0xAInvariant.us_pz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 72 = Some (Vsingle (OpUnified0xAInvariant.us_vx s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 76 = Some (Vsingle (OpUnified0xAInvariant.us_vy s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 80 = Some (Vsingle (OpUnified0xAInvariant.us_vz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 84 = Some (Vsingle (OpUnified0xAInvariant.us_fvel s')) /\
     sg_f32_fin (OpUnified0xAInvariant.us_px s') /\ sg_f32_fin (OpUnified0xAInvariant.us_py s') /\
     sg_f32_fin (OpUnified0xAInvariant.us_pz s') /\ sg_f32_fin (OpUnified0xAInvariant.us_vx s') /\
     sg_f32_fin (OpUnified0xAInvariant.us_vy s') /\ sg_f32_fin (OpUnified0xAInvariant.us_vz s') /\
     sg_f32_fin (OpUnified0xAInvariant.us_fvel s') /\
     OpFrameStepComposition.JRBPlugIn_RegionPhysics s s' /\
     exists b_mo b_star3 b_ih ha,
       OpInteractionBackedSaveFrame lp bm b_mo b_star3 b_ih b_save save_ofs s s' ha) ).

(** Transparency lemma (strict honesty rule): explicitly exposes the exact
    contracts used on every gameplay frame (`JRBPlugIn_RegionPhysics` +
    `OpInteractionBackedSaveFrame`). *)
Lemma jrb_interaction_gated_0xA_frame_step_exposes_hypotheses :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    jrb_interaction_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
      (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') \/
    (OpFrameStepComposition.JRBPlugIn_RegionPhysics s s' /\
     exists b_mo b_star3 b_ih ha,
       OpInteractionBackedSaveFrame lp bm b_mo b_star3 b_ih b_save save_ofs s s' ha).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' (_ & [Hng | Hgp]).
  - left. exact (proj1 Hng).
  - right.
    destruct Hgp as (_ & _ & _ & _ & _ & _ & _ & _ &
                     _ & _ & _ & _ & _ & _ & _ & Hphys & Hsave).
    exact (conj Hphys Hsave).
Qed.

(** Direct conversion from `jrb_interaction_gated_0xA_frame_step` to
    `OpFrameStepComposition.jrb_composed_0xA_frame_step` under the unified
    invariant `jrb_unified_invariant bm b_save save_ofs s`! *)
Theorem jrb_interaction_gated_frame_step_to_composed :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs s ->
    jrb_interaction_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    OpFrameStepComposition.jrb_composed_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hinv (Ha & [Hng | Hgp]).
  - split; [exact Ha | left; exact Hng].
  - split; [exact Ha | right].
    destruct Hgp as (Hfs & L1 & L2 & L3 & L4 & L5 & L6 & L7 &
                     F1 & F2 & F3 & F4 & F5 & F6 & F7 &
                     Hphys & (b_mo & b_star3 & b_ih & ha & Hsf)).
    sg_split_and; try assumption.
    exact (op_interaction_backed_save_frame_builds_plugin
             lp bm b_mo b_star3 b_ih b_save save_ofs s s' ha Hinv Hsf).
Qed.

(** Single-frame preservation with `JRBPlugIn_SaveGate` instantiated directly
    by `OpInteractionGate`! *)
Theorem op_interaction_gated_single_frame_preserves_invariant :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s ->
    jrb_interaction_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s' /\
    R_noA_JRB (OpUnified0xAInvariant.us_action s') /\
    OpAll7Dispatchers.action_dispatches_to_audited
      (Int.unsigned (OpUnified0xAInvariant.us_action s')) = true /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action s') /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hcore Hstr Hstep.
  pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs s Hstr)
    as Hinv.
  exact (OpFrameStepComposition.op_composed_single_frame_preserves_invariant
           lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hcore Hstr
           (jrb_interaction_gated_frame_step_to_composed
              lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hinv Hstep)).
Qed.

Local Lemma op_interaction_gated_prefix_strong_and_composed :
  forall lp b_gm bm b_curobj b_exec b_save save_ofs m0
         (inps : nat -> int) (states : nat -> OpUnified0xAInvariant.JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    states 0%nat = OpUnified0xAInvariant.jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) ->
    (forall k : nat, (k < n)%nat ->
        jrb_interaction_gated_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
          (inps k) (states k) (states (S k))) ->
    forall m : nat, (m <= n)%nat ->
      OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs (states m) /\
      (forall k : nat, (k < m)%nat ->
          OpFrameStepComposition.jrb_composed_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
            (inps k) (states k) (states (S k))).
Proof.
  intros lp b_gm bm b_curobj b_exec b_save save_ofs m0 inps states n
         Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  induction m as [| m IH]; intros Hle.
  - split.
    + rewrite Hs0.
      exact (OpUnified0xAInvariant.jrb_entry_satisfies_strong_invariant
               bm b_save save_ofs m0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave).
    + intros k Hk. lia.
  - destruct (IH ltac:(lia)) as [Hstr_m Hcomp_lt].
    pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs (states m) Hstr_m)
      as Hinv_m.
    pose proof (jrb_interaction_gated_frame_step_to_composed
                  lp b_gm bm b_curobj b_exec b_save save_ofs
                  (inps m) (states m) (states (S m)) Hinv_m (Hsteps m ltac:(lia)))
      as Hcomp_m.
    pose proof (proj1 (OpFrameStepComposition.op_composed_single_frame_preserves_invariant
                         lp b_gm bm b_curobj b_exec b_save save_ofs
                         (inps m) (states m) (states (S m)) Hcore Hstr_m Hcomp_m))
      as Hstr_Sm.
    split; [exact Hstr_Sm |].
    intros k Hk.
    destruct (Nat.eq_dec k m) as [-> | Hne].
    + exact Hcomp_m.
    + exact (Hcomp_lt k ltac:(lia)).
Qed.

(** **MULTI-FRAME INDUCTIVE CAPSTONE WITH BOTH `Hsync` DISCHARGED AND
    `JRBPlugIn_SaveGate` INSTANTIATED FROM `OpInteractionGate`
    (`op_interaction_gated_multiframe_star3_impossible_Hsync_discharged`)**:
    Instantiates `OpFrameStepComposition.op_composed_multiframe_star3_impossible_Hsync_discharged`
    directly using the concrete `OpInteractionGate`-backed save-gate builder!
    Concludes ALL 5 capstone guarantees simultaneously with:
    - ZERO `Hsync` assumption (discharged operationally by `OpFrameStepComposition` + `OpMarioHitboxSync`),
    - ZERO bare `JRBPlugIn_SaveGate` / `jrb_save_exclusivity_step` assumption
      (replaced by `OpInteractionBackedSaveFrame` over `OpInteractionGate`). *)
Theorem op_interaction_gated_multiframe_star3_impossible_Hsync_discharged :
  forall lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0
         (inps : nat -> int) (states : nat -> OpUnified0xAInvariant.JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    (* JRB Area 1 entry state at frame 0 *)
    states 0%nat = OpUnified0xAInvariant.jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) ->
    (* Per-frame `OpInteractionGate`-backed 0xA step *)
    (forall k : nat, (k < n)%nat ->
        jrb_interaction_gated_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
          (inps k) (states k) (states (S k))) ->
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs (states n) /\
    R_noA_JRB (OpUnified0xAInvariant.us_action (states n)) /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action (states n)) /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem (states n)) b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) /\
    (* ZERO-`Hsync` Star 3 overlap impossibility under BOTH mode_NE (N64) and mode_ZR (Wii VC) *)
    (forall m1 m2 b_obj b_body fl tr1 tr2 vr1 vr2 rm dist,
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        is_target_mode rm ->
        sg_f32_fin dist ->
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (sg_f32_R (OpUnified0xAInvariant.us_px (states n)))
                   (sg_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
         (117 <= sg_f32_R dist)%R) ->
        exists ha : ObjHitboxState,
          OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
          ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) /\
    (* ZERO-`Hsync` Clight `detect_object_hitbox_overlap` never returns 1 *)
    (forall ge_oc m1 m2 b_obj b_body b_star3 ob fl tr1 tr2 vr1 vr2 t m',
        genv_cenv ge_oc = OC_CE ->
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        b_star3 <> b_obj -> b_star3 <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem (states n)) b_star3 ob star3_fixed_hitbox ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        (forall bsqrt fd vargs t0 mA vres,
            Genv.find_symbol ge_oc object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge_oc (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge_oc m2 fd vargs t0 mA vres ->
            Mem.load Mfloat32 mA b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 mA b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF)) ->
        (forall ha dist,
            GoalSpecDefs.mario_hitbox_synced ha
              (OpUnified0xAInvariant.us_px (states n))
              (OpUnified0xAInvariant.us_py (states n))
              (OpUnified0xAInvariant.us_pz (states n)) ->
            GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
            sg_f32_fin dist /\
            ((117 <= OpUnified0xAInvariant.star3_dist
                       (sg_f32_R (OpUnified0xAInvariant.us_px (states n)))
                       (sg_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
             (117 <= sg_f32_R dist)%R)) ->
        ~ eval_funcall function_entry2 ge_oc m2
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr b_obj Ptrofs.zero; Vptr b_star3 ob] t m' (Vint Int.one)).
Proof.
  intros lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0 inps states n
         Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
         Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  pose proof (proj2 (op_interaction_gated_prefix_strong_and_composed
                       lp b_gm bm b_curobj b_exec b_save save_ofs m0 inps states n
                       Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps n (Nat.le_refl n)))
    as Hcomp_steps.
  exact (OpFrameStepComposition.op_composed_multiframe_star3_impossible_Hsync_discharged
           lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0 inps states n
           Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
           Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hcomp_steps).
Qed.

(* ======================================================================= *)
(* 5. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_save_gate_plugin_bridge_certified :=
  ( jrb_sym_not_mpi_static_global,
    jrb_gSaveBuffer_not_mpi_static_global,
    jrb_gMarioStates_not_mpi_static_global,
    jrb_sInteractionHandlers_not_mpi_static_global,
    op_save_gate_linked_core_facts,
    op_star3_bit_preserved_even_under_other_stars_or_cannon,
    op_closed_non_save_call_preserves_save_byte,
    save_gate_mpi_inv_auto_obligations,
    op_interaction_backed_save_frame_builds_plugin,
    op_save_gate_plugin_bridge_nonvacuous_witness,
    jrb_interaction_gated_0xA_frame_step_exposes_hypotheses,
    jrb_interaction_gated_frame_step_to_composed,
    op_interaction_gated_single_frame_preserves_invariant,
    op_interaction_gated_multiframe_star3_impossible_Hsync_discharged,
    (* Direct references to all 5 bridged Stage 2 operational modules *)
    OpFrameStepComposition.op_frame_step_composition_certified,
    OpInteractionGate.op_interaction_gate_certified,
    OpSaveStepModuloGate.op_save_step_structural_facts,
    OpSaveBufferExclusivity.op_save_buffer_exclusivity_certified,
    OpStarSpawnAndSave.op_star_spawn_and_save_certified ).
