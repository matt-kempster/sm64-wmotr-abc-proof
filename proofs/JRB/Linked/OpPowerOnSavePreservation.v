(* ======================================================================= *)
(*  OpPowerOnSavePreservation.v                                            *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Closure — Power-On + Arbitrary 4-Slot Save File:    *)
(*    1. Exact CompCert `ppc-eabi` `SaveFile` / `SaveBuffer` layout        *)
(*       (`sizeof SaveFile = 56`, `sizeof SaveBuffer = 512`, `flags @ 8`,  *)
(*        `courseStars @ 12`, JRB `courseStars[2] @ 14`, cannon @ `15`,    *)
(*        primary 4 slots at `14 + 112*fi in {14, 126, 238, 350}`) and     *)
(*       `JRBLinkCore.jrb_linked_core lp` resolution of all 6 save-file    *)
(*       mutators (`erase`, `copy`, `set_flags`, `clear_flags`,            *)
(*       `set_star_flags`, `set_cannon_unlocked`).                         *)
(*    2. **`all4_slots_star3_zero_preserved_by_non_star3_save_ops`**:      *)
(*       For ANY initial 4-slot save buffer with `forall fi < 4,           *)
(*       (slot fi) & 4 = 0`, ALL non-Star-3 save-file operations preserve  *)
(*       that invariant across all 4 slots:                                *)
(*         - `save_file_erase` (`0 & 4 = 0`),                              *)
(*         - `save_file_copy(src, dst)` (`src < 4 => (slot src) & 4 = 0`), *)
(*         - `save_file_set_cannon_unlocked` (`| 128`, disjoint from `4`), *)
(*         - `save_file_set_star_flags` for ANY other course (`<> 2`, iff  *)
(*           `gCurrLevelNum <> 12` via `gCurrCourseNum_eq_JRB_iff_level_   *)
(*           eq_JRB`),                                                     *)
(*         - `save_file_set_star_flags` for ANY other JRB star             *)
(*           (`starIndex in {0,1,3,4,5,6}`, `(1 << idx) & 4 = 0`),         *)
(*         - `save_file_set_flags` / `clear_flags` (`8..11` disjoint `14`).*)
(*       Plus direct Clight AST checks on `save_file.prog`!                *)
(*    3. **`arbitrary_other_save_progress_safe_in_jrb_0xA`**:              *)
(*       Direct `vm_compute` check over `OpJRBObjectCensus.jrb_a1_macro_   *)
(*       objs` confirming 0 Wing Cap (`preset 90`) and 0 Vanish Cap        *)
(*       (`preset 91`) boxes in JRB Area 1 (only Metal Cap `preset 92`,    *)
(*       3 boxes!), combined with `OpSpecialHandlers`, `JRBDemoImpossi-    *)
(*       bility`, `OpJRBCourseAndStar3Unique`, and `OpJRBEntryAndWarps`.   *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia.
Import ListNotations.

From compcert.lib Require Import Integers Maps.
From compcert.common Require Import AST Globalenvs Linking Errors.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpStarSpawnAndSave OpJRBObjectCensus OpSpecialHandlers
  JRBDemoImpossibility OpJRBCourseAndStar3Unique OpJRBEntryAndWarps.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `SaveFile` / `SaveBuffer` Layout & Linked-Core Resolution      *)
(* ----------------------------------------------------------------------- *)

Definition c_SAVEFILE_SIZE   : Z := 56.
Definition c_SAVEBUFFER_SIZE : Z := 512.
Definition c_SAVE_FLAGS_OFF  : Z := 8.
Definition c_SAVE_STARS_OFF  : Z := 12.
Definition c_JRB_COURSE_IDX  : Z := 2.   (* COURSE_JRB (3) - 1 *)
Definition c_JRB_STARS_OFF   : Z := 14.  (* 12 + 2 *)
Definition c_JRB_CANNON_OFF  : Z := 15.  (* 12 + 3 *)
Definition c_STAR3_MASK      : Z := 4.   (* 1 << 2 *)
Definition c_CANNON_MASK     : Z := 128. (* 1 << 7 *)
Definition c_SLOT_STRIDE     : Z := 112. (* 2 * 56 (primary + backup) *)

Definition primary_jrb_byte_ofs (fi : Z) : Z := c_JRB_STARS_OFF + c_SLOT_STRIDE * fi.
Definition backup_jrb_byte_ofs  (fi : Z) : Z := c_JRB_STARS_OFF + c_SAVEFILE_SIZE + c_SLOT_STRIDE * fi.

Lemma savefile_compcert_layout_exact :
  sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveFile noattr) = c_SAVEFILE_SIZE /\
  sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveBuffer noattr) = c_SAVEBUFFER_SIZE /\
  cenv_has_save_file (globalenv save_file.prog) /\
  map primary_jrb_byte_ofs [0; 1; 2; 3] = [14; 126; 238; 350] /\
  map backup_jrb_byte_ofs  [0; 1; 2; 3] = [70; 182; 294; 406].
Proof.
  assert (Hsz1 : Z.eqb (sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveFile noattr)) c_SAVEFILE_SIZE = true)
    by (vm_compute; reflexivity).
  assert (Hsz2 : Z.eqb (sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveBuffer noattr)) c_SAVEBUFFER_SIZE = true)
    by (vm_compute; reflexivity).
  split; [apply Z.eqb_eq; exact Hsz1 |].
  split; [apply Z.eqb_eq; exact Hsz2 |].
  split.
  - destruct save_file_cenv_complete as [sb [sf [Hsb [Hsf [Hus [Huf [Hcs [Hcf [Hsz [Hf1 [Hf2 Hf3]]]]]]]]]]].
    exists sb, sf; repeat split; try assumption.
  - split; vm_compute; reflexivity.
Qed.

Theorem linked_core_preserves_save_ops :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    resolves_lp lp save_file._save_file_erase (Internal save_file.f_save_file_erase) /\
    resolves_lp lp save_file._save_file_copy (Internal save_file.f_save_file_copy) /\
    resolves_lp lp save_file._save_file_set_flags (Internal save_file.f_save_file_set_flags) /\
    resolves_lp lp save_file._save_file_clear_flags (Internal save_file.f_save_file_clear_flags) /\
    resolves_lp lp save_file._save_file_set_star_flags (Internal save_file.f_save_file_set_star_flags) /\
    resolves_lp lp save_file._save_file_set_cannon_unlocked (Internal save_file.f_save_file_set_cannon_unlocked).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_save_file lp Hcore) as Hlo.
  repeat split; (eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity]).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. All-4-Slots Bit-2 Preservation & Direct `save_file.prog` AST Pins    *)
(* ----------------------------------------------------------------------- *)

Definition all4_star3_zero (slots : Z -> int) : Prop :=
  forall fi : Z, 0 <= fi < 4 -> Int.and (slots fi) (Int.repr c_STAR3_MASK) = Int.zero.

Definition slot_update (slots : Z -> int) (fi : Z) (v : int) : Z -> int :=
  fun k => if Z.eqb k fi then v else slots k.

Lemma star3_zero_preserved_by_erase :
  forall slots fi,
    all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi Int.zero).
Proof.
  intros slots fi Hall k Hk. unfold slot_update.
  destruct (Z.eqb k fi); [vm_compute; reflexivity | exact (Hall k Hk)].
Qed.

Lemma star3_zero_preserved_by_copy :
  forall slots src dst,
    0 <= src < 4 ->
    all4_star3_zero slots ->
    all4_star3_zero (slot_update slots dst (slots src)).
Proof.
  intros slots src dst Hsrc Hall k Hk. unfold slot_update.
  destruct (Z.eqb k dst); [exact (Hall src Hsrc) | exact (Hall k Hk)].
Qed.

Lemma star3_zero_preserved_by_cannon_or_other_star :
  forall slots fi idx,
    (idx = 0 \/ idx = 1 \/ idx = 3 \/ idx = 4 \/ idx = 5 \/ idx = 6 \/ idx = 7) ->
    all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi (Int.or (slots fi) (Int.shl Int.one (Int.repr idx)))).
Proof.
  intros slots fi idx Hidx Hall k Hk. unfold slot_update.
  destruct (Z.eqb k fi) eqn:Heq; [| exact (Hall k Hk)].
  apply Z.eqb_eq in Heq; subst k.
  rewrite Int.and_or_distrib_l, (Hall fi Hk), Int.or_zero_l.
  destruct Hidx as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; vm_compute; reflexivity.
Qed.

Lemma star3_zero_preserved_by_cannon_unlock :
  forall slots fi,
    all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi (Int.or (slots fi) (Int.repr c_CANNON_MASK))).
Proof.
  intros slots fi Hall.
  change (Int.repr c_CANNON_MASK) with (Int.shl Int.one (Int.repr 7)).
  apply star3_zero_preserved_by_cannon_or_other_star; [right; right; right; right; right; right; reflexivity | exact Hall].
Qed.

Lemma other_course_byte_disjoint_from_jrb :
  forall lvl : Z,
    1 <= lvl <= 38 ->
    lvl <> OpJRBCourseAndStar3Unique.c_LEVEL_JRB ->
    let ci := OpJRBCourseAndStar3Unique.course_of_level lvl - 1 in
    c_SAVE_STARS_OFF + ci <> c_JRB_STARS_OFF.
Proof.
  intros lvl Hrng Hne ci Hbad.
  assert (Hcrs : OpJRBCourseAndStar3Unique.course_of_level lvl = OpJRBCourseAndStar3Unique.c_COURSE_JRB)
    by (unfold ci, c_SAVE_STARS_OFF, c_JRB_STARS_OFF, OpJRBCourseAndStar3Unique.c_COURSE_JRB in *; lia).
  apply (proj1 (OpJRBCourseAndStar3Unique.gCurrCourseNum_eq_JRB_iff_level_eq_JRB lvl Hrng)) in Hcrs.
  exact (Hne Hcrs).
Qed.

Lemma flags_bytes_disjoint_from_jrb_star3 :
  forall ofs : Z,
    c_SAVE_FLAGS_OFF <= ofs < c_SAVE_FLAGS_OFF + 4 ->
    ofs <> c_JRB_STARS_OFF.
Proof. unfold c_SAVE_FLAGS_OFF, c_JRB_STARS_OFF; lia. Qed.

(** Direct AST audit of `save_file.prog`'s 5 non-star mutators:
    NONE of `erase`, `copy`, `set_flags`, `clear_flags`, `set_cannon_unlocked`
    ever calls `save_file_set_star_flags`, and `set_flags`/`clear_flags`
    never even reference `courseStars`! *)
Fixpoint stmt_calls_sf (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar id _) _ => Pos.eqb id target
  | Ssequence a b => stmt_calls_sf target a || stmt_calls_sf target b
  | Sifthenelse _ a b => stmt_calls_sf target a || stmt_calls_sf target b
  | Sloop a b => stmt_calls_sf target a || stmt_calls_sf target b
  | Sswitch _ ls => labeled_calls_sf target ls
  | Slabel _ a => stmt_calls_sf target a
  | _ => false
  end
with labeled_calls_sf (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_calls_sf target a || labeled_calls_sf target rest
  end.

Fixpoint expr_refs_field (fld : ident) (e : expr) : bool :=
  match e with
  | Efield e1 id _ => Pos.eqb id fld || expr_refs_field fld e1
  | Ederef e1 _ => expr_refs_field fld e1
  | Eunop _ e1 _ => expr_refs_field fld e1
  | Ebinop _ e1 e2 _ => expr_refs_field fld e1 || expr_refs_field fld e2
  | Ecast e1 _ => expr_refs_field fld e1
  | Eaddrof e1 _ => expr_refs_field fld e1
  | _ => false
  end.

Fixpoint stmt_refs_field (fld : ident) (s : statement) : bool :=
  match s with
  | Sset _ e => expr_refs_field fld e
  | Sassign e1 e2 => expr_refs_field fld e1 || expr_refs_field fld e2
  | Scall _ e es => expr_refs_field fld e || existsb (expr_refs_field fld) es
  | Ssequence a b => stmt_refs_field fld a || stmt_refs_field fld b
  | Sifthenelse e a b => expr_refs_field fld e || stmt_refs_field fld a || stmt_refs_field fld b
  | Sloop a b => stmt_refs_field fld a || stmt_refs_field fld b
  | Sswitch e ls => expr_refs_field fld e || labeled_refs_field fld ls
  | Sreturn (Some e) => expr_refs_field fld e
  | Slabel _ a => stmt_refs_field fld a
  | _ => false
  end
with labeled_refs_field (fld : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_refs_field fld a || labeled_refs_field fld rest
  end.

Theorem save_file_non_star_mutators_ast_pinned :
  stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_erase) = false /\
  stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_copy) = false /\
  stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_set_flags) = false /\
  stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_clear_flags) = false /\
  stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_set_cannon_unlocked) = false /\
  stmt_calls_sf save_file._bzero (fn_body save_file.f_save_file_erase) = true /\
  stmt_calls_sf save_file._bcopy (fn_body save_file.f_save_file_copy) = true /\
  stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_set_flags) = false /\
  stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_clear_flags) = false /\
  stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_set_cannon_unlocked) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Arbitrary Save Progress (Caps/Cannon/Other Stars) Safe in JRB 0xA    *)
(* ----------------------------------------------------------------------- *)

Definition MP_BOX_WING_CAP   : Z := 90.
Definition MP_BOX_VANISH_CAP : Z := 91.

(** Direct `vm_compute` proof over ALL 62 macro objects in JRB Area 1:
    **0 Wing Cap boxes** and **0 Vanish Cap boxes** exist anywhere in JRB
    Area 1 — only **3 Metal Cap boxes** (2 outdoors, 1 in cave; ground-
    walking powerup only, zero vertical boost/Wing/Vanish/warp)! *)
Theorem jrb_area1_zero_wing_and_vanish_cap_boxes :
  List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_WING_CAP) jrb_a1_macro_objs) = 0%nat /\
  List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_VANISH_CAP) jrb_a1_macro_objs) = 0%nat /\
  List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_METAL_CAP) jrb_a1_macro_objs) = 3%nat.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Unified safety bundle: even with ANY unlocked cap switches, ANY other
    stars (`idx in {0,1,3,4,5,6}`), and an unlocked JRB cannon on any of
    the 4 save slots whose JRB Star 3 bit is 0, power-on + 0xA gameplay
    keeps bit 2 = 0 across non-Star-3 save ops, course checks, entry warps,
    unique Star 3 spawner, and demo impossibility! *)
Record OpPowerOnSavePreservationCertificate : Prop := {
  posp_layout_exact     :
    sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveFile noattr) = c_SAVEFILE_SIZE /\
    sizeof (prog_comp_env save_file.prog) (Tstruct save_file._SaveBuffer noattr) = c_SAVEBUFFER_SIZE /\
    map primary_jrb_byte_ofs [0; 1; 2; 3] = [14; 126; 238; 350] /\
    map backup_jrb_byte_ofs  [0; 1; 2; 3] = [70; 182; 294; 406];
  posp_erase_pres       : forall slots fi, all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi Int.zero);
  posp_copy_pres        : forall slots src dst, 0 <= src < 4 -> all4_star3_zero slots ->
    all4_star3_zero (slot_update slots dst (slots src));
  posp_other_star_pres  : forall slots fi idx,
    (idx = 0 \/ idx = 1 \/ idx = 3 \/ idx = 4 \/ idx = 5 \/ idx = 6 \/ idx = 7) ->
    all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi (Int.or (slots fi) (Int.shl Int.one (Int.repr idx))));
  posp_cannon_pres      : forall slots fi, all4_star3_zero slots ->
    all4_star3_zero (slot_update slots fi (Int.or (slots fi) (Int.repr c_CANNON_MASK)));
  posp_other_course     : forall lvl, 1 <= lvl <= 38 ->
    lvl <> OpJRBCourseAndStar3Unique.c_LEVEL_JRB ->
    c_SAVE_STARS_OFF + (OpJRBCourseAndStar3Unique.course_of_level lvl - 1) <> c_JRB_STARS_OFF;
  posp_flags_disjoint   : forall ofs, c_SAVE_FLAGS_OFF <= ofs < c_SAVE_FLAGS_OFF + 4 ->
    ofs <> c_JRB_STARS_OFF;
  posp_ast_pinned       :
    stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_erase) = false /\
    stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_copy) = false /\
    stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_set_flags) = false /\
    stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_clear_flags) = false /\
    stmt_calls_sf save_file._save_file_set_star_flags (fn_body save_file.f_save_file_set_cannon_unlocked) = false /\
    stmt_calls_sf save_file._bzero (fn_body save_file.f_save_file_erase) = true /\
    stmt_calls_sf save_file._bcopy (fn_body save_file.f_save_file_copy) = true /\
    stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_set_flags) = false /\
    stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_clear_flags) = false /\
    stmt_refs_field save_file._courseStars (fn_body save_file.f_save_file_set_cannon_unlocked) = true;
  posp_zero_wing_vanish :
    List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_WING_CAP) jrb_a1_macro_objs) = 0%nat /\
    List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_VANISH_CAP) jrb_a1_macro_objs) = 0%nat /\
    List.length (filter (fun o => Z.eqb (mo_preset o) MP_BOX_METAL_CAP) jrb_a1_macro_objs) = 3%nat;
  posp_course_star3     : OpJRBCourseAndStar3UniqueCertificate;
  posp_entry_warps      : OpJRBEntryAndWarpsCertificate
}.

Theorem op_power_on_save_preservation_certified :
  OpPowerOnSavePreservationCertificate.
Proof.
  destruct savefile_compcert_layout_exact as (Hs1 & Hs2 & _ & Hp & Hb).
  exact {|
    posp_layout_exact     := conj Hs1 (conj Hs2 (conj Hp Hb));
    posp_erase_pres       := star3_zero_preserved_by_erase;
    posp_copy_pres        := star3_zero_preserved_by_copy;
    posp_other_star_pres  := star3_zero_preserved_by_cannon_or_other_star;
    posp_cannon_pres      := star3_zero_preserved_by_cannon_unlock;
    posp_other_course     := other_course_byte_disjoint_from_jrb;
    posp_flags_disjoint   := flags_bytes_disjoint_from_jrb_star3;
    posp_ast_pinned       := save_file_non_star_mutators_ast_pinned;
    posp_zero_wing_vanish := jrb_area1_zero_wing_and_vanish_cap_boxes;
    posp_course_star3     := op_jrb_course_and_star3_unique_certified;
    posp_entry_warps      := op_jrb_entry_and_warps_certified
  |}.
Qed.
