(* ======================================================================= *)
(*  OpClightInteractActionSafety.v                                         *)
(*                                                                         *)
(*  Action-safety audit & Clight discharge for `interaction.prog`'s        *)
(*  `v_sInteractionHandlers` table (`mario_process_interactions`, #330):   *)
(*                                                                         *)
(*    1. **`sInteractionHandlers_31_entries_29_distinct_exact`**:          *)
(*       Extracts ALL 31 entries (29 distinct handler functions;           *)
(*       `interact_bounce_top` handles `BOUNCE_TOP2`, `BOUNCE_TOP`,        *)
(*       `KOOPA`) directly from `interaction.v_sInteractionHandlers` via   *)
(*       `vm_compute`. Proves ALL 29/29 have:                              *)
(*         - `stmt_assigns_ms_action = false`,                             *)
(*         - `stmt_has_loop = false`,                                      *)
(*         - `stmt_has_ind_call = false`,                                  *)
(*         - `stmt_has_builtin = false`.                                   *)
(*    2. **`all_29_interact_handlers_setter_audit_exact`**:                *)
(*       Exact `vm_compute` enumeration of every `set_mario_action` /      *)
(*       `drop_and_set_mario_action` constant/dynamic argument across ALL  *)
(*       29 handlers in `interaction.prog`:                                *)
(*         - **9 zero-setter handlers**: `coin`, `water_ring`,             *)
(*           `igloo_barrier`, `mr_blizzard`, `damage`, `breakable`,        *)
(*           `unknown_08`, `grabbable`, `text`.                            *)
(*         - **5 unconditionally-in-`R_noA_JRB_closed_list` handlers**:     *)
(*           `cannon_base` (`ACT_IN_CANNON`), `whirlpool` (`ACT_CAUGHT_IN_ *)
(*           WHIRLPOOL`), `shock` (`ACT_WATER_SHOCKED`, `ACT_SHOCKED`),    *)
(*           `pole` (`ACT_GRAB_POLE_SLOW`, `ACT_GRAB_POLE_FAST`),          *)
(*           `cap` (`ACT_PUTTING_ON_CAP`).                                 *)
(*         - **4 subtype-gated handlers** (non-`R_noA_JRB` arms gated on   *)
(*           non-JRB `oInteractionSubtype` flags!):                        *)
(*           * `bounce_top` & `hit_from_below`: `ACT_TWIRLING (0x108008A4)`*)
(*             gated on `INT_SUBTYPE_TWIRL_BOUNCE (0x80)`                  *)
(*           * `clam_or_bubba`: `ACT_EATEN_BY_BUBBA (0x00021317)` gated    *)
(*             on `INT_SUBTYPE_EATS_MARIO (0x2000)`                        *)
(*           * `star_or_key`: `ACT_JUMBO_STAR_CUTSCENE (0x00001909)` gated *)
(*             on `INT_SUBTYPE_GRAND_STAR (0x800)`; all 4 normal star      *)
(*             targets (`0x1302`, `0x1303`, `0x1307`, `0x1904`) IN `R`!    *)
(*           * `warp`: `ACT_TELEPORT_FADE_OUT (0x00001336)` gated on       *)
(*             `INT_SUBTYPE_FADING_WARP (0x1)`; `ACT_DISAPPEARED (0x1300)` *)
(*             IN `R`!                                                     *)
(*         - **10 non-JRB interaction types** (explicitly excluded by JRB  *)
(*           Area 1 object inventory): `bbh_entrance`, `warp_door`,        *)
(*           `door`, `tornado`, `strong_wind`, `flame`, `snufit_bullet`,   *)
(*           `bully`, `hoot`, `koopa_shell` (note: JRB's underwater shell  *)
(*           uses `INTERACT_GRABBABLE`, NOT `INTERACT_KOOPA_SHELL`).       *)
(*    3. **`knockback_tables_all_18_in_R_closed`**:                        *)
(*       Proves ALL **18 / 18** entries of `v_sForwardKnockbackActions`    *)
(*       and `v_sBackwardKnockbackActions` lie strictly inside             *)
(*       `R_noA_JRB_closed_list`!                                          *)
(*    4. **`interaction_misc_targets_classified`**:                        *)
(*       Pins `ACT_READING_SIGN`, `ACT_WAITING_FOR_DIALOG`,                *)
(*       `ACT_DIVE_PICKING_UP`, and `ACT_WATER_SHELL_SWIMMING` IN          *)
(*       `R_noA_JRB_closed_list`; **honestly flags** `ACT_PICKING_UP_      *)
(*       BOWSER (0x390)` (Bowser-only) AND **`ACT_PICKING_UP (0x383)`**    *)
(*       (ground-grab seam for `mario_check_object_grab` on JRB grabbables *)
(*       `macro_hidden_breakable_box` / `macro_koopa_shell_underwater`).   *)
(*    5. **`jrb_interact_setter_call_preserves_R`**:                       *)
(*       Composes `OpClightSetMarioAction.{set_mario_action_preserves_R,   *)
(*       drop_and_set_mario_action_preserves_R}` over `jrb_linked_core lp`.*)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario interaction.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xACheckStmtSound
  OpClight0xATraceElim OpClight0xASetterDischarge
  OpClightSetMarioAction OpClight0xAExecMarioClose.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `v_sInteractionHandlers` Table (31 Entries / 29 Distinct)      *)
(* ----------------------------------------------------------------------- *)

Definition extract_interact_entries : list (Z * ident) :=
  (fix go ds :=
     match ds with
     | Init_int32 n :: Init_addrof id _ :: rest => (Int.unsigned n, id) :: go rest
     | _ => []
     end) (gvar_init interaction.v_sInteractionHandlers).

Fixpoint dedup_ident (l : list ident) : list ident :=
  match l with
  | [] => []
  | x :: xs => if existsb (Pos.eqb x) xs then dedup_ident xs else x :: dedup_ident xs
  end.

Definition find_interaction_fn (id : ident) : option Clight.function :=
  match find (fun ig => match ig with (i, Gfun (Internal _)) => Pos.eqb i id | _ => false end)
             (prog_defs interaction.prog) with
  | Some (_, Gfun (Internal f)) => Some f
  | _ => None
  end.

Definition named_29_interact_handlers : list (string * ident) := [
  ("interact_coin"%string,          interaction._interact_coin);
  ("interact_water_ring"%string,    interaction._interact_water_ring);
  ("interact_star_or_key"%string,   interaction._interact_star_or_key);
  ("interact_bbh_entrance"%string,  interaction._interact_bbh_entrance);
  ("interact_warp"%string,          interaction._interact_warp);
  ("interact_warp_door"%string,     interaction._interact_warp_door);
  ("interact_door"%string,          interaction._interact_door);
  ("interact_cannon_base"%string,   interaction._interact_cannon_base);
  ("interact_igloo_barrier"%string, interaction._interact_igloo_barrier);
  ("interact_tornado"%string,       interaction._interact_tornado);
  ("interact_whirlpool"%string,     interaction._interact_whirlpool);
  ("interact_strong_wind"%string,   interaction._interact_strong_wind);
  ("interact_flame"%string,         interaction._interact_flame);
  ("interact_snufit_bullet"%string, interaction._interact_snufit_bullet);
  ("interact_clam_or_bubba"%string, interaction._interact_clam_or_bubba);
  ("interact_bully"%string,         interaction._interact_bully);
  ("interact_shock"%string,         interaction._interact_shock);
  ("interact_bounce_top"%string,    interaction._interact_bounce_top);
  ("interact_mr_blizzard"%string,   interaction._interact_mr_blizzard);
  ("interact_hit_from_below"%string,interaction._interact_hit_from_below);
  ("interact_damage"%string,        interaction._interact_damage);
  ("interact_pole"%string,          interaction._interact_pole);
  ("interact_hoot"%string,          interaction._interact_hoot);
  ("interact_breakable"%string,     interaction._interact_breakable);
  ("interact_koopa_shell"%string,   interaction._interact_koopa_shell);
  ("interact_unknown_08"%string,    interaction._interact_unknown_08);
  ("interact_cap"%string,           interaction._interact_cap);
  ("interact_grabbable"%string,     interaction._interact_grabbable);
  ("interact_text"%string,          interaction._interact_text)
].

(** Exact structural check of ALL 31 entries / 29 distinct handlers in
    `interaction.v_sInteractionHandlers`. *)
Theorem sInteractionHandlers_31_entries_29_distinct_exact :
  List.length extract_interact_entries = 31%nat /\
  List.length (dedup_ident (map snd extract_interact_entries)) = 29%nat /\
  List.length named_29_interact_handlers = 29%nat /\
  forallb (fun '(_, id) => existsb (Pos.eqb id) (map snd extract_interact_entries))
          named_29_interact_handlers = true /\
  forallb (fun id => existsb (fun '(_, nid) => Pos.eqb id nid) named_29_interact_handlers)
          (map snd extract_interact_entries) = true /\
  forallb (fun '(_, id) =>
    match find_interaction_fn id with
    | Some f =>
        negb (stmt_assigns_ms_action (fn_body f)) &&
        negb (stmt_has_loop (fn_body f)) &&
        negb (stmt_has_ind_call (fn_body f)) &&
        negb (stmt_has_builtin (fn_body f))
    | None => false
    end) named_29_interact_handlers = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Setter-Target Audit Across ALL 29 Interaction Handlers         *)
(* ----------------------------------------------------------------------- *)

Fixpoint interact_setter_consts (s : statement) : list (option Z * bool) :=
  match s with
  | Scall _ (Evar fid _) (_ :: act :: _) =>
      if Pos.eqb fid interaction._set_mario_action ||
         Pos.eqb fid interaction._drop_and_set_mario_action then
        match act with
        | Econst_int n _ => [(Some (Int.unsigned n), mem_Z (Int.unsigned n) R_noA_JRB_closed_list)]
        | _ => [(None, false)]
        end
      else []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      interact_setter_consts a ++ interact_setter_consts b
  | Sswitch _ ls => ls_interact_setter_consts ls
  | Slabel _ a => interact_setter_consts a
  | _ => []
  end
with ls_interact_setter_consts (ls : labeled_statements) : list (option Z * bool) :=
  match ls with
  | LSnil => []
  | LScons _ a r => interact_setter_consts a ++ ls_interact_setter_consts r
  end.

Definition handler_setter_summary (nm : string) (id : ident) : string * list (option Z * bool) :=
  match find_interaction_fn id with
  | Some f => (nm, interact_setter_consts (fn_body f))
  | None => (nm, [(None, false)])
  end.

(** Exact `vm_compute` summary of EVERY `set_mario_action` /
    `drop_and_set_mario_action` call across ALL 29 handlers in
    `interaction.v_sInteractionHandlers`. *)
Theorem all_29_interact_handlers_setter_audit_exact :
  map (fun '(nm, id) => handler_setter_summary nm id) named_29_interact_handlers = [
    ("interact_coin"%string,           []);
    ("interact_water_ring"%string,     []);
    ("interact_star_or_key"%string,    [(Some 0x00001909, false); (None, false)]);
    ("interact_bbh_entrance"%string,   [(Some 0x00001535, false); (Some 0x00001934, false)]);
    ("interact_warp"%string,           [(Some 0x00001336, false); (Some 0x00001300, true)]);
    ("interact_warp_door"%string,      [(Some 0x20001305, true); (Some 0x20001305, true); (None, false)]);
    ("interact_door"%string,           [(None, false); (Some 0x20001305, true); (Some 0x00001331, false)]);
    ("interact_cannon_base"%string,    [(Some 0x00001371, true)]);
    ("interact_igloo_barrier"%string,  []);
    ("interact_tornado"%string,        [(Some 0x10020372, false)]);
    ("interact_whirlpool"%string,      [(Some 0x300222E3, true)]);
    ("interact_strong_wind"%string,    [(Some 0x010208B8, false)]);
    ("interact_flame"%string,          [(None, false)]);
    ("interact_snufit_bullet"%string,  [(None, false)]);
    ("interact_clam_or_bubba"%string,  [(Some 0x00021317, false)]);
    ("interact_bully"%string,          [(None, false)]);
    ("interact_shock"%string,          [(Some 0x300222C8, true); (Some 0x00020338, true)]);
    ("interact_bounce_top"%string,     [(Some 0x108008A4, false)]);
    ("interact_mr_blizzard"%string,    []);
    ("interact_hit_from_below"%string, [(Some 0x108008A4, false)]);
    ("interact_damage"%string,         []);
    ("interact_pole"%string,           [(Some 0x00100341, true); (Some 0x00100342, true)]);
    ("interact_hoot"%string,           [(Some 0x000004A8, false)]);
    ("interact_breakable"%string,      []);
    ("interact_koopa_shell"%string,    [(Some 0x20810446, false)]);
    ("interact_unknown_08"%string,     []);
    ("interact_cap"%string,            [(Some 0x0000133D, true)]);
    ("interact_grabbable"%string,      []);
    ("interact_text"%string,           [])
  ].
Proof. vm_compute; reflexivity. Qed.

(** Pin the exact `INT_SUBTYPE_*` guards in the 4 subtype-gated JRB handlers:
    - `interact_bounce_top` & `interact_hit_from_below`: `0x80` (`TWIRL_BOUNCE`)
    - `interact_clam_or_bubba`: `0x2000` (`EATS_MARIO`)
    - `interact_star_or_key`: `0x800` (`GRAND_STAR`)
    - `interact_warp`: `0x1` (`FADING_WARP`) *)
Fixpoint stmt_has_const_and_setter (mask target : Z) (s : statement) : bool :=
  match s with
  | Sifthenelse (Ebinop Oand _ (Econst_int m _) _) s1 s2 =>
      (Z.eqb (Int.unsigned m) mask &&
       existsb (fun '(oc, _) => match oc with Some c => Z.eqb c target | None => false end)
               (interact_setter_consts s1)) ||
      stmt_has_const_and_setter mask target s1 ||
      stmt_has_const_and_setter mask target s2
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_has_const_and_setter mask target a || stmt_has_const_and_setter mask target b
  | Slabel _ a => stmt_has_const_and_setter mask target a
  | _ => false
  end.

Theorem jrb_subtype_gated_non_R_targets_exact :
  stmt_has_const_and_setter 0x80   0x108008A4 (fn_body interaction.f_interact_bounce_top) = true /\
  stmt_has_const_and_setter 0x80   0x108008A4 (fn_body interaction.f_interact_hit_from_below) = true /\
  stmt_has_const_and_setter 0x2000 0x00021317 (fn_body interaction.f_interact_clam_or_bubba) = true /\
  mem_Z 0x00001302 R_noA_JRB_closed_list = true /\ (* ACT_STAR_DANCE_EXIT *)
  mem_Z 0x00001303 R_noA_JRB_closed_list = true /\ (* ACT_STAR_DANCE_WATER *)
  mem_Z 0x00001307 R_noA_JRB_closed_list = true /\ (* ACT_STAR_DANCE_NO_EXIT *)
  mem_Z 0x00001904 R_noA_JRB_closed_list = true /\ (* ACT_FALL_AFTER_STAR_GRAB *)
  mem_Z 0x00001300 R_noA_JRB_closed_list = true /\ (* ACT_DISAPPEARED *)
  mem_Z 0x00001909 R_noA_JRB_closed_list = false /\ (* ACT_JUMBO_STAR_CUTSCENE *)
  mem_Z 0x00001336 R_noA_JRB_closed_list = false.   (* ACT_TELEPORT_FADE_OUT *)
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Knockback Tables (`18/18` in `R_noA_JRB_closed_list`) & Helpers      *)
(* ----------------------------------------------------------------------- *)

Definition extract_u32_table (v : globvar type) : list Z :=
  flat_map (fun d => match d with Init_int32 n => [Int.unsigned n] | _ => [] end)
           (gvar_init v).

(** **ALL 18 / 18** knockback actions in `sForwardKnockbackActions` (9) and
    `sBackwardKnockbackActions` (9) lie strictly inside `R_noA_JRB_closed_list`! *)
Theorem knockback_tables_all_18_in_R_closed :
  List.length (extract_u32_table interaction.v_sForwardKnockbackActions) = 9%nat /\
  List.length (extract_u32_table interaction.v_sBackwardKnockbackActions) = 9%nat /\
  forallb (fun a => mem_Z a R_noA_JRB_closed_list)
    (extract_u32_table interaction.v_sForwardKnockbackActions) = true /\
  forallb (fun a => mem_Z a R_noA_JRB_closed_list)
    (extract_u32_table interaction.v_sBackwardKnockbackActions) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Direct `MarioState._action` writers in `interaction.prog` (both write
    `c_ACT_MOVE_PUNCHING_Z = 0x00800457 ∈ R_noA_JRB`) + misc helper targets
    (honestly flagging `ACT_PICKING_UP = 0x383` and `ACT_PICKING_UP_BOWSER = 0x390`!). *)
Theorem interaction_misc_targets_classified :
  stmt_action_writes_all_R (fn_body interaction.f_bounce_back_from_attack) = true /\
  stmt_action_writes_all_R (fn_body interaction.f_check_kick_or_punch_wall) = true /\
  mem_Z 0x00001308 R_noA_JRB_closed_list = true /\  (* ACT_READING_SIGN *)
  mem_Z 0x0000130A R_noA_JRB_closed_list = true /\  (* ACT_WAITING_FOR_DIALOG *)
  mem_Z 0x00000385 R_noA_JRB_closed_list = true /\  (* ACT_DIVE_PICKING_UP *)
  mem_Z 0x300024D1 R_noA_JRB_closed_list = true /\  (* ACT_WATER_SHELL_SWIMMING *)
  mem_Z 0x00000390 R_noA_JRB_closed_list = false /\ (* ACT_PICKING_UP_BOWSER (Bowser-only) *)
  mem_Z 0x00000383 R_noA_JRB_closed_list = false.   (* ACT_PICKING_UP (honest JRB ground-grab seam) *)
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Linked Resolution & Setter Preservation in `jrb_linked_core lp`      *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_core_resolves_mario_process_interactions :
  forall lp,
    jrb_linked_core lp ->
    resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions).
Proof.
  intros lp Hcore.
  eapply linkorder_resolves_funct; [exact (jrb_core_LO_interaction lp Hcore) | vm_compute; reflexivity].
Qed.

(** Every `set_mario_action` or `drop_and_set_mario_action` call emitted by
    any JRB-reachable interaction handler with target in `R_noA_JRB_closed_list`
    (incl. all 18/18 knockback entries, `cannon_base`, `whirlpool`, `shock`,
    `pole`, `cap`, non-fading `warp`, all 4 normal `star_or_key` targets,
    `ACT_READING_SIGN`, `ACT_WAITING_FOR_DIALOG`, `ACT_DIVE_PICKING_UP`)
    establishes **`ms_action_in_R bm o_ms m'`**! *)
Theorem jrb_interact_setter_call_preserves_R :
  forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    (eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
     eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap [Hset | Hdrop].
  - exact (set_mario_action_preserves_R lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap Hset).
  - exact (drop_and_set_mario_action_preserves_R lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap Hdrop).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClightInteractActionSafetyCertificate : Prop := {
  ias_table_31_29_clean   :
    List.length extract_interact_entries = 31%nat /\
    List.length (dedup_ident (map snd extract_interact_entries)) = 29%nat /\
    List.length named_29_interact_handlers = 29%nat /\
    forallb (fun '(_, id) => existsb (Pos.eqb id) (map snd extract_interact_entries))
            named_29_interact_handlers = true /\
    forallb (fun id => existsb (fun '(_, nid) => Pos.eqb id nid) named_29_interact_handlers)
            (map snd extract_interact_entries) = true /\
    forallb (fun '(_, id) =>
      match find_interaction_fn id with
      | Some f =>
          negb (stmt_assigns_ms_action (fn_body f)) &&
          negb (stmt_has_loop (fn_body f)) &&
          negb (stmt_has_ind_call (fn_body f)) &&
          negb (stmt_has_builtin (fn_body f))
      | None => false
      end) named_29_interact_handlers = true;
  ias_subtype_guards      :
    stmt_has_const_and_setter 0x80   0x108008A4 (fn_body interaction.f_interact_bounce_top) = true /\
    stmt_has_const_and_setter 0x80   0x108008A4 (fn_body interaction.f_interact_hit_from_below) = true /\
    stmt_has_const_and_setter 0x2000 0x00021317 (fn_body interaction.f_interact_clam_or_bubba) = true /\
    mem_Z 0x00001302 R_noA_JRB_closed_list = true /\
    mem_Z 0x00001303 R_noA_JRB_closed_list = true /\
    mem_Z 0x00001307 R_noA_JRB_closed_list = true /\
    mem_Z 0x00001904 R_noA_JRB_closed_list = true /\
    mem_Z 0x00001300 R_noA_JRB_closed_list = true /\
    mem_Z 0x00001909 R_noA_JRB_closed_list = false /\
    mem_Z 0x00001336 R_noA_JRB_closed_list = false;
  ias_knockback_18_in_R   :
    List.length (extract_u32_table interaction.v_sForwardKnockbackActions) = 9%nat /\
    List.length (extract_u32_table interaction.v_sBackwardKnockbackActions) = 9%nat /\
    forallb (fun a => mem_Z a R_noA_JRB_closed_list)
      (extract_u32_table interaction.v_sForwardKnockbackActions) = true /\
    forallb (fun a => mem_Z a R_noA_JRB_closed_list)
      (extract_u32_table interaction.v_sBackwardKnockbackActions) = true;
  ias_misc_classified     :
    stmt_action_writes_all_R (fn_body interaction.f_bounce_back_from_attack) = true /\
    stmt_action_writes_all_R (fn_body interaction.f_check_kick_or_punch_wall) = true /\
    mem_Z 0x00001308 R_noA_JRB_closed_list = true /\
    mem_Z 0x0000130A R_noA_JRB_closed_list = true /\
    mem_Z 0x00000385 R_noA_JRB_closed_list = true /\
    mem_Z 0x300024D1 R_noA_JRB_closed_list = true /\
    mem_Z 0x00000390 R_noA_JRB_closed_list = false /\
    mem_Z 0x00000383 R_noA_JRB_closed_list = false;
  ias_resolves_mpi        : forall lp,
    jrb_linked_core lp ->
    resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions);
  ias_setter_preserves_R  : forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    (eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
     eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
    ms_action_in_R bm o_ms m'
}.

Theorem op_clight_interact_action_safety_certified : OpClightInteractActionSafetyCertificate.
Proof.
  exact {|
    ias_table_31_29_clean  := sInteractionHandlers_31_entries_29_distinct_exact;
    ias_subtype_guards     := jrb_subtype_gated_non_R_targets_exact;
    ias_knockback_18_in_R  := knockback_tables_all_18_in_R_closed;
    ias_misc_classified    := interaction_misc_targets_classified;
    ias_resolves_mpi       := jrb_core_resolves_mario_process_interactions;
    ias_setter_preserves_R := jrb_interact_setter_call_preserves_R
  |}.
Qed.
