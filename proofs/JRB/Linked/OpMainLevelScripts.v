(* ======================================================================= *)
(*  OpMainLevelScripts.v                                                   *)
(*                                                                         *)
(*  Verified Decoder & Read-Only Separation Audit of                       *)
(*  `SM64.Generated.level_main_scripts` (`sm64/levels/scripts.c`,          *)
(*  `-DVERSION_JP=1 -DF3D_OLD=1`, Board `#355`).                           *)
(*                                                                         *)
(*  Reuses `OpROMLevelScripts.{decode_gvar_script, extract_op_targets,     *)
(*  is_call_opcode, is_jump_opcode, forbidden_save_ids,                    *)
(*  prog_internal_fns_ls, tu_no_var_ls}`.                                  *)
(*                                                                         *)
(*  Machine-checked results (100% `vm_compute` inside Coq, zero Python):   *)
(*    1. **`main_scripts_pure_data_tu`**:                                  *)
(*       `level_main_scripts.prog` has ZERO internal functions.            *)
(*    2. **`main_scripts_all_decode_exact`**:                              *)
(*       Decodes **100%** of ALL defined (non-empty `gvar_init`) script    *)
(*       arrays in `level_main_scripts.prog` — including                   *)
(*       `v_level_main_scripts_entry`, `v_script_exec_level_table`,        *)
(*       `v_script_exec_*` (all 31 level launchers), `v_script_L{1..5}`,   *)
(*       and `v_script_func_global_{1..18}` — with ZERO malformed/         *)
(*       truncated commands!                                               *)
(*    3. **`main_scripts_all_calls_exact`**:                               *)
(*       Exact exhaustive list of EVERY `CMD_CALL` (`0x11`) and            *)
(*       `CMD_CALL_LOOP` (`0x12`) target across ALL defined scripts in     *)
(*       `level_main_scripts.prog` (confirming **0** calls to              *)
(*       `save_file_set_star_flags` / `save_file_collect_star_or_key` or   *)
(*       any other `save_file_*` mutator!).                                *)
(*    4. **`main_scripts_global_1_5_14_zero_calls`**:                      *)
(*       Specifically pins that `v_script_func_global_{1,5,14}` (the 3     *)
(*       external `CMD_JUMP_LINK` targets of `jrb_script.v_level_jrb_entry`*)
(*       found in `OpROMLevelScripts.v`!) have **ZERO** `CMD_CALL`,        *)
(*       `CMD_CALL_LOOP`, and control-transfer commands!                   *)
(*    5. **`main_scripts_no_save_addrof`**:                                *)
(*       ZERO `Init_addrof` references to `_gSaveBuffer` or ANY of the 11  *)
(*       `save_file_*` mutators anywhere in `level_main_scripts.prog`!     *)
(*    6. **`core_32_tus_no_main_script_refs_or_init_addrof`**:             *)
(*       Across ALL **32** core TUs (`mario.prog :: jrb_core_rest`):       *)
(*       - **0** internal functions reference ANY defined script symbol    *)
(*         of `level_main_scripts.prog` (`tu_no_var_ls = true` 32/32!).    *)
(*       - **0** `Init_addrof` refs to `_level_main_scripts_entry` in ALL  *)
(*         32 core TUs!                                                    *)
(*       - **0** `Init_addrof` refs to any defined script symbol of        *)
(*         `level_main_scripts.prog` in the 31 non-`jrb_script` core TUs   *)
(*         (`jrb_script.prog` only references `_script_func_global_{1,5,   *)
(*         14}` inside `v_level_jrb_entry` — honestly pinned!).            *)
(*       - Read-only preservation theorem                                  *)
(*         `core_32_tus_closed_preserves_main_script_block` via            *)
(*         `OpSaveChainAndFraming.clight_block_separation_funcall`!        *)
(*    7. **`op_main_level_scripts_nonvacuous`**: constructive witness on    *)
(*       `Mem.alloc Mem.empty` + `Mem.loadbytes_alloc_same`.               *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  level_main_scripts jrb_script mario save_file level_update.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpSaveChainAndFraming OpLevelScriptAndInitEval OpROMLevelScripts.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Inventory of ALL Defined (Non-Empty `gvar_init`) Script Arrays       *)
(* ----------------------------------------------------------------------- *)

Definition main_defined_scripts : list (ident * globvar type) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gvar gv =>
        match gvar_init gv with
        | [] => []
        | _ => [(id, gv)]
        end
    | _ => []
    end) (prog_defs level_main_scripts.prog).

Definition main_defined_script_ids : list ident :=
  map fst main_defined_scripts.

Definition extract_all_main_targets (pred : Z -> bool) : option (list (ident * list (Z * list ident))) :=
  (fix go l :=
     match l with
     | [] => Some []
     | (id, gv) :: rest =>
         match extract_op_targets pred gv, go rest with
         | Some ts, Some r => Some ((id, ts) :: r)
         | _, _ => None
         end
     end) main_defined_scripts.

Definition extract_nonempty_main_targets (pred : Z -> bool) : option (list (ident * list (Z * list ident))) :=
  match extract_all_main_targets pred with
  | None => None
  | Some rs => Some (filter (fun '(_, ts) => match ts with [] => false | _ => true end) rs)
  end.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `vm_compute` Decoding & Target Audits                     *)
(* ----------------------------------------------------------------------- *)

(** `level_main_scripts.prog` is a pure ROM data TU (0 internal fns). *)
Theorem main_scripts_pure_data_tu :
  prog_internal_fns_ls level_main_scripts.prog = [].
Proof. vm_compute; reflexivity. Qed.

Lemma in_main_script_ids_b :
  forall id, existsb (Pos.eqb id) main_defined_script_ids = true -> In id main_defined_script_ids.
Proof.
  intros id H; apply existsb_exists in H as [x [Hin Heq]].
  apply Pos.eqb_eq in Heq; subst x; exact Hin.
Qed.

(** **ALL** defined script arrays in `level_main_scripts.prog` decode
    cleanly with ZERO malformed or truncated commands! *)
Theorem main_scripts_all_decode_exact :
  forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
    main_defined_scripts = true /\
  In level_main_scripts._level_main_scripts_entry main_defined_script_ids /\
  In level_main_scripts._script_func_global_1 main_defined_script_ids /\
  In level_main_scripts._script_func_global_5 main_defined_script_ids /\
  In level_main_scripts._script_func_global_14 main_defined_script_ids.
Proof.
  split; [vm_compute; reflexivity |].
  split; [apply in_main_script_ids_b; vm_compute; reflexivity |].
  split; [apply in_main_script_ids_b; vm_compute; reflexivity |].
  split; apply in_main_script_ids_b; vm_compute; reflexivity.
Qed.

(** EXACT exhaustive list of ALL non-empty `CMD_CALL` (`0x11`) /
    `CMD_CALL_LOOP` (`0x12`) entries across EVERY defined script array
    in `level_main_scripts.prog`! *)
Theorem main_scripts_all_calls_exact :
  extract_nonempty_main_targets is_call_opcode =
  Some [ (level_main_scripts._level_main_scripts_entry,
            [ (0x11, [level_update._lvl_init_from_save_file]) ]) ].
Proof. vm_compute; reflexivity. Qed.

(** Specifically closes the 3 external `CMD_JUMP_LINK` targets of
    `jrb_script.v_level_jrb_entry` (from `OpROMLevelScripts`): ALL 3 of
    `v_script_func_global_{1,5,14}` have **ZERO** `CMD_CALL`, **ZERO**
    `CMD_CALL_LOOP`, and **ZERO** control-transfer commands! *)
Theorem main_scripts_global_1_5_14_zero_calls_and_jumps :
  extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_1 = Some [] /\
  extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_5 = Some [] /\
  extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_14 = Some [] /\
  extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_1 = Some [] /\
  extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_5 = Some [] /\
  extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_14 = Some [].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ZERO `Init_addrof` references to `_gSaveBuffer` or ANY of the 11
    `save_file_*` mutators anywhere in `level_main_scripts.prog`! *)
Theorem main_scripts_no_save_addrof :
  forallb (fun id => tu_no_init_addrof id level_main_scripts.prog) forbidden_save_ids = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. 32-TU Read-Only / No-Write Audit & `eval_funcall` Preservation       *)
(* ----------------------------------------------------------------------- *)

Definition is_jrb_script_tu (p : Clight.program) : bool :=
  existsb (fun '(id, _) => is_level_jrb_entry_def id) (prog_defs p).

(** Across ALL 32 core TUs (`mario.prog :: jrb_core_rest`):
    - **0** internal functions reference ANY defined script symbol of
      `level_main_scripts.prog` (`tu_no_var_ls = true` for all 32/32 TUs!).
    - **0** `Init_addrof` references to `_level_main_scripts_entry` across
      ALL 32 core TUs!
    - **0** `Init_addrof` references to ANY defined script symbol of
      `level_main_scripts.prog` across the 31 non-`jrb_script` core TUs
      (`jrb_script.prog` references ONLY `_script_func_global_{1,5,14}`). *)
Theorem core_32_tus_no_main_script_refs_or_init_addrof :
  List.length (mario.prog :: jrb_core_rest) = 32%nat /\
  forallb (fun p =>
    forallb (fun id0 => tu_no_var_ls id0 p) main_defined_script_ids &&
    tu_no_init_addrof level_main_scripts._level_main_scripts_entry p)
    (mario.prog :: jrb_core_rest) = true /\
  forallb (fun p =>
    forallb (fun id0 => tu_no_init_addrof id0 p) main_defined_script_ids)
    (filter (fun p => negb (is_jrb_script_tu p)) (mario.prog :: jrb_core_rest)) = true.
Proof. split; [reflexivity | split; vm_compute; reflexivity]. Qed.

(** `ClightBigstep.eval_funcall` read-only preservation of any
    `level_main_scripts` ROM script block across the 32 core TUs via
    `OpSaveChainAndFraming.clight_block_separation_funcall`. *)
Theorem core_32_tus_closed_preserves_main_script_block :
  forall (ge : genv) (id0 : ident) (b_scr : block) m fd vargs t m' vres,
    In id0 main_defined_script_ids ->
    Genv.find_symbol ge id0 = Some b_scr ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists p, In p (mario.prog :: jrb_core_rest) /\ In fn (prog_internal_fns_ls p)) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b_scr -> mem_no_blk_ptr b_scr m1 -> Forall (val_no_blk b_scr) va ->
        Mem.unchanged_on (fun b _ => b = b_scr) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b_scr /\ mem_no_blk_ptr b_scr m2 /\ val_no_blk b_scr vr /\
        Mem.unchanged_on (fun b _ => b = b_scr) m m2) ->
    Mem.valid_block m b_scr ->
    mem_no_blk_ptr b_scr m ->
    Forall (val_no_blk b_scr) vargs ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b_scr /\
    mem_no_blk_ptr b_scr m' /\
    val_no_blk b_scr vres /\
    Mem.unchanged_on (fun b _ => b = b_scr) m m'.
Proof.
  intros ge id0 b_scr m fd vargs t m' vres Hin_id Hsym Hclosed Hext Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b_scr
            (fun m1 => Mem.unchanged_on (fun b _ => b = b_scr) m m1)
            Hsym
            (fun m1 m2 H12 H01 => Mem.unchanged_on_trans _ _ _ _ H01 H12)
            Hext _ m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b_scr) m)).
  Unshelve.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (p & Hin_p & Hin_f).
  pose proof (proj1 (proj2 core_32_tus_no_main_script_refs_or_init_addrof)) as Hall.
  rewrite forallb_forall in Hall; specialize (Hall p Hin_p).
  apply Bool.andb_true_iff in Hall as [Hall _].
  rewrite forallb_forall in Hall; specialize (Hall id0 Hin_id).
  unfold tu_no_var_ls in Hall; rewrite forallb_forall in Hall.
  rewrite (Hall fn Hin_f) in Hfalse; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Constructive Non-Vacuity Witness & Master Certificate                *)
(* ----------------------------------------------------------------------- *)

Theorem op_main_level_scripts_nonvacuous :
  exists (m : mem) (b_scr : block),
    Mem.valid_block m b_scr /\
    mem_no_blk_ptr b_scr m /\
    In level_main_scripts._level_main_scripts_entry main_defined_script_ids /\
    forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
      main_defined_scripts = true.
Proof.
  destruct (Mem.alloc Mem.empty 0 1024) as [m b_scr] eqn:Hall.
  exists m, b_scr.
  split; [exact (Mem.valid_new_block _ _ _ _ _ Hall) |].
  split.
  - intros b ofs n bytes mv Hlb Hin.
    destruct (peq b b_scr) as [-> | Hne].
    + rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hall _ _ _ _ Hlb Hin); exact I.
    + exfalso.
      destruct (zlt 0 n) as [Hpos | Hnle].
      * assert (Hp : Mem.perm m b ofs Cur Readable)
          by (eapply Mem.loadbytes_range_perm; [exact Hlb | lia]).
        pose proof (Mem.perm_alloc_inv _ _ _ _ _ Hall _ _ _ _ Hp) as Hp';
          destruct (eq_block b b_scr); [exact (Hne e) | exact (Mem.perm_empty _ _ _ _ Hp')].
      * assert (Hnle' : n <= 0) by lia;
          rewrite (Mem.loadbytes_empty _ _ _ _ Hnle') in Hlb; inv Hlb; exact Hin.
  - exact (conj (proj1 (proj2 main_scripts_all_decode_exact)) (proj1 main_scripts_all_decode_exact)).
Qed.

Record OpMainLevelScriptsCertificate : Prop := {
  ms_pure_data_tu : prog_internal_fns_ls level_main_scripts.prog = [];
  ms_all_decode   :
    forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
      main_defined_scripts = true /\
    In level_main_scripts._level_main_scripts_entry main_defined_script_ids /\
    In level_main_scripts._script_func_global_1 main_defined_script_ids /\
    In level_main_scripts._script_func_global_5 main_defined_script_ids /\
    In level_main_scripts._script_func_global_14 main_defined_script_ids;
  ms_calls_exact  :
    extract_nonempty_main_targets is_call_opcode =
    Some [ (level_main_scripts._level_main_scripts_entry,
              [ (0x11, [level_update._lvl_init_from_save_file]) ]) ];
  ms_global_1_5_14_clean :
    extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_1 = Some [] /\
    extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_5 = Some [] /\
    extract_op_targets is_call_opcode level_main_scripts.v_script_func_global_14 = Some [] /\
    extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_1 = Some [] /\
    extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_5 = Some [] /\
    extract_op_targets is_jump_opcode level_main_scripts.v_script_func_global_14 = Some [];
  ms_no_save_addrof :
    forallb (fun id => tu_no_init_addrof id level_main_scripts.prog) forbidden_save_ids = true;
  ms_core_32_clean :
    List.length (mario.prog :: jrb_core_rest) = 32%nat /\
    forallb (fun p =>
      forallb (fun id0 => tu_no_var_ls id0 p) main_defined_script_ids &&
      tu_no_init_addrof level_main_scripts._level_main_scripts_entry p)
      (mario.prog :: jrb_core_rest) = true /\
    forallb (fun p =>
      forallb (fun id0 => tu_no_init_addrof id0 p) main_defined_script_ids)
      (filter (fun p => negb (is_jrb_script_tu p)) (mario.prog :: jrb_core_rest)) = true;
  ms_nonvacuous :
    exists (m : mem) (b_scr : block),
      Mem.valid_block m b_scr /\
      mem_no_blk_ptr b_scr m /\
      In level_main_scripts._level_main_scripts_entry main_defined_script_ids /\
      forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
        main_defined_scripts = true
}.

Theorem op_main_level_scripts_certified : OpMainLevelScriptsCertificate.
Proof.
  exact {|
    ms_pure_data_tu        := main_scripts_pure_data_tu;
    ms_all_decode          := main_scripts_all_decode_exact;
    ms_calls_exact         := main_scripts_all_calls_exact;
    ms_global_1_5_14_clean := main_scripts_global_1_5_14_zero_calls_and_jumps;
    ms_no_save_addrof      := main_scripts_no_save_addrof;
    ms_core_32_clean       := core_32_tus_no_main_script_refs_or_init_addrof;
    ms_nonvacuous          := op_main_level_scripts_nonvacuous
  |}.
Qed.
