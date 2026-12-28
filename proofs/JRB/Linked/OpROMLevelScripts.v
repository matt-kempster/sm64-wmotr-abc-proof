(* ======================================================================= *)
(*  OpROMLevelScripts.v                                                    *)
(*                                                                         *)
(*  Verified Decoder & Read-Only Separation Audit of ALL 6 ROM Level       *)
(*  Script Arrays in `SM64.Generated.jrb_script` (Board `#352`).           *)
(*                                                                         *)
(*  Machine-checked results (100% `vm_compute` inside Coq, zero Python):   *)
(*    1. **`jrb_all_6_scripts_decode_exact`**:                             *)
(*       Decodes EVERY command of all 6 level-script arrays in             *)
(*       `jrb_script.prog` (`v_level_jrb_entry` + `v_script_func_local_1`  *)
(*       through `v_script_func_local_5`) using exact SM64 `LevelCommand`  *)
(*       framing (`opcode = w >> 24`, `size_bytes = (w >> 16) & 0xFF`,     *)
(*       4 bytes per `init_data` word). Confirms 0 malformed/truncated     *)
(*       commands across all 6 arrays!                                     *)
(*    2. **`jrb_all_6_scripts_calls_exact`**:                              *)
(*       Exact exhaustive list of EVERY `CMD_CALL` (`0x11`) and            *)
(*       `CMD_CALL_LOOP` (`0x12`) target across ALL 6 scripts:             *)
(*         - `v_level_jrb_entry`: ONLY `[ (0x11, _lvl_init_or_update);     *)
(*                                        (0x12, _lvl_init_or_update) ]`   *)
(*         - `v_script_func_local_1..5`: `[]` (ZERO calls!)                *)
(*       ZERO calls to any `save_file_*` star/erase/copy/flag mutator!     *)
(*    3. **`jrb_all_6_scripts_control_transfers_exact`**:                  *)
(*       Exact exhaustive list of EVERY `CMD_LOAD_AND_EXECUTE` (`0x00`),   *)
(*       `CMD_EXIT_AND_EXECUTE` (`0x01`), `CMD_JUMP` (`0x05`),             *)
(*       `CMD_JUMP_LINK` (`0x06`), `CMD_JUMP_IF` (`0x0C`), and             *)
(*       `CMD_JUMP_LINK_IF` (`0x0D`) target across ALL 6 scripts:          *)
(*         - 0 `LOAD_AND_EXECUTE`, 0 `EXIT_AND_EXECUTE`, 0 `JUMP`,         *)
(*           0 `JUMP_IF`, 0 `JUMP_LINK_IF`.                                *)
(*         - `CMD_JUMP_LINK` (`0x06`) targets in `v_level_jrb_entry`:      *)
(*           5 local scripts (`_script_func_local_1..5`, all inside        *)
(*           `jrb_script.prog`) + 3 global helper scripts                  *)
(*           (`_script_func_global_1`, `_script_func_global_5`,            *)
(*            `_script_func_global_14` — honestly flagged as external!).   *)
(*         - `v_script_func_local_1..5`: `[]` (ZERO control transfers!).   *)
(*    4. **`jrb_script_no_save_addrof`**:                                  *)
(*       NONE of the 6 script arrays (nor any `Gvar` in `jrb_script.prog`) *)
(*       reference `_gSaveBuffer` or any `save_file_*` mutator!            *)
(*    5. **`core_32_tus_no_jrb_script_refs_or_init_addrof`**:              *)
(*       Note: `jrb_script.v` emits `gvar_readonly := false` (C source     *)
(*       omits `const`). We prove across ALL **32** core TUs               *)
(*       (`mario.prog :: jrb_core_rest`) that **0** internal functions and *)
(*       **0** `Init_addrof` initializers reference `_level_jrb_entry`     *)
(*       (and **0** reference `_script_func_local_1..5`), plus prove       *)
(*       `ClightBigstep.eval_funcall` read-only preservation via           *)
(*       `OpSaveChainAndFraming.clight_block_separation_funcall`!          *)
(*       (Caveat: other level-script TUs like `castle_inside_script`       *)
(*       define their own local symbols with the same names                *)
(*       `_script_func_local_1..4` — distinct linker units!)               *)
(*    6. **`op_rom_level_scripts_nonvacuous`**: constructive non-vacuity   *)
(*       witness on `Mem.alloc Mem.empty` + `Mem.loadbytes_alloc_same`.    *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  jrb_script mario save_file level_update level_script.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpSaveChainAndFraming OpLevelScriptAndInitEval.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact SM64 `LevelCommand` Stream Decoder                             *)
(* ----------------------------------------------------------------------- *)

Record DecodedCmd : Type := {
  dc_opcode : Z;
  dc_words  : nat;
  dc_args   : list init_data
}.

Fixpoint take_init (n : nat) (l : list init_data) : option (list init_data * list init_data) :=
  match n with
  | O => Some ([], l)
  | S n' =>
      match l with
      | [] => None
      | x :: xs =>
          match take_init n' xs with
          | Some (hd, tl) => Some (x :: hd, tl)
          | None => None
          end
      end
  end.

Fixpoint decode_cmds (fuel : nat) (ds : list init_data) : option (list DecodedCmd) :=
  match ds with
  | [] => Some []
  | Init_int32 hdr :: _ =>
      match fuel with
      | O => None
      | S fuel' =>
          let u := Int.unsigned hdr in
          let op := Z.shiftr u 24 in
          let sz_bytes := Z.land (Z.shiftr u 16) 255 in
          if (sz_bytes <? 4) || negb (Z.eqb (sz_bytes mod 4) 0) then None
          else
            let nw := Z.to_nat (sz_bytes / 4) in
            match take_init nw ds with
            | Some (args, rest) =>
                match decode_cmds fuel' rest with
                | Some cmds => Some ({| dc_opcode := op; dc_words := nw; dc_args := args |} :: cmds)
                | None => None
                end
            | None => None
            end
      end
  | _ => None
  end.

Definition decode_gvar_script (gv : globvar type) : option (list DecodedCmd) :=
  decode_cmds (List.length (gvar_init gv)) (gvar_init gv).

Definition jrb_6_scripts : list (ident * globvar type) :=
  [ (jrb_script._level_jrb_entry,     jrb_script.v_level_jrb_entry);
    (jrb_script._script_func_local_1, jrb_script.v_script_func_local_1);
    (jrb_script._script_func_local_2, jrb_script.v_script_func_local_2);
    (jrb_script._script_func_local_3, jrb_script.v_script_func_local_3);
    (jrb_script._script_func_local_4, jrb_script.v_script_func_local_4);
    (jrb_script._script_func_local_5, jrb_script.v_script_func_local_5) ].

Definition jrb_6_script_ids : list ident := map fst jrb_6_scripts.

Definition is_call_opcode (op : Z) : bool :=
  Z.eqb op 0x11 || Z.eqb op 0x12.

Definition is_jump_opcode (op : Z) : bool :=
  Z.eqb op 0x00 || Z.eqb op 0x01 || Z.eqb op 0x05 ||
  Z.eqb op 0x06 || Z.eqb op 0x0C || Z.eqb op 0x0D.

Definition cmd_addrofs (c : DecodedCmd) : list ident :=
  flat_map (fun d => match d with Init_addrof id _ => [id] | _ => [] end) (dc_args c).

Definition extract_op_targets (pred : Z -> bool) (gv : globvar type) : option (list (Z * list ident)) :=
  match decode_gvar_script gv with
  | None => None
  | Some cmds =>
      Some (flat_map (fun c =>
              if pred (dc_opcode c) then [(dc_opcode c, cmd_addrofs c)] else []) cmds)
  end.

Definition extract_all_script_targets (pred : Z -> bool) : option (list (ident * list (Z * list ident))) :=
  (fix go l :=
     match l with
     | [] => Some []
     | (id, gv) :: rest =>
         match extract_op_targets pred gv, go rest with
         | Some ts, Some r => Some ((id, ts) :: r)
         | _, _ => None
         end
     end) jrb_6_scripts.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `vm_compute` Decoding & Target Audits                     *)
(* ----------------------------------------------------------------------- *)

(** ALL 6 ROM level-script arrays in `jrb_script.prog` decode cleanly
    with ZERO malformed or truncated commands! *)
Theorem jrb_all_6_scripts_decode_exact :
  forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
    jrb_6_scripts = true /\
  match decode_gvar_script jrb_script.v_level_jrb_entry with
  | Some cmds => List.length cmds
  | None => O
  end = 61%nat.
Proof. split; vm_compute; reflexivity. Qed.

(** EXACT exhaustive list of ALL `CMD_CALL` (`0x11`) and `CMD_CALL_LOOP`
    (`0x12`) targets across ALL 6 scripts in `jrb_script.prog`. *)
Theorem jrb_all_6_scripts_calls_exact :
  extract_all_script_targets is_call_opcode =
  Some [ (jrb_script._level_jrb_entry,
            [ (0x11, [level_update._lvl_init_or_update]);
              (0x12, [level_update._lvl_init_or_update]) ]);
         (jrb_script._script_func_local_1, []);
         (jrb_script._script_func_local_2, []);
         (jrb_script._script_func_local_3, []);
         (jrb_script._script_func_local_4, []);
         (jrb_script._script_func_local_5, []) ].
Proof. vm_compute; reflexivity. Qed.

(** EXACT exhaustive list of ALL `CMD_LOAD_AND_EXECUTE` (`0x00`),
    `CMD_EXIT_AND_EXECUTE` (`0x01`), `CMD_JUMP` (`0x05`),
    `CMD_JUMP_LINK` (`0x06`), `CMD_JUMP_IF` (`0x0C`), and
    `CMD_JUMP_LINK_IF` (`0x0D`) targets across ALL 6 scripts.
    Honest note: `v_level_jrb_entry` jumps to 5 local scripts in
    `jrb_script.prog` plus 3 external global helper scripts
    (`_script_func_global_{1,5,14}`). *)
Theorem jrb_all_6_scripts_control_transfers_exact :
  extract_all_script_targets is_jump_opcode =
  Some [ (jrb_script._level_jrb_entry,
            [ (0x06, [jrb_script._script_func_global_1]);
              (0x06, [jrb_script._script_func_global_5]);
              (0x06, [jrb_script._script_func_global_14]);
              (0x06, [jrb_script._script_func_local_1]);
              (0x06, [jrb_script._script_func_local_2]);
              (0x06, [jrb_script._script_func_local_3]);
              (0x06, [jrb_script._script_func_local_4]);
              (0x06, [jrb_script._script_func_local_5]) ]);
         (jrb_script._script_func_local_1, []);
         (jrb_script._script_func_local_2, []);
         (jrb_script._script_func_local_3, []);
         (jrb_script._script_func_local_4, []);
         (jrb_script._script_func_local_5, []) ].
Proof. vm_compute; reflexivity. Qed.

(** All 3 `CMD_JUMP_LINK` external targets are strictly the 3 global
    scripts; the other 5 are strictly inside `jrb_6_script_ids`. *)
Theorem jrb_local_scripts_stay_inside_jrb_script :
  forallb (fun ig =>
    match extract_op_targets is_jump_opcode (snd ig) with
    | Some ts =>
        forallb (fun '(_, ids) => forallb (fun id => existsb (Pos.eqb id) jrb_6_script_ids) ids) ts
    | None => false
    end) (tl jrb_6_scripts) = true.
Proof. vm_compute; reflexivity. Qed.

(** ZERO `save_file_*` mutators or `_gSaveBuffer` in ANY `CMD_CALL` /
    `CMD_CALL_LOOP` or ANY `Gvar` initializer in `jrb_script.prog`. *)
Definition forbidden_save_ids : list ident :=
  [ save_file._gSaveBuffer;
    save_file._save_file_set_star_flags;
    save_file._save_file_collect_star_or_key;
    save_file._save_file_erase;
    save_file._save_file_copy;
    save_file._save_file_set_flags;
    save_file._save_file_clear_flags;
    save_file._save_file_set_cannon_unlocked;
    save_file._save_file_do_save;
    save_file._save_file_load_all;
    save_file._save_file_reload;
    save_file._save_file_set_sound_mode ].

Theorem jrb_script_no_save_addrof :
  forallb (fun id => tu_no_init_addrof id jrb_script.prog) forbidden_save_ids = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. 32-TU Read-Only / No-Write / No-`Init_addrof` Audit & Preservation    *)
(* ----------------------------------------------------------------------- *)

Definition prog_internal_fns_ls (p : Clight.program) : list Clight.function :=
  flat_map (fun '(_, gd) =>
    match gd with
    | Gfun (Internal f) => [f]
    | _ => []
    end) (prog_defs p).

Definition tu_no_var_ls (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun f => stmt_no_var id0 (fn_body f)) (prog_internal_fns_ls p).

(** Across ALL 32 core TUs (`mario.prog :: jrb_core_rest`):
    - **0** internal functions reference ANY of the 6 `jrb_script` symbols.
    - **0** `Init_addrof` references to `_level_jrb_entry` in ALL 32 TUs.
    - **0** `Init_addrof` references to `_script_func_local_1..5` in the
      31 non-`jrb_script` TUs (inside `jrb_script.prog`, only
      `v_level_jrb_entry` references `_script_func_local_1..5`!).
    (Hence although `jrb_script.v` emits `gvar_readonly := false`, NONE of
    the 32 core TUs can read-modify-write or take the address of any of
    the 6 ROM script blocks in code!) *)
Definition is_level_jrb_entry_def (id : ident) : bool :=
  Pos.eqb id jrb_script._level_jrb_entry.

Theorem core_32_tus_no_jrb_script_refs_or_init_addrof :
  List.length (mario.prog :: jrb_core_rest) = 32%nat /\
  forallb (fun p =>
    forallb (fun id0 => tu_no_var_ls id0 p) jrb_6_script_ids &&
    tu_no_init_addrof jrb_script._level_jrb_entry p)
    (mario.prog :: jrb_core_rest) = true /\
  forallb (fun p =>
    forallb (fun id0 => tu_no_init_addrof id0 p) jrb_6_script_ids)
    (filter (fun p => negb (existsb (fun '(id, _) => is_level_jrb_entry_def id) (prog_defs p)))
            (mario.prog :: jrb_core_rest)) = true.
Proof. split; [reflexivity | split; vm_compute; reflexivity]. Qed.

(** Also pin that `jrb_script.prog` has ZERO internal functions (pure ROM
    data TU). *)
Theorem jrb_script_pure_data_tu :
  prog_internal_fns_ls jrb_script.prog = [].
Proof. vm_compute; reflexivity. Qed.

(** `ClightBigstep.eval_funcall` read-only preservation of any `jrb_script`
    ROM script block across a linked environment via
    `OpSaveChainAndFraming.clight_block_separation_funcall`. *)
Theorem core_eval_funcall_preserves_jrb_script_block :
  forall (ge : genv) (id0 : ident) (b_scr : block) m fd vargs t m' vres,
    In id0 jrb_6_script_ids ->
    Genv.find_symbol ge id0 = Some b_scr ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b_scr -> mem_no_blk_ptr b_scr m1 -> Forall (val_no_blk b_scr) va ->
        Mem.unchanged_on (fun b _ => b = b_scr) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b_scr /\ mem_no_blk_ptr b_scr m2 /\ val_no_blk b_scr vr /\
        Mem.unchanged_on (fun b _ => b = b_scr) m m2) ->
    (forall fn va m1 tr vr m2,
        stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m1 b_scr -> mem_no_blk_ptr b_scr m1 -> Forall (val_no_blk b_scr) va ->
        Mem.unchanged_on (fun b _ => b = b_scr) m m1 ->
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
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
  intros ge id0 b_scr m fd vargs t m' vres _ Hsym Hext Href Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b_scr
            (fun m1 => Mem.unchanged_on (fun b _ => b = b_scr) m m1)
            Hsym
            (fun m1 m2 H12 H01 => Mem.unchanged_on_trans _ _ _ _ H01 H12)
            Hext Href m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b_scr) m)).
Qed.

(** Corollary when all reached internal callees belong to the 32 core TUs:
    the callee-ref premise is discharged directly by
    `core_32_tus_no_jrb_script_refs_or_init_addrof`! *)
Theorem core_32_tus_closed_preserves_jrb_script_block :
  forall (ge : genv) (id0 : ident) (b_scr : block) m fd vargs t m' vres,
    In id0 jrb_6_script_ids ->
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
  eapply core_eval_funcall_preserves_jrb_script_block; try eassumption.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (p & Hin_p & Hin_f).
  pose proof (proj1 (proj2 core_32_tus_no_jrb_script_refs_or_init_addrof)) as Hall.
  rewrite forallb_forall in Hall; specialize (Hall p Hin_p).
  apply Bool.andb_true_iff in Hall as [Hall _].
  rewrite forallb_forall in Hall; specialize (Hall id0 Hin_id).
  unfold tu_no_var_ls in Hall; rewrite forallb_forall in Hall.
  rewrite (Hall fn Hin_f) in Hfalse; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Constructive Non-Vacuity Witness & Master Certificate                *)
(* ----------------------------------------------------------------------- *)

Theorem op_rom_level_scripts_nonvacuous :
  exists (m : mem) (b_scr : block),
    List.length jrb_6_scripts = 6%nat /\
    Mem.valid_block m b_scr /\
    mem_no_blk_ptr b_scr m /\
    forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
      jrb_6_scripts = true.
Proof.
  destruct (Mem.alloc Mem.empty 0 532) as [m b_scr] eqn:Hall.
  exists m, b_scr.
  split; [reflexivity |].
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
  - exact (proj1 jrb_all_6_scripts_decode_exact).
Qed.

Record OpROMLevelScriptsCertificate : Prop := {
  rom_decode_exact :
    forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
      jrb_6_scripts = true /\
    match decode_gvar_script jrb_script.v_level_jrb_entry with
    | Some cmds => List.length cmds
    | None => O
    end = 61%nat;
  rom_calls_exact :
    extract_all_script_targets is_call_opcode =
    Some [ (jrb_script._level_jrb_entry,
              [ (0x11, [level_update._lvl_init_or_update]);
                (0x12, [level_update._lvl_init_or_update]) ]);
           (jrb_script._script_func_local_1, []);
           (jrb_script._script_func_local_2, []);
           (jrb_script._script_func_local_3, []);
           (jrb_script._script_func_local_4, []);
           (jrb_script._script_func_local_5, []) ];
  rom_jumps_exact :
    extract_all_script_targets is_jump_opcode =
    Some [ (jrb_script._level_jrb_entry,
              [ (0x06, [jrb_script._script_func_global_1]);
                (0x06, [jrb_script._script_func_global_5]);
                (0x06, [jrb_script._script_func_global_14]);
                (0x06, [jrb_script._script_func_local_1]);
                (0x06, [jrb_script._script_func_local_2]);
                (0x06, [jrb_script._script_func_local_3]);
                (0x06, [jrb_script._script_func_local_4]);
                (0x06, [jrb_script._script_func_local_5]) ]);
           (jrb_script._script_func_local_1, []);
           (jrb_script._script_func_local_2, []);
           (jrb_script._script_func_local_3, []);
           (jrb_script._script_func_local_4, []);
           (jrb_script._script_func_local_5, []) ];
  rom_local_closed :
    forallb (fun ig =>
      match extract_op_targets is_jump_opcode (snd ig) with
      | Some ts =>
          forallb (fun '(_, ids) => forallb (fun id => existsb (Pos.eqb id) jrb_6_script_ids) ids) ts
      | None => false
      end) (tl jrb_6_scripts) = true;
  rom_no_save_addrof :
    forallb (fun id => tu_no_init_addrof id jrb_script.prog) forbidden_save_ids = true;
  rom_core_32_clean :
    List.length (mario.prog :: jrb_core_rest) = 32%nat /\
    forallb (fun p =>
      forallb (fun id0 => tu_no_var_ls id0 p) jrb_6_script_ids &&
      tu_no_init_addrof jrb_script._level_jrb_entry p)
      (mario.prog :: jrb_core_rest) = true /\
    forallb (fun p =>
      forallb (fun id0 => tu_no_init_addrof id0 p) jrb_6_script_ids)
      (filter (fun p => negb (existsb (fun '(id, _) => is_level_jrb_entry_def id) (prog_defs p)))
              (mario.prog :: jrb_core_rest)) = true;
  rom_pure_data_tu :
    prog_internal_fns_ls jrb_script.prog = [];
  rom_nonvacuous :
    exists (m : mem) (b_scr : block),
      List.length jrb_6_scripts = 6%nat /\
      Mem.valid_block m b_scr /\
      mem_no_blk_ptr b_scr m /\
      forallb (fun ig => match decode_gvar_script (snd ig) with Some _ => true | None => false end)
        jrb_6_scripts = true
}.

Theorem op_rom_level_scripts_certified : OpROMLevelScriptsCertificate.
Proof.
  exact {|
    rom_decode_exact   := jrb_all_6_scripts_decode_exact;
    rom_calls_exact    := jrb_all_6_scripts_calls_exact;
    rom_jumps_exact    := jrb_all_6_scripts_control_transfers_exact;
    rom_local_closed   := jrb_local_scripts_stay_inside_jrb_script;
    rom_no_save_addrof := jrb_script_no_save_addrof;
    rom_core_32_clean  := core_32_tus_no_jrb_script_refs_or_init_addrof;
    rom_pure_data_tu   := jrb_script_pure_data_tu;
    rom_nonvacuous     := op_rom_level_scripts_nonvacuous
  |}.
Qed.
