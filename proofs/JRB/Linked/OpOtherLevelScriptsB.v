(* ======================================================================= *)
(*  OpOtherLevelScriptsB.v                                                 *)
(*                                                                         *)
(*  Verified Decoder & Target Audit of ALL 16 Batch B SM64 ROM Level       *)
(*  Scripts (`-DVERSION_JP=1 -DF3D_OLD=1`, Board `#366` item 2):           *)
(*    ttm, thi, ttc, rr, bitdw, bitfs, bits, pss,                          *)
(*    cotmc, totwc, vcutm, wmotr, sa, bowser_1, bowser_2, bowser_3.        *)
(*                                                                         *)
(*  Standalone pure-`vm_compute` decoder (exact match to                   *)
(*  `OpROMLevelScripts.{decode_gvar_script, extract_op_targets,            *)
(*  is_call_opcode, is_jump_opcode}`, avoiding transitive dependency on    *)
(*  in-flight `main.vo` re-lifts).                                         *)
(*                                                                         *)
(*  Machine-checked results (100% `vm_compute` inside Coq, zero Python):   *)
(*    1. **`batchB_16_counts_exact`**: 16 TUs, 57 defined script arrays.   *)
(*    2. **`batchB_16_pure_data_tus`**: ZERO internal functions in all 16. *)
(*    3. **`batchB_16_no_save_addrof`**: ZERO `Init_addrof` references to  *)
(*       `_gSaveBuffer` or ANY of the 11 `save_file_*` mutators in all 16. *)
(*    4. **`batchB_16_all_decode_exact`**: ALL 57/57 defined script arrays *)
(*       decode cleanly with ZERO malformed/truncated commands!            *)
(*    5. **`batchB_16_all_calls_only_lvl_init_or_update`**: across ALL 57  *)
(*       scripts, EVERY `CMD_CALL` (`0x11`) / `CMD_CALL_LOOP` (`0x12`)     *)
(*       target is EXACTLY `level_update._lvl_init_or_update` (0 calls to  *)
(*       `save_file_set_star_flags` / `save_file_collect_star_or_key` or   *)
(*       any other function!).                                             *)
(*    6. **`batchB_16_all_jumps_closed_to_local_or_main_globals`**:        *)
(*       EVERY control-transfer target (`0x00, 0x01, 0x05, 0x06, 0x0C,     *)
(*       0x0D`) across ALL 57 scripts is either a defined local script in  *)
(*       the same TU OR one of the 11 `level_main_scripts` global helpers  *)
(*       `_script_func_global_{1,2,3,5,7,9,12,13,14,15,18}` (all 11 proved *)
(*       0-call directly inside `batchB_16_main_helpers_zero_calls`!).     *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require
  ttm_script thi_script ttc_script rr_script
  bitdw_script bitfs_script bits_script pss_script
  cotmc_script totwc_script vcutm_script wmotr_script
  sa_script bowser_1_script bowser_2_script bowser_3_script
  level_main_scripts level_update save_file.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact SM64 `LevelCommand` Stream Decoder (matches `OpROMLevelScripts`)*)
(* ----------------------------------------------------------------------- *)

Record DecodedCmdB : Type := {
  dcb_opcode : Z;
  dcb_words  : nat;
  dcb_args   : list init_data
}.

Fixpoint take_init_b (n : nat) (l : list init_data) : option (list init_data * list init_data) :=
  match n with
  | O => Some ([], l)
  | S n' =>
      match l with
      | [] => None
      | x :: xs =>
          match take_init_b n' xs with
          | Some (hd, tl) => Some (x :: hd, tl)
          | None => None
          end
      end
  end.

Fixpoint decode_cmds_b (fuel : nat) (ds : list init_data) : option (list DecodedCmdB) :=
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
            match take_init_b nw ds with
            | Some (args, rest) =>
                match decode_cmds_b fuel' rest with
                | Some cmds => Some ({| dcb_opcode := op; dcb_words := nw; dcb_args := args |} :: cmds)
                | None => None
                end
            | None => None
            end
      end
  | _ => None
  end.

Definition decode_gvar_script_b (gv : globvar type) : option (list DecodedCmdB) :=
  decode_cmds_b (List.length (gvar_init gv)) (gvar_init gv).

Definition is_call_op_b (op : Z) : bool :=
  Z.eqb op 0x11 || Z.eqb op 0x12.

Definition is_jump_op_b (op : Z) : bool :=
  Z.eqb op 0x00 || Z.eqb op 0x01 || Z.eqb op 0x05 ||
  Z.eqb op 0x06 || Z.eqb op 0x0C || Z.eqb op 0x0D.

Definition cmd_addrofs_b (c : DecodedCmdB) : list ident :=
  flat_map (fun d => match d with Init_addrof id _ => [id] | _ => [] end) (dcb_args c).

Definition extract_op_targets_b (pred : Z -> bool) (gv : globvar type) : option (list (Z * list ident)) :=
  match decode_gvar_script_b gv with
  | None => None
  | Some cmds =>
      Some (flat_map (fun c =>
              if pred (dcb_opcode c) then [(dcb_opcode c, cmd_addrofs_b c)] else []) cmds)
  end.

Definition tu_no_init_addrof_b (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
    match gd with
    | Gfun _ => true
    | Gvar gv => forallb (fun d => match d with Init_addrof s _ => negb (Pos.eqb s id0) | _ => true end)
                         (gvar_init gv)
    end) (prog_defs p).

Definition prog_internal_fns_b (p : Clight.program) : list (ident * function) :=
  flat_map (fun '(id, gd) =>
    match gd with Gfun (Internal f) => [(id, f)] | _ => [] end) (prog_defs p).

Definition forbidden_save_ids_b : list ident :=
  [ save_file._save_file_set_star_flags;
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

(* ----------------------------------------------------------------------- *)
(* 2. Inventory of All 16 Batch B Level-Script TUs                         *)
(* ----------------------------------------------------------------------- *)

Definition batchB_16_tus : list (string * Clight.program) :=
  [ ("ttm_script"%string,      ttm_script.prog);
    ("thi_script"%string,      thi_script.prog);
    ("ttc_script"%string,      ttc_script.prog);
    ("rr_script"%string,       rr_script.prog);
    ("bitdw_script"%string,    bitdw_script.prog);
    ("bitfs_script"%string,    bitfs_script.prog);
    ("bits_script"%string,     bits_script.prog);
    ("pss_script"%string,      pss_script.prog);
    ("cotmc_script"%string,    cotmc_script.prog);
    ("totwc_script"%string,    totwc_script.prog);
    ("vcutm_script"%string,    vcutm_script.prog);
    ("wmotr_script"%string,    wmotr_script.prog);
    ("sa_script"%string,       sa_script.prog);
    ("bowser_1_script"%string, bowser_1_script.prog);
    ("bowser_2_script"%string, bowser_2_script.prog);
    ("bowser_3_script"%string, bowser_3_script.prog) ].

Definition defined_scripts_of (p : Clight.program) : list (ident * globvar type) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gvar gv => match gvar_init gv with [] => [] | _ => [(id, gv)] end
    | _ => []
    end) (prog_defs p).

Definition main_defined_scripts_b : list (ident * globvar type) :=
  defined_scripts_of level_main_scripts.prog.

Definition tu_script_count (p : Clight.program) : nat :=
  List.length (defined_scripts_of p).

Definition batchB_total_scripts : nat :=
  fold_left (fun acc np => (acc + tu_script_count (snd np))%nat) batchB_16_tus 0%nat.

Definition batchB_main_global_helpers : list ident :=
  [ level_main_scripts._script_func_global_1;
    level_main_scripts._script_func_global_2;
    level_main_scripts._script_func_global_3;
    level_main_scripts._script_func_global_5;
    level_main_scripts._script_func_global_7;
    level_main_scripts._script_func_global_9;
    level_main_scripts._script_func_global_12;
    level_main_scripts._script_func_global_13;
    level_main_scripts._script_func_global_14;
    level_main_scripts._script_func_global_15;
    level_main_scripts._script_func_global_18 ].

Definition collect_targets_of (pred : Z -> bool) (p : Clight.program) : option (list ident) :=
  (fix go l :=
     match l with
     | [] => Some []
     | (_, gv) :: rest =>
         match extract_op_targets_b pred gv, go rest with
         | Some ts, Some r => Some (flat_map snd ts ++ r)
         | _, _ => None
         end
     end) (defined_scripts_of p).

Definition dedup_idents (xs : list ident) : list ident :=
  fold_left (fun acc x => if existsb (Pos.eqb x) acc then acc else acc ++ [x]) xs [].

Definition tu_all_decode_ok (p : Clight.program) : bool :=
  forallb (fun ig => match decode_gvar_script_b (snd ig) with Some _ => true | None => false end)
          (defined_scripts_of p).

Definition tu_calls_only_lvl_init_or_update (p : Clight.program) : bool :=
  match collect_targets_of is_call_op_b p with
  | None => false
  | Some ts => forallb (Pos.eqb level_update._lvl_init_or_update) ts
  end.

Definition tu_jumps_closed (p : Clight.program) : bool :=
  let locals := map fst (defined_scripts_of p) in
  match collect_targets_of is_jump_op_b p with
  | None => false
  | Some ts => forallb (fun t => existsb (Pos.eqb t) locals || existsb (Pos.eqb t) batchB_main_global_helpers) ts
  end.

Definition tu_ext_jumps_exact (p : Clight.program) : option (list ident) :=
  let locals := map fst (defined_scripts_of p) in
  match collect_targets_of is_jump_op_b p with
  | None => None
  | Some ts => Some (dedup_idents (filter (fun t => negb (existsb (Pos.eqb t) locals)) ts))
  end.

(* ----------------------------------------------------------------------- *)
(* 3. Exhaustive `vm_compute` Proofs Across All 16 TUs (57 Script Arrays)  *)
(* ----------------------------------------------------------------------- *)

Theorem batchB_16_counts_exact :
  List.length batchB_16_tus = 16%nat /\
  batchB_total_scripts = 57%nat /\
  map (fun np => (fst np, tu_script_count (snd np))) batchB_16_tus =
  [ ("ttm_script"%string,      8%nat);
    ("thi_script"%string,      9%nat);
    ("ttc_script"%string,      3%nat);
    ("rr_script"%string,       4%nat);
    ("bitdw_script"%string,    4%nat);
    ("bitfs_script"%string,    4%nat);
    ("bits_script"%string,     3%nat);
    ("pss_script"%string,      1%nat);
    ("cotmc_script"%string,    3%nat);
    ("totwc_script"%string,    3%nat);
    ("vcutm_script"%string,    4%nat);
    ("wmotr_script"%string,    3%nat);
    ("sa_script"%string,       3%nat);
    ("bowser_1_script"%string, 1%nat);
    ("bowser_2_script"%string, 2%nat);
    ("bowser_3_script"%string, 2%nat) ].
Proof. vm_compute; repeat split; reflexivity. Qed.

Theorem batchB_16_pure_data_tus :
  forallb (fun np => match prog_internal_fns_b (snd np) with [] => true | _ => false end)
    batchB_16_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem batchB_16_no_save_addrof :
  forallb (fun np =>
    forallb (fun id0 => tu_no_init_addrof_b id0 (snd np))
            (save_file._gSaveBuffer :: forbidden_save_ids_b))
    batchB_16_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem batchB_16_all_decode_exact :
  forallb (fun np => tu_all_decode_ok (snd np)) batchB_16_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem batchB_16_all_calls_only_lvl_init_or_update :
  forallb (fun np => tu_calls_only_lvl_init_or_update (snd np)) batchB_16_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem batchB_16_all_jumps_closed_to_local_or_main_globals :
  forallb (fun np => tu_jumps_closed (snd np)) batchB_16_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem batchB_16_ext_jumps_per_tu_in_main_globals :
  forallb (fun np =>
    match tu_ext_jumps_exact (snd np) with
    | None => false
    | Some es => forallb (fun id => existsb (Pos.eqb id) batchB_main_global_helpers) es
    end) batchB_16_tus = true /\
  forallb (fun id => existsb (Pos.eqb id) (map fst main_defined_scripts_b))
    batchB_main_global_helpers = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem batchB_16_main_helpers_zero_calls :
  forallb (fun id =>
    match find (fun ig => Pos.eqb (fst ig) id) main_defined_scripts_b with
    | None => false
    | Some (_, gv) =>
        match extract_op_targets_b is_call_op_b gv with
        | Some [] => true
        | _ => false
        end
    end) batchB_main_global_helpers = true.
Proof. vm_compute; reflexivity. Qed.

Record OpOtherLevelScriptsBCertificate : Prop := {
  olsB_tu_count     : List.length batchB_16_tus = 16%nat;
  olsB_script_count : batchB_total_scripts = 57%nat;
  olsB_pure_data    : forallb (fun np => match prog_internal_fns_b (snd np) with [] => true | _ => false end) batchB_16_tus = true;
  olsB_no_save      : forallb (fun np => forallb (fun id0 => tu_no_init_addrof_b id0 (snd np)) (save_file._gSaveBuffer :: forbidden_save_ids_b)) batchB_16_tus = true;
  olsB_all_decode   : forallb (fun np => tu_all_decode_ok (snd np)) batchB_16_tus = true;
  olsB_calls_clean  : forallb (fun np => tu_calls_only_lvl_init_or_update (snd np)) batchB_16_tus = true;
  olsB_jumps_closed : forallb (fun np => tu_jumps_closed (snd np)) batchB_16_tus = true;
  olsB_helpers_0c   : forallb (fun id =>
    match find (fun ig => Pos.eqb (fst ig) id) main_defined_scripts_b with
    | None => false
    | Some (_, gv) => match extract_op_targets_b is_call_op_b gv with Some [] => true | _ => false end
    end) batchB_main_global_helpers = true
}.

Theorem op_other_level_scripts_B_certified : OpOtherLevelScriptsBCertificate.
Proof.
  exact {|
    olsB_tu_count     := proj1 batchB_16_counts_exact;
    olsB_script_count := proj1 (proj2 batchB_16_counts_exact);
    olsB_pure_data    := batchB_16_pure_data_tus;
    olsB_no_save      := batchB_16_no_save_addrof;
    olsB_all_decode   := batchB_16_all_decode_exact;
    olsB_calls_clean  := batchB_16_all_calls_only_lvl_init_or_update;
    olsB_jumps_closed := batchB_16_all_jumps_closed_to_local_or_main_globals;
    olsB_helpers_0c   := batchB_16_main_helpers_zero_calls
  |}.
Qed.
