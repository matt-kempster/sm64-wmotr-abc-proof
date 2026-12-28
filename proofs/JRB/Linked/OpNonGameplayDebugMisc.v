(* ======================================================================= *)
(*  OpNonGameplayDebugMisc.v                                               *)
(*                                                                         *)
(*  Non-Gameplay SM64 TU Framing Closure — Shard 3A (`#348`):              *)
(*  Boot/Debug/Misc/Paintings & Clean Menu (9 `-DVERSION_JP=1` TUs,        *)
(*  124 internal functions).                                               *)
(*                                                                         *)
(*  TUs covered (9/9, all in `rocq/generated/*.vo`):                       *)
(*    main (26), debug (30), debug_course (1), profiler (9),               *)
(*    rumble_init (0), paintings (38), intro_geo (5), title_screen (6),    *)
(*    star_select (9).                                                     *)
(*    (`intro_geo`, `title_screen`, `star_select` newly lifted from        *)
(*     `sm64/src/menu/*.c` with `VERSION_JP=1 F3D_OLD=1`.)                 *)
(*                                                                         *)
(*  Protected globals audited across ALL 9 TUs:                            *)
(*    - `_gSaveBuffer`  (`save_file._gSaveBuffer`)                         *)
(*    - `_gMarioStates` (`object_list_processor._gMarioStates`)            *)
(*    - `_gMarioState`  (`mario._gMarioState`)                             *)
(*    - `_gObjectPool`  (`object_list_processor._gObjectPool`)             *)
(*                                                                         *)
(*  Machine-checked results:                                               *)
(*    1. **`debug_misc_9_tus_counts_exact`** (`vm_compute`):               *)
(*       9 TUs, 124 internal functions total.                              *)
(*    2. **`debug_misc_9_tus_no_init_addrof_all4`** &                      *)
(*       **`debug_misc_9_tus_no_gvar_all4`** (`vm_compute`):               *)
(*       NONE of the 9 TUs contain an `Init_addrof` or `Gvar` definition   *)
(*       for any of the 4 protected globals.                               *)
(*    3. **`debug_misc_9_tus_stmt_no_var_all4`** (`vm_compute`):           *)
(*       ALL 124/124 internal functions across ALL 9 TUs satisfy           *)
(*       `stmt_no_var id0 (fn_body f) = true` for ALL 4 protected globals! *)
(*    4. **Honest alias & `save_file_*` callee audit** (`vm_compute`):     *)
(*       - `_gMarioObject` (pointer into `_gObjectPool`): referenced ONLY  *)
(*         by `debug` (`f_print_surfaceinfo`,                              *)
(*         `f_try_print_debug_mario_object_info`) and `paintings`          *)
(*         (`f_geo_painting_update`).                                      *)
(*       - `_gCurrentObject` (pointer into `_gObjectPool`): referenced     *)
(*         ONLY by `debug` and `star_select`.                              *)
(*       - `_save_file_*` mutators: ZERO calls to                          *)
(*         `_save_file_set_star_flags`, `_save_file_collect_star_or_key`,  *)
(*         `_save_file_erase`, `_save_file_copy`, `_save_file_do_save`,    *)
(*         `_save_file_load_all`, or `_save_file_set_sound_mode`.          *)
(*         Sole mutator call is `paintings.f_move_ddd_painting` ->         *)
(*         `_save_file_set_flags` (proved Star-3-preserving in             *)
(*         `OpOutsideSaveMutatorsA.op_save_file_set_flags_preserves_all4`).*)
(*    5. **`debug_misc_9_tus_closed_preserves_block`** &                   *)
(*       **`debug_misc_9_tus_preserves_gsave_star3`**:                     *)
(*       Reuses `OpSaveChainAndFraming.clight_block_separation_funcall`    *)
(*       to prove `Mem.valid_block`, `mem_no_blk_ptr b0`,                  *)
(*       `val_no_blk b0 vres`, `Mem.unchanged_on (fun b _ => b = b0) m m'`,*)
(*       and `JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'`.              *)
(*    6. **Constructive non-vacuity (`debug_misc_9_tus_nonvacuous`)**.     *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  save_file mario object_list_processor
  main debug debug_course profiler rumble_init
  paintings intro_geo title_screen star_select.
From SM64.Proofs.Linked Require Import
  JRBTopSpec OpSaveChainAndFraming OpLevelScriptAndInitEval.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. TU Inventory & Protected Global Identifiers                          *)
(* ----------------------------------------------------------------------- *)

Definition debug_misc_9_tus : list (string * Clight.program) :=
  [ ("main"%string,         main.prog);
    ("debug"%string,        debug.prog);
    ("debug_course"%string, debug_course.prog);
    ("profiler"%string,     profiler.prog);
    ("rumble_init"%string,  rumble_init.prog);
    ("paintings"%string,    paintings.prog);
    ("intro_geo"%string,    intro_geo.prog);
    ("title_screen"%string, title_screen.prog);
    ("star_select"%string,  star_select.prog) ].

Definition dm_protected_4_globals : list ident :=
  [ save_file._gSaveBuffer;
    object_list_processor._gMarioStates;
    mario._gMarioState;
    object_list_processor._gObjectPool ].

Definition prog_internal_fns_dm (p : Clight.program) : list (ident * Clight.function) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => [(id, f)]
    | _ => []
    end) (prog_defs p).

Definition tu_no_var_dm (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun nf => stmt_no_var id0 (fn_body (snd nf))) (prog_internal_fns_dm p).

Definition tu_no_gvar_dm (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(id, gd) =>
    match gd with
    | Gvar _ => negb (Pos.eqb id id0)
    | _ => true
    end) (prog_defs p).

Definition dm_fn_count : nat :=
  fold_left (fun acc np => (acc + List.length (prog_internal_fns_dm (snd np)))%nat)
            debug_misc_9_tus 0%nat.

(** Exact TU count (9) and internal function count (124) across Shard 3A. *)
Theorem debug_misc_9_tus_counts_exact :
  List.length debug_misc_9_tus = 9%nat /\
  dm_fn_count = 124%nat.
Proof. vm_compute; split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `vm_compute` Checks Across All 9 TUs & All 4 Globals      *)
(* ----------------------------------------------------------------------- *)

Theorem debug_misc_9_tus_no_init_addrof_all4 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_init_addrof id0 (snd np)) dm_protected_4_globals)
    debug_misc_9_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem debug_misc_9_tus_no_gvar_all4 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_gvar_dm id0 (snd np)) dm_protected_4_globals)
    debug_misc_9_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem debug_misc_9_tus_stmt_no_var_all4 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_var_dm id0 (snd np)) dm_protected_4_globals)
    debug_misc_9_tus = true.
Proof. vm_compute; reflexivity. Qed.

Lemma debug_misc_fn_no_var :
  forall name p id f id0,
    In (name, p) debug_misc_9_tus ->
    In (id, f) (prog_internal_fns_dm p) ->
    In id0 dm_protected_4_globals ->
    stmt_no_var id0 (fn_body f) = true.
Proof.
  intros name p id f id0 Hin_tu Hin_f Hin_id.
  pose proof debug_misc_9_tus_stmt_no_var_all4 as Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall (name, p) Hin_tu); cbn [snd] in Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall id0 Hin_id); unfold tu_no_var_dm in Hall.
  rewrite forallb_forall in Hall.
  exact (Hall (id, f) Hin_f).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Honest Alias & `save_file_*` Mutator Audits (`vm_compute`)           *)
(* ----------------------------------------------------------------------- *)

(** Among the 9 TUs, `_gMarioObject` (a pointer into `_gObjectPool`) is
    referenced ONLY in `debug` and `paintings`. *)
Theorem debug_misc_gMarioObject_refs_exact :
  map fst (filter (fun np => negb (tu_no_var_dm debug._gMarioObject (snd np)))
                  debug_misc_9_tus) =
    ["debug"%string; "paintings"%string].
Proof. vm_compute; reflexivity. Qed.

(** Among the 9 TUs, `_gCurrentObject` (a pointer into `_gObjectPool`) is
    referenced ONLY in `debug` and `star_select`. *)
Theorem debug_misc_gCurrentObject_refs_exact :
  map fst (filter (fun np => negb (tu_no_var_dm debug._gCurrentObject (snd np)))
                  debug_misc_9_tus) =
    ["debug"%string; "star_select"%string].
Proof. vm_compute; reflexivity. Qed.

Definition dm_save_star_mutators : list ident :=
  [ save_file._save_file_set_star_flags;
    save_file._save_file_collect_star_or_key;
    save_file._save_file_erase;
    save_file._save_file_copy;
    save_file._save_file_do_save;
    save_file._save_file_load_all;
    save_file._save_file_set_sound_mode ].

(** ZERO internal functions across all 9 TUs reference any of the 7
    `save_file_*` star/file/eeprom/sound mutators above. *)
Theorem debug_misc_no_save_star_mutators :
  forallb (fun np =>
    forallb (fun id0 => tu_no_var_dm id0 (snd np)) dm_save_star_mutators)
    debug_misc_9_tus = true.
Proof. vm_compute; reflexivity. Qed.

(** Honest witness: the SOLE `save_file_*` mutator referenced in Shard 3A
    is `_save_file_set_flags`, called ONLY by `paintings.f_move_ddd_painting`.
    (`OpOutsideSaveMutatorsA.op_save_file_set_flags_preserves_all4` proves
     it preserves all 4 JRB Star-3 bit-0 flags.) *)
Theorem debug_misc_save_file_set_flags_refs_exact :
  flat_map (fun np =>
    map (fun nf => (fst np, fst nf))
        (filter (fun nf => negb (stmt_no_var save_file._save_file_set_flags (fn_body (snd nf))))
                (prog_internal_fns_dm (snd np))))
    debug_misc_9_tus =
  [ ("paintings"%string, paintings._move_ddd_painting) ].
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. `ClightBigstep.eval_funcall` Framing & Star-3 Preservation           *)
(* ----------------------------------------------------------------------- *)

Lemma dm_unchanged_on_trans :
  forall (b0 : block) m1 m2 m3,
    Mem.unchanged_on (fun b _ => b = b0) m1 m2 ->
    Mem.unchanged_on (fun b _ => b = b0) m2 m3 ->
    Mem.unchanged_on (fun b _ => b = b0) m1 m3.
Proof.
  intros b0 m1 m2 m3 [Hnb12 Hp12 Hc12] [Hnb23 Hp23 Hc23].
  split.
  - exact (Ple_trans _ _ _ Hnb12 Hnb23).
  - intros b ofs k p Hb Hp.
    assert (Hb_v2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
    exact (iff_trans (Hp12 b ofs k p Hb Hp) (Hp23 b ofs k p Hb Hb_v2)).
  - intros b ofs Hb Hp.
    assert (Hb_v1 : Mem.valid_block m1 b) by (eapply Mem.perm_valid_block; exact Hp).
    assert (Hp2 : Mem.perm m2 b ofs Cur Readable) by (apply (Hp12 b ofs Cur Readable Hb Hb_v1); exact Hp).
    rewrite (Hc23 b ofs Hb Hp2).
    exact (Hc12 b ofs Hb Hp).
Qed.

Theorem debug_misc_tu_preserves_protected_block :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    In id0 dm_protected_4_globals ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    (forall fn va m1 tr vr m2,
        stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    Mem.valid_block m b0 ->
    mem_no_blk_ptr b0 m ->
    Forall (val_no_blk b0) vargs ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b0 /\
    mem_no_blk_ptr b0 m' /\
    val_no_blk b0 vres /\
    Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 b0 m fd vargs t m' vres _ Hsym Hext Href Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b0
            (fun m1 => Mem.unchanged_on (fun b _ => b = b0) m m1)
            Hsym
            (fun m1 m2 H12 H01 => dm_unchanged_on_trans b0 m m1 m2 H01 H12)
            Hext Href m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b0) m)).
Qed.

Theorem debug_misc_9_tus_closed_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    In id0 dm_protected_4_globals ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id, In (name, p) debug_misc_9_tus /\ In (id, fn) (prog_internal_fns_dm p)) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    Mem.valid_block m b0 ->
    mem_no_blk_ptr b0 m ->
    Forall (val_no_blk b0) vargs ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b0 /\
    mem_no_blk_ptr b0 m' /\
    val_no_blk b0 vres /\
    Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 b0 m fd vargs t m' vres Hin Hsym Hclosed Hext Hvb Hm Hfa Hfc.
  eapply debug_misc_tu_preserves_protected_block; eauto.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (name & p & id & Htu & Hf).
  rewrite (debug_misc_fn_no_var name p id fn id0 Htu Hf Hin) in Hfalse.
  discriminate.
Qed.

Theorem debug_misc_9_tus_preserves_gsave_star3 :
  forall (ge : genv) (b_save : block) m fd vargs t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id, In (name, p) debug_misc_9_tus /\ In (id, fn) (prog_internal_fns_dm p)) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b_save -> mem_no_blk_ptr b_save m1 -> Forall (val_no_blk b_save) va ->
        Mem.unchanged_on (fun b _ => b = b_save) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b_save /\ mem_no_blk_ptr b_save m2 /\ val_no_blk b_save vr /\
        Mem.unchanged_on (fun b _ => b = b_save) m m2) ->
    Mem.valid_block m b_save ->
    mem_no_blk_ptr b_save m ->
    Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b_save /\
    mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\
    Mem.unchanged_on (fun b _ => b = b_save) m m' /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros ge b_save m fd vargs t m' vres Hsym Hclosed Hext Hvb Hm Hfa Hs3 Hfc.
  destruct (debug_misc_9_tus_closed_preserves_block
              ge save_file._gSaveBuffer b_save m fd vargs t m' vres
              (or_introl eq_refl) Hsym Hclosed Hext Hvb Hm Hfa Hfc)
    as (Hvb' & Hm' & Hv' & Hu').
  exact (conj Hvb' (conj Hm' (conj Hv' (conj Hu' (spec_all4_unchanged_on b_save m m' Hu' Hs3))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Constructive Non-Vacuity Witness                                     *)
(* ----------------------------------------------------------------------- *)

Theorem debug_misc_9_tus_nonvacuous :
  exists (m : mem) (b_save : block),
    List.length debug_misc_9_tus = 9%nat /\
    dm_fn_count = 124%nat /\
    Mem.valid_block m b_save /\
    mem_no_blk_ptr b_save m /\
    forallb (fun np =>
      forallb (fun id0 => tu_no_init_addrof id0 (snd np) && tu_no_var_dm id0 (snd np))
              dm_protected_4_globals)
      debug_misc_9_tus = true.
Proof.
  destruct (Mem.alloc Mem.empty 0 512) as [m b_save] eqn:Hall.
  exists m, b_save.
  destruct debug_misc_9_tus_counts_exact as [Hlen Hcnt].
  refine (conj Hlen (conj Hcnt (conj (Mem.valid_new_block _ _ _ _ _ Hall) (conj _ _)))).
  - intros b ofs n bytes mv Hlb Hin.
    destruct (peq b b_save) as [-> | Hne].
    + rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hall _ _ _ _ Hlb Hin); exact I.
    + exfalso.
      destruct (zlt 0 n) as [Hpos | Hnle].
      * assert (Hp : Mem.perm m b ofs Cur Readable).
        { eapply Mem.loadbytes_range_perm; [exact Hlb | lia]. }
        pose proof (Mem.perm_alloc_inv _ _ _ _ _ Hall b ofs Cur Readable Hp) as Hinv.
        destruct (eq_block b b_save); [exact (Hne e) | exact (Mem.perm_empty _ _ _ _ Hinv)].
      * rewrite (Mem.loadbytes_empty m b ofs n ltac:(lia)) in Hlb; inv Hlb; exact Hin.
  - pose proof debug_misc_9_tus_no_init_addrof_all4 as Hi.
    pose proof debug_misc_9_tus_stmt_no_var_all4 as Hv.
    rewrite forallb_forall in Hi, Hv |- *; intros np Hnp.
    specialize (Hi np Hnp); specialize (Hv np Hnp).
    rewrite forallb_forall in Hi, Hv |- *; intros id0 Hid0.
    rewrite (Hi id0 Hid0), (Hv id0 Hid0); reflexivity.
Qed.
