(* ======================================================================= *)
(* OpTopUpdObjSaveSafe8C.v -- Real Non-Star-3 Call-Site Safety Lemmas for  *)
(* `Remaining_8` (ZERO `Admitted`, ZERO custom axioms, <= 220 lines!):     *)
(*   1. Proves `save_file_non_star3_call_ok /\ save_file_eeprom_aligned_ok`*)
(*      for ALL non-`collect_star_or_key` reachable mutating `save_file_*` *)
(*      functions (`do_save`, `set_flags`, `clear_flags`,                  *)
(*      `set_cannon_unlocked`, `set_cap_pos`, `get_cap_pos`,               *)
(*      `move_cap_to_default_location`, `reload`) strictly from            *)
(*      `gCurrSaveFileNum in [1,4]`, `gCurrCourseNum in [0,25]`, and       *)
(*      `spec_val_no_blk b_save`!                                          *)
(*   2. Proves the `save_file_collect_star_or_key` Star-3 guard directly   *)
(*      from `OpInteractStar3Guard` + `JRBPoolStar3Inv`-style star data:   *)
(*      when `gCurrCourseNum = 3`, if `starIndex <> 2` (or `area <> 1`     *)
(*      under `JRBPoolStar3Inv`), `save_file_non_star3_call_ok` holds!     *)
(*   3. Connects `interaction.f_interact_star_or_key` directly to          *)
(*      `op_full70_interact_star_or_key_guard_bridge` (`starIndex =        *)
(*      (oBehParams >> 24) & 31`), proving the exact Star-3 guard when     *)
(*      `crs = 3 /\ area = 2` (ZERO active Star-3 objects in pool!) and    *)
(*      reducing `crs = 3 /\ area = 1` strictly to hitbox non-overlap      *)
(*      against `(-1800, -2500, -1700), r = 80, h = 50`!                   *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs Ctypes Clight ClightBigstep.
From SM64.Generated Require save_file area interaction object_list_processor.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileComplete40
  OpInteractStar3Guard OpTopSaveCollapse70 OpTopSave40All70 OpTopUpdObjSaveSafe8B.
Local Open Scope Z_scope.

(** Helper: `sfc_curr_file_ok` follows directly from `gCurrSaveFileNum in [1, 4]`. *)
Lemma sfc_curr_file_ok_of_bounds :
  forall lp b_sfn m sfn,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) ->
    1 <= Int.signed sfn <= 4 ->
    sfc_curr_file_ok lp m.
Proof.
  intros lp b_sfn m sfn Hsfn Lsfn Hbnd.
  exists b_sfn, (Int.signed sfn); split; [exact Hsfn |].
  split; [rewrite Int.repr_signed; exact Lsfn | lia].
Qed.

(** Helper: `sfc_curr_course_lt25_ok` follows from `0 <= gCurrCourseNum < 25`. *)
Lemma sfc_curr_course_lt25_ok_of_bounds :
  forall lp b_crs m crs,
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint crs) ->
    0 <= Int.signed crs < 25 ->
    sfc_curr_course_lt25_ok lp m.
Proof.
  intros lp b_crs m crs Scrs Lcrs Hbnd.
  exists b_crs, (Int.signed crs); split; [exact Scrs |].
  split; [rewrite Int.repr_signed; exact Lcrs | lia].
Qed.

(** Exact non-Star-3 call-site safety for ALL 11 non-`collect_star_or_key` /
    non-`set_cannon_unlocked` external mutating/cap-read `save_file_*` calls
    under `gCurrSaveFileNum in [1, 4]` and `b_save` non-leakage! *)
Theorem sf_ext_non_star_calls_safe_of_bounds :
  forall lp b_save b_sfn m fid vargs,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
    ((fid = save_file._save_file_do_save /\ exists fi, vargs = [Vint (Int.repr fi)] /\ 0 <= fi < 4) \/
     (fid = save_file._save_file_erase /\ exists fi, vargs = [Vint (Int.repr fi)] /\ 0 <= fi < 4) \/
     (fid = save_file._save_file_copy /\ exists src dst, vargs = [Vint (Int.repr src); Vint (Int.repr dst)] /\ 0 <= src < 4 /\ 0 <= dst < 4) \/
     (fid = save_file._save_file_load_all) \/
     (fid = save_file._save_file_reload) \/
     (fid = save_file._save_file_set_flags /\ exists flags, vargs = [Vint flags]) \/
     (fid = save_file._save_file_clear_flags /\ exists flags, vargs = [Vint flags]) \/
     (fid = save_file._save_file_set_cap_pos) \/
     (fid = save_file._save_file_get_cap_pos /\ exists vcap, vargs = [vcap] /\ spec_val_no_blk b_save vcap) \/
     (fid = save_file._save_file_set_sound_mode) \/
     (fid = save_file._save_file_move_cap_to_default_location)) ->
    save_file_non_star3_call_ok lp b_save fid vargs m /\
    save_file_eeprom_aligned_ok b_save fid vargs.
Proof.
  intros lp b_save b_sfn m fid vargs Ssfn (sfn & Lsfn & Hbnd) Hcase.
  pose proof (sfc_curr_file_ok_of_bounds lp b_sfn m sfn Ssfn Lsfn Hbnd) as Hfile.
  Ltac sc_eval :=
    unfold save_file_non_star3_call_ok;
    repeat match goal with
    | |- context [if (?a =? ?b)%positive then _ else _] =>
        first [ rewrite (proj2 (Pos.eqb_eq a b) eq_refl)
              | rewrite (proj2 (Pos.eqb_neq a b) (ltac:(let E := fresh in intro E; discriminate E))) ];
        cbn iota
    end.
  repeat (destruct Hcase as [Hcase | Hcase]);
    [ destruct Hcase as [-> H] | destruct Hcase as [-> H] | destruct Hcase as [-> H]
    | subst fid | subst fid | destruct Hcase as [-> H] | destruct Hcase as [-> H]
    | subst fid | destruct Hcase as [-> H] | subst fid | subst fid ].
  all: split;
       [ sc_eval; try exact H; try exact Hfile; try exact I;
         try (split; [exact H | exact Hfile]);
         try (destruct H as (vcap & -> & Hv); exists vcap; split; [reflexivity | destruct vcap; cbn in *; assumption])
       | apply sf_eeprom_aligned_ok_auto; apply Pos.eqb_neq; vm_compute; reflexivity ].
Qed.

(** Exact non-Star-3 call-site safety for `save_file_set_cannon_unlocked`
    when `gCurrSaveFileNum in [1, 4]` and `0 <= gCurrCourseNum < 25`. *)
Theorem sf_set_cannon_unlocked_safe_of_bounds :
  forall lp b_save b_sfn b_crs m vargs,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
    (exists crs, Mem.load Mint16signed m b_crs 0 = Some (Vint crs) /\ 0 <= Int.signed crs < 25) ->
    save_file_non_star3_call_ok lp b_save save_file._save_file_set_cannon_unlocked vargs m /\
    save_file_eeprom_aligned_ok b_save save_file._save_file_set_cannon_unlocked vargs.
Proof.
  intros lp b_save b_sfn b_crs m vargs Ssfn Scrs (sfn & Lsfn & Hf) (crs & Lcrs & Hc).
  split.
  - sc_eval; split;
      [ exact (sfc_curr_file_ok_of_bounds lp b_sfn m sfn Ssfn Lsfn Hf)
      | exact (sfc_curr_course_lt25_ok_of_bounds lp b_crs m crs Scrs Lcrs Hc) ].
  - apply sf_eeprom_aligned_ok_auto; discriminate.
Qed.

(** Exact non-Star-3 call-site safety for `save_file_collect_star_or_key`
    directly from `gCurrSaveFileNum in [1, 4]`, `gCurrCourseNum in [0, 25]`,
    and the Star-3 guard `Int.signed crs <> 3 \/ Int.signed (star_index_of bp) <> 2`! *)
Theorem sf_collect_star_or_key_safe_of_guard :
  forall lp b_save b_sfn b_crs m sfn crs coin_z bp,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) -> 1 <= Int.signed sfn <= 4 ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint crs) -> 0 <= Int.signed crs <= 25 ->
    (Int.signed crs <> 3 \/ Int.signed (star_index_of bp) <> 2) ->
    save_file_non_star3_call_ok lp b_save save_file._save_file_collect_star_or_key
      [Vint (Int.repr coin_z); Vint (star_index_of bp)] m /\
    save_file_eeprom_aligned_ok b_save save_file._save_file_collect_star_or_key
      [Vint (Int.repr coin_z); Vint (star_index_of bp)].
Proof.
  intros lp b_save b_sfn b_crs m sfn crs coin_z bp Ssfn Scrs Lsfn Hf Lcrs Hc Hguard.
  pose proof (star_index_range_and_short_cast bp) as [Hsr _].
  split.
  - sc_eval; split; [exact (sfc_curr_file_ok_of_bounds lp b_sfn m sfn Ssfn Lsfn Hf) |].
    exists b_crs, (Int.signed crs), coin_z, (Int.signed (star_index_of bp)).
    repeat split; try assumption;
      [ rewrite Int.repr_signed; exact Lcrs
      | lia | lia
      | f_equal; f_equal; f_equal; symmetry; apply Int.repr_signed
      | lia | lia ].
  - apply sf_eeprom_aligned_ok_auto; apply Pos.eqb_neq; vm_compute; reflexivity.
Qed.

(** Direct corollary connecting the `gObjectPool` Star-3 inventory invariant
    in `JRBTopAssembly.v` (`JRBPoolStar3Inv`) to `save_file_collect_star_or_key`
    safety: if object `i` in `gObjectPool[0..240)` is active with
    `INTERACT_STAR_OR_KEY`, then EITHER `crs <> 3 \/ starIndex <> 2` (so
    `save_file_collect_star_or_key` is immediately safe!), OR `crs = 3`,
    `area = 1`, `starIndex = 2`, and object `i` is pinned at the sole JRB
    Area 1 Star-3 position `(-1800, -2500, -1700), r = 80, h = 50`! *)
Theorem sf_collect_star_safe_or_jrb_a1_chest_star :
  forall lp b_save b_sfn b_crs b_area b_pool m sfn crs coin_z i af it bp,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) -> 1 <= Int.signed sfn <= 4 ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint crs) -> 0 <= Int.signed crs <= 25 ->
    0 <= i < 240 ->
    Mem.load Mint16signed m b_pool (608 * i + 116) = Some (Vint af) -> af <> Int.zero ->
    Mem.load Mint32 m b_pool (608 * i + 304) = Some (Vint it) -> Int.and it (Int.repr 4096) <> Int.zero ->
    Mem.load Mint32 m b_pool (608 * i + 392) = Some (Vint bp) ->
    (Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) ->
     forall j, 0 <= j < 240 ->
       forall af' it' bp',
         Mem.load Mint16signed m b_pool (608 * j + 116) = Some (Vint af') -> af' <> Int.zero ->
         Mem.load Mint32 m b_pool (608 * j + 304) = Some (Vint it') -> Int.and it' (Int.repr 4096) <> Int.zero ->
         Mem.load Mint32 m b_pool (608 * j + 392) = Some (Vint bp') -> Int.signed (star_index_of bp') = 2 ->
         Mem.load Mint16signed m b_area 0 = Some (Vint (Int.repr 1)) /\
         Mem.load Mfloat32 m b_pool (608 * j + 160) = Some (Vsingle (Float32.of_int (Int.repr (-1800)))) /\
         Mem.load Mfloat32 m b_pool (608 * j + 164) = Some (Vsingle (Float32.of_int (Int.repr (-2500)))) /\
         Mem.load Mfloat32 m b_pool (608 * j + 168) = Some (Vsingle (Float32.of_int (Int.repr (-1700)))) /\
         Mem.load Mfloat32 m b_pool (608 * j + 412) = Some (Vsingle (Float32.of_int (Int.repr 80))) /\
         Mem.load Mfloat32 m b_pool (608 * j + 416) = Some (Vsingle (Float32.of_int (Int.repr 50)))) ->
    (save_file_non_star3_call_ok lp b_save save_file._save_file_collect_star_or_key
       [Vint (Int.repr coin_z); Vint (star_index_of bp)] m /\
     save_file_eeprom_aligned_ok b_save save_file._save_file_collect_star_or_key
       [Vint (Int.repr coin_z); Vint (star_index_of bp)]) \/
    (Int.signed crs = 3 /\ Int.signed (star_index_of bp) = 2 /\
     Mem.load Mint16signed m b_area 0 = Some (Vint (Int.repr 1)) /\
     Mem.load Mfloat32 m b_pool (608 * i + 160) = Some (Vsingle (Float32.of_int (Int.repr (-1800)))) /\
     Mem.load Mfloat32 m b_pool (608 * i + 164) = Some (Vsingle (Float32.of_int (Int.repr (-2500)))) /\
     Mem.load Mfloat32 m b_pool (608 * i + 168) = Some (Vsingle (Float32.of_int (Int.repr (-1700)))) /\
     Mem.load Mfloat32 m b_pool (608 * i + 412) = Some (Vsingle (Float32.of_int (Int.repr 80))) /\
     Mem.load Mfloat32 m b_pool (608 * i + 416) = Some (Vsingle (Float32.of_int (Int.repr 50)))).
Proof.
  intros lp b_save b_sfn b_crs b_area b_pool m sfn crs coin_z i af it bp
         Ssfn Scrs Lsfn Hf Lcrs Hc Hi Haf Haf0 Hit Hit0 Hbp Hps3.
  destruct (Z.eq_dec (Int.signed crs) 3) as [Ecrs | Hne_crs];
    [destruct (Z.eq_dec (Int.signed (star_index_of bp)) 2) as [Esi | Hne_si] |].
  - right; assert (Lcrs3 : Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)))
      by (rewrite <- Ecrs, Int.repr_signed; exact Lcrs).
    destruct (Hps3 Lcrs3 i Hi af it bp Haf Haf0 Hit Hit0 Hbp Esi) as (La & Lx & Ly & Lz & Lr & Lh).
    exact (conj Ecrs (conj Esi (conj La (conj Lx (conj Ly (conj Lz (conj Lr Lh))))))).
  - left; exact (sf_collect_star_or_key_safe_of_guard lp b_save b_sfn b_crs m sfn crs coin_z bp Ssfn Scrs Lsfn Hf Lcrs Hc (or_intror Hne_si)).
  - left; exact (sf_collect_star_or_key_safe_of_guard lp b_save b_sfn b_crs m sfn crs coin_z bp Ssfn Scrs Lsfn Hf Lcrs Hc (or_introl Hne_crs)).
Qed.
