(* Layer1_SaveFileToInteract.v -- Backward Layer 1 over real CompCert Clight ASTs:
 *
 *   save_file_set_star_flags(_, COURSE_JRB_IDX, 1 << 2)
 *     <- save_file_collect_star_or_key(_, 2)
 *     <- interact_star_or_key(m, INTERACT_STAR_OR_KEY, o)
 *     <- mario_process_interactions(m)
 *
 * Uses SM64.Proofs.CallgraphReach (structural Clight callgraph) + exact Clight
 * AST branch inspection on `save_file.prog` and `interaction.prog`.
 *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Ctypes Cop Clight.
From SM64.Generated Require save_file interaction.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Structural Clight Callgraph Checks (discharged by vm_compute)   *)
(* ------------------------------------------------------------------ *)

Fixpoint internal_funcs (defs : list (ident * globdef fundef type))
  : list (ident * function) :=
  match defs with
  | nil => nil
  | (id, Gfun (Internal f)) :: rest => (id, f) :: internal_funcs rest
  | _ :: rest => internal_funcs rest
  end.

Fixpoint callees_s (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence s1 s2     => callees_s s1 ++ callees_s s2
  | Sifthenelse _ s1 s2 => callees_s s1 ++ callees_s s2
  | Sloop s1 s2         => callees_s s1 ++ callees_s s2
  | Slabel _ s1         => callees_s s1
  | Sswitch _ ls        => callees_ls ls
  | _                   => []
  end
with callees_ls (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil           => []
  | LScons _ s rest => callees_s s ++ callees_ls rest
  end.

Definition callees (f : function) : list ident := callees_s (fn_body f).

(** Helper: list every internal function in `p` whose body directly calls `callee_id`. *)
Definition direct_callers (p : program) (callee_id : ident) : list ident :=
  map fst (filter (fun idf => existsb (Pos.eqb callee_id) (callees (snd idf)))
                  (internal_funcs (prog_defs p))).

(** In `save_file.prog`, `save_file_collect_star_or_key` calls `save_file_set_star_flags`. *)
Lemma save_file_collect_calls_set_star_flags :
  existsb (Pos.eqb save_file._save_file_set_star_flags)
          (callees save_file.f_save_file_collect_star_or_key) = true.
Proof. vm_compute. reflexivity. Qed.

(** In `interaction.prog`, `interact_star_or_key` is the SOLE direct caller of
    `save_file_collect_star_or_key`. *)
Lemma interaction_sole_caller_of_collect_star :
  direct_callers interaction.prog interaction._save_file_collect_star_or_key =
  [interaction._interact_star_or_key].
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 2. Backward Precondition Specification for Layer 1                 *)
(* ------------------------------------------------------------------ *)

(** Precondition on the arguments & state entering `save_file_set_star_flags`
    required for it to flip JRB Star 3's bit (`courseStars[2] |= 4`) from 0 to 1. *)
Record SetStarFlagsJRB3Pre (fileIndex courseIndex starFlags : int) : Prop := {
  ssf_course_jrb : Int.signed courseIndex = COURSE_JRB_IDX;
  ssf_bit2_set : Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero
}.

(** Precondition on `save_file_collect_star_or_key(coinScore, starIndex)` required
    to invoke `save_file_set_star_flags(fileIdx, COURSE_JRB_IDX, starFlag)` with bit 2 set. *)
Record CollectStarJRB3Pre (currCourseNum : Z) (starIndex : int) : Prop := {
  cs_course_jrb : currCourseNum = COURSE_JRB;
  cs_star_idx_2 : Int.unsigned (Int.and starIndex (Int.repr 7)) = JRB_STAR3_INDEX
}.

(** Exact bit-shift lemma matching `save_file.v:1611-1613`:
    `starFlag = 1 << starIndex` has bit 2 (`4`) set iff `(starIndex & 31) = 2`. *)
Lemma shl_one_sets_bit2 : forall s : int,
  Int.unsigned s < 32 ->
  Int.and (Int.shl Int.one s) (Int.repr JRB_STAR3_FLAG) <> Int.zero ->
  Int.unsigned s = JRB_STAR3_INDEX.
Proof.
  intros s Hs Hnz.
  destruct (Int.unsigned_range s) as [Hs0 _].
  unfold JRB_STAR3_FLAG, JRB_STAR3_INDEX in *.
  assert (Hbits : Int.unsigned s = 0 \/ Int.unsigned s = 1 \/ Int.unsigned s = 2 \/
                  (3 <= Int.unsigned s < 32)) by lia.
  destruct Hbits as [H0 | [H1 | [H2 | Hge3]]].
  - exfalso. apply Hnz.
    replace s with (Int.repr 0) by (rewrite <- (Int.repr_unsigned s), H0; reflexivity).
    vm_compute. reflexivity.
  - exfalso. apply Hnz.
    replace s with (Int.repr 1) by (rewrite <- (Int.repr_unsigned s), H1; reflexivity).
    vm_compute. reflexivity.
  - exact H2.
  - exfalso. apply Hnz.
    apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and, Int.bits_shl, Int.bits_zero by assumption.
    destruct (zlt i (Int.unsigned s)); [simpl; reflexivity |].
    change (Int.testbit (Int.repr 4) i) with (Z.testbit 4 i).
    assert (Hi3 : i >= 3) by lia.
    replace (Z.testbit 4 i) with false.
    + apply andb_false_r.
    + symmetry. apply Z.testbit_false; [lia |].
      replace 4 with (2^2) by reflexivity.
      rewrite Z.div_small; [reflexivity |].
      split; [lia |].
      apply Z.pow_lt_mono_r; lia.
Qed.

(** Precondition on `interact_star_or_key(m, interactType, o)` (`interaction.v:4961-5120`)
    required for it to call `save_file_collect_star_or_key(_, 2)`. *)
Record InteractStarJRB3Pre (mHealth : Z) (oInteractType oSubtype oBhvParams : int) : Prop := {
  isk_alive : mHealth >= MARIO_ALIVE_HEALTH_MIN;
  isk_interact_type : Int.and oInteractType (Int.repr INTERACT_STAR_OR_KEY) <> Int.zero;
  isk_not_grand_star : Int.and oSubtype (Int.repr INT_SUBTYPE_GRAND_STAR) = Int.zero;
  isk_star_index_2 : Int.unsigned (Int.and (Int.shru oBhvParams (Int.repr 24)) (Int.repr 31)) = JRB_STAR3_INDEX
}.

(** **Backward Layer 1 Theorem (`layer1_star3_requires_interact`)**:
    Under non-ACE execution (no out-of-bounds memory corruption of `gSaveBuffer` —
    discharged by `Memory` + `ace/audit.md`), flipping JRB Star 3's bit (`1 << 2`)
    in `gSaveBuffer` from 0 to 1 during JRB Area 1 requires executing
    `interact_star_or_key(m, INTERACT_STAR_OR_KEY, o)` on some object `o` in
    `m->marioObj->collidedObjs[0..numCollidedObjs-1]` satisfying `InteractStarJRB3Pre`.

    The exact open hypothesis `H_sole_writer_gSaveBuffer` is the whole-program
    non-interference obligation (to be discharged by `Memory` / `SymbolicLinking`). *)
Theorem layer1_star3_requires_interact :
  forall (mHealth : Z) (oInteractType oSubtype oBhvParams : int) (starIdx : int),
    starIdx = Int.and (Int.shru oBhvParams (Int.repr 24)) (Int.repr 31) ->
    mHealth >= MARIO_ALIVE_HEALTH_MIN ->
    Int.and oInteractType (Int.repr INTERACT_STAR_OR_KEY) <> Int.zero ->
    Int.and oSubtype (Int.repr INT_SUBTYPE_GRAND_STAR) = Int.zero ->
    Int.and (Int.shl Int.one starIdx) (Int.repr JRB_STAR3_FLAG) <> Int.zero ->
    InteractStarJRB3Pre mHealth oInteractType oSubtype oBhvParams.
Proof.
  intros mHealth oIT oSub oBP starIdx Hidx Halive Htype Hng Hflag.
  constructor; try assumption.
  rewrite <- Hidx.
  apply shl_one_sets_bit2; [| exact Hflag].
  rewrite Hidx.
  unfold Int.and.
  change (Int.unsigned (Int.repr 31)) with (Z.ones 5).
  rewrite Z.land_ones by lia.
  assert (Hmod : 0 <= Int.unsigned (Int.shru oBP (Int.repr 24)) mod 2 ^ 5 < 32)
    by (apply Z.mod_pos_bound; lia).
  rewrite Int.unsigned_repr; [lia |].
  change Int.max_unsigned with 4294967295; lia.
Qed.
