# Coq traps in this repo (grep the symptom)

A tactic or file with no progress for 20 minutes is hung. Localize with `pipeline/check.sh`: the
hung sentence is the one after the last timed line. Known slow and fine: `StartTerrain.v`
(about 26 min), `PoleHoldT.v` (about 40), `AudioBoot.v`, `BhvStep.v` (about 9).

## Computed tables (`vm_tab`, `live_bhvs`, `bhv_ids`, `cls`, any `filter ..` / `map ..`)

The one rule: tactics and the kernel must never reduce them.
- Prove the lemma over variable lists, then instantiate. A Qed that rewrites a `forallb` /
  `existsb` over the table ran 49 minutes.
- Don't name a boolean or list computed from the table as its own constant; state the vm check
  inline. `Local Opaque` the table. Never `Eval vm_compute` it into a Definition.
- With `In st vm_tab` in scope, avoid `eauto`, `auto`, `tauto`, `eassumption`, `congruence`
  (100 s to a hang). Use explicit witnesses, `rewrite ..; discriminate`, `or_introl`.
- `apply existsb_exists in H`, `apply in_map_iff in H`, `apply filter_In`,
  `proj1 (forallb_forall _ _) <vm lemma>` all hang: wrap them in a small generic lemma.
- `Hypothesis H : In st vm_tab` in a Section costs about 115 s per declaration.
- Never convert `In x bhv_ids` to `In x (filter ..)`: use `ObjWorld.bhv_ids_eq`.

## Arithmetic and offsets

- Never `unfold FieldWin.ucl` in a hypothesis with variable offsets (2^15 cases); use `ucl_eq`,
  `ucl_lo`, `ucl_disj`, `ucl_field`.
- `cbn; tauto` for `In 57 [1; 3; ..]` over Z literals can take 20+ min; use
  `cbn [In]; repeat (first [left; reflexivity | right])`.
- `lia` with about 60 block disequalities in context runs out of memory: `clear` first.
- `unfold OW.O_HSCOUNT, RAW_OFF` is sequential; the wrong order leaves a folded term and lia fails.
- `cbn` / `injection` expand `4 * Z.of_nat i` into a match: `remember` the offset first.
- In Z scope write `(v_i st + 1)%nat`.
- `lia` splits on every `<>` in context, also between blocks: about 100 block inequalities make it run
  out of memory. `clear -` down to the hypotheses it needs first, or prove the bound as its own lemma.

## Stores, environments, conversion

- A bare `discriminate` (or `eassumption`) with a `Mem.store .. = Some m1` hypothesis can evaluate it and
  hang: name the hypothesis (`intros X; discriminate X`).
- `repeat rewrite PTree.gso` under an evar hangs: use a counted `do N`.
- `ltac:(vm_compute; reflexivity)` as a term whose type still holds an unresolved evar runs out of
  memory: `assert` the fact first, with the statement read off the hypothesis (`MpiBreak`'s `vkchk`).
- A match on `(prog_comp_env P) ! S` under a Definition makes Qed / discriminate evaluate the whole
  environment: keep it a Notation over a generic lemma and destruct it before any discriminate.
- `cbn in *` in a section with the program in scope hangs. Name the target.
- vm over `create_object`'s fact list with open values does not end: follow one cell through the
  stores (`SpawnRow.fx_y`).
- A wrapper Definition around an executor call makes Qed run the interpreter: state the check
  inline and consume it through a generic soundness lemma.
- `tauto` in a section with a `Qfam` hypothesis hangs.
- `eassumption` on `linkorder` goals hangs; pass the hypothesis (`StatLeaves.nas`).
- A generic `eapply .. ; eassumption` over the keep rows hangs: spell the binders out.

## Plumbing

- Lemmas drop unused section hypotheses at `End`, so positional arguments shift; a wrong count can
  unify over a table and hang silently. `About` the lemma first.
- `rewrite ! E in H |- *` rewrites one instantiation only.
- An Ltac body cannot name hypotheses it did not introduce. Names bound by `match goal` vanish
  after the match (`rename` inside).
- Ltac patterns like `find_symbol G (v_s ?st)` do not match (projection); match `_ _`.
- `check.sh` does not rebuild a stale dependency.
- `build.sh X.vo` without `-f CoqMakefile` checks nothing and returns 0.
- `pkill -f X` kills its own shell (exit 144); kill by PID.
- Probe pattern for a failing boot check: copy `StartTerrain` up to `wchk_gen_true`, turn the tail of
  `wchk` into a tuple of its sub-checks and `Eval vm_compute` it (about 9 min).
- An `Inductive` whose constructors name a generated program (`(prog_defmap OH.prog) ! f = ...`, or `prog_comp_env OH.prog` as an index) makes the kernel unfold the program while checking the definition: 18 GB. Take the composites and the lookup relation as section variables and instantiate after (Unwired/PostWalk.v, `SHAPE`).
