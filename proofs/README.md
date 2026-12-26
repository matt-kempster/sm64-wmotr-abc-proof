# `proofs/`: structure

Hand-written Rocq over the generated Clight ASTs.

| | Goal | Capstone |
|---|---|---|
| **GOAL 1** | no A ⇒ never flying | `NoAImpliesNoFly/NoAImpliesNoFlyTwelve.v` (one `execute_mario_action`), `NoAImpliesNoFlyFrame.v` (whole frame) |
| **GOAL 2** | WMotR cannot be done with 0 A presses | `WMotRRequiresA/HeightFrame.v`, `wmotr_noA_height_bound_linked12` |

Both are conditional on named open rows; see "Open surface" in
`.claude/skills/proof-discipline/SKILL.md`.

```
proofs/
  Generic/            subject-independent analyses and frame lemmas
  Interp/             sound Clight interpreter and symbolic executor (runs the real code in Coq)
  MarioModel/         action census, A-gates, memory well-formedness, value walkers
  NoAImpliesNoFly/    GOAL 1
  WMotRRequiresA/     GOAL 2 (README there: the argument chain)
  Toy/ Shadow/        pipeline demos
```

**The idiom.** A goal directory holds its capstone and the files on its spine. Anything proved but
not yet reachable from the capstone sits in a sibling `Unwired/`. All of it is in `_CoqProject`
and compiled. To wire a piece in, `git mv` it out of `Unwired/` and fix its `_CoqProject` path;
imports resolve by unique basename. Old file names: [`../docs/RENAMING.md`](../docs/RENAMING.md).

---

Licensed under [Apache 2.0](LICENSE); see the main README for what that does not cover.

## Enforcement: `unused ⇒ unwired` (CI)

`pipeline/check_unwired.py` (a CI step) enforces the idiom mechanically:

1. **Firewall** — no file *outside* an `Unwired/` subtree may `Require` a file
   *inside* it (innermost boundary, so nesting works). The moment an `Unwired/`
   file is actually used by the spine, the build fails until it's promoted out.
2. **No orphans** — every `.v` *not* under an `Unwired/` must be reachable from a
   file marked as a root, or be marked itself. Markers are header comments:
   `(* spine-root: <why> *)` (a capstone) or `(* kept: <why> *)` (a standalone
   result deliberately not load-bearing, e.g. the `Toy/`/`Shadow/` demos and the
   unwired `Generic/` lemmas). A new lemma left unused in a spine dir is flagged.

Run locally: `python3 pipeline/check_unwired.py`.

## Fast iteration (`--quick`) and the shared `.vo` cache

Both are opt-in. The plain `bash pipeline/build.sh proofs`, the audit, and CI are unchanged.

```sh
bash pipeline/build.sh --quick -j2                 # every file to .vos (statements only)
bash pipeline/build.sh --quick -j2 proofs/X/Y.vo   # just Y and its deps, as .vos
bash pipeline/build.sh --vok -j2 proofs/X/Y.vo     # check Y's Qed bodies against .vos deps
SM64_VO_CACHE=$HOME/.cache/sm64-vo bash pipeline/build.sh -j2 proofs   # shared cache
SM64_VO_CACHE=$HOME/.cache/sm64-vo bash pipeline/build.sh --no-cache -j2 proofs
bash pipeline/vo_cache_gc.sh 10                    # keep the 10 most recently used GB
```

`--quick` skips the bodies of opaque (`Qed`) proofs only. Transparent definitions,
`Eval vm_compute` inside a `Definition`, and proofs inside a `Section` without
`Proof using` are still computed. Use it to re-check edited files after a full or cached
build: an edited walk file takes seconds instead of minutes. From scratch, the whole tree
still takes about an hour. `.vos` never stands in for a `.vo`: assumptions probes and the
audit load `.vo` files.

The cache (`pipeline/coqc_cache.py`) keys each compile on sha256 of: the toolchain (coqc
version, config, and a listing of the stdlib and CompCert files), the coqc flags with paths
relative to the repo root, the source bytes, and the bytes of each direct dependency's
`.vo`. A `.vo` records the digests of the libraries it was built against, so direct deps
fix the whole closure. Worktrees at different absolute paths share entries, because `.vo`
and `.glob` files hold no physical paths. On a hit, the outputs are copied in after a
sha256 check, using tmp-file + rename. Entries are stored only after coqc exits 0.
