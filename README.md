# sm64-wmotr-abc-proof

Machine-checked reasoning about the **Super Mario 64** decompilation, aimed at a formal
*impossibility* result for the **Wing Mario over the Rainbow (WMotR)** case of the
**A Button Challenge (ABC)**.

Route: **Rocq (Coq) + CompCert `clightgen`**. Pinned decomp C source → Clight ASTs (in
Rocq, under `generated/`) → hand-written analyses and theorems over those ASTs (under
`proofs/`). The toolchain is configured N64-faithfully (32-bit pointers, big-endian).

> **The proof, claim by claim.** The [proof explorer](https://matt-kempster.github.io/sm64-wmotr-abc-proof/)
> is an outline of the theorems with each claim's status, reason and source (built from `explorer/`).
>
> **The picture.** [`docs/proof-machine.html`](docs/proof-machine.html) explains the whole
> argument visually and doubles as the status page. It includes a to-scale height gauge, the
> crawl of every write to Mario's y, and the proof as machinery with a status lamp on each
> part. Open it in a browser.
>
> **Status.** Both capstones are proved *conditionally*: they rest on named open rows, listed in
> the "Open surface" section of `.claude/skills/proof-discipline/SKILL.md`.
> - **GOAL 1, no A press ⇒ never flying** (`proofs/NoAImpliesNoFly/`): proved for one real
>   `execute_mario_action`; the whole-frame version shares GOAL 2's open rows.
> - **GOAL 2, WMotR requires A** (`wmotr_noA_height_bound_linked12`,
>   `proofs/WMotRRequiresA/HeightFrame.v`): a no-A run keeps Mario at or below y = 2796, while
>   red coin #2 needs 2980. The step is a whole real game frame. The link from the height bound
>   to "the star is not collected" is still separate (`docs/TRUST.md` 0.3).

---

## The theorem being built (GOAL 1)

**Claim.** Over the linked Clight program (`mario`, `interaction`, `mario_step`, the
`mario_actions_*` handlers, and the engine files they call), if the per-frame input
never has the A button pressed, then Mario's `action` field never takes a value in the
tainted set (the flying actions, flying-triple-jump, and the cannon path that can launch
into flying).

The proof shape: every entry into the tainted action set is shown to be **A-gated** (a
census over the generated AST + per-site gate lemmas), and a value/provenance engine
walks the real execution of the frame showing nothing else can write a tainted value
into the `action` cell — including through pointer chases, stack locals, out-params,
and cross-TU calls. Memory well-formedness (`MWFReal.v`) supplies the anti-aliasing
facts (block distinctness, safe store windows, pointer-chase closure).

**Verify it yourself:**

```sh
bash pipeline/build.sh proofs                      # build everything
bash .claude/skills/proof-discipline/discipline_check.sh   # the full audit
```

The audit checks: clean build, no `Admitted`/`Axiom`/`sorry` anywhere, the capstones'
`Print Assumptions` footprint (only standard CompCert axioms), and the structural
firewall (nothing load-bearing hides in `Unwired/`). It also prints the **residual
surface** — the named hypotheses the capstone still assumes. That list, not the green
build, is the honest progress meter.

### What is still assumed

Named hypotheses on the capstones, never `Admitted`. The current list is the "Open surface"
section of `.claude/skills/proof-discipline/SKILL.md`; everything a reader must believe is in
`docs/TRUST.md`.

---

## The one rule: this is a PIPELINE, not a bespoke model

The single most important convention in this repo:

> **We do not hand-write or hand-edit a Clight/Rocq model of SM64.**
> Every Clight artifact is **mechanically generated** from pinned upstream source by a
> reproducible script. Proofs are written *against* generated artifacts; they never edit
> them. Any unavoidable hand-modification of the *input* is captured as a **patch**, not
> as an in-place edit.

Why: the credibility of the eventual theorem rests on the model faithfully reflecting the
real, byte-matching decompilation. A bespoke hand-built model is unfalsifiable hand-waving.
A regenerable pipeline is auditable: anyone can re-run it from the pinned commit and get
byte-identical output.

If you feel the urge to tweak a generated file, the answer is always one of:
1. fix the **pipeline**, or
2. add a **patch** to the input, or
3. write the adjustment as a lemma in **`proofs/`**.

A second discipline guards against the subtler failure mode (proving true things about
fictions): see `.claude/skills/proof-discipline/SKILL.md`. Residual gaps are kept as
*named hypotheses on the capstone*, so `Print Assumptions` plus the audit script always
tell the whole truth.

---

## Layout

```
docs/            TRUST.md (what a reader must believe), RENAMING.md, coq-traps.md;
                 docs/history/ is an archive, not guidance
vendor/sm64/     pinned submodule: the n64decomp/sm64 source of truth
patches/         hand-modifications to input, as *.patch
pipeline/        scripts: source -> preprocessed C -> clightgen -> generated/*.v
                 + build.sh / check.sh / assumptions.sh drivers
experiments/     self-contained inputs not from upstream (the M0 toy)
generated/       GENERATED Clight ASTs (.v) of the SM64 translation units.
                 Committed, never hand-edited; regenerate via pipeline.
proofs/          hand-written Rocq over generated/ (see proofs/README.md):
  Generic/         subject-independent: frame lemmas, callgraph reach,
                    symbolic linking (cross-TU calls without vm_compute-ing
                    the whole linked program)
  MarioModel/      the engine: action taint census (CensusV2), A-gate lemmas
                    (AGates), memory well-formedness (MWFReal), the value/
                    provenance walkers and per-TU "surface" files
  NoAImpliesNoFly/ GOAL 1 capstones (NoAImpliesNoFlyTwelve.v, NoAImpliesNoFlyFrame.v)
  WMotRRequiresA/  GOAL 2: the whole-frame height bound (HeightFrame.v)
  Toy/ Shadow/     the original M0/M1 pipeline demos
_CoqProject      Rocq logical-path map
Makefile         top-level: regenerate + build proofs
```

Everything load-bearing is in the transitive closure of the GOAL-1 capstone (the
**spine**). Anything compiled but not consumed by the spine lives under an `Unwired/`
directory, and CI forbids the spine from importing it — staging can't masquerade as
results.

## Toolchain & build

Built into a dedicated opam switch so it can't disturb other projects:

```sh
opam repo add coq-released https://coq.inria.fr/opam/released
opam switch create sm64-proof ocaml-base-compiler.4.14.2 --no-switch
opam install coq-compcert        # provides `clightgen` + the compcert.* Rocq libs
```

(`coq-compcert` requires **OCaml < 5** — on a 5.x switch opam silently resolves to an
ancient CompCert. Known-good versions: OCaml 4.14.2, Coq 8.19.2, coq-compcert 3.15.)

Then build through the pipeline drivers (they activate the switch and set
memory guardrails — don't run bare `coqc`):

```sh
bash pipeline/build.sh proofs                       # build the proofs
bash pipeline/assumptions.sh <Module.Path> <thm>    # Print Assumptions of a theorem
python3 pipeline/check_unwired.py                   # spine/Unwired firewall
```

## License

The proof code in `proofs/` is Copyright 2026 Matt Kempster and contributors, licensed under the
[Apache License 2.0](proofs/LICENSE). Unless you say otherwise, a contribution to `proofs/` is made
under the same license.

The license covers `proofs/` only. In particular it does **not** cover:

- **Game-derived material**: `generated/` (Clight translated from the SM64 decompilation), the
  `vendor/sm64` submodule, and any game code or data quoted inside a proof. We claim no rights in these
  and grant none.
- **Dependencies**, which are not included here and have their own terms. CompCert is the one to check:
  its standard distribution is for non-commercial use, with many files, including nearly all those
  imported here, also available under the LGPL. The exception is `SimplLocalsproof`, used for one lemma in
  `proofs/Interp/SymExec2.v`.
