---
name: proof-discipline
description: Checklist for proof work in this repo. Use before committing Rocq/Coq changes, and before adding a Definition/Lemma/Hypothesis to the spine. Progress means the capstone says more about the REAL SM64 program; a green build, axiom-cleanliness or a new disconnected lemma is not progress. Covers the audit script, the tethering test, phantom-forall rows, and statement fidelity.
---

# Proof discipline

## The one question

> Is the capstone now closer to a **true** statement about the **real** SM64
> program than it was before?

Green builds, axiom-cleanliness and new true lemmas are the floor. They are not the
goal. The failure this skill exists for is a session of clean, `Qed`'d work that is
disconnected from the real theorem: lemmas about placeholders, or a definition that
doesn't mean what its name says. This happened here once: four green, axiom-clean commits,
all in `Unwired/`, and the theorem moved nowhere. See
[*Did you prove what you think you proved?*](https://leanprover-community.github.io/did_you_prove_it.html).

## Open surface (the only status list; the coordinator keeps it current)

Updated 2026-12-28. The rows themselves are the truth (`HeightFrame.v`, `NaSplit.v`,
`ObjRows.v`). Do not add dated entries here: replace lines. History goes in commit messages;
the log up to 2026-12-24 is `docs/history/proof-log.md` (grep it, never read it whole).

**GOAL 2**, `HeightFrame.wmotr_noA_height_bound_linked12`: no-A keeps y <= 2796.

| Open | Where | State |
|---|---|---|
| Mario's actions | `NaSplit.naFA_proved` | PROVED, given the invariant when `execute_mario_action` starts. It uses `PoolData.pool_w` (floor and listed surfaces in the pool, `m->area` = `gCurrentArea`), now in `ffw`; the open object and camera rows must keep it. Mario's whole object update is proved (`MarioTurnW.mario_turn_nt`) from one open fact, `MarioDryRow.mario_dry` (next line) |
| No particle bit of water | `MarioDryRow.mario_dry`, in `Hobj_turns` | open: the result of `execute_mario_action` has none of the bits 32, 64, 256, 4096. Next step: the plan in `Unwired/PfDry.v`'s header |
| Object natives and turns | `Hobj_cou_*`, `Hobj_turns` | `native_res_on` at 5 sites (`TurnTab.row_sites`; the red coin, the hidden star, the cannon, the object bubble and the yellow coin's init are proved, `NativeObj.obj_keep`) and the whole update of 8 scripts (`TurnRow.turn_ter`, `MarioDryRow.turns_other`: box, lid, walking 1-Up, 1-Up in the pole and its spawner, wing cap, water splash, buddy), each from the lid rule's facts at its start. They must keep `oFlags` clear of the self-moving bits (`ow_flg`), listed poles and cannons active (`ow_pca`), Mario's used one listed (`ow_tie`), `fix_ok`. `fix_ok` now pins heights too (`sink_at`: splash, spawner, the two 1-Ups, wing cap), and a touched pole-script slot is never a high pole (`nc2`), and a slot running `bhvCannon` has that `oBehavior`, so P14 to P17 are repaired. P19 too: `bh3_ok` pins the first word of `bhvBowserCourseRedCoinStar`, which `bhvRedCoin`@7 reads (`ObjWorld.bh3_rcs`). P20: `star_par` (in `fix_ok`): one listed hidden star at most, a red coin's parent that runs its script is listed, and that parent is not Mario's slot; `bhvRedCoin`@7 proves it for the parent it stores, @10 uses it. `fix_at` also says a `bhvCoinFormationSpawn`'s parent is neither the star nor Mario's slot (for its call @4), and a slot running `bhvMario` has that `oBehavior` (for the pole trigger's search, @6). Prove the most doubtful rows first instead of reviewing again. What a script's spawn asks of its free slot is proved (`ObjStep.row_g`) |
| Lid rule | `HoldReal.lid_rule` | PROVED across the frame, Mario's update included (`EmaRow.mario_turn_real`), given `seg_rest_spec`'s cells and `sqrtf_ieee` |
| Terrain counter | `CtrRow.hobj_ter_ctr` | PROVED, for real slots (`0 <= k < NSLOT`), from `TABS`, `node24` and `coll_set` (`ObjWorld`, true at the start and after frame 1); `native_res_on` must keep the last two |
| Camera | `Hcam_phi`, `Hcam_ow_res` | labeled, deferred |
| Audio, OS / DMA, sqrtf | `Hls`, `Hdma_*`, `Hsqrtf*` | accepted floors; `Hls` asks only from audio memory's own invariant (`AudioInv`) |
| **Start condition vs real layout** | `Unwired/OneBlock.one_block`, `StartTerrain` S7 | Separation is by byte range, so sharing the main pool's block no longer contradicts it (TRUST 0.4, 3.6): `one_block` derives the clauses from the allocation order. Not shown: a real entry has that order; the witness keeps buffer and table in their own blocks. Left: put them in the pool block in the witness (`docs/anim-layout-plan.md` 3.7); camera vs DMA table: `FfWorld.cam_tb`, which `one_block` does not derive yet |
| Render walk outside Mario's node | `seg_rest_spec`, inside `frame_step` | assumed by definition, so not a visible premise (TRUST 0.5). GAP: the step should be one real pass of `thread5_game_loop`'s loop body; missing: drawing, pause / unpause, level script |
| Height bound to "star not collected" | TRUST 0.3 | `wmotr_noA_star_linked12` is conditional on the object rows. `obj_w` now excludes touching coin #2 (`mc2_ok`, proved at detection); left: bhvRedCoin@10, bhvHiddenRedCoinStar@2 / @5 |
| Real ways into WMotR | `docs/wmotr-entry-census.md` | one start witness; others open |

**GOAL 1**: proved over one `execute_mario_action` (`NoAImpliesNoFlyTwelve.v`, conditional on
its rows). Whole frame (`NoAImpliesNoFlyFrame.v`): open rows = GOAL 2's.

**Reserved for the user:** the `la` / `SafeB_syms_ok` premise question; any new assumption.

**STOP rule:** when a change makes more than 3 still-open rows ask something new, a worker stops
and reports; the coordinator decides (user's go-ahead, 2026-12-24). New assumptions and changes to
what a capstone claims still go to the user.

**Anti-spiral check, for every new invariant clause or row promise:**
1. It is checked true at the real start state AND after the one real frame we run, before anything
   is built on it.
2. For each open row it lands on, name the real code that should satisfy it, and look for a store
   that breaks it. "Probably fine" is not enough.
3. It repairs a named false row. No clause is added only because it may be useful.
4. Known-false rows are listed in the table above. If two landings in a row leave that list no
   shorter, stop adding clauses and rethink the design.

**One owner at a time** for each shared definition: `obj_w` (ObjWorld.v), `inputs_ok` / `ffw`
(FfWorld.v), `pre_of` / `post_of` (FrameSplit.v), `HeightFrame.v`. Add a separately named
conjunct with an accessor; never destruct by position. An `obj_w` change costs a StartTerrain
rebuild (about 26 min), so batch them.

## What counts as progress

1. **Eliminate a row.** Prove it for the real program.
2. **Refine a row** into sharper real pieces that can each be discharged, even if the
   count goes up. This counts only if the new rows:
   - are about real program objects (named functions, fields and offsets from
     `generated/`);
   - are strictly more precise than what they replaced;
   - have a credible discharge path;
   - are consumed on the spine.

   Decompose the gap; never collapse it. A row that restates the conclusion is laundering.
3. **Partial work aimed at 1 or 2, on the spine.** Half a closure on the spine beats a
   finished lemma in `Unwired/`.
4. **Finding that a row, number or design claim is false.** This is progress too, and
   often the most valuable kind. Examples: E3's Δ_pot, the VIRTUAL_TO_PHYSICAL UB frames,
   the flank ∀-rows.

`Unwired/` work isn't done until it is promoted: `git mv` it onto the spine and have a
spine file use it. Otherwise say plainly that nothing consumes it yet. CI's firewall
forbids the spine from importing `Unwired/`.

## We don't need `forall`: SM64 is one specific codebase

One program, one call graph, one set of externals. A row that quantifies over every
`le` / `fd` / `ef` / memory can admit states the game never produces. Then a true fact
becomes a false row. It happened repeatedly:

- `forall le m` in a per-`Sassign` check, where a temp was allowed to alias Mario's block
  although the program had just loaded it from `marioObj`;
- the GOAL-2 flank rows, "spec ⇒ MWF m ⇒ MWF m'" over every m' matching loose y/action
  clauses;
- "y ≤ YMAX is preserved by a frame": false, since upward velocity is unconstrained;
- the crux row with a Φ that lacks an action whitelist, which would range over mem_ok
  memories in A-gated actions.

The fix is always the same: reason about the actual execution, or enumerate the actual
finite set. If a row looks true but won't go through, first ask whether it ranges over
states the program never reaches. Also ask whether each premise is satisfiable: an
unsatisfiable oracle premise makes everything above it vacuous (the P1′ lesson).

## PIPELINE, not bespoke

Every fact about SM64 comes from the clightgen'd AST in `generated/`. Pin constants and
offsets there with `vm_compute` (e.g. `mario_pos_offset_concrete`), and never transcribe
them by hand. Numbers the proof depends on (budgets, level data) come from tools that read
the vendor source, such as `tools/goal2_ladder.py` and `tools/goal2_budget.py`, not from
prose. Check prose against code before building on it.

## How to add an `ffw` fact (GOAL 2's frame-world invariant)

`FfWorld.ffw` is `Ple .. /\ (exists d, ffw_facts G bm m d) /\ floor_data G m`. Here
`d : ffw_wit` is a record of witnesses (`fw_bo`, `fw_ab`, ...) and `ffw_facts` is a record of
named Prop fields (`ff_Lo`, `ff_D4`, `ff_LBS`, ...). Consumers never destruct it by position.
`ffw_unpack EX` names everything and keeps `FWF : ffw_facts ..`. Rebuilds go through
`ffw_rebuild` / `ffw_rebuild_off` / `ffw_keep_off`, whose premises are about the read set
(`ffw_read` / `ffw_read_s` / `ffw_surf_ok`), not about the list of conjuncts. To add a fact:

1. Add a field to `ffw_facts`, plus its hypothesis name in `ffw_unpack` (the `fresh`, the
   `pose proof .. as [..]` and the `ffw_simpl_in`). A new witness instead goes in
   `ffw_wit`, in `ffw_simpl`'s projection list, in `ffw_unpack`'s `destruct d` and in
   `ffw_rebuild`'s `mk_ffw_wit`.
2. If the fact is memory-free, `ffw_rebuild`'s closer already handles it (`assumption`).
   If it reads a cell of Mario's state, add the cell to `ffw_bm_cells`. If it reads a cell
   elsewhere, add a disjunct to `ffw_read` and to `ffw_read_split` (and one closer case in
   `ffw_rebuild`). Every keep proof then gets one more "cell unchanged" goal, closed by
   adding one alternative to its closer list.
3. Establish the fact at boot: add one bullet to `StartSat.ffw11`.
4. A new region also goes in `ff_rl` / `ff_rl_of` and `ffw_reg_ids`, and its symbol fact
   goes in the region lemmas' rewrite lists (`ffw_rl_cases` and the next two). The walk
   machinery's own region list (`FfRun.R0F`, each row's `Eff` / `ff_sizes`) is separate.
   That is the walk's region set, not ffw.

Measured 2026-10-24: a dummy `ff_DUMMY : True` field took 3 lines in `FfWorld.v` (the field
and two names in `ffw_unpack`) and 1 bullet in `StartSat.ffw11`, and no other file changed.
The throwMatrix pin (a witness `bfa`, a region, a symbol fact `ff_SFA` and a read of Mario's
object `ff_LTM`) needed the following outside FfWorld/StartSat:
- one closer alternative per keep proof: the rows' `apply CO`, RenderKeep's `LHo`,
  ProRows' `LHz`/`ozp_k`, FrameSplit's extra `ffw_keep` premise;
- the walk-side region plumbing.

There were no destruct or rebuild edits.
`lvl_w` is the same: `lvl_sym` is `exists id, In id lvl_ids /\ ..`, so a new level cell is
an entry in `lvl_ids` plus its `lvl_w` conjunct. `lvl_w_keep_rl` / `lvl_w_unch` re-prove
generically.

## Coq traps

Before debugging a hang, grep `docs/coq-traps.md`. Add new traps there, one line each.

## The audit (the floor)

```bash
bash .claude/skills/proof-discipline/discipline_check.sh
```

It runs the build, checks for holes, checks each capstone's axiom footprint, and runs the
firewall/orphan check. It also prints the residual surface. Run it before committing proof
changes. To audit a specific capstone:
`discipline_check.sh SM64.Proofs.<Path>.<Module> <theorem> ...`.
Always build via `pipeline/*.sh`, never bare `coqc`: a bare `coqc` can report a false green.

### Fast iteration and the shared .vo cache (opt-in; the audit uses neither)

- `bash pipeline/build.sh --quick -j2 [X.vo ...]` builds `.vos` files (`coqc -vos`), which
  skips the BODY of every `Qed`/`Admitted` proof. Use it to check that statements and their
  consumers line up after an edit. It proves nothing. Never commit on it alone. Use it
  AFTER a full (or cached) build. A file's `.vos` is then empty and its consumers load the
  `.vo`, so an edited walk file re-checks in seconds (measured: TerrainRun 843 s full vs.
  14 s, BootRun 715 vs. 13, PoleControl 640 vs. 4). From scratch it is no shortcut: the
  whole tree took 65 min at -j2, because these are NOT skipped:
  - `Definition`s and `Defined` terms, and `Eval vm_compute` inside a `Definition`
    (`mario_anim_data` alone takes 9 min);
  - any proof inside a `Section` that has no `Proof using` (coqc -vos cannot skip it; checked
    on a toy). The `*Row.v` files, for example, still cost 5 min each;
  - PositiveControl (25 min, 10.8 GB, cause unknown).

  A `vm_compute` inside `Lemma … Qed` outside a Section IS skipped. `--vok X.vo` then checks
  X's proofs against its deps' `.vos` files.
- `SM64_VO_CACHE=$HOME/.cache/sm64-vo bash pipeline/build.sh -j2 proofs` shares compiled
  outputs between worktrees. When a file's source, coqc flags, toolchain and dependency `.vo`
  bytes all match an earlier successful compile, its `.vo`/`.glob` are copied in
  (`[vo-cache] HIT`) instead of being rebuilt. Two worktrees compiling the same key at the same
  time compile it once (`WAIT`). Use `--no-cache` to bypass it, and
  `bash pipeline/vo_cache_gc.sh [GB]` to trim it (default 10 GB).
- `discipline_check.sh` ignores `SM64_VO_CACHE` unless `DISC_USE_VO_CACHE=1` is set. It never
  reads `.vos` files.

## Before claiming progress, answer

- **What got more real?** Name the placeholder that became a generated-AST object, or the
  row that was discharged or sharpened.
- **New assumption?** Is it a refinement or a laundering? Update `docs/TRUST.md` in the
  same commit.
- **Spine or island?**
- **Statement fidelity:** do `step`, `mem_ok`, `Phi` and `y_le` still mean what their
  names claim?
- **Non-vacuity:** are the rows jointly satisfiable? Does a positive control or real-game
  tether (`experiments/oracle`) exercise them?
