# Entry coverage: what is left, and the decision it needs (2026-11-25)

Written for a precise question to the user.  Nothing here is done.
Source: read-only pass over the code and docs (line refs as of e57d2a33).

## What the capstones assume at the start

`mem_ok_lp bm MWF init`, `Phi init`, `plat_still init`, `OWl init`.  These
are proved for a family of start memories (StartSat / StartCarry).  Three
things separate that family from a real arrival from the castle.

## 1. Castle residue vs R7

R7 (`MWFReal.v:258`): every pointer loaded from a SafeB block points into a
SafeB block.  It ranges over all bytes of SafeB blocks, live or not; it says
nothing about non-pointer values.  SafeB is the user's choice subject to
`SafeB_syms_ok` (object pool, behavior scripts, camera/gfx symbols are in;
`non_safeb_syms` -- gMarioStates, gControllers, gGlobalTimer,
sInteractionHandlers, gMarioAnimsBuf, the stored statics, knockback tables --
are out).

In the proved family, residue is never arbitrary: free object slots are boot
zeros plus what `clear_objects` wrote, the main pool is a fresh block.  On a
real entry those cells hold bytes from the castle and every earlier level.

The exact unproved fact: **no cell in a SafeB block holds a pointer to a
`non_safeb_syms` block** at WMotR entry.  All other residue (integers,
floats, pointers to other objects / scripts / the pool) is harmless.
Whether vanilla code ever stores such a pointer is unknown.

Options:
- **A. Prove it.**  Needs an invariant over every frame since power-on
  (title, menus, castle, earlier levels; much of that code is not linked).
  Very large.  Capstone wording unchanged.
- **B. Weaken R7 to live cells only.**  Changes `MWF_real`, which GOAL 1
  shares, so `mem_ok_lp` means something different in both capstones; every
  pointer chase needs a liveness proof, and real code does chase stale
  slots, so it may not be provable.  Large.
- **C. Keep it as a named coverage gap.**  Docs only: TRUST states the fact
  above as the one thing a real entry must satisfy.  An emulator RAM scan at
  entry for the excluded symbols' addresses would be evidence, not proof.

Recommendation: C now, with the RAM scan; A is a separate project.

## 2. Anim-buffer layout (S7) -- independent of 1, and not a question

The witness gives the animation buffer its own block; in the real game it
shares the main pool with surfaces, camera and floor.  So `anim_apart`,
`ff_D2`, `ff_Dbt`, `ff_Wf`, `cam_w` fail on any real entry, whatever the
residue.  Repair: apartness per byte range instead of per block.  Medium;
restates internal clauses of Phi's world (PhiW / ffw), not `mem_ok`.  This
is track-2 work (queue item iv), no new assumption expected.

## 3. `m->input`: dropping the 0x882 constraint

Today: any u16 with bits 0x882 (A_PRESSED, A_DOWN, INTERACT_OBJ_GRABBABLE)
clear.  That is what the frame-boundary invariant reads.  A real castle exit
has them clear already: no A by the challenge premise, and GRABBABLE is set
only in dive/punch actions while the exit frames are ACT_DISAPPEARED.

To drop the constraint, the start premise must differ from the frame
invariant.  The capstones would take, instead of the four premises,

    start_ok init := exists init0 i,
      mem_ok_lp bm MWF init0 /\ Phi init0 /\ plat_still init0 /\ OWl init0
      /\ Mem.store Mint16unsigned init0 bm 2 (Vint i) = Some init

and need either (a) a read-footprint proof that nothing reads bytes [2,4) of
Mario before frame 1's `update_mario_inputs` zeroes them (the project has
write censuses, not read footprints: medium to large), or (b) a staged
invariant without the input clause up to that call (restates GOAL 1's walk:
large).

Gain: small.  The constraint is already implied by "no A" plus the exit
action.  Recommendation: do not do it; say in TRUST why the 0x882 clause is
true of a real entry (it already does).

## The question for the user

1. Residue vs R7: accept option C (named gap + RAM-scan evidence), or
   invest in A?
2. `m->input`: agree to leave the 0x882 clause in the start premise?
