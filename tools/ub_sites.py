"""Inventory of the C that the proof's preprocessing changes relative to the ROM build.

The ROM is built by IDO (which predefines __sgi) from vendor/sm64 WITHOUT
-DNON_MATCHING -DAVOID_UB; the proof's C adds those flags (plus whatever proof
shim headers pipeline/ adds).  This preprocesses every clightgen'd TU both
ways with clightgen's own preprocessor, diffs the token streams, and maps each
changed hunk back to its source file:line.  Every hunk is a site that needs a
TRUST.md 2.2 row.

    python3 tools/ub_sites.py [TU ...]      (run inside `source pipeline/env.sh`)
"""
import difflib
import os
import re
import subprocess
import sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SM64 = "vendor/sm64"
COMMON = ["-nostdinc", f"-I{SM64}/include", f"-I{SM64}/build/us", f"-I{SM64}/build/us/include",
          f"-I{SM64}/src", f"-I{SM64}", f"-I{SM64}/include/libc",
          "-DVERSION_US=1", "-DF3DEX_GBI_2=1", "-DF3DEX_GBI_SHARED=1", "-D_FINALROM=1",
          "-DTARGET_N64=1", "-D_LANGUAGE_C=1"]
PROOF = ["-DNON_MATCHING=1", "-DAVOID_UB=1"]
SHIM = ["-include", "pipeline/proof_n64.h"]
NO_SHIM = {"shadow", "behavior_data"}   # mirrors the Makefile (SM64_CG vs SM64_CGP)
PER_TU = {"memory": ["-DPROOF_MEMORY_C=1"],   # mirrors the Makefile's per-recipe extras
          "level_script": ["-DPROOF_LEVEL_SCRIPT_C=1"]}
# TUs whose proof build goes through a pipeline/tu/ wrapper (the ROM side stays the vendor file)
WRAP = {"level_script": "pipeline/tu/level_script.c"}
ROM = ["-D__sgi=1"]   # IDO predefines __sgi (macros.h: matching build, GLOBAL_ASM live)
TUS = ("mario mario_actions_airborne mario_actions_moving mario_actions_stationary "
       "mario_actions_submerged mario_actions_cutscene mario_actions_automatic "
       "mario_actions_object interaction behavior_actions level_update mario_step "
       "mario_misc math_util surface_collision memory shadow object_helpers obj_behaviors "
       "obj_behaviors_2 spawn_object object_list_processor behavior_data object_collision "
       "game_init area spawn_sound debug level_script").split()   # every generated SM64 TU


def src_of(tu):
    for d in ("src/game", "src/engine", "data"):
        p = f"{SM64}/{d}/{tu}.c"
        if os.path.exists(os.path.join(ROOT, p)):
            return p
    raise FileNotFoundError(tu)


def preprocess(src, flags):
    """[(file, line, text)] for every non-blank output line."""
    out = subprocess.run(["clightgen", "-E", *COMMON, *flags, src], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    res, f, ln = [], "?", 0
    for line in out.split("\n"):
        m = re.match(r'# (\d+) "([^"]+)"', line)
        if m:
            ln, f = int(m.group(1)), m.group(2)
            continue
        if line.strip():
            res.append((f, ln, " ".join(line.split())))
        ln += 1
    return res


def sites(tu, proof_extra=()):
    src = src_of(tu)
    rom = preprocess(src, ROM)
    prf = preprocess(WRAP.get(tu, src), PROOF + ([] if tu in NO_SHIM else SHIM) + PER_TU.get(tu, [])
                     + list(proof_extra))
    sm = difflib.SequenceMatcher(a=[t for _, _, t in rom], b=[t for _, _, t in prf], autojunk=False)
    out = []
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op == "equal":
            continue
        loc = prf[j1] if j1 < j2 else rom[i1]
        out.append((loc[0], loc[1], [t for _, _, t in rom[i1:i2]], [t for _, _, t in prf[j1:j2]]))
    return out


# Known mechanical classes of hunk: (name, rom->proof text rewrite that explains it)
CLASSES = [
    ("cosine-alias", lambda t: t.replace("gCosineTable", "(gSineTable + 0x400)")),
    # NO_SEGMENTED_MEMORY macro family (macros.h:73-75, proof_n64.h; 2026-10-22)
    ("no-segmented-memory macros (proof_n64.h)", lambda t: re.sub(
        r"\(\(u8 \*\)\((.*?)\) - 0x80000000U\)", r"((void *)(\1))", re.sub(
        r"\(\(uintptr_t\)\((.*?)\) (?:& 0x1FFFFFFF|\| 0x80000000)\)", r"((uintptr_t)(\1))", t))),
]


# Semantic UB-coverage points (TRUST.md 3.2): not preprocessing hunks, but places where a
# lemma or census holds only because CompCert gives the UB case no execution.  On the N64
# the case runs.  Each stays here until a carried invariant / census closes it.
UB_WORKLIST = [
    ("object_helpers.c cur_obj_call_action_function",
     "tbl[o->oAction] loaded with no bounds check (ObjAct.caf_frame)",
     "carry obj_w's ow_act (ObjWorld.act_ok) through the object loop rows; every oAction "
     "write is census-checked in range (ActIdxCensus)"),
    ("camera.c play_cutscene (CUTSCENE_WATER_DEATH)",
     "cutscene 159 (get_cutscene_from_mario_status on ACT_WATER_DEATH) has no case in the "
     "switch, so cutsceneDuration is read uninitialized (CamCutCensus.no_case_values); the "
     "camera table indices themselves are closed for WMotR (CamIdxCensus + CamCutCensus; "
     "GEO_CAMERA mode 16 is a TRUST 3.2 line)",
     "carry Mario's action != ACT_WATER_DEATH (set only by mario_actions_submerged.c; WMotR "
     "has no water, env_w: gEnvironmentRegions NULL)"),
    ("mario.c:427 mario_get_floor_class",
     "m->floor->normal.y read with no NULL check when m->action == ACT_CRAWLING; reached in a "
     "NULL-floor frame from mario_process_interactions (knockback / bully -> set_mario_action_moving), "
     "before execute_mario_action's OOB guard (CompCert: stuck; N64: read near 0, TLB-miss crash)",
     "show Mario is never ACT_CRAWLING with a NULL floor at the interaction phase "
     "(e.g. carry the x/z box so umi's second find_floor always hits)"),
    ("camera.c open_door_cutscene",
     "`s16 result' is returned uninitialized unless Mario's action is ACT_PULLING_DOOR or "
     "ACT_PUSHING_DOOR (CamStat.open_val: CompCert is stuck there)",
     "show the camera's door event needs a door (WMotR has none)"),
    ("ground_particles.inc.c clear_particle_flags, flame_mario.inc.c bhv_flame_mario_loop",
     "o->parentObj->oActiveParticleFlags written with no NULL check; the invariant allows a NULL "
     "parentObj (CompCert: stuck; N64: write near 0, TLB-miss crash)",
     "carry: these scripts' parentObj is Mario's object (spawned only by spawn_particle in "
     "bhv_mario_update; read by hand, ObjStoreCensus)"),
]


def classify(rom, prf):
    for name, f in CLASSES:
        if [f(x) for x in rom] == prf:
            return name
    return None


def main():
    tus = [a for a in sys.argv[1:] if not a.startswith("-")] or TUS
    by_site = defaultdict(set)
    detail = {}
    for tu in tus:
        for f, ln, rom, prf in sites(tu):
            key = (f, ln)
            by_site[key].add(tu)
            detail[key] = (rom, prf)
    counts = defaultdict(int)
    for (f, ln), t in sorted(by_site.items()):
        rom, prf = detail[(f, ln)]
        c = classify(rom, prf)
        counts[c or "unclassified"] += 1
        if c and "-v" not in sys.argv:
            continue
        print(f"== {f}:{ln}   [{len(t)} TU: {', '.join(sorted(t))}]")
        for x in rom[:6]:
            print(f"   ROM   {x[:150]}")
        for x in prf[:6]:
            print(f"   PROOF {x[:150]}")
    print(f"\n{len(by_site)} changed sites: " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    print(f"\nsemantic UB-coverage worklist (TRUST.md 3.2), {len(UB_WORKLIST)} open:")
    for site, what, path in UB_WORKLIST:
        print(f"  - {site}: {what}\n      discharge: {path}")


if __name__ == "__main__":
    main()
