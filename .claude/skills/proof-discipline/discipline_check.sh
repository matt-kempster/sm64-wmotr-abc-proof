#!/usr/bin/env bash
# discipline_check.sh -- "Did you actually prove it, and is it hooked in?"
#
# The mechanical half of proof discipline (see SKILL.md for the judgement half).
# Run it after ANY proof work and before claiming progress. It answers four
# questions that an LLM in la-la-land gets wrong:
#
#   1. BUILDS      -- does the tree actually compile? (a real check, not a claim)
#   2. NO admit    -- any Admitted/Axiom/sorry/Abort vernacular? (= you didn't prove it)
#   3. AXIOMS      -- does each goal capstone rest ONLY on the standard CompCert
#                     axioms (classical logic + CompCert's external-call model)?
#                     (Print Assumptions; a stray PROJECT axiom/admit = a hole)
#   4. HOOKED IN   -- structure check: nothing in the spine depends on Unwired/,
#                     and no orphan sits outside Unwired/ unmarked.
#
# It also PRINTS the residual-hypothesis surface (abstract `reach_*`/`*_avoids`
# Prop parameters that are ASSUMED, not proved) so you can see what is still
# disconnected from the real program -- the thing to discharge, not to pile onto.
#
# Usage (from repo root):
#   bash .claude/skills/proof-discipline/discipline_check.sh
#   bash .claude/skills/proof-discipline/discipline_check.sh SM64.Proofs.X.Y thm [More.Mod thm2 ...]
#
# Default target = the GOAL-1 capstone. Pass "Module.Path theorem" pairs to audit
# others (e.g. a new capstone you just wired in). Exit 0 = clean, 1 = a hole.
set -uo pipefail
cd "$(dirname "$0")/../../.." || exit 2

# Memory cap: re-exec inside a systemd user scope so a runaway coqc gets
# OOM-killed inside its own cgroup instead of thrashing the whole WSL VM
# (2026-09-27: an AssumptionsProbe coqc + a PPO run livelocked 8GB for hours).
# Override with DISC_MEM_MAX=40G; skipped where systemd-run --user is unavailable.
if [ -z "${DISC_CAPPED:-}" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  export DISC_CAPPED=1 SM64_MEMCAPPED=1   # nested pipeline drivers stay in this scope
  exec systemd-run --user --scope --quiet \
    -p MemoryMax="${DISC_MEM_MAX:-34G}" -p MemorySwapMax=1G \
    bash "$PWD/.claude/skills/proof-discipline/discipline_check.sh" "$@"
fi
# shellcheck disable=SC1091
source pipeline/env.sh >/dev/null 2>&1 || true
# The audit's build does NOT go through the shared .vo cache (pipeline/coqc_cache.py)
# even when SM64_VO_CACHE is exported, unless DISC_USE_VO_CACHE=1 is set too.
# (.vos files from `build.sh --quick` are never read: every step below loads .vo.)
if [ "${DISC_USE_VO_CACHE:-0}" != 1 ]; then unset SM64_VO_CACHE; fi

# default capstone(s): "Module.Logical.Path theorem" -- the abstract lp capstone,
# its grounded instantiation (concrete no-A input model; AGates/Taint), the
# v2 grounded capstone (concrete reached set; engine contract PROVED via
# EngineV2Consumer), AND the MWF-grounded capstone (concrete run invariant
# MWF_real; all 14 MWF projection/stability hypotheses PROVED via MWFReal --
# the sharpest of the four, but see the VACUITY note below).
if [ "$#" -eq 0 ]; then
  set -- SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyLinked noA_no_spawn_never_flying_lp \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyLinked noA_no_spawn_never_flying_real \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyLinked noA_no_spawn_never_flying_real_v2 \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyLinked noA_no_spawn_never_flying_real_mwf \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyTwelve noA_no_spawn_never_flying_linked12 \
         SM64.Proofs.MarioModel.Linked12Sat linked12_inhabited \
         SM64.Proofs.NoAImpliesNoFly.PositiveControl A_pressed_frame_reaches_flying \
         SM64.Proofs.NoAImpliesNoFly.PoleControl noA_pole_frames_run \
         SM64.Proofs.WMotRRequiresA.SpawnTypeRun spawn_type_runs \
         SM64.Proofs.WMotRRequiresA.TerrainRun terrain_runs \
         SM64.Proofs.WMotRRequiresA.HeightFrame wmotr_noA_height_bound_linked12 \
         SM64.Proofs.WMotRRequiresA.HeightFrame wmotr_noA_star_linked12 \
         SM64.Proofs.WMotRRequiresA.HeightFrame wmotr_noA_entry_height_bound_linked12 \
         SM64.Proofs.WMotRRequiresA.HeightFrame wmotr_noA_entry_star_linked12 \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyFrame noA_never_flying_frame_linked12 \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyFrame noA_entry_never_flying_frame_linked12 \
         SM64.Proofs.NoAImpliesNoFly.NoAImpliesNoFlyFrame noA_never_flying_mario_linked12 \
         SM64.Proofs.WMotRRequiresA.StartCarry goal2_start_caps \
         SM64.Proofs.WMotRRequiresA.EntryRun entry_bound \
         SM64.Proofs.WMotRRequiresA.StartSat goal2_start_sat \
         SM64.Proofs.NoAImpliesNoFly.BootRun boot_frames_run
fi
# NOTE: the fifth capstone went LIVE with the #95 repair (2026-07-05): the
# negative pin now covers only the 16 genuinely-external whitelist ids and
# vec3f_find_ceil is a PROVED thirteenth rest case (RestSurface.vfc_pres);
# the old exempt-wide pin was refutable (capstone_negative_pin_refuted).

# The standard, sound axioms a CompCert proof of the REAL program legitimately
# rests on. TWO groups:
#   (a) classical logic + functional extensionality + proof irrelevance (Coq
#       stdlib / CompCert lib/Axioms.v). proof_irr surfaces the moment the
#       capstone touches Ctypes composite-env / linkorder metatheory (composite
#       records carry proof-irrelevant well-formedness proofs; field_offset_stable
#       and linkorder reasoning use it). It is a standard sound CompCert axiom,
#       used pervasively in CompCert's own memory model -- NOT a project Axiom.
#   (b) CompCert's abstract external-call model (common/Events.v Parameters/Axioms):
#       external_functions_sem/properties, inline_assembly_sem/properties. These
#       appear the moment the capstone references the REAL eval_funcall (the
#       clightgen'd frame can reach an external/builtin call), so they are a
#       TETHERING signal, not a hole -- every whole-program CompCert proof rests
#       on them. They are NOT project Axioms and NOT Admitted lemmas.
ALLOWED='Classical_Prop.classic
FunctionalExtensionality.functional_extensionality_dep
Axioms.proof_irr
ClassicalDedekindReals.sig_not_dec
ClassicalDedekindReals.sig_forall_dec
Events.external_functions_sem
Events.external_functions_properties
Events.inline_assembly_sem
Events.inline_assembly_properties'

fail=0
line() { printf '%s\n' "------------------------------------------------------------"; }

# 1. BUILDS ---------------------------------------------------------------
line; echo "[1/4] BUILD (does it actually compile?)"
if bash pipeline/build.sh proofs >/tmp/_disc_build.log 2>&1; then
  echo "  OK -- tree compiles."
else
  echo "  FAIL -- tree does not compile. Last lines:"; tail -5 /tmp/_disc_build.log | sed 's/^/    /'
  fail=1
fi

# 2. NO admit/axiom/sorry vernacular -------------------------------------
line; echo "[2/4] NO HOLES (Admitted / Axiom / sorry / Abort vernacular)"
holes=$(git grep -nE '^[[:space:]]*(Admitted|Axiom|Conjecture|Parameter|Abort)\b|\b(sorry|admit|give_up)\b' -- 'proofs/**/*.v' \
        | grep -vE ':[[:space:]]*\*|\(\*' || true)
if [ -z "$holes" ]; then
  echo "  OK -- no admit/axiom/sorry in the proof source."
else
  echo "  FAIL -- found incomplete-proof vernacular:"; echo "$holes" | sed 's/^/    /'
  fail=1
fi

# 3. AXIOMS of each capstone ---------------------------------------------
line; echo "[3/4] AXIOM FOOTPRINT (capstones rest only on the standard CompCert axioms)"
while [ "$#" -ge 2 ]; do
  mod="$1"; thm="$2"; shift 2
  out=$(bash pipeline/assumptions.sh "$mod" "$thm" 2>&1); rc=$?
  if [ "$rc" -ne 0 ]; then
    # e.g. coqc OOM-killed by the memory cap: no Axioms: section -> would look "clean"
    echo "  FAIL  $mod.$thm -- assumptions probe failed (exit $rc; 137 = killed, likely memory cap)."
    echo "$out" | tail -3 | sed 's/^/        /'
    fail=1
    continue
  fi
  if echo "$out" | grep -q 'Closed under the global context'; then
    echo "  OK  $mod.$thm -- closed (no axioms)."
    continue
  fi
  # parse only the region AFTER the "Axioms:" header (skip env.sh's banner);
  # axiom NAMES start at column 0 (the type wraps to indented lines)
  names=$(echo "$out" | awk '/^Axioms:/{f=1;next} f' | grep -E '^[A-Za-z_]' | sed -E 's/[[:space:]]*:.*//')
  bad=""
  while IFS= read -r n; do
    [ -z "$n" ] && continue
    echo "$ALLOWED" | grep -qxF "$n" || bad="$bad $n"
  done <<< "$names"
  if [ -z "$bad" ]; then
    echo "  OK  $mod.$thm -- only standard CompCert axioms (classical + external-call model)."
  else
    echo "  FAIL  $mod.$thm -- NON-STANDARD axiom(s):$bad"
    echo "        (a project Axiom or an Admitted lemma surfaces here -- it is a hole.)"
    fail=1
  fi
done

# 4. HOOKED IN (structure) -----------------------------------------------
line; echo "[4/4] HOOKED IN (firewall + no orphans)"
if python3 pipeline/check_unwired.py | sed 's/^/  /'; then :; else fail=1; fi
# no size-0 global that reached code touches (tools/size0_globals.py, 2026-10-22):
# a global every linked TU only declares has a size-0 block in Genv.init_mem, so
# every load / store through it has no execution and the capstones hold
# vacuously on that code.
if s0=$(python3 tools/size0_globals.py); then
  echo "  OK -- $(echo "$s0" | head -1)"
else
  echo "  FAIL -- a reached global has a size-0 block (give it storage, TRUST 2.4):"
  echo "$s0" | grep -A1 '^(a)' | sed 's/^/    /'
  fail=1
fi

# INFO: residual-hypothesis surface (assumed, not proved -- the discharge targets)
line; echo "[info] RESIDUAL HYPOTHESES still ASSUMED (discharge these; don't pile onto them):"
git grep -nE 'Definition (reach_[a-z_]+|[a-z_]*(avoids|preserves)|[a-z_]*_ok) .*: Prop' -- 'proofs/**/*.v' \
  | sed 's/^/  /' || true
echo "  -> a lemma whose statement merely ASSUMES one of these (e.g. \`reach_body_avoids P ge ->\`)"
echo "     is NOT progress on the theorem until that hypothesis is itself proved for the REAL program."

line
if [ "$fail" -eq 0 ]; then
  echo "VERDICT: clean -- but clean is the FLOOR, not progress. This says the tree is"
  echo "hygienic and hooked in; it does NOT say the bottom line moved. Progress = a"
  echo "residual above proved for, or sharpened toward, the REAL program (tethering)."
  echo "See SKILL.md 'Did you advance the bottom line?'."
else
  echo "VERDICT: FAIL -- fix the holes above before claiming the proof advanced."
fi
exit "$fail"
