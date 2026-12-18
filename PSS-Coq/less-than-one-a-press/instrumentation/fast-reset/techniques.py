"""Index the decomp's direct movement writers and action dispatch labels.

Regenerate with Python 3.10+ from the workspace. --check compares the index.
The textual scan is intentionally independent of the Rocq Clight checks.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4] / "reference-sm64-decomp"
GAME = ROOT / "src/game"
OUTPUT = HERE.parents[1] / "docs/technique-index.md"
GROUPS = ("stationary", "moving", "airborne", "submerged", "cutscene", "automatic", "object")
SIGNATURE = re.compile(r"^(?:\w+[\s*]+)+?(\w+)\s*\([^;{}]*?\)\s*\{", re.M)
FIELD = re.compile(r"(?:->|\.)\s*(faceAngle\s*\[\s*1\s*\]|intendedYaw|slideYaw|forwardVel|"
                   r"slideVel[ZX]|vel\s*\[\s*[012]\s*\]|angleVel\s*\[\s*1\s*\])"
                   r"\s*(?:[-+*/|&^]?=(?!=)|\+\+|--)")
COPY = re.compile(r"\bvec3s_(?:copy|set)\s*\([^,;]*->faceAngle\s*,")
ACT = re.compile(r"^#define\s+(ACT_(?!(?:FLAG|GROUP|ID)_)\w+)\s+(0x[\da-fA-F]+)", re.M)
CASE = re.compile(r"\bcase\s+(ACT_\w+)\s*:")
REFS = re.compile(r"\b(?:INPUT_[A-Z0-9_]+|[ABZRUL]_BUTTON|[UDLR]_CBUTTONS)\b")


def clean(path):
    # Keep offsets and line numbers stable. Include conditional branches.
    text = path.read_text(encoding="utf8")
    return re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"',
                  lambda m:re.sub(r"[^\n]"," ",m[0]),text,flags=re.S)


def inspect():
    sources = {p.name:clean(p) for p in GAME.glob("mario*.c")}
    for name in ("interaction.c","platform_displacement.c","level_update.c"):
        sources[name]=clean(GAME/name)
    acts = {a:GROUPS[(int(v,16)&0x1c0)>>6] for a,v in ACT.findall(clean(ROOT/"include/sm64.h"))}
    switches = defaultdict(list)
    hits = defaultdict(lambda:defaultdict(list))
    for name,text in sorted(sources.items()):
        sigs=list(SIGNATURE.finditer(text))
        def owner(offset):
            return next(s[1] for s in reversed(sigs) if s.start()<=offset)
        def record(match,field):
            func = owner(match.start())
            # Exclude a local setup helper for a different stage and the
            # outbound copy of facing to the camera's display state.
            if func.startswith("ssl_sd_tas_") or (field=="faceAngle[*]" and func=="update_mario_info_for_cam"):
                return
            hits[name,func][field].append(text.count("\n",0,match.start())+1)
        for m in FIELD.finditer(text):
            record(m,re.sub(r"\s","",m[1]))
        for m in COPY.finditer(text):
            record(m,"faceAngle[*]")
        for m in re.finditer(r"\bmario_set_forward_vel\s*\(\s*(?:m|mario|gMarioState)\s*,",text):
            record(m,"speed helper")
        for m in CASE.finditer(text):
            if owner(m.start()).startswith("mario_execute_"):
                switches[m[1]].append((name,text.count("\n",0,m.start())+1))
    return sources,acts,switches,hits


# Classify the site that actually writes yaw. A function may have other
# reachable branches. New writer names must be reviewed before publication.
YAW_GROUPS = (
    ("Walking", "Flat high-speed walk retains backward speed less about 1.1. Positive speed is capped at 48 before slope effects.", "update_walking_speed"),
    ("Ground slide", "Requires a slide update. Facing turns by at most 512. The stored vector can be capped on that update.", "update_sliding_angle"),
    ("Air turn", "Airborne butt slide or its holding variant, with analog input and no horizontal wind. Speed and yaw draw on the same stick.", "update_air_with_turn"),
    ("Wall response", "Read the caller and last wall. Very slippery deceleration can keep magnitude. A hard air collision normally leads to a stop or knockback.", "mario_bonk_reflection common_air_action_step"),
    ("Saved wall angle", "Sidestep then braking entry with action state 1. Movement on the next dispatch decides whether the speed survives.", "begin_braking_action"),
    ("Idle copy", "An eligible idle analog exit assigns intended yaw. The usual stationary step zeroes speed if executed first.", "check_common_idle_cancels"),
    ("Sign alignment", "B with a readable sign and eligible pose. Alignment over 11 updates. High-speed access remains open.", "act_reading_sign"),
    ("Slow reset", "Turnaround copy at 8 or magnitude below 18. Steep-floor push at magnitude 16. Ledge hang normally stops or drops at −8.", "begin_walking_action mario_push_off_steep_floor check_ledge_climb_down check_ledge_grab"),
    ("New A edge", "The facing writes on these jump and wall-kick paths require a fresh press on the ordinary approaches. The non-kick wall response is separate.", "set_steep_jump_action set_mario_action_airborne check_wall_kick act_air_hit_wall"),
    ("Object dependency", "Needs the corresponding held object, attacker, shell, grabbable target, NPC, cannon, pole or rotating surface. No applicable ordinary PSS trigger identified.", "mario_check_object_grab bully_knock_back_mario unused_determine_knockback_action determine_knockback_action check_object_grab_mario act_riding_hoot act_holding_pole act_climbing_pole act_grab_pole_fast act_top_of_pole act_grabbed act_in_cannon act_reading_npc_dialog update_shell_speed act_holding_bowser check_common_hold_idle_cancels apply_platform_displacement"),
    ("Other environment or ability", "Requires wind, lava, burning, twirling, flight, hanging, water or a related ability without a known normal PSS entry.", "interact_strong_wind lava_boost_on_wall update_lava_boost_or_twirling update_flying_yaw update_hang_moving act_burning_ground act_twirl_land update_swimming_yaw act_caught_in_whirlpool update_metal_water_walking_speed update_metal_water_jump_speed act_metal_water_falling act_hold_metal_water_falling"),
    ("Outside the approach", "Initialization, debug, door, different course, save menu or already collecting a star.", "init_mario handle_save_menu act_debug_free_move act_star_dance act_star_dance_water act_unlocking_key_door act_unlocking_star_door act_entering_star_door act_going_through_door act_bbh_enter_spin act_bbh_enter_jump jumbo_star_cutscene_falling jumbo_star_cutscene_flying"),
)


def yaw_index(hits):
    writers = {fn: len(fields.get("faceAngle[1]", ())) + len(fields.get("faceAngle[*]", ()))
               for (_, fn), fields in hits.items()
               if "faceAngle[1]" in fields or "faceAngle[*]" in fields}
    names = [fn for _, _, group in YAW_GROUPS for fn in group.split()]
    if len(set(names)) != len(names) or set(names) != set(writers):
        raise ValueError(f"Review yaw writer groups. Difference: {set(names) ^ set(writers)}")
    result = ["", "## Facing changes by access condition", "",
              f"{sum(writers.values())} direct writes in {len(writers)} functions, including the whole-array copy. "
              "The groups summarize a manual source review. The generator checks coverage of the writer names. "
              "See [speed costs and evidence](yaw-costs.md) before excluding a route.", "",
              "| Group | Sites | Access and cost | Functions |", "| --- | ---: | --- | --- |"]
    for label, note, group in YAW_GROUPS:
        funcs = group.split()
        count = sum(writers[fn] for fn in funcs)
        result.append(f"| {label} | {count} | {note} | " + ", ".join(f"`{fn}`" for fn in funcs) + " |")
    return result


def generate():
    src,acts,dispatch,hits=inspect()
    counts=Counter(g for g in acts.values())
    out=["# Movement source index","",
         "Generated by [techniques.py](../instrumentation/fast-reset/techniques.py). "
         "Read the [technique guide](techniques.md) for applicability to PSS. "
         "Line numbers refer to the workspace decomp under `src/game`.","",
         "This is a textual coverage check. Conditional source branches are included. "
         "The scan does not establish that Mario can enter an action, or find all indirect writes, "
         "aliases, changes inside callees, action sequences or collision effects.","",
         "## Action dispatch","",
         f"The header names {len(acts)} action constants. The seven action dispatchers contain "
         f"{len(dispatch)} distinct case labels. A missing case can indicate a special path or unused ID.","",
         "| Group | Header | Dispatcher labels | Header names missing from dispatch |",
         "| --- | ---: | ---: | --- |"]
    for g in GROUPS:
        names={a for a in acts if acts[a]==g}
        out.append(f"| {g} | {counts[g]} | {len(names & dispatch.keys())} | "
                   + (", ".join(sorted(names-dispatch.keys())) or "—")+" |")
    unexpected=sorted(dispatch.keys()-acts.keys())
    if unexpected:
        out.extend(["","Additional labels in dispatch include "+", ".join(unexpected)+"."])
    out.extend(yaw_index(hits))
    out.extend(["","## Direct writes","",
                "The scan includes "+", ".join(f"`{n}`" for n in sorted(src))+". "
                "It counts assignments to the named fields and calls to the forward speed helper. "
                "A whole-vector copy into the facing array has its own entry. "
                "A local setup helper for another stage and the copy out to the camera are excluded. "
                "Input tests can occur in the caller or earlier in the update.",""])
    def count(k):
        return sum(len(b.get(k,())) for b in hits.values())
    keys=sorted({k for b in hits.values() for k in b})
    out.extend(["| Field or helper | Sites |","| --- | ---: |"]+
               [f"| `{k}` | {count(k)} |" for k in keys])
    for name in sorted(src):
        rows=sorted(((min(min(ls) for ls in h.values()),fn,h)
                     for (n,fn),h in hits.items() if n==name))
        if not rows:
            continue
        out.extend(["",f"### {name}","","| Function | Assignments and calls by line |","| --- | --- |"])
        for _,fn,h in rows:
            fields=", ".join(f"`{k}` {' '.join(map(str,v))}" for k,v in sorted(h.items()))
            out.append(f"| `{fn}` | {fields} |")
    out.extend(["","## Input tests by function","",
                "Explicit INPUT flags and button identifiers in the same files are listed below. "
                "Numeric masks, packed state and indirect reads require separate inspection.",""])
    for name,text in sorted(src.items()):
        sigs=list(SIGNATURE.finditer(text))
        rows=[]
        for k,m in enumerate(sigs):
            body=text[m.end():sigs[k+1].start() if k+1<len(sigs) else len(text)]
            flags=sorted(set(REFS.findall(body)))
            if flags:
                rows.append(f"| `{m[1]}` | {text.count(chr(10),0,m.start())+1} | "
                            +", ".join(f.removeprefix("INPUT_") for f in flags)+" |")
        if rows:
            out.extend([f"### Inputs in {name}","","| Function | Line | Input tests |","| --- | ---: | --- |",*rows,""])
    out.extend(["## Action labels by dispatcher","",
                "Each line number is a switch case in the corresponding action file. "
                "Shared cases may jump into the same code.",""])
    for g in GROUPS:
        out.extend([f"### mario_actions_{g}.c","","| Action | Lines |","| --- | ---: |"])
        for key in sorted(dispatch):
            lines=[str(n) for file,n in dispatch[key] if file==f"mario_actions_{g}.c"]
            if lines:
                out.append(f"| `{key}` | {', '.join(lines)} |")
        out.append("")
    return "\n".join(out).rstrip()+"\n"


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    index=generate()
    if args.check:
        if OUTPUT.read_text(encoding="utf8")!=index:
            raise SystemExit("Movement index is stale")
    else:
        OUTPUT.write_text(index,encoding="utf8")
    print(OUTPUT.name,len(index.splitlines()),"lines")
