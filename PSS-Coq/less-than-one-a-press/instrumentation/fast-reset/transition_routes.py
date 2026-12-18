"""Run the standard JP movement checks across three controller approaches.

Start each intervention at one sample from 3602 to the target plus one,
inclusive. Score only the target sample. Watch for paired pushes and launches
through twelve further centered polls, even if the target was missed.
"""
import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_search import parent_pads, pad_string, search, settings
from controller_starts import STARTS, B, CENTER


def pose(x, z, speed, yaw, angle=0):
    return dict(x=x, z=z, radius=1, min=speed-0.001, max=speed+0.001, yaw=yaw, angle=angle)


# The symmetric direct filter contains the working bin and one extra yaw
# (-14016). Inspect any matches before claiming the desired facing.
ROUTES = {
    "direct-14485": (3607, 3674, pose(1221.522, -5667.026, 316.587463, -14024, 8)),
    "repeat-41481": (3612, 3675, pose(1520.191, -6062.248, -314.721741, -4832)),
    # Screen the entire interval between the positive departure heading
    # (-7438) and the later correction (-7328), regardless of speed or XZ.
    "side-588": (3626, 3687, dict(yaw=-7383, angle=55)),
}


def batches(c_up, target, edges):
    yield range(c_up-4, c_up+4)
    yield range(target-6, target+2)
    if not edges:
        for lo, hi in [(3602, c_up-4), (c_up+4, target-6)]:
            for start in range(lo, hi, 8):
                yield range(start, min(start+8, hi))


def job_for(name, query, samples):
    _, target, goal = ROUTES[name]
    prefix = STARTS[query["start"]]
    assert prefix["kind"] == "controller" and query["tail"] == "center"
    first = prefix["sample"]
    index = target-first
    return dict(query, **goal, history="both", after=index, through=index, ticks=index+12,
                windows=",".join(str(n-first) for n in samples))


def blocks(pads):
    return "\n".join(f"{len(list(group))} {pad_string(pad) if pad else 'base'}"
                     for pad, group in itertools.groupby(pads))


def landing_job(query, kick, x, landing, target):
    """Fix a recovered jump kick, then search around its landing."""
    first = STARTS[query["start"]]["sample"]
    # Preserve the opening 'base' markers in the exported controller recipe.
    q = settings(dict(query, ticks=target-first+12))
    assert q["size"] == 1 and q["tail"] == "center"
    pads = parent_pads(q, 1, first, lambda _: None)
    start = kick-first-1
    pads[start:start+3] = [(B, x, 0), (0, x, 0), CENTER]
    program = blocks(pads)
    index = landing-first
    return dict(start=query["start"], program=program, history="held", tail="center",
                ticks=q["ticks"], after=index+6, through=index+6, physical=306, keep=12,
                windows=f"{index}:{index+5}")


def studies():
    """Add focused comparisons without duplicating the original pad histories."""
    catalog = json.loads((HERE.parents[1]/"docs/controller-studies.json").read_text(encoding="utf8"))
    names = {
        "direct-14485": ("1184 exit on 3674",
            "Require +316.587 at the working XZ and check yaw −14032…−14016. The last yaw is just outside the working bin."),
        "repeat-41481": ("1193 approach on 3675",
            "Require −314.722 at the original XZ and look for −4832 before the proposed 1191 turn."),
        "side-588": ("1202 to 1191 on 3687",
            "Screen yaw −7438…−7328 alone. Check position, wall and speed separately if any input matches."),
    }
    goals = {}
    for name, (title, description) in names.items():
        cu, target, _ = ROUTES[name]
        starts = [cu-3, cu-2, cu-1, cu, cu+1, target-5, target-2, target]
        goals["check-"+name] = dict(title="Movement check · "+title, description=description,
                                   query=job_for(name, catalog[name]["query"], starts))
    for name, kick, x, landing in [("direct-14485", 3607, -120, 3617),
                                    ("repeat-41481", 3609, 120, 3619),
                                    ("side-588", 3623, 120, 3633)]:
        goals["land-"+name] = dict(
            title=f"After the kick · land on {landing}",
            description=f"Keep the inherited-A kick on {kick}. Look for horizontal velocity magnitude "
                        f"at least 306 on {landing+6}. Compare actual travel and the next action.",
            query=landing_job(catalog[name]["query"], kick, x, landing, ROUTES[name][1]))
    # Follow the +120 walking branch through its natural takeoff on 3638.
    landing = settings(goals["land-side-588"]["query"])
    first = STARTS[landing["start"]]["sample"]
    opening = parent_pads(landing, 1, first, lambda _: None)[:3637-first-1]
    program = blocks(opening) + "\n2 - 120 0\n1 -,B,Z -120:120:40 -120:120:40\n1 - -120,0,120 -120,0,120"
    offset = 3643-first
    air = dict(start=landing["start"], history="held", program=program, tail="center",
               ticks=offset+12, after=offset, through=offset, physical=306, windows=f"{offset-4}:{offset}")
    goals["air-speed-762"] = dict(title="Freefall near 762 · speed",
        description="Try steering, diving or ground pounding after takeoff. Check horizontal velocity on 3643.",
        query=air)
    goals["air-travel-762"] = dict(title="Freefall near 762 · actual travel",
        description="Repeat the speed check and also require at least 306 units of XZ displacement on 3643.",
        query=dict(air, travel=306))
    return {**goals, **catalog}


def scan(movie, name, query, edges):
    c_up, target, _ = ROUTES[name]
    by_history = {True: [], False: []}
    for samples in batches(c_up, target, edges):
        job = job_for(name, query, samples)
        result = next(item for item in search(movie, job) if item["type"] == "result")
        assert result["size"] == "1" and not result["partial"]
        assert [run["held"] for run in result["runs"]] == [True, False]
        for run in result["runs"]:
            assert not run["hits"] and not run["ended"]
            probes = run["transitions"]["samples"]
            assert sorted(p["sample"] for p in probes) == list(samples)
            by_history[run["held"]].extend(probes)
        print(name, samples.start, samples.stop-1, file=sys.stderr, flush=True)

    for held, probes in by_history.items():
        totals = Counter()
        events = Counter()
        for p in probes:
            totals.update({k: p[k] for k in ("tested", "hits", "motion", "actions", "atTarget")})
            events.update(p["events"])
        latest = {k: max((p["sample"] for p in probes if p[k]), default=None)
                  for k in ("motion", "actions", "atTarget")}
        print(json.dumps(dict(route=name, held=held, target=target, starts=len(probes),
                              totals=totals, latest=latest, events=events)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--route", choices=ROUTES, help="Run only the selected approach.")
    parser.add_argument("--edges", action="store_true", help="Check only eight starts near C-up and the last eight.")
    args = parser.parse_args()
    catalog = studies()
    for key in [args.route] if args.route else ROUTES:
        scan(args.movie, key, catalog[key]["query"], args.edges)
