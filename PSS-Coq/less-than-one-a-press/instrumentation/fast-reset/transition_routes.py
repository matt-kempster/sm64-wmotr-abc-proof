"""Run the standard JP movement checks across three controller approaches.

Start each intervention at one sample from 3602 to the target plus one,
inclusive. Score only the target sample. Watch for paired pushes and launches
through twelve further centered polls, even if the target was missed.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_search import search
from controller_starts import STARTS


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


def scan(movie, name, query, edges):
    c_up, target, goal = ROUTES[name]
    prefix = STARTS[query["start"]]
    assert prefix["kind"] == "controller" and query["tail"] == "center"
    first = prefix["sample"]
    index = target-first
    by_history = {True: [], False: []}
    for samples in batches(c_up, target, edges):
        job = dict(query, **goal, history="both", after=index, through=index, ticks=index+12,
                   windows=",".join(str(n-first) for n in samples))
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
    studies = json.loads((HERE.parents[1]/"docs/controller-studies.json").read_text(encoding="utf8"))
    for key in [args.route] if args.route else ROUTES:
        scan(args.movie, key, studies[key]["query"], args.edges)
