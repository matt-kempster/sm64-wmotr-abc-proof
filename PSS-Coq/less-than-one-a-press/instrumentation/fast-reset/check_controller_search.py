"""Run with the local JP Wafel Python -B and an optional opening movie.

Add --demos to replay all presets and compare the existing calculator JSON
without writing it. The standard check needs only the movie and JP setup.
"""
import argparse
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[4] / "build/pss-tyler"
sys.path.insert(0, str(HERE))
from controller_cases import cases
from controller_search import evaluate, parse_program, search, settings, state
from controller_starts import STARTS, begin, tick
from controller_transitions import MAX_WINDOWS, WIDTH


def grammar():
    blocks, count = parse_program("1:2 -,b+cu -10:10:10 0,0 # turn\n1 base", 3)
    assert count == 12 and blocks[0] == ((1, 2), (0, 0x4008), (-10, 0, 10), (0,))
    for bad in (dict(program="1 A 0 0"), dict(program="1 B+A 0 0"),
                dict(program="1 - 128 0"), dict(program="5 base"),
                dict(release=5), dict(history="up", release=1),
                dict(travel=-1), dict(travel=65537),
                dict(through=5), dict(after=3, through=2), dict(windows="0"),
                dict(windows="1:9", ticks=9), dict(windows="5"), dict(windows=False)):
        try:
            settings(dict(start="rear-aim", **bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    for name, preset in cases().items():
        q = settings(preset["query"])
        assert q["start"] == name and q["history"] == "both"
        assert (preset["kind"] == "prepared") == (name == "prepared-t11")


def run(movie, query):
    updates = list(search(movie, query))
    result = updates.pop()
    assert result["type"] == "result" and updates[0]["done"] == 0
    assert all(p["type"] == "progress" for p in updates)
    assert result["query"] == query and result["prefix"] == STARTS[query["start"]]
    for branch in result["runs"]:
        assert branch["tested"] == result["perHistory"]
        alt = branch["transitions"]
        assert alt["tested"] == len(alt["samples"]) * WIDTH
        assert len(alt["samples"]) <= MAX_WINDOWS
        for k in ("tested", "hits", "motion", "atTarget", "actions", "flags", "shortened", "ended"):
            assert alt[k] == sum(s[k] for s in alt["samples"])
            assert alt[k] == sum(s[k] for s in alt["families"].values())
        for row in branch["rows"] + alt["rows"]:
            for p in row["trace"]:
                assert p["held"] == (branch["held"] and (not query.get("release") or p["index"] < query["release"]))
                assert not p["pad"][0] & 0x8000
            blocks, count = parse_program(row["program"], query["ticks"])
            assert count == 1
            pads = [(b[0], x[0], y[0]) for d, b, x, y in blocks for _ in range(d[0])]
            assert pads == [tuple(r["pad"]) for r in row["trace"]]
    return result


def restore(movie):
    # Release inherited A on poll two. Every second stick follows both first
    # sticks. Compare every field against direct playback from the root.
    key = "delayed-slide"
    result = run(movie, dict(start=key, ticks=3, release=2, event="unlock",
                             program="1 - -120,120 0\n1 - -120,120 0\n1 base"))
    branch, = result["runs"]
    assert branch["tested"] == branch["hits"] == len(branch["rows"]) == 4
    assert branch["updates"] == 10  # 2 first polls + 4 second polls + 4 tails
    g, surfaces, base = begin(movie, True, key)
    first = STARTS[key]["sample"]
    initial = state(g, surfaces, None, 0, first, held=True)
    assert initial == branch["initial"]
    root = g.save_state()
    by_number = {row["number"]: row for row in branch["rows"]}
    for num, (x, y) in enumerate(itertools.product((-120, 120), repeat=2), 1):
        g.load_state(root)
        before = initial
        row = by_number[num]
        assert row["match"] == 2
        for i, pad in enumerate(((0, x, 0), (0, y, 0), base(first + 3)), 1):
            tick(g, pad, i == 1)
            before = state(g, surfaces, before, i, first + i, pad, i == 1)
            assert before == row["trace"][i - 1], (num, i)
            assert bool(before["input"] & 0x80) == (i == 1)
        assert {"clear", "unlock"} <= set(row["trace"][1]["events"])


def transitions(movie):
    # A deliberately unsuccessful schedule must still find the kick.
    key = "kick-punch"
    q = dict(start=key, ticks=4, history="both", program="1 CU -34 -128",
             action="jump kick", through=1)
    held, up = run(movie, q)["runs"]
    assert held["hits"] == up["hits"] == 0
    h, u = (r["transitions"] for r in (held, up))
    assert h["hits"] and not u["hits"]
    assert h["observed"]["jump kick"] and u["observed"]["move punching"]
    assert h["samples"][0]["sample"] == 3626 and h["atTarget"] > 0
    assert h["families"]["Delayed C-up"]["motion"] and h["families"]["Braking with B"]["motion"]
    assert WIDTH == 30
    for trial in (h,u):
        assert trial["families"]["Dive rollout"]["tested"] == 3
        assert trial["families"]["Crouch redirect"]["tested"] == 3
    assert any(row.get("reference") for row in u["rows"])
    assert any(row.get("diagnostic") for row in u["rows"])
    # Replay a saved alternate as an ordinary program, without saved states.
    kick = next(row for row in h["rows"] if row.get("family") == "Kick or punch")
    assert kick["match"] == 1 and "landing" in kick["trace"][3]["events"]
    again, = run(movie, dict(q, history="held", program=kick["program"], windows="2,4"))["runs"]
    assert again["rows"][0]["trace"] == kick["trace"]
    late = again["transitions"]
    assert late["hits"] == late["atTarget"] == 0 and late["shortened"] > 0
    assert [s["sample"] for s in late["samples"]] == [3627, 3629]
    assert late["samples"][-1]["distinct"] < WIDTH


def comparisons(results):
    for branch in results["kick-punch"]["runs"]:
        rows = {r["number"]: r["trace"] for r in branch["rows"]}
        assert rows[1][0]["speed"] == -362.88385009765625
        assert rows[1][1]["first"] and "clear" in rows[2][1]["events"]
        if branch["held"]:
            assert rows[2][0]["act"] == 0x018008AC and "takeoff" in rows[2][0]["events"]
            assert "landing" in rows[2][3]["events"] and rows[2][3]["speed"] < -350
        else:
            assert rows[2][0]["act"] == 0x00800457 and rows[2][1]["speed"] == -347.9838562011719
            assert abs(rows[2][3]["speed"]) < 98

    # Horizontal velocity includes lateral motion. Signed bounds are separate.
    q = settings(dict(start="freefall-1136", event="unlock", min=-324.26, max=-324.25,
                      physical=324.3, action="freefall"))
    for branch in results["freefall-1136"]["runs"]:
        row = branch["rows"][0]["trace"][0]
        assert abs(row["speed"]) < 324.3 < row["horizontal"]
        assert evaluate(q, row, 0)[0] == -row["horizontal"]
        assert evaluate(dict(q, travel=1), row, 0, row) is None
        prior = dict(row, x=row["x"]-3, z=row["z"]-4)
        assert evaluate(dict(q, travel=5), row, 0, prior) is not None
        assert evaluate(dict(q, travel=5.01), row, 0, prior) is None
        assert evaluate(dict(q, rank="magnitude"), row, 0)[0] == -abs(row["speed"])
        for override in (dict(physical=325), dict(min=0), dict(event="landing")):
            assert evaluate(dict(q, **override), row, 0) is None


def routes(results):
    for branch in results["approach-1191"]["runs"]:
        row, = branch["rows"]
        assert branch["tested"] == 5 and branch["hits"] == 1 and row["match"] == 74
        trace = row["trace"]
        assert tuple(trace[0]["pad"]) == (8, -60, -128)
        turns = [(r["sample"], r["pushes"][-1]) for r in trace if "reverse" in r["events"]]
        assert turns[-5:] == [(3677, 997), (3680, 1195), (3684, 1014), (3688, 1201), (3699, 1191)]
        assert trace[-1]["speed"] == -287.83734130859375 and trace[-1]["yaw"] == -32413

    for branch in results["prepared-t11"]["runs"]:
        row, = branch["rows"]
        trace = row["trace"]
        assert row["match"] == len(trace) == 174
        assert trace[0]["pushes"] == [903, 1034] and "launch" in trace[0]["events"]
        assert trace[2]["floor"] == 1033 and "landing" in trace[2]["events"]
        events = {}
        for r in trace:
            for tag in ("box", "child", "pickup"):
                if tag in r["events"]:
                    events.setdefault(tag, r["sample"])
        assert events == (dict(box=3741, child=3750, pickup=3853) if branch["held"] else {})
        assert (trace[-1]["act"] == 0x1904) == branch["held"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", nargs="?", type=Path, default=OUT / "hsg/private-cases/exact-incoming-room.m64")
    parser.add_argument("--demos", action="store_true")
    args = parser.parse_args()
    grammar()
    restore(args.movie)
    transitions(args.movie)
    print("Movement checks, miss recovery, separate A histories and scored window passed", flush=True)
    print("Parser, nested restoration and A release passed", flush=True)
    presets = cases()
    results = {}
    required = ("kick-punch", "freefall-1136", "approach-1191", "prepared-t11")
    if args.demos:
        demos = json.loads((OUT / "controller-demos.json").read_text(encoding="utf-8"))
        assert set(demos) == set(presets)
    for name in presets if args.demos else required:
        data = results[name] = run(args.movie, presets[name]["query"])
        assert [r["held"] for r in data["runs"]] == [True, False] and not data["partial"]
        if args.demos:
            # The original demos predate the counter for unloads during a search.
            expected = dict(demos[name], seconds=0)
            for run_data in expected["runs"]:
                run_data.setdefault("ended", 0)
            actual = json.loads(json.dumps(dict(data, seconds=0), allow_nan=False))
            assert actual == expected, name
        print(name, "both histories", flush=True)
    comparisons(results)
    routes(results)
    print("JP controller search checks passed")


if __name__ == "__main__":
    main()
