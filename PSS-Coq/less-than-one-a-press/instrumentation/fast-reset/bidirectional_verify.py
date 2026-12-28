"""Replay PSS joins and diagnostics in JP using only pad changes from the window warp."""
import argparse
from collections import Counter
from functools import lru_cache
import json
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import CENTER, Z
from controller_transitions import WIDTH, alternatives

OUT = Path("build/pss-tyler/bidirectional")
FIELDS = ("sample", "x", "y", "z", "vx", "vy", "vz", "speed", "yaw", "action", "floor",
          "wall", "pushes", "request", "first")
TAGS = ("pair", "box", "child", "pickup")


@lru_cache(None)
def finish(key, tail_id=None):
    """Raw non-A pads from the next sample after reaching the requested state."""
    if key == "direct1509":
        # front1191.py, the sample-3674 direct comparison.
        tail = runpy.run_path(str(HERE.parent / "bypass-1192/positive-join.py"))["TAIL"][:]
        tail[:3] = [(0, -109, 56), (0, 8, 39), (0, -115, -23)]
        pads = [CENTER] + tail
        assert len(pads) == 174 and pads[59] == (Z, 0, 0)
    elif key in ("land1510","resetT11"):
        # Use only the controls from the demonstrated timer-reset finish.
        # The first pad is the movement off 1510. At reset it is already done.
        from relaunch_t11 import ref
        pads = [(0,9,60)]+[(0,x,y) for x,y in ref["STICKS"]]
        pads += list(ref["LOW"]["TAILS"]["delayed"])[59:174]
        assert len(pads)==175
        if key=="resetT11":
            pads=pads[1:]
    elif key == "exit1189":
        # exit1041.py, use the recorded sticks for the selected approach,
        # never the supplied speed and facing used in the assisted comparison.
        from exit1041 import PADS
        pads = [CENTER] * 4 + [(0, *xy) for xy in PADS[tail_id or 1189]] + [(Z, 0, 0)] + [CENTER] * 114
        assert len(pads) == 177 and pads[62] == (Z, 0, 0)
    else:
        pads = [CENTER] * (0 if key == "control" else 180)
    return tuple(pads + [CENTER] * 10)


def schedule(goal):
    """Pick the archived suffix by requested endpoint, independently of observed state."""
    if "pads" in goal:
        return "explicit", tuple(map(tuple, goal["pads"]))
    if goal["id"] != "exit1189":
        return goal["id"], finish(goal["id"])
    # Same departure angle, but different camera and slide yaw on each approach.
    points = {1512: (1903.539, -5795.043), 1041: (1903.533691, -5795.050781),
              1189: (1903.334961, -5795.388184)}
    tail_id = goal.get("tail")
    if tail_id is None:
        x, z = goal.get("x", 1903.335), goal.get("z", -5795.388)
        tail_id = min(points, key=lambda i: hypot(x - points[i][0], z - points[i][1]))
    if tail_id not in points:
        raise ValueError("Unknown exit1189 suffix")
    return f"exit1189-{tail_id}", finish("exit1189", tail_id)


def yaw_error(yaw, limits):
    """Unsigned distance to an inclusive interval on the signed yaw circle."""
    lo, hi = limits if isinstance(limits, (list, tuple)) else (limits, limits)
    span = hi - lo if lo <= hi else (hi - lo) % 65536
    if (yaw - lo) % 65536 <= span:
        return 0
    return min((lo - yaw) % 65536, (yaw - hi) % 65536)


def difference(p, goal):
    """Absolute errors against one requested endpoint, including signed forward speed."""
    errors = {}
    if "x" in goal or "z" in goal:
        errors["xz"] = hypot(p["x"] - goal["x"], p["z"] - goal["z"])
    for key in ("y", "speed"):
        if key in goal:
            errors[key] = abs(p[key] - goal[key])
    if "yaw" in goal:
        errors["yaw"] = yaw_error(p["yaw"], goal["yaw"])
    for key in ("action", "floor", "wall", "request", "first"):
        if key in goal:
            errors[key] = int(p[key] != goal[key])
    for k,v in goal.get("slide",{}).items():
        errors["slide."+k] = int(p.get("slide",{}).get(k)!=v)
    if not errors:
        raise ValueError("A target needs at least one measured field")
    return errors


def hit(errors, goal):
    return all(value <= goal.get(name + "_tol", 0) for name, value in errors.items())


def consecutive(events, keys):
    return all(k in events for k in keys) and all(
        events[a] < events[b] for a, b in zip(keys, keys[1:]))


def trial(g, surfaces, held, base, c, seq):
    from bidirectional_forward import run_suffix
    first, end = c["sample"] + 1, c["sample"] + c["steps"]
    goal = c["target"]
    events, turns, after, contacts = {}, [], [], []
    p, endpoint = base, base if c["steps"] == 0 else None
    for obs in run_suffix(g, surfaces, held, first, seq, detailed=True, before=base):
        if obs["sample"] != p["sample"] + 1:
            raise AssertionError("nonconsecutive JP updates")
        p = obs
        t = p["sample"]
        if t == end:
            endpoint = p
        if p["turn"] is not None:
            (turns if t <= end else after).append([t, p["turn"]])
        if t <= end and p["pushes"]:
            contacts.append([t, p["pushes"]])
        flags = p["events"]
        for key in TAGS:
            if key in flags:
                events.setdefault(key, t)
        if p["slide"]["reset"]:
            events.setdefault("reset", t)
            if p["slide"]["pair"]:
                events.setdefault("resetT11",t)
        if "pair" in flags and "air" in flags:
            events.setdefault("launch", t)
        if "launch" in events and p["floor"] == 1033 and p["action"] == "freefall land":
            events.setdefault("land1033", t)
    if "pickup" in events and not consecutive(events, ("box", "child", "pickup")):
        events["unordered_pickup"] = events.pop("pickup")
    out = dict(last=p["sample"], ended=p["sample"] < first + len(seq) - 1,
               turns=turns, pushes=contacts, after_turns=after, events=events,
               endpoint=None, errors=None, matched=False, order=False, joined=False,
               box_star=consecutive(events, ("box", "child", "pickup")),
               via_t11=consecutive(events, ("launch", "box", "child", "pickup")))
    if endpoint is not None:
        out["endpoint"] = {k: endpoint[k] for k in FIELDS}
        if "slide" in goal:
            out["endpoint"]["slide"]=endpoint.get("slide")
        out["errors"] = difference(endpoint, goal)
        out["matched"] = hit(out["errors"], goal)
        out["order"] = "walls" not in c or [w for _,w in turns] == c["walls"]
        out["joined"] = out["matched"] and out["order"]
    return out


def fork_route(route, branch):
    """Rebuild just this menu intervention, never borrow a different prefix."""
    if not branch:
        return route
    t, i = branch["sample"], branch["index"]
    group = next(p for p in route["transitions"] if p["sample"] == t)
    edge = group["branches"][i]
    if (edge["family"], edge["direction"]) != (branch["family"], branch["direction"]):
        raise ValueError("Stale intervention")
    first = route["history"]["first"]
    if t <= first or not any(p["sample"] == t-1 for p in route["rows"]):
        raise ValueError("Missing intervention prefix")
    rows = [p for p in route["rows"] if p["sample"] < t] + edge["rows"]
    pads = route["history"]["pads"][:t-first] + edge["pads"]
    return {**route, "history": dict(first=first, pads=pads), "rows": rows}


def check(movie, route, c):
    route = fork_route(route, c.get("branch"))
    from bidirectional_forward import restore
    sample, steps = c["sample"], c["steps"]
    if not isinstance(steps, int) or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    base = next(r for r in route["rows"] if r["sample"] == sample)
    g, surfaces = restore(movie, route, sample)
    checkpoint = g.save_state()
    history = route["history"]
    pads = dict(enumerate(map(tuple, history["pads"]), history["first"]))
    # Follow the logged controls through the scored sample, then the actual
    # finish even on a miss. The menu replaces up to four pads, never inserts.
    goal = c["target"]
    suffix, tail = schedule(goal)
    original = [pads.get(i, CENTER) for i in range(sample + 1, sample + steps + 1)] + list(tail)
    if not tail or any(b & 0x8000 for b, x, y in original):
        raise ValueError("Provide a nonempty trace without A bits")
    options = [("Original", "recorded", []), *alternatives(original[0])]
    assert len(options) == WIDTH + 1
    trials = []
    for family, label, replacement in options:
        replacement = replacement[:len(original)]
        seq = list(replacement) + original[len(replacement):]
        g.load_state(checkpoint)
        outcome = trial(g, surfaces, route["held"], base, c, seq)
        outcome.update(family=family, label=label, replacement=replacement)
        trials.append(outcome)
    measured = next((r for r in route["rows"] if r["sample"] == sample + steps), None)
    if measured is not None:
        expected={k: measured[k] for k in FIELDS}
        if "slide" in goal:
            if "slide" not in measured:
                raise ValueError("Regenerate the JP catalogue with timer_routes.py for slide comparisons")
            expected["slide"]=measured["slide"]
        if trials[0]["endpoint"] != expected:
            raise AssertionError(("baseline drift", c["id"], trials[0]["endpoint"], measured))
    return dict(id=c["id"], route=route["id"], held=route["held"], kind=c["kind"],
                sample=sample, end=sample+steps, target=goal, walls=c.get("walls"), suffix=suffix,
                attempts=trials, baseline_checked=measured is not None)


def counts(runs):
    total = Counter()
    for run in runs:
        total["candidates"] += 1
        total["rechecked"] += int(run["baseline_checked"])
        original = run["attempts"][0]["endpoint"]
        for a in run["attempts"]:
            total["attempts"] += 1
            for name in ("order", "matched", "joined", "box_star", "via_t11", "ended"):
                total[name] += int(a[name])
            total["changed_endpoint"] += int(a["endpoint"] != original)
            total.update(a["events"].keys())
    return dict(total)


def controls(routes):
    """Unchanged replay checkpoints with known turns and two assisted goals as near misses."""
    for suffix in ("held", "up"):
        for name, start, end, walls in [
            ("stick-42", 3690, 3694, [1042]),
            ("stick-42", 3690, 3696, [1042,1189]),
            ("corner-1787", 3643, 3645, []),
            ("lip-984", 3744, 3746, []),
            ("arch-slide", 2102, 2104, []),
        ]:
            key = f"{name}-{suffix}"
            p = next(p for p in routes[key]["rows"] if p["sample"] == end)
            goal = {k:p[k] for k in ("x", "y", "z", "speed", "yaw", "floor", "action")}
            yield dict(id=f"{key}-{end}", route=key, sample=start, steps=end-start,
                       walls=walls, kind="control", target=dict(id="control", **goal))
        yield dict(id="direct-"+suffix, route="direct-14485-"+suffix, sample=3672,
                   steps=2, walls=[], kind="near",
                   target=dict(id="direct1509", x=1221.522, z=-5667.026, xz_tol=.1,
                               speed=316.58746337890625, yaw=[-14032,-14017],
                               action="decelerating", floor=1509))
        yield dict(id="turn-"+suffix, route="exit-20945-"+suffix, sample=3679,
                   steps=5, walls=[1041,1189], kind="near",
                   target=dict(id="exit1189", x=1903.539, z=-5795.043, xz_tol=.5,
                               speed=315.6427001953125, yaw=-14322, action="decelerating"))


def smoke_checks(runs):
    assert not consecutive({"pickup":1, "box":2, "child":3}, ("box","child","pickup"))
    assert consecutive({"launch":1, "box":2, "child":3, "pickup":4},
                       ("launch","box","child","pickup"))
    assert yaw_error(-32768, [32767,-32767]) == 0
    for r in runs:
        assert r["baseline_checked"] and len(r["attempts"]) == WIDTH + 1
        origin = r["attempts"][0]
        if r["kind"] == "control":
            assert origin["joined"]
            if r["route"].startswith("lip-984"):
                assert origin["endpoint"]["action"] == "butt slide air"
                assert origin["endpoint"]["speed"] == 234.34991455078125
        if r["suffix"] == "direct1509":
            assert origin["errors"]["yaw"] == 22525
            assert origin["errors"]["speed"] == 0 and origin["errors"]["xz"] < .001
        if r["suffix"] == "exit1189-1512":
            assert not origin["order"] and not origin["matched"]


def run(movie, forward, candidates, out, smoke):
    routes = {r["id"]: r for r in json.loads(forward.read_text(encoding="utf8"))["routes"]}
    tests = list(controls(routes)) if smoke else json.loads(candidates.read_text(encoding="utf8"))["candidates"]
    if out is None:
        out = OUT / ("verify-smoke.json" if smoke else "verification.json")
    if len({c["id"] for c in tests}) != len(tests):
        raise ValueError("duplicate candidate ID")
    runs = []
    for c in tests:
        result = check(movie, routes[c["route"]], c)
        runs.append(result)
        print(c["id"], c["kind"], c["target"]["id"], "end", result["end"],
              counts([result]), flush=True)
    if smoke:
        smoke_checks(runs)
    split = {f"{kind}-{'held' if held else 'up'}":counts(
        r for r in runs if (r["kind"], r["held"]) == (kind, held))
        for kind,held in sorted({(r["kind"], r["held"]) for r in runs})}
    data = dict(schema=1, counts=counts(runs), groups=split, runs=runs)
    out.parent.mkdir(exist_ok=True, parents=True)
    out.write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n", encoding="utf8")
    print("total", data["counts"], out)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("movie", type=Path)
    args.add_argument("--forward", type=Path, default=OUT / "forward.json")
    args.add_argument("--candidates", type=Path, default=OUT / "candidates.json")
    args.add_argument("--out", type=Path)
    args.add_argument("--smoke", action="store_true", help="Use the built-in known checkpoints and near misses")
    run(**vars(args.parse_args()))
