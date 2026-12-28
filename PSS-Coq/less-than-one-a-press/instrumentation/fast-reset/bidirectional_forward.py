"""Controller-only JP forward catalogue for matching against PSS finish windows.

Run from the workspace root with the Wafel interpreter and Kieran's opening.
The castle setup precedes PSS. Every in-course branch uses controller pads.
nim identified T11. Rory Coughlan supplied the separate corner study.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from hashlib import sha256
import json
import struct
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
DOCS = HERE.parents[1] / "docs"
OUT = Path("build/pss-tyler/bidirectional/forward.json")
sys.path.insert(0, str(HERE))
sys.path.append(str(DOCS))
from controller_starts import B, Z, UP, CENTER, MOVE, _driver, _suffix
from controller_observe import observe
from controller_transitions import alternatives, MOTION
from movement1512 import advance

FIRST = {"982": 3585, "1220": 462}
TURN = runpy.run_path(str(DOCS / "yaw-costs.py"))["turn"]
with (DOCS / "wall-ranges.csv").open(newline="") as f:
    WALLS = {int(r["wall"]): int(r["normal"]) for r in csv.DictReader(f)}
assert len(WALLS) == 606


@lru_cache(maxsize=2)
def _checkpoint(movie, held, source):
    if source == "982":
        g, s = _driver()["S"]["start"](movie, held)
    elif source == "1220":
        from rory_arch import enter
        g, s = enter(movie, held)
    else:
        raise ValueError(source)
    return g, s, g.save_state()


def opening(movie, held, source):
    """Return a shared game reset to the completed 3584 or 461 checkpoint."""
    g, s, root = _checkpoint(Path(movie), held, source)
    g.load_state(root)
    return g, s


def _step(g, s, held, n, pad, prev, detailed=False):
    if len(pad) != 3 or not (0 <= pad[0] < 32768 and all(-128 <= k < 128 for k in pad[1:])):
        raise ValueError((n, pad))
    p = advance(g, s, pad, held)
    if p is None:
        return None
    assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
    assert bool(g.read("gMarioState.controller.buttonDown") & 0x8000) == held
    wall = p["wall"]
    matched = (wall in WALLS and wall in p["pushes"]
               and prev["action"] == p["action"] == "decelerating"
               and p["speed"] * prev["speed"] < 0
               and TURN(prev["yaw"], WALLS[wall]) == p["yaw"])
    p.update(sample=n, turn=wall if matched else None, pad=list(pad))
    if detailed:
        from slide_trace import detail
        p['slide'] = detail(g,s,prev,p)
    return p


def run_suffix(g, s, held, start, pads, detailed=False, before=None):
    """Yield post-poll states. start is inclusive. A is supplied by held only."""
    prev = before if before is not None else observe(g, s)
    for n, pad in enumerate(pads, start):
        p = _step(g, s, held, n, pad, prev, detailed)
        if p is None:
            break
        yield p
        prev = p


def restore(movie, route, sample):
    """Replay the entire controller prefix up to and including sample."""
    source, held = route["source"], route["held"]
    first, pads = route["history"]["first"], route["history"]["pads"]
    if first != FIRST[source] or not first-1 <= sample < first+len(pads):
        raise ValueError((route["id"], sample))
    g, s = opening(movie, held, source)
    last = None
    for last in run_suffix(g, s, held, first, pads[:sample-first+1], route.get('detailed',False)):
        pass
    if sample >= first:
        assert last and last["sample"] == sample, "replay left PSS before requested checkpoint"
        expected = next((r for r in route["rows"] if r["sample"] == sample), None)
        if expected is not None:
            assert last == expected, (route["id"], sample, last, expected)
    return g, s


def lower():
    """Name, sample-to-pad map, last sample and starts for the transition menu."""
    from front1191 import routes
    from controller_search import settings, parent_pads
    for name, pads in routes().items():
        windows = (3673, 3674, 3675) if name == "direct" else ()
        yield ("direct-14485" if name == "direct" else name,
               dict(enumerate(pads, 3585)), 3740, windows)
    studies = json.loads((DOCS / "controller-studies.json").read_text(encoding="utf8"))
    q = settings(studies["exit-20945"]["query"])
    assert q["start"] == "charge-982" and q["size"] == 1
    # Its first three polls are the unmodified 3582..3584 opening.
    pads = parent_pads(q, 1, 3581, lambda n: None)
    assert pads[:3] == [None]*3 and None not in pads[3:]
    yield "exit-20945", dict(enumerate(pads[3:], 3585)), 3740, (3678, 3679, 3680)
    turn_pads = runpy.run_path(str(HERE / "turn-drop1191.py"))["PADS"]
    lines = {}
    for (_, key, _, drop), data in turn_pads.items():
        it = iter(map(int, data.split()))
        lines[key] = dict(enumerate(zip(it, it, it), 3585))
        yield f"drop-{key}", lines[key], drop+12, ()
    for x, y in [(-42, -128), (-70, -125), (-71, -127), (-65, -128)]:
        pads = {n:p for n,p in lines[103553].items() if n < 3626}
        pads.update({3626: (UP,x,y), 3627: MOVE})
        windows = {42:(3689,3690,3691,3692,3693), 70:(3705,3716)}.get(-x, ())
        yield f"stick-{abs(x)}", pads, 3740, windows
    pads = {n:p for n,p in lines[1456].items() if n < 3628}
    pads.update({3628:(Z|UP,120,0), 3629:MOVE, 3630:(B,-120,0), 3644:(0,120,0)})
    yield "corner-1787", pads, 3670, (3644,)
    lib = runpy.run_path(str(HERE / "land-drop1191.py"))
    pads = lib["schedule"]((0,10,3631,3715))
    pads.update({3716:(0,11,72), 3717:(0,-10,108), 3718:(0,-22,121),
                 3745:(0,-57,127), 3746:(0,-57,127)})
    yield "lip-984", pads, 3754, (3745,)
    for name in ("fast-5057","kick-punch","neutral-3626","delayed-slide","braking-b","lip-landing"):
        yield name, dict(enumerate(_suffix(name),3585)), 3740 if name == "fast-5057" else 3660, ()


def upper():
    from rory_arch import archpad, RELEASE
    pads = {n: archpad(n) for n in range(462, 2104)}
    yield "arch-brake", pads, 2140, (2103,)
    yield "arch-slide", {**pads, 2103:RELEASE}, 2140, (2104,)


def check(name, held, trace):
    if name == "direct-14485":
        p = trace[3674]
        assert (p["floor"], p["yaw"], p["speed"]) == (1509, 8508, 316.58746337890625)
    if name == "exit-20945":
        p = trace[3679]
        assert (p["floor"], p["yaw"]) == (1512, -4196)
    if name == "stick-42":
        assert [trace[n]["turn"] for n in (3690,3693,3696)] == [1190,1042,1189]
        p = trace[3692]
        assert (p["floor"], p["yaw"], p["speed"]) == (1509, -6647, 295.17120361328125)
    if name == "stick-70":
        assert trace[3716]["floor"] == 1509 and trace[3716]["vx"] < 0
    if name == "corner-1787":
        assert trace[3630]["action"] == ("jump kick" if held else "move punching")
        if held:
            assert trace[3640]["floor"] == 1787 and trace[3644]["yaw"] == -2305
    if name == "lip-984":
        assert trace[3744]["floor"] == 984 and trace[3746]["action"] == "butt slide air"
    if name.startswith("arch-"):
        assert trace[2102]["speed"] == 272.800262451171875
        assert trace[2103]["action"] == ("freefall" if name == "arch-brake" else "butt slide air")


def probe(g, s, held, n, state, trace, detailed=False):
    counts = Counter()
    branches = []
    before = trace[n-1]
    for family, direction, pads in alternatives(trace[n]["pad"]):
        g.load_state(state)
        rows = list(run_suffix(g, s, held, n, pads, detailed, before))
        counts["tested"] += 1
        end = rows[-1] if rows else before
        delta = {f"d{k}":end[k]-before[k] for k in ("x","y","z","speed")}
        delta["dyaw"] = (end["yaw"]-before["yaw"]+32768)%65536-32768
        delta["loss"] = abs(before["speed"])-abs(end["speed"])
        branches.append(dict(family=family, direction=direction, pads=pads, rows=rows,
                             exited=len(rows)<len(pads), delta=delta))
        if len(rows) < len(pads):
            counts["exit"] += 1
        for label, fields in (("motion", MOTION), ("action", ("action",)),
                              ("yaw", ("yaw",)), ("flags", ("first", "request", "neutral"))):
            if any(p[k] != trace[p["sample"]][k] for p in rows for k in fields):
                counts[label] += 1
        for event in ("pair","box","child","pickup"):
            if any(event in p["events"] for p in rows):
                counts[event] += 1
    assert counts["tested"] == 30
    return {"sample":n, **counts, "branches":branches}


def encoded(pads, held):
    """Pack controller samples in game order with the held bit reinstated."""
    return b"".join(struct.pack(">Hbb", b | (0x8000 if held else 0), x, y) for b,x,y in pads)


def prefix(movie, held, source):
    east = _driver()["E"]
    # east-charge verifies the 482 supplied opening samples, then reads the
    # controller files in the repo. Reconstruct the actual A-specific polls.
    pads = east["pads"](movie)[:FIRST[source]-1]
    first = 34 if held else 35
    buttons = []
    for n,(b,x,y) in east["inputs"](pads, held):
        assert n == first + len(buttons) and bool(b & 0x8000) == held
        buttons.append([b & ~0x8000, x, y])
    assert first+len(buttons) == FIRST[source]
    return dict(source=source, held=held, first=first, pads=buttons,
                entry="normal-entry/replay.py:enter_slide",
                movieFirst482SHA256=east["PREFIX"])


def export(movie, detailed=False):
    routes, openings = [], {}
    for held in (True, False):
        for source, generator in (("982",lower), ("1220",upper)):
            opening_id = source + ("-held" if held else "-up")
            openings[opening_id] = prefix(movie, held, source)
            shared = encoded(openings[opening_id]["pads"], held)
            for name, schedule, end, windows in generator():
                g, s = opening(movie, held, source)
                first = FIRST[source]
                pads = [schedule.get(n, CENTER) for n in range(first, end+1)]
                trace, states = {}, {}
                prev = observe(g, s)
                for n, pad in enumerate(pads, first):
                    if n in windows:
                        states[n] = g.save_state()
                    p = _step(g,s,held,n,pad,prev,detailed)
                    if p is None:
                        break
                    trace[n] = prev = p
                check(name, held, trace)
                transitions = [probe(g,s,held,n,states[n],trace,detailed) for n in windows]
                key = name + ("-held" if held else "-up")
                rows = [p for n,p in trace.items() if source == "982" or n >= 2098]
                consumed = pads[:len(trace)]
                routes.append(dict(id=key, source=source, held=held, controller=True, detailed=detailed,
                                   opening=opening_id, padSHA256=sha256(shared+encoded(consumed, held)).hexdigest(),
                                   history=dict(first=first, pads=consumed),
                                   rows=rows, transitions=transitions, exited=len(trace)<len(pads)))
    return {"schema":1, "openings":openings, "routes":routes}


def validate(movie, data):
    """Reconstruct from the exported raw samples and compare every logged row."""
    routes = data["routes"]
    assert len(routes) == len({r["id"] for r in routes})
    east = _driver()["E"]
    for key, start in data["openings"].items():
        held = start["held"]
        assert start == prefix(movie, held, start["source"])
        g = east["STAGE"]["enter_slide"](held)
        for b,x,y in start["pads"]:
            east["advance"](g, held, (b | (east["A"] if held else 0), x, y))
        s = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
             for i in range(1126)}
        root = g.save_state()
        for route in routes:
            if route["opening"] != key:
                continue
            assert route["held"] == held and route["source"] == start["source"]
            first, pads = route["history"]["first"], route["history"]["pads"]
            assert start["first"]+len(start["pads"]) == first
            assert route["padSHA256"] == sha256(encoded(start["pads"]+pads, held)).hexdigest()
            g.load_state(root)
            polls = {entry["sample"]:entry for entry in route["transitions"]}
            entered = {}
            rows = []
            for n,pad in enumerate(pads,first):
                if n in polls:
                    entered[n] = g.save_state()
                row = _step(g,s,held,n,pad,rows[-1] if rows else observe(g,s),route.get('detailed',False))
                assert row, (route["id"],n)
                rows.append(row)
            assert rows[route["rows"][0]["sample"]-first:] == route["rows"], route["id"]
            for n,entry in polls.items():
                for branch in entry["branches"]:
                    g.load_state(entered[n])
                    check_rows = list(run_suffix(g,s,held,n,branch["pads"],
                                                 route.get("detailed",False),rows[n-1-first]))
                    assert check_rows == branch["rows"], (route["id"],n,branch["family"])


def extend(movie, data):
    """Sweep 3626 from row 103553. Keep one pad per observed first result."""
    from controller_starts import tick
    assert data["schema"] == 1 and len(data["routes"]) == 56
    extras = []
    for held in (True, False):
        suffix = "-held" if held else "-up"
        root = next(p for p in data["routes"] if p["id"] == "drop-103553"+suffix)
        shared = data["openings"][root["opening"]]
        assert shared == prefix(movie, held, "982")
        first = root["history"]["first"]
        before = root["history"]["pads"][:3626-first]
        opening_bytes = encoded(shared["pads"],held)
        g, s = restore(movie, root, 3625)
        snap = g.save_state()
        reps = {}
        fields = ("action","faceAngle[1]","forwardVel","pos[0]","pos[1]","pos[2]")
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(snap)
                tick(g, (UP,x,y), held)
                observed = tuple(g.read("gMarioState."+field) for field in fields)
                reps.setdefault(observed, (x,y))
        assert len(reps) == 448
        print("First results", suffix, len(reps), flush=True)
        stats = Counter()
        for x,y in sorted(reps.values()):
            g.load_state(snap)
            trial = [(UP,x,y), MOVE] + [CENTER]*(3720-3627)
            rows = []
            reason = "through-3720"
            for p in run_suffix(g,s,held,3626,trial):
                rows.append(p)
                if abs(p["speed"]) < 250:
                    reason = "below-250"
                    break
            assert rows
            if len(rows) < len(trial) and reason == "through-3720":
                reason = "area-exit"
            stats[reason] += 1
            stats["west1509"] += int(any(p["floor"] == 1509 and p["vx"] < 0
                                          and abs(p["speed"]) >= 250 for p in rows))
            pads = before + trial[:len(rows)]
            route = dict(id=f"sweep-{x+128:03}-{y+128:03}"+suffix, source="982", held=held,
                         controller=True, opening=root["opening"], sweepStick=[x,y],
                         padSHA256=sha256(opening_bytes+encoded(pads,held)).hexdigest(),
                         history=dict(first=first, pads=pads), rows=rows, transitions=[],
                         exited=reason=="area-exit", stop=reason)
            extras.append(route)
        print("Sweep", suffix, stats, flush=True)
    data["routes"].extend(extras)
    assert len({p["id"] for p in data["routes"]}) == 952
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--verify-only", action="store_true",
                        help="replay the existing JSON and compare all logged rows without writing")
    parser.add_argument("--sweep",action="store_true",
                        help="extend the default catalogue with 448 last-walk representatives per A history")
    args = parser.parse_args()
    out = args.out or (OUT.with_name("extended.json") if args.sweep else OUT)
    if args.verify_only:
        validate(args.movie, json.loads(out.read_text(encoding="utf8")))
        print("Verified",out)
        return
    if args.sweep and out.resolve() == OUT.resolve():
        parser.error("--sweep needs an output distinct from forward.json")
    if args.sweep and OUT.is_file():
        data = json.loads(OUT.read_text(encoding="utf8"))
        if "openings" not in data or any("branches" not in t for r in data["routes"]
                                          for t in r["transitions"]):
            parser.error("Regenerate forward.json first to include controller histories and branches")
    else:
        data = export(args.movie)
        validate(args.movie, json.loads(json.dumps(data,allow_nan=False)))
    if args.sweep:
        data = extend(args.movie, data)
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(data,separators=(",",":"),allow_nan=False), encoding="utf8")
    print("Saved", out, len(data["routes"]), "routes.")


if __name__ == "__main__":
    main()
