"""Join JP air and rear-wall sticks with no new A press, after charging on 982.

The castle approach is prepared. The window warp and all in-stage movement
use the ordinary game. Samples follow the opening movie developed by Kieran.
nim identified T11. See docs/joint-landing.md for the limits of the screen.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import _driver, CENTER, MOVE, UP, tick
from controller_transitions import alternatives, WIDTH
from movement1512 import advance

OUT = Path("build/pss-tyler/joint3603")
LEAD = [(0, -15, -120)] + [(0, 0, 127)]*3 + [(0, -90, -127)]*12 + [(0, 30, -127)]*2
LAND, WALK, DECEL = 0x04000471, 0x04000440, 0x0400044a
QUIET = (0, 7, 0)


def start(movie, held):
    g, floors = _driver()["S"]["start"](movie, held)
    for pad in LEAD:
        tick(g, pad, held)
    assert g.read("gMarioState.action") == 0x0100088c
    return g, floors


def dump(movie):
    """All 3603 controls, followed by three neutral landing polls."""
    OUT.mkdir(parents=True, exist_ok=True)
    g, floors = start(movie, True)
    lookup = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))["sticks"](g)
    with (OUT / "angles").open("w") as out:
        for angle, (x,y) in sorted(lookup.items()):
            print(angle, x, y, file=out)
    cp = g.save_state()
    read = lambda key: g.read("gMarioState." + key)
    seen = set()
    with (OUT / "landings").open("w") as out:
        for x,y in product(range(-128,128), repeat=2):
            g.load_state(cp)
            tick(g, (0,x,y), True)
            assert read("action") == LAND
            v = read("forwardVel")
            for _ in range(3):
                tick(g, QUIET, True)
            assert read("action") == LAND and read("forwardVel") == v
            assert read("faceAngle[1]") == -32768
            state = (*read("pos"), v, read("area.camera.yaw"), floors[read("floor")])
            if state not in seen:
                seen.add(state)
                print(x, y, *state, file=out)
            if y == 127 and x % 32 == 0:
                out.flush()
                print(x, len(seen), flush=True)
    print("distinct projected landings", len(seen))


def pads(ax, ay, wx, wy):
    return {3603: (0, ax, ay), 3604: QUIET, 3605: QUIET, 3606: QUIET,
            3607: (UP, wx, wy), 3608: MOVE}


EVENTS = {"pair", "box", "child", "pickup"}


def replay(g, floors, cp, held, inputs, end=3740):
    """Track actual turns and T11 independently of the static calculator."""
    g.load_state(cp)
    route, turns, events = {}, [], []
    for t in range(3603, end+1):
        p = advance(g, floors, inputs.get(t, CENTER), held)
        if p is None:
            break
        route[t] = p
        if t >= 3608 and p["speed"]*route[t-1]["speed"] < 0 and p["act"] == DECEL:
            turns.append((t,p["wall"]))
        for tag in EVENTS.intersection(p["events"]):
            events.append((t,tag))
    return route, turns, events


def fields(p):
    return p["x"], p["y"], p["z"], p["speed"], p["yaw"], p["floor"]


def screen_replays(movie, filename, lead):
    unique = {}
    extra_keys = (OUT/"extra_keys").read_text().splitlines() if lead == "extra" else []
    for line in filename.read_text().splitlines():
        label, count, ax, ay, wx, wy, walk_yaw, x, t, wall, *rest = line.split()
        key = tuple(map(int, (ax,ay,wx,wy)))
        unique.setdefault(key, []).append((label, int(walk_yaw), float(x), int(t),
                                           int(wall), tuple(map(float, rest[:6]))))
    checks = Counter()
    history = {}
    for held in (True, False):
        g, floors = _driver()["S"]["start"](movie,held)
        base = g.save_state()
        for key, predictions in unique.items():
            g.load_state(base)
            air, walk_stick = key[:2], key[2:]
            if lead == "extra":
                n,k,x,y = map(int,extra_keys[air[0]-1].split())
                air, prefix = (x,y), approach(n,k)
            elif lead == "fast":
                prefix = _driver()["S"]["paths"]()["fast44"][:18]
            else:
                prefix = LEAD
            for pad in prefix:
                tick(g,pad,held)
            control = pads(*air,*walk_stick)
            if lead == "fast":
                for n in (3604,3605,3606):
                    control[n] = CENTER
            rows, turns, events = replay(g, floors, g.save_state(), held, control)
            for label, h, x, t, wall, predicted in predictions:
                walk = rows[3607]
                exact_walk = (walk["act"] == WALK and walk["yaw"] == h and
                              abs(walk["x"] - x) < .00001 and walk["z"] == 6475)
                exact = t in rows and all(abs(a-b)<.00001 for a,b in zip(fields(rows[t]), predicted))
                if wall > 0:
                    exact &= (t,wall) in turns
                checks["predictions"] += 1
                checks["walk"] += int(exact_walk)
                checks["matched"] += int(exact)
                if not exact or not exact_walk:
                    print("check", label, held, key, fields(walk), fields(rows[t]) if t in rows else None)
                if held:
                    print("score", label, key, t, fields(rows[t]) if t in rows else None,
                          [w for n,w in turns if n<=t])
            if events:
                print("events", held, key, events)
            checks.update(set(tag for t,tag in events))
            checks["replays"] += 1
            core = [(*fields(row),row["act"],row["pushes"]) for t,row in rows.items()
                    if t <= max(rec[3] for rec in predictions)]
            if held:
                history[key] = core
            else:
                checks["same"] += int(core == history[key])
    print("screen replay", checks)
    assert checks["predictions"] == checks["walk"] == checks["matched"] > 0
    assert checks["same"] * 2 == checks["replays"]
    assert not any(checks[tag] for tag in EVENTS)


def menu(movie, key, starts, end, fast=False):
    path = pads(*key)
    if fast:
        path.update({n:CENTER for n in (3604,3605,3606)})
    for held in (True, False):
        g, floors = _driver()["S"]["start"](movie,held)
        for pad in (_driver()["S"]["paths"]()["fast44"][:18] if fast else LEAD):
            tick(g,pad,held)
        stats = Counter()
        best = {}
        for t in range(3603,max(starts)+1):
            if t in starts:
                cp = g.save_state()
                for family, title, seq in alternatives(path.get(t, CENTER)):
                    g.load_state(cp)
                    tags = set()
                    for n in range(t,end+1):
                        pad = seq[n-t] if n-t < len(seq) else path.get(n,CENTER)
                        p = advance(g, floors, pad, held)
                        if p is None:
                            break
                        tags.update(EVENTS.intersection(p["events"]))
                        if 1189 in p["pushes"]:
                            tags.add("push1189")
                            if p["speed"] >= 306:
                                tags.add("positive306")
                            if p["speed"] > best.get("speed",-1000):
                                best = dict(speed=p["speed"], start=t, sample=n,
                                            choice=(family,title), state=fields(p))
                    stats.update(tags)
                    stats["trials"] += 1
                    if tags.intersection(EVENTS):
                        print("inspect", key, held, t, family, title, tags)
                g.load_state(cp)
            tick(g, path.get(t, CENTER), held)
        assert stats["trials"] == len(starts)*WIDTH
        print("menu", key, held, stats, best, flush=True)


def earlier(movie):
    """Additional entrance speeds between the two main leads."""
    from math import cos, sin, pi
    g, floors = _driver()["S"]["start"](movie, True)
    root = g.save_state()
    r = lambda k: g.read("gMarioState." + k)
    options = [(round(120*sin(i*pi/36)),round(120*cos(i*pi/36))) for i in range(72)]
    seen = set()
    with (OUT/"extra").open("w") as f, (OUT/"extra_keys").open("w") as keys:
        for n in range(5):
            for k in range(-20,-86,-2):
                g.load_state(root)
                for pad in approach(n,k):
                    tick(g,pad,True)
                if r("action") != 0x0100088c or r("forwardVel") > -365:
                    continue
                cp = g.save_state()
                for x,y in options:
                    g.load_state(cp)
                    tick(g,(0,x,y),True)
                    for _ in range(3):
                        tick(g,QUIET,True)
                    if r("action") != LAND or r("faceAngle[1]") != -32768:
                        continue
                    state = (*r("pos"),r("forwardVel"),r("area.camera.yaw"),floors[r("floor")])
                    if (state[5]!=1795 or state[1]!=-4587 or not 6400<state[2]<=6475 or
                            state[3]>-365 or state in seen):
                        continue
                    seen.add(state)
                    print(len(seen),0,*state,file=f)
                    print(n,k,x,y,file=keys)
    print("extra",len(seen))


def approach(n,k):
    return ([(0,k,-127)]*(14-n) + [(0,0,127)]*n +
            [(0,-18,-128), (0,0,-117), (0,0,-117), (0,-17,-118)])


def examples(movie):
    """Replay the short return and three adjusted approaches without a search cache."""
    for held in (True, False):
        g, floors = _driver()["S"]["start"](movie, held)
        root = g.save_state()
        for prefix, key, t, wall, v, yaw in [
            (LEAD, (-71,-128,8,-25), 3673, 1188, 305.4395446777344, -4196),
            (approach(0,-62), (-113,41,22,-85), 3690, 1189, 297.581298828125, -5792),
            (approach(0,-42), (-77,92,-11,122), 3680, 1189, -307.5370788574219, 29392),
            (approach(1,-56), (-60,104,-13,125), 3672, 1188, 311.8099670410156, -4196),
        ]:
            g.load_state(root)
            for pad in prefix:
                tick(g, pad, held)
            rows, turns, events = replay(g, floors, g.save_state(), held, pads(*key))
            assert all(rows[n]["act"] == LAND and rows[n]["speed"] == rows[3603]["speed"]
                       for n in range(3603, 3607))
            assert rows[3607]["act"] == WALK and rows[3608]["yaw"] == 0
            assert (t, wall) in turns and (rows[t]["speed"], rows[t]["yaw"]) == (v, yaw)
            assert not events
            print("held", held, key, "through", t, fields(rows[t]),
                  [w for n, w in turns if n <= t])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--dump", action="store_true", help="write landing tables for joint3603.cpp")
    parser.add_argument("--check", action="store_true", help="replay all three calculator reports")
    parser.add_argument("--menu", action="store_true", help="test movement transitions")
    args = parser.parse_args()
    movie = args.movie
    if args.dump:
        dump(movie)
        earlier(movie)
    if args.check:
        for lead, filename in (("clear", "scores"), ("fast", "scores_fast"), ("extra", "scores_extra")):
            screen_replays(movie, OUT / filename, lead)
    if args.menu:
        menu(movie, (-71,-128,8,-25),
             (3603,3604,3605,3606,3607,3608,3613,3614,3637,3638,3652,3653,3665,3666,3672,3673),
             3693)
        menu(movie, (-64,16,-20,-120),
             (3603,3604,3605,3606,3607,3608,3613,3614,3636,3637,3651,3652,3660,3661,3684,3685,3688,3689,3690),
             3710, fast=True)
    if not (args.dump or args.check or args.menu):
        examples(movie)
