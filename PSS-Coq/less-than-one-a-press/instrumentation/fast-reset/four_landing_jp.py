"""JP prepared controls at original and widened fourth landings. Run from workspace root.

Use the project Wafel Python with -B. Inputs start one poll before contact.
The separate freefall controls supply that action, they do not reach it
from the preceding butt-slide flight. Only controller inputs follow setup.
"""
from collections import Counter
import csv
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import B, Z, UP, CENTER, MOVE
from controller_transitions import alternatives
from pin_land_jp import S, OPEN, frame
from rory_landing import FREEFALL
from rory_pin import initial
from spent1541_jp import AIR

STARTS = (("slide20", AIR, 20), ("slide30", AIR, 30), ("freefall", FREEFALL, 0))
FIELDS = ("action", "floor", "x", "y", "z", "vx", "vy", "vz", "speed", "yaw",
          "slide", "request", "first", "neutral", "timer", "state", "sx", "sz")


def regions(extra=False):
    # Pair the landing and launch of the same row before checking positions.
    rows = {}
    name = "four_extra_cuboids.csv" if extra else "four_arch.csv"
    with Path(__file__).with_name(name).open(newline="") as f:
        for r in csv.DictReader(f):
            if r["reset"] == "4":
                key = tuple(int(r[k]) for k in ("floor", "bounce_update", "subsequent_moves", "landing_q"))
                rows.setdefault(key, {})[r["phase"]] = r
    assert len(rows) == (26 if extra else 9)
    if extra:
        with Path(__file__).with_name("four_returns.csv").open(newline="") as f:
            for r in csv.DictReader(f):
                key = tuple(int(r[k]) for k in ("floor", "bounce_update", "subsequent_moves", "landing_q"))
                if key in rows:
                    rows[key]["takeoff"]["backward_min"] = r["launch_speed_min"]
    return [(p["landing"], p["takeoff"]) for p in rows.values()]


def inside(p, r):
    return all(float(r[k+"_lo"]) <= p[k] <= float(r[k+"_hi"]) for k in "xyz")


def eligible(p, r):
    return (p["action"] == "butt slide air" and p["timer"] == p["state"] == 0
            and p["speed"] >= float(r["backward_min"])
            and any(int(r["yaw_lo"]) <= p["yaw"] + d <= int(r["yaw_hi"])
                    for d in (-65536, 0, 65536)))


def prepare(g, s, root, x, action, timer, flat=False, backward=False):
    y, z = (-1470., 100.) if flat else (-1360., 435.3375)
    speed, yaw = (-300., -32768) if backward else (300., 0)
    initial(g, root, s, (x, y, z, speed, yaw))
    if backward:
        g.write("gMarioState.slideYaw", 0)
    support = (1231 if x <= 2194 else 1230) if flat else 1244
    floor = next(address for address, face in s.items() if face == support)
    h = (-(int(z)*(-.0042336625047028065)+1479.9012451171875)/.9999910593032837 if flat
         else -(int(z)*(-.41665470600128174)+1455.4505615234375)/.9090648293495178)
    assert 0 < y-h < 500
    # State 1 spends the first bounce. Freefall uses the fall-from-slide animation.
    for key, value in (("action", action), ("prevAction", 0x00840452),
                       ("actionTimer", timer), ("actionState", int(action == AIR)),
                       ("actionArg", int(action == FREEFALL)), ("floor", floor),
                       ("floorHeight", h), ("peakHeight", y+684),
                       ("vel[0]", 0.), ("vel[1]", -75.), ("vel[2]", 300.),
                       ("slideVelX", 0.), ("slideVelZ", 300.)):
        g.write("gMarioState."+key, value)
    g.write("gCameraMovementFlags", 0)
    return g.save_state()


def menu():
    yield "center", [CENTER]
    for name, variant, pads in alternatives(CENTER):
        yield name+"/"+variant, pads
    for btn in (0, UP, Z, B, B|UP, Z|UP, Z|B, Z|B|UP):
        for x, y in ((0, 0), (7, 0), (8, 0), (-120, 0), (120, 0), (0, -120),
                     (0, 120), (120, 120), (120, -120), (-120, 120), (-120, -120)):
            yield f"{btn},{x},{y}", [(btn, x, y)]*4


def play(g, s, held, anchor, pads):
    g.load_state(anchor)
    trace = []
    for pad in pads:
        p = frame(g, s, pad, held)  # also checks the A history
        assert p is not None
        for key, field in (("timer", "actionTimer"), ("state", "actionState"),
                           ("sx", "slideVelX"), ("sz", "slideVelZ")):
            p[key] = g.read("gMarioState."+field)
        trace.append({k: p[k] for k in FIELDS})
    return trace


def run(g, s, held, anchor):
    for delay in range(3):
        for name, seq in menu():
            pads = ([CENTER]*delay + seq + [CENTER]*5)[:5]
            yield delay, name, play(g, s, held, anchor, pads)


def brief(p):
    return (p["action"], p["floor"], *(round(p[k], 6) for k in ("x", "y", "z", "speed")),
            p["yaw"], round(hypot(p["sx"], p["sz"]), 6), p["timer"], p["state"])


def report(x, label, trials, boxes):
    # Count schedules, including duplicates. Results below are per A history.
    hits, best, matches = 0, None, 0
    for delay, name, trace in trials:
        first = trace[0]
        if first["action"] == "ground pound":
            continue  # interrupted before touchdown
        assert first["floor"] == 1244
        targets = [b for a, b in boxes if inside(first, a)]
        assert len(targets) == 9
        reached = valid = False
        for t, p in enumerate(trace[1:], 1):
            containing = [r for r in targets if inside(p, r)]
            if containing:
                reached = True
                valid |= any(eligible(p, r) for r in containing)
                if best is None or p["speed"] > best[0]:
                    best = (p["speed"], delay, name, t, brief(p))
        hits += reached
        matches += valid
    print(x, label, len(trials), "schedules per A branch")
    for i in range(3):
        rows = [trace[i] for _, _, trace in trials]
        print(i, dict(Counter(p["action"] for p in rows)), "fastest", brief(max(rows, key=lambda p: p["speed"])))
    print("entered XYZ", hits, "best", best, "fresh fast launch with target yaw", matches)
    if label == "slide20" or (label == "freefall" and x == 2268.):
        for delay, name, trace in trials:
            if delay == 0 and name in ("center", ",".join(map(str, MOVE)), "Dive rollout/steer right"):
                print(name, [brief(p) for p in trace[:4]])
    assert matches == 0


def release_ledge(g, s, held, anchor):
    """Press Z on the first poll in ledge grab, before the ordinary stop."""
    g.load_state(anchor)
    for _ in range(3):
        p = frame(g, s, MOVE, held)
    assert p["action"] == "ledge grab" and p["floor"] == 1242 and p["speed"] > 296
    p = frame(g, s, (Z, 0, 0), held)
    print("extra ledge Z check", held, p["action"], p["speed"], p["x"], p["y"], p["z"])
    assert abs(p["speed"]) < 10


def flats(g, s, root, held, stored):
    pairs = regions(extra=True)
    for x in (2000., 2268.):
        for label, action, timer in (STARTS[0], STARTS[-1], ('backward', FREEFALL, 0)):
            key = ('flat', x, label)
            a = prepare(g, s, root, x, action, timer, flat=True, backward=label=='backward')
            attempts = list(run(g, s, held, a))
            if held:
                stored[key] = attempts
                continue
            assert stored[key] == attempts
            data = [t for _,_,t in attempts if t[0]['floor'] in (1230,1231)]
            print('flat',x,label,len(data))
            for tick in range(3):
                print(tick,Counter(p[tick]['action'] for p in data))
            for delay,name,t in attempts:
                if delay==1 and name in ("center","8,0,0","0,0,-120","0,120,0"):
                    print('flat pad',name, [brief(p) for p in t[:4]])
            launches = [p for t in data for p in t[1:]
                        if p['action']=='butt slide air' and p['timer']==0]
            entries = [(p, b) for t in data for a,b in pairs if inside(t[0],a)
                       for p in t[1:] if inside(p,b)]
            print("fresh launches", len(launches),
                  max((abs(p['speed']),brief(p)) for p in launches) if launches else None,
                  "paired XYZ hits", len(entries))
            assert not any(eligible(p,b) for p,b in entries)


def flat_edge(g, s, root, held, stored):
    # Look between the center and edge tests. Freefall is supplied.
    rows = []
    controls = (CENTER, (0,-120,0), (0,120,0), (0,0,120), (0,0,-120))
    for x in range(2220, 2269):
        a = prepare(g, s, root, float(x), FREEFALL, 0, flat=True, backward=True)
        for touch in controls:
            for turn in controls:
                trace = play(g, s, held, a, (touch, CENTER, turn, CENTER))
                rows.append((x, touch, turn, trace))
    if held:
        stored['edge'] = rows
        return
    assert stored['edge'] == rows
    launched = [r for r in rows if r[3][1]['action']=='freefall land'
                and r[3][2]['action']=='butt slide air']
    print('edge', len(rows), len(launched))
    assert len(rows) == 1225 and len(launched) == 77
    pairs = regions(extra=True)
    for _, _, _, t in launched:
        assert t[0]['floor'] in (1230,1231) and t[1]['floor'] in (1240,1244)
        assert t[2]['timer'] == t[2]['state'] == 0
        assert -512 <= t[2]['speed'] <= -250
        assert any(inside(t[0],a) for a,b in pairs)
        assert not any(inside(t[0],a) and inside(t[2],b) for a,b in pairs)
    x,touch,turn,t = min(launched, key=lambda r:r[3][2]['speed'])
    print('strongest backward launch',x,touch,turn,[brief(p) for p in t])
    assert (x,touch,turn) == (2233,(0,120,0),MOVE)
    assert t[2]['yaw']==-32513 and -293.540<t[2]['speed']<-293.539
    assert t[2]['z']==max(r[3][2]['z'] for r in launched)
    assert t[2]['y']==max(r[3][2]['y'] for r in launched)
    print('signed speed range', t[2]['speed'], max(r[3][2]['speed'] for r in launched))


def main():
    assert len(list(menu())) == 119
    boxes = regions()
    stored = {}
    for held in (True, False):
        g, s = S["start"](OPEN, held)
        root = g.save_state()
        flats(g, s, root, held, stored)
        flat_edge(g, s, root, held, stored)
        for x in (2000., 2268.):
            for label, action, timer in STARTS:
                anchor = prepare(g, s, root, x, action, timer)
                trials = list(run(g, s, held, anchor))
                if x == 2268. and action == FREEFALL:
                    release_ledge(g, s, held, anchor)
                if held:
                    stored[x, label] = trials
                else:
                    assert stored[x, label] == trials
                    report(x, label, trials, boxes)
    print("Held and released A agree on all compared fields", FIELDS)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
