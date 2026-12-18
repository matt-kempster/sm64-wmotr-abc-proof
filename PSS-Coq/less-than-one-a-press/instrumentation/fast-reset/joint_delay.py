"""JP neutral landing followed by delayed C-up, via the west side.

Run with the same local opening as alternate_landing.py. No assignment
inside PSS. The ordinary warp follows the prepared castle approach.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, CENTER, MOVE, UP, tick
from controller_transitions import alternatives, WIDTH, MOTION
from movement1512 import advance
from alternate_landing import report

AIMS = [(126,-70), (-128,71), (0,-127), (0,127), (127,0), (-127,0), (60,-127),
        (-90,-127), (-28,-117)] + [(x,y) for x in range(-127,128,20) for y in (-127,0,127)]
STICKS = {4: range(-70,-19), 5: range(-45,-7), 6: range(-35,-3),
          7: range(-29,1), 8: range(-23,1)}
TRACES = [
    ("clear", (-67, -127), 4, -70, 3678, 1189),
    ("fast", (-27, 127), 7, -14, 3679, 1189),
    ("fast", (-127, 0), 6, -13, 3680, 1190),
]


def schedule(lead, aim, delay, x):
    fast = _driver()["S"]["paths"]()["fast44"]
    if lead == "clear":
        first = fast[:1] + [(0, 0, 127)]*3 + [(0, -90, -127)]*12 + [(0, 30, -127)]*2
    else:
        first = fast[:18]
    return dict(enumerate(first + [(0, *aim)] + [(0,7,0)]*3 +
                          [(0,x,-127)]*delay + [(UP,x,-127), MOVE], 3585))


def sweep(g, s, base, lead):
    """Use a motion key to choose representatives. Camera and other
    state can differ, so a rejection is only for the replays followed."""
    def r(k):
        return g.read("gMarioState."+k)
    g.load_state(base)
    pads = schedule(lead, AIMS[0], 4, 0)
    for n in range(3585,3603):
        tick(g,pads[n],True)
    start = g.save_state()
    seen, routes = set(), Counter()
    contacts, best = Counter(), {}
    for aim in AIMS:
        g.load_state(start)
        tick(g,(0,*aim),True)
        for _ in range(3):
            tick(g,(0,7,0),True)
        before = g.save_state()
        for delay, sticks in STICKS.items():
            for x in sticks:
                g.load_state(before)
                for _ in range(delay):
                    tick(g,(0,x,-127),True)
                tick(g,(UP,x,-127),True)
                tick(g,MOVE,True)
                for _ in range(7):
                    tick(g,CENTER,True)
                key = (*r("pos"),r("forwardVel"),r("faceAngle[1]"))
                if key in seen or key[0] > -6250 or key[3] > -300:
                    continue
                seen.add(key)
                turns = []
                touched = set()
                pos = False
                for n in range(3616+delay,3684+delay):
                    tick(g,CENTER,True)
                    v = r("forwardVel")
                    if abs(v)<287:
                        break
                    wall = s.get(r("wall"))
                    if (v>0) != pos:
                        pos = v>0
                        turns.append(wall)
                    if wall in (1189,1190):
                        touched.add(wall)
                        if wall not in best or abs(v)>abs(best[wall][0]):
                            best[wall] = v, aim, delay, x, n, r("faceAngle[1]")
                contacts.update(touched)
                routes[tuple(turns)] += 1
    print(lead, "initial",len(AIMS)*sum(map(len,STICKS.values())),
          "retained",len(seen),"last wall",contacts,"best",best,"turns",routes,flush=True)


def trace(g, s, base, held, case):
    lead, aim, delay, x, n, target = case
    print("trace",held,case)
    path = schedule(lead,aim,delay,x)
    g.load_state(base)
    rows = {}
    states = {}
    count = Counter()
    for t in range(3585,n+8):
        if t in (3607+delay,n-1,n,n+1):
            states[t] = g.save_state()
        p = rows[t] = advance(g,s,path.get(t,CENTER),held)
        assert not {"pair","box","child","pickup"}.intersection(p["events"])
        if 3604 <= t <= 3606:
            assert p["neutral"] and p["speed"] == rows[3603]["speed"]
        if t in (3603,3606,3607+delay,n,n+1) or t>3633 and p["speed"]*rows[t-1]["speed"]<0:
            report(t,p)
    assert rows[n]["wall"] == target
    if target == 1189:
        assert rows[n]["yaw"] == rows[n-1]["yaw"] == -24158
        assert rows[n]["speed"] < 0
    else:
        assert rows[n]["yaw"] == 20476 and rows[n]["speed"] < -308
        a,b = rows[n+2],rows[n+3]
        assert a["x"]>993>b["x"] and not (a["pushes"] or b["pushes"])
        z = a["z"]+(993-a["x"])*(b["z"]-a["z"])/(b["x"]-a["x"])
        print("X=993",z,b["speed"])
    for start,state in states.items():
        changed = 0
        for family,label,seq in alternatives(path.get(start,CENTER)):
            g.load_state(state)
            motion = False
            for k in range(7):
                t = start+k
                pad = seq[k] if k<len(seq) else path.get(t,CENTER)
                p = advance(g,s,pad,held)
                motion |= any(p[m]!=rows[t][m] for m in MOTION)
                count.update(tag for tag in p["events"] if tag in ("pair","box","child","pickup"))
            changed += motion
        print("start",start,"changed in 7",changed,"of",WIDTH)
    print("events",count)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args = ap.parse_args()
    for held in (True,False):
        g,s = _driver()["S"]["start"](args.movie,held)
        base = g.save_state()
        for case in TRACES:
            trace(g,s,base,held,case)
        if args.sweep and held:
            for lead in ("clear","fast"):
                sweep(g,s,base,lead)


if __name__ == "__main__":
    main()
