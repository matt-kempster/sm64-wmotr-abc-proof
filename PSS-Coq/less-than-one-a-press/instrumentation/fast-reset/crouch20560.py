"""JP controller-only crouch slide, immediate B and the -2158 heading.

Use inherited A and A up separately, starting at the ordinary window warp
after the prepared castle approach. No motion or camera state is supplied.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import _driver, tick, B, Z, UP, CENTER
from controller_observe import observe
from controller_transitions import alternatives, WIDTH
from kick770 import controls, walk
from movement1512 import advance

KICK = 0x018008AC
EVENTS = {"pair", "box", "child", "pickup"}


def routes():
    """Pads from 3585 through the crouch slide, omitting the A bit."""
    fast = _driver()["S"]["paths"]()["fast44"]
    turn = fast[:39]
    turn[3621-3585] = (1, *turn[3621-3585][1:])
    turn += [(2,-61,-92), (0,-63,-90), (0,-34,-104), (0,-14,-120), (Z|UP,-100,-3)]
    west = controls(48,fast)[:22] + walk(True) + [(Z|UP,-97,-126)]
    old = runpy.run_path(str(HERE / "east-brake.py"))
    east = fast[:25] + [(0,x,y) for x,y in old["R"]["EAST"][:20]+list(old["TURN"])]
    east.append((Z|UP,21,-120))
    return {"turn":turn, "west":west, "east":east}


def sweep(g,s,cp):
    """Fresh B on the final braking poll of the inherited-A turn line."""
    wall,actions = Counter(),Counter()
    peak = 0
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(cp)
        tick(g,(B,x,y),True)
        actions[hex(g.read("gMarioState.action"))] += 1
        wall[s.get(g.read("gMarioState.wall"))] += 1
        peak = max(peak,hypot(g.read("gMarioState.vel[0]"),g.read("gMarioState.vel[2]")))
    print("3655 B",actions,wall,"peak horizontal velocity",peak,flush=True)
    assert actions=={"0x840452":65536} and wall=={1139:65536} and peak < 90.001


def compare(g,s,saves,path,held,windows):
    counts = Counter()
    for start in windows:
        for family,label,seq in alternatives(path.get(start,CENTER)):
            g.load_state(saves[start])
            events = set()
            for t in range(start,3701):
                pad = seq[t-start] if t-start<len(seq) else path.get(t,CENTER)
                p = advance(g,s,pad,held)
                if p is None:
                    break
                events.update(EVENTS.intersection(p["events"]))
                if 1201 in p["pushes"]:
                    if "touch1201" not in events:
                        print("1201",held,start,family,label,t,p["action"],p["yaw"],p["speed"])
                    events.add("touch1201")
                    if p["yaw"]==20560:
                        events.add("goal")
                if t>=3655 and abs(p["speed"])>=306 and hypot(p["vx"],p["vz"])>=306:
                    events.add("fast")
            if events.intersection(EVENTS|{"goal"}):
                print("inspect",held,start,family,label,sorted(events),flush=True)
            counts.update(events)
            counts["tests"] += 1
    assert counts["tests"]==len(windows)*WIDTH
    return sorted(counts.items())


def run(g,s,root,key,route,held,attack,full):
    g.load_state(root)
    n = 3584 + len(route)
    path = dict(enumerate(route,3585))
    if attack:
        path[n+1] = (B,0,0)
    windows = [n-2,n-1,n,n+1,n+2,n+3,3654,3655]
    saves = {}
    print(key, "held" if held else "up", "B" if attack else "center", flush=True)
    samples = {}
    for t in range(3585,3701):
        if t in windows:
            saves[t] = g.save_state()
        p = advance(g,s,path.get(t,CENTER),held)
        if p is None:
            break
        samples[t] = p
        assert EVENTS.isdisjoint(p["events"])
        if n-1<=t<=n+4 or (key=="turn" and not attack and t in (3648,3654,3655)):
            prev = samples[t-1]
            print(t,p["action"],p["speed"],p["yaw"],p["floor"],p["wall"],
                  "travel",hypot(p["x"]-prev["x"],p["z"]-prev["z"]),
                  "stored",hypot(g.read("gMarioState.slideVelX"),g.read("gMarioState.slideVelZ")),
                  "first",p["first"],"request",p["request"])
        if t==n+1:
            kick = any(e["type"]=="FLT_EXECUTE_ACTION" and e["action"]==KICK
                       for e in g.frame_log())
            assert kick == (attack and held)
    assert samples[n]["action"]=="crouch slide" and samples[n]["speed"] < -340
    q = samples[n+1]
    assert q["yaw"]==samples[n]["yaw"] and q["speed"] < -330
    if attack:
        assert q["action"]==("move punching" if not held else
                            "jump kick" if key=="west" else "freefall land")
        assert abs(samples[n+4]["speed"])<100
    else:
        assert q["action"]=="braking"
    if key=="turn":
        assert (n,samples[n-1]["yaw"],samples[n]["yaw"])==(3628,-1646,-2158)
        if not attack:
            assert all(samples[t]["yaw"]==-2158 for t in range(n,3656))
            assert samples[3654]["speed"]==-320.5745544433594
            assert (samples[3655]["action"],samples[3655]["wall"],samples[3655]["speed"])==(
                "braking stop",1139,0)
            if full and held:
                sweep(g,s,saves[3655])
    print(key,held,attack,compare(g,s,saves,path,held,windows),flush=True)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--sweep",action="store_true")
    parser.add_argument("--case",choices=("turn","east","west"))
    args = parser.parse_args()
    for held in (True,False):
        g,s = _driver()["S"]["start"](args.movie,held)
        root = g.save_state()
        for key,route in routes().items():
            if not args.case or key==args.case:
                for attack in (False,True):
                    run(g,s,root,key,route,held,attack,args.sweep)
