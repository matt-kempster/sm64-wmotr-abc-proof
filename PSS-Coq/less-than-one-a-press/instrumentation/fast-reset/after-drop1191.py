"""JP, from Kieran's opening. Controller continuations at the +19402 drop beside 1191."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from launch1184 import B, Z, CENTER, UP, MOVE, _driver, advance, alternatives, paths


def cases(banks):
    # The 103553 input row is already transcribed in launch1184.
    yield 103553, 3699, next(row[1] for row in paths() if row[0] == "via1201")
    if banks:
        from west1509 import pads
        from sweep1184 import OUT
        for i in (100025, 100462, 101775, 101973):
            yield i, 3699, pads(i, 14339)
        src = (OUT / "paths").read_text().splitlines()
        for i,x,y,d in ((988,-105,-121,3699), (155,-88,-116,3700)):
            line = iter(map(int,src[i-1].split()))
            schedule = list(zip(line,line,line)) + [(UP,x,y),MOVE]
            yield i, d, dict(enumerate(schedule,3585))


def sticks(g,s,start,held):
    bounds = {}
    kinds = Counter()
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(start)
            v = advance(g,s,(0,x,y),held)
            kinds[(v["action"],v["yaw"],v["floor"],tuple(v["pushes"]))] += 1
            for k in ("x","z","speed","vx","vz"):
                r = (v[k],x,y)
                lo,hi = bounds.get(k,(r,r))
                bounds[k] = min(lo,r),max(hi,r)
    print("first update sticks",held,kinds,bounds,flush=True)


def continuation(g,s,start,held,seq):
    g.load_state(start)
    trace = {}
    for i in range(1,121):
        v = advance(g,s,seq[i-1] if i<=len(seq) else CENTER,held)
        if v is None:
            break
        trace[i] = v
        if "air" not in v["events"]:
            break
    assert trace and len(trace)<120
    return trace


def describe(v):
    return (v["action"],v["floor"],round(v["x"],3),round(v["y"],3),round(v["z"],3),
            round(v["speed"],3),v["yaw"],v["pushes"])


def rail(g,s,held,row,d):
    # Start from the zero-speed landing. Compare fixed directions and
    # action changes on the very first post-landing slide update.
    start = g.save_state()
    counts = Counter()
    peak = (0,)
    for keys in (0,UP,Z,Z|UP,B,B|UP):
        for x,y in product((-120,0,120),repeat=2):
            g.load_state(start)
            for i in range(1,241):
                v = advance(g,s,(keys if i==1 else 0,x,y),held)
                if v is None:
                    raise AssertionError("left area before rail exit")
                peak = max(peak,(abs(v["speed"]),keys,x,y,d+16+i,v["floor"]))
                if v["floor"] not in (1176,1165,1175,1177):
                    counts[v["floor"]] += 1
                    break
                assert v["action"] == "butt slide"
            else:
                raise AssertionError("still on rail")
    print("rail",held,row,counts,peak,flush=True)


def test(movie,held,args):
    g,s = _driver()["S"]["start"](movie,held)
    base = g.save_state()
    menu = [seq for _,_,seq in alternatives(CENTER)]
    counts = Counter()
    for row,d,schedule in cases(args.banks):
        g.load_state(base)
        for t in range(3585,d+1):
            v = advance(g,s,schedule.get(t,CENTER),held)
        assert v["action"] == "freefall" and v["yaw"] == 19402
        assert v["floor"] == 1653 and v["pushes"] == [1191,1191]
        start = g.save_state()
        print(row,held,d,describe(v),flush=True)
        if args.sticks and row==103553:
            sticks(g,s,start,held)
        for seq in ([],[(B,0,0)],[(B|Z,0,0)],[(Z,0,0)],[CENTER,(Z,0,0)]):
            path = continuation(g,s,start,held,seq)
            last = path[len(path)]
            print("polls",seq,"first",describe(path[1]),"end",d+len(path),describe(last))
            if seq == [(Z,0,0)]:
                assert len(path) == 16 and last["action"] == "ground pound land"
                assert last["floor"] == (1176 if row in (103553,100462) else 1165)
                assert last["speed"] == 0
                if args.rail:
                    rail(g,s,held,row,d)
            else:
                assert "air" in last["events"]
            if not seq:
                assert path[1]["pushes"] == [974,975]
                kb = next(i for i,v in path.items() if v["action"]=="backward air kb")
                print("boundary",d+kb,describe(path[kb]),describe(path[kb+1]))
        if args.menu:
            for delay in (0,1):
                for seq in menu:
                    path = continuation(g,s,start,held,[CENTER]*delay+seq)
                    last = path[len(path)]
                    key = (last["action"],last["floor"],last["speed"]) if "air" not in last["events"] else "area exit"
                    counts[delay,key] += 1
                    assert not any(set(v["events"]) & {"pair","box","pickup","child"} for v in path.values())
    if args.menu:
        print("menu",held,len(menu),counts,flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("movie",type=Path)
    ap.add_argument("--banks",action="store_true",help="also load the six other saved controller schedules")
    ap.add_argument("--rail",action="store_true",help="check slide exits after the Z landing")
    ap.add_argument("--menu",action="store_true",help="compare the common transition inputs")
    ap.add_argument("--sticks",action="store_true",help="check every raw stick on the first air update for 103553")
    args = ap.parse_args()
    for held in (True,False):
        test(args.movie,held,args)
