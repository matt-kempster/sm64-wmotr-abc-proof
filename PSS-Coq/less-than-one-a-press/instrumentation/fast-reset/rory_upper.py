"""Control access to freefall land on 1541 and immediate airborne butt slide."""
from collections import Counter
import argparse
import csv
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import B, CENTER, Z, _driver, tick
from movement1512 import advance
from controller_transitions import alternatives
from air_landing import air_sticks

S = _driver()["S"]
E, A = S["E"], S["A"]


def crossing(n):
    if n <= 490: return 0, 40, 65
    if n <= 507: return 0, -127, 60
    if n <= 518: return (B if n == 508 else 0), 127, 10
    if n == 519: return Z, -10, -70
    if n <= 535: return 0, 58, 15
    if n == 536: return 0, 57, 0
    if n == 537: return 0, -127, 0
    if n == 538: return 0, -127, -30
    return CENTER


def summary(p):
    return (p["action"], p["floor"], p["yaw"],
            *(round(p[k], 6) for k in ("speed","x","y","z","vx","vy","vz")),p["pushes"])


def compare(g, floors, held, states, menu, label):
    outcomes = Counter()
    for state in states:
        for seq in menu:
            g.load_state(state)
            pair = False
            for i in range(4):
                p = advance(g, floors, seq[i] if i < len(seq) else CENTER, held)
                pair |= any(a == 894 and b == 1050 for a,b in zip(p["pushes"],p["pushes"][1:]))
                if i == 0: outcomes[p["action"]] += 1
            if pair: outcomes["any pair"] += 1
    print(held, label, len(menu)*len(states), outcomes, flush=True)


def run(movie, held, sweep, upper):
    g = E["STAGE"]["enter_slide"](held)
    floors = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
              for i in range(1126)}
    root = g.save_state()
    for n, (b,x,y) in E["inputs"](E["pads"](movie)[:476],held):
        tick(g,(b & ~A,x,y),held)
    assert n == 476
    cp = {}
    for n in range(477,541):
        if 536 <= n <= 539: cp[n] = g.save_state()
        p = advance(g,floors,crossing(n),held)
        if n in (508,518,519,536,537,538,539,540): print(held,n,summary(p))
        if n == 537:
            assert (p["action"],p["floor"],p["yaw"]) == ("freefall land",1541,-28708)
            assert abs(p["x"]-1471.079224)<.001 and abs(p["z"]+2786.997314)<.001
        if n == 538:
            assert p["action"]=="butt slide air" and p["pushes"]==[894,894]
            assert abs(p["speed"]-53.037514)<.00001
        if n == 539: assert p["act"]==0x010208b0
    g.load_state(cp[538])
    p = advance(g, floors, CENTER, held)
    assert p["action"] == "butt slide" and p["pushes"] == [894,1050]
    print("neutral 538",held,summary(p))
    p = advance(g, floors, CENTER, held)
    assert p["action"] == "butt slide" and p["floor"] == 1584
    menu = [seq for _,_,seq in alternatives(CENTER)]
    compare(g,floors,held,list(cp.values()),menu,"corner")
    if upper:
        hsg = HERE.parents[1]/"hsg"
        def rows(group,file):
            with (hsg/group/file).open() as f:
                return [tuple(int(r[k]) for k in ("buttons","x","y")) for r in csv.DictReader(f)]
        prefix = (upper/("both.m64" if held else "released.m64")).read_bytes()[1024:1024+(513+int(held))*4]
        g.load_state(root)
        for b,x,y in struct.iter_unpack(">Hbb",prefix[34*4:]):
            assert bool(b & A) == held
            tick(g,(b & ~A,x,y),held)
        base = g.save_state()
        entry = rows("upper-charge","entry-inputs.csv")
        for name,path in (
                ("east",entry+rows("upper-charge","release-inputs.csv")[:1]+rows("upper-alternatives","rail-inputs.csv")[:4657-3212]),
                ("west",rows("upper-alternatives","left-inputs.csv")[:4540-513])):
            g.load_state(base)
            for pad in path[:-1]: tick(g,pad,held)
            p=advance(g,floors,path[-1],held)
            print(name,held,summary(p))
            assert p["action"]=="freefall" and p["speed"] < -200
            compare(g,floors,held,[g.save_state()],menu+[[v] for v in air_sticks()],name)
    if sweep:
        starts = Counter()
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(cp[538])
                p = advance(g, floors, (0,x,y), held)
                starts[p["action"],tuple(p["pushes"])]+=1
        print("launch sweep",held, starts, flush=True)
        assert starts == {
            ("butt slide", (894,1050)): 42578,
            ("butt slide", (1050,1050,1050,1050)): 11047,
            ("butt slide air", (894,894)): 11911,
        }
        counts = Counter()
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(cp[539])
                tick(g,(0,x,y),held)
                counts[g.read("gMarioState.action")]+=1
        print("stick sweep",held,counts)
        assert counts=={0x010208b0:65536}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--upper",type=Path)
    ap.add_argument("--sweep",action="store_true")
    args=ap.parse_args()
    for h in (True,False):run(args.movie,h,args.sweep,args.upper)
