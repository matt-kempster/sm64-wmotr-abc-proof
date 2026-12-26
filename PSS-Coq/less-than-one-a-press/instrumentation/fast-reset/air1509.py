"""Controller branches on the first drop near T11 after a turn on 1184.

Use west1509's unmodified archive output. Only complete controller checkpoints
are restored. Kieran supplied the JP opening. nim identified T11.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

from controller_starts import _driver, CENTER, UP, MOVE, B, Z
from controller_transitions import alternatives
from movement1512 import advance
from steer1026 import brief
from west1509 import ROOT, OUT, pads

def candidates(table_name):
    first = _driver()["S"]["paths"]()["east"]
    table = (ROOT/"angled-downhill/all.starts").read_text().splitlines()
    with (OUT/table_name).open() as f:
        for line in f:
            row = line.split()
            if row[9] != "-1" or not int(row[12]):
                continue
            b,k,t = map(int,row[:3])
            if b == 2:
                i,template,j,x,y,a,c,*_ = table[k-1].split()
                assert int(i) == k and template == "east0" and int(j) == 3603
                path = dict(enumerate(first[:41],3585))
                path[3603] = (0,int(a),int(c))
                path[3604] = (0,*path[3604][1:])
                path[3626],path[3627] = (UP,int(x),int(y)),MOVE
            else:
                assert b==10 or 13<=b<10000 or b>100000
                path = pads(b,k)
            yield b,k,t,path,row

def menu(full):
    yield "center", [CENTER]
    yield "pound", [(Z,0,0)]
    yield "attack", [(B,0,0)]
    if full:
        for label,side,seq in alternatives(CENTER):
            yield label+" "+side,seq

def test(movie,rows,held,full):
    g,s = _driver()["S"]["start"](movie,held)
    base = g.save_state()
    stats,landings,actions,events = (Counter() for _ in range(4))
    for b,k,t,path,row in rows:
        g.load_state(base)
        last,turns = None,[]
        for n in range(3585,t+1):
            p = advance(g,s,path.get(n,CENTER),held)
            assert p and "pair" not in p["events"]
            if n>max(path) and p["speed"]*last["speed"]<0:
                turns.append(p["wall"])
            last = p
        assert 1184 in turns and p["action"]=="freefall" and p["floor"]==int(row[8]), (b,k,turns,brief(p))
        assert int(row[7])==p["yaw"] and all(abs(float(v)-p[q])<.002 for v,q in zip(row[3:7],["x","y","z","speed"])), (b,k,brief(p),row)
        if (b,k) in {(1952,16641),(105053,18177)}:
            print("drop",held,t,turns,brief(p),flush=True)
        stats["verified"]+=1
        drop = g.save_state()
        for label,seq in menu(full):
            g.load_state(drop)
            stats["trials"]+=1
            seen = set()
            for j in range(32):
                p = advance(g,s,seq[j] if j<len(seq) else CENTER,held)
                if p is None:
                    stats["exit"]+=1
                    break
                if j==0:
                    actions[p["action"]]+=1
                    if not p["request"] and not p["first"]:stats["clear"]+=1
                seen.update(set(p["events"]) & {"box","pair","child","pickup"})
                if p["floor"]==1509 and p["vx"]<0:seen.add("west over 1509")
                if "air" not in p["events"]:
                    stats["land"]+=1
                    if p["speed"]!=0:seen.add("nonzero landing")
                    landings[p["floor"],p["action"]]+=1
                    if abs(p["speed"])>=100:seen.add("fast landing")
                    if p["floor"]==1033:seen.add("1033")
                    if (b,k) in {(1952,16641),(105053,18177)} and label=="pound":
                        print("pound",held,t+j+1,brief(p),flush=True)
                    break
            else:
                stats["aloft"]+=1
            events.update(seen)
            if seen:print("check",held,b,k,label,sorted(seen),flush=True)
    print("results",held,stats,actions,landings,events,flush=True)

def survey(movie):
    """Stream the unfiltered drop tables and check a fastest example in JP."""
    for name in ("dropsA","dropsB","dropsR"):
        n = fast = 0
        best = None
        with (OUT/name).open() as f:
            for line in f:
                row = line.split()
                assert int(row[12]) and row[9]=="-1"
                n += 1
                speed = abs(float(row[6]))
                fast += speed>=306
                if best is None or speed>abs(float(best[6])):
                    best = row
        print(name,n,fast,best)
    schedule = dict(enumerate(_driver()["S"]["paths"]()["quick"],3585))
    schedule[3607] = (UP,-13,-63)
    for held in (True,False):
        g,s = _driver()["S"]["start"](movie,held)
        for t in range(3585,3690):
            p = advance(g,s,schedule.get(t,CENTER),held)
            assert p and "pair" not in p["events"]
            if t==3669:assert p["wall"]==1184 and p["speed"]>321
            if t==3674:assert p["floor"]==1509 and p["vx"]>0
            if 3669<=t<3688:assert "air" not in p["events"]
            if t==3688:assert p["action"]=="freefall" and abs(p["speed"]-302.783966)<.001
            if t==3689:assert not p["first"] and not p["request"]
            if t in (3669,3674,3688,3689):print(t,held,brief(p))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--full",action="store_true")
    ap.add_argument("--survey",action="store_true")
    opt = ap.parse_args()
    if opt.survey:
        survey(opt.movie)
        sys.exit(0)
    rows = sorted((r for f in ('outA','outB','outR') for r in candidates(f)), key=lambda r: (float(r[4][6]),r[0],r[1]))
    assert len(rows)==236
    for held in (True,False):
        test(opt.movie,rows,held,opt.full)
