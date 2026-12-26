"""JP controller transitions near Rory Coughlan's guardrail on 1541.

Use the workspace Wafel interpreter with the Kieran opening. Only complete
controller prefixes are restored. No Mario fields are assigned.
"""
import argparse
from collections import Counter
import json
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import Z, UP, CENTER, _driver
from controller_transitions import alternatives, WIDTH
from drop_checks import CASES, plan
from movement1512 import advance

TARGET = (1479.999, -2786.165)
WALLS = (894, 1050)


def detail(n, p):
    return (n, p["action"], p["floor"], p["yaw"],
            *(round(p[k],5) for k in ("speed","x","y","z","vx","vz")),
            int(p["first"]), int(bool(p["input"]&8)), p["pushes"])


def dist(p):
    return hypot(p["x"]-TARGET[0],p["z"]-TARGET[1])


def close(g,s,root,held,cases):
    g.load_state(root)
    _,pads=plan(cases["via1187"])
    pads.update({3606:(0,-34,-128),3607:(UP,-34,-128),3608:(0,120,0),3609:CENTER})
    cp={}
    baseline={}
    for n in range(3585,3693):
        if n in (3681,3682,3683,3684):
            cp[n]=g.save_state()
        p=advance(g,s,pads.get(n,CENTER),held)
        baseline[n]=p
        if n>=3678 or (3606<=n<=3610):
            print("close",held,detail(n,p),dist(p),flush=True)
    p=baseline[3682]
    assert p["action"]=="decelerating" and p["speed"]>296 and dist(p)<9.552
    assert p["floor"]==1541 and p["first"] and p["input"]&8
    for n,state in cp.items():
        stats=Counter()
        for family,label,seq in alternatives(CENTER):
            g.load_state(state)
            changed=None
            tags=set()
            for i in range(n,3693):
                p=advance(g,s,seq[i-n] if i-n<len(seq) else CENTER,held)
                if changed is None and any(p[k]!=baseline[i][k] for k in ("x","y","z","action","speed","yaw")):
                    changed=i
                if p["action"]=="braking":tags.add("brake")
                if p["floor"]==1541 and i>3682:tags.add("linger")
                if p["vz"]<0 and p["speed"]>=200:tags.add("downhill")
                if all(w in p["pushes"] for w in WALLS):tags.add("both")
            stats[changed]+=1
            stats.update(tags)
        print("close menu",held,n,stats,flush=True)


def run(movie, held, quick):
    g,s = _driver()["S"]["start"](movie,held)
    root=g.save_state()
    cases = json.loads(CASES.read_text())
    close(g,s,root,held,cases)
    if quick:return
    for case in ["via1187", "via1188"]:
        g.load_state(root)
        walk,pads = plan(cases[case])
        end = cases[case]["predicted"]["t"]
        cps = {}
        base = {}
        print("case",case,held,walk,end,flush=True)
        for n in range(3585,end+13):
            if n>=walk-2:
                cps[n]=g.save_state()
            p=advance(g,s,pads.get(n,CENTER),held)
            base[n]=p
            if n>=end-6 or walk-2<=n<=walk+1:
                print(detail(n,p),round(dist(p),3),flush=True)
        assert base[end]["action"]=="freefall"
        for where,starts in [("late", range(end-10,end+2)),("early", range(walk-2,walk+3))]:
            stats=Counter()
            nearest={}
            best={}
            for start in starts:
                for family,label,seq in alternatives(pads.get(start,CENTER)):
                    g.load_state(cps[start])
                    tags=set()
                    stats["trials"]+=1
                    for n in range(start,end+13):
                        pad=seq[n-start] if n-start<len(seq) else pads.get(n,CENTER)
                        p=advance(g,s,pad,held)
                        if not p:break
                        if n<=end and any(p[k]!=base[n][k] for k in ("x","y","z","action","speed","yaw")):
                            tags.add("changed through drop")
                        if p["floor"]==1541:tags.add("floor1541")
                        if all(w in p["pushes"] for w in WALLS):tags.add("both walls")
                        tags.update(set(p["events"]) & {"box","pickup","pair"})
                        kind=p["action"]
                        if kind=="braking":
                            tags.add("braking")
                            if p["speed"]>0:tags.add("positive braking")
                            if p["speed"]>200:tags.add("fast braking")
                            if abs(p["speed"])>200:tags.add("fast signed braking")
                            if abs(p["speed"])>best.get(kind,(0,))[0]:
                                best[kind]=abs(p["speed"]),start,family,label,detail(n,p)
                        d=dist(p)
                        if d<nearest.get(kind,(float("inf"),))[0]:
                            nearest[kind]=round(d,6),start,family,label,detail(n,p)
                    stats.update(tags)
            assert stats["trials"]==WIDTH*len(starts)
            print(where,dict(stats),best,flush=True)
            for kind,info in sorted(nearest.items()):
                if info[0]<500 or kind=="braking":
                    print("near",info,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--quick",action="store_true")
    args=ap.parse_args()
    for held in (True,False):
        run(args.movie,held,args.quick)
