"""At a single poll of the supplied T11 route vary the raw stick, then resume the recording.

Classify a fixed two-reset route, rather than requiring the reference coordinates.
The grid uses the recorded buttons, camera history and previous input.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0,str(Path(__file__).resolve().parent))
from t11_prepared import BASE,LANES,XREF,ZREF,OUT,PADS,place,start
from bidirectional_forward import run_suffix
from controller_observe import observe
from movement1512 import advance
from rory_arch import check_a

FIELDS="stickx sticky action floor x y z speed yaw reset0 pair land2 reset3 x3 y3 z3 speed3 face3 same_next same3 box62 child71 pickup174 pickup_poll".split()


def motion(p):
    return tuple(p[k] for k in ("x","y","z","speed","yaw","vx","vy","vz","act","floor"))


def test(g,s,root,base,stage,x,y):
    g.load_state(root)
    pads=[(0,x,y),*PADS[stage+3:6]]
    new=list(run_suffix(g,s,True,stage,pads,True,base[stage-1]))
    trace={**base,**{p["sample"]:p for p in new}}
    assert len(new)==4-stage
    p,first,land,last=new[0],trace[0],trace[2],trace[3]
    ok=[int(first["slide"]["reset"]),int(first["slide"]["pair"]),
        int(land["floor"]==1033 and land["slide"]["land"]),int(last["slide"]["reset"])]
    equal=[int(motion(p)==motion(base[stage])),int(motion(last)==motion(base[3]))]
    checks=["","",""]
    collected=""
    if all(ok):
        checks=[0,0,0]
        # Some variations leave the level. Stop when the observer has no
        # current area, just as in the forward catalogue.
        for n,pad in enumerate(PADS[6:],4):
            q=advance(g,s,pad,True)
            if q is None:
                break
            check_a(g,True)
            if n in (62,71,174):
                k=(62,71,174).index(n)
                checks[k]=int(("box","child","pickup")[k] in q["events"])
            if "pickup" in q["events"]:
                collected=n
                break
    return [x,y,*(p[k] for k in ("action","floor","x","y","z","speed","yaw")),*ok,
            *(last[k] for k in ("x","y","z","speed","yaw")),*equal,*checks,collected]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",type=int,choices=range(4))
    a=ap.parse_args()
    n=a.stage
    assert PADS[2+n][0]==0
    g,s,cp=start(True)
    place(g,cp,XREF,ZREF,BASE,LANES[1])
    initial=g.save_state()
    base={p["sample"]:p for p in run_suffix(g,s,True,-2,PADS[:6],True)}
    g.load_state(initial)
    previous=list(run_suffix(g,s,True,-2,PADS[:n+2],True))[-1]
    assert previous==base[n-1]
    root=g.save_state()
    t=monotonic()
    tally=Counter()
    OUT.mkdir(parents=True,exist_ok=True)
    with (OUT/f"branch{n}.csv").open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(FIELDS)
        for x in range(-128,128):
            for y in range(-128,128):
                row=test(g,s,root,base,n,x,y)
                assert len(row)==len(FIELDS)
                if (0,x,y)==PADS[n+2]:
                    assert row[-6:]==[1]*5+[174]
                tally[tuple(row[9:13]+row[-4:-1])]+=1
                w.writerow(row)
            f.flush()
            if x%32==0 or x==127:
                print(n,x,round(monotonic()-t,2),tally,flush=True)
    assert sum(tally.values())==65536 and tally[(1,)*7]>0


if __name__=="__main__":
    main()
