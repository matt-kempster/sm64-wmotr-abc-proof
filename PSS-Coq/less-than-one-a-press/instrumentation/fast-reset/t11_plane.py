"""Test all 198 x 202 horizontal coordinates at one supplied T11 height in JP Wafel.

The initial descent is supplied once per case. All 177 movements are by pad.
Measure the two fresh landings and timer resets, and check the box's own child.
"""
import argparse
import csv
import sys
from pathlib import Path
from collections import Counter
from time import monotonic

sys.path.insert(0,str(Path(__file__).resolve().parent))
from t11_prepared import BASE,LANES,LOW,HIGH,OUT,PADS,XREF,ZREF,place,start
from bidirectional_forward import run_suffix
from controller_observe import observe
from controller_starts import tick
from rory_arch import check_a

FIELDS="ix iz cam0 cam1 reset0 pair reset3 x3 y3 z3 speed3 face3 stored3 x59 y59 z59 action59 box62 child71 pickup174".split()


def test(g,s,root,i,j):
    g.load_state(root)
    for n,v in ((0,XREF+i/8192),(2,ZREF+j/2048)):
        g.write(f"gMarioState.pos[{n}]",v)
        g.write(f"gMarioObject.header.gfx.pos[{n}]",v)
    early=list(run_suffix(g,s,True,-2,PADS[:6],True))
    assert len(early)==6
    first,air,land,last=early[2:]
    checks=[]
    for n,pad in enumerate(PADS[6:177],4):
        tick(g,pad,True)
        check_a(g,True)
        if n==59:
            pre=observe(g,s)
        if n in (62,71,174):
            q=observe(g,s)
            checks.append(int({62:"box",71:"child",174:"pickup"}[n] in q["events"]))
    return [i,j,first["cam"],air["cam"],int(first["slide"]["reset"] and early[1]["floor"]==1510),
            int(first["slide"]["pair"]),int(last["slide"]["reset"] and land["floor"]==1033),
            *(last[k] for k in ("x","y","z","speed","yaw")),last["slide"]["stored"],
            *(pre[k] for k in ("x","y","z","action")),*checks]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lane",type=int,choices=(0,1),default=1)
    ap.add_argument("--height",choices=("base","low","high"),default="base")
    ap.add_argument("--rows",type=int,default=198)
    a=ap.parse_args()
    assert 1<=a.rows<=198
    g,s,cp=start(True)
    y={"base":BASE,"low":LOW,"high":HIGH}[a.height]
    place(g,cp,XREF,ZREF,y,LANES[a.lane])
    root=g.save_state()
    start_time=monotonic()
    tally=Counter()
    OUT.mkdir(parents=True,exist_ok=True)
    path=OUT/f"plane-{a.height}-{a.lane}-{a.rows}.csv"
    with path.open("w",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(FIELDS)
        for i in range(a.rows):
            for j in range(0,-202,-1):
                row=test(g,s,root,i,j)
                assert len(row)==len(FIELDS)
                tally[tuple(row[4:7]+row[-3:])]+=1
                w.writerow(row)
            f.flush()
            if i%10==0 or i==a.rows-1:
                print(a.height,a.lane,i+1,round(monotonic()-start_time,2),tally,flush=True)
    assert sum(tally.values())==a.rows*202


if __name__=="__main__":
    main()
