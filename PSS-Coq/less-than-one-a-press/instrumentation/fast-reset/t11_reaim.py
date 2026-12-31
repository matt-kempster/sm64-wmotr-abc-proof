"""Recover the exact second takeoff after a real camera change in a supplied descent.

Use the camera that Wafel reports before each input. Supply the descent once.
The rest, including any correction, is entirely raw input with inherited A.
"""
import sys
from pathlib import Path
from collections import Counter
import csv

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from t11_prepared import HIGH,LANES,XREF,ZREF,OUT,PADS,place,start
from bidirectional_forward import run_suffix
from controller_observe import observe


def table(name):
    with (HERE/f"t11-{name}.csv").open() as f:
        return list(csv.DictReader(f))


def controls():
    options=table("sticks")
    controls=table("controls")
    assert len(controls)==4 and len(options)==7808
    # Predict the input angle on the next poll. Angles are compared in
    # the 4096 bins used by the direction table.
    answers=[]
    for c in controls:
        lookup={}
        for row in options:
            if row["adjusted_square"]!=c["adjusted_square"]:
                continue
            p=(0,int(row["x"]),int(row["y"]))
            for delta in range(16):
                offset=(int(c["direction"])+delta-int(row["offset"]))%65536
                if offset not in lookup or mincost(p)<mincost(lookup[offset]):
                    lookup[offset]=p
        assert len(lookup)==int(c["phases"])
        answers.append(lookup)
    return answers


def mincost(p):
    return (p[1]**2+p[2]**2,p[1],p[2])


def check(g,s,cp,lookup,i,j,lane):
    place(g,cp,XREF+i/8192,ZREF+j/2048,HIGH,LANES[lane])
    previous=observe(g,s)
    changes=[]
    cams=[]
    marks={}
    for n,pad in enumerate(PADS[:177],-2):
        if 0<=n<=3:
            key=previous["slide"]["stored"] if n in (0,3) else previous["yaw"]
            cam=previous["cam"]
            cams.append(cam)
            if cam!=(13234,13963,12939,12994)[n]:
                pad=lookup[n][(cam-key)%65536]
                changes.append((n,pad[1],pad[2]))
        p,=run_suffix(g,s,True,n,[pad],True,previous)
        if n in (0,3):
            assert p["slide"]["reset"]
        if n==0:
            assert p["slide"]["pair"]
        if n==3:
            assert (p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["slide"]["stored"])==(
                409.9150390625,-2401.808349609375,-5706.978515625,302.046539306640625,-13810,-13810)
        for k in ("box","child","pickup"):
            if k in p["events"]:
                marks.setdefault(k,n)
        previous=p
    assert marks==dict(box=62,child=71,pickup=174)
    return tuple(cams),tuple(changes)


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    g,s,cp=start(True)
    lut=controls()
    stats=Counter()
    for r in table("columns"):
        for lane in (0,1):
            key=check(g,s,cp,lut,int(r["x_steps"]),int(r["z_steps"]),lane)
            stats[key]+=1
    print(stats)
    assert sorted(stats.values())==[38,62]


if __name__=="__main__":
    main()
