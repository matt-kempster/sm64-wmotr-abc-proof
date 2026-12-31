"""Reduce the JP output files to a small replay ledger reproducible without external libraries."""
from collections import Counter
import csv
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/"build/t11-checks"


def plane(height,lane):
    results=Counter()
    coords=set()
    outs=set()
    samples=[]
    with (OUT/f"plane-{height}-{lane}-198.csv").open() as f:
        for r in csv.DictReader(f):
            ix,iz=int(r["ix"]),int(r["iz"])
            assert 0<=ix<=197 and -201<=iz<=0 and (ix,iz) not in coords
            coords.add((ix,iz))
            for k in ("reset0","pair","reset3","box62","child71","pickup174"):
                assert r[k]=="1"
            assert r["action59"]=="freefall"
            samples.append(tuple(float(r[k]) for k in ("x59","y59","z59")))
            v=tuple(float(r[k]) for k in ("x3","y3","z3","speed3","face3","stored3"))
            outs.add(v)
            results['same']+=int(v==(409.9150390625,-2401.808349609375,-5706.978515625,302.046539306640625,-13810,-13810))
            results[int(r["cam0"])]+=1
    assert len(coords)==39996 and results[13963]+results[13954]==39996
    return [height,lane,len(coords),len(outs),results["same"],results[13963],results[13954],
            *[fun(a) for a in zip(*samples) for fun in (min,max)]]


def recorded():
    with (OUT/"branch0.csv").open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==len({(p['stickx'],p['sticky']) for p in rows})==65536
    ok=[r for r in rows if all(r[k]=="1" for k in ("reset0","pair","land2","reset3"))]
    wins=[r for r in ok if r["pickup_poll"]]
    print("Tested full tail",len(ok),"pickups",Counter(p["pickup_poll"] for p in wins))
    print("Same motion after +3",sum(int(p["same3"]) for p in wins))
    print("Range",min(float(p["speed"]) for p in wins),max(float(p["speed"]) for p in wins))
    return [list(rows[0])]+[list(r.values()) for r in wins]


def update(table,filename):
    if "--record" in sys.argv:
        with (HERE/filename).open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows(table)
    with (HERE/filename).open(newline="") as f:
        assert list(csv.reader(f))==[list(map(str,r)) for r in table]


if __name__=="__main__":
    update(recorded(),"t11-stick-pickups.csv")
    table=["height lane tested_held_pickups distinct_plus3 reference_plus3 camera13963 camera13954 x59_min x59_max y59_min y59_max z59_min z59_max".split()]
    for height in ("low","base","high"):
        for lane in (0,1):
            row=plane(height,lane)
            print(row)
            table.append(row)
    update(table,"t11-planes.csv")
