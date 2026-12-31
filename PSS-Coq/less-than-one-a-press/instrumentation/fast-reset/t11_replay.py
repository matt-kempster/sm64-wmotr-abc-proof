"""Controller replay from the PSS warp. Compare a stage-select JP ROM run.
The pillar branch never supplies a position, action, angle or speed inside PSS.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv
import json
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
OUT = HERE.parents[1]/"build/t11-checks"
ARCHIVE = Path("build/pss-tyler/bidirectional/timers/forward.json")
FIELDS = "action speed x y z floor_y face_yaw".split()


def route():
    from bidirectional_forward import encoded
    data = json.loads(ARCHIVE.read_text())
    r, = (p for p in data["routes"] if p["id"] == "timer-pillar-held")
    prefix = data["openings"][r["opening"]]
    assert r["controller"] and r["held"] and prefix["first"] == 34
    assert len(prefix["pads"])+34 == r["history"]["first"]
    pads = prefix["pads"]+r["history"]["pads"]
    assert sha256(encoded(pads,True)).hexdigest() == r["padSHA256"]
    assert all((buttons & ~0x6008) == 0 for buttons,x,y in pads)
    return pads, {p["sample"]: p for p in r["rows"]}


def save(name, pads, rows):
    OUT.mkdir(parents=True,exist_ok=True)
    with (OUT/(name+"-pads.csv")).open("w",newline="") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(("frames","buttons","stick_x","stick_y"))
        w.writerows((1,b|32768,x,y) for b,x,y in pads)
        w.writerow((800,32768,0,0))
    with (OUT/(name+".csv")).open("w",newline="") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(["sample",*FIELDS,"floor","name","vx","vy","vz","camera","timer","stored","events"])
        for p in rows:
            w.writerow([p["sample"],f'{p["act"]:08x}',p["speed"],p["x"],p["y"],p["z"],
                p["floorHeight"],p["yaw"],p["floor"],p["action"],p["vx"],p["vy"],p["vz"],
                p["cam"],p["slide"]["timer"],p["slide"]["stored"]," ".join(p["events"])])


def pillar(sweep):
    from bidirectional_forward import run_suffix
    from controller_starts import tick
    from rory_arch import check_a
    from relaunch_t11 import ref
    from bidirectional_verify import finish
    pads, expected = route()
    g = ref["E"]["STAGE"]["enter_slide"](True)
    s = {g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094))
         for i in range(1126)}
    prefix = pads[:2176-34]
    rows = list(run_suffix(g,s,True,34,prefix,True))
    p = rows[-1]
    assert p["sample"]==2175 and p==expected[2175]
    print("Controller 2175",p["action"],p["floor"],p["x"],p["y"],p["z"],p["speed"],p["yaw"],p["slide"]["stored"],p["cam"],flush=True)
    cp = g.save_state()
    for kind,xy in [("recorded",(9,60)),("fastest",(-127,110))]:
        g.load_state(cp)
        suffix = [(0,*xy),*finish("resetT11")[:174]]
        tail = list(run_suffix(g,s,True,2176,suffix,True,p))
        u = tail[0]
        if kind=="recorded":
            assert u == expected[2176]
        else:
            assert u["speed"]==66.91205596923828
        print(kind,u["action"],u["floor"],u["x"],u["y"],u["z"],u["speed"],u["yaw"],
              "end",tail[-1]["sample"],[(a["sample"],a["events"]) for a in tail if set(a["events"]) & {"box","child","pickup"}],flush=True)
        save(kind, prefix+suffix,rows+tail)
    if not sweep:
        return
    outcomes=Counter()
    low,best=1e9,-1e9
    chosen=None
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(cp)
            tick(g,(0,x,y),True)
            check_a(g,True)
            v=g.read("gMarioState.forwardVel")
            if v>best:
                chosen=(x,y)
                best=v
            low=min(v,low)
            outcomes[g.read("gMarioState.action"),s[g.read("gMarioState.floor")]]+=1
    print("All sticks", low,best,chosen,dict(outcomes))
    assert sum(outcomes.values())==65536
    assert outcomes=={(0x00840452,1511):65536}
    assert (low,best)==(64.45895385742188,66.91205596923828)


def compare(name,capture):
    with (OUT/(name+".csv")).open() as f, capture.open() as h:
        t=csv.DictReader(h)
        for _ in range(42):
            next(t)
        count=0
        for r in csv.DictReader(f):
            row=next(t)
            assert int(row["tick"])==int(r["sample"])+8
            for k in FIELDS:
                a,b=r[k],row[k]
                if k not in ("action","face_yaw"):
                    a,b=struct.pack(">f",float(a)),struct.pack(">f",float(b))
                assert a==b,(r["sample"],k,r[k],row[k])
            count+=1
    assert count==2317
    print(name, count, "JP ROM updates matched in all",len(FIELDS),"fields")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sweep",action="store_true")
    ap.add_argument("--compare",nargs=2,metavar=("NAME","STATES"))
    a=ap.parse_args()
    if a.compare:
        compare(a.compare[0],Path(a.compare[1]))
    else:
        pillar(a.sweep)
