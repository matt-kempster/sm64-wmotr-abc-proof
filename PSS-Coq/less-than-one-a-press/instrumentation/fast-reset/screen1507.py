"""Restore the 1189 witnesses identified by screen1507.cjs on the JP controller."""
import argparse
import json
import math
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import bidirectional_forward as fw
from controller_starts import tick, _driver, MOVE, CENTER
from approach975 import archive
from bisect import bisect_left

BASE = Path("build/pss-tyler")
OUT = BASE / "bidirectional/exit1507"


def schedules(movie, best):
    # Decode the historical controller table format, including camera turns.
    g, _ = fw.opening(movie, True, "982")
    cp = g.save_state()
    k = runpy.run_path(str(HERE/"fork-kick.py"))
    sticks = k["K"]["W"]["sticks"](g)
    angles = sorted(sticks)
    wrap = k["wrap"]
    seq = []
    read = lambda key:g.read("gMarioState."+key)
    def add(p):
        seq.append(p)
        tick(g, p, True)
    def steer(delta, b=0):
        a = wrap(read("faceAngle[1]")+delta-read("area.camera.yaw"))
        i = bisect_left(angles,a)
        v = min(angles[i-1],angles[i%len(angles)],key=lambda h:abs(wrap(h-a)))
        add((b,*sticks[v]))
    paths = _driver()["S"]["paths"]()
    for tag in ["fastTurn","fastPush","nearTurn","aimTurn","speedSteer","joint","angle350",
                "priorFast1041","priorNear1041","priorAngle1041","priorAngle1045","priorFast1045"]:
        record = best[tag]
        key = record["seed"]
        g.load_state(cp)
        seq = []
        if record["file"]=="fast1001/rows":
            with (BASE/key[0]).with_suffix(".jsonl").open() as src:
                seq = json.loads(next(line for i,line in enumerate(src) if i==int(key[2])))
            seq.append(MOVE)
        elif record["file"]=="air1044/starts":
            seq = paths[key[1]][:]
            n,x,y,u,v = map(int,key[2:7])
            seq[n-3585] = (seq[n-3585][0],x,y)
            seq[-2] = (8,u,v)
        elif record["file"]=="angled-downhill/gen.starts":
            from access1181 import A
            n,x,y,cam = map(int,key[2:6])
            seq = A["prefix"](key[1],cam,n)+[(8,x,y),MOVE]
        elif key[1]=="lip":
            a,x,y,v,d = map(int,key[2:7])
            for pad in paths["fork"][:17]+[(0,x,y)]+paths["fork"][18:22]:
                add(pad)
            for j in range(16):
                steer(-8192)
            steer(v)
            assert read("faceAngle[1]")==a
            for j in range(11):
                h=math.tau*(a+32768-read("area.camera.yaw"))/65536
                add((0 if j else 0x4008,round(112*math.sin(h)),round(-112*math.cos(h))))
            for j in range(3):
                add(CENTER)
            steer(d,8)
            add(MOVE)
        else:
            assert key[1] in ("bridge","zoom")
            cam = int(key[2]) if key[1]=="zoom" else 3612
            for pad in paths["fast44"][:22]:
                add(pad)
            for n in range(3607,3625):
                steer(-8192,2 if n==cam else 0)
            for h in map(int,key[3:5]):
                steer(h-read("faceAngle[1]"))
            add((8,int(key[5]),int(key[6])))
            add(MOVE)
        yield tag, record, seq


def main(movie):
    bank = json.loads(fw.OUT.read_bytes())
    data = json.loads((OUT/"static.json").read_bytes())
    saved = []
    for tag, record, pads in list(schedules(movie,data["best"])):
        n = record["sample"]
        for held in (True,False):
            parent = next(r for r in bank["routes"] if r["source"]=="982" and r["held"]==held)
            g,s = fw.opening(movie,held,"982")
            controls = pads+[CENTER]*(n+5-3584-len(pads))
            rows = list(fw.run_suffix(g,s,held,3585,controls))
            actual = next((r for r in rows if r["sample"]==n),None)
            matches = actual and all(actual[a]==v for a,v in record["end"].items())
            if held or record["seed"][1]!="lip":
                assert matches,(tag,held,actual,record["end"])
                assert (actual["turn"] or 0)==record["wall"]
            print(tag,held, bool(matches),n,actual and [actual[k] for k in ("x","z","speed","yaw","floor","turn")],flush=True)
            r = archive(bank,parent,controls[:len(rows)],rows,"screen-"+tag)
            r["id"] = r["id"].removeprefix("outer-")
            saved.append(r)
    package = dict(schema=1,openings={k:v for k,v in bank["openings"].items() if k.startswith("982-")},routes=saved)
    out=OUT/"screen.json"
    out.write_text(json.dumps(package,separators=(",",":")),encoding="utf8")
    fw.validate(movie,json.loads(out.read_bytes()))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    main(parser.parse_args().movie)
