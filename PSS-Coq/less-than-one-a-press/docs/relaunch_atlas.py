"""Build a standalone PSS map and reproducible CSV index from JP slide tests."""
import csv
import json
from pathlib import Path
import re
import struct
from collections import defaultdict
from charge_sites import EXTENTS, FLOORS, MESH

DOCS = Path(__file__).resolve().parent
BUILD = DOCS.parent / "build"
PLANES = {1652, 1653}
FLAT = struct.unpack("<f", struct.pack("<I", 1065098332))[0]
# SkipGround.apart uses these eleven integer projections. Keep inclusive
# equalities. The displacement budget here is independent of the speed test.
AXES = [(-3,0,10),(-1,4,24),(-4,-3,24),(-1,1,6),(-2,-1,8),(-1,-2,20),
        (-1,2,8),(0,1,10),(-1,0,5),(-4,1,2),(0,1,5)]


def candidate(i, j):
    a, b = EXTENTS[i], EXTENTS[j]
    if a[1][1]-b[1][0] < 98:
        return False
    if any(a[d][0]-b[d][1] > 200 or b[d][0]-a[d][1] > 200 for d in (0,2)):
        return False
    for r,s,v in AXES:
        hi = max(r*x+s*z+v*y for x,y,z in MESH[i][4])
        lo = min(r*x+s*z+v*y for x,y,z in MESH[j][4])
        if hi+200*(abs(r)+abs(s)) < lo+98*v:
            return False
    return True


def table():
    rows = {i:[j for j in FLOORS if candidate(i,j)] for i in FLOORS}
    # Compare the actual empty row IDs against the certified mesh indices.
    src = (DOCS.parent / "proofs/Relaunch.v").read_text(encoding="utf-8")
    spans = src.split("Definition ranges")[1].split("%nat.")[0]
    mesh_ids = sorted(MESH)
    empty = {mesh_ids[i] for start,n in re.findall(r"\((\d+),(\d+)\)",spans)
             for i in range(int(start), int(start)+int(n))}
    assert empty == {i for i in rows if not rows[i]}
    assert len(empty) == 204 and sum(map(len,rows.values())) == 2428
    return rows


def read(name):
    with (BUILD / (name+".csv")).open(newline="") as f:
        return list(csv.DictReader(f))


def write(name, rows):
    with (DOCS / (name+".csv")).open("w", newline="", encoding="utf-8") as f:
        out = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def live(r):
    return int(r["over"]) not in PLANES


def back(r):
    return not live(r) and int(r["recover"]) != 0


def turns(r):
    return r["left"] == r["right"] == "butt slide air" and r["leftYaw"] != r["rightYaw"]


def pref(r):
    return (live(r),back(r),int(r["lead"]),float(r["final"]) > 200,-float(r["nominal"]))


def local_pairs(r):
    return {p.split(":")[1] for p in r["pairs"].split(";") if p}


def normal_dot(pair):
    a,b = [MESH[int(k)] for k in pair.split("/")]
    return a[0]*b[0]+a[2]*b[2]


def ids(values):
    return " ".join(str(k) for k in sorted(set(values)))


def main():
    destinations = table()
    ctr = read("relaunch_jp")
    loc = read("relaunch_local")
    assert all(float(r["speed"]) > 200 for r in ctr+loc)
    assert len(ctr)==906 and len(loc)==12758
    assert {int(r["source"]) for r in loc} == set(FLOORS)
    assert {int(r["source"]) for r in loc if r["spent"]=="0"} == {
        i for i in FLOORS if MESH[i][1]<FLAT}
    flights = read("relaunch_flights")
    assert len(flights)==5560
    landed = [r for r in flights if int(r["landing"]) and float(r["speed"])>200]
    assert len(landed)==413
    controller, prepared = defaultdict(list), defaultdict(list)
    returns = defaultdict(list)
    for r in landed:
        assert loc[int(r["row"])-1]["pairs"] == r["pairs"]
        for pair in local_pairs(r):
            returns[pair].append(r)
    for r in ctr:
        if r["pair"]:
            controller[r["pair"]].append(r)
    for r in loc:
        for pair in local_pairs(r):
            prepared[pair].append(r)
    data, index, overlaps = [], [], []
    controls = "release x y first through second offset age stickX stickY offX offY offZ yaw floor".split()
    for i in sorted(FLOORS):
        c = [r for r in ctr if int(r["landing"])==i]
        l = [r for r in loc if int(r["source"])==i]
        example = max(l,key=pref)
        top = max(c,key=lambda r:float(r["speed"]),default={})
        pairs = set().union(*(local_pairs(r) for r in l)) | {r["pair"] for r in c if r["pair"]}
        rec = dict(id=i,v=MESH[i][4],flat=MESH[i][1]>=FLAT,controller=len(c),
                   peak=float(top["speed"]) if top else None,
                   exits=sorted({int(r["floor"]) for r in c}),turn=sum(map(turns,c)),
                   local=len(l),live=sum(map(live,l)),back=sum(map(back,l)),
                   pairs=sorted(pairs),neighbors=destinations[i],
                   witness={k:float(example[k]) for k in "x y z speed over heading".split()})
        rec["observations"] = []
        for pair in rec["pairs"]:
            group = [r for r in returns[pair] if int(r["source"])==i]
            rec["observations"].append(dict(
                walls=pair,opposed=normal_dot(pair)<-.9,
                controller=sum(r["pair"]==pair for r in c),
                local=sum(pair in local_pairs(r) for r in l),
                landing=sorted({int(r["landing"]) for r in group}),
                again=sorted({int(r["landing"]) for r in group if float(r["again"])>200})))
        rec["chain"] = any(o["again"] for o in rec["observations"])
        rec["opposed"] = any(o["opposed"] for o in rec["observations"])
        data.append(rec)
        row = {k:v for k,v in rec.items() if k not in ("witness","v","observations")}
        for k in ("exits","pairs","neighbors"):
            row[k] = ids(row[k])
        row.update({"controller_"+k:top.get(k,"") for k in controls})
        row.update({"prepared_"+k:v for k,v in example.items() if k!="source"})
        index.append(row)
    for pair in sorted(set(controller) | set(prepared)):
        c,l = controller[pair],prepared[pair]
        row = dict(walls=pair, xzDot=normal_dot(pair), opposed=normal_dot(pair)<-.9,
                   controller=len(c), controllerFloors=ids(int(r["landing"]) for r in c),
                   prepared=len(l), preparedFloors=ids(int(r["source"]) for r in l),
                   live=sum(map(live,l)), back=sum(map(back,l)))
        group = returns[pair]
        again = [r for r in group if float(r["again"])>200]
        row.update(highLandingRuns=len(group), highLandingFloors=ids(int(r["landing"]) for r in group),
                   chainRuns=len(again), chainFloors=ids(int(r["landing"]) for r in again))
        example = max(l,key=pref,default={})
        row.update({"prepared_"+k:example.get(k,"") for k in loc[0]})
        overlaps.append(row)
    assert len(data)==465 and sum(r["controller"]>0 for r in data)==14
    assert sum(r["turn"] for r in data)==856
    assert sum(r["flat"] for r in data)==250
    write("relaunch-floors",index)
    write("relaunch-overlaps",overlaps)
    chains = []
    for r in landed:
        case = loc[int(r["row"])-1]
        chains.append({**r,**{"first_"+k:v for k,v in case.items()}})
    write("relaunch-landings",chains)
    template = (DOCS / "relaunch-view.html.in").read_text(encoding="utf-8")
    assert template.count("__DATA__")==1
    html = template.replace("__DATA__",json.dumps(data,separators=(",",":")))
    (DOCS / "relaunch.html").write_bytes(html.encode("utf-8"))
    print("floors, controller, local, pairs",len(data),len(ctr),len(loc),len(overlaps))
    print("opposed, with a return, controller pairs",sum(o["opposed"] for o in overlaps),
          sum(o["opposed"] and o["back"]>0 for o in overlaps),dict((k,len(v)) for k,v in controller.items() if v))


if __name__ == "__main__":
    main()
