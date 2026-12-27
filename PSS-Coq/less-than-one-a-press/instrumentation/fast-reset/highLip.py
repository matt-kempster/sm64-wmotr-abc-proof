"""Select the fastest projected drops and compare controller branches in JP."""
import argparse
import csv
from collections import Counter
from math import hypot
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
ROOT = Path("build/pss-tyler")
OUT = ROOT/"high-lip"
PADS = HERE/"highLip.pads"


def controls(b, i, stick):
    if b <= 2:
        import west1509
        d = west1509.pads(i, stick)
        return [d.get(j, (0,0,0)) for j in range(3585, max(d)+1)]
    table = ROOT/"sweep1184"/(("", "east-", "tune-")[b-3]+"paths")
    r = iter(map(int, table.read_text().splitlines()[i-1].split()))
    return list(zip(r,r,r)) + [(8,stick//256-128,stick%256-128), (0,0,-120)]


def select():
    n, fast, best = Counter(), Counter(), {}
    highest = float("-inf")
    with (OUT/"drops").open() as f, (OUT/"fast").open("w") as high:
        for line in f:
            w = line.split()
            assert len(w) == 16
            v, floor = float(w[7]), int(w[10])
            n[floor] += 1
            if abs(v) < 298:
                continue
            high.write(line)
            k = (floor, v > 0)
            if abs(v) >= 306:
                fast[k] += 1
                highest = max(highest,float(w[5]))
            # Fastest per last supporting triangle and sign. Break ties by row.
            if k not in best or (abs(v), line) > best[k]:
                best[k] = (abs(v), line)
    print("retained", sum(n.values()), "supports", len(n), "306+", sum(fast.values()), fast)
    print("highest 306+",highest)
    with PADS.open("w") as out:
        for _, line in sorted(best.values()):
            print(line.strip())
            b, i, stick, t = map(int, line.split()[:4])
            path = controls(b, i, stick)
            print(line.strip(), "|", *(v for pad in path for v in pad), file=out)


def targets():
    with (HERE.parent/"even-1189/finishes.csv").open() as f:
        goals = [(float(r["start_x"]),float(r["start_y"]),float(r["start_z"]))
                 for r in csv.DictReader(f) if r["A"] == "1" and r["pickup"]]
    assert len(goals) == 255
    return goals


def forward(movie):
    """Keep accelerating from the highest positive-speed 1541 case."""
    from bidirectional_forward import opening, run_suffix, CENTER
    from rory_bounces import aim
    src, suffix = next(line.split("|") for line in PADS.read_text().splitlines()
                       if line.split()[10]=="1541")
    t = int(src.split()[3])
    it = iter(map(int, suffix.split()))
    pads = list(zip(it,it,it))
    pads += [CENTER]*(t-3584-len(pads))
    goals = targets()
    for held in (True,False):
        g,s = opening(movie,held,"982")
        prev = list(run_suffix(g,s,held,3585,pads))[-1]
        for n in range(t+1,t+17):
            pad = aim(g,0)
            q = next(run_suffix(g,s,held,n,[pad]))
            gap = min(hypot(q["x"]-x,q["z"]-z) for x,y,z in goals)
            print(held,n,pad,q["action"],q["speed"],q["yaw"],q["x"],q["y"],q["z"],
                  hypot(q["x"]-prev["x"],q["z"]-prev["z"]),gap)
            prev = q


def replay(movie):
    import bidirectional_forward as fw
    from controller_starts import CENTER
    from controller_transitions import alternatives
    goals = targets()
    for held in (True, False):
        total = Counter()
        for line in PADS.read_text().splitlines():
            src, suffix = line.split("|")
            raw = src.split()
            bank, i, stick, t = map(int, raw[:4])
            floor = int(raw[10])
            it = iter(map(int, suffix.split()))
            path = list(zip(it,it,it))
            path += [CENTER]*(t+1-3584-len(path))
            g,s = fw.opening(movie, held, "982")
            saves, rows = {}, {}
            for p in fw.run_suffix(g,s,held,3585,path):
                j = p["sample"]
                if j >= t-4:
                    saves[j], rows[j] = g.save_state(), p
            if t not in rows:
                print("left level early",held,bank,i)
                continue
            p = rows[t]
            actual = [p[k] for k in ("x","y","z","speed","yaw","floor")]
            match = all(abs(u-float(v)) < .001 for u,v in zip(actual,raw[4:10]))
            gap = min(hypot(p["x"]-x,p["z"]-z) for x,y,z in goals)
            print(held, floor, i, t, match, p["action"], *actual, "XZ",round(gap,2),flush=True)
            total["endpoints"] += 1
            total["matches"] += match
            for base in range(t-4,t+2):
                if base not in saves:
                    continue
                for _, _, seq in alternatives(CENTER):
                    g.load_state(saves[base])
                    total["branches"] += 1
                    branch = list(fw.run_suffix(g,s,held,base+1,seq+[CENTER]*(45-len(seq))))
                    for label in ("box","pickup"):
                        total[label] += any(label in q["events"] for q in branch)
                    air = next((q for q in branch if q["action"]=="butt slide air"), None)
                    if air:
                        total["air slides"] += 1
                        print("slide",held,floor,i,base,seq,air["sample"],air["floor"],
                              air["y"],air["speed"],air["yaw"],flush=True)
                    same = next((q for q in branch if q["sample"]==t), None)
                    if same:
                        total["attempts through drop"] += 1
                        total["different drop"] += any(same[k]!=p[k] for k in
                            ("action","x","y","z","speed","yaw","floor"))
                    land = next((q for q in branch if q["sample"]>t and "air" not in q["events"]), None)
                    if land:
                        total["ground:"+land["action"]] += 1
                        total["ground at 298+"] += abs(land["speed"])>=298
        print("summary", held, total, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", nargs="?", type=Path)
    ap.add_argument("--select", action="store_true")
    ap.add_argument("--forward", action="store_true")
    args = ap.parse_args()
    if args.select:
        select()
    if args.movie:
        (forward if args.forward else replay)(args.movie)
