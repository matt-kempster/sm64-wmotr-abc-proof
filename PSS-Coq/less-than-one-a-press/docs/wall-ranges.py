"""PSS wall atlas. Keep JP traces, ordinary angular limits and projections separate."""
import argparse
from collections import Counter, defaultdict
import csv
from functools import lru_cache
from itertools import chain, groupby
import json
from math import atan2, pi, hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
base = runpy.run_path(str(HERE/"wall-orders.py"))
costs = runpy.run_path(str(HERE/"yaw-costs.py"))
wrap, turn = costs["wrap"], costs["turn"]
OUT = base["OUT"]/"wall-ranges"
TARGET = -14033
X, Z = 1889.3065185546875, -5819.15185546875
EXITS = (TARGET, -14096, -14322, -13916)
DOMAIN = range(-32768, 32768)


def heading(vx, vz):
    # A display measurement. This is not a call to the game's atan2s.
    return wrap(round(atan2(vx, vz)*32768/pi)) if vx or vz else None


def aligned(yaw, negative):
    return wrap((yaw & ~15) + 32768*negative)


def intervals(values, step=1):
    runs = []
    for h in sorted(set(values)):
        if runs and h == runs[-1][1]+step:
            runs[-1][1] = h
        else:
            runs.append([h, h])
    return runs


def fmt(runs):
    return " ".join(str(a) if a == b else f"{a}..{b}" for a,b in runs)


@lru_cache(None)
def ordinary(n):
    # The guard is symmetric under reflection. Its input and output domains agree.
    face = []
    for a,b in ((-10921,10921),(21846,43690)):
        lo, hi = wrap(n+a), wrap(n+b)
        face.extend([[lo,hi]] if lo <= hi else [[lo,32767],[-32768,hi]])
    assert sum(b-a+1 for a,b in face) == 43688
    bins = [h for a,b in face for h in range(a & ~15,b+1,16)]
    return [sorted(face), intervals(bins,16), intervals((aligned(h,True) for h in bins),16)]


def trace_rows(walls):
    """Use the previous completed sample as context, never as an impact measurement."""
    pushes, turns, events = defaultdict(list), defaultdict(list), Counter()
    traces = {}
    with (OUT/"replays.csv").open(newline="", encoding="utf8") as src, \
            (OUT/"transitions.csv").open("w", newline="", encoding="utf8") as dest:
        output = csv.writer(dest)
        reader = csv.DictReader(src)
        output.writerow([*reader.fieldnames, "previous_yaw", "previous_speed", "previous_action",
                         "previous_heading", "heading", "displacement_heading", "turn_match"])
        for name, group in groupby(reader, lambda row: row["route"]):
            assert name not in traces
            path = traces[name] = []
            prev = None
            for row in group:
                t, h, held = (int(row[k]) for k in ("t","yaw","held"))
                x, y, z, vx, vz, s = (float(row[k]) for k in ("x","y","z","vx","vz","speed"))
                a, final = row["action"], int(row["wall"] or 0)
                ids = list(map(int, row["pushes"].split()))
                pad = [int(row[k]) for k in ("buttons","sx","sy")]
                assert held == int(name.endswith("-held")) and not pad[0] & 0x8000
                v = heading(vx,vz)
                if prev is not None:
                    pt, px, pz, ph, ps, pa, pv = prev
                    assert pt+1 == t and set(ids) <= walls.keys()
                    move = heading(x-px,z-pz)
                    # A compatible observation is not proof of the ground-step branch.
                    match = (final in ids and a == pa == "decelerating" and ps*s < 0
                             and turn(ph,walls[final][0]) == h)
                    if match:
                        assert v == aligned(h,s < 0)
                        turns[final].append((h,s,name,t))
                    for k in set(ids):
                        pushes[k].append((h,v,s,name,t))
                    events.update(row["events"].split())
                    output.writerow([*row.values(), ph, ps, pa, pv, v, move, final if match else ""])
                    path.append([t, ids, final if match else 0, a, s, h, v, move, x, y, z,
                                 int(row["floor"] or 0), ph, pv, ps, pa, *pad, row["events"]])
                prev = t,x,z,h,s,a,v
    print("JP segments", len(traces), "updates", sum(map(len,traces.values())), "push walls",
          len(pushes), "turn walls", len(turns), "events", dict(events))
    return traces, pushes, turns


def atlas(walls, pushes, turns):
    with (OUT/"walls.csv").open("w", newline="", encoding="utf8") as f:
        dst = csv.writer(f)
        dst.writerow(["wall","normal","ordinary_yaw","aligned_positive_step16",
                      "aligned_negative_step16","JP_push_updates","JP_paired_yaw_heading",
                      "JP_turn_matches","JP_turn_yaws","JP_turn_peak_abs_speed"])
        for k,(n,*_) in sorted(walls.items()):
            p, t = pushes.get(k,()), turns.get(k,())
            dst.writerow([k,wrap(n),*map(fmt,ordinary(n)),len(p),len({a[:2] for a in p if a[1] is not None}),
                          len(t),fmt(intervals(a[0] for a in t)),max((abs(a[1]) for a in t),default="")])
    return {k:[wrap(r[0]),*ordinary(r[0])] for k,r in walls.items()}


def diagnose(walls, order, h):
    for j in reversed(range(len(order))):
        h = turn(h,walls[order[j]][0])
        if h is None:
            return {"block":j}
    return {"entry":h}


def screen(walls, order):
    # Reverse all possible final yaws. All turns are required. Glances are not turns.
    ns = [walls[k][0] for k in reversed(order)]
    legal = []
    for h in DOMAIN:
        a = h
        for n in ns:
            a = turn(a,n)
            if a is None:
                break
        else:
            legal.append(h)
    return intervals(legal)


def projections(walls):
    """Consume only intact ordered rows. Check their source, turn signs and angles."""
    groups = defaultdict(list)
    starts = [base["OUT"]/"bend1200"/part for part in ("bank","aim")]
    stats = Counter()
    with starts[0].open() as bank, starts[1].open() as aim, (OUT/"turns").open() as records:
        for start, line in zip(chain(bank,aim), records, strict=True):
            batch, idx, t, x, y, z, s, h, floor = start.split()
            b, i, *events = line.split()
            assert (batch,idx) == (b,i)
            t, s, h = int(t), float(s), int(h)
            stats["starts"] += 1
            order = []
            for item in events:
                if item == "pair":
                    stats["pair"] += 1
                    continue
                k, time, angle, speed, x, y, z, floor = item.split(",")
                k, time, angle, speed = int(k), int(time), int(angle), float(speed)
                assert turn(h,walls[k][0]) == angle and t < time and s*speed < 0
                assert abs(abs(s)-abs(speed)-(time-t)) < .001
                t,s,h = time,speed,angle
                order.append(k)
                if k == 1189:
                    stats["turns"] += 1
                    stats["positive" if s>0 else "negative"] += 1
                    groups[tuple(order),s<0].append(dict(batch=int(b), row=int(i), t=t, yaw=h,
                        speed=s, x=float(x), y=float(y), z=float(z), floor=int(floor),
                        distance=hypot(float(x)-X,float(z)-Z)))
    output = []
    for (order, negative), rows in sorted(groups.items(), key=lambda item:-len(item[1])):
        targets = [wrap(h+32768*negative) for h in EXITS]
        ranges = screen(walls,order)
        assert all(any(lo<=r["yaw"]<=hi for lo,hi in ranges) for r in rows)
        output.append(dict(order=order, negative=negative, count=len(rows), ranges=ranges,
            observed=intervals(r["yaw"] for r in rows),
            nearest=min(rows,key=lambda r:(abs(wrap(r["yaw"]-targets[0])),-abs(r["speed"]))),
            fastest=max(rows,key=lambda r:abs(r["speed"])), closest=min(rows,key=lambda r:r["distance"]),
            goals={h: diagnose(walls,order,h) for h in targets}))
    print("Static", dict(stats), "orders",len(groups))
    for h in EXITS:
        for negative in (False,True):
            target = wrap(h+32768*negative)
            rows = [r for r in output if r["negative"] == negative]
            exact = sum("entry" in r["goals"][target] for r in rows)
            same_bin = sum(any(lo <= (target | 15) and hi >= (target & ~15)
                               for lo,hi in r["ranges"]) for r in rows)
            print(target, "unblocked orders", exact, "same bin", same_bin, "of",len(rows))
    (OUT/"orders.json").write_text(json.dumps(output, indent=2), encoding="utf8")
    return output


def ray_box(p, vertices):
    """First shortcut leg only. Ignore intervening pushes and height."""
    lo, hi = 0, float("inf")
    for key, axis in (("x",0), ("z",2)):
        pos, v = float(p[key]), float(p["v"+key])
        a = min(t[axis] for t in vertices)-100-pos
        b = max(t[axis] for t in vertices)+100-pos
        if v == 0:
            if not a <= 0 <= b:
                return False
        else:
            lo, hi = max(lo,min(a/v,b/v)), min(hi,max(a/v,b/v))
    return lo <= hi


def shortcuts(walls):
    """Test removing one even block of internal turns from each JP positive exit."""
    mesh = base["read_mesh"]()
    with (OUT/"transitions.csv").open(newline="", encoding="utf8") as src, \
            (OUT/"shortcuts.csv").open("w", newline="", encoding="utf8") as out:
        writer = csv.writer(out)
        writer.writerow(["route","exit_t","from_t","from_wall","speed","skipped","remaining_turns",
                         "ordinary_exit","gap","first_ray_near_wall"])
        tested, valid, near = 0, [], []
        for name,group in groupby(csv.DictReader(src),lambda row: row["route"]):
            if not name.endswith("-held"):
                continue
            steps = []
            for row in group:
                if row["turn_match"]:
                    steps.append(row)
                elif (row["previous_action"] != "decelerating" or row["action"] != "decelerating"
                      or row["previous_yaw"] != row["yaw"]
                      or float(row["speed"])*float(row["previous_speed"]) <= 0):
                    steps.clear()
                if row["turn_match"] != "1189" or float(row["speed"]) <= 0:
                    continue
                for i,p in enumerate(steps):
                    for j in range(i+3,len(steps),2):
                        tested += 1
                        tail = [int(q["turn_match"]) for q in steps[j:]]
                        h = costs["reflect"](int(p["yaw"]),[walls[k][0] for k in tail])
                        if h is None:
                            continue
                        gap = abs(wrap(h-TARGET))
                        ok = ray_box(p,mesh[tail[0]][4])
                        valid.append(gap)
                        if ok:
                            near.append(gap)
                        writer.writerow([name,row["t"],p["t"],p["turn_match"],p["speed"],j-i-1,
                                         " ".join(map(str,tail)),h,gap,int(ok)])
    print("Deletion trials",tested,"ordinary",len(valid),"best gap",min(valid,default=None),
          "first ray",len(near),"best gap",min(near,default=None))


def build(project):
    walls = base["read_table"]()
    traces, pushes, turns = trace_rows(walls)
    table = atlas(walls,pushes,turns)
    shortcuts(walls)
    orders = projections(walls) if project else []
    data = dict(walls=table, traces=traces, orders=orders, angles=costs["arctan_outputs"]())
    page = (HERE/"wall-ranges.html").read_text(encoding="utf8")
    page = page.replace("__DATA__", json.dumps(data,separators=(",",":"),allow_nan=False).replace("<","\\u003c"))
    page = page.replace("__LOGIC__", (HERE/"wall-ranges.js").read_text(encoding="utf8"))
    (OUT/"index.html").write_text(page,encoding="utf8")
    print("Wrote",OUT)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--projections", action="store_true", help="include the bend1200 road catalog")
    build(parser.parse_args().projections)
