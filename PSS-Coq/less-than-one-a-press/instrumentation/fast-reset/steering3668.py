"""Repeat the actual 14485 approach with earlier changes of action and camera.

A fixed A history, from the PSS warp, per trial. Kieran supplied the
opening. nim found T11. The castle approach before the warp is prepared.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bidirectional_forward import OUT, encoded, restore, run_suffix, validate
from bidirectional_verify import finish, yaw_error
from controller_starts import UP, B, Z, MOVE, CENTER
from controller_transitions import MOTION, alternatives

DIR = Path("build/pss-tyler/steering3668")
GOAL = (-3053, -3038)
NEED = -322.58746337890625
FIRST, LAST = 3599, 3668


def tests(n, pads):
    for i, (group, label, seq) in enumerate(alternatives(pads[n])):
        yield "menu", i, group + " " + label, seq
    if 3606 <= n <= 3609:
        # C-left/right/down and R in combination with C-up and action buttons.
        # Compare an aimed stick, center and a hard side input. The second
        # poll drops the camera buttons and keeps the original down stick.
        cams = [0, 1, 2, 4, 16, 17, 18, 20]
        for i, (cam, up, act, xy) in enumerate(product(
                cams, (0, UP), (0, B, Z, B | Z), ((9, -31), (0, 0), (-120, 0), (120, 0)))):
            yield "camera", i, f"camera {cam} up {up} act {act} xy {xy}", [
                (cam | up | act, *xy), MOVE, CENTER, CENTER]


def subset(p):
    return {k:p[k] for k in ("sample", "x", "y", "z", "speed", "yaw", "action", "floor",
                              "request", "first", "neutral", "turn", "pushes", "vx", "vz")}


def classify(before, actual, base):
    changed = set()
    last = before
    for p in actual:
        n = p["sample"]
        if n <= 3674:
            ref = base[n]
            different = any(p[k] != ref[k] for k in MOTION)
            if p["action"] != ref["action"]:
                changed.add("action")
            if any(p[k] != ref[k] for k in ("first", "request")):
                changed.add("lock")
            if different:
                changed.add("motion")
                if abs(p["speed"]) >= 306 and hypot(p["x"]-last["x"],p["z"]-last["z"]) >= 306:
                    changed.add("fast")
            if n == 3668:
                if different:
                    changed.add("motion68")
                if p["yaw"] != ref["yaw"]:
                    changed.add("yaw68")
                    if abs(p["speed"]) >= -NEED:
                        changed.add("fastYaw68")
                    if p["speed"] == NEED:
                        changed.add("sameSpeedYaw68")
                if p["speed"] == NEED:
                    changed.add("sameSpeed68")
                    if yaw_error(p["yaw"], GOAL) == 0:
                        changed.add("aim68")
            if n == 3674 and different:
                changed.add("motion74")
        if (p["floor"] == 1509 and p["action"] == "decelerating" and
                abs(p["speed"]-316.58746337890625) <= 1e-5 and -14032 <= p["yaw"] <= -14017 and
                hypot(p["x"]-1221.5218505859375,p["z"]+5667.02587890625) <= .001 and
                abs(p["y"]+2347.37841796875) <= .001):
            changed.add("goal")
        for name in ("pair", "box", "child", "pickup"):
            if name in p["events"]:
                changed.add(name)
        last = p
    return sorted(changed)


def investigate(movie, data, held):
    side = "held" if held else "up"
    original = next(r for r in data["routes"] if r["id"] == "direct-14485-"+side)
    opening = data["openings"][original["opening"]]
    history = original["history"]
    pads = dict(enumerate(history["pads"], history["first"]))
    base = {p["sample"]:p for p in original["rows"]}
    assert (base[3668]["speed"],base[3668]["yaw"]) == (NEED,-2582)
    assert all(pads[i] == [0,0,0] for i in range(3609, 3675))
    counts = {}
    examples = []
    seen = set()
    extra = []
    for n in range(FIRST,LAST+1):
        g,s = restore(movie,original,n-1)
        state = g.save_state()
        prefix = history["pads"][:n-history["first"]]
        fixed = [pads[i] for i in range(n,3675)] + list(finish("direct1509"))
        for group, i, label, seq in tests(n,pads):
            g.load_state(state)
            schedule = seq + fixed[len(seq):]
            rows = list(run_suffix(g,s,held,n,schedule))
            tags = classify(base[n-1],rows,base)
            log = counts.setdefault(group,{}).setdefault(n,Counter())
            log.update(["tests",*tags])
            marks = {p["sample"]:p for p in rows}
            # Keep every intervention recipe, even when the motion is the same.
            result = dict(group=group, start=n, index=i, label=label, pads=seq,
                          tags=tags, last=rows[-1]["sample"] if rows else n-1,
                          turns=[[p["sample"],p["turn"]] for p in rows if p["turn"]],
                          events=[[p["sample"],p["events"]] for p in rows
                                  if {"pair","box","child","pickup"}.intersection(p["events"])],
                          at={k:subset(marks[k]) for k in (n,n+1,3608,3609,3668,3674) if k in marks})
            examples.append(result)
            if {"goal","aim68","pair","box","pickup"}.intersection(tags):
                print("check",side,group,n,i,tags,flush=True)
            p = marks.get(3668)
            if not p or ("motion68" not in tags or abs(p["speed"]) < 306):
                continue
            key = tuple(p[k] for k in ("x","y","z","speed","yaw","action","floor","request","first"))
            if key in seen:
                continue
            seen.add(key)
            samples = prefix + schedule[:len(rows)]
            report = f"steer-{n}-{group}-{i:03}-{side}"
            result["export"] = report
            extra.append(dict(id=report,source="982",held=held,controller=True,
                              opening=original["opening"], history=dict(first=history["first"],pads=samples),
                              padSHA256=sha256(encoded(opening["pads"]+samples,held)).hexdigest(),
                              rows=[base[j] for j in range(history["first"],n)]+rows, transitions=[],
                              exited=len(rows)<len(schedule)))
        if n in (3605,3609,3629,3649,3668):
            print("through",side,n,"exports",len(extra),flush=True)
    for group, windows in counts.items():
        totals = sum(windows.values(), Counter())
        print(side,group,totals,flush=True)
        print("latest",{k:max(n for n,v in windows.items() if v[k]) for k in totals},flush=True)
    record = dict(original=original["id"],windows=counts,results=examples)
    write(DIR/(side+".json"),record)
    return extra


def write(file, obj):
    file.write_text(json.dumps(obj,separators=(",",":"),allow_nan=False),encoding="utf8")


def all_sticks(movie,data,held):
    """Every signed stick pair on 3608, with the original button history."""
    from controller_starts import tick
    side = "held" if held else "up"
    original = next(r for r in data["routes"] if r["id"] == "direct-14485-"+side)
    g,s = restore(movie,original,3607)
    state = g.save_state()
    assert original["history"]["pads"][3608-original["history"]["first"]] == [0,0,-120]
    keys = ("action","forwardVel","faceAngle[1]","pos[0]","pos[1]","pos[2]","vel[0]","vel[1]","vel[2]")
    groups = {}
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(state)
        tick(g,(0,x,y),held)
        assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
        assert bool(g.read("gMarioState.controller.buttonDown") & 0x8000) == held
        result = tuple(g.read("gMarioState."+k) for k in keys)
        if result not in groups:
            groups[result] = dict(pad=[0,x,y],state=dict(zip(keys,result)),count=0)
        groups[result]["count"] += 1
    counts = Counter()
    for d in groups.values():
        g.load_state(state)
        samples = [d["pad"]] + [CENTER]*(3674-3608) + list(finish("direct1509"))
        actual = list(run_suffix(g,s,held,3608,samples))
        d["results"] = {p["sample"]:subset(p) for p in actual if p["sample"] in {3608,3609,3668,3674}}
        d["events"] = [[p["sample"],p["events"]] for p in actual
                       if {"pair","box","child","pickup"}.intersection(p["events"])]
        first = actual[0]
        counts[first["action"],first["yaw"],first["speed"]] += d["count"]
    print("3608",side,len(groups),"groups",counts.most_common(8),flush=True)
    write(DIR/("sticks-"+side+".json"),list(groups.values()))


def second_walk(movie,data,held,early):
    """Offset the extra walking cost before landing. Retain only JP states."""
    from controller_starts import tick
    side = "held" if held else "up"
    original = next(r for r in data["routes"] if r["id"] == "direct-14485-"+side)
    opening = data["openings"][original["opening"]]
    first = original["history"]["first"]
    base = {p["sample"]:p for p in original["rows"]}
    g,s = restore(movie,original,3601)
    root = g.save_state()
    goal = base[3603]["speed"] - (base[3607]["speed"] - base[3606]["speed"] - 1)
    entries = {}
    totals = Counter()
    nearest = None
    # Aim near the old air stick. Reuse the 3602 snapshot for each row.
    for dx in (() if early else range(-24,25)):
        p2 = (0,-32+dx,-106)
        g.load_state(root)
        tick(g,p2,held)
        state = g.save_state()
        for x,y in product(range(-75,76),range(-128,-74,4)):
            g.load_state(state)
            tick(g,(0,x,y),held)
            speed = g.read("gMarioState.forwardVel")
            totals["air"] += 1
            if nearest is None or abs(speed-goal) < nearest[0]:
                nearest = abs(speed-goal), [p2,(0,x,y)]
            if speed != goal:
                continue
            totals["equal"] += 1
            entries.setdefault(tuple(g.read("gMarioState.pos")), [p2,(0,x,y)])
        if len(entries) >= 6:
            break
    if early:
        landings = json.loads((DIR/("walk-"+side+".json")).read_text(encoding="utf8"))["landings"]
    else:
        print(side, "landing",goal,len(entries),totals,"nearest",nearest,flush=True)
        landings = list(entries.values()) or [nearest[1]]
        # Include the untouched landing to measure the actual cost of walking twice.
        landings.append([base[n]["pad"] for n in (3602,3603)])
    first_walk = 3606 if early else 3607
    name = "early" if early else "walk"
    turns = [(9,-31),(0,-120),(-120,0),(120,0),(-34,-128),(-7,-120),(13,-90),
             (15,-90),(17,-90),(19,-90),(21,-90),(23,-90),(25,-90),(27,-90),(29,-90)]
    trials,results,kept = [],[],[]
    seen = set()
    for land in landings:
        g.load_state(root)
        pads = land + [base[n]["pad"] for n in range(3604,first_walk)]
        rows = list(run_suffix(g,s,held,3602,pads))
        stand = g.save_state()
        for a,b in product(turns, repeat=2):
            g.load_state(stand)
            ending = [(0,*a),(UP,*b), MOVE]
            out = list(run_suffix(g,s,held,first_walk,ending))
            p = out[-1]
            trial = dict(pads=pads+ending,land=rows[1]["speed"],start=subset(out[0]),
                         walk=subset(out[1]),release=subset(p))
            trials.append(trial)
            totals["pairs"] += 1
            if out[0]["action"] == out[1]["action"] == "walking":
                totals["walk"] += 1
            if abs(p["speed"]) < 380:
                continue
            totals["fastRelease"] += 1
            if p["yaw"] != 0:
                totals["yaw"] += 1
            key = tuple(p[k] for k in ("x","y","z","speed","action","floor","yaw","request","first"))
            if key in seen:
                continue
            seen.add(key)
            cont = [CENTER]*(3674-p["sample"]) + list(finish("direct1509"))
            more = list(run_suffix(g,s,held,p["sample"]+1,cont))
            tags = classify(p,more,base)
            stem = "early" if early else "walking"
            report = f"{stem}-{len(results):04}-{side}"
            results.append(dict(id=report,pads=trial["pads"],tags=tags,turns=[
                (q["sample"],q["turn"]) for q in more if q["turn"]],
                at={q["sample"]:subset(q) for q in more if q["sample"] in (3668,3674)}))
            totals.update(tags)
            state68 = results[-1]["at"].get(3668)
            if not state68 or abs(state68["speed"]) < 306:
                continue
            samples = original["history"]["pads"][:3602-first] + trial["pads"] + cont[:len(more)]
            kept.append(dict(id=report,source="982",held=held,controller=True,
                             opening=original["opening"], history=dict(first=first,pads=samples),
                             padSHA256=sha256(encoded(opening["pads"]+samples,held)).hexdigest(),
                             rows=[base[j] for j in range(first,3602)]+rows+out+more, transitions=[],
                             exited=len(more)<len(cont)))
    print(side,"pairs",totals,"reps",len(results),"export",len(kept),flush=True)
    write(DIR/(name+"-"+side+".json"),dict(totals=totals,goal=goal,nearest=nearest,
                                         landings=landings,trials=trials,results=results))
    return kept


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sticks",action="store_true",help="Only vary the 3608 stick")
    mode.add_argument("--walk",action="store_true",help="Tune for two walks")
    mode.add_argument("--early",action="store_true",help="Use the --walk landings one sample earlier")
    args = parser.parse_args()
    data = json.loads(OUT.read_text(encoding="utf8"))
    DIR.mkdir(parents=True,exist_ok=True)
    if args.sticks:
        for held in (True,False):
            all_sticks(args.movie,data,held)
        return
    extra = []
    name = "early-" if args.early else "walk-" if args.walk else ""
    for held in (True,False):
        extra.extend(second_walk(args.movie,data,held,args.early) if name else investigate(args.movie,data,held))
    # Verify new histories in a separate replay from their saved raw pads.
    archive = DIR/(name+"new.json")
    write(archive,dict(schema=1,openings={k:v for k,v in data["openings"].items()
                                               if v["source"]=="982"},routes=extra))
    validate(args.movie,json.loads(archive.read_text(encoding="utf8")))
    data["routes"].extend(extra)
    write(DIR/(name+"forward.json"),data)
    print("Verified",len(extra),"new histories",flush=True)


if __name__ == "__main__":
    main()
