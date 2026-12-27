"""Late changes on the JP controller approach to 1509. A is fixed per replay.

Use Kieran's opening, the ordinary PSS warp and controller pads from then on.
nim identified T11. No target coordinates or directions are supplied to Mario.
"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bidirectional_forward as fw
from controller_starts import tick, CENTER, B, Z, UP
from controller_transitions import alternatives, MOTION

ROOT = Path("build/pss-tyler")
OUT = ROOT / "late1509"
GOAL = (1221.5218505859375, -2347.37841796875, -5667.02587890625, 316.58746337890625)
KEYS = MOTION + ("action", "request", "first", "wall", "events")
LATE = (3672, 3673, 3674)


def save(name, result):
    OUT.mkdir(exist_ok=True)
    (OUT / (name + ".json")).write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")


def base(movie, held):
    route = next(r for r in json.loads(fw.OUT.read_bytes())["routes"]
                 if r["id"] == "direct-14485-" + ("held" if held else "up"))
    rows = {p["sample"]:p for p in route["rows"]}
    assert tuple(rows[3674][k] for k in ("x", "y", "z", "speed")) == GOAL
    assert all(rows[t]["yaw"] == 8508 and rows[t]["first"] and rows[t]["request"]
               and rows[t]["action"] == "decelerating" for t in (3671, *LATE))
    g, s = fw.restore(movie, route, 3671)
    return g, s, rows


def direct(movie, held, mode):
    g, s, rows = base(movie, held)
    stats = Counter()
    side = "held" if held else "up"

    def check(n, pad):
        tick(g, pad, held)
        assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
        assert bool(g.read("gMarioState.controller.buttonDown") & 0x8000) == held
        p = fw.observe(g, s)
        changed = [k for k in KEYS if p[k] != rows[n][k]]
        stats[n] += 1
        if changed:
            raise AssertionError((n, pad, changed, p))
        if p["cam"] != rows[n]["cam"]:
            stats["camera_yaw_changed"] += 1
        if p["neutral"] != rows[n]["neutral"]:
            stats["neutral_changed"] += 1
        return p

    if mode == "sequence":
        # Press, release, press again, or switch buttons and stick in any order.
        pads = [(buttons | cu, x, y) for buttons, cu, (x,y) in product(
            (0, B, Z, B|Z), (0, UP), ((0,0), (8,0), (-120,0), (120,0)))]
        def walk(n):
            root = g.save_state()
            for pad in pads:
                g.load_state(root)
                check(n, pad)
                if n < 3674:
                    walk(n+1)
        walk(3672)
    elif mode == "camera":
        # Actual button changes across consecutive polls, including R and C.
        root = g.save_state()
        endpoint = Counter()
        largest = 0
        example = None
        for b,c,xy,sequence in product((0,B,Z,B|Z), range(64),
                                        ((0,0),(8,0),(-120,0),(120,0)),
                                        ((1,1,1),(1,0,1),(1,0,0))):
            g.load_state(root)
            pads = []
            for n,pressed in zip(LATE,sequence):
                pad = ((b|c) if pressed else 0,*xy)
                p = check(n,pad)
                pads.append(pad)
            endpoint[p["cam"]] += 1
            change = (p["cam"] - rows[3674]["cam"] + 32768)%65536-32768
            if abs(change)>largest:
                largest = abs(change)
                example = dict(pads=pads, camera=p["cam"], centered=rows[3674]["cam"],
                               change=change, yaw=p["yaw"], speed=p["speed"])
        save("cameras-"+side, dict(camera=endpoint,example=example))
        print(side, len(endpoint), endpoint[rows[3674]["cam"]], example, flush=True)
    else:
        for n in LATE:
            cp = g.save_state()
            if mode == "sticks":
                tests = ((0,x,y) for x,y in product(range(-128,128), repeat=2))
            else:
                tests = ((b|c,x,y) for b,c,x,y in product(
                    (0,B,Z,B|Z), range(64), (-120,0,120), (-120,0,120)))
            for pad in tests:
                g.load_state(cp)
                check(n,pad)
            g.load_state(cp)
            tick(g,CENTER,held)
            print(side, mode, n, stats, flush=True)
    # A motion difference raises in check() before any summary is written.
    save(mode+"-"+side, dict(tested=stats, differences=[]))
    print(side, mode, stats, flush=True)


def schedule(drop):
    from access1181 import A
    from approach975 import sources
    from controller_starts import MOVE
    key,name,*columns = drop["seed"]
    file = drop["file"]
    i,a,b,c,d,_ = map(int, columns)
    if file == "air1044/starts":
        assert key == "32418"
        return sources()["air32418"]
    if file == "angled-downhill/gen.starts":
        return A["prefix"](name,c,i) + [(UP,a,b), MOVE]
    if file == "walk1205/other":
        pads = A["prefix"]("side",0,3625)
        pads[17:19] = [(0,i,a),(0,b,c)]
        row = (ROOT/file).read_text().splitlines()[int(key)-1].split()
        assert row[:8] == drop["seed"]
        x,y,u,v = map(int,row[-4:])
        return pads + [(0,x,y),(UP,u,v), MOVE]
    if file == "walk1205/aim":
        pads = A["prefix"](name,0,3626)
        pads[18] = (0,i,a)
        pads[19] = (b,*pads[19][1:])
        return pads + [(UP,c,d), MOVE]
    if file == "late-branches/short":
        pads = A["prefix"]("short",0,3626)
    else:
        assert file in ("access1181/fresh","join1041/fresh","angled-downhill/all.starts")
        pads = A["prefix"](name[:-1],int(name[-1]),3626)
        if file == "angled-downhill/all.starts":
            a,b,c,d = c,d,a,b
    pads[i-3585] = (0,a,b)
    return pads + [(UP,c,d), MOVE]


def nearby(movie):
    from approach975 import archive
    drops = json.loads((OUT/"drops.json").read_bytes())
    data = json.loads(fw.OUT.read_bytes())
    keep = {0, next(i for i,d in enumerate(drops) if d["start"]["speed"]>0),
            min(range(len(drops)),key=lambda i:drops[i]["d"])}
    saved = []
    records = []
    for held in (True,False):
        g,s = fw.opening(movie,held,"982")
        root = g.save_state()
        base_route = next(r for r in data["routes"] if r["held"]==held and r["source"]=="982")
        stats = Counter()
        for i,drop in enumerate(drops):
            g.load_state(root)
            t = drop["sample"]
            pads = schedule(drop)
            pads += [CENTER]*(t-3584-len(pads))
            prefix = list(fw.run_suffix(g,s,held,3585,pads))
            p = prefix[-1]
            assert (p["sample"]==t and p["action"]=="freefall" and
                    all(p[k]==v for k,v in drop["start"].items())), (drop,p)
            stats["verified"] += 1
            cp = g.save_state()
            for label,side,seq in [("Original","center",[]),*alternatives(CENTER)]:
                g.load_state(cp)
                trial = seq + [CENTER] * (3-len(seq))
                # Three updates cover the last ten quarters, even allowing
                # the first poll of the first partial update to vary.
                suffix = list(fw.run_suffix(g,s,held,t+1,trial[:3]))
                stats["tested"] += 1
                changes = set()
                for obs in suffix:
                    if "air" not in obs["events"]:
                        changes.add("land")
                    if obs["floor"] == 1509:
                        changes.add("over1509")
                    if obs["yaw"] != p["yaw"]:
                        changes.add("changeYaw")
                    if abs(obs["speed"]) >= 306:
                        changes.add("fast")
                    if abs(obs["x"]-GOAL[0])<=0.25 and abs(obs["z"]-GOAL[2])<=0.25:
                        changes.add("insideXZ")
                    if not obs["first"] and not obs["request"]:
                        changes.add("unlocked")
                    changes.update(set(obs["events"]) & {"pair","box","child","pickup"})
                stats.update(changes)
                records.append(dict(i=i,held=held,trial=label,direction=side,pads=trial[:3],
                                    tags=sorted(changes),rows=len(suffix)))
                if label=="Original" and i in keep:
                    cont = list(fw.run_suffix(g,s,held,t+4,[CENTER]*21))
                    rows = prefix+suffix+cont
                    q = archive(data,base_route,pads+[CENTER]*(len(suffix)+len(cont)),rows,str(i))
                    q["id"] = "late1509-"+drop["seed"][0]+("-held" if held else "-up")
                    saved.append(q)
                    print(q["id"], t, drop["start"], flush=True)
        print(held,stats, flush=True)
    save("trials",records)
    exported = dict(schema=1,openings={k:v for k,v in data["openings"].items() if k.startswith("982-")},
                    routes=saved)
    save("continued",exported)
    fw.validate(movie,json.loads((OUT/"continued.json").read_bytes()))
    print(len(saved), "saved replays validated", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("mode", choices=("sequence", "buttons", "sticks", "nearby", "camera"))
    args = parser.parse_args()
    if args.mode == "nearby":
        nearby(args.movie)
    else:
        for a in (True, False):
            direct(args.movie, a, args.mode)
