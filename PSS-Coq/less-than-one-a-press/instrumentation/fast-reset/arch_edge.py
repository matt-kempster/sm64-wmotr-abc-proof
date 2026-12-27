"""Immediate slide departures on JP, using only the controller after entry."""
import argparse
from collections import Counter
import csv
from itertools import groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from arch_restart import step, turn, GOAL, FIELDS
from controller_observe import observe
from controller_starts import tick
from controller_transitions import alternatives
from rory_arch import archpad, charged, B, check_a
from rory_bounces import aim
from rory_landing import steer

# B poll, stick, two relative air angles with inclusive switch, ground angle
# relative to stored slideYaw, landing age, floor and speed after one more poll.
CASES = {
    "chain": (2032, 111, 46, 32146, 5, 15939, 0, 36, 985, 209.18788146972656),
    "speed": (2076, 111, -46, 29645, 7, 15508, 0, 35, 977, 209.4775390625),
    "full": (2103, 100, -67, 29804, 7, 16375, 0, 35, 977, 207.32492065429688),
    "outside": (2103, 0, 120, 58176, 17, 512, 0, 20, 1169, 269.449),
}


# Identical opening through the immediate launch, followed by gentler steering.
CASES["carry"] = CASES["chain"]


def schedule(g, name, p, i):
    _, x, y, first, through, second, rel, landing, _, _ = CASES[name]
    if i == 0:
        return B, x, y
    if i <= landing:
        return aim(g, first if i <= through else second)
    j = i-landing-1
    if not j:
        return steer(g.read("gMarioState.slideYaw")+rel, p["cam"])
    if name == "carry":
        if j <= 41:
            return aim(g,8200) if p["yaw"] < -400 else turn(g,0)
        return aim(g,12288 if j <= 67 else 16384)
    if name != "chain":
        return aim(g, 16384 if p["yaw"] < 0 else 0)
    if j <= 22:
        return aim(g, 9728)
    if j <= 40:
        return turn(g, 1248)
    return aim(g, 4096 if j <= 57 else 16384)


def replay(movie, name, writer):
    n, *_, landing, floor, speed = CASES[name]
    launch = landing + 1
    end = launch + {"chain": 74, "carry": 84, "outside": 8}.get(name, 40)
    controls = []
    release_after = launch if name == "outside" else launch+15
    for history in ("held", "release", "up"):
        g, s = charged(movie, history != "up", n)
        branch, rows = {}, []
        p = None
        for i in range(end+1):
            if history == "held":
                controls.append(schedule(g, name, p, i))
                if name == "chain" and i-launch in (-2,-1,0,1,14,15,16,39,40,41,56,57):
                    branch[i] = g.save_state()
            held = history == "held" or (history == "release" and i <= release_after)
            p = step(g, s, controls[i], held)
            assert GOAL.isdisjoint(p["events"])
            if writer:
                writer.writerow([name, history, n+i, *controls[i], int(held),
                                 *(p[k] for k in FIELDS)])
            rows.append(p)
        hit, off = rows[landing:launch+1]
        assert hit["action"] == "butt slide" and hit["floor"] == floor
        assert hit["timer"] == hit["state"] == 0
        assert off["action"] == "butt slide air" and off["timer"] == off["state"] == 0
        assert abs(off["speed"]-speed) < .001 and off["vy"] == 0
        assert abs((off["slideX"]**2 + off["slideZ"]**2)**.5 - 100) < .001
        print(name,history,n+launch,"launch",off["speed"],off["yaw"],off["floor"])
        print("changes", [(n+i, p["action"], p["floor"], round(p["speed"],3),
                           round(p["vy"],3), round(p["z"],2)) for i,p in enumerate(rows)
              if i >= launch and (i==end or p["action"] != rows[i-1]["action"]
                                  or p["vy"]>0 and p["vy"]>rows[i-1]["vy"])])
        if name != "outside":
            bounce = rows[launch+15]
            assert bounce["floor"] == 1585 and bounce["vy"] == 30
            assert bounce["timer"] == 15 and bounce["state"] == 1
            assert rows[launch+16]["vy"] == (26 if history == "held" else 7.5)
        if history == "held" and name == "carry":
            flight = rows[launch:launch+42]
            low = min(p["speed"] for p in flight)
            assert low == 202.03640747070312
            assert flight[-1]["action"] == "butt slide" and flight[-1]["floor"] == 1783
            assert flight[-1]["speed"] == 204.4361114501953
            assert rows[launch+67]["action"] == "butt slide air"
            assert rows[launch+67]["timer"] == rows[launch+67]["state"] == 0
            assert rows[launch+75]["vy"] == 16 and rows[launch+75]["floor"] == 1788
            print("carry minimum",low)
        if branch:
            assert rows[launch+40]["floor"] == 1783
            assert rows[launch+57]["timer"] == rows[launch+57]["state"] == 0
            assert rows[launch+57]["action"] == "butt slide air"
            assert rows[launch+65]["vy"] == 16 and rows[launch+65]["floor"] == 1794
            compare(g, s, branch, controls)


def compare(g, s, branch, controls):
    events, actions = Counter(), Counter()
    for start, checkpoint in branch.items():
        for _, _, seq in alternatives(controls[start]):
            g.load_state(checkpoint)
            for i in range(start, min(start+16, len(controls))):
                k = i-start
                p = step(g, s, seq[k] if k < len(seq) else controls[i], True)
                events.update(GOAL.intersection(p["events"]))
            actions[p["action"]] += 1
            if p["action"] == "freefall":
                assert p["floor"] == 1653
                for _ in range(2):
                    p = step(g, s, aim(g, 16384), True)
                    if p["action"] != "freefall":
                        break
                assert p["action"] == "backward air kb" and p["floor"] == 1653
    print("16-poll alternatives", actions, events)
    assert sum(actions.values()) == 360 and not events


def screen(movie, path):
    # Select high speeds, late releases and uncommon receiving floors.
    data = [line.split() for line in path.read_text().splitlines()]
    def top(records, n):
        return sorted(records, key=lambda row:float(row[14]), reverse=True)[:n]

    selected = (top(data,160) + top([r for r in data if r[0]=="2103"],25)
                + [r for r in data if r[10]!="1427"])
    plans = sorted(set(tuple(map(int,r[:7])) for r in selected))
    now = plans[0][0]
    g, s = charged(movie, True, now)
    successes, modes = Counter(), Counter()
    confirmed = []
    best = ()
    for n, group in groupby(plans, lambda row: row[0]):
        while now < n:
            tick(g, archpad(now), True)
            check_a(g, True)
            now += 1
        checkpoint = g.save_state()
        for plan in group:
            _, x, y, first, through, second, rel = plan
            g.load_state(checkpoint)
            p = step(g, s, (B,x,y), True)
            assert p["action"] == "butt slide air"
            for i in range(1,39):
                tick(g, aim(g, first if i <= through else second), True)
                if g.read("gMarioState.action") != p["act"]:
                    break
            hit = observe(g, s)
            if hit["action"] != "butt slide":
                continue
            q = step(g,s,steer(g.read("gMarioState.slideYaw")+rel,hit["cam"]),True)
            if q["act"] != p["act"] or q["speed"] <= 200 or q["timer"] or q["state"]:
                continue
            successes[hit["floor"]] += 1
            assert q["vy"] == 0
            confirmed.append((*plan, i, hit["floor"], q["x"], q["y"], q["z"],
                              q["speed"], q["yaw"], q["floor"]))
            best = max(best, (q["speed"],plan))
            bounce = None
            for _ in range(54):
                tick(g, aim(g,16384 if g.read("gMarioState.faceAngle[1]") < 0 else 0), True)
                if g.read("gMarioState.action") != p["act"]:
                    break
                if bounce is None and g.read("gMarioState.actionState"):
                    bounce = s.get(g.read("gMarioState.floor"))
            end = observe(g,s)
            modes[bounce,end["action"],end["floor"]] += 1
        g.load_state(checkpoint)
    print("screen",len(data),len(plans),successes,best,modes)
    assert len(plans)==222 and sum(successes.values())==186
    assert best[0]==CASES["speed"][-1]
    return confirmed


def run(opt, writer):
    if writer:
        writer.writerow(["route","A","poll","buttonsWithoutA","stickX","stickY","held",*FIELDS])
    if opt.screen:
        screen(opt.movie, opt.screen)
    for name in CASES:
        replay(opt.movie, name, writer)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--csv", type=Path)
    ap.add_argument("--screen", type=Path)
    args = ap.parse_args()
    if args.csv:
        with args.csv.open("w", newline="") as f:
            run(args, csv.writer(f))
    else:
        run(args, None)
