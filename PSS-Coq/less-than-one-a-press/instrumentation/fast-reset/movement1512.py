"""Controller-only comparisons for 1512 and the 1184 turn in JP."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_observe import observe
from controller_starts import CENTER, _driver, tick
from controller_transitions import original_alternatives as alternatives, MOTION, ORIGINAL_WIDTH as WIDTH
from front1191 import routes
from yaw1512 import replay_inputs

FIRST, LAST = 3601, 3700
GOALS = {
    1: (3678, 1512, 312.3839416503906, -4196),
    9043: (3679, 1512, 310.61419677734375, -4196),
    14485: (3674, 1509, 316.58746337890625, 8508),
}


def paths():
    one, close = replay_inputs(_driver()["S"]["paths"]()["fast44"])
    return {1: one, 9043: close, 14485: routes()["direct"]}


def advance(g, s, pad, held):
    try:
        tick(g, pad, held)
    except AssertionError:
        if g.read("gCurrLevelNum") == 27:
            raise
        return None
    if g.read("gCurrentArea").is_null():
        return None
    return observe(g, s)


def in_goal(row, p):
    if row == 14485:
        return (hypot(p["x"]-1221.522, p["z"]+5667.026) <= 1 and
                abs(p["speed"]-316.587463) < .001 and -14032 <= p["yaw"] <= -14017)
    return (hypot(p["x"]-1828.857178, p["z"]+4838.272461) <= 1 and
            abs(p["speed"]-320.642700) < .001 and p["yaw"] == -20696)


def baseline(g, s, held, row):
    pads = dict(enumerate(paths()[row], 3585))
    original = {}
    states = {}
    for i in range(3585, LAST+1):
        if i >= FIRST:
            states[i] = g.save_state()
        p = advance(g, s, pads.get(i, CENTER), held)
        assert p is not None and "pair" not in p["events"]
        original[i] = p
    target, floor, speed, yaw = GOALS[row]
    p = original[target]
    assert (p["floor"],p["speed"],p["yaw"]) == (floor,speed,yaw)
    return pads, original, states


def compare(movie, row, held):
    g, s = _driver()["S"]["start"](movie, held)
    pads, original, states = baseline(g,s,held,row)
    counts = Counter()
    late = {}
    actions = Counter()
    target = GOALS[row][0]
    for start in range(FIRST,3685):
        for family, label, seq in alternatives(pads.get(start, CENTER)):
            g.load_state(states[start])
            changed = set()
            prev = original[start-1]
            for t in range(start,LAST+1):
                pad = seq[t-start] if t-start < len(seq) else pads.get(t,CENTER)
                p = advance(g,s,pad,held)
                if p is None:
                    changed.add("exit")
                    break
                if p["act"] != original[t]["act"]:
                    changed.add("action")
                    if p["act"] != prev["act"] and abs(p["speed"]) >= 306:
                        actions[p["action"]] += 1
                if any(p[k] != original[t][k] for k in MOTION):
                    changed.add("motion")
                    if t == target:
                        changed.add("atTarget")
                    if abs(p["speed"]) >= 306 and hypot(p["x"]-prev["x"],p["z"]-prev["z"]) >= 306:
                        changed.add("changedFast")
                if in_goal(row,p):
                    changed.add("goal")
                for name in ("pair","box","child","pickup"):
                    if name in p["events"]:
                        changed.add(name)
                prev = p
            if "pair" in changed or "goal" in changed:
                print("candidate",row,held,start,family,label,seq,changed,flush=True)
            counts["attempts"] += 1
            counts.update(changed)
            for k in changed:
                late[k] = start
            if "motion" in changed and start >= 3584+len(pads):
                print("late",start,family,label,prev["speed"],flush=True)
    assert counts["attempts"] == WIDTH*(3685-FIRST)
    print(row,held,"attempts",sorted(counts.items()),"latest",sorted(late.items()),
          "fast entries",actions.most_common(),flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("row",type=int,choices=GOALS)
    args = parser.parse_args()
    for held in (True, False):
        compare(args.movie,args.row,held)


if __name__ == "__main__":
    main()
