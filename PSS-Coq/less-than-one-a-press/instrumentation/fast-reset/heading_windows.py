"""Test controller alternatives before and during selected returns to 1189."""
from collections import Counter
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_starts import _driver, CENTER
from controller_transitions import MOTION, WIDTH, alternatives
from heading_replays import late_choices, remaining_choices
from movement1512 import advance


def compare(movie, held):
    g, floors = _driver()["S"]["start"](movie, held)
    initial = g.save_state()
    targets = {"batch2-1181": -13643, "batch2-2927": -13641,
               "batch10-5570": -13638, "batch10-6916": -13618}
    cases = [(name, pads, max(pads)+75, targets[name])
             for name, pads in late_choices() if name in targets]
    for name, pads, last, yaw in cases + list(remaining_choices()):
        cu = max(pads)-1
        assert pads[cu][0] & 8
        g.load_state(initial)
        rows, seeds = {}, {}
        for t in range(3585, last + 8):
            if cu-2 <= t <= last:
                seeds[t] = g.save_state()
            rows[t] = advance(g, floors, pads.get(t, CENTER), held)
        assert rows[last]["wall"] == 1189 and rows[last]["yaw"] == yaw
        counts = {"setup": Counter(), "road": Counter()}
        seen = set()
        for t, seed in seeds.items():
            c = counts["setup" if t <= cu+1 else "road"]
            for family, label, seq in alternatives(pads.get(t, CENTER)):
                g.load_state(seed)
                c["tested"] += 1
                changes = set()
                for dt in range(8):
                    n = t+dt
                    pad = seq[dt] if dt < len(seq) else pads.get(n, CENTER)
                    p = advance(g, floors, pad, held)
                    if p is None:
                        changes.add("ended")
                        break
                    changes.update(k for k in (*MOTION, "action", "first", "request")
                                   if p[k] != rows[n][k])
                    seen.update(set(p["events"]) - {"air"})
                c["motion"] += bool(changes.intersection(MOTION))
                c["action"] += "action" in changes
                c["flag"] += bool(changes.intersection(("first", "request")))
                c["yaw"] += "yaw" in changes
                c["ended"] += "ended" in changes
                if p and changes.intersection(MOTION) and abs(p["speed"]) >= 300:
                    c["fast"] += 1
                    prev = p["speed"]
                    for n in range(t+8, last+9):
                        p = advance(g, floors, pads.get(n, CENTER), held)
                        if p is None:
                            break
                        seen.update(set(p["events"]) - {"air"})
                        if p["wall"] == 1189 and prev < 0 < p["speed"]:
                            print("positive", held, name, t, family, label, n,
                                  p["speed"], p["yaw"], p["x"], p["z"])
                            c["positive"] += 1
                        prev = p["speed"]
        assert counts["road"]["tested"] == WIDTH*(last-cu-1)
        print(held, name, counts, "events", sorted(seen), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    args = parser.parse_args()
    for value in (True, False):
        compare(args.movie, value)
