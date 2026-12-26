"""Two arch departures using raw JP controls, then the same inputs with A up."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rory_arch import charged, check_a, RELEASE, B, CENTER
from rory_bounces import aim
from rory_pin import compact
from controller_transitions import alternatives
from movement1512 import advance


def choose(g, p, n, i):
    if not i:
        return (B, 67, 100) if n == 2090 else RELEASE
    if n == 2100:
        return aim(g, 13312 if i <= 27 else 16384)
    if i >= 70:
        return CENTER
    return aim(g, 9216 if i <= 8 else 14336 if i <= 40 else
               16384 if p["yaw"] < 0 else 0)


def compare(movie, n, writer=None):
    controls = []
    for held in (True, False):
        g, s = charged(movie, held, n)
        branch = {}
        peak = 0
        p = None
        for i in range(87 if n == 2090 else 44):
            if held:
                controls.append(choose(g, p, n, i))
            pad = controls[i]
            if i in ((40,41,55,68,69,70) if n == 2090 else (27,28,31,32,33,34)):
                branch[i] = g.save_state()
            p = advance(g, s, pad, held)
            check_a(g, held)
            assert not {"box","child","pickup"}.intersection(p["events"])
            gap = p["y"] - p["floorHeight"]
            if writer:
                writer.writerow([n, int(held), n+i, *pad, *(p[k] for k in
                    ("action","floor","speed","yaw","x","y","z","vy")),gap,p["pushes"]])
            if i in ((0,40,41,55,59,69,73) if n == 2090 else (0,27,28,31,34,41)):
                print(n, held, n+i, compact(p), gap)
            if n == 2090:
                if i == 40:
                    assert p["floor"] == 1585 and p["vy"] == 37.5
                    assert p["speed"] == 234.20652770996094 and p["yaw"] == -5642
                if i == 41:
                    assert p["vy"] == (33.5 if held else 9.375)
                if 40 <= i < (69 if held else 59):
                    assert p["action"] == "butt slide air"
                    peak = max(peak, gap)
                if i == (69 if held else 59):
                    assert p["action"] == "butt slide" and p["floor"] == (1785 if held else 1585)
            else:
                if i == 27:
                    assert p["floor"] == 1394 and p["vy"] == 37.5
                if i == 31:
                    assert p["floor"] == 982 and p["action"] == "freefall"
                if i == 34:
                    assert p["z"] == -1828 and 765 in p["pushes"]
        if n == 2090:
            assert peak == (449.83935546875 if held else 183.84521484375)
            print("clearance", held, peak)
        modes = Counter()
        events = Counter()
        for i, state in branch.items():
            for _, _, seq in alternatives(controls[i]):
                g.load_state(state)
                for k in range(8):
                    p = advance(g, s, seq[k] if k < len(seq) else controls[i+k], held)
                    if not p:
                        break
                    check_a(g, held)
                    events.update({"box", "child", "pickup"}.intersection(p["events"]))
                modes[p["action"] if p else "left"] += 1
        print("alternatives", n, held, modes, events)
        assert sum(modes.values()) == 180 and not events


def run(movie, writer):
    if writer:
        writer.writerow("release held n buttonsWithoutA stickX stickY action floor speed yaw x y z vy gap pushes".split())
    for n in (2090, 2100):
        compare(movie, n, writer)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--csv", type=Path)
    opt = ap.parse_args()
    if opt.csv:
        with opt.csv.open("w", newline="") as f:
            run(opt.movie, csv.writer(f))
    else:
        run(opt.movie, None)
