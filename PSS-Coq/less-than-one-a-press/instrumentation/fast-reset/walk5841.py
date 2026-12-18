"""Controller witnesses for moving the first 770 reflection. See walk5841.md.

Uses Kieran's JP opening after the local castle setup, ordinary window warp,
and the charge in heading3618. nim identified T11. No in-stage state edits.
"""
import argparse
import csv
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from heading3618 import start, approach, WALLS, tick, CENTER, observe, FIELDS, record

# After sample 3611, walk on each listed stick. Tap C-up on the last.
CASES = {
    "heading": [(-43, -126), (-43, -115), (-43, -121)],
    "order": [(-26, -127), (-30, -105), (-43, -121)],
    "early": [(-57, -118), (-57, -123)],
}
EXPECTED = {
    "heading": ([3619, 3624, 3629, 3635, 3645, 3649, 3652, 3655],
                [770, 779, 770, 785, 1212, 1060, 1209, 1057]),
    "order": ([3620, 3625, 3631, 3637, 3644, 3657, 3667, 3675], WALLS),
    "early": ([3619, 3624, 3629, 3635, 3644, 3656, 3666, 3673],
              [770, 779, 770, 785, 1140, 997, 1197, 1191]),
}
ARRIVALS = {
    "order": (3675, -300.7838439941406, -28977, 1721.430908203125, -5768.16796875),
    "early": (3673, -302.88385009765625, -28994, 1584.49560546875, -5856.12353515625),
}


def pads(name):
    sticks = CASES[name]
    return (approach(4949)[:3612-3572] + [(0, *xy) for xy in sticks[:-1]]
            + [(8, *sticks[-1]), (0, 0, -120)])


def run(movie, held, out):
    rows = [] if out else None
    g, surfaces = start(movie, held, rows)
    peak = g.save_state()
    observations = []
    for name in CASES:
        print(name, "inherited A" if held else "A up")
        g.load_state(peak)
        seq, turns = pads(name), []
        trace = rows.copy() if out else None
        arrival = ARRIVALS.get(name)
        for t in range(3572, 3699):
            pad = seq[t-3572] if t-3572 < len(seq) else CENTER
            assert not pad[0] & 0x8000
            last = g.read("gMarioState.forwardVel")
            tick(g, pad, held)
            p = observe(g, surfaces)
            if out:
                record(trace, t, pad, p)
            if t < 3612:
                continue
            observations.append(tuple(p[k] for k in (*FIELDS, "pushes")))
            assert "pair" not in p["events"]
            turn = t > 3618 and p["speed"] * last < 0
            if turn:
                turns.append((t, p["wall"]))
            if turn or t == 3618 or (arrival and t == arrival[0] + 2):
                print(t, p["wall"], p["floor"], p["x"], p["z"], p["speed"], p["yaw"])
            if t == 3618:
                assert p["action"] == "decelerating"
                assert (p["speed"], p["yaw"]) == (
                    (-357.88385009765625, -5858) if name == "early" else (-357.7838439941406, -5841))
            if arrival and t == arrival[0]:
                assert (p["speed"], p["yaw"]) == arrival[1:3]
            if arrival and t == arrival[0] + 2:
                assert p["floor"] == 1508 and (p["x"], p["z"]) == arrival[3:]
            if t > 3618 and p["action"] != "decelerating":
                break
        print("last sample", t, p["action"])
        expected = list(zip(*EXPECTED[name]))
        assert turns[:len(expected)] == expected
        if name == "heading":
            assert all(w != 1191 for _, w in turns)
        if out:
            out.mkdir(parents=True, exist_ok=True)
            with (out / f"{name}-{'held' if held else 'up'}.csv").open("w", newline="") as f:
                writer = csv.writer(f)
                writer.writerow(("sample", "buttons_excluding_held_A", "stick_x", "stick_y", *FIELDS))
                writer.writerows(trace)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--out", type=Path, help="Write controller traces beginning on sample 896.")
    args = parser.parse_args()
    inherited = run(args.movie, True, args.out)
    released = run(args.movie, False, args.out)
    assert inherited == released
    print("The measured movements agree for both A histories.")
