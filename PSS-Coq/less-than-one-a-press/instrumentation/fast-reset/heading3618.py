"""Controller route to yaw -5720 at 3618. See heading3618.md.

All comparisons use a normal PSS window warp after the local castle setup.
Kieran made the opening movie. nim identified the T11 overlap.
"""
import argparse
import csv
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import _driver, tick, CENTER
from controller_observe import observe
from walk770 import pads, finish

WALLS = [770, 779, 770, 1130, 1139, 997, 1198, 1191]
YAWS = [-27048, -5720, -27048, -6290, 12904, -2512, 16586, -28856]


def charge():
    result = []
    with (HERE / 'charge3571.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            assert int(row["first_sample"]) == 896 + len(result)
            result.extend((0, x, y) for x, y in struct.iter_unpack(
                "bb", bytes.fromhex(row["stick_pairs_hex"])))
    assert len(result) == 3571 - 895
    return result


FIELDS = ("action", "speed", "yaw", "x", "y", "z", "floor", "wall", "request", "first")


def record(rows, t, pad, p):
    b, x, y = pad
    assert b & 0x8000 == 0
    rows.append((t, b, x, y, *(p[k] for k in FIELDS)))


def start(movie, held, rows=None):
    """Run the modified charge. Return the JP state at the end of 3571."""
    east = _driver()["S"]["E"]
    g = east["STAGE"]["enter_slide"](held)
    surfaces = {g.address(f"sSurfacePool[{i}]"):
                683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
                for i in range(1126)}
    path = east["pads"](movie)[:895] + charge()
    for t, pad in east["inputs"](path, held):
        east["advance"](g, held, pad)
        if rows is not None and t >= 896:
            record(rows, t, (pad[0] & ~0x8000, *pad[1:]), observe(g, surfaces))
        if 913 <= t <= 3571:
            assert g.read("gMarioState.pos[2]") == -1828
            assert g.read("gMarioState.action") == (east["AIR"] if t % 2 else east["LAND"])
            if t % 2 == 0:
                assert surfaces[g.read("gMarioState.floor")] == 982
    assert t == 3571 and g.read("gMarioState.forwardVel") == east["PEAK"]
    assert g.read("gMarioState.faceAngle[1]") == -32768
    return g, surfaces


def approach(key):
    return pads(_driver()["S"]["paths"]()["side"], key)


def run(movie, held, out=None, buttons=False):
    prefix = [] if out else None
    g, surfaces = start(movie, held, prefix)
    cp = g.save_state()
    results = []
    for key in (4949, 14966):
        g.load_state(cp)
        seq = approach(key)
        rows = prefix.copy() if out else None
        last = g.read("gMarioState.forwardVel")
        turns = []
        end = 3677 if key == 4949 else 3678
        print("row", key, "held", held)
        for t in range(3572, 3697):
            pad = seq[t - 3572] if t - 3572 < len(seq) else CENTER
            tick(g, pad, held)
            p = observe(g, surfaces)
            if out and t <= end:
                record(rows, t, pad, p)
            if t < 3614:
                continue
            results.append(tuple(p[k] for k in ("x", "y", "z", "speed", "yaw", "act",
                                                  "floor", "wall", "pushes", "request", "first")))
            turn = p["speed"] * last < 0
            if turn:
                turns.append((t, p["wall"], p["yaw"]))
            if t in (3614, 3615, 3618, end) or turn:
                print(t, p["action"], p["x"], p["z"], p["yaw"], p["speed"], p["floor"], p["wall"])
            if t <= 3618:
                assert p["yaw"] == -5720
            if t == 3614:
                assert p["action"] == "walking" and g.read("gMarioState.actionState") == 0
                assert p["request"] and not p["first"] and p["wall"] is None
            if buttons and t in (3618, end):
                from fast1198 import button_check
                button_check(g, surfaces, held)
            if t == 3618:
                assert p["action"] == "decelerating"
                assert p["speed"] == (-357.7838439941406 if key == 4949 else -355.3896179199219)
            assert "pair" not in p["events"]
            if t == end:
                assert p["floor"] == 1508 and p["yaw"] == -28856
                assert turns == list(zip([3619, 3625, 3631, 3637, 3644, 3657, 3667, end - 2],
                                         WALLS, YAWS))
                if key == 14966:
                    arrival = g.save_state()
            last = p["speed"]
            if t > end and p["action"] != "decelerating":
                break
        if out:
            assert held and len(rows) == end - 895
            out.mkdir(parents=True, exist_ok=True)
            with (out / f"held-{key}.csv").open("w", newline="") as stream:
                writer = csv.writer(stream)
                writer.writerow(("sample", "buttons_excluding_held_A", "stick_x", "stick_y", *FIELDS))
                writer.writerows(rows)
        if key == 14966:
            # Replay the original comparison 13 polls earlier. Only the
            # branches explicitly marked speed or yaw change in-stage state.
            finish(g, surfaces, held, arrival, shift=-13)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--out", type=Path, help="Write both controller-only traces from 896 to 1508.")
    parser.add_argument("--buttons", action="store_true", help="Test both steering windows against center.")
    args = parser.parse_args()
    held_rows = run(args.movie, True, args.out, args.buttons)
    up_rows = run(args.movie, False, buttons=args.buttons)
    assert held_rows == up_rows
    print("Both histories agree through the measured controller legs.")
