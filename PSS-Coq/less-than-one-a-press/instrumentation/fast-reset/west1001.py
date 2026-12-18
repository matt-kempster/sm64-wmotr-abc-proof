"""Controller tests aiming the 1001 route from charge3571. See west1001.md.

Kieran supplied the reference recordings and nim identified T11.
Use the normal PSS window warp after the local castle approach.
Every in-stage change is a controller input. Saved prefixes are replayed.
"""
from pathlib import Path
import argparse
import csv
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from heading3618 import start, approach, tick, CENTER, observe, FIELDS, record

TURNS = [770, 779, 770, 1130, 1139, 1001, 1198, 1191]
TIMES = [3619, 3625, 3631, 3637, 3644, 3657, 3667, 3676]
YAWS = [-27104, -5664, -27104, -6234, 12848, -2456, 16530, -28800]


def controls(name):
    seq = approach(4949)
    seq[3614-3572] = (8, -42, -125)
    if name == "order":
        seq[3590-3572] = (0, 100, 40)
    elif name == "earlier":
        seq[3597-3572] = (2, -94, 32)
        seq[3612-3572:] = [(0, -52, -125), (8, -33, -124), (0, 0, -120)]
    elif name in ("align", "closer"):
        seq[3588-3572] = (0, -55, -117)
        seq[3589-3572] = (0, -75, 64)
        seq[3590-3572] = (0, 45, -82) if name == "align" else (0, 69, -122)
        seq[3610-3572] = (2, -115, 19)
        seq[3611-3572:] = [(0, -63, -125), (0, -29, -124), (0, -40, -112),
                           (8, -48, -128), (0, 0, -120)]
    elif name == "near":
        seq[3589-3572] = (0, -75, 64)
        seq[3611-3572:] = [(0, -63, -125), (0, -40, -124), (0, -40, -112),
                           (8, -53, -124), (0, 0, -120)]
    else:
        assert name == "stick"
    return seq


def compare(g, surfaces, held, name):
    """Supplied velocity controls, kept out of the controller CSV."""
    from controller_starts import _suffix
    tail = _suffix("fast-5057")
    arrival = g.save_state()
    for speed, yaw in ((False, False), (True, False), (False, True), (True, True)):
        g.load_state(arrival)
        if speed:
            g.write("gMarioState.forwardVel", -313.75)
        if yaw:
            g.write("gMarioState.faceAngle[1]", -7616)
        events = {}
        for j in range(1, 179):
            pad = tail[3675+j-3585] if j <= 64 else CENTER
            pad = {8: (0, 72, 80), 13: (0, 107, 27)}.get(j, pad)
            tick(g, pad, held)
            if g.read("gCurrLevelNum") != 27 or g.read("gCurrentArea").is_null():
                break
            p = observe(g, surfaces)
            if speed and yaw:
                if j == 1:
                    assert p["wall"] == 1189 and p["yaw"] == -14034
                if j == 7 and name == "align":
                    assert p["floor"] == 1033
                if j in (1, 5):
                    print(3679+j, p["action"], p["x"], p["z"], p["speed"], p["yaw"])
            for tag in ("pair", "box", "child", "pickup"):
                if tag in p["events"]:
                    events.setdefault(tag, 3679+j)
        print("comparison", name, held, speed, yaw, events)
        expected = {}
        if name == "align" and speed and yaw:
            expected["pair"] = 3684
            if held:
                expected.update(box=3745, child=3754, pickup=3857)
        assert events == expected


def run(movie, held, out, sweep):
    rows = [] if out else None
    g, surfaces = start(movie, held, rows)
    base = g.save_state()
    histories = []
    for name in ("order", "stick", "earlier", "near", "align", "closer"):
        seq = controls(name)
        g.load_state(base)
        trace = rows.copy() if out else None
        turns = []
        print(name, "held" if held else "A up")
        end = 3679 if name in ("near", "align", "closer") else 3678
        for t in range(3572, end+1):
            pad = seq[t-3572] if t-3572 < len(seq) else CENTER
            last = g.read("gMarioState.forwardVel")
            tick(g, pad, held)
            p = observe(g, surfaces)
            if out:
                record(trace, t, pad, p)
            if t < 3615:
                continue
            histories.append(tuple(p[k] for k in (*FIELDS, "pushes")))
            assert "pair" not in p["events"] and p["action"] == "decelerating"
            if t == 3618:
                assert p["yaw"] == (-5664 if end == 3678 else -5720)
            if t == 3618 or last*p["speed"] < 0 or t == end:
                print(t, p["wall"], p["floor"], p["x"], p["z"], p["speed"], p["yaw"])
            if last*p["speed"] < 0:
                turns.append((t, p["wall"], p["yaw"]))
        walls = [w for _, w, _ in turns]
        if name == "order":
            assert turns == list(zip(TIMES, TURNS, YAWS))
            assert p["floor"] == 1508 and p["speed"] == -295.5087585449219
        elif name == "earlier":
            assert walls[:4] == [770, 779, 770, 1128]
        elif name == "stick":
            assert walls == TURNS[:5]+[997, 1198, 1190]
        else:
            assert walls == TURNS and p["floor"] == 1508
        if name in ("align", "closer"):
            compare(g, surfaces, held, name)
        else:
            for t in range(end+1, 3751):
                tick(g, CENTER, held)
                p = observe(g, surfaces)
                assert "pair" not in p["events"]
                if p["action"] != "decelerating":
                    break
            print("center through", t, p["action"])
        if out:
            out.mkdir(parents=True, exist_ok=True)
            with (out / f"{name}-{'held' if held else 'up'}.csv").open("w", newline="") as f:
                writer = csv.writer(f)
                writer.writerow(("sample", "buttons_excluding_held_A", "stick_x", "stick_y", *FIELDS))
                writer.writerows(trace)

    if sweep:
        g.load_state(base)
        seq = controls("order")
        for pad in seq[:3590-3572]:
            tick(g, pad, held)
        cp = g.save_state()
        hits = []
        for y in range(-128, 128):
            g.load_state(cp)
            turns = []
            for t in range(3590, 3677):
                pad = seq[t-3572] if t-3572 < len(seq) else CENTER
                last = g.read("gMarioState.forwardVel")
                tick(g, (0, 100, y) if t == 3590 else pad, held)
                if t < 3615:
                    continue
                if g.read("gMarioState.action") != 0x400044a:
                    break
                if t == 3618 and g.read("gMarioState.faceAngle[1]") != -5664:
                    break
                v = g.read("gMarioState.forwardVel")
                if last*v < 0:
                    turns.append((t, surfaces[g.read("gMarioState.wall")], g.read("gMarioState.faceAngle[1]")))
                    if turns[-1] != (TIMES[len(turns)-1], TURNS[len(turns)-1], YAWS[len(turns)-1]):
                        break
            if turns == list(zip(TIMES, TURNS, YAWS)):
                hits.append((y, v))
        print("exact matches", hits)
        assert [y for y, v in hits] == list(range(40, 48))
        assert min(v for y, v in hits) == -297.5087585449219
    return histories


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    parser.add_argument("--out", type=Path, help="Write controller-only traces from 896")
    parser.add_argument("--sweep", action="store_true", help="Sweep 3590 Y with fixed X 100")
    args = parser.parse_args()
    held = run(args.movie, True, args.out, args.sweep)
    up = run(args.movie, False, args.out, args.sweep)
    assert held == up
    print("Measured trajectories agree from 3615 in both A histories.")
