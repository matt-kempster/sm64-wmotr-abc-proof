"""Reproduce both JP climbs, then steer toward the east charging rail.

Run from the PSS project with the local JP calculator, -B and the raw
build/climb-continuous.csv opening. No state loads after window entry.
"""
import csv
from hashlib import sha256
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import CREST, observe, read_csv, start, tick, verify_stream
from west_rhythm import PEAK, route, sticks


def record(side, peak_sample, height, delay, turn, contact, pads=None):
    g, faces = start()
    if pads is None:
        table = sticks(g)
        if side == "east":
            raw = read_csv(Path("build/climb-continuous.csv"))
            verify_stream(raw)
            opening = iter(raw.items())
        else:
            opening = route(g, 183)
    stream, events = {}, {}
    peak, near = (-1e6,), (1e6,)
    for n in range(34, peak_sample + 121):
        if pads is not None:
            pad = pads[n]
        elif n <= peak_sample:
            i, pad = next(opening)
            assert i == n
        else:
            yaw = g.read("gMarioState.slideYaw")
            camera = g.read("gMarioState.area.camera.yaw")
            offset = 0 if n <= peak_sample + delay else turn
            pad = table[(yaw + offset - camera) % 65536]
        stream[n] = pad
        tick(g, pad)
        if n < 4245:
            continue
        p = observe(g, faces)
        if n == 4245:
            assert "box" in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        peak = max(peak, (p["y"], n))
        if n > peak_sample:
            near = min(near, (hypot(p["x"] + 5741.99462890625, p["z"] + 1828), n))
            assert p["floor"] not in (981, 982)
        if n in (4245, 4254, peak_sample, contact, peak_sample + 120):
            events[n] = {k: p[k] for k in ("x", "y", "z", "action", "speed", "yaw", "floor", "wall")}
    assert peak == (height, peak_sample)
    assert near[1] == contact and events[contact]["wall"] == 784
    return stream, events, near


def export(*args):
    path = Path(f"build/climb-film-{args[0]}.csv")
    stream, events, near = record(*args)
    with path.open("x", newline="") as f:
        rows = csv.writer(f)
        rows.writerow(("sample", "buttons", "x", "y"))
        rows.writerows((n, *pad) for n, pad in stream.items())
    assert record(*args, pads=read_csv(path)) == (stream, events, near)
    print(path, sha256(path.read_bytes()).hexdigest(), len(stream), "pads")
    print("Closest approach to 982 charging point", near)
    for n, event in events.items():
        print(n, event)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    export("east", 6704, CREST, 0, 20480, 6753)
    export("west", 7111, PEAK, 8, 9728, 7161)
