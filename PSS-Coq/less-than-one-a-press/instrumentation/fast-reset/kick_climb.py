"""Check repeated B with inherited A on the flat, then on both JP climbs.

Run with the JP calculator from PSS-Coq/less-than-one-a-press, with
build/climb-continuous.csv as in climb_continuous.py. No midcourse loads.
"""
from math import hypot
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, observe, read_csv, start, tick, verify_stream
from climb_retreat import sticks
from first_ascent import single
from west_rhythm import PEAK, route

B, SLIDE, TAP = 0x4000, 0x0008, 0x2000


def support_scan(g, faces):
    # The terrain test is sufficient to turn on sliding. Passing it
    # does not guarantee safety from other tests such as surface type.
    eligible = []
    for i in range(len(faces)):
        path = f"sSurfacePool[{i}]"
        if g.read(path + ".normal.y") < single(0.9998477):
            continue
        ys = [g.read(f"{path}.vertex{j}")[1] for j in (1, 2, 3)]
        eligible.append((min(ys), max(ys), faces[g.address(path)]))
    assert len(faces) == 1126 and len(eligible) == 63
    assert all(yhi <= -4484 or ylo >= -3057 for ylo, yhi, _ in eligible)
    assert [i for ylo, _, i in eligible if ylo == -3057] == [1391, 1393, 1394, 1395]
    print("Static surfaces passing the normal test", len(eligible), "of", len(faces))
    print("None crosses the open slab above -4484 and below -3057")


def after_break(g, faces, n, pad):
    tick(g, pad)
    if n < 4245:
        return
    p = observe(g, faces)
    if n == 4245:
        assert "box" in p["events"]
    if n >= 4254:
        assert "child" in p["events"] and "pickup" not in p["events"]
    return p


def flat(pads):
    g, faces = start()
    for n in range(34, 4411):
        after_break(g, faces, n, pads[n])
    support_scan(g, faces)
    states = {}
    for n in range(4411, 4492):
        states[n] = after_break(g, faces, n, (A | (B if n % 2 else 0), 0, 0))
    kicks = [n for n, p in states.items() if p["action"] == "jump kick"
             and (n == 4411 or states[n-1]["action"] != p["action"])]
    assert kicks == [4411, 4425, 4439, 4453, 4467]
    for n in kicks:
        assert max(states[i]["y"] for i in range(n, n+10)) == -4527
        assert states[n+10]["action"] == "freefall land"
    assert all(states[n+10]["y"] == -4587 for n in kicks[:-1])
    assert states[4477]["floor"] == 778 and states[4477]["y"] == -4585.37548828125
    assert states[4478]["action"] == "stomach slide" and states[4478]["input"] & SLIDE
    assert states[4491]["action"] == "backward rollout" and not states[4491]["input"] & SLIDE
    print("Flat kicks", kicks, "peak -4527, then slide on 778, rollout on", states[4491]["floor"])


def stairs(pads):
    g, faces = start()
    table = sticks(g)
    for n in range(34, 4411):
        after_break(g, faces, n, pads[n])
    states = {}
    for n in range(4411, 4481):
        if n <= 4467:
            _, x, y = table[-g.read("gMarioState.area.camera.yaw") % 65536]
        else:
            x = y = 0
        tap = B if n in (4437, 4455, 4469) else 0
        if n == 4474:
            tap = TAP  # raw Z on the next poll after reaching the apex
        states[n] = after_break(g, faces, n, (A | tap, x, y))
    for n, floor_y in ((4437, -4587), (4455, -4535), (4469, -4484)):
        assert states[n-1]["y"] == floor_y
        assert states[n]["action"] == "jump kick"
        assert states[n+4]["y"] == floor_y + 60
    assert states[4462]["action"] == "freefall land" and states[4462]["y"] == -4484
    p = states[4473]
    assert (p["x"], p["z"]) == (-6389.82958984375, 5762.97607421875)
    assert p["action"] == "jump kick"
    assert states[4474]["input"] & 0x8000  # INPUT_Z_PRESSED
    assert states[4474]["action"] == "jump kick"
    assert states[4479]["action"] == "freefall land"
    print("Stairs, deck kick", p["y"], "distance", hypot(p["x"] + 6385, p["z"] - 5770),
          "next action with Z", states[4474]["action"])


def climb(side, landing, peak, height, action, original):
    # Record the baseline pads once. Replay the identical sticks twice,
    # tapping B on opposite parities from the first sliding update.
    reference, pads = {}, {}
    for phase in (None, 0, 1):
        g, faces = start()
        if phase is None:
            stream = route(g, 183) if side == "west" else original.items()
        else:
            stream = pads.items()
        taps = 0
        for n, pad in stream:
            if phase is None:
                pads[n] = pad
            b, x, y = pad
            if n > landing:
                assert not b & B
                if n % 2 == phase:
                    b |= B
                    taps += 1
            p = after_break(g, faces, n, (b, x, y))
            if n == landing:
                assert p["action"] == "freefall land"
            if n <= landing:
                continue
            assert p["action"] == action and p["input"] & SLIDE, (side, n, p)
            assert bool(p["input"] & TAP) == (n % 2 == phase)
            state = tuple((k, v) for k, v in p.items() if k != "input")
            if phase is None:
                reference[n] = state
            else:
                assert state == reference[n], (side, phase, n, p)
            if n == peak:
                break
        assert n == peak and p["y"] == height
        assert list(pads) == list(range(34, peak + 1))
        print(side, "phase", phase, "taps", taps, "peak", n, p["y"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the replay checks")
    pads = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(pads)
    flat(pads)
    stairs(pads)
    climb("east", 4457, 6704, CREST, "butt slide", pads)
    climb("west", 4488, 7111, PEAK, "stomach slide", pads)
