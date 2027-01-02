"""Delayed return combined with the wall-assisted charge. JP calculator only.

Start every history from the level menu with inherited A. Only pad inputs after
entry. Run with the Wafel Python from the PSS project. See docs/wall-delay-turn.md.
"""
from hashlib import sha256
from math import hypot
from pathlib import Path
from struct import pack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wall_charge import A, HERE, JP, observe, stream, tick


def path(stop, edits=None):
    pads, original, _ = stream()
    delayed = JP["rows"](HERE.parent / "oblique-982/inputs.csv")
    assert [int(r["sample"]) for r in delayed] == list(range(3581, 3602))
    for n, r in enumerate(delayed, 4055):
        pads[n] = (A, int(r["x"]), int(r["y"]))
    for n in range(4076, stop + 1):
        pads[n] = original[n - 491]
    if edits:
        pads.update(edits)
    return {n: pads[n] for n in range(34, stop + 1)}


def calculate(name, pads):
    g = JP["boot"]()
    faces = {g.address(f"sSurfacePool[{i}]"):
             683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
             for i in range(1126)}
    out = {}
    data = b"".join(pack(">Hbb", *p) for p in pads.values())
    print(name, len(pads), sha256(data).hexdigest(), flush=True)
    for n, pad in pads.items():
        tick(g, pad)  # checks course, A held and no A press
        if n < 4055:
            continue
        p = observe(g, faces)
        out[n] = p
        assert not {"pair", "box", "pickup"}.intersection(p["events"])
    assert out[4059]["action"] == "freefall" and out[4059]["floor"] == 982
    assert out[4060]["action"] == "freefall land" and out[4060]["floor"] == 982
    assert 8.45 < out[4060]["vx"] < 8.46
    return out


def show(out, *samples):
    for n in samples:
        p = out[n]
        print(n, p["action"], p["floor"], p["pushes"], p["yaw"], p["cam"],
              *(round(p[k], 6) for k in ("x", "y", "z", "speed", "vx", "vy", "vz")))


def side():
    east = calculate("east", path(4090, {n: (A, 127, 0) for n in range(4061, 4091)}))
    show(east, 4061, 4084, 4085, 4090)
    assert all(east[n]["z"] == -1828 for n in range(4061, 4085))
    assert east[4085]["pushes"] == [763, 769] and east[4085]["y"] < -4984
    west = calculate("west", path(4064, {n: (A, -127, 0) for n in range(4062, 4065)}))
    show(west, 4061, 4062, 4063, 4064)
    assert west[4062]["floor"] == 982 and west[4062]["action"] == "freefall land"
    assert west[4064]["action"] == "stomach slide" and 87 < west[4064]["speed"] < 88
    for button, action in ((0, "freefall"), (8, "freefall"), (0x4000, "dive"),
                           (0x2000, "ground pound")):
        out = calculate(action, path(4062, {4062: (A | button, 0, -128)}))
        show(out, 4062)
        assert out[4062]["action"] == action and out[4062]["z"] == -1828
        if button == 0x2000:
            assert out[4062]["speed"] == 0
        else:
            assert out[4062]["pushes"] == [768] * 8


def main():
    original = calculate("copied", path(4090))
    show(original, 4075, 4076, 4090)
    assert original[4090]["pushes"] == [695, 695] and original[4090]["speed"] == 0
    turns = {n: (A, -20, -128) for n in range(4076, 4091)}
    turn = calculate("turn", path(4117, turns))
    show(turn, 4090, 4094, 4116, 4117)
    assert (turn[4116]["cam"], turn[4117]["yaw"]) == (-3103, -5792)
    turns[4094] = (A, -30, -27)
    pads = path(4240, turns)
    assert pads[4117] == (A | 8, -35, -116)
    out = calculate("close", pads)
    show(out, 4059, 4060, 4061, 4062, 4075, 4076, 4090, 4093, 4094, 4105, 4116, 4117,
         4204, 4205, 4206)
    assert all(out[n]["action"] == "freefall land" and out[n]["floor"] == 982
               for n in range(4062, 4075, 2))
    assert out[4090]["pushes"] == [695, 780]
    assert (out[4093]["speed"], out[4093]["cam"]) == (-384.99798583984375, 2048)
    assert (out[4105]["x"], out[4105]["z"]) == (-7536, 6475)
    assert (out[4116]["cam"], out[4117]["yaw"]) == (-3141, -5830)
    assert all(out[n]["action"] == "decelerating" for n in range(4118, 4205))
    assert (out[4204]["x"], out[4204]["z"], out[4204]["floor"]) == (
        1056.602294921875, -5642.07373046875, 1510)
    p = out[4205]
    assert (p["x"], p["y"], p["z"], p["speed"], p["yaw"], p["cam"], p["vy"]) == (
        933.39990234375, -2368.881103515625, -5588.81298828125,
        272.94287109375, -12126, -23792, 0)
    assert p["action"] == "freefall" and not p["pushes"]
    assert out[4206]["pushes"] == [903]
    for x, z in ((919, -5600), (680.34, -5775.43)):
        print("Nearest", (x, z), min((hypot(p["x"] - x, p["z"] - z), n)
                                    for n, p in out.items() if n >= 4117))
    pound = calculate("Z", path(4240, {**turns, 4206: (A | 0x2000, 0, 0)}))
    assert pound[4205] == p
    assert pound[4221]["floor"] == 1033 and pound[4221]["speed"] == 0
    assert pound[4234]["action"] == "butt slide air" and 27 < pound[4234]["speed"] < 28
    show(pound, 4206, 4221, 4234)
    side()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
