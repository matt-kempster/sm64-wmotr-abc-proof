"""All raw 3628 stick pairs from the delayed C-up prefix, both A histories."""
import argparse
from collections import Counter
from pathlib import Path
import runpy


def sweep(driver, movie, held):
    g, ids = driver["start"](movie, held)

    def tick(pad):
        driver["tick"](g, pad, held)

    def read(k):
        return g.read("gMarioState." + k)

    for pad in driver["paths"]()["fast44"][:41]:
        tick(pad)
    tick((0, -34, -128))
    tick((8, -34, -128))
    assert read("action") == 0x04000440 and read("forwardVel") == -361.7838439941406
    assert read("input") == (129 if held else 1) and g.read("gCameraMovementFlags") & 0x2000
    seed = g.save_state()
    results = Counter()
    bounds = {}

    def extrema(key, value):
        old = bounds.get(key)
        bounds[key] = (min(value, old[0]), max(value, old[1])) if old else (value, value)

    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(seed)
            tick((0, x, y))
            pos = read("pos")
            px, py, pz = pos
            # Adjacent 778 and 782 cover the same rectangular strip in XZ.
            # The shared diagonal is an internal edge.
            edge = min(px + 6869, -5845 - px, pz - 3251, 4067 - pz)
            extrema("distance to nearer side", min(px + 6869, -5845 - px))
            extrema("distance to rectangle boundary", edge)
            extrema("X", px)
            extrema("Z", pz)
            extrema("speed", read("forwardVel"))
            extrema("facing", read("faceAngle[1]"))
            assert py == read("floorHeight") and read("vel[1]") == 0
            assert read("input") & 0x18 == 0x18 and g.read("gCameraMovementFlags") & 0x2000
            floor, act = ids[read("floor")], read("action")
            tick((0, 0, 0))
            assert read("pos[1]") == read("floorHeight") and read("vel[1]") == 0
            assert not read("input") & 0x10 and not g.read("gCameraMovementFlags") & 0x2000
            extrema("speed after neutral", read("forwardVel"))
            results[floor, hex(act), ids[read("floor")], hex(read("action"))] += 1
    print(held, "3628 floor, action and 3629 floor, action", results)
    for k, pair in bounds.items():
        print(k, *pair)
    assert results == {(778, "0x840452", 782, "0x840452"): 65536}
    assert bounds["distance to rectangle boundary"][0] > 0
    assert bounds["speed after neutral"][0] > -98


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    args = ap.parse_args()
    S = runpy.run_path(str(Path(__file__).resolve().parents[1] / "air-1044/starts.py"))
    for held in (False, True):
        sweep(S, args.movie, held)
