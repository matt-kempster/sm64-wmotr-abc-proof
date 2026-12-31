"""Two continuous controller-only climbs through walls 785 and 1130.

From the PSS project directory, use the JP calculator and the existing
climb-continuous.csv export. Both the policy and raw replay start at the
PSS window. The calculator is never given slide angles or a camera state.
"""
import argparse
import csv
from hashlib import sha256
import math
from pathlib import Path
from struct import pack
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, observe, read_csv, start, tick
from climb_west_turn import inputs
from climb_retreat import sticks

PEAK = -3906.93408203125
DIGEST = {
    183: "e93d4cab3e14d1134cebc637902eb3c4af6c82fd8aabbda9e324033c5ef86c96",
    204: "13bc7708158b6ae155eab005a8dc31d7582771bd9fba843b0cd519d11a39468d",
}
WALK = (
    (85, 10), (83, 11), (81, 12), (80, 13), (77, 14), (75, 15),
    (91, 19), (74, 18), (13, 7), (15, 8), (14, 8), (13, 8),
    (13, 8), (12, 8), (13, -9), (12, -8), (13, -9), (12, -8), (104, -45),
)
# The first 26 walking polls lead to the B kick on 4485.
TURN = (
    (85, 10), (83, 11), (81, 12), (80, 13), (77, 14), (75, 15),
    (91, 19), (74, 18), (14, 8), (14, 8), (16, 9), (13, 8),
    (12, 8), (13, 8), (16, 9), (12, 8), (13, 8), (12, 8),
    (12, 8), (12, 8), (13, -8), (13, -8), (12, -8), (12, -8),
    (14, -8), (69, -24), (-93, 110), (-110, 126), (-112, 125), (-108, 117),
    (-119, 126), (-105, 109), (-99, 101), (61, 42), (60, 42), (60, 43),
    (17, 85),
)


def route(g, offset):
    for n, pad in inputs():
        yield n, pad
        if n == 4458:
            break
    table = sticks(g)

    def read(k):
        return g.read("gMarioState." + k)

    def aim(a):
        return table[(a - read("area.camera.yaw")) % 65536]

    if offset == 183:
        for n, (x, y) in enumerate(WALK, 4459):
            yield n, (A, x, y)
        h = read("faceAngle[1]")
        for n, side in enumerate([24400] + [29600]*5 + [6700]*3 + [22500, 5000], 4478):
            _, x, y = aim(h + side)
            yield n, (A | (0x4000 if n == 4478 else 0), x, y)
    else:
        for n, (x, y) in enumerate(TURN, 4459):
            yield n, (A | (0x4000 if n == 4485 else 0), x, y)

    # Choose a raw stick by estimating the lateral term needed for each
    # step. Only the game model decides the resulting speed and direction.
    first, end = (4489, 7111) if offset == 183 else (4496, 7099)
    for n in range(first, end + 1):
        x, z = read("slideVelX"), read("slideVelZ")
        if offset == 183:
            if n <= 6759:
                target_x = (-0.039 if n % 2 else 0.019) * (-z - 0.955)
            elif n <= 7109:
                target_x = (-z - (0.941 if n == 6760 else 1.39925)) * 18 / 1024
            else:
                yield n, aim(read("slideYaw"))
                continue
            scale = 10430.378
            slow = 7060 <= n <= 7081
        else:
            target = (370 if n % 2 == 0 else -220) if n <= 6748 else -204
            target_x = target * (z + 10 * read("floor.normal.z")) / 10430
            scale = 10430
            slow = 6695 <= n <= 6699 or 7057 <= n <= 7060
        angle = math.asin(max(-1, min(1, 20 * (target_x - x) / z)))
        turn = round(scale * angle)
        if slow:
            # Use the opposite forward component for a timing adjustment.
            turn = round(scale * (math.pi - angle)) if offset == 183 else 32768 - turn
        yield n, aim(read("slideYaw") + turn)


def check(offset, pads=None):
    g, faces = start()
    digest = sha256()
    result = {}
    peak = (-10000, None)
    events = []
    first, bend, seam, last = ((4489, 6760, 6926, 7111) if offset == 183
                              else (4496, 6749, 6914, 7099))
    steps = route(g, offset) if pads is None else pads.items()
    for expected, (n, pad) in enumerate(steps, 34):
        assert n == expected and pad[0] & A
        result[n] = pad
        digest.update(pack(">Hbb", *pad))
        tick(g, pad)
        if n < 4245:
            continue
        p = observe(g, faces)
        if n == 4245:
            assert "box" in p["events"]
        if n >= 4254:
            assert "child" in p["events"] and "pickup" not in p["events"]
        peak = max(peak, (p["y"], n))
        if n == first - 1:
            assert p["action"] == "freefall land" and p["x"] == -6819
        if n >= first:
            assert p["action"] == "stomach slide"
        if first <= n < bend:
            hit = (n - first) % 2 == 0
            assert p["yaw"] == 16384 - offset + (0 if hit else 512)
            if hit:
                assert p["wall"] in (779, 772) and p["pushes"]
            else:
                assert p["wall"] is None and not p["pushes"]
        if bend <= n <= last - 2:
            assert p["yaw"] == 16384 - offset
            assert p["wall"] == (785 if n < seam else 1130)
            assert p["floor"] == (1408 if n < last - 2 else 1406)
            assert g.read("gMarioState.slideYaw") == 32198 + offset
        if n == last - 2:
            # Input ranges of WestCrest.release.
            assert -6794.42 <= p["x"] <= -6794.34
            assert -2674.536 <= p["z"] <= -2672
            assert 0.141 <= g.read("gMarioState.slideVelX") <= 0.153361
            assert -3.9976 <= g.read("gMarioState.slideVelZ") <= -3.997
        if n in (last - 1, last):
            assert p["floor"] == 1406 and not p["pushes"]
        if n in (first - 1, first, bend - 1, bend, seam, last - 3, last - 2, last):
            events.append((n, p["x"], p["y"], p["z"], p["yaw"], p["floor"]))
    assert n == last and peak == (PEAK, last)
    assert (int(p["x"]), int(p["z"])) == (-6793, -2678)
    print(offset, n, peak, "gain", peak[0] + 4587, "pad digest", digest.hexdigest())
    assert digest.hexdigest() == DIGEST[offset]
    return result, events


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="New directory for both raw pad files")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir()
    for key in (183, 204):
        pads, events = check(key)
        if args.export:
            target = args.export / f"west-{key}.csv"
            with target.open("x", newline="") as out:
                writer = csv.writer(out)
                writer.writerow(("sample", "buttons", "x", "y"))
                writer.writerows((n, *p) for n, p in pads.items())
            pads = read_csv(target)
        # A second independent pass has no feedback policy or state loads.
        assert check(key, pads) == (pads, events)
        for event in events:
            print(*event)
