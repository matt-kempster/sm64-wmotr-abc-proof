"""Necessary conditions for first reaching the perpendicular slide heading.

No trajectory is initialized with a chosen heading. Compare integer yaw
updates and interval bounds for near-east uphill steering. This separate
calculator check is conditional on the explicit component and lookup errors.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import start
from hill_entry import slide_correction


def wrap(d):
    return (d + 32768) % 65536 - 32768


def required_change():
    # Without a reflection or other reassignment, the new offset before
    # facing correction is the previous corrected offset minus delta_yaw.
    corrected = {wrap(slide_correction(i)) for i in range(-32768, 32768)}
    assert [i for i in range(-32768, 32768)
            if wrap(slide_correction(i)) == -16384] == [-16384]
    changes = {wrap(d + 16384) for d in corrected if d != -16384}
    gap = min(abs(d) for d in changes)
    assert gap == 513 and min(d for d in changes if d > 0) == gap
    return gap


def check():
    gap = required_change()
    g, _ = start()
    atan = [g.read(f"gArctanTable[{i}]") for i in range(1025)]
    assert atan[0] == 0 and atan[-1] == 8192 and atan == sorted(atan)
    # Check the plane normals as a sanity check, not a derivation of
    # the complete slope impulse and roundoff allowances below.
    for fid in (1389, 1404, 1409, 1410, 1417, 1585):
        n = g.read(f"sSurfacePool[{fid - 683}].normal")
        assert 10*n["z"] > .94 and abs(10*n["x"]) < .35

    # X,Z >= 0, X <= 100.01. Write the attempted slide components
    # before common positive friction as
    # U = l*(X + k*Z) + gx, V = l*(Z - k*(X+k*Z)) + gz.
    # Bound |k| by side, 0 < l <= maximum, gx <= .36, gz >= .93.
    # Include errors in those bounds and widen the atan index by .51.
    maximum, speed, side = F("1.002"), F("100.01"), F(".05001")
    margin = {}
    for i, a in enumerate(atan):
        if a > 512:
            break
        yaw = 16384 - a
        # Target positive X with V <= high*U. A positive change of at
        # least gap needs an earlier heading <= yaw-gap, so Z >= low*X.
        # A previous direction closer to +Z than +X also satisfies this.
        j = next(j for j, b in enumerate(atan) if b >= a + gap)
        low, high = (j - F(".51")) / 1024, (i + F(".51")) / 1024
        assert 0 < low < 1 and high > 0
        # V-high*U >= l*((1-(side+high)*side)*Z - (side+high)*X)
        #             + .93 - high*.36
        assert (side+high)*side < 1
        factor = (1 - (side+high)*side)*low - (side+high)
        margin[yaw] = maximum*speed*min(0, factor) + F(".93") - high*F(".36")
    assert len(margin) == 51 and min(margin.values()) > F(".74")
    assert 16272 in margin
    print("Smallest change into a fresh perpendicular offset", gap)
    print("Yaw bins", len(margin), "minimum V - high*U", float(min(margin.values())))
    # In the next octant atan2s returns 16384 plus a table entry.
    first = min(16384 + b for b in atan if 16384 + b >= 16272 + gap)
    print("First table yaw on the overshoot side of +16272", first)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this calculation")
    check()
