"""Offline direct-flight screen. Use Python 3.10+ with no extra packages.

Exact arithmetic matches Drift and SkipFlight. Recorded coordinates are
rounded in the direction that makes the test easier to pass. The goal
is approach to a generous rectangle. It does not imply a pickup.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Launch:
    name: str
    x: int
    y: int
    z: int
    speed: Q  # rounded UP
    checked: tuple[int, int]  # strict Rocq bounds in hundredths


# carry544.md and height1021.md. Use the first airborne state after
# resolving the ground action and the edge. Gravity starts at rest or
# is already downward. A freefall landing gives no new slide rebound.
LAUNCHES = (
    Launch("1220/521", 1455, -1911, -2508, Q("118.556"), (21110, 13403)),
    Launch("894/524", 1506, -1923, -2864, Q("118.479"), (21740, 14027)),
    Launch("1040/546", 1290, -2166, -5238, Q("120.974"), (27246, 17266)),
    Launch("1021/565", -116, -2547, -5707, Q("88.830"), (30054, 18243)),
)


def radius(v, n):
    return Q(1000001, 1000000) * n * (v + Q(5, 4) + Q(2, 25) * (n + 1))


def required_squared(start, credit=500, target_x=-6000, target_z=5400):
    return max(0, start.x - target_x - credit)**2 + max(0, target_z - start.z - credit)**2


def strict_hundredths(d2, n):
    """Largest integer c for which even speed c/100 is strictly short."""
    if n <= 0:
        raise ValueError("No airborne update in the time budget")
    lo, hi = 4000, 4001
    if radius(Q(lo, 100), n)**2 >= d2:
        return None
    while radius(Q(hi, 100), n)**2 < d2:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if radius(Q(mid, 100), n)**2 < d2:
            lo = mid
        else:
            hi = mid
    return lo


def report():
    print("start   bounce   updates   > speed   >= updates at recorded speed   >= extra Y")
    for start in LAUNCHES:
        d2 = required_squared(start)
        k = next(j for j in range(1, isqrt(d2) + 2) if radius(start.speed, j)**2 >= d2)
        for b, grant in enumerate((5483, 7314)):
            n = (start.y + grant) // 75
            c = strict_hundredths(d2, n)
            assert c >= start.checked[b]
            assert radius(Q(c, 100), n)**2 < d2 <= radius(Q(c + 1, 100), n)**2
            # Additional lift in the ordinary vertical inequality, not a way
            # to produce that lift. Neither this nor the speed is sufficient.
            extra = max(0, 75*k - grant - start.y)
            print(f"{start.name:10s} {b:2d} {n:8d} {c/100:10.2f} {k:19d} {extra:18d}")


if __name__ == "__main__":
    report()
