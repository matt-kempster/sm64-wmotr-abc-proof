"""Direction, time and linked-speed bounds for a positive airborne flight.

Only generated course data is needed. A nonnegative result in this screen
is undecided. In particular, it is not a sequence of controller inputs.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import isqrt
import sys

from wall_geometry import read_sines

SCALE = 1 << 34
UNIT = 100000


@lru_cache(maxsize=1)
def fixed_sines():
    values = read_sines()
    assert len(values) == 4096
    assert all((a * SCALE).is_integer() for a in values)
    return [int(a * SCALE) for a in values]


@dataclass(frozen=True)
class Profile:
    name: str
    lo: int
    hi: int
    cap: int
    x: int = 1
    z: int = 1

    @property
    def size(self):
        return 1 + isqrt(1000001 * (self.x**2 + self.z**2) - 1)

    @lru_cache(maxsize=256)
    def factors(self):
        s = fixed_sines()
        assert -65536 <= self.lo - 513*self.cap
        assert self.hi + 513*self.cap < 65536
        assert self.lo <= self.hi
        weights = [self.x*s[k] + self.z*s[(k + 1024) % 4096] for k in range(4096)]
        result = []
        low, high = self.lo//16, self.hi//16
        peak = max(weights[k % 4096] for k in range(low, high+1))
        for step in range(self.cap+1):
            before = (self.lo - 513*step)//16
            after = (self.hi + 513*step)//16
            for k in range(before, low):
                peak = max(peak, weights[k % 4096])
            for k in range(high+1, after+1):
                peak = max(peak, weights[k % 4096])
            low, high = before, after
            result.append(-((-1000*peak)//SCALE))
        return tuple(result)

    def coq(self):
        f = self.factors()
        values = ";\n  ".join(";".join(str(v) for v in f[i:i+10])
                               for i in range(0, len(f), 10))
        return (f"Definition {self.name} := make ({self.lo}) ({self.hi}) "
                f"{self.cap} ({self.x}) ({self.z}) {self.size}\n [{values}].")

    def score(self, n, q, low, high, drift_from=1):
        """Upper bound in units of 1/100000. q is a limit on turns.

        Move i uses speed v0 plus all changes through i. Collect the
        coefficient of each change and choose its most generous endpoint.
        Allow drift on every move unless asked for a delayed start.
        """
        assert 0 <= q <= self.cap and n >= 0 and low <= high
        f = self.factors()
        weights = f[1:min(q, n)+1] + (f[q],)*max(0, n-q)
        tail = sum(weights)
        budget = 100*max(tail*low, tail*high)
        for i, weight in enumerate(weights, 1):
            budget += max(-286*tail, 16*tail)
            if i >= drift_from:
                budget += 1000*self.size
            tail -= weight
        assert tail == 0
        return budget

    def upper(self, lo_n, hi_n, q, low, high, drift_from=1):
        return max((self.score(n, q, low, high, drift_from), n)
                   for n in range(lo_n, hi_n+1))


BEND = Profile("bend", -26500, -24500, 61)
PAIR = Profile("paired", -25856, -25169, 62)
ARCH = Profile("arch", -25080, -24069, 51)
LEFT = Profile("post", -24602, -24602, 54)
PROFILES = [BEND, PAIR, ARCH, LEFT]
NORTH = [Profile(p.name+"Z", p.lo, p.hi, p.cap, 0, 1) for p in (ARCH, LEFT)]


def report():
    print("site  low high turns  steps   peak   upper X+Z  correction needed")
    for p in PROFILES:
        if p in (BEND, PAIR):
            rows = [(36, 512, n, 0, n, 4350) for n in (56, 58, 59, 60, 61) if n <= p.cap]
        elif p == ARCH:
            rows = [(v, 274, q, 20, 73, -1400)
                    for v, q in [(160, 30), (180, 31), (200, 32), (230, 34),
                                 (260, 35), (260, 36), (260, 37)]]
        else:
            rows = [(270, 274, q, 20, 73, -1135) for q in (36, 37, 38, 39)]
        for low, high, q, start, end, target in rows:
            top, n = p.upper(start, end, q, low, high)
            print(f"{p.name:5} {low:3} {high:4} {q:3} {start:3}-{end:<3} {n:4} "
                  f"{top/UNIT:13.5f} {(target*UNIT-top)/UNIT:12.5f}")


def before_rebound():
    print("Early-flight screen. Each entry bounds full moves before external corrections.")
    for xz, z in zip((ARCH, LEFT), NORTH):
        n = xz.cap
        for direction, first, last, low, high in [(z, 0, 34, 0, 512),
                (z, 0, n, 0, 195), (z, 0, n, 0, 270), (xz, 35, n, 270, 512)]:
            amount, peak = direction.upper(first, last, last, low, high)
            print(f"{direction.name:6} {first:2}-{last:2} speed {low:3}-{high:3} "
                  f"peak {peak:2} upper {amount/UNIT:11.5f}")


if __name__ == "__main__":
    if "--coq" in sys.argv:
        for profile in PROFILES + NORTH:
            print(profile.coq())
    else:
        report()
        before_rebound()
