"""Rational bounds for a dry ordinary ground slide anywhere in PSS.

Consumes existing local Rocq bounds and both generated maps, never a
supplied in-game state. See docs/wall-hug.md for scope and source links.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from belly_speed import EPS, ETA, SQERR, up
from wall_geometry import read_mesh, read_sines


def sqrt_up(x):
    """Strict rational ceiling to one millionth."""
    return Q(isqrt(int(x * 10**12)) + 1, 10**6)


def geometry():
    table = list(map(Q, read_sines()))
    assert len(table) == 4096 and max(map(abs, table)) <= 1
    trig = [x*x + z*z for x, z in zip(table, table[1024:] + table[:1024])]
    assert Q(999999, 10**6) <= min(trig) <= max(trig) <= Q(1000001, 10**6)
    # Include every triangle, even walls, ceilings and death planes.
    rows = read_mesh()
    assert len(rows) == 1126
    biggest = Q(0)
    for nx, _, nz, *_ in rows.values():
        t = up(up(Q(nx)**2) + up(Q(nz)**2))
        biggest = max(biggest, up(10*up(sqrt_up(t))))
    assert biggest < 11
    return max(trig), biggest


def factor():
    # Absolute old forwardVel <=730, magnitude/32 <=1. The negative
    # cosine adjustment increases magnitude only on the negative side.
    assert up(Q(1, 2) + up(up(Q(1, 2)*730)/100)) < 5
    # Account for binary32 representations of .02, .92, .96 and .98.
    assert up(Q(2, 100)) < Q(20001, 10**6)
    assert up(Q(98, 100)) < Q(980001, 10**6)
    assert (1-EPS)*Q(92, 100)-ETA > Q(919, 1000)
    scale = Q(20001, 10**6)
    assert Q(919, 1000) - up(up(5)*scale) > Q(8, 10)
    assert up(Q(980001, 10**6) + up(up(1)*scale)) < Q(1001, 1000)


def short():
    # Old norm <20. ChargeLimit.speed_err and SlideCarry.delta_small
    # also cover skipping normalization. A positive new squared speed
    # t is >= ETA. Then (1-EPS)*a² <= t+ETA <= 2*t for either component.
    assert 20**2 + SQERR < 21**2 and up(21 + Q(59, 10)) < 27
    assert ETA < EPS*Q(1, 2**75)
    assert (1-2*EPS)*Q(1, 2**75) > Q(1, 2**76)
    ratio = Q(142, 100)
    assert 2 < ratio**2 * (1-EPS) * (1-2*EPS)**2
    assert max(up((1+EPS)*ratio*20 + ETA*2**76), 27) < 29
    # SlideCarry.applied covers each component with gain <=11.
    component = (29+11)*Q(1001, 1000) + Q(1, 10)
    assert 2*component**2 + SQERR < 58**2


def bounds():
    trig, gain = geometry()
    factor()
    short()
    # LipBound.renorm and ChargeLimit.speed_err at the 100 cap.
    stored = sqrt_up((100 + Q(6, 1000))**2 + SQERR)
    assert stored < Q(10001, 100)
    # Exact binary64 multiplier from Uphill.damp, with slack for its
    # double product and single conversion. The speed-four minimum
    # cannot enlarge this upper bound.
    multiplier = Q.from_float(0.9)
    assert multiplier == Q(8106479329266893, 2**53)
    bits, = struct.unpack('>Q', struct.pack('>d', float(multiplier)))
    assert bits == 4606281698874543309
    speed = max(4, up(up(stored*multiplier)))
    assert up(speed) - speed < Q(1, 1000)
    # Euclidean norm rounding term from final sin and cos products.
    root2 = Q(142, 100)
    assert root2**2 > 2
    reflected = sqrt_up((speed*sqrt_up(trig) + root2/1000)**2 + SQERR)
    assert reflected < Q(9001, 100) and reflected < stored < 101

    # For old norm 20..101 use TwinPillar.rotated and renorm, then
    # SlideCarry.applied. Slope components are a single gain times
    # the two table entries with final binary32 multiplication.
    assert up(gain) < 11 and up(gain)-gain < Q(1, 1000)
    slope = gain*sqrt_up(trig) + root2/1000
    def next_speed(old):
        moved = (old + Q(14, 100) + slope)*Q(1001, 1000) + root2/10
        return sqrt_up(moved*moved + SQERR)

    assert next_speed(reflected) < 101 and next_speed(stored) < 111
    # Every next update therefore supplies components below 512 and
    # a display below 730, closing the induction for another slide.
    print('4096 direction bins, 1126 faces in each build.')
    print('Speed32 upper bounds from rational enclosures')
    print('cap', float(stored), 'reflection', float(reflected))
    print('next slide after reflection', float(next_speed(reflected)))
    print('next slide after any ordinary slide', float(next_speed(stored)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    bounds()
