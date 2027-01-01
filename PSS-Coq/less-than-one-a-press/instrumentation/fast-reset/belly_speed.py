"""Rational envelope for repeated stomach-slide updates in the rail region.

The inequalities consume the scoped Rocq bounds documented in belly-rail.md.
This calculator does not execute a controller trajectory or certify Python
in Rocq. Model RN binary32, including gradual underflow. No added impulses.
"""
import csv
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "docs"))
from wall_geometry import read_sines

EPS = Q(1, 2**22)
ETA = Q(1, 2**149)
SQERR = Q(1, 4)  # ChargeLimit.speed_err


def up(x):
    """Envelope for the absolute value after a round, allowing underflow."""
    assert 0 <= x < 2**100
    return (1+EPS)*x + ETA


def slow_component():
    # If the old norm is at most 20, each component is below 21.
    # SlideCarry.delta_small allows 5.9 on each shear, including the
    # updated X used in Z. A skipped normalization stays below 27.
    assert 20**2 + SQERR < 21**2 and up(21+Q(59,10)) < 27
    # For a rotated component a and t = RN(RN(a²)+RN(b²)), t >= RN(a²).
    # When t > 0 it is >= ETA. Thus (1-EPS)*a² <= t+ETA <= 2*t.
    # RN(sqrt(t)) >= (1-2*EPS)*sqrt(t), since sqrt(t) >= 2**-75.
    assert ETA < EPS*Q(1,2**75)
    assert (1-2*EPS)*Q(1,2**75) > Q(1,2**76)
    ratio = Q(142,100)
    assert 2 < ratio**2 * (1-EPS) * (1-2*EPS)**2
    # Even if the product a*old rounds subnormal, ETA/new <= ETA*2**76.
    quotient = up((1+EPS)*ratio*20 + ETA*2**76)
    assert max(quotient,27) < 29
    # BellyStep.ranges, TwinPillar.drag and SlideCarry.applied.
    slope = Q(17,8) + Q(1,2048)
    speed = (29+slope)*Q(1001,1000) + Q(1,10)
    assert speed < 32
    return speed


def next_slide():
    # For old norm 20..101 BellyStep.component gives 103.99 per axis.
    # The bound below uses the uncapped movement, even for a cap frame.
    component = max(slow_component(), Q(10399,100))
    assert 2*component**2 + SQERR < 148**2
    # The forward correction only multiplies a negative cosine by a
    # nonnegative factor for nonnegative forward speed.
    assert up(Q(1,2)+up(up(Q(1,2)*148)/100)) < 2
    # No cap -> norm <=100. Otherwise SlideCarry.capped -> norm <=101.
    # A wall reflection reads that stored norm. Bound the 0.9 multiply
    # with slack for its double evaluation and conversion to float.
    reflected = up(up(Q(901,1000)*101))
    assert 4 < reflected < 92
    table = list(map(Q,read_sines()))
    assert max(map(abs,table)) <= 1
    # read_sines returns one period. Wrap the last quadrant explicitly.
    assert len(table) == 4096
    ss = max(a*a+b*b for a,b in zip(table, table[1024:]+table[:1024]))
    assert ss <= Q(1000001,1000000)
    # Component error < 0.001 for the final multiplication by sin/cos.
    e = Q(1,1000)
    assert up(92)-92 < e
    after = 92**2*ss + 4*92*e + 2*e**2 + SQERR
    assert after < 93**2
    # A retained attack flag can cause mario_set_forward_vel(-48) before
    # slide steering. It replaces the old velocity. Bound every facing,
    # including the subsequent norm computation, without placing Mario.
    assert up(48)-48 < e
    assert 48**2*ss + 4*48*e + 2*e**2 + SQERR < 49**2
    return component


def growth():
    """Old norm <= limit gives next stored norm <= limit + 4 for 46..101."""
    assert Q(142,100)**2 > 2
    slope = Q(17,8) + Q(1,2048)
    # Above 20: use the disc bound in TwinPillar.renorm, independent
    # slope components and 0.1 error per axis from SlideCarry.applied.
    # Below 20: each output component is below 32. Add 0.5 to pass
    # from Euclidean norm to speed32 using ChargeLimit.speed_err.
    assert 2*slow_component()**2+SQERR < 46**2
    for limit in range(46,102):
        moved = ((limit+Q(14,100)+Q(142,100)*slope)*Q(1001,1000)
                 + Q(142,100)*Q(1,10))
        assert moved + Q(1,2) < limit+4
        # If capped the stored norm is <=101, and the pre-cap norm
        # exceeded 100. Integer limit+4 must then be at least 101.
        bound = min(101,limit+4)
        s = up(up(Q(901,1000)*bound))
        e = Q(1,1000)
        assert 4<s<92 and s*s*Q(1000001,1000000)+4*s*e+2*e**2+SQERR < bound**2


def radius(update, kick=False):
    # Start at 46 and allow four more per update. The direct cell lemma
    # requires the component to be <= 4*r-0.01. At 26 use the uniform
    # component bound instead. Earlier radii have two units to spare.
    assert update >= 1
    # With the kick detector, start one growth step higher (50 > 49).
    # Any later reset is below that same starting allowance.
    return min(26, 12+update+int(kick))


def check_starts():
    # Use exact stored components printed as shortest binary64 decimals.
    with (HERE / "belly_inputs_windows.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 70 and sum(int(r["full_overlap"]) for r in rows) == 67
    for row in rows:
        x,y,z,v,a,b = (Q(float(row[k])) for k in ("x","y","z","speed","slideVx","slideVz"))
        assert -7484 <= int(x) <= -5087 and -4330 <= int(z) <= -1265
        assert y == Q(float(row["floorHeight"])) and y <= -Q(7755829,2000)
        assert abs(v) <= 148 and a*a+b*b+SQERR <= 46**2
    print(len(rows), "controller arrivals inside the speed and height assumptions")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("Old norm <=20, component below 32. All cases through 101 at most",
          float(next_slide()), "per axis. Reflected norm below 93.")
    growth()
    check_starts()
