"""Facing and travel checks for the supplied floor-1404 charge.

This is an exact-rational calculator, independent of the Rocq ceiling.
No raw-stick discretization is needed for the inequalities below.
"""
from fractions import Fraction as F


def slide_correction(d):
    # update_sliding_angle receives a signed 16-bit offset.
    if 0 < d <= 16384:
        return max(0, d - 512)
    if -16384 < d < 0:
        return min(0, d + 512)
    if 16384 < d < 32768:
        return min(32768, d + 512)
    if -32768 < d < -16384:
        return max(-32768, d - 512)
    return d


def facing():
    offsets = range(-32768, 32768)
    cap = max(abs(d - slide_correction(d)) for d in offsets)
    assert cap == 512
    assert [d for d in offsets if slide_correction(d) == -16384] == [-16384]
    for i, start in [(6408, 15587), (6704, 25315), (6733, -32147)]:
        delta = abs((start + 112 + 32768) % 65536 - 32768)
        print(i, "yaw distance", delta, "at least", (delta + cap - 1) // cap,
              "ordinary updates")
        assert (start + 112) % cap != 0
    # A face change other than 0 or +/-512 ends aligned or opposite.
    assert all(slide_correction(d) in (0, -32768, 32768) or
               (slide_correction(d) - d) % cap == 0 for d in offsets)


def repeat_heading():
    # 16384 - gArctanTable[11] = 16272. Widen both boundaries of
    # [10.5/1024, 11.5/1024) for rounding in the positive X octant.
    lo, hi, side = F('.01025'), F('.01124'), F('.05001')
    assert lo < F('10.5')/1024 < F('11.5')/1024 < hi
    # Old x > 0, lo*x <= z <= hi*x. Before friction, the new
    # x component is <= A*x+.351. The new z component is >= B*x+1.049.
    # B is negative so the larger normalization factor is conservative.
    a = (1 + hi*side)*F('1.002')
    b = (lo - side*(1 + hi*side))*F('1.002')
    assert b < 0
    margin = F('1.049') - hi*F('.351') + (b-hi*a)*F('20.4')
    assert margin > 0
    print("For 0 < X velocity <= 20.4, new Z minus .01124 X before loss >=", float(margin))
    # The common positive loss factor preserves the strict inequality.
    # This excludes staying in the bin, not arriving from a different one.


def down():
    # Before a reflection, x,z below are velocity components.
    # v <= z <= r and |x| <= m*z. Sample 6733 starts in this cone.
    v, r, m = F('23.254'), F('23.30'), F('.06')
    assert v < F('23.25443458557129') and m*v > F('1.3886241912841797')
    assert F('23.25444')**2 + F('1.38863')**2 < r*r
    # Track Z - .02765 X. The 783/784 wall corrections point in a
    # direction of nonnegative progress on this axis. Account separately
    # for .02 position error per movement and at least .99 floor scale.
    tilt = F('.02765')
    start = F('-2239') + tilt*5927
    limit = -1840 + tilt*5900
    distance = F(0)
    for k in range(1, 29):
        # k_side <= .05001 in magnitude. Normalization in [.998,1.002].
        # After steering add the slope push plus rounding, |X| <= .351
        # and Z >= 1.049 for the three specified faces. Friction is shared.
        a = (m + F('.05001')) * F('1.002')
        b = (1 - F('.05001') * (m + F('.05001'))) * F('.998')
        assert b > 0 and v > 0
        # A positive-denominator linear fraction is monotone or constant.
        m = max((a*w + F('.351')) / (b*w + F('1.049')) for w in (v, r))
        v = (b*v + F('1.049')) * F('.95')
        # Round outwards to keep the integer arithmetic small.
        m = F(-(-m*100000 // 1), 100000)
        v = F(v*100000 // 1, 100000)
        # HillFuel normalization slack and a push norm <= 1.28.
        assert (r+F('.001'))**2 >= r*r+F('.04')
        assert (r+F('1.281'))*F('1.0000015') <= r+F('1.30')
        r += F('1.30')
        assert v > 0 and 1 - tilt*m > 0
        distance += F('.99') * v * (1 - tilt*m) - F('.02')
        if k in (10, 20, 28):
            print(k, "z speed >=", float(v), "ratio <=", float(m),
                  "travel >=", float(distance))
    assert start + distance > limit
    print("Allowed projected travel", float(limit-start))
    # After 28 updates a return to this part of the wall must undo progress.
    # Earlier than that the facing is incompatible even with +/-512 each poll.
    assert 28*512 < 32035


if __name__ == '__main__':
    facing()
    repeat_heading()
    down()
