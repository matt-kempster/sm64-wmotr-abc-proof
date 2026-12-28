"""Check the three BendSpeed contact examples against brake_hold.py.

Run with python -B brake_peaks.py. These are local calculator starts.
Use exact fractions for comparisons with the real inequalities in travel.
"""
from fractions import Fraction as Q
from struct import Struct

from brake_hold import CORNERS, MESH, SIN, braking, f, seed, start

WORD = Struct('<I')
SINGLE = Struct('<f')


def bits(x):
    return WORD.unpack(SINGLE.pack(x))[0]


def check(site, initial, heading, signs, road, skip, ticks, first, last):
    samples = []
    end, count, _, reason = braking(site, initial, heading, history=samples)
    assert count == skip + ticks and reason == 'left modeled floors'
    state = initial if not skip else samples[4 * skip - 1][4:]
    assert bits(state[3]) == first and state[4] == road and bits(end[3]) == last

    # In the corner's axes each inward wall normal has positive components.
    axes = (0, 2)
    normals = [[Q(MESH[w][i]) * sign for i, sign in zip(axes, signs)]
               for w in site.pair]
    trig = SIN[heading // 16], SIN[(heading // 16 + 1024) % 4096]
    previous = None
    worst = Q(0)
    for row in samples[4 * skip:4 * count]:
        _, _, low, high, x, y, z, v, floor = row
        assert low == site.pair and not high and floor == road
        ny = MESH[road][1]
        proposal = [Q(f(state[i] + f(ny * (f(s * v) / 4))) - origin) * sign
                    for i, s, origin, sign in zip(axes, trig, (site.x, site.z), signs)]
        assert max(proposal) <= 0
        offsets = [sum(a * b for a, b in zip(n, proposal)) for n in normals]
        assert min(offsets) >= -Q(481, 20)
        if previous is not None:
            for i in range(2):
                delta = signs[i] * Q(trig[i]) * Q(v) * Q(ny) / 4
                worst = max(worst, abs(previous[i] + delta - proposal[i]))
        previous = [p + sum(n[i] * (24 - d) for n, d in zip(normals, offsets))
                    for i, p in enumerate(proposal)]
        state = x, y, z, v, floor
    assert worst <= Q(1, 50)
    print(site.pair, road, ticks, end[3], 'paired transitions', ticks * 4 - 1,
          'largest axis discrepancy', float(worst))


if __name__ == '__main__':
    lower, upper, tunnel = CORNERS[1:4]
    check(lower, start(lower, -1910.2825927734375, -4100.0546875, 190.4584197998047),
          -25552, (1, 1), 1466, 0, 254, 1128166747, 1136486823)
    check(upper, seed(upper, 24832, 200), 24832, (-1, 1), 826, 100, 128,
          1133204337, 1136531057)
    check(tunnel, seed(tunnel, 7152, 200), 7152, (-1, -1), 855, 162, 205,
          1133252493, 1136557708)
