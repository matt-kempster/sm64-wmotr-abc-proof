"""Check the Oblique982 hypotheses on Kieran's opening and the JP east charge."""
import argparse
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE.parent / 'charge-conditions/verify.py'))
E, f, length = (C[k] for k in ('E', 'f', 'length'))


def replay(movie):
    g = E['STAGE']['enter_slide'](False)
    floor = g.address('sSurfacePool[299]')

    def read(k):
        return g.read('gMarioState.' + k)

    def trig(yaw):
        i = (yaw & 65535) >> 4
        s, c = [g.read(f'gSineTable[{j % 4096}]') for j in (i, i + 1024)]
        assert Fraction(s)**2 + Fraction(c)**2 <= Fraction(10001, 10000)
        return s, c

    all_returns = 0
    high = []
    for n, pad in E['inputs'](E['pads'](movie)[:3584], False):
        E['advance'](g, False, pad)
        if n < 916:
            continue
        assert read('pos[2]') == -1828
        pushes = [e for e in g.frame_log() if e['type'] == 'FLT_WALL_PUSH']
        assert pushes and all(e['surface'] + 683 == 768 for e in pushes)
        assert (read('faceAngle[1]') - read('slideYaw')) % 65536 == 32768
        if n % 2:
            all_returns += 1
            assert read('action') == E['LAND'] and read('floor') == floor
            assert read('pos[0]') <= -5742
            x, z = read('slideVelX'), read('slideVelZ')
            assert -28 <= x < 0 and 0 <= z <= 400 + 1/4096
            assert [x, z] == read('vel')[::2]
            qz = f(-1828 + f(z / 4))
            assert pushes[0]['from'][2] == qz and abs(f(-qz - 1778)) <= 50
            old = length(x, z)
            slide = read('slideYaw')
            continue
        assert read('action') == E['AIR'] and read('pos[0]') > -5742
        assert read('vel[0]') > 0
        if n == 916 or old < 300:
            continue
        m = read('intendedMag') / 32
        t, forward = trig(read('intendedYaw') - slide)
        loss = f(f(f(m * forward) * f(.02)) + f(.98))
        assert 0 <= m <= 1 and 0 <= loss <= 1
        a = f(x + f(f(f(z * m) * t) * f(.05)))
        b = f(z - f(f(f(a * m) * t) * f(.05)))
        new = length(a, b)
        assert abs(a) <= 512 and abs(b) <= 512 and new >= 300
        assert read('floorAngle') == -102
        si, co = trig(read('floorAngle'))
        assert si <= 0
        gain = 1.1214704513549805
        vx, vz = (f(f(f(f(v * old) / new) + f(gain * k)) * loss)
                  for v, k in ((a, si), (b, co)))
        assert [vx, vz] == read('vel')[::2]
        assert read('forwardVel') == -length(vx, vz)
        high.append((n, x, read('forwardVel')))
    assert all_returns == 1334
    print('Air returns', all_returns, 'high speed pairs', len(high))
    print('First and last', high[0], high[-1], 'most sideways', min(high, key=lambda h: h[1]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    replay(parser.parse_args().movie)
