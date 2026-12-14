"""Reconstruct the two air updates and two releases of the delayed 982 example."""
import argparse
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
C = runpy.run_path(str(HERE.parent / 'charge-conditions/verify.py'))
O = runpy.run_path(str(HERE.parent / 'oblique-982/verify.py'))
E, f, length = (C[k] for k in ('E', 'f', 'length'))


def replay(movie, held):
    g = E['STAGE']['enter_slide'](held)
    floor = g.address('sSurfacePool[299]')

    def read(k):
        return g.read('gMarioState.' + k)

    def trig(yaw):
        i = (yaw & 65535) >> 4
        s, c = [g.read(f'gSineTable[{j % 4096}]') for j in (i, i + 1024)]
        assert Fraction(s)**2 + Fraction(c)**2 <= Fraction(1000001, 1000000)
        return s, c

    def steer(yaw):
        mag = read('intendedMag') / 32
        assert 0 <= mag <= 1
        return mag, *trig(read('intendedYaw') - yaw)

    for n, pad in E['inputs'](O['inputs'](movie)[:3587], held):
        E['advance'](g, held, pad)
        if n < 3583:
            continue
        assert read('pos[2]') == -1828
        if n == 3583:
            assert read('action') == E['LAND'] and read('floor') == floor
            x, z = read('slideVelX'), read('slideVelZ')
            assert -28 <= x < 0 and 0 <= z <= 400 + 1/4096
            qz = f(-1828 + f(z / 4))
            pushes = [e for e in g.frame_log() if e['type'] == 'FLT_WALL_PUSH']
            assert pushes[0]['surface'] + 683 == 768
            assert pushes[0]['from'][2] == qz and abs(f(-qz - 1778)) <= 50
            slide = read('slideYaw')
        elif n in (3584, 3587):
            mag, t, forward = steer(slide)
            loss = f(f(f(mag * forward) * f(.02)) + f(.98))
            old = length(x, z)
            a = f(x + f(f(f(z * mag) * t) * f(.05)))
            b = f(z - f(f(f(a * mag) * t) * f(.05)))
            new = length(a, b)
            assert 0 <= loss <= 1 and abs(a) <= 512 and abs(b) <= 512
            assert min(old, new) >= 300 and read('floorAngle') == -102
            si, co = trig(read('floorAngle'))
            assert si <= 0
            gain = 1.1214704513549805
            vx, vz = (f(f(f(f(v * old) / new) + f(gain * k)) * loss)
                      for v, k in ((a, si), (b, co)))
            assert vx > 0 and [vx, vz] == read('vel')[::2]
            speed = -length(vx, vz)
            assert read('forwardVel') == speed and read('action') == E['AIR']
            assert speed == {3584: -401.022705078125, 3587: -399.81732177734375}[n]
            face = read('faceAngle[1]')
            print('Release', n, old, speed)
        else:
            assert read('faceAngle[1]') == face
            mag, t, forward = steer(face)
            q, lateral = f(mag * forward), f(mag * t)
            assert abs(q) <= 1 and abs(lateral) <= 1
            speed = f(f(f(speed + f(.35)) + f(q * 1.5)) + 2)
            side = f(lateral * 10)
            u, w = trig(face)
            assert trig(face + 16384) == (w, -u)
            x = f(f(speed * u) + f(side * w))
            z = f(f(speed * w) + f(side * -u))
            assert [x, z] == [read('slideVelX'), read('slideVelZ')]
            assert read('forwardVel') == speed
            assert read('action') == (E['AIR'] if n == 3585 else E['LAND'])
            assert read('floor') == floor
            slide = read('slideYaw')
            print('Air', n, q, lateral, speed, x, z)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    args = parser.parse_args()
    for held in (False, True):
        replay(args.movie, held)
