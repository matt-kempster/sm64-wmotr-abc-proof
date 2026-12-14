"""Check instances of ChargeLimit.release_limits on JP controller replays."""
import argparse
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
E = runpy.run_path(str(HERE.parent / 'east-charge/verify.py'))


def cases(movie):
    low = movie.read_bytes()[1024:1024 + 4 * 1987]
    assert hashlib.sha256(low).hexdigest() == 'db753f5dfd491f3aed79217f4796d24716562bc627a1047268e3d353b14b4b01'
    yield 1131, 767, list(struct.iter_unpack('>Hbb', low)), -401.37518310546875
    yield 982, 768, E['pads'](movie)[:3584], E['PEAK']


def f(x):
    return struct.unpack('>f', struct.pack('>f', x))[0]


def bits(x):
    return struct.unpack('>I', struct.pack('>f', x))[0]


def length(x, z):
    return f(math.sqrt(f(f(x*x) + f(z*z))))


def s16(yaw):
    return ((yaw + 32768) & 65535) - 32768


def replay(floor, wall, pads, record):
    game = E['STAGE']['enter_slide'](False)

    def read(field):
        return game.read('gMarioState.' + field)

    def trig(yaw):
        i = (yaw & 65535) >> 4
        return game.read(f'gSineTable[{i}]'), game.read(f'gSineTable[{(i + 1024) % 4096}]')

    def angle(z, x):
        # All four sticks and both floor normals are in this sector.
        assert z > 0 and z >= abs(x)
        index = int(f(f(abs(x) / z) * 1024 + 0.5))
        r = game.read(f'gArctanTable[{index}]')
        return -r if x < 0 else r

    def intended(q):
        def trim(v):
            return v + 6 if v <= -8 else v - 6 if v >= 8 else 0

        x, y = map(trim, q[1:])
        m = length(x, y)
        if m > 64:
            scale = f(64 / m)
            x, y, m = f(x * scale), f(y * scale), 64
        assert m > 0 and read('squishTimer') == 0
        return s16(angle(-y, x) + read('area.camera.yaw')), f(f(m / 64)**2)

    def compare(q, yaw, mag, x, z, forward):
        E['advance'](game, False, q)
        assert read('intendedYaw') == yaw and read('intendedMag') / 32 == mag
        actual = (*read('vel')[::2], read('forwardVel'))
        assert tuple(map(bits, actual)) == tuple(map(bits, (x, z, forward))), (actual, x, z, forward)

    for _, q in E['inputs'](pads[:-2], False):
        E['advance'](game, False, q)

    # Reconstruct the air return from the previous departure and raw input.
    qa, qg = pads[-2:]
    assert qa[0] == qg[0] == 0
    assert read('action') == E['AIR'] and read('pos[2]') == -1828
    prev_speed, face = read('forwardVel'), read('faceAngle[1]')
    assert prev_speed < -300
    yaw, mag = intended(qa)
    side, straight = trig(yaw - face)
    speed = f(f(f(prev_speed + f(.35)) + f(f(mag * straight) * 1.5)) + 2)
    across = f(f(mag * side) * 10)
    si, co = trig(face)
    sx, sz = trig(face + 0x4000)
    x = f(f(si * speed) + f(sx * across))
    z = f(f(co * speed) + f(sz * across))
    qz = f(-1828 + f(z / 4))
    assert abs(x) <= 1 and 0 <= z <= 400 + 1/4096
    assert abs(f(-qz - 1778)) <= 50
    compare(qa, yaw, mag, x, z, speed)
    assert read('action') == E['LAND'] and read('pos[2]') == -1828
    assert (x, z) == (read('slideVelX'), read('slideVelZ'))
    pushes = [e for e in game.frame_log() if e['type'] == 'FLT_WALL_PUSH']
    assert pushes[0]['surface'] + 683 == wall and pushes[0]['from'][2] == qz
    surface = f'sSurfacePool[{floor - 683}]'
    assert read('floor') == game.address(surface)

    # Reconstruct update_sliding, including the use of the new X in the Z update.
    yaw, mag = intended(qg)
    side, straight = trig(yaw - read('slideYaw'))
    loss = f(f(f(mag * straight) * f(.02)) + f(.98))
    old = length(x, z)
    a = f(x + f(f(f(z * mag) * side) * f(.05)))
    b = f(z - f(f(f(a * mag) * side) * f(.05)))
    new = length(a, b)
    nx, nz = (game.read(surface + '.normal.' + k) for k in 'xz')
    slope = angle(nz, nx)
    si, co = trig(slope)
    gain = f(10 * length(nx, nz))
    assert bits(gain) == {982: 1066372184, 1131: 1068719410}[floor]
    assert old > 0 and abs(a) <= 512 and abs(b) <= 512 and new >= 300
    assert Fraction(si)**2 + Fraction(co)**2 <= Fraction(10001, 10000) and 0 <= loss <= 1

    def component(v, t):
        scaled = f(f(v * old) / new)
        return f(f(scaled + f(gain * t)) * loss)

    vx, vz = component(a, si), component(b, co)
    assert abs(s16(read('faceAngle[1]') - angle(vz, vx))) > 0x4000
    release = -length(vx, vz)
    assert release == record and abs(release) < {982: 401.126, 1131: 401.406}[floor]
    compare(qg, yaw, mag, vx, vz, release)
    assert read('action') == E['AIR'] and read('floorAngle') == slope
    print(f'{floor} samples {len(pads)-1}/{len(pads)}, sticks {qa[1:]} and {qg[1:]}')
    print(f'  air X,Z {x}, {z}, query Z {qz}, old {old}')
    print(f'  rotated {a}, {b}, new {new}, slope {slope}, loss {loss}')
    print(f'  release {release} (0x{bits(release):08x})')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    args = parser.parse_args()
    for case in cases(args.movie):
        replay(*case)
