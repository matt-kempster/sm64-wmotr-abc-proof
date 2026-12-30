"""Prepared direct-1597 tails in JP. Only the vertical history is derived.
See direct_tail_jp.md for the assumptions and the two action controls.
"""
from pathlib import Path
import math
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, CENTER, frame, compact, survey
from pin_launch_jp import raw_table, aim
from rory_pin import initial
from rory_landing import FREEFALL
from controller_transitions import alternatives, WIDTH
from collections import Counter

AIR = 0x0300088e
HEIGHTS = (-210.667526, -210.966675, -210.659744, -210.958893, -211.397995, -211.886948)
YAW = -23584
SPEED = 295.
ANGLE = (YAW & ~15) * math.pi / 32768
DX, DZ = math.sin(ANGLE), math.cos(ANGLE)
X0, Z0 = 1505 - DX * (3*SPEED-6*1.35), -2786 - DZ * (3*SPEED-6*1.35)


def f32(x):
    return struct.unpack('<f', struct.pack('<f', x))[0]


def y_at(h, n):
    y = f32(h)
    for j in range(n):
        for _ in range(4):
            y = f32(y - min(j, 18.75))
    return y


def branches(g, s, held, start):
    saved = g.save_state()
    outcomes = Counter()
    states = Counter()
    for _, _, seq in alternatives(CENTER):
        g.load_state(saved)
        on_target = start == 34
        for t in range(start, max(36, start+len(seq))):
            p = frame(g, s, seq[t-start] if t-start < len(seq) else CENTER, held)
            assert p is not None
            if t == 33:
                states[p["action"], g.read("gMarioState.actionState")] += 1
                on_target = (p["floor"] == 1541
                             and 1489 <= p["x"] <= 1512 and -2788 <= p["z"] <= -2765
                             and -23600 <= p["yaw"] <= -23505 and 288.390625 <= p["speed"] <= 291.5)
            if t == 34 and on_target:
                outcomes[p["action"]] += 1
    g.load_state(saved)
    print("branches", held, start, WIDTH, "all by 33", dict(states), "on target then", dict(outcomes))


def run(g, s, root, table, held, h, mode, verbose=False, grid=False):
    x = {'east': 2276., 'inside': 2275.999}.get(mode, X0)
    y = y_at(h, 30)
    initial(g, root, s, (x, y, Z0, SPEED, YAW))
    floor = f32(-f32(f32(int(Z0)*(-.09928198903799057))+1656.4080810546875)/.9950593709945679)
    if mode == 'east':
        floor = -8191.
        g.write('gMarioState.floor', next(a for a, f in s.items() if f == 1652))
    for key, value in [('action', FREEFALL if mode == 'free' else AIR),
                       ('actionTimer', 0 if mode == 'free' else 30),
                       ('actionState', int(mode == 'spent')),
                       ('vel[1]', -75.), ('peakHeight', h), ('floorHeight', floor)]:
        g.write('gMarioState.'+key, value)
    g.write('gCameraMovementFlags', 0)
    trace = []
    if verbose:
        print('begin', mode, held, f32(h), f32(x), y, f32(Z0), y-floor)
    for j in range(31, 36):
        if mode == 'direct' and h == HEIGHTS[0] and j <= 34:
            branches(g, s, held, j)
        pad = CENTER
        if mode in ('east', 'free') and j == 33:
            pad = aim(table, YAW, g.read('gMarioState.area.camera.yaw'), 16384)
        p = frame(g, s, pad, held)
        assert p is not None
        p['timer'] = g.read('gMarioState.actionTimer')
        p['state'] = g.read('gMarioState.actionState')
        p['side'] = p['vx']*DZ-p['vz']*DX
        if verbose:
            print(j, pad, compact(p), p['timer'], p['state'], p['y']-p['floorHeight'], p['side'])
        trace.append(p)
        if grid and j == 33:
            assert mode == 'direct'
            post = g.save_state()
            survey(g, s, post, held)
            g.load_state(post)
    return trace


def main():
    for held in (True, False):
        g, s = S["start"](OPEN, held)
        root = g.save_state()
        table = raw_table(g)
        for mode in ('direct', 'spent', 'free', 'inside', 'east'):
            for i, h in enumerate(HEIGHTS):
                a, b, c, d, e = run(g, s, root, table, held, h, mode,
                                     held and i == 0, '--grid' in sys.argv and
                                     held and i == 0 and mode == 'direct')
                assert (a['y'], b['y']) == (y_at(h, 31), y_at(h, 32))
                assert a['vy'] == b['vy'] == -75.
                assert all(p['floor'] == 1541 and not p['pushes'] for p in (a, b, c))
                assert c['yaw'] == YAW and 290.94 < c['speed'] < 290.96
                assert -2788 <= c['z'] <= -2765
                if mode in ('free', 'east'):
                    assert a['act'] == b['act'] == FREEFALL
                    assert c['action'] == 'freefall land' and abs(c['side']-10) < .001
                else:
                    assert a['act'] == b['act'] == AIR
                    assert (a['timer'], b['timer']) == (31, 32)
                if mode in ('east', 'inside'):
                    assert c['x'] > 1590
                    if mode == 'east':
                        assert d['floor'] == 1584 and d['action'] == 'butt slide' and e['speed'] < -88
                else:
                    assert 1489 <= c['x'] <= 1512
                if mode in ('direct', 'inside'):
                    assert (c['act'], c['state'], c['timer'], c['vy']) == (AIR, 1, 33, 37.5)
                    assert d['action'] == 'backward air kb' and e['speed'] == -16
                    if mode == 'direct':
                        assert d['pushes'] == [894, 1050, 894, 894]
                if mode == 'spent':
                    assert c['action'] == 'butt slide'
                if mode in ('spent', 'free'):
                    assert d['act'] == AIR and d['timer'] == d['state'] == 0 and d['vy'] == 0.
            print('passed', held, mode, len(HEIGHTS))


if __name__ == '__main__':
    main()
