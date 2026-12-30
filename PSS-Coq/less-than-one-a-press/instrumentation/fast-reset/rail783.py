"""JP controller replay for the two approaches to the 783/981 ledge.

The castle start is inherited from the first visit. Change only pad inputs
in PSS. Optional comparisons branch at the preceding poll of each replay.
"""
import argparse
import csv
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from glance1067 import pads, tick, _driver, row, HERE, write


def stomach():
    p = pads()
    out = {i: p[i] for i in range(3585, 4447)}
    with (HERE / 'rail783_pads.csv').open(newline='') as f:
        for rec in csv.DictReader(f):
            lo, hi, b, x, y = map(int, rec.values())
            assert max(out) + 1 == lo <= hi <= 4620
            assert -128 <= x <= 127 and -128 <= y <= 127
            for i in range(lo, hi+1):
                assert b == (0x4000 if i == 4448 else 0)
                out[i] = b, x, y
    assert max(out) == 4620
    # Match the long straight and tune its last few dozen units to enter
    # the bend in phase. Only these 20 polls replace the shifted replay.
    out.update({i+5: p[i] for i in range(4616, 6707)})
    out[6281] = (0, -30, 65)
    out.update(dict.fromkeys(range(6282, 6301), (0, 45, 127)))
    return out


def observation(g, surfaces):
    def read(key):
        return g.read('gMarioState.' + key)
    return (read('action'), surfaces.get(read('floor')), surfaces.get(read('wall')),
            tuple(read('pos')), tuple(read('vel')), read('floorHeight'),
            read('forwardVel'), read('faceAngle[1]'), read('slideYaw'),
            read('slideVelX'), read('slideVelZ'))


def replay(movie, belly, buttons, grid):
    g, s = _driver()['S']['start'](movie, True)
    shift = 5 if belly else 0
    act = 'stomach slide' if belly else 'butt slide'
    inputs = stomach() if belly else pads()
    target = 6698 + shift
    trail = []
    count = 0
    fired = {}
    for n in range(3585, target + 9):
        pad = inputs[n]
        compare = buttons and 6380+shift <= n <= target
        all_sticks = grid and n in (target, target+1)
        if compare or all_sticks:
            saved = g.save_state()
            tick(g, pad, True)
            expected = observation(g, s)
            if compare:
                for held, b in product((True, False), (0, 8, 0x2000, 0x2008,
                                                       0x4000, 0x4008, 0x6000, 0x6008)):
                    if held and b == 0:
                        continue
                    g.load_state(saved)
                    tick(g, (b, *pad[1:]), held)
                    assert observation(g, s) == expected, (n, held, b)
                    count += 1
            if all_sticks:
                for x, y in product(range(-128, 128), repeat=2):
                    g.load_state(saved)
                    tick(g, (0, x, y), True)
                    action, floor, wall, pos, vel, height, *_ = observation(g, s)
                    assert action == expected[0] and floor == 1409 and pos[1] == height
                    assert vel[1] == 0
                    key = n, str(wall)
                    fired[key] = fired.get(key, 0) + 1
            g.load_state(saved)
        tick(g, pad, True)
        r = row(g, s, n)
        if n == 4245:
            assert 'box' in r['events']
        if n >= 4356:
            assert 'child' in r['events'] and 'pickup' not in r['events']
        if 4458 + int(belly) <= n <= target+8:
            assert r['action'] == act
        if 6380+shift <= n <= target:
            assert g.read('gMarioState.input') & 8
            assert -5940 <= int(r['x']) <= -5846 and -2610 <= int(r['z']) <= -1778
            assert r['y'] == g.read('gMarioState.floorHeight')
            assert g.read('gMarioState.vel[1]') == 0
            assert -4227927 <= 1000*r['y']+109*int(r['z']) <= -4224675
            assert '1067' not in r['wall']
        if n == target:
            assert r['wall'] == '783 783 783 783' and r['floor'] == 1409
            assert (int(r['x']), int(r['z']), r['y']) == (-5872, -2607, -16147987/4096)
        if belly and n == 6400:
            assert r['wall'] == '784 784 784 784' and r['floor'] == 1389
            root = g.save_state()
            tick(g, (0, 70, 0), True)
            assert g.read('gMarioState.intendedMag') == 32
            assert g.read('gMarioState.intendedYaw') - r['yaw'] == -16384
            alt = row(g, s, n+1)
            assert alt['action'] == act and alt['y'] == g.read('gMarioState.floorHeight')
            g.load_state(root)
        # Use actual sticks for the highlighted full-magnitude trig bins
        # in the separate freefall calculation. The real slide stays live.
        if belly and target-3 <= n <= target:
            x, y, delta = [(75, -10, -21664), (85, -19, -23136),
                           (68, -22, -24416), (84, -33, -25616)][n-target+3]
            root = g.save_state()
            tick(g, (0, x, y), True)
            assert g.read('gMarioState.intendedMag') == 32
            rel = (g.read('gMarioState.intendedYaw') - r['yaw'] + 32768) % 65536 - 32768
            assert rel // 16 * 16 == delta
            alt = row(g, s, n+1)
            assert alt['action'] == act and alt['y'] == g.read('gMarioState.floorHeight')
            if n == target:
                assert '1067' in alt['wall'].split()
            g.load_state(root)
        if n == target + 1:
            assert r['wall'] == '783 783 783 1067'
        if n in (4245, 4356, 4447, 4448, 4458, 4459, 4460, 4462,
                 6380+shift, 6395+shift, 6408+shift, 6550+shift) or target-3 <= n <= target+7:
            r.update(input=g.read('gMarioState.input'), clearance=r['y']-g.read('gMarioState.floorHeight'),
                     buttons=pad[0] | 0x8000, stick_x=pad[1], stick_y=pad[2])
            trail.append(r)
    print(act, 'target', target, 'equal button variants', count,
          'stick grid last walls', sorted(fired.items()), flush=True)
    return trail


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--buttons', action='store_true')
    ap.add_argument('--grid', action='store_true')
    ap.add_argument('--record', action='store_true')
    args = ap.parse_args()
    rows = [r for belly in (False, True)
            for r in replay(args.movie, belly, args.buttons, args.grid)]
    path = HERE / 'rail783_trace.csv'
    if args.record:
        write(path, rows)
    with path.open(newline='') as f:
        assert list(csv.DictReader(f)) == [{k:str(v) for k,v in r.items()} for r in rows]
