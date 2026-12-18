"""JP braking and steering on 1410 near the first 5057 change, with real pads."""
import argparse
from itertools import product
from math import hypot
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER, Z, UP, B
from controller_observe import observe

TARGET = (-5895.0, -1575.138916015625, -361.78070068359375)
EXAMPLES = [(-120, 0), (0, 0), (120, 0), (127, 12)]
STICKS = sorted(set(product(range(-128, 128, 8), repeat=2)).union(EXAMPLES))


def approaches(base):
    west = [base(n) for n in range(3607, 3623)]
    west += [(0, -71, -84), (0, -63, -90), (0, -54, -96), (0, -45, -104)]
    road = runpy.run_path(str(HERE.parent / 'rear-walk/alternatives.py'))['EAST']
    east = [base(n) for n in range(3607, 3610)] + [(0, *xy) for xy in road[:20]]
    east += [(0, 99, -74), (0, 94, -80), (0, 87, -88)]
    return {
        'position': west + [(Z | UP, -29, -62)] + [CENTER]*18,
        'middle': east + [(0, 78, -87), (0, 22, -118), (0, 12, -120),
                          (Z | UP, -101, -65)] + [CENTER]*17,
        'heading': east + [(0, 75, -98), (0, 50, -97), (0, 26, -120),
                           (Z | UP, -59, -86)] + [CENTER]*17,
    }


def fields(p):
    return tuple(p[k] for k in ('action', 'floor', 'x', 'y', 'z', 'speed', 'yaw',
                                 'first', 'request', 'vx', 'vz'))


def study(movie, held, full=False):
    g, surfaces, base = begin(movie, held, "rear-aim")
    root = g.save_state()
    results = {}
    for name, pads in approaches(base).items():
        g.load_state(root)
        for pad in pads:
            tick(g, pad, held)
        n = 3606 + len(pads)
        p = observe(g, surfaces)
        assert p['floor'] == 1410 and p['action'] == 'braking'
        assert p['first'] and p['request'] and p['y'] == p['floorHeight']
        distance = hypot(p['x'] - TARGET[0], p['z'] - TARGET[1])
        print(held, name, n, fields(p), 'miss', distance, p['speed'] - TARGET[2])
        if name == 'position':
            assert distance < .014
        state = g.save_state()
        tick(g, CENTER, held)
        control = observe(g, surfaces)
        assert control['action'] == 'braking'
        print('no B', fields(control))
        trials = {}
        for xy in STICKS:
            g.load_state(state)
            tick(g, (B, *xy), held)
            b = observe(g, surfaces)
            assert b['action'] == 'butt slide' and b['y'] == b['floorHeight']
            assert b['first'] and b['request']
            slide = hypot(g.read('gMarioState.slideVelX'), g.read('gMarioState.slideVelZ'))
            assert abs(slide - 100) < .001
            tick(g, CENTER, held)
            c = observe(g, surfaces)
            assert c['action'] == 'butt slide' and c['y'] == c['floorHeight']
            assert not c['first'] and not c['request']
            trials[xy] = fields(b), fields(c), slide
            if xy in EXAMPLES:
                print(xy, fields(b), 'stored', slide, 'next', fields(c))
        yaws = {b[6] for b, _, _ in trials.values()}
        best = max(abs(c[5]) for _, c, _ in trials.values())
        print(len(trials), 'yaws', len(yaws), min(yaws), max(yaws), 'max next', best)
        assert best < 100 and yaws.isdisjoint((1129, 1130))
        if name == 'heading':
            if full:
                upper = set()
                for x, y in product(range(-128,128), repeat=2):
                    g.load_state(state)
                    tick(g, (B,x,y), held)
                    h = g.read("gMarioState.faceAngle[1]")
                    if h >= 1100:
                        upper.add(h)
                print("All stick pairs, facing >= 1100", sorted(upper), flush=True)
                assert upper == {1106,1116,1126,1133}
            assert trials[127, 12][0][6] == 1133
        results[name] = fields(p), fields(control), trials
    return results


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--full", action="store_true", help="also check all B sticks on the held-A steeper approach")
    args = ap.parse_args()
    held = study(args.movie, True, args.full)
    released = study(args.movie, False)
    assert held == released
    print("Both A histories agree.")
