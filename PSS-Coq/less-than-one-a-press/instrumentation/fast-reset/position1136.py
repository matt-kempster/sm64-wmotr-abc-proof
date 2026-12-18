"""JP controller search for the 1135/1136 to 1008/1009 transfer."""
import argparse
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import begin, tick, CENTER, MOVE, UP
from controller_observe import observe


def setup(movie, held):
    g, surfaces, base = begin(movie, held, 'rear-aim')
    k = runpy.run_path(str(HERE/'kick-prefix.py'))
    east = k['east']('1189')
    road = runpy.run_path(str(HERE.parent/'rear-walk/alternatives.py'))['EAST']
    early = ([base(i) for i in range(3607, 3610)] + [(0, *a) for a in road[:20]]
             + [(0,58,-41), (0,29,-25), (0,126,-127), (0,37,-44)])
    walk = east[:32] + [(0,79,-116), (0,23,-27), (0,35,-55), (0,31,-89)]
    return g, surfaces, {'early': early, 'walk': walk, 'kick': east[:-6]}


def search(movie, output):
    g, surfaces, prefixes = setup(movie, True)
    root = g.save_state()
    w = runpy.run_path(str(HERE.parent/'rear-walk/walk.py'))
    sticks, wrap = w['sticks'](g), w['wrap']
    read = lambda k: g.read('gMarioState.' + k)
    entries = {}

    def headings(lo, hi):
        cam, h = read('area.camera.yaw'), read('faceAngle[1]')
        result = {}
        for a, xy in sticks.items():
            delta = wrap(a + cam - h)
            yaw = wrap(h + max(-2048, min(2048, delta)))
            if lo <= yaw <= hi:
                result.setdefault(yaw, xy)
        return result

    def aim_at(h):
        direction = wrap(h - read('area.camera.yaw'))
        for i in range(180):
            for d in (i, -i):
                xy = sticks.get(wrap(direction + d))
                if xy is not None:
                    return (0, *xy)
        raise ValueError(direction)

    for name, prefix in prefixes.items():
        g.load_state(root)
        for pad in prefix:
            tick(g, pad, True)
        point = g.save_state()
        trials = Counter()
        def test(pads):
            trials['staged'] += 1
            x, _, z = read('pos')
            if not (-5810 <= x <= -5680 and z >= 4067):
                return
            trials['lip'] += 1
            prior = g.save_state()
            aimed = headings(1096, 1160)
            aimed.update(headings(1756, 1820))
            for yaw, xy in aimed.items():
                trials['aims'] += 1
                g.load_state(prior)
                cue = (UP, *xy)
                tick(g, cue, True)
                if read('action') != 0x04000440 or read('faceAngle[1]') != yaw:
                    continue
                tick(g, MOVE, True)
                if (read('action') != 0x0400044a or read('faceAngle[1]') != yaw
                        or read('pos[2]') >= 4067 or not read('input') & 16):
                    continue
                trials['chute'] += 1
                key = (*read('pos'), read('forwardVel'), yaw)
                entries.setdefault(key, (name, pads + [cue, MOVE]))
        if name == 'kick':
            for x in range(-128, 128, 8):
                for y in range(-128, 128, 8):
                    g.load_state(point)
                    pads = [(0,x,y)] + [CENTER]*3
                    for pad in pads:
                        tick(g, pad, True)
                    test(pads)
        else:
            # One extra walk or a split across two, ending near the east lip.
            for steps in [1, 2, 3, 4]:
                for a in range(600, 3510, 7):
                    g.load_state(point)
                    pads = []
                    for i in range(steps):
                        pad = aim_at(a)
                        pads.append(pad)
                        tick(g, pad, True)
                    test(pads)
        print(name, trials, len(entries), flush=True)
    assert len(entries) == 2887
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps([(key, name, pads) for key, (name, pads) in entries.items()]))
    return entries


def run(movie, entries):
    g, surfaces, prefixes = setup(movie, True)
    root = g.save_state()
    starts = {}
    for name, prefix in prefixes.items():
        g.load_state(root)
        for pad in prefix:
            tick(g, pad, True)
        starts[name] = g.save_state()
    counts, best = Counter(), {}
    for key, (name, pads) in entries.items():
        g.load_state(starts[name])
        for pad in pads:
            tick(g, pad, True)
        p = observe(g, surfaces)
        assert tuple(p[k] for k in ('x', 'y', 'z', 'speed', 'yaw')) == key
        band = 1096 if p['yaw'] <= 1160 else 1756
        turns = []
        first = 3606 + len(prefixes[name]) + len(pads)
        for n in range(first + 1, first + 57):
            prev = p
            tick(g, CENTER, True)
            p = observe(g, surfaces)
            if p['action'] != 'decelerating':
                break
            if prev['speed'] * p['speed'] >= 0:
                continue
            turns.append(p['wall'])
            if len(turns) == 1:
                result = (p['x'], p['z'], p['speed'], p['yaw'], n, key, name, pads)
                for label, score in [('east', p['x']), ('west', -p['x']), ('speed', p['speed'])]:
                    if (band, label) not in best or best[band, label][0] < score:
                        best[band, label] = score, result
            if len(turns) == 2:
                break
        counts[band, name, tuple(turns)] += 1
    print(counts)
    grouped = Counter()
    for (band, name, order), count in counts.items():
        assert order in ((1136, 1063), (1136, 1064))
        grouped[band, order[1]] += count
    assert grouped == {(1096, 1063): 992, (1096, 1064): 412,
                       (1756, 1063): 250, (1756, 1064): 1233}
    for k, (_, row) in best.items():
        print(k, row)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    run(args.movie, search(args.movie, args.output))
