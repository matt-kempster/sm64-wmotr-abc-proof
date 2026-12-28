"""JP branches from the two known PSS arch approaches. No in-course assignments."""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'fast-reset'))
from rory_arch import B, UP, air_sticks, alternatives, CENTER, charged, advance, check_a
from right_inside import hold
from controller_starts import Z


def plans():
    # Independently separate cancelling a camera request, keeping it or
    # requesting it again on the movement after a button/stick change.
    for bits in (0, UP, Z, UP | Z, B, B | UP, B | Z, B | UP | Z):
        for _, x, y in air_sticks():
            for follow in (0, UP):
                yield [(bits, x, y)] + [(follow, x, y)] * 3
    for _, _, seq in alternatives(CENTER):
        yield (seq + [(UP, 0, 0)] * 4)[:4]


def short(p):
    return tuple(p[k] for k in ('action','floor','speed','yaw','x','z','vx','vz'))


def local(p, post):
    return (p['floor'] in (1220,1541) and abs(p['x']-post) <= 128
            and abs(p['z']+1668) <= 128 and abs(p['y']-p['floorHeight']) < .01
            and 'air' not in p['events'])


def compare(movie, side, held):
    right = side == 'right'
    post = 2275 if right else 1456
    first = 535
    switch = 1021 if right else 1022
    g,s = (hold(movie, held, end=first, fast=True) if right
           else charged(movie, held, end=first))
    targets = (first, first+1, 850, switch-2, switch-1, switch, switch+1, switch+2,
               1350, 1700, 1960, 2099, 2100, 2101, 2102, 2103)
    menu = list(plans())
    outcomes, traces, endings = Counter(), Counter(), Counter()
    winners, kinds = {}, {}
    def best(key, score, n, seq, path):
        if key not in winners or winners[key][0] < score:
            winners[key] = (score,n,seq,[short(p) for p in path])
    for n in range(first, 2104):
        if n in targets:
            saved = g.save_state()
            for seq in menu:
                g.load_state(saved)
                path = []
                for pad in seq:
                    p = advance(g,s,pad,held)
                    check_a(g,held)
                    path.append(p)
                    if not local(p, post):
                        break
                q = path[0]
                outcomes[q['action']] += 1
                if q['action'] == 'butt slide air':
                    best('immediate flight', q['speed'], n, seq, path)
                if not local(path[-1], post):
                    if len(path) > 1 and path[-1]['action'] == 'butt slide air':
                        best('delayed flight', path[-1]['speed'], n, seq, path)
                    continue
                assert len(path)==4
                endings[path[-1]['action']] += 1
                if all(p['action']=='braking' for p in path):
                    assert all(p['yaw']==(24578 if right else -24568) for p in path)
                    traces['ordinary'] += 1
                else:
                    traces['changed'] += 1
                    kinds.setdefault(tuple(p['action'] for p in path), seq)
                    traces['brake again'] += path[-1]['action']=='braking'
                    traces['gain after change'] += path[-1]['speed'] > q['speed']
                    best('different action, four local polls', path[-1]['speed'], n, seq, path)
            g.load_state(saved)
        baseline = advance(g,s,(UP,0,0),held)
        check_a(g, held)
        if n < 2103:
            assert baseline['action']=='braking'
        if n==2102:
            assert baseline['speed']==(272.8720703125 if right else 272.800262451171875)
    assert baseline['action']=='freefall'
    print(side, held, 'continued brake', short(baseline),baseline['pushes'])
    print('schedules',len(menu)*len(targets),'first actions',outcomes,
          'endings on post',endings,'four local polls',traces,'paths',kinds)
    for label, result in winners.items():
        print(side, label, result, flush=True)


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie',type=Path)
    ap.add_argument('--released',action='store_true')
    args=ap.parse_args()
    for side in ('left','right'):
        compare(args.movie,side,not args.released)
