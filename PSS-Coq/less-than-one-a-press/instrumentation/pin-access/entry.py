"""Replay the upper-road rollout and measure *paired* hits at Rory's pin.
Only controller input changes after the standard JP PSS window warp.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'fast-reset'))
from rory_arch import B, CENTER, UP, advance, check_a, enter, tick
from controller_transitions import alternatives
from controller_observe import observe
sys.path.insert(0, str(HERE))
from orientation import RETURNS


def pad(line, n):
    a, b, roll, x = line
    if n < 471:
        return 0, a, 127
    if n < roll:
        return 0, b, 127
    if n <= roll + 21:
        return (B if n == roll else 0), x, 127
    if n == roll + 22:
        return 0, 0, -120
    if n == roll + 23:
        return UP, 0, 0
    return CENTER


def paired(p):
    return sum(left == 894 and right == 1050 for left, right in zip(p['pushes'], p['pushes'][1:]))


def summary(n, p):
    return (n, p['action'], p['floor'], p['yaw'], p['speed'], p['x'], p['y'], p['z'], p['pushes'])


def compare(movie):
    g, s = enter(movie, True)
    root = g.save_state()
    stats = Counter()
    results = []
    for a in range(-64, 65, 4):
        g.load_state(root)
        for _ in range(462, 471):
            tick(g, (0, a, 127), True)
        second = g.save_state()
        for b in range(-80, 49, 4):
            for roll in (479, 480, 481):
                g.load_state(second)
                for _ in range(471, roll):
                    tick(g, (0, b, 127), True)
                pre = g.save_state()
                for x in (-80, -65, -48, -24, -12, 0, 12, 24, 48, 65, 80):
                    line = a, b, roll, x
                    g.load_state(pre)
                    stats['tested'] += 1
                    for n in range(roll, roll+23):
                        tick(g, pad(line, n), True)
                    p = advance(g, s, pad(line, roll+23), True)
                    if p['action'] != 'braking' or p['speed'] < 80:
                        continue
                    stats['fast brake'] += 1
                    for n in range(roll+24, roll+58):
                        if p['z'] > -2480:
                            tick(g, CENTER, True)
                            if g.read('gMarioState.pos[2]') > -2480:
                                continue
                            p = observe(g, s)
                        else:
                            p = advance(g, s, CENTER, True)
                        if p['action'] != 'braking' or p['z'] < -2980:
                            break
                        if paired(p) and p['floor'] == 1541:
                            q = advance(g, s, CENTER, True)
                            stats['pair'] += 1
                            stats['repeated next poll'] += bool(paired(q))
                            results.append((p['speed'], line, summary(n,p), summary(n+1,q)))
                            break
    assert [r[1] for r in results] == LINES
    print(stats)
    print('fastest', max(results))
    print('most westward', max(results, key=lambda row: row[2][3]))
    print('all lines', [r[1] for r in results])

BEST = -24, -8, 480, 0
LINES = [(-44, 20, 480, 0), (-44, 20, 480, 12), (-28, 8, 480, -12),
         BEST, (8, -28, 480, -24), (28, -56, 480, -12)]


def reproduce(g, s, held, line):
    snapshots = {}
    hit = None
    for n in range(462, 531):
        if n >= 517:
            snapshots[n] = g.save_state()
        p = advance(g, s, pad(line, n), held)
        check_a(g, held)
        if paired(p) and p['action'] == 'braking' and p['floor'] == 1541:
            assert hit is None
            hit = n
            assert n == 523 and (p['x'], p['z'], p['speed'], p['yaw']) == RETURNS[LINES.index(line)]
            print('paired', held, line, summary(n,p), flush=True)
            if line == BEST:
                assert n == 523 and p['speed'] == 118.17799377441406
                assert p['yaw'] == -32269 and p['pushes'] == [894,1050]
        elif hit and n == hit+1:
            assert not paired(p)
            if line == BEST:
                print('departure', held, line, summary(n,p), flush=True)
                assert p['floor'] == 1584
            return hit, snapshots
    raise AssertionError(line)


def transitions(movie, held):
    g, s = enter(movie, held)
    root = g.save_state()
    stats = Counter()
    best = None
    for line in LINES:
        g.load_state(root)
        hit, states = reproduce(g, s, held, line)
        for first in range(hit-4, hit+2):
            for name, label, seq in alternatives(CENTER):
                g.load_state(states[first])
                stats['trials'] += 1
                contacts = int(first > hit)
                tags = set()
                for i in range(12):
                    n = first+i
                    p = advance(g, s, seq[i] if i < len(seq) else CENTER, held)
                    check_a(g, held)
                    contacts += bool(paired(p))
                    if p['action'] == 'butt slide air':
                        tags.add('air')
                        if best is None or p['speed'] > best[0]:
                            best = (p['speed'],line,first,name,label,summary(n,p))
                    if p['events']:
                        tags.update(set(p['events']) & {'box','child','pickup'})
                stats['pair updates '+str(contacts)] += 1
                stats.update(tags)
    print('transitions',held,stats,'best',best,flush=True)


def release(movie):
    g, s = enter(movie, True)
    hit, states = reproduce(g, s, True, BEST)
    for n in (hit, hit+1):
        stats = Counter()
        best = {}
        for x in range(-128,128):
            for y in range(-128,128):
                g.load_state(states[n])
                p = advance(g, s, (B,x,y), True)
                check_a(g, True)
                stats[p['action']] += 1
                stats['paired'] += bool(paired(p))
                if p['action'] == 'butt slide air':
                    q = advance(g, s, CENTER, True)
                    check_a(g, True)
                    stats['air then '+q['action']] += 1
                    for tag in ('air', 'air then '+q['action']):
                        if tag not in best or p['speed'] > best[tag][0]:
                            best[tag] = p['speed'], (x,y), summary(n,p), summary(n+1,q)
        print('B',n,stats,best,flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('movie',type=Path)
    cli.add_argument('mode',choices=['grid','menu','B'])
    args = cli.parse_args()
    if args.mode == 'grid':
        compare(args.movie)
    elif args.mode == 'menu':
        for held in (True,False):
            transitions(args.movie,held)
    else:
        release(args.movie)
