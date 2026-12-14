"""Verify controller positions at 1042 and a separate assisted pickup."""
import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
import math
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent / 'bypass-1192/verify.py'))
ENTRY, E = V['ENTRY'], V['EAST']
A, AIR, LAND, DECEL = (E[k] for k in ('A', 'AIR', 'LAND', 'DECEL'))
PADS = ENTRY['controls'](HERE / 'inputs.csv', 3585)
FINISH = ENTRY['controls'](HERE / 'finishes.csv', 1)['close42']
FLOORS, _ = runpy.run_path(str(HERE.parents[1] / 'hsg/upper-alternatives/mesh-survey.py'))['mesh']()
ZERO = (0, 0, 0)
LAST = 3755
FIELDS = 'route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,box,child,used'
CUTS = (
    (2, -1778, -4500, -3500, -5740, 1),
    (2, -2610, -4500, -3500, -5716, 1),
    (2, -3173, -4500, -3500, -5548, 1),
    (0, -5267, -4100, -3200, -3493, 1),
    (0, -4716, -4000, -3200, -3712, 1),
    (0, -2003, -3440, -2800, -4217, -1),
    (0, -31, -3200, -2100, -5634, 1),
    (0, 308, -3200, -2100, -5717, 1),
    (0, 620, -3200, -2100, -5702, 1),
)


def inside(verts, x, z):
    return all((p[2] - z)*(q[0] - p[0]) + (x - p[0])*(q[2] - p[2]) >= 0
               for p, q in zip(verts, verts[1:] + verts[:1]))


def corridor(rows):
    """Check the piecewise linear track of completed XZ samples with rational numbers."""
    crossings = []
    first = None
    for n in sorted(rows):
        if n-1 not in rows:
            continue
        p, prev = rows[n-1]
        q, speed = rows[n]
        if first is None:
            if not p[2] >= 4067 > q[2]:
                continue
            first = n
        else:
            assert speed == prev - 1, (n, prev, speed)
        assert (q[0]-p[0])**2 + (q[2]-p[2])**2 <= speed**2, n
        while len(crossings) < len(CUTS):
            i, axis, low, high, bound, sign = CUTS[len(crossings)]
            if (p[i]-axis)*(q[i]-axis) > 0:
                break
            t = (axis-p[i])/(q[i]-p[i])
            x, _, z = [a+t*(b-a) for a,b in zip(p,q)]
            assert sign*((x if i == 2 else z)-bound) <= 0
            hits = [j for j, (_, tri) in FLOORS.items()
                    if min(v[1] for v in tri) <= high and max(v[1] for v in tri) >= low
                    and inside(tri, x, z)]
            assert hits and (not crossings or n-1+t >= crossings[-1][0])
            crossings.append((n-1+t, hits[0]))
    assert len(crossings) == 9
    print('Mouth', first, float(rows[first][1]), 'crossing floors', [j for t,j in crossings])


def replay(movie, held, logs):
    game = E['STAGE']['enter_slide'](held)
    floors = {game.address(f'sSurfacePool[{i}]'): 683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f'gObjectPool[{i}]' for i in range(240)]
    box, = [p for p in pool if game.read(p + '.behavior') == game.address('bhvExclamationBox')
            and game.read(p + '.oPosX') == -6385 and game.read(p + '.oPosZ') == 5770]
    star = game.address('bhvSpawnedStar')
    rows = []

    def read(k):
        return game.read('gMarioState.' + k)

    def step(q):
        buttons, x, y = q
        assert not buttons & A
        E['advance'](game, held, (buttons | (A if held else 0), x, y))

    def compare(log, n):
        E['check_stock'](log[n], n, read('action'), read('pos'), read('vel'),
                         read('forwardVel'), read('faceAngle[1]'))

    def save(case, n, child=None):
        rows.append([name, case, n, f"{read('action'):08x}", *read('pos'), *read('vel'),
                     read('forwardVel'), read('faceAngle[1]'), floors.get(read('floor'), ''),
                     ' '.join(map(str, V['walls'](game))), game.read(box+'.oAction'),
                     int(child is not None), int(child is not None and read('usedObj') == child)])

    for n, pad in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](game, held, pad)
        for log in logs.values():
            compare(log, n)
    assert read('forwardVel') == E['PEAK']
    start = game.save_state()
    for name, seq in PADS.items():
        game.load_state(start)
        target = 3699 if name == 'close42' else 3693
        track = {}
        for n in range(3585, LAST + 1):
            old = read('forwardVel')
            step(seq[n-3585] if n-3585 < len(seq) else ZERO)
            if logs:
                compare(logs[name], n)
            assert not ENTRY['pair'](game) and game.read(box + '.oAction') == 2
            speed = read('forwardVel')
            if 3626 <= n <= target:
                track[n] = list(map(F, read('pos'))), abs(F(speed))
                if n > 3626:
                    assert read('action') == DECEL
            if (n > 3625 and old*speed < 0) or n in (3627, 3692, 3698, 3705, LAST):
                save('controller', n)
            if n == target:
                assert V['walls'](game)[-1] == 1042 and old > 0 > speed
                if name == 'close42':
                    x, y, z = read('pos')
                    error = math.hypot(x-1325.4586181640625, z+5295.6123046875)
                    assert error < .0008 and y == -2281.07373046875
                    assert speed == -287.25811767578125 and read('faceAngle[1]') == -8029
                    print('Separation', error)
                    target_state = game.save_state()
                else:
                    assert abs(speed + 295.88385) < .0001 and read('faceAngle[1]') == -11518
        corridor(track)
        if not held or name != 'close42':
            continue
        for case in ('speed', 'yaw', 'both'):
            game.load_state(target_state)
            if case != 'yaw':
                game.write('gMarioState.forwardVel', -335.896027)
            if case != 'speed':
                game.write('gMarioState.faceAngle[1]', -8306)
            for n in range(3700, 3706):
                step(ZERO)
                assert ENTRY['pair'](game) == (case == 'both' and n == 3705)
                if n in (3702, 3705):
                    save(case, n)
        assert read('action') == AIR and read('floorHeight') == -8191
        child = None
        events = {}
        for j in range(1, 176):
            step(FINISH[j-1] if j <= len(FINISH) else ZERO)
            if j == 2:
                assert read('action') == LAND and floors[read('floor')] == 1033
            if game.read(box+'.oAction') == 3:
                events.setdefault('break', j)
            if 'break' in events and child is None:
                kids = [game.address(p) for p in pool if game.read(p+'.behavior') == star
                        and game.read(p+'.parentObj') == game.address(box)]
                if kids:
                    child, = kids
                    events['spawn'] = j
            if child is not None and read('usedObj') == child:
                events.setdefault('pickup', j)
            if j in (1, 2, 3) or j in events.values():
                save('both', 3705+j, child)
        print('Assisted events', events)
        assert events == {'break': 60, 'spawn': 69, 'pickup': 175}
        assert read('action') == 0x1904 and read('usedObj') == child
    return rows


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--stock', type=Path)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    logs = {}
    if args.stock:
        for route in PADS:
            logs[route] = ENTRY['read_rows'](args.stock / (route + '-us.csv'))
            assert len(logs[route]) == LAST + 1
    off = replay(args.movie, False, logs)
    on = replay(args.movie, True, {})
    assert off == [r for r in on if r[1] == 'controller']
    out = HERE / 'observations.csv'
    if args.write:
        with out.open('w', newline='') as fp:
            csv.writer(fp, lineterminator='\n').writerows([FIELDS.split(',')] + on)
    assert ENTRY['read_rows'](out) == [dict(zip(FIELDS.split(','), map(str, r))) for r in on]
    print('US comparisons', sum(len(log)-35 for log in logs.values()))
