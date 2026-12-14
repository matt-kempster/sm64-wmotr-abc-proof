"""Replay the cheaper direct 1042 turn from two prepared starts in JP."""
import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
L = runpy.run_path(str(HERE.parent / 'late-1042/verify.py'))
V, E, ENTRY = L['V'], L['E'], L['ENTRY']
A, DECEL, AIR, LAND = (E[k] for k in ('A', 'DECEL', 'AIR', 'LAND'))
ZERO = (0, 0, 0)


# Pad files list samples in replay order. A is inherited across the warp.

def pads(name):
    return [tuple(int(r[k]) for k in ('buttons', 'x', 'y'))
            for r in ENTRY['read_rows'](HERE / name)]


FIELDS = 'sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,box,child,used'.split(',')


def projected(game, start, bend, dest):
    """Supply witnesses for Direct1042.route on the faster control."""
    def vector(yaw):
        i = (yaw & 65535) >> 4
        return tuple(F(game.read(f'gSineTable[{j}]')) for j in (i, (i + 1024) % 4096))

    def normal(x, z):
        return (-14447749*x + 8528627*z)/16777216

    def gap(x, z):
        return normal(x, z) + F(9492733, 2048)

    def side(x, z):
        return (8528627*x + 14447749*z)/16777216

    ax, az = map(F, start)
    bx, bz = map(F, bend)
    cx, cz = map(F, dest)
    u, w = (-c for c in vector(-8418))
    a, b = vector(-13232)
    assert az <= -5272 and (12851576*ax - 10784802*az)/16777216 - F(8948669, 2048) <= F(501, 10)
    assert F(499, 10) <= gap(bx, bz) <= F(501, 10)
    assert a*a+b*b <= F(10001, 10000)
    assert normal(u, w) >= -F(1001, 1000) and normal(a, b) <= F(1001, 1000)
    assert side(u, w) <= side(a, b) + F(3, 1000)
    # Feasible lengths in the relaxed model. Grade .985 on each quarter
    # is a witness, not a reconstruction of the ground triangles.
    s = F(329.107208251953125)
    l = F(985, 1000)*sum(s+i for i in (5, 4, 3))
    r = F(985, 1000)*sum(s+i for i in (2, 1, 0))
    assert gap(bx, bz) >= gap(ax, az) + l*normal(u, w) - 1
    assert gap(cx, cz) <= gap(bx, bz) + r*normal(a, b) + 1
    assert side(cx, cz) <= side(ax, az) + l*side(u, w) + r*side(a, b) + 10
    print('Measured side displacement', float(side(cx, cz) - side(ax, az)),
          'projections', float(side(u, w)), float(side(a, b)))


def replay(movie, fixed):
    g = E['STAGE']['enter_slide'](True)
    floors = {g.address(f'sSurfacePool[{i}]'): 683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f'gObjectPool[{n}]' for n in range(240)]
    box, = [p for p in pool if g.read(p+'.behavior') == g.address('bhvExclamationBox')
            and g.read(p+'.oPosX') == -6385 and g.read(p+'.oPosZ') == 5770]
    star = g.address('bhvSpawnedStar')
    rows = []
    child = None

    def read(k):
        return g.read('gMarioState.' + k)

    def step(q=ZERO):
        buttons, x, y = q
        assert not buttons & A
        E['advance'](g, True, (buttons | A, x, y))

    def save(n):
        rows.append([n, f"{read('action'):08x}", *read('pos'), *read('vel'), read('forwardVel'),
                     read('faceAngle[1]'), floors.get(read('floor'), ''), ' '.join(map(str, V['walls'](g))),
                     g.read(box+'.oAction'), int(child is not None), int(child is not None and read('usedObj') == child)])

    for n, q in E['inputs'](E['pads'](movie)[:3584], True):
        E['advance'](g, True, q)
    assert read('forwardVel') == E['PEAK']
    approach = pads('approach1508.csv') if fixed else L['APPROACH']
    finish = pads('finish1508.csv' if fixed else 'finish.csv')
    sample, launch = (3691, 3699) if fixed else (3698, 3705)
    for n in range(3585, sample+1):
        step(approach[n-3585] if n-3585 < len(approach) else ZERO)
    assert read('action') == DECEL
    save(sample)
    if fixed:
        assert floors[read('floor')] == 1508
        assert read('forwardVel') == -291.788787841796875 and read('faceAngle[1]') == -28995
        speed, yaw = 337.47412109375, -9823
        first_yaw, second_yaw = -8385, -13265
        expected = {'break': 59, 'spawn': 68, 'pickup': 174}
        # Preserve the position. Test no change, each field separately,
        # and each physical component with the original negative sign.
        cp = g.save_state()
        for v, a, expected_wall in (
                (None, None, (4, 1186)),
                (speed, None, (2, 1191)),
                (None, yaw, (1, 1190)),
                (-speed, None, (4, 1186)),
                (None, yaw+32768, (3, 1041))):
            g.load_state(cp)
            if v is not None:
                g.write('gMarioState.forwardVel', v)
            if a is not None:
                g.write('gMarioState.faceAngle[1]', a)
            first = None
            for i in range(1, 9):
                step()
                if first is None and V['walls'](g):
                    first = (i, V['walls'](g)[0])
                if a == yaw+32768 and i == 3:
                    assert 1042 in V['walls'](g)
                assert not ENTRY['pair'](g)
            print('Control', v, a, 'first wall', first)
            assert first == expected_wall
        g.load_state(cp)
    else:
        g.write('gMarioState.pos', [1576.04602, -2281.94067, -5506.25195])
        speed, yaw = 336.107208251953125, -9790
        first_yaw, second_yaw = -8418, -13232
        expected = {'break': 60, 'spawn': 69, 'pickup': 172}

    # Both preparations end here, before the first reflection.
    g.write('gMarioState.forwardVel', speed)
    g.write('gMarioState.faceAngle[1]', yaw)
    for n in range(sample+1, launch+1):
        prev = read('forwardVel')
        step()
        save(n)
        assert ENTRY['pair'](g) == (n == launch)
        assert abs(read('forwardVel')) == abs(prev)-1
        assert (prev*read('forwardVel') < 0) == (n in (launch-6, launch-3))
        assert read('action') == (AIR if n == launch else DECEL)
        if n == launch-6:
            assert V['walls'](g) == [1042] and read('faceAngle[1]') == first_yaw
            start = read('pos')[::2]
        elif n == launch-3:
            assert V['walls'](g) == [1190, 1189, 1189, 1189] and read('faceAngle[1]') == second_yaw
            bend = read('pos')[::2]
        elif n != launch:
            assert not V['walls'](g)
    assert V['quarters'](g) == 4 and V['walls'](g) == [903, 1034]
    assert read('floorHeight') == -8191
    if fixed:
        assert read('pos[0]') == 919.03619384765625 and read('forwardVel') == 329.47412109375
    else:
        assert read('pos[0]') == 919.00543212890625 and read('forwardVel') == 329.107208251953125
        projected(g, start, bend, ENTRY['pushes'](g)[0]['from'][::2])

    events = {}
    for j in range(1, expected["pickup"]+1):
        step(finish[j-1] if j <= len(finish) else ZERO)
        if j == 2:
            assert read('action') == LAND and floors[read('floor')] == 1033
        if g.read(box+'.oAction') == 3:
            events.setdefault('break', j)
        if 'break' in events and child is None:
            kids = [g.address(p) for p in pool if g.read(p+'.behavior') == star
                    and g.read(p+'.parentObj') == g.address(box)]
            if kids:
                child, = kids
                events['spawn'] = j
        if child is not None and read('usedObj') == child:
            events.setdefault('pickup', j)
        if j in (1, 2, 3) or j in events.values():
            save(launch+j)
    assert events == expected
    assert read('action') == 0x1904 and read('usedObj') == child
    print('Assisted JP', events)
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for fixed in (False, True):
        rows = replay(args.movie, fixed)
        out = HERE / ('observations1508.csv' if fixed else 'observations.csv')
        if args.write:
            with out.open('w', newline='') as fp:
                csv.writer(fp, lineterminator='\n').writerows([FIELDS] + rows)
        assert ENTRY['read_rows'](out) == [dict(zip(FIELDS, map(str, row))) for row in rows]
