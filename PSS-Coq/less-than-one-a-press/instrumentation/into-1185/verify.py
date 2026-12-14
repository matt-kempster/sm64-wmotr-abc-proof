"""Verify controller approaches to 1185 and separate assisted tests on JP."""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
INTO = runpy.run_path(str(HERE.parent / 'into-1042/verify.py'))
ALT = runpy.run_path(str(HERE.parent / 'alternate-1042/verify.py'))
ENTRY, E, V, A = (INTO[k] for k in ('ENTRY', 'E', 'V', 'A'))
ZERO = (0, 0, 0)
FIELDS = 'route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,box,child,used'.split(',')
QUICK = ENTRY['controls'](HERE.parent / 'early-east/inputs.csv', 3585)['quick']
MASKS = [((i & 0xc0) << 7) | (i & 63) for i in range(256)]
LAST = 3720


def sequences():
    late = list(QUICK)
    late[3603-3585] = (0, -20, -8)
    late[3607-3585] = (8, -120, -120)
    fork = list(QUICK)
    fork[3607-3585] = (8, 13, -47)
    side = list(INTO['PADS']['fast42'])
    side[3626-3585] = (8, -37, -77)
    return {'quick': QUICK, 'fork': fork, 'late': late, 'side': side}


def replay(movie, held, logs, args):
    g = E['STAGE']['enter_slide'](held)
    floors = {g.address(f'sSurfacePool[{i}]'): 683+i+sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f'gObjectPool[{i}]' for i in range(240)]
    box, = [p for p in pool if g.read(p+'.behavior') == g.address('bhvExclamationBox')
            and g.read(p+'.oPosX') == -6385 and g.read(p+'.oPosZ') == 5770]
    star = g.address('bhvSpawnedStar')
    rows = []

    def rd(key):
        return g.read('gMarioState.' + key)

    def tick(q=ZERO):
        b, x, y = q
        assert not b & A
        E['advance'](g, held, (b | (A if held else 0), x, y))

    def save(case, trial, n, child=None):
        rows.append([case, trial, n, f"{rd('action'):08x}", *rd('pos'), *rd('vel'), rd('forwardVel'),
                     rd('faceAngle[1]'), floors.get(rd('floor'), ''), ' '.join(map(str, V['walls'](g))),
                     g.read(box+'.oAction'), int(child is not None), int(child is not None and rd('usedObj') == child)])

    def compare(log, n):
        E['check_stock'](log[n], n, rd('action'), rd('pos'), rd('vel'),
                         rd('forwardVel'), rd('faceAngle[1]'))

    def finish(case, pair, trial):
        size = 29
        pads = ENTRY['read_rows'](HERE / 'finish.csv')
        assert [int(r['after_pair']) for r in pads] == list(range(1, size+1))
        first = [tuple(int(r[k]) for k in ('buttons', 'x', 'y')) for r in pads]
        events, child = {}, None
        for j, q in enumerate(first + ALT['FINISH']['near'][size:], 1):
            tick(q)
            if j == 2:
                assert rd('action') == ALT['LAND'] and floors[rd('floor')] == 1033
            if g.read(box+'.oAction') == 3:
                events.setdefault('box', j)
            if 'box' in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+'.behavior') == star
                        and g.read(p+'.parentObj') == g.address(box)]
                if kids:
                    child, = kids
                    events['child'] = j
            if child is not None and rd('usedObj') == child:
                events.setdefault('pickup', j)
            if j in (1, 2, 3) or j in events.values():
                save(case, trial, pair+j, child)
        if not held:
            assert not events
            save(case, trial, pair+173)
            return
        assert events == {'box': 61, 'child': 70, 'pickup': 173}, events
        assert rd('action') == 0x1904 and rd('usedObj') == child

    def snapshot():
        return (rd('action'), *rd('pos'), *rd('vel'), rd('forwardVel'), rd('faceAngle[1]'),
                rd('floor'), rd('input') & 16, g.read('gCameraMovementFlags') & 0x2000,
                rd('area.camera.mode'))

    for n, q in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](g, held, q)
        for log in logs.values():
            compare(log, n)
    assert rd('forwardVel') == E['PEAK']
    start = g.save_state()
    checkpoints, baseline, scan = {}, {}, []
    for case, seq in sequences().items():
        g.load_state(start)
        turns, touched = [], set()
        for n in range(3585, LAST+1):
            old, p = rd('forwardVel'), rd('pos')
            tick(seq[n-3585] if n-3585 < len(seq) else ZERO)
            if case in logs:
                compare(logs[case], n)
            assert not ENTRY['pair'](g) and g.read(box+'.oAction') == 2
            walls, s, a = V['walls'](g), rd('forwardVel'), rd('faceAngle[1]')
            touched.update(walls)
            if n >= 3608 and old*s < 0 and walls:
                turns.append((n, walls[-1]))
            if n in (3608, 3614, 3627, 3637, 3651, 3652, 3666, LAST) or (n >= 3608 and old*s < 0):
                save(case, 'controller', n)
            if case == 'quick' and 3606 <= n <= 3652:
                checkpoints[n] = g.save_state()
                baseline[n] = snapshot()
                if 3608 <= n <= 3651:
                    scan.append([n, *rd('pos'), s, a, floors[rd('floor')]])
                if n >= 3609:
                    assert abs(s) == abs(old)-1 and rd('action') == ALT['DECEL']
                    assert sum((Fraction(rd('pos')[j])-Fraction(p[j]))**2 for j in (0, 2)) <= Fraction(s)**2
                if n == 3608:
                    assert rd('pos[2]') >= 6092 and abs(s) <= 382.808
                if n == 3637:
                    assert rd('pos[0]') <= -5807 and rd('pos[0]')+rd('pos[2]') <= -10187
                    assert s == 353.7839660644531
            if case in ('fork', 'quick') and n == 3614:
                assert s == -376.7839660644531
            if case == 'fork' and n == 3666:
                assert not touched.intersection((1007,1008)) and rd('pos[0]') < -4100
            if case == 'late' and n == 3697:
                assert walls[-1] == 1185 and s == 292.3082275390625 and a == -9884
            if case == 'side' and n == 3702:
                assert not touched.intersection((1007,1008))
                assert walls[-1] == 1185 and s == 286.88385009765625 and a == -10589
        if case == 'quick':
            assert turns[:2] == [(3637,1135),(3652,1007)]
        if case == 'fork':
            assert turns[0] == (3638,1139)
        print(case, 'turns', turns[:4], '1185', [n for n,w in turns if w==1185], flush=True)

    if args.export and held:
        with args.export.open('w') as f:
            for row in scan:
                print(*row, file=f)
    if args.holds:
        for b in MASKS:
            for mode in range(3):
                g.load_state(checkpoints[3608])
                for n in range(3609, 3653):
                    pad = (b, 0, 0) if mode == 0 else ((b, 127, -128) if n % 2 == 0 else
                                                      ((b, -128, 127) if mode == 1 else ZERO))
                    tick(pad)
                    assert snapshot() == baseline[n], (b, mode, n)
        print('768 schedules matched, held =', held, flush=True)

    if args.sticks and not held:
        # Every raw stick with C-up at 3607. Group on a partial motion key
        # only. Subsequent outcomes apply to the chosen representatives.
        reps = {}
        for x in range(-128, 128):
            for y in range(-128, 128):
                g.load_state(checkpoints[3606])
                tick((8, x, y))
                key = (rd('pos[0]'), rd('pos[2]'), rd('action'), rd('actionArg'), rd('actionState'),
                       rd('forwardVel'), (rd('faceAngle[1]') & 65535) >> 4)
                reps.setdefault(key, (8, x, y))
        assert len(reps) == 236
        counts = {'1135': 0, '1139': 0, 'other': 0}
        for pad in reps.values():
            g.load_state(checkpoints[3606])
            tick(pad)
            tick(QUICK[-1])
            if rd('forwardVel') >= -380:
                continue
            assert rd('forwardVel') == -382.7839660644531 and rd('faceAngle[1]') == 0
            turns = []
            for n in range(3609, 3667):
                old = rd('forwardVel')
                tick()
                if rd('forwardVel')*old < 0 and V['walls'](g):
                    turns.append(V['walls'](g)[-1])
                if rd('action') != ALT['DECEL'] or abs(rd('forwardVel')) < 324.8:
                    break
            assert 1185 not in turns
            if turns[:2] == [1135, 1007]:
                counts['1135'] += 1
            elif turns[:1] == [1139]:
                counts['1139'] += 1
            else:
                counts['other'] += 1
        print('3607 representatives', len(reps), counts, flush=True)
        assert counts == {'1135': 188, '1139': 19, 'other': 28}

    # A single supplied facing at a completed quick sample. No other edits.
    for n0, angle, when, speed, yaw in [
            (3651, 29719, 3671, 319.7839660644531, -8323),
            (3648, 26880, 3672, 318.7839660644531, -11492),
            (3637, 26969, 3676, 314.7839660644531, -9069),
            (3610, 795, 3691, 299.7839660644531, -14673)]:
        g.load_state(checkpoints[n0])
        g.write('gMarioState.faceAngle[1]', angle)
        for n in range(n0+1, LAST+1):
            prev = rd('forwardVel')
            tick()
            assert not ENTRY['pair'](g)
            if prev*rd('forwardVel') < 0:
                save(str(n0), 'yaw '+str(angle), n)
            if n == when:
                assert V['walls'](g)[-1] == 1185
                assert (rd('forwardVel'), rd('faceAngle[1]')) == (speed, yaw)
            if n0 == 3651 and n == 3675:
                assert V['walls'](g)[-1] == 1048

    # Separate one-time preparation on the alternate near route.
    g.load_state(start)
    for n in range(3585, 3684):
        tick(ALT['PADS']['near'][n-3585] if n <= 3627 else ZERO)
    g.write('gMarioState.pos', [1928.389410372338, -2086.9416135163806, -3948.0378241117405-52/256])
    g.write('gMarioState.forwardVel', -325.841644287109375)
    g.write('gMarioState.faceAngle[1]', -12230)
    trial = 'prepared' if held else 'prepared released'
    walls = {3684:1185, 3687:1044, 3690:1186, 3693:1041, 3696:1189}
    for n in range(3684, 3701):
        prev = rd('forwardVel')
        tick()
        save('near', trial, n)
        assert (prev*rd('forwardVel') < 0) == (n in walls)
        assert abs(rd('forwardVel')) == abs(prev)-1
        assert ENTRY['pair'](g) == (n == 3700)
        if n in walls:
            assert V['walls'](g)[-1] == walls[n]
        if n == 3684:
            assert rd('faceAngle[1]') == -19886 and rd('forwardVel') == 324.841644287109375
        if n == 3687:
            assert rd('faceAngle[1]') == -11682 and rd('forwardVel') == -321.841644287109375
    assert V['walls'](g) == [903,1034] and rd('action') == ALT['AIR']
    assert rd('forwardVel') == 308.841644287109375 and V['quarters'](g) == 1
    finish('near', 3700, trial)
    print('Assisted pickup on 3873' if held else 'Released A, same assisted launch, no box break')
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--stock', type=Path)
    parser.add_argument('--export', type=Path, help='Write local heading scan input')
    parser.add_argument('--holds', action='store_true')
    parser.add_argument('--sticks', action='store_true')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    logs = {}
    if args.stock:
        for route in ('late', 'fork'):
            logs[route] = ENTRY['read_rows'](args.stock / (route + '-us.csv'))
            assert len(logs[route]) == LAST + 1
    off = replay(args.movie, False, logs, args)
    on = replay(args.movie, True, {}, args)
    assert [r for r in off if r[1] == 'controller'] == [r for r in on if r[1] == 'controller']
    on.extend(r for r in off if r[1] == 'prepared released')
    out = HERE / 'observations.csv'
    if args.write:
        with out.open('w', newline='') as fp:
            csv.writer(fp, lineterminator='\n').writerows([FIELDS] + on)
    assert ENTRY['read_rows'](out) == [dict(zip(FIELDS, map(str, row))) for row in on]
