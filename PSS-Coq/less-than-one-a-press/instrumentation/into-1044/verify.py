"""Check the 982 controller approaches, then separately test supplied motion on JP."""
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
PADS = ENTRY['controls'](HERE / 'inputs.csv', 3585)
TARGET = (1477.9232177734375, -2147.73779296875, -4398.4619140625)
SPEED = -321.97589111328125
YAW = -11687
EXPECTED = {
    'exact44': (3700, -278.0166015625, -23795),
    'near44': (3699, -284.6192626953125, -23738),
    'fast44': (3698, -290.88385009765625, -23858),
}
TURNS = {-12: 1050, -9: 890, -6: 1048, -3: 1185, 0: 1044, 3: 1186, 6: 1041, 9: 1189}
LAST = 3755


def replay(movie, held, logs):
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
        size = {'exact44': 17, 'near44': 11, 'long': 18}[case]
        pads = ENTRY['read_rows'](HERE / f'{case}.csv')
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
        if case == 'near44' and trial in ('-11692', '-11691', '-11690', '-11689'):
            assert not events
            save(case, trial, pair+173)
            return
        assert events == {'box': 61, 'child': 70, 'pickup': 173}, events
        assert rd('action') == 0x1904 and rd('usedObj') == child

    def continuation(case, n0, offset, trial, expect, magnitude=-SPEED):
        for j in range(offset+1, 14):
            v = rd('forwardVel')
            tick()
            if trial in ('both', 'long') or trial.startswith('lower') or j == 13:
                save(case, trial, n0+j)
            assert ENTRY['pair'](g) == (expect and j == 13), (case, trial, j)
            if not expect:
                continue
            assert abs(rd('forwardVel')) == abs(v)-1
            assert (v*rd('forwardVel') < 0) == (j in TURNS)
            if j in TURNS:
                assert V['walls'](g)[-1] == TURNS[j]
            if j == 0:
                assert tuple(rd('pos')) == TARGET and rd('forwardVel') == SPEED
                assert rd('faceAngle[1]') == YAW
            assert rd('action') == (ALT['AIR'] if j == 13 else ALT['DECEL'])
        if expect:
            assert V['walls'](g) == [903, 1034] and rd('floorHeight') == -8191
            assert V['quarters'](g) == 1 and rd('forwardVel') == magnitude-13
            if magnitude == -SPEED:
                assert rd('pos[0]') == 921.36907958984375
            else:
                assert rd('pos[0]') >= 919
            finish(case, n0+13, trial)

    for n, q in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](g, held, q)
        for log in logs.values():
            compare(log, n)
    assert rd('forwardVel') == E['PEAK']
    start = g.save_state()
    assert PADS.keys() == EXPECTED.keys()
    for case, seq in PADS.items():
        assert len(seq) == 43
        g.load_state(start)
        n0, speed, yaw = EXPECTED[case]
        track = {}
        for n in range(3585, LAST+1):
            before = rd('forwardVel')
            tick(seq[n-3585] if n-3585 < len(seq) else ZERO)
            if logs:
                compare(logs[case], n)
            assert not ENTRY['pair'](g) and g.read(box+'.oAction') == 2
            turn = before*rd('forwardVel') < 0
            if n >= 3626 and (turn or n in (3626, 3627, n0, n0+13, LAST)):
                save(case, 'controller', n)
            if 3626 <= n <= n0:
                track[n] = list(map(Fraction, rd('pos'))), abs(Fraction(rd('forwardVel')))
                if n > 3626:
                    assert rd('action') == ALT['DECEL']
            if n == n0-4:
                assert turn and V['walls'](g)[-1] == 1188 and rd('vel[2]') > 0
            if n == n0:
                if case == 'exact44':
                    assert V['walls'](g) == [1044, 1049, 1044, 1049, 1044]
                assert rd('vel[2]') > 0
                assert turn and V['walls'](g)[-1] == 1044 and floors[rd('floor')] == 1518
                assert (rd('forwardVel'), rd('faceAngle[1]')) == (speed, yaw)
                if case != 'fast44':
                    x, y, z = TARGET
                    assert tuple(rd('pos')) == (x + (2**-13 if case == 'near44' else 0), y, z)
                checkpoint = g.save_state()
        print(case, speed, yaw, flush=True)
        # Start the first chord where it crosses Z=4067. The full displacement
        # for sample 3627 on near44 includes a push beyond the scalar speed.
        p, v = track[3626]
        q, _ = track[3627]
        assert p[2] >= 4067 > q[2]
        t = (4067-p[2])/(q[2]-p[2])
        track[3626] = [a+t*(b-a) for a, b in zip(p, q)], v
        INTO['corridor'](track)
        if not held or case == 'fast44':
            continue

        # Motion edits below are diagnostic only. Never change XYZ on these two routes.
        for trial in ('speed', 'yaw'):
            g.load_state(checkpoint)
            if trial == 'yaw':
                g.write('gMarioState.faceAngle[1]', YAW)
            else:
                g.write('gMarioState.forwardVel', SPEED)
            turns = []
            for j in range(1, 14):
                old = rd('forwardVel')
                tick()
                assert not ENTRY['pair'](g)
                if old*rd('forwardVel') < 0:
                    turns.append((j, V['walls'](g)[-1]))
                    save(case, trial, n0+j)
            if trial == 'yaw':
                assert turns == [(3, 1186), (7, 1041), (11 if case == 'exact44' else 10, 1189)], turns
            else:
                assert turns[0] == (4, 1183)
        for angle in range(-11693, -11682):
            g.load_state(checkpoint)
            g.write('gMarioState.forwardVel', SPEED)
            g.write('gMarioState.faceAngle[1]', angle)
            continuation(case, n0, 0, 'both' if angle == YAW else str(angle), -11692 <= angle <= -11684)
        print(case, 'assisted pickups from', -11692 if case == 'exact44' else -11688, 'through -11684')

        if case == 'exact44':
            # Test both ends of the speed bands found in the static screen,
            # plus the immediately adjacent smaller and larger magnitudes.
            for lo, hi, angles in [
                    (321.841644287109375, 321.855987548828125, (-11683, -11682, -11681)),
                    (321.956298828125, 321.976165771484375, (YAW,))]:
                for angle in angles:
                    for v in (lo-2**-15, lo, hi, hi+2**-15):
                        g.load_state(checkpoint)
                        g.write('gMarioState.forwardVel', -v)
                        g.write('gMarioState.faceAngle[1]', angle)
                        ok = lo <= v <= hi
                        label = 'lower' if ok else 'outside'
                        trial = f'{label} {angle} {v}'
                        save(case, trial, n0)
                        continuation(case, n0, 0, trial, ok, v)
            print('Both assisted speed bands checked at the endpoints and adjacent floats')

    if held:
        # Separate upstream preparation. Supply position and motion once, 15 updates
        # before 1044. No changes along the eight reflections or during pickup.
        g.load_state(start)
        for n in range(3585, 3673):
            tick(ALT['PADS']['near'][n-3585] if n <= 3627 else ZERO)
        g.write('gMarioState.pos', [2225., -1923.2491307525684, -2592.620396657381])
        g.write('gMarioState.forwardVel', 336.97589111328125)
        g.write('gMarioState.faceAngle[1]', -20289)
        continuation('long', 3687, -15, 'long', True)
        print('Assisted eight-wall pickup')
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--stock', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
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
            csv.writer(fp, lineterminator='\n').writerows([FIELDS] + on)
    assert ENTRY['read_rows'](out) == [dict(zip(FIELDS, map(str, row))) for row in on]
