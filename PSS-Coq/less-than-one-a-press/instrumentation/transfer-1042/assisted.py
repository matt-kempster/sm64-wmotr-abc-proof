"""Diagnostic turns and prepared JP continuations. These runs edit motion."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
VERIFY = runpy.run_path(str(HERE / 'verify.py'))
ALT, E, V, A = [VERIFY[key] for key in ('ALT', 'E', 'V', 'A')]
ENTRY = ALT['ENTRY']
ZERO = (0, 0, 0)
FIELDS = 'start,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,floor,walls,box,child,used'.split(',')
# Last completed sample, initial position, speed, yaw, number of new finish inputs.
STATES = {
    1041: (3692, [1641.915958397298, -2233.0839032398612, -5052.544490940973],
           316.97589111328125, -20438, 16),
    1186: (3689, [1917.7142177952692, -2177.8633915134515, -4670.6180592984765],
           -319.97589111328125, -11687, 11),
    1044: (3686, [1777.869672841242, -2132.8803074238194, -4293.200878839389],
           322.97589111328125, -19881, 29),
    1185: (3683, [1928.389410372338, -2086.9416135163806, -3948.0378241117405],
           -325.97589111328125, -12235, 28),
}
REFLECTIONS = {3684: 1185, 3687: 1044, 3690: 1186, 3693: 1041, 3696: 1189}


def replay(movie):
    g = E['STAGE']['enter_slide'](True)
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
        E['advance'](g, True, (b | A, x, y))

    def save(case, trial, n, child=None):
        rows.append([case, trial, n, f"{rd('action'):08x}", *rd('pos'), *rd('vel'), rd('forwardVel'),
                     rd('faceAngle[1]'), floors[rd('floor')], ' '.join(map(str, V['walls'](g))),
                     g.read(box+'.oAction'), int(child is not None), int(child is not None and rd('usedObj') == child)])

    for _, q in E['inputs'](E['pads'](movie)[:3584], True):
        E['advance'](g, True, q)
    assert rd('forwardVel') == E['PEAK']
    checkpoints = {}
    for n in range(3585, 3701):
        tick(VERIFY['NEAR'][n-3585] if n <= 3627 else ZERO)
        if n in [state[0] for state in STATES.values()] or n == 3693:
            assert rd('action') == ALT['DECEL']
            checkpoints[n] = g.save_state()
        assert not ENTRY['pair'](g)

    # First representative of each extra reflection sequence from angles.cpp.
    for yaw, w1, w2 in ((20849, 1037, 1190), (21600, 1042, 1190), (23281, 1042, 1189)):
        g.load_state(checkpoints[3693])
        g.write('gMarioState.faceAngle[1]', yaw)
        for j in range(1, 13):
            tick()
            assert not ENTRY['pair'](g)
            if j in (1, 4):
                assert V['walls'](g)[-1] == (w1 if j == 1 else w2)
                assert rd('forwardVel') == (293.3921203613281 if j == 1 else -290.3921203613281)
                save(yaw, 'yaw only', 3693+j)
            if rd('action') != ALT['DECEL']:
                assert j > 4
                break

    for wall, (n0, pos, speed, yaw, size) in STATES.items():
        g.load_state(checkpoints[n0])
        save(wall, 'original', n0)
        # Each trial starts afresh. Check both partial preparations, then
        # perturb the magnitude while keeping the supplied position and yaw.
        for trial in ('position', 'motion', 'slower', 'faster'):
            g.load_state(checkpoints[n0])
            if trial != 'motion':
                g.write('gMarioState.pos', pos)
            if trial != 'position':
                change = {'slower': -.1, 'faster': .1}.get(trial, 0.)
                g.write('gMarioState.forwardVel', speed+change if speed > 0 else speed-change)
                g.write('gMarioState.faceAngle[1]', yaw)
            for n in range(n0+1, 3701):
                tick()
                assert not ENTRY['pair'](g)
                if trial in ('slower', 'faster') and n in REFLECTIONS:
                    assert V['walls'](g)[-1] == REFLECTIONS[n]
            save(wall, trial, 3700)
        g.load_state(checkpoints[n0])
        # No other intervention. The game refreshes the floor on the next update.
        g.write('gMarioState.pos', pos)
        g.write('gMarioState.forwardVel', speed)
        g.write('gMarioState.faceAngle[1]', yaw)
        for n in range(n0+1, 3701):
            v = rd('forwardVel')
            tick()
            save(wall, 'prepared', n)
            assert abs(rd('forwardVel')) == abs(v)-1
            assert (v*rd('forwardVel') < 0) == (n in REFLECTIONS)
            if n in REFLECTIONS:
                assert V['walls'](g)[-1] == REFLECTIONS[n]
            assert ENTRY['pair'](g) == (n == 3700)
            assert rd('action') == (ALT['AIR'] if n == 3700 else ALT['DECEL'])
        assert V['walls'](g) == [903, 1034] and rd('floorHeight') == -8191
        assert V['quarters'](g) == 1 and rd('forwardVel') == 308.97589111328125
        assert rd('faceAngle[1]') == (-14064 if wall == 1041 else -14055)
        assert rd('pos[0]') >= 919
        pads = ENTRY['read_rows'](HERE / f'finish{wall}.csv')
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
                save(wall, 'prepared', 3700+j, child)
        assert events == {'box': 61, 'child': 70, 'pickup': 173}, events
        assert rd('action') == 0x1904 and rd('usedObj') == child
        print('Assisted JP before', wall, events)
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    rows = replay(args.movie)
    out = HERE / 'assisted.csv'
    if args.write:
        with out.open('w', newline='') as fp:
            csv.writer(fp, lineterminator='\n').writerows([FIELDS] + rows)
    assert ENTRY['read_rows'](out) == [dict(zip(FIELDS, map(str, row))) for row in rows]
