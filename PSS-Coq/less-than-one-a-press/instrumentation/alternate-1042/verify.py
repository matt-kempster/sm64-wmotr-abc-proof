"""Check three normal approaches to 1042 and separately assisted 1189 finishes."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / 'bypass-1192/verify.py'))
E, ENTRY = BASE['EAST'], BASE['ENTRY']
A, AIR, LAND, DECEL = (E[key] for key in ('A', 'AIR', 'LAND', 'DECEL'))
PADS = ENTRY['controls'](HERE / 'inputs.csv', 3585)
FINISH = ENTRY['controls'](HERE / 'finishes.csv', 1)
# Reflection sample, branch sample, motion reached, motion supplied, assisted turn sample.
CASES = {
    'low': (3693, 3695, -291.09527587890625, -11539, -313.740021, -7617, 3696),
    'near': (3693, 3695, -292.3921203613281, -11471, -313.975891, -7586, 3696),
    'first': (3696, 3697, -289.09527587890625, -17248, -314.730011, -7617, 3699),
}
FIELDS = 'route,trial,sample,action,x,y,z,vx,vy,vz,speed,yaw,walls,box,child,used'


def verify(movie, held):
    game = E['STAGE']['enter_slide'](held)
    pool = [f'gObjectPool[{n}]' for n in range(240)]
    box, = [p for p in pool if game.read(p + '.behavior') == game.address('bhvExclamationBox')
            and game.read(p + '.oPosX') == -6385 and game.read(p + '.oPosZ') == 5770]
    star = game.address('bhvSpawnedStar')
    rows = []

    def read(k):
        return game.read('gMarioState.' + k)

    def step(q=(0, 0, 0)):
        b, x, y = q
        assert not b & A
        E['advance'](game, held, (b | (A if held else 0), x, y))

    def save(case, n, child=None):
        rows.append([name, case, n, f"{read('action'):08x}", *read('pos'), *read('vel'),
                     read('forwardVel'), read('faceAngle[1]'),
                     ' '.join(map(str, BASE['walls'](game))), game.read(box + '.oAction'),
                     int(child is not None), int(child is not None and read('usedObj') == child)])

    for n, q in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](game, held, q)
    assert read('forwardVel') == E['PEAK']
    start = game.save_state()
    assert CASES.keys() == PADS.keys() == FINISH.keys()
    for name, (wall, cut, old, facing, speed, yaw, turn) in CASES.items():
        game.load_state(start)
        seq = PADS[name]
        for n in range(3585, cut + 10):
            prior = read('forwardVel')
            step(seq[n - 3585] if n < 3585 + len(seq) else (0, 0, 0))
            assert not ENTRY['pair'](game) and game.read(box + '.oAction') == 2
            if n == wall:
                assert read('action') == DECEL and prior > 0 > read('forwardVel')
                assert BASE['walls'](game)[-1] == 1042
            if n == cut:
                assert read('action') == DECEL and read('forwardVel') == old
                assert read('faceAngle[1]') == facing
                branch = game.save_state()
            if name != 'first' and n == turn:
                assert prior < 0 < read('forwardVel') and BASE['walls'](game)[-1] == 1189
            if wall <= n <= cut + 9:
                save('controller', n)
        if not held:
            continue
        for trial in ('speed', 'yaw', 'both'):
            game.load_state(branch)
            if trial in ('speed', 'both'):
                game.write('gMarioState.forwardVel', speed)
            if trial in ('yaw', 'both'):
                game.write('gMarioState.faceAngle[1]', yaw)
            save(trial, cut)
            end = turn + 4 if trial == 'both' else cut + 9
            for n in range(cut + 1, end + 1):
                prior = read('forwardVel')
                step()
                assert ENTRY['pair'](game) == (trial == 'both' and n == turn + 4)
                if trial == 'both' and n == turn:
                    assert prior < 0 < read('forwardVel') and BASE['walls'](game)[-1] == 1189
                if trial == 'both' or n in (turn, turn + 4, end):
                    save(trial, n)
        assert read('action') == AIR and read('floorHeight') == -8191
        assert BASE['walls'](game) == [903, 1034]
        assert sum(e['type'] == 'FLT_BEGIN_MOVEMENT_STEP' for e in game.frame_log()) == 1
        launch = read('forwardVel')
        assert abs(launch - (-speed - (turn + 4 - cut))) < .00001
        events, child = {}, None
        for j, q in enumerate(FINISH[name], 1):
            step(q)
            if j == 1:
                assert read('action') == AIR
            if j == 2:
                assert read('action') == LAND and read('floor') == game.address('sSurfacePool[350]')
            if game.read(box + '.oAction') == 3:
                events.setdefault('box', j)
            if 'box' in events and child is None:
                children = [game.address(p) for p in pool if game.read(p + '.behavior') == star
                            and game.read(p + '.parentObj') == game.address(box)]
                if children:
                    child, = children
                    events['child'] = j
            if child is not None and read('usedObj') == child:
                events.setdefault('pickup', j)
            if j in (1, 2, 3) or j in events.values():
                save('both', turn + 4 + j, child)
        print(name, launch, events)
        assert events == {'box': 61, 'child': 70, 'pickup': 173}
        assert read('action') == 0x1904 and read('usedObj') == child
    return rows


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    off, on = verify(args.movie, False), verify(args.movie, True)
    assert off == [r for r in on if r[1] == 'controller']
    dst = HERE / 'observations.csv'
    if args.write:
        with dst.open('w', newline='') as fp:
            csv.writer(fp, lineterminator='\n').writerows([FIELDS.split(',')] + on)
    assert ENTRY['read_rows'](dst) == [dict(zip(FIELDS.split(','), map(str, r))) for r in on]
