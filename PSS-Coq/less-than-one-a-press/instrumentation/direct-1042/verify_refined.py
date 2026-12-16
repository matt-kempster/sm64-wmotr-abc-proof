"""Replay the refined direct-1042 preparation with inherited A and with A up."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE / 'verify.py'))
E, V, ENTRY = (D[k] for k in ('E', 'V', 'ENTRY'))
A, DECEL, AIR, LAND = (E[k] for k in ('A', 'DECEL', 'AIR', 'LAND'))
START = [1576.0460205078125 - 163 / 8192, -2281.940673828125, -5506.251953125]
SPEED = 336.107208251953125 - 156 / 32768
YAW = -9790


def replay(movie, held):
    game = E['STAGE']['enter_slide'](held)
    pool = [f'gObjectPool[{n}]' for n in range(240)]
    box, = [p for p in pool if game.read(p+'.behavior') == game.address('bhvExclamationBox')
            and game.read(p+'.oPosX') == -6385 and game.read(p+'.oPosZ') == 5770]
    star = game.address('bhvSpawnedStar')

    def read(k):
        return game.read('gMarioState.' + k)

    def step(pad=D['ZERO']):
        b, x, y = pad
        assert not b & A
        E['advance'](game, held, (b | (A if held else 0), x, y))

    for n, pad in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](game, held, pad)
    assert read('forwardVel') == E['PEAK']
    approach = D['L']['APPROACH']
    for i in range(3698 - 3584):
        step(approach[i] if i < len(approach) else D['ZERO'])
    assert read('action') == DECEL and read('faceAngle[1]') == -10199
    assert read('forwardVel') == 289.82330322265625
    print('held', held, 'controller 3698', read('pos'))

    # The only intervention. Both turns and the box-star continuation are game updates.
    game.write('gMarioState.pos', START)
    game.write('gMarioState.forwardVel', SPEED)
    game.write('gMarioState.faceAngle[1]', YAW)
    for i in range(1, 8):
        step()
        walls = V['walls'](game)
        assert walls == {1: [1042], 4: [1190, 1189, 1189, 1189], 7: [903, 1034]}.get(i, [])
        assert read('forwardVel') == (SPEED - i) * (-1 if i < 4 else 1)
        assert read('faceAngle[1]') == (-8418 if i < 4 else -13232)
        assert read('action') == (DECEL if i < 7 else AIR)
        if walls:
            print(3698 + i, read('pos'), read('forwardVel'), walls)
    assert ENTRY['pair'](game) and V['quarters'](game) == 4
    assert read('floorHeight') == -8191
    query = ENTRY['pushes'](game)[0]['from']
    print('query', query)
    assert tuple(query) == (916.768310546875, -2310.431640625, -5598.94189453125)
    assert read('pos[0]') == 919.00048828125

    finish = D['pads']('finish.csv')
    child = None
    events = {}
    for j in range(1, 173):
        step(finish[j-1] if j <= len(finish) else D['ZERO'])
        if j == 2:
            assert read('action') == LAND and read('floor') == game.address('sSurfacePool[350]')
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
    print('events', events, 'box action', game.read(box+'.oAction'), 'position', read('pos'))
    if held:
        assert events == {'break': 60, 'spawn': 69, 'pickup': 172}
        assert read('usedObj') == child and read('action') == 0x1904
    else:
        assert not events and game.read(box+'.oAction') == 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    args = parser.parse_args()
    for held in (True, False):
        replay(args.movie, held)
