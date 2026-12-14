"""Replay the 1042 turn and distinguish prepared motion from controller play."""
import argparse
from collections import Counter
import csv
import math
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
V = runpy.run_path(str(HERE.parent / 'bypass-1192/verify.py'))
ENTRY, E = V['ENTRY'], V['EAST']
A, AIR, LAND, DECEL = (E[k] for k in ('A', 'AIR', 'LAND', 'DECEL'))
APPROACH = ENTRY['controls'](HERE.parent / 'incoming-1189/inputs.csv', 3585)['angle']
ZERO = (0, 0, 0)
with (HERE / 'finish.csv').open(newline='') as f:
    rows = list(csv.DictReader(f))
    assert [int(r['after_pair']) for r in rows] == list(range(1, 64))
    FINISH = [tuple(int(r[k]) for k in ('buttons', 'x', 'y')) for r in rows]


def replay(movie, held, sweep):
    game = E['STAGE']['enter_slide'](held)
    floors = {game.address(f'sSurfacePool[{i}]'): 683 + i + sum(i >= c for c in (968, 970, 972, 974, 1094))
              for i in range(1126)}
    pool = [f'gObjectPool[{i}]' for i in range(240)]
    box, = [p for p in pool if game.read(p + '.behavior') == game.address('bhvExclamationBox')
            and game.read(p + '.oPosX') == -6385 and game.read(p + '.oPosZ') == 5770]
    star = game.address('bhvSpawnedStar')

    def read(k):
        return game.read('gMarioState.' + k)

    def step(q=ZERO):
        buttons, x, y = q
        assert not buttons & A
        E['advance'](game, held, (buttons | (A if held else 0), x, y))

    def state():
        return [*read('pos'), read('forwardVel'), read('faceAngle[1]'), floors.get(read('floor'))]

    def aim(delta):
        if delta is None:
            return ZERO
        ang = math.tau * (read('faceAngle[1]') + delta - read('area.camera.yaw')) / 65536
        return 0, round(110 * math.sin(ang)), round(-110 * math.cos(ang))

    for n, pad in E['inputs'](E['pads'](movie)[:3584], held):
        E['advance'](game, held, pad)
    assert read('forwardVel') == E['PEAK']
    for n in range(3585, 3699):
        step(APPROACH[n - 3585] if n - 3585 < len(APPROACH) else ZERO)
    assert read('action') == DECEL and read('faceAngle[1]') == -10199
    print('held', held, 'controller 3698', state())
    start = game.save_state()
    for n in range(3699, 3707):
        step()
        assert not ENTRY['pair'](game)
        if n == 3699:
            assert V['walls'](game) == [1042, 1042, 1041, 1042]
            assert read('faceAngle[1]') == -8009
            print('controller 3699', state())
    assert game.read(box + '.oAction') == 2

    # Each branch uses the same action and camera from the unmodified replay.
    for case, position, speed, yaw in [
            ('outside', [1576.85681, -2282.07593, -5507.07617], 336.092377, -9790),
            ('inside', [1590.64099, -2277.37793, -5485.00342], 336.896027, -9902),
            ('3700', None, -335.119995, -8272),
            ('3701', None, -334.440002, -8240)]:
        game.load_state(start)
        offset = 0
        if position is not None:
            game.write('gMarioState.pos', position)
        else:
            offset = int(case) - 3698
            for _ in range(offset):
                step()
            print(case, 'reached', state())
        game.write('gMarioState.forwardVel', speed)
        game.write('gMarioState.faceAngle[1]', yaw)
        turns = []
        for i in range(1 + offset, 8):
            prev = read('forwardVel')
            step()
            walls = V['walls'](game)
            assert 1041 not in walls
            if prev * read('forwardVel') < 0:
                turns.append((i, walls[-1]))
                print(case, i, state(), walls)
            if i < 7:
                assert read('action') == DECEL
        assert turns == ([(4, 1189)] if offset else [(1, 1042), (4, 1189)])
        assert ENTRY['pair'](game) and read('action') == AIR and read('floorHeight') == -8191
        assert V['quarters'](game) == 4
        print(case, 'pair', state(), walls)
        launch = game.save_state()
        if case == 'outside':
            step()
            assert read('action') == AIR and V['walls'](game) == [903]
            continue
        if held and sweep and case == 'inside':
            counts = Counter()
            for a in [*range(-32768, 32768, 1024), None]:
                game.load_state(launch)
                step(aim(a))
                assert read('action') == AIR
                mid = game.save_state()
                for b in [*range(-32768, 32768, 2048), None]:
                    game.load_state(mid)
                    step(aim(b))
                    assert read('action') == LAND
                    counts[floors[read('floor')]] += 1
            assert counts == {1032: 432, 1033: 1713}
            print('landing trials', counts)
        game.load_state(launch)
        child = None
        events = {}
        for j in range(1, 176):
            step(FINISH[j - 1] if j <= len(FINISH) else ZERO)
            if j == 2:
                assert read('action') == LAND and floors[read('floor')] == 1033
            if j == 39:
                assert read('vel')[1] == (33.5 if held else 9.375)
            if game.read(box + '.oAction') == 3:
                events.setdefault('break', j)
            if 'break' in events and child is None:
                children = [game.address(p) for p in pool if game.read(p + '.behavior') == star
                            and game.read(p + '.parentObj') == game.address(box)]
                if children:
                    child, = children
                    events['spawn'] = j
            if child is not None and read('usedObj') == child:
                events.setdefault('pickup', j)
        print('finish', events, state(), hex(read('action')))
        if not held:
            assert not events and game.read(box + '.oAction') == 2
            continue
        assert events == {'break': 60, 'spawn': 69, 'pickup': 175}
        assert read('usedObj') == child and read('action') == 0x1904


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--sweep', action='store_true')
    args = parser.parse_args()
    for inherited in (True, False):
        replay(args.movie, inherited, args.sweep)
