"""Compare two prepared JP pickups with adjacent speeds, keeping A inherited."""
import argparse
import struct
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LOW = runpy.run_path(str(HERE.parent / 'lower-t11/verify.py'))
E, ENTRY = LOW['EAST'], LOW['ENTRY']
A, AIR, LAND, DECEL = (E[k] for k in ('A', 'AIR', 'LAND', 'DECEL'))
STEP = 2**-15
SPEED = 306.0458984375
X, Z = 1511.658935546875, -5709.74462890625
CORNER = (993.00006103515625, -2369.000244140625, -5614.00048828125)


def replay(movie, sweep):
    game = E['STAGE']['enter_slide'](True)
    pool = [f'gObjectPool[{i}]' for i in range(240)]
    box, = [p for p in pool if game.read(p + '.behavior') == game.address('bhvExclamationBox')
            and game.read(p + '.oPosX') == -6385 and game.read(p + '.oPosZ') == 5770]
    star = game.address('bhvSpawnedStar')

    def read(k):
        return game.read('gMarioState.' + k)

    def put(k, v):
        game.write('gMarioState.' + k, v)

    def step(pad=(0, 0, 0)):
        buttons, x, y = pad
        assert not buttons & A
        E['advance'](game, True, (buttons | A, x, y))

    def walls():
        return [e['surface'] + 683 for e in ENTRY['pushes'](game)]

    def finish(speed, quarters):
        assert ENTRY['pair'](game) and walls() == [903, 1034]
        assert read('action') == AIR and read('floorHeight') == -8191
        assert read('forwardVel') == speed and read('faceAngle[1]') == -14480
        assert read('vel') == [struct.unpack('>f', struct.pack('>f', game.read(f'gSineTable[{i}]') * speed))[0]
                               for i in (3191, 0, 119)]
        if quarters == 1:
            assert read('vel') == [-300.960968017578125, 0., 55.557003021240234375]
        assert sum(e['type'] == 'FLT_BEGIN_MOVEMENT_STEP' for e in game.frame_log()) == quarters
        assert ENTRY['pushes'](game)[0]['from'] == [919., -2309.000244140625, -5600.34033203125]
        assert read('pos') == [919.06658935546875, -2369.000244140625, -5597.623046875]
        child, events = None, {}
        for j, pad in enumerate(LOW['TAILS']['delayed'], 1):
            step(pad)
            if j == 1:
                assert read('action') == AIR
            if j == 2:
                assert read('action') == LAND and read('floor') == game.address('sSurfacePool[350]')
            if game.read(box + '.oAction') == 3:
                events.setdefault('box', j)
            if 'box' in events and child is None:
                kids = [game.address(p) for p in pool if game.read(p + '.behavior') == star
                        and game.read(p + '.parentObj') == game.address(box)]
                if kids:
                    child, = kids
                    events['spawn'] = j
            if child is not None and read('usedObj') == child:
                events.setdefault('pickup', j)
        assert events == {'box': 62, 'spawn': 71, 'pickup': 174}
        assert read('action') == 0x1904 and read('usedObj') == child
        print('Prepared pickup', speed, 'quarter', quarters, events)

    # Reproduce the separate preparatory line from lower-t11 through tick 25.
    for n, pad in E['inputs'](E['pads'](movie)[:3584], True):
        E['advance'](game, True, pad)
    assert read('forwardVel') == E['PEAK']
    rear = runpy.run_path(str(HERE.parent / 'early-turn/verify.py'))['lines']()['rear']
    for pad in rear + [(0, 0, 0)] * (30 - len(rear)):
        step(pad)
    for i, value in enumerate((2225., -1936.918212890625, -2729.605712890625)):
        put(f'pos[{i}]', value)
    put('floor', game.address('sSurfacePool[858]'))
    put('floorHeight', read('pos[1]'))
    put('faceAngle[1]', -19498)
    put('forwardVel', 360.845001220703125)
    for _ in range(25):
        step()
    assert read('pos') == [1558.4228515625, -2292.6201171875, -5753.81591796875]
    tick25 = game.save_state()

    def lead(x, z, speed):
        game.load_state(tick25)
        put('pos[0]', x)
        put('pos[2]', z)
        put('forwardVel', speed + 2)
        put('faceAngle[1]', -14480)
        step()
        assert read('action') == DECEL and read('pos[1]') == read('floorHeight')

    lead(1511.6585693359375, -5709.74267578125, 306.045654296875)
    step()
    assert ENTRY['pushes'](game)[0]['from'] == [993., -2331.385009765625, -5614.]
    assert walls()[:2] == [1037, 1038] and not ENTRY['pair'](game)

    lead(X, Z, SPEED)
    step()
    assert walls() == [1034] and ENTRY['pushes'](game)[0]['from'][0] == 919.0001220703125
    lead(X, Z, SPEED + STEP)
    tick26 = game.save_state()
    step()
    finish(SPEED + STEP, 4)

    # In the second experiment supply the ground state for the last quarter directly.
    def near(speed, yaw=-14480):
        game.load_state(tick26)
        for i, value in enumerate(CORNER):
            put(f'pos[{i}]', value)
        put('floorHeight', CORNER[1])
        put('floor', game.address('sSurfacePool[827]'))
        put('forwardVel', speed + 1)
        put('faceAngle[1]', yaw)
        step()

    near(SPEED - STEP)
    assert not ENTRY['pair'](game) and walls()[0] == 1034
    assert ENTRY['pushes'](game)[0]['from'][0] == 919.00006103515625
    near(SPEED)
    finish(SPEED, 1)

    near(305.9595947265625, -14496)
    assert walls() == [903, 1034] and ENTRY['pair'](game)
    assert read('forwardVel') == 305.9595947265625
    assert read('pos') == [918.96881103515625, -2369.000244140625, -5597.55810546875]
    start = game.save_state()
    sticks = range(-128, 128) if sweep else [0]
    for x in sticks:
        for y in sticks:
            game.load_state(start)
            step((0, x, y))
            assert walls() == [903] and read('action') == AIR and read('floorHeight') == -8191
    print('Slower pair, 903 only next update:', len(sticks)**2, 'sticks')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('movie', type=Path)
    ap.add_argument('--all-sticks', action='store_true')
    args = ap.parse_args()
    replay(args.movie, args.all_sticks)
