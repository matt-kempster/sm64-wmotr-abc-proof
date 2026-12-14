"""Replay a conditional rail grab, floor-982 charge and uphill exit in Wafel JP."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE.parents[1] / 'hsg/upper-charge/charge-replay.py'))
STAGE = COMMON['STAGE']
CHECKS = {0, 10, 28, 37, 38, 66, 67, 68, 69, 126, 127, 2351, 2441, 2447,
          2557, 2854, 2855, 2856, 2874, 2877, 2878, 2879, 2885, 2901, 2908}


def tick(game, buttons=0, x=0, y=0):
    STAGE['advance'](game, buttons, x, y)
    assert game.read('gCurrLevelNum') == 27
    assert game.read('gPlayer1Controller.buttonPressed') & 0x8000 == 0


def prepare(movie):
    payload = movie.read_bytes()[1024:1024 + 1987 * 4]
    assert sha256(payload).hexdigest() == COMMON['PREFIX_SHA256']
    game = STAGE['enter_slide']()
    for pad in list(struct.iter_unpack('>Hbb', payload))[34:795]:
        tick(game, *pad)
    assert game.read('gMarioState.action') == COMMON['FREEFALL']
    assert game.read('gMarioState.slideYaw') == -1096
    # Supply one descending approach. Preserve the old slide yaw and camera.
    for axis, value in enumerate([-5889.5048828125, -3981.511474609375, -2230.0]):
        game.write(f'gMarioState.pos[{axis}]', value)
        game.write(f'gMarioObject.header.gfx.pos[{axis}]', value)
    fields = {
        'floor': game.address('sSurfacePool[721]'), 'floorHeight': -3984.513916015625,
        'vel[0]': 36.0, 'vel[1]': -4.0, 'vel[2]': 0.0,
        'slideVelX': 36.0, 'slideVelZ': 0.0, 'forwardVel': 36.0, 'faceAngle[1]': 16384,
    }
    for field, value in fields.items():
        game.write('gMarioState.' + field, value)
    return game


def inputs():
    yield (0, 0, 0)  # Update zero grabs the ledge.
    n = 1
    with (HERE / 'sticks.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            assert int(row['first_update']) == n
            for x, y in struct.iter_unpack('bb', bytes.fromhex(row['stick_pairs_hex'])):
                yield (0, x, y)
                n += 1
    assert n == 2856
    yield (0, 0, -117)
    yield from [(0, -17, -117)] * 18
    yield from [(0, 0, 0)] * 3
    yield (8, 0, -120)  # C-up
    yield (0, 0, -120)
    yield from [(0, 0, 0)] * 29


def replay(movie):
    game = prepare(movie)
    # Each COL_TRI_INIT adds a source line without allocating a triangle.
    line = {game.address(f'sSurfacePool[{j}]'): j + 683 + sum(j >= i for i in (968, 970, 972, 974, 1094))
            for j in range(1126)}

    def read(name):
        return game.read('gMarioState.' + name)

    start = game.save_state()
    tick(game, 0x4000)
    assert read('action') == 0x00880456 and line[read('floor')] == 1409
    game.load_state(start)
    tick(game, 0x2000)
    for _ in range(17):
        tick(game)
    assert read('action') == 0x0080023C and line[read('floor')] == 1404
    for eighths in range(-32, 33):
        game.load_state(start)
        height = read('pos[1]') + eighths / 8
        game.write('gMarioState.pos[1]', height)
        game.write('gMarioObject.header.gfx.pos[1]', height)
        tick(game)
        assert (read('action') == 0x0800034B) == (eighths >= -15)
    game.load_state(start)
    game.write('gMarioState.slideYaw', 16384)
    for pad in list(inputs())[:68]:
        tick(game, *pad)
    assert read('action') == 0x008C0453 and read('pos[0]') == -5742.13916015625
    game.load_state(start)

    rows = []
    for n, pad in enumerate(inputs()):
        tick(game, *pad)
        pos, action = read('pos'), read('action')
        floor = line.get(read('floor'), '')
        if n == 0:
            assert action == 0x0800034B and floor == 981
        if 67 <= n <= 2855:
            assert pos[1:] == [-3925.2431640625, -1828.0] and abs(pos[0] + 5742) < 1
            if n % 2:
                assert action == COMMON['FREEFALL'] and read('floorHeight') == -8191
            else:
                assert action == COMMON['LAND'] and floor == 982
            assert any(e['surface'] == 85 for e in game.frame_log() if e['type'] == 'FLT_WALL_PUSH')
        if n in CHECKS:
            rows.append([n, floor, f'{action:08x}', *pos, read('forwardVel'), *read('vel'),
                         read('faceAngle[1]'), read('slideYaw')])
    assert n == 2908
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    args = parser.parse_args()
    observed = replay(args.movie)
    with (HERE / 'observations.csv').open(newline='') as f:
        assert list(csv.reader(f))[1:] == [list(map(str, row)) for row in observed]
    print('Prepared grab on 981, 1394 returns on 982, departure -401.114807, uphill +353.738556.')
