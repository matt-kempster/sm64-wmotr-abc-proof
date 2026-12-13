"""Check the prepared upper-road approach to 1186 in Wafel JP."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
PREFIX_DIGEST = '64dda07c377995bb5942ca7fa9d2adbffbca41df0c7fdb29ddc4a61a3aebf195'
START = (2225.0, -2729.605712890625, -19498, 360.845001220703125)
STAGE = runpy.run_path(str(HERE.parents[1] / 'normal-entry/replay.py'))


def verify(movie, check_grid):
    data = movie.read_bytes()[1024:1024 + 4 * 2011]
    assert sha256(data).hexdigest() == PREFIX_DIGEST
    pads = list(struct.iter_unpack('>Hbb', data))
    game = STAGE['enter_slide']()

    def read(field):
        return game.read('gMarioState.' + field)

    def write(field, value):
        game.write('gMarioState.' + field, value)

    def advance(pad):
        STAGE['advance'](game, *pad)
        assert game.read('gPlayer1Controller.buttonDown') & 0x8000 == 0
        assert game.read('gPlayer1Controller.buttonPressed') & 0x8000 == 0

    for pad in pads[34:]:
        advance(pad)
    assert read('action') == 0x0400044A
    common = game.save_state()
    floor = 'sSurfacePool[858]'
    assert game.read(floor + '.vertex1') == [2275, -1812, -1477]
    nx, ny, nz = [game.read(floor + '.normal.' + axis) for axis in 'xyz']
    origin = game.read(floor + '.originOffset')
    with (HERE / 'geometry-us.csv').open(newline='') as stream:
        samples = list(csv.DictReader(stream))

    def run(x, z, yaw, speed, compare=False):
        game.load_state(common)
        y = -(nx * int(x) + nz * int(z) + origin) / ny
        for axis, value in enumerate((x, y, z)):
            write(f'pos[{axis}]', value)
        write('floor', game.address(floor))
        write('floorHeight', y)
        write('faceAngle[1]', yaw)
        write('forwardVel', speed)
        for tick in range(1, 29):
            advance((0, -127, -127) if tick == 28 else (0, 0, 0))
            if compare:
                row = samples[tick]
                assert int(row['tick']) == tick
                for value, col in zip(read('pos') + [read('forwardVel')], ['x', 'y', 'z', 'forward']):
                    assert abs(value - float(row[col])) < 0.00001, (tick, col, value, row[col])
                assert read('faceAngle[1]') == int(row['face_yaw'])
                assert read('action') == int(row['action'], 16)
                if tick == 17:
                    assert read('forwardVel') == -343.845001220703125
                    assert read('faceAngle[1]') == -11826
            if tick in (18, 21, 24, 27) or (compare and tick % 3 == 0):
                pushes = [e for e in game.frame_log() if e['type'] == 'FLT_WALL_PUSH']
                walls = [e['surface'] + 683 for e in pushes]
                if tick == 27:
                    if walls != [903, 1034] or pushes[0]['to'] != pushes[1]['from']:
                        return 3
                    if read('action') != 0x0100088C:
                        return 3
                elif int(samples[tick]['quarter4_upper_surfaces']) not in walls:
                    return 0
        return 5 if read('action') == 0x04000471 else 4

    assert run(*START, compare=True) == 5
    print('Prepared approach, all eight reflections, T11 and next-update landing verified.')
    if not check_grid:
        return
    with (HERE / 'geometry-grid.csv').open(newline='') as stream:
        for test in csv.DictReader(stream):
            field = ['x', 'z', 'yaw', 'speed'].index(test['varied'])
            step = float(test['step'])
            results = []
            for i in range(int(test['trials'])):
                changes = list(START)
                offset = round(float(test['min_offset']) / step) + i
                changes[field] += offset if field == 2 else step * offset
                results.append((offset, run(*changes)))
            for k, name in [(3, 'scheduled_walls'), (4, 'T11_pair'), (5, 'next_landing')]:
                assert sum(score >= k for _, score in results) == int(test[name])
            good = [i for i, result in results if result == 5]
            assert good == list(range(round(float(test['first_success_offset']) / step),
                                      round(float(test['last_success_offset']) / step) + 1))
            print(test['varied'], len(good), 'landings in', len(results), 'trials')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path, help='HSG recording with the original first 2011 inputs')
    parser.add_argument('--grid', action='store_true', help='Also check the individual perturbations')
    args = parser.parse_args()
    verify(args.movie, args.grid)
