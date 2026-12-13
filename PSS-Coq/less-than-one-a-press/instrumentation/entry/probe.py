"""Prepared landing speed tests at the ten candidate edges in mesh-centres.csv.

Use Wafel JP and the exact-incoming-room.m64 variant of Kieran's movie. Position, floor,
velocity and heading are supplied once, then only stick input is allowed.
The results do not establish routes to the prepared states.
"""
import argparse
import csv
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parents[1] / 'hsg/upper-charge/charge-replay.py'))
LAND, AIR = BASE['LAND'], BASE['FREEFALL']

# Source floor, front triangles, landing X, landing Z, sign of outward X.
SPOTS = [
    (1220, (1687, 1688), 1456., -1618., -1),
    (1541, (1667, 1671), 2275.999755859375, -1618., 1),
    (1220, (893, 894), 1456., -2760., -1),
    (1541, (881, 882), 2275.999755859375, -2760.0068359375, 1),
    (1131, (766, 767), -6971.98, -1828., -1),
    (982, (768, 769), -5742., -1828., 1),
    (1133, (766, 767), -6868.02, -1828., 1),
    (1408, (766, 767), -6867.98, -1828., -1),
    (981, (768, 769), -5843.98, -1828., -1),
    (1409, (768, 769), -5844.02, -1828., 1),
]


def f32(v):
    return struct.unpack('f', struct.pack('f', v))[0]


def prepare(g, initial, spot, speed, side):
    line, _, x, z, sign = spot
    g.load_state(initial)
    floor = f'sSurfacePool[{line - 683}]'
    n = g.read(floor + '.normal')
    z, x = f32(z), f32(x)
    # Use the loaded floor plane with the game's truncated X/Z coordinates.
    xz = f32(f32(int(x) * n['x']) + f32(int(z) * n['z']))
    y = f32(-f32(xz + g.read(floor + '.originOffset')) / n['y'])
    for i, coord in enumerate([x, y, z]):
        g.write(f'gMarioState.pos[{i}]', coord)
        g.write(f'gMarioObject.header.gfx.pos[{i}]', coord)
    yaw = 0 if z == -1828 else -32768
    vx, vz = sign * side, (speed if not yaw else -speed)
    fields = {'floor': g.address(floor), 'floorHeight': y, 'vel[0]': vx, 'slideVelX': vx,
              'vel[2]': vz, 'slideVelZ': vz, 'forwardVel': -speed,
              'slideYaw': yaw, 'faceAngle[1]': -32768 - yaw}
    for name, value in fields.items():
        g.write('gMarioState.' + name, value)
    assert g.read('gMarioState.action') == LAND
    return g.address(floor), y


def walls(g):
    # Convert the two relevant surface groups to collision source line numbers.
    indices = [e['surface'] for e in g.frame_log() if e['type'] == 'FLT_WALL_PUSH']
    assert all(0 <= i < 968 or 974 <= i < 1094 for i in indices)
    return [i + (683 if i < 968 else 687) for i in indices]


def advance(g, pad):
    BASE['STAGE']['advance'](g, 0, *pad)
    assert g.read('gPlayer1Controller.buttonDown') == 0
    assert not g.read('gPlayer1Controller.buttonPressed') & 0x8000


def run(movie):
    g = BASE['prepare'](movie)
    initial = g.save_state()
    trials = {}
    with (HERE / 'sticks.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            key = int(row['spot']), float(row['backward_speed']), float(row['outward_vx_magnitude'])
            pads = trials.setdefault(key, [])
            assert len(pads) + 1 == int(row['start_update'])
            pads.extend(struct.iter_unpack('bb', bytes.fromhex(row['stick_bytes_hex'])))
    assert len(trials) == 20
    assert {(idx, v) for idx, v, _ in trials} == {(k, v) for k in range(10) for v in (0, 100)}

    def read(name):
        return g.read('gMarioState.' + name)

    for (idx, speed, side), pads in trials.items():
        spot = SPOTS[idx]
        line, front, x, z, _ = spot
        floor, y = prepare(g, initial, spot, speed, side)
        vx, _, vz = read('vel')
        v0 = read('forwardVel')
        x0, _, z0 = read('pos')
        best, best_at = 0, 0
        landing, landing_at = 0, 0
        is_loop = idx not in (6, 7, 9)
        if is_loop:
            assert len(pads) >= (60 if speed else 1400)
        else:
            assert len(pads) == 1
        for tick, pad in enumerate(pads, 1):
            advance(g, pad)
            assert g.read('gCurrLevelNum') == 27
            value = read('forwardVel')
            if value < best:
                best, best_at = value, tick
            if tick == 1:
                first = (value, *read('pos'), f"{read('action'):08x}",
                         read('floorHeight'), ' '.join(map(str, walls(g))))
            if not is_loop:
                assert not set(walls(g)).intersection(front)
                continue
            px, py, pz = read('pos')
            assert py == y and abs(px - x) < 1 and abs(pz - z) < .03, (idx, tick, px, py, pz)
            assert set(walls(g)).intersection(front), (idx, tick, walls(g))
            assert value < 0
            if tick % 2:
                assert read('action') == AIR and read('floorHeight') < y - 100
                if line == 981:
                    assert read('floor') == g.address('sSurfacePool[726]')  # 1409
                else:
                    assert read('floorHeight') == -8191
            else:
                assert read('action') == LAND and read('floor') == floor
                if value < landing:
                    landing, landing_at = value, tick
        if is_loop:
            assert landing < v0
        yield [idx, line, *front, x0, y, z0, v0, vx, vz, *first, len(pads), len(pads) // 2,
               best if is_loop else '', best_at if is_loop else '',
               landing if is_loop else '', landing_at if is_loop else '']


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path)
    parser.add_argument('--write', action='store_true', help='Refresh the local JP measurements')
    args = parser.parse_args()
    rows = [('spot floor front_a front_b x y z forward vx vz first_speed first_x first_y first_z '
             'first_action first_floor_y first_walls updates returns most_negative at_update '
             'most_negative_return at_return_update').split(), *run(args.movie)]
    path = HERE / 'measurements.csv'
    if args.write:
        with path.open('w', newline='') as stream:
            csv.writer(stream, lineterminator='\n').writerows(rows)
    with path.open(newline='') as stream:
        assert list(csv.reader(stream)) == [list(map(str, r)) for r in rows]
    print('Verified 20 prepared tests across 10 PSS edge candidates.')
