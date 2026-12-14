"""Replay the east rail from normal PSS entry through the exact 982 edge."""
import csv
from itertools import islice
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ENTRY = HERE.parents[1] / 'normal-entry'
STAGE = runpy.run_path(str(ENTRY / 'replay.py'))
TARGET = [-5742.0, -3925.2431640625, -1828.0]
CHECKS = {515, 516, 539, 540, 560, 580, 620, 640, 660, 680, 700, 720, 760,
          800, 820, 840, 860, 879, 882, 883, 891, 892, 893, 894, 895, 896}


def original():
    with (ENTRY / 'rail-top-inputs.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            pad = tuple(int(row[k]) for k in ('buttons', 'x', 'y'))
            for _ in range(int(row['frames'])):
                yield pad


def inputs():
    yield from islice(original(), 515)
    with (HERE / 'inputs.csv').open(newline='') as f:
        for i, row in enumerate(csv.DictReader(f), 516):
            assert int(row['poll']) == i
            yield tuple(int(row[k]) for k in ('buttons', 'x', 'y'))
    assert i == 892


def backward_inputs():
    yield from islice(inputs(), 883)
    with (HERE / 'backward-inputs.csv').open(newline='') as f:
        for i, row in enumerate(csv.DictReader(f), 884):
            assert int(row['poll']) == i
            yield tuple(int(row[k]) for k in ('buttons', 'x', 'y'))
    assert i == 1066


def play(carry, backward=False):
    pads = list(backward_inputs()) if backward else list(inputs()) + [(0, 0, 0)] * 4
    checks = ({883, 892, 893, 905, 930, 948, 949, 950, 951, 952, 953, 962, 965,
               970, 975, 976, 981, 985, 986, 987, 1000, 1002, 1014}
              | set(range(1015, 1067))) if backward else CHECKS
    game = STAGE['enter_slide'](carry)
    bit = 0x8000 if carry else 0
    line = {game.address(f'sSurfacePool[{j}]'): j + (683 if j < 968 else 684)
            for j in range(970)}
    assert [game.read(f'sSurfacePool[299].vertex{k}') for k in (1, 2, 3)] == [
        [-5845, -3931, -1778], [-5743, -3931, -1777], [-5721, -3839, -2592]]
    assert [game.read(f'sSurfacePool[85].vertex{k}') for k in (1, 2, 3)] == [
        [-5845, -3010, -1778], [-5026, -5058, -1778], [-5845, -5058, -1778]]

    def read(k):
        return game.read('gMarioState.' + k)

    rows = []
    first = None
    for poll, (buttons, x, y) in enumerate(pads, 1):
        assert buttons in (0, 0x4000)
        STAGE['advance'](game, buttons | bit, x, y)
        assert game.read('gCurrLevelNum') == 27
        assert game.read('gPlayer1Controller.buttonDown') & 0x8000 == bit
        assert game.read('gPlayer1Controller.buttonPressed') & 0x8000 == 0
        floor = line.get(read('floor'), '')
        if first is None and floor == 982:
            first = poll
        if poll not in checks:
            continue
        pos, speed = read('pos'), read('forwardVel')
        action = read('action')
        rows.append([poll, floor, f'{action:08x}', *pos, speed, *read('vel'), read('faceAngle[1]')])
        if poll == 883:
            assert first == 883 and floor == 982 and action == 0x00840452
        if backward:
            if poll == 1018:
                assert pos == TARGET and read('faceAngle[1]') == -32768
            if poll >= 1018:
                phase = (poll - 1018) % 4
                assert speed < 0 and pos[2] == -1828 and abs(pos[0] + 5742) < 1
                assert floor == (1653 if phase == 1 else 982)
                assert action == (0x00840452 if phase == 0 else 0x0300088E)
                assert read('vel[1]') == (-6, 0, 2, -2)[phase]
                assert pos[1] == TARGET[1] + (2 if phase == 3 else 0)
            continue
        if poll == 892:
            assert pos == TARGET and floor == 982 and action == 0x00840452
            assert speed > 0 and read('vel[2]') < 0
            assert read('faceAngle[1]') == 2314
            for e in game.frame_log():
                if e['type'] == 'FLT_BEGIN_MOVEMENT_STEP':
                    quarter = e['stepNum']
                if e['type'] == 'FLT_WALL_PUSH' and e['surface'] == 85:
                    assert quarter == 4 and e['from'][2] == -1824.90673828125
                    assert e['to'][2] == -1828
                    break
            else:
                raise AssertionError('Missing wall 768 on the final quarter-step')
        if poll == 893:
            assert floor in (1652, 1653) and action == 0x0300088E and speed < 0
    return rows


def pillar(movie):
    import hashlib
    import struct

    with movie.open('rb') as f:
        f.seek(1024)
        raw = f.read(607 * 4)
    assert hashlib.sha256(raw).hexdigest() == 'd53cd867dc1daa0a38cc108a769917a9e854307b0268aea8d14ce1b95e77eebc'
    inputs = list(struct.iter_unpack('>Hbb', raw))
    with (HERE / 'pillar.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            assert int(row['first_sample']) == len(inputs) + 1
            inputs.extend([tuple(int(row[k]) for k in ('buttons', 'x', 'y'))] * int(row['count']))
    assert len(inputs) == 793
    expected = {
        636: (1375, 0x04000471, 94.78263854980469),
        660: (992, 0x0800034B, 84.05445861816406),
        698: (992, 0x00840452, 1.6001256704330444),
        782: (982, 0x00840452, 48.80147171020508),
        793: (982, 0x00840452, 51.32050323486328),
    }
    game = STAGE['enter_slide']()
    for n, pad in enumerate(inputs[34:], 35):
        STAGE['advance'](game, *pad)
        assert game.read('gCurrLevelNum') == 27
        assert not (game.read('gPlayer1Controller.buttonPressed')
                    | game.read('gPlayer1Controller.buttonDown')) & 0x8000
        if n in expected:
            floor, action, speed = expected[n]
            assert game.read('gMarioState.floor') == game.address(f'sSurfacePool[{floor - 683}]')
            assert game.read('gMarioState.action') == action
            assert game.read('gMarioState.forwardVel') == speed
    assert any(e['type'] == 'FLT_WALL_PUSH' and e['surface'] == 85 for e in game.frame_log())
    print('Verified the pillar and 992 ledge approach to 982.')


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pillar', type=Path, help='also test the pillar branch with the local HSG movie')
    args = parser.parse_args()
    if args.pillar:
        pillar(args.pillar)
    released = play(False)
    assert released == play(True)
    with (HERE / 'observations.csv').open(newline='') as f:
        assert list(csv.reader(f))[1:] == [list(map(str, r)) for r in released]
    print('Both A histories reach floor 982 at poll 883 and the exact edge on poll 892.')
    backward = play(False, True)
    assert backward == play(True, True)
    with (HERE / 'backward-observations.csv').open(newline='') as f:
        assert list(csv.reader(f))[1:] == [list(map(str, r)) for r in backward]
    print('Both A histories reach the exact edge facing backward at 1018 and repeat 12 cycles.')
