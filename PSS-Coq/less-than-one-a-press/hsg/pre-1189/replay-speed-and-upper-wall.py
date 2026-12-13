"""Verify a normal-entry speed match and a separately prepared upper-wall route."""

import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / 'normal-entry/replay.py'))
REFERENCE_SPEED = -337.845001220703125
REFERENCE_VELOCITY = [228.41453552246094, 0.0, -248.92979431152344]


def run(movie):
    data = movie.read_bytes()
    assert sha256(data).hexdigest() == '4c23be7497b889dc065f0beea0704d1cff5a4ffddeaa2e5d843219a9fdf44a8c'
    pads = list(struct.iter_unpack('>Hbb', data[1024:]))
    game = STAGE['enter_slide']()

    def read(key):
        return game.read('gMarioState.' + key)

    def play(pad=(0, 0, 0)):
        STAGE['advance'](game, *pad)
        assert not game.read('gPlayer1Controller.buttonDown') & 0x8000
        assert not game.read('gPlayer1Controller.buttonPressed') & 0x8000

    for pad in pads[34:2004]:
        play(pad)
    before_changes = game.save_state()
    play((0, -128, -123))
    play((0, 23, -51))
    for pad in pads[2006:2055]:
        play(pad)
    assert read('forwardVel') == REFERENCE_SPEED
    assert read('pos') == [-1187.230224609375, -2994.837890625, -3702.883056640625]
    print('Normal-entry sample 2055', read('pos'), read('forwardVel'), read('vel'))

    # Recreate the original first-person decelerating action. Place Mario on
    # ordinary floor 1621 one movement update before the prepared 1186 bounce.
    game.load_state(before_changes)
    for pad in pads[2004:2011]:
        play(pad)
    assert read('action') == 0x0400044A
    assert game.read('sSurfacePool[938].vertex1') == [2275, -2098, -4043]
    floor_y = -2173.18115234375
    for i, value in enumerate([2050.0, floor_y, -4647.669494628906]):
        game.write(f'gMarioState.pos[{i}]', value)
    game.write('gMarioState.floor', game.address('sSurfacePool[938]'))
    game.write('gMarioState.floorHeight', floor_y)
    game.write('gMarioState.faceAngle[1]', -11826)
    game.write('gMarioState.forwardVel', -343.845001220703125)
    for tick in range(1, 12):
        play((0, 104, -56) if tick == 11 else (0, 0, 0))
        pushes = [event for event in game.frame_log() if event['type'] == 'FLT_WALL_PUSH']
        faces = [event['surface'] for event in pushes]
        if tick in (1, 4, 7):
            expected = {1: 503, 4: 358, 7: 506}[tick]
            assert expected in faces
        if tick == 6:
            assert read('forwardVel') == REFERENCE_SPEED
            assert read('vel') == REFERENCE_VELOCITY
        if tick == 10:
            assert faces == [220, 351] and pushes[0]['to'] == pushes[1]['from']
            assert read('action') == 0x0100088C
        if tick == 11:
            assert read('action') == 0x04000471
        print('Prepared', tick, read('pos'), read('forwardVel'), read('vel'), faces)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path, help='Path to Kieran’s pss_hsg.m64')
    run(parser.parse_args().movie)
