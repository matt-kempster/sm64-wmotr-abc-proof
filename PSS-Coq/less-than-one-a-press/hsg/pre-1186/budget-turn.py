"""Sweep ordinary C-up turns after a controller-only backward flight in Wafel JP."""
import argparse
from itertools import product
import math
from pathlib import Path
import runpy
import struct


HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE.parents[1] / 'normal-entry/replay.py'))
NEUTRAL = (0, 0, 0)


def run(movie):
    pads = list(struct.iter_unpack('>Hbb', movie.read_bytes()[1024:]))
    game = STAGE['enter_slide']()

    def read(key):
        return game.read('gMarioState.' + key)

    def step(pad):
        assert not (pad[0] & 0x8000)
        STAGE['advance'](game, *pad)
        assert not (game.read('gPlayer1Controller.buttonPressed') & 0x8000)

    for pad in pads[34:1987]:
        step(pad)
    assert read('forwardVel') == -401.37518310546875
    assert read('pos') == [-6972.01123046875, -3926.23779296875, -1828]
    for pad in [(0, 14, -127)] * 15 + [(0, 0, -121)] * 2 + [(0, 12, -120), (0, 24, -119)]:
        step(pad)
    assert read('forwardVel') == -385.173309326171875 and read('action') == 0x04000471
    landing = game.save_state()
    tested = crossings = 0
    fastest = bend = 0.0
    for pause, first, later, extra in product(range(7), range(-2048, 2049, 128),
                                              range(-2048, 2049, 1024), range(3)):
        tested += 1
        game.load_state(landing)
        for _ in range(pause):
            step(NEUTRAL)
        for i in range(extra + 1):
            angle = read('faceAngle[1]') + (first if i == 0 else later)
            radians = (angle - read('area.camera.yaw')) * math.tau/65536
            stick = round(121*math.sin(radians)), round(-121*math.cos(radians))
            step((8 if i == extra else 0, *stick))
        for tick in range(31):
            step((0, *stick) if tick == 0 else NEUTRAL)
            speed = abs(read('forwardVel'))
            if speed < 330:
                break
            if read('pos[2]') > 4067:
                continue
            if read('action') == 0x0400044A and read('vel[2]') < 0:
                crossings += 1
                fastest = max(fastest, speed)
                for _ in range(25):
                    step(NEUTRAL)
                    if read('pos[2]') <= -1778:
                        bend = max(bend, abs(read('forwardVel')))
                        break
            break
    print('Tests, decelerating crossings, maximum mouth and bend speed magnitudes',
          tested, crossings, fastest, bend)
    assert (tested, crossings) == (3465, 699)
    assert (fastest, bend) == (377.07330322265625, 361.07330322265625)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('movie', type=Path, help='PSS speed-buildup movie with original first 1,987 inputs')
    run(parser.parse_args().movie)
