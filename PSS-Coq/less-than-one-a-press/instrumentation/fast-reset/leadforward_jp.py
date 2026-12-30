"""JP Wafel replay from the supplied 1597 grounded slide in leadforward.cpp.

Kieran's fast44 provides the initial game context. Only ordinary pads follow
the single setup. Neither entry to this uphill slide nor pickup is asserted.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))

from aimboxes_check import f32
from aimboxes_jp import S, OPEN, frame, FIELDS
from spent1541_jp import initial, AIR

START = 4868.5, f32(-345.547089), 5743.5, f32(320.110046), 27200
SLIDE = 0x00840452
DIRECTIONS = (0, -16384) + (12032,)*3 + (12240,)*3
STICKS = ((42, 67), (75, -38), (-123, 127), (-117, 92),
          (-124, 73), (-99, 43), (-119, 58), (-126, 69))
TAKEOFF = (4988.31689453125, -320.1009521484375, 5540.4697265625,
           318.5102844238281, 27209, 1652)
REBOUND = (5031.962890625, -294.47930908203125, 5474.2734375,
           317.1602783203125, 26697, 1597)
BONK = (5178.93359375, -342.47930908203125, 3817.0341796875,
        312.62493896484375, 29517, 1652)


def setup(g, surfaces, root):
    initial(g, root, surfaces, START)
    x, y, z, speed, yaw = START
    vx, vz = (f32(speed*g.read(f'gSineTable[{(a%65536)//16}]'))
              for a in (yaw, yaw+16384))
    floor = next(addr for addr, i in surfaces.items() if i == 1597)
    for field, value in [('action', SLIDE), ('prevAction', AIR),
                         ('floor', floor), ('peakHeight', y),
                         ('vel[0]', vx), ('vel[1]', 0.), ('vel[2]', vz),
                         ('slideVelX', vx), ('slideVelZ', vz)]:
        g.write('gMarioState.'+field, value)
    g.write('gCameraMovementFlags', 0)


def play(g, surfaces):
    assert len(STICKS) == len(DIRECTIONS) == 8
    for i, (stick, d) in enumerate(zip(STICKS, DIRECTIONS)):
        base = g.read('gMarioState.'+('slideYaw' if i == 0 else 'faceAngle[1]'))
        cam = g.read('gMarioState.area.camera.yaw')
        # frame() verifies that A stays held without a press.
        p = frame(g, surfaces, (0, *stick), True)
        assert p is not None
        delta = (p['intend']-base+32768)%65536-32768
        # Each direction names a 16-unit trig-table bin, not one stick angle.
        assert d <= delta < d+16 and g.read('gMarioState.intendedMag') == 32
        result = tuple(p[k] for k in FIELDS)
        action = p['action'], p['vy'], g.read('gMarioState.actionTimer'), g.read('gMarioState.actionState')
        print(i, stick, 'relative', delta, 'camera', cam, result, action, p['pushes'])
        if i == 0:
            assert result == TAKEOFF and action == ('butt slide air', 0., 0, 0)
            assert not p['pushes']
        elif i == 1:
            assert result == REBOUND and action == ('butt slide air', 2., 1, 1)
            assert not p['pushes']
        elif i < 7:
            assert action == ('butt slide air', 2.-4*(i-1), i, 1)
        else:
            assert result == BONK and action == ('backward air kb', -22., 0, 0)
            assert set(p['pushes']) == {1347, 1348}


def main():
    g, surfaces = S['start'](OPEN, True)
    root = g.save_state()
    setup(g, surfaces, root)
    play(g, surfaces)
    print('Verified supported 1597 takeoff, first rebound and knockback on +6.')


if __name__ == '__main__':
    main()
