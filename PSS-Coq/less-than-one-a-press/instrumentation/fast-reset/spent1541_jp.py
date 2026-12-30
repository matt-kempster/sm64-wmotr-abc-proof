"""JP Wafel check from a supplied floor 1601 first rebound, with inherited A."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, CENTER, frame, compact
from pin_launch_jp import raw_table, aim
from rory_pin import initial

AIR = 0x0300088e
START = 4573.7959, -403.501831, 5935.43066, 305.363312, 32573
INPUTS = Path(__file__).with_suffix('.csv')


def setup(g, s, root):
    initial(g, root, s, START)
    x, y, z, v, a = START
    vx, vz = [v*g.read(f'gSineTable[{(yaw % 65536)//16}]') for yaw in (a, a+16384)]
    floor = next(address for address, f in s.items() if f == 1601)
    for k, val in [('action', AIR), ('prevAction', 0x00840452), ('actionTimer', 2),
                   ('actionState', 1), ('floor', floor), ('peakHeight', y+4),
                   ('vel[0]', vx), ('vel[1]', 4.), ('vel[2]', vz),
                   ('slideVelX', vx), ('slideVelZ', vz)]:
        g.write('gMarioState.'+k, val)
    g.write('gCameraMovementFlags', 0)


def flight(g, s, table, first=-3376, verbose=False, replay=None):
    pads = []
    events = {}
    milestones = {}
    for i in range(-32, 190):
        base = g.read("gMarioState."+("slideYaw" if i == 0 else "faceAngle[1]"))
        cam = g.read("gMarioState.area.camera.yaw")
        if i < 0:
            rel = 4096 if i < -11 else 16384
        elif i == 0:
            rel = first
        elif i <= 18:
            rel = 13344
        elif i <= 40:
            rel = 11760
        elif i <= 56:
            rel = 7904
        else:
            rel = 12240
        if replay is not None:
            pad = replay[i+32]
        elif i < 66:
            pad = aim(table, base, cam, rel)
        else:
            pad = (8192, 0, 0) if i == 66 else CENTER
        pads.append(pad)
        p = frame(g, s, pad, True)
        if p is None:
            break
        if i in {-1, 0, 40, 56, 57, 65, 66, 70, 79, 182}:
            milestones[i] = (compact(p), p['slide'], p['y']-p['floorHeight'],
                             g.read('gMarioState.actionTimer'), g.read('gMarioState.actionState'))
        if i == -1:
            assert p['action']=='butt slide' and p['floor']==1541
            assert 1489<=p['x']<=1512 and -2788<=p['z']<=-2765
        if i == 0:
            assert p['action']=='butt slide air' and milestones[i][3:]==(0, 0)
        if i == 40:
            assert p['floor']==1585 and p['vy']==37.5
        if i == 56:
            assert p['y']-p['floorHeight']>500
        if i == 57:
            assert p['action']=='freefall'
        if i == 65:
            assert p['action']=='freefall'
            assert -6467.7314453125 <= p['x'] <= -6302.2685546875
            assert -4424 <= p['y'] < -4370
            assert 5687.2685546875 <= p['z'] <= 5852.7314453125
        if i == 66:
            assert p['action']=='ground pound'
        if verbose and (i in [-32,-12,-11,-3,-2,-1,0,1,39,40,41,56,57,65,66,70,79,182] or p['pushes']):
            print(i,pad,compact(p),'slide',p['slide'],'gap',p['y']-p['floorHeight'])
        for k in ('box','child','pickup'):
            if k in p['events']:
                events.setdefault(k, i)
        if i == -1 and p['action'] != 'butt slide':
            break
        if i == 0 and p['action'] != 'butt slide air':
            break
        if i == 57 and p['action'] != 'freefall':
            break
        if i == 76 and 'box' not in events:
            break
        if 'pickup' in events:
            break
    return pads, events, milestones


def main():
    g, s = S['start'](OPEN,True)
    root = g.save_state()
    table = raw_table(g)
    setup(g,s,root)
    planned = flight(g, s, table)
    pads, events, milestones = planned
    assert len(pads)==215 and events=={'box':70, 'child':79, 'pickup':182}
    assert [(i,b) for i,(b,x,y) in enumerate(pads,-32) if b] == [(66,8192)]
    if '--save' in sys.argv:
        lines = ['update,buttons_without_a,x,y']
        lines += [f'{j},{b},{x},{y}' for j,(b,x,y) in enumerate(pads,-32)]
        INPUTS.write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
    rows = [tuple(map(int, row.split(','))) for row in INPUTS.read_text().splitlines()[1:]]
    assert [row[0] for row in rows]==list(range(-32,183))
    fixed = [row[1:] for row in rows]
    setup(g, s, root)
    print('start', [g.read('gMarioState.'+field) for field in
                    ['pos','forwardVel','faceAngle[1]','slideYaw','vel','peakHeight']])
    verified = flight(g, s, None, replay=fixed, verbose='--verbose' in sys.argv)
    assert verified == planned
    for i, state in milestones.items():
        print(i, state)
    print('verified', len(pads), events)


if __name__ == '__main__':
    main()
