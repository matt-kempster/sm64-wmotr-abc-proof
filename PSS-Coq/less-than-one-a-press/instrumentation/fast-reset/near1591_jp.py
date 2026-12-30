"""Run new early approaches from one prepared 1597 slide with A held."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import leadforward_jp as lead
from pin_launch_jp import raw_table, aim

def trial(g, s, root, tab, start, dirs, height, pads, expected):
    x, y, z, yaw = start
    lead.START = x, lead.f32(y), z, lead.f32(320.110046), yaw
    lead.setup(g, s, root)
    # Only the falling start is supplied.
    for key, value in [('action', lead.AIR), ('prevAction', lead.SLIDE),
                       ('floorHeight', lead.f32(y-height)),
                       ('actionTimer', 1), ('actionState', 0), ('vel[1]', -4.)]:
        g.write('gMarioState.'+key, value)
    for i, stick in enumerate(pads):
        d = dirs[i] if i<6 else 15552
        cam = g.read('gMarioState.area.camera.yaw')
        base = g.read('gMarioState.'+('slideYaw' if i in (2, 5) else 'faceAngle[1]'))
        pad = (0,*stick)
        assert pad == aim(tab, base, cam, d)
        p = lead.frame(g, s, pad, True)
        assert p
        print(i, pad, p['action'], tuple(p[k] for k in lead.FIELDS), p['vy'], p['pushes'])
        if i == len(pads)-1:
            assert p['action']=='backward air kb'
        elif i in (1,4):
            assert p['action']=='butt slide' and p['floor']==(1597 if i==1 else 1591)
        else:
            assert p['action']=='butt slide air'
        if i in (0,3):
            assert p['vy']==(4. if i==0 else 2.) and p['floor']==(1597 if i==0 else 1591)
        if i == 4:
            assert p['yaw']==expected[0] and p['speed']>310
        if i in (2,5):
            assert p['floor']==1652 and g.read('gMarioState.actionTimer')==0
        if i == 5:
            assert p['speed']==expected[1]

if __name__ == '__main__':
    g, s = lead.S['start'](lead.OPEN, True)
    root = g.save_state()
    tab = raw_table(g)
    trial(g, s, root, tab, (4993.5, -319.678314, 5648.5, 27200),
          (12592, 16384, 11632, 13312, 15232, 13920), 1,
          ((-102,126),(-128,56),(-80,81),(-119,53),(-128,14),(-127,23),
           (-116,-35),(-125,-57),(-125,-52),(-127,-46),(-125,-39),(-117,-31),(-127,-27)),
          (29644,304.54449462890625))
    trial(g, s, root, tab, (4943.5, -291.451447, 5708.5, 27200),
          (18400, 13856, 11184, 12192, 10224, 14544), 42,
          ((-122,47),(-127,94),(-111,122),(-121,69),(-118,74),(-120,15),
           (-127,-37),(-125,-56),(-127,-55),(-118,-45),(-128,-42),(-126,-35)),
          (29552,304.7777099609375))
