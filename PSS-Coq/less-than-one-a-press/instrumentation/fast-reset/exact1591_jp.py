"""JP stick test from one incoming flight to the original 1591 edge."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import leadforward_jp as lead
from pin_launch_jp import raw_table, aim
from vary1591_jp import CASES

TARGET = (*CASES[0][2][:4], 29456, 1591)
LOG = Path(__file__).resolve().parents[2]/'build'/'exact1591.log'
START = (4725.70508, -230., 6206.71631, -395.536682)
DIRS = (24416, 16704, 23312, 13856, 20176)
PADS = ((-126,-35), (-125,52), (-125,-58), (-121,49), (-124,-55),
        (-126,11), (-128,-36), (-121,-53), (-122,-47), (-123,-41),
        (-116,-33), (-119,-28), (-125,-23))

def run(g, s, root, tab, start, dirs, verbose=False):
    x,y,z,h = start
    lead.START = lead.f32(x),y,lead.f32(z),lead.f32(320.110046),27200
    lead.setup(g, s, root)
    floor = next(addr for addr, i in s.items() if i == 1602)
    for key, value in [('action', lead.AIR), ('prevAction', lead.SLIDE), ('floor', floor),
                       ('floorHeight', lead.f32(h)), ('actionTimer', 1), ('actionState', 0), ('vel[1]', -4.)]:
        g.write('gMarioState.'+key, value)
    for i, d in enumerate((*dirs, 16384, *(15552,)*9)):
        cam = g.read('gMarioState.area.camera.yaw')
        base = g.read('gMarioState.'+('slideYaw' if i==5 else 'faceAngle[1]'))
        pad = (0,*PADS[i]) if tab is None else aim(tab, base, cam, d)
        p = lead.frame(g, s, pad, True)
        if not p:
            return False
        point = tuple(p[k] for k in lead.FIELDS)
        if verbose:
            print(i, pad, p['action'], point, p['vy'], p['pushes'])
        if tab is None:
            if i < 5:
                assert p['yaw'] == (27567, 28078, 28481, 28978, 29456)[i]
                assert not p['pushes']
            if i == 3:
                assert (p['floor'], p['action'], p['vy']) == (1597, 'butt slide air', 10.)
            if i == 4:
                assert point == TARGET and p['action']=='butt slide' and p['vy']==6.
            if i == 5:
                assert point == (5272.99072265625, -210.556396484375, 4918.76953125,
                                 303.51214599609375, 29968, 1652)
                assert p['action']=='butt slide air' and g.read('gMarioState.actionTimer')==0
            if i == 12:
                assert p['action']=='backward air kb'
                return True
        if i == 4 and point != TARGET:
            return False
        if i == 5 and (p['action']!='butt slide air' or p['speed']<300):
            return False
        if p['action'] not in ('butt slide air', 'butt slide'):
            break
    return tab is not None and i>5

if __name__ == '__main__':
    g, s = lead.S['start'](lead.OPEN, True)
    root = g.save_state()
    assert run(g,s,root,None,START,DIRS,True)
    if '--plan' not in sys.argv:
        sys.exit(0)
    tab = raw_table(g)
    for row in LOG.read_text().splitlines():
        a=row.split()
        if a[0]!='start' or a[6]!='1602':
            continue
        start=tuple(float(a[j]) for j in (1,2,3,8))
        dirs=tuple(map(int,a[10:15]))
        if run(g,s,root,tab,start,dirs):
            print(start,dirs)
            run(g,s,root,tab,start,dirs,True)
            break
    else:
        raise AssertionError('No matching plan')
