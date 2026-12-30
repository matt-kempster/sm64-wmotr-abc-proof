"""Conditional JP landing and re-query near the stairs. A stays held."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, initial, frame, FREEFALL, CENTER
from spent1541_jp import AIR
from aimboxes_check import f32

def prepare(g,s,root,action,spent=0,x=-6383.,z=5117.5,y=-4648.,vy=-48.,facing=-32768,speed=301.35):
    sn,cs=[g.read(f'gSineTable[{(t%65536)//16}]') for t in (facing,facing+16384)]
    x = f32(x-f32(sn*(speed-1.35))/4)
    y -= vy/4
    z = f32(z-f32(cs*(speed-1.35))/4)
    initial(g,root,s,(x,y,z,speed,facing))
    floor=next(p for p,i in s.items() if i==1653)
    for field,value in [('action',action),('prevAction',0x00840452),('floor',floor),
                        ('floorHeight',-8191.),('peakHeight',y),('actionState',spent),
                        ('vel[0]',sn*speed),('vel[1]',vy),('vel[2]',cs*speed),
                        ('slideVelX',sn*speed),('slideVelZ',cs*speed)]:
        g.write('gMarioState.'+field,value)
    g.write('gCameraMovementFlags',0)
    return x,y,z

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    def tick(pad=CENTER):
        p=frame(g,s,pad,True)
        assert p is not None
        print(p['action'],p['speed'],p['floor'],p['floorHeight'],
              p['x'],p['y'],p['z'],p['vy'],p['pushes'])
        return p
    # C-up from the incoming air frame holds X/Z still for the comparison.
    for z,h,i,j,gain in ((5117,-4587,1785,1793,26),(5188,-4561,1799,1812,26),
                         (5255,-4535,1811,1800,25),(5321,-4510,1813,1803,26)):
        prepare(g,s,root,FREEFALL,z=z+.5,y=h-61.)
        a=tick((8,0,0))
        b=tick((8,0,0))
        assert a['speed']==300 and a['x']==b['x'] and a['z']==b['z']
        assert (a['floor'],a['y'],b['floor'],b['y'],b['speed'])==(i,h,j,h+gain,0.)
        assert not a['pushes'] and not b['pushes']
    for act,spent in ((FREEFALL,0),(AIR,1)):
        prepare(g,s,root,act,spent,x=-6178.5,z=5321.5,y=-4664.5,
                vy=37.5,facing=0,speed=321.35)
        a=tick((8,0,0) if act==FREEFALL else CENTER)
        b=tick((8,0,0) if act==FREEFALL else CENTER)
        c=tick((8,0,0) if act==FREEFALL else CENTER)
        assert (a['floor'],a['speed'],a['y'])==(1786,320.,-4587.)
        if act==FREEFALL:
            assert (b['floor'],b['y'],b['speed'])==(1813,-4510.,0.)
            assert (c['floor'],c['y'],c['speed'])==(1803,-4484.,0.)
            assert a['x']==b['x']==c['x'] and a['z']==b['z']==c['z']
        else:
            assert b['action']=='butt slide air'
            assert (b['floor'],b['y'],b['speed'],b['vy'])==(1653,-4587.,307.1999816894531,0.)
            assert c['floor']==1653 and c['y']==-4587.
            tick()
            d=tick()
            assert (d['floor'],d['y'],d['vy'])==(1796,-4587.,6.)

if __name__=='__main__':
    main()
