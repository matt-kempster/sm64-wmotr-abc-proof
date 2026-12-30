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
    # Descending comparison. The preceding air position is supplied.
    for act,spent in ((FREEFALL,0),(AIR,1)):
        start=prepare(g,s,root,act,spent,x=-6178.5,z=5321.5,y=-4664.5,
                      vy=-48.,facing=128,speed=321.35)
        print("descending",start)
        a,b,c=[tick((8,0,0) if act==FREEFALL else CENTER) for _ in range(3)]
        assert (a['floor'],a['speed'],a['y'],a['vy'])==(1786,320.,-4587.,-52.)
        if act==FREEFALL:
            assert (b['floor'],b['y'],b['speed'])==(1813,-4510.,0.)
            assert (c['floor'],c['y'],c['speed'])==(1803,-4484.,0.)
        else:
            assert b['floor']==1653 and b['y']==-4587 and b['speed']>307
    # Matched starts for the staircase video. Sample 0 is the supplied
    # deceleration pose. The tap number labels the resulting game picture.
    for tap in (None,2,3,4):
        speed=412.
        initial(g,root,s,(-6178.5,-4587.,6140.125,speed,-32768))
        floor=next(p for p,i in s.items() if i==1796)
        for field,value in [('action',0x0400044A),('prevAction',0x04000440),
                            ('floor',floor),('floorHeight',-4587.),('peakHeight',-4587.),
                            ('vel[0]',0.),('vel[1]',0.),('vel[2]',-speed),
                            ('slideVelX',0.),('slideVelZ',-speed)]:
            g.write('gMarioState.'+field,value)
        g.write('gCameraMovementFlags',0)
        print('rear approach, C-up on',tap)
        a,b,c,e,f=[tick((8,0,0) if i==tap else CENTER) for i in range(1,6)]
        assert [r['action'] for r in (a,b,c)]==['freefall','freefall','freefall land']
        assert [r['floor'] for r in (a,b,c)]==[1653,1653,1786]
        assert (c['x'],c['y'],c['z'],c['speed'])==(-6178.5,-4587.,5321.4990234375,408.29998779296875)
        if tap==3:
            assert (e['floor'],e['y'],f['floor'],f['y'])==(1813,-4510.,1803,-4484.)
            assert all((r['x'],r['z'],r['action'],r['speed'])==
                       (c['x'],c['z'],'first person',0.) for r in (e,f))
        else:
            assert (e['floor'],e['x'],e['z'],f['floor'],f['y'])==(1783,-6154.,4914.5986328125,1783,-4587.)
            assert f['speed']==(0. if tap==4 else 405.5)
    # Start on live support behind the platform. The fourth and fifth
    # updates simply show what happens after the bounce.
    for speed,z,want in [(428.125,6140.125,1786),(420.,6139.5,1784)]:
        initial(g,root,s,(-6178.5,-4587.,z,speed,-32768))
        floor=next(p for p,i in s.items() if i==1796)
        for field,value in [('action',0x00840452),('prevAction',AIR),('floor',floor),
                            ('floorHeight',-4587.),('peakHeight',-4587.),
                            ('vel[0]',0.),('vel[1]',0.),('vel[2]',-speed),
                            ('slideVelX',0.),('slideVelZ',-speed)]:
            g.write('gMarioState.'+field,value)
        g.write('gCameraMovementFlags',0)
        print("from behind",speed,z)
        a,b,c=tick(),tick(),tick()
        assert a['action']==b['action']==c['action']=='butt slide air'
        assert a['floor']==b['floor']==1653 and c['floor']==want
        assert c['speed']>400 and c['vy']==4 and c['y']==-4587.
        if want==1786:
            assert a['z']==6037.375 and b['z']==5627.724609375
            assert (c['x'],c['z'],c['speed'])==(-6178.5,5321.4990234375,408.29998779296875)
            assert not (a['pushes'] or b['pushes'] or c['pushes'])
        tick()
        tick()

if __name__=='__main__':
    main()
