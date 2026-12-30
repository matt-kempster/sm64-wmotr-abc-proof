"""JP check of an active slide above 1652. No inputs to the supplied state."""
from pathlib import Path
import csv
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from aimboxes_check import f32
from aimboxes_jp import S, OPEN, frame, aim, raw_table, CENTER, EXPECTED, FIELDS
from spent1541_jp import initial, AIR
from leadforward_jp import SLIDE

START = 5472.8369140625, -376.5, 6158.9462890625, 331.0589294433594, -26325
FREEFALL_LAND = 0x04000471
LAUNCH = 5422.5576171875, -376.5, 6095.197265625, 324.76263427734375, -25813, 1652
TARGET = 5372.38720703125, -298.28045654296875, 6031.31494140625, 324.9126281738281, -25813, 1599
FILE = Path(__file__).with_suffix('.csv')


def setup(g, surfaces, root, action, y=START[1]):
    x, _, z, speed, yaw = START
    initial(g, root, surfaces, (x, y, z, speed, yaw))
    vx, vz = (f32(speed*g.read(f'gSineTable[{(a%65536)//16}]'))
              for a in (yaw, yaw+16384))
    floor = next(addr for addr, i in surfaces.items() if i == 1652)
    for field, value in [('action', action), ('prevAction', AIR),
                         ('floor', floor), ('floorHeight', -8191.), ('peakHeight', y),
                         ('vel[0]', vx), ('vel[1]', 0.), ('vel[2]', vz),
                         ('slideVelX', vx), ('slideVelZ', vz)]:
        g.write('gMarioState.'+field, value)
    g.write('gCameraMovementFlags', 0)


def play(g, surfaces, table, action, replay=None, y=START[1], slope_pad=None):
    seq = []
    events = {}
    for i in range(-35, 183):
        if replay is not None:
            pad = replay[i+35]
        elif i==-35 and slope_pad is not None:
            pad = slope_pad
        elif i<66:
            base = g.read('gMarioState.'+('slideYaw' if i in (-35, 0) else 'faceAngle[1]'))
            cam = g.read('gMarioState.area.camera.yaw')
            rel = (15872 if i==-35 else 0 if i==-34 else 48128 if i< -20 else 11520 if i< -1 else
                   16384 if i<0 else -3376 if i==0 else
                   13344 if i<=18 else 11760 if i<=40 else 7904 if i<=56 else 12240)
            pad = aim(table,base,cam,rel)
        else:
            pad = (8192,0,0) if i==66 else CENTER
        p = frame(g,surfaces,pad,True)
        assert p is not None, i
        seq.append(pad)
        point = tuple(p[k] for k in FIELDS)
        if i in (-35,-34,-2,-1,0,40,65,70,79,182) and y==START[1]:
            print(i,pad,point,p['action'],p['vy'],g.read('gMarioState.input'),p['events'])
        for key in ('box','child','pickup'):
            if key in p['events']:
                events.setdefault(key,i)
        if i==-35:
            if slope_pad is not None:
                print("slope pad",pad,point,p["action"],g.read('gMarioState.input'))
                assert g.read('gMarioState.input') & 12 == 8
            else:
                assert g.read('gMarioState.input') == 133
            if action==FREEFALL_LAND and slope_pad is None:
                assert p['action']=='freefall land' and p['floor']==1599
                return
            assert point==(LAUNCH[0],y,*LAUNCH[2:]) and p['action']=='butt slide air' and p['vy']==0
            assert (g.read('gMarioState.actionTimer'),g.read('gMarioState.actionState'))==(0,0)
        if i==-34:
            assert point==TARGET and p['action']=='butt slide air' and p['vy']==2
            assert (g.read('gMarioState.actionTimer'),g.read('gMarioState.actionState'))==(1,1)
        if i==-2:
            assert point==(1592.4071044921875,-1918.280517578125,-2694.60791015625,292.61474609375,-23728,1541)
        if i==-1:
            assert p['action']=='butt slide' and p['floor']==1541
        if i==0:
            assert p['action']=='butt slide air' and p['yaw']==-23408
        if i==40:
            assert point==EXPECTED and p['vy']==37.5
        if i==65:
            assert p['action']=='freefall' and p['y']>=-4424
    assert events=={'box':70,'child':79,'pickup':182}
    assert [(m-35,b) for m,(b,x,y) in enumerate(seq) if b]==[(66,8192)]
    print('start Y',y,'events',events)
    return seq


def main():
    g, s = S['start'](OPEN, True)
    root = g.save_state()
    table = raw_table(g)
    if '--plan' in sys.argv:
        setup(g,s,root,SLIDE)
        seq=play(g,s,table,SLIDE)
        with FILE.open('w',newline='') as out:
            rows=csv.writer(out,lineterminator='\n')
            rows.writerow(('update','buttons_without_inherited_a','x','y'))
            rows.writerows((i,*pad) for i,pad in enumerate(seq,-35))
    with FILE.open() as src:
        rows=[tuple(map(int,r)) for r in list(csv.reader(src))[1:]]
    assert [r[0] for r in rows]==list(range(-35,183))
    pads=[r[1:] for r in rows]
    for action in (FREEFALL_LAND,SLIDE):
        setup(g,s,root,action)
        play(g,s,table,action,pads)
    # At this magnitude the spacing of adjacent binary32 values is 2^-15.
    low, high = -377.+2**-15, -352.
    setup(g,s,root,SLIDE,low)
    play(g,s,table,SLIDE,pads,low)
    # The higher start needs re-aiming because the same relative angles
    # can correspond to different raw sticks when the camera changes.
    setup(g,s,root,SLIDE,high)
    high_pads=play(g,s,table,SLIDE,None,high)
    print('first changed stick at', next(i-35 for i,(a,b) in enumerate(zip(pads,high_pads)) if a!=b))
    setup(g,s,root,SLIDE,high)
    play(g,s,table,SLIDE,high_pads,high)
    for y in (-377.,-352.+2**-15):
        setup(g,s,root,SLIDE,y)
        for i in range(2):
            p=frame(g,s,pads[i],True)
            print('outside', y, i, tuple(p[k] for k in FIELDS),p['action'],p['vy'])
            if y==-377.:
                assert p['action']=='butt slide air'
                if i==1:
                    assert p['floor']==1599 and p['vy']==2 and p['x']==5322.216796875
            else:
                assert p['floor']==1599 and p['action']=='butt slide'
                if i==1:
                    assert p['speed']==100.33973693847656


if __name__=='__main__':
    main()
