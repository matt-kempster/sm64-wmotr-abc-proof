"""JP replay of alternate edges with inherited A, starting on 1597.

Default: only pads after the single supplied start in leadforward_jp.
--calibrate: additionally rotate the aligned velocity and facing at a
second supplied state (the recorded landing on 1591). This branch is
only a check on vary1591.cpp mode 3. It is not a controller route.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from leadforward_jp import S, OPEN, setup, frame, FIELDS, f32

# pads to a 1591 landing, expected landing, camera and stored slide yaw,
# two ordinary comparison inputs, nearest hypothetical incoming yaw and
# a stick at that yaw, and predicted >=300 departure (same order as C++).
CASES = (
    ('edge',
     [(37,77),(84,-35),(-128,-34),(38,62),(55,56),(-126,-38)],
     (5193.53759765625,-243.9205780029297,5208.28125,311.17169189453125,27207,1591),
     -6144,27023,[(-10,108),(-24,123)],29456,(-124,-10),
     (5272.99853515625,-210.556396484375,4918.7421875,303.5406494140625,29968,1652)),
    ('corner',
     [(34,69),(75,-19),(-42,-123),(-119,49),(73,-53),(-80,122)],
     (5191.8935546875,-245.0000457763672,5215.05810546875,305.40692138671875,27086,1591),
     -6144,27232,[(-13,123),(-23,126)],29504,(-128,46),
     (5230.9990234375,-233.92532348632812,5071.88525390625,300.09393310546875,29984,1652)),
    ('three',
     [(34,68),(64,-38),(-123,-49),(43,78),(35,75),(-70,126),(-23,124),(-25,127),(-33,110)],
     (5272.033203125,-221.2262725830078,5074.63720703125,311.5629577636719,27217,1591),
     -8671,27217,[(-41,119),(-28,114)],30864,(-125,-19),
     (5311.99609375,-188.37806701660156,4775.51220703125,305.0958251953125,31376,1652)),
    ('turn',
     [(36,73),(109,-32),(-128,-34),(50,68),(49,65),(-120,13),(-127,-12),(-124,-31),(-127,-51)],
     (5248.240234375,-221.86300659179688,5070.00732421875,301.0456237792969,28794,1591),
     -8337,27770,[(-126,-46),(-128,-50)],-28240,(-38,100),
     (5216.77978515625,-221.86300659179688,5002.82275390625,300.0005187988281,-28196,1652)),
)

def advance(g,s,pad):
    p=frame(g,s,(0,*pad),True)
    assert p is not None
    point=tuple(p[k] for k in FIELDS)
    print(pad,p['action'],*point,p['vy'])
    return p,point

def calibrated(g,s,yaw,pad,expected):
    print('SECOND SUPPLIED STATE. Incoming aligned direction changed to',yaw)
    speed=g.read('gMarioState.forwardVel')
    g.write('gMarioState.faceAngle[1]',yaw)
    for field,i,r in [('slideVelX',0,yaw),('slideVelZ',2,yaw+16384)]:
        d=f32(speed*g.read(f'gSineTable[{(r%65536)//16}]'))
        g.write('gMarioState.'+field,d)
        g.write(f'gMarioState.vel[{i}]',d)
    p,point=advance(g,s,pad)
    assert point==expected and p['action']=='butt slide air' and p['vy']==0.
    assert g.read('gMarioState.actionTimer')==g.read('gMarioState.actionState')==0

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    for name,pads,landing,cam,stored,control,yaw,pad,exit_state in CASES:
        print(name,'supplied 1597 start')
        setup(g,s,root)
        for i,stick in enumerate(pads):
            p,point=advance(g,s,stick)
            if i%3==0:
                assert p['action']=='butt slide air' and p['vy']==0. and p['floor']==1652
                assert g.read('gMarioState.actionTimer')==g.read('gMarioState.actionState')==0
                if name=='three' and i==6:
                    assert point==(5192.99169921875,-256.45574951171875,5208.83349609375,
                                   311.2629699707031,27217,1652)
            elif i%3==1:
                assert p['action']=='butt slide air' and p['vy']==2.
                assert g.read('gMarioState.actionTimer')==g.read('gMarioState.actionState')==1
            else:
                assert p['action']=='butt slide' and p['vy']==-2.
        assert point==landing
        assert g.read('gMarioState.area.camera.yaw')==cam
        assert g.read('gMarioState.slideYaw')==stored
        state=g.save_state()
        for stick in control:
            p,point=advance(g,s,stick)
            assert p['action']=='butt slide'
        assert p['speed']<100
        if '--calibrate' in sys.argv:
            g.load_state(state)
            calibrated(g,s,yaw,pad,exit_state)

if __name__=='__main__':
    main()
