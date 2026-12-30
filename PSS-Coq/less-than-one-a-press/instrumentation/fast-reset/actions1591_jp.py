"""JP steering checks on the four fixed 1591 paths, from a supplied 1597 slide.

Every alternative starts at an unmodified replay prefix. A stays down.
Compare a single pulse at each update, keeping the raw sticks fixed.
The optional --last test enumerates the next raw stick after both
five-update turns that reach the calibrated heading too far north.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from vary1591_jp import CASES, S, OPEN, setup, frame, FIELDS, f32
from rory_arch import check_a
from pin_launch_jp import raw_table, aim

MASKS = tuple(sum(b) for b in product(*[(0,bit) for bit in (0x4000,0x2000,32,16,8,4,2,1)]))

# Replace exactly the final two air sticks on each line. Edge and
# corner miss the support and have time to turn farther in the air.
TURNS = {
    'edge': ((-126,25),(-128,8),(-127,-21),(-128,-15),(-128,107),(9,88)),
    'corner': ((-121,22),(-128,-8),(-123,-19),(-118,-13),(-67,126),(10,70)),
    'three': ((-127,-25),(-118,-41)),
    'turn': ((-124,-31),(-127,-51)),
}
EXPECTED = {
    'edge': (5228.66943359375,-334.3509216308594,4000.576416015625,307.40533447265625,29456,1652),
    'corner': (5221.75732421875,-321.9760437011719,3964.477294921875,302.1845703125,29504,1652),
    'three': (5261.43603515625,-221.21485900878906,5070.240234375,308.5629577636719,28241,1591),
    'turn': (5248.240234375,-221.86300659179688,5070.00732421875,301.0456237792969,28794,1591),
}

def all_next(g,name):
    start=g.save_state()
    results=Counter()
    for x,y in product(range(-128,128),repeat=2):
        g.load_state(start)
        S['tick'](g,(0,x,y),True)
        check_a(g,True)
        results[g.read('gMarioState.action')]+=1
    print(name,'next sticks',[(hex(k),v) for k,v in results.items()],flush=True)
    assert results=={0x010208b0:65536}
    g.load_state(start)

def camera_turn(g,s,tab,first):
    # Pulse only the camera on the first air update. Re-aim the second
    # stick at +90 degrees under each resulting camera. The camera may
    # change which raw stick works, but not the 512-unit air turn limit.
    previous=g.save_state()
    base=g.read('gMarioState.faceAngle[1]')
    options={}
    for m in range(64):
        g.load_state(previous)
        a=poll(g,s,first,m)
        cam=a['cam']
        if cam in options:continue
        pad=aim(tab,a['yaw'],cam,16384)
        b=poll(g,s,pad[1:])
        options[cam]=(m,pad[1:],b['yaw'],b['speed'],b['floor'])
    g.load_state(previous)
    assert max(r[2] for r in options.values())==base+1024
    print('camera alternatives',options)

def poll(g,s,stick,mask=0):
    a=g.read('gMarioState.action')
    h=g.read('gMarioState.faceAngle[1]')
    p=frame(g,s,(mask,*stick),True)
    assert p is not None
    assert g.read('gMarioState.controller.buttonDown')&0x603F==mask
    if a==0x0300088e:
        assert abs((p['yaw']-h+32768)%65536-32768)<=512
        for i,k in ((0,'slideVelX'),(2,'slideVelZ')):
            sn=g.read(f"gSineTable[{((p['yaw']+i*8192)%65536)//16}]")
            assert f32(sn*p['speed'])==g.read(f'gMarioState.vel[{i}]')==g.read('gMarioState.'+k)
    return p

def motion(g,p):
    return (p['action'],*(p[k] for k in FIELDS),p['vy'],p['slide'],
        *(g.read('gMarioState.'+k) for k in ('actionTimer','actionState','vel[0]','vel[2]','slideVelX','slideVelZ')))

def main():
    g,s=S['start'](OPEN,True)
    root=g.save_state()
    tab=raw_table(g)
    for name,pads,landing,cam,stored,control,goal,*_ in CASES:
        setup(g,s,root)
        states=[]
        baseline=[]
        plan=pads+control
        for i,stick in enumerate(plan):
            states.append(g.save_state())
            p=poll(g,s,stick)
            baseline.append((motion(g,p),p['cam']))
            if i+1==len(pads):
                assert tuple(p[k] for k in FIELDS)==landing
                assert p['slide']==stored
        delayed=Counter()
        for i,st in enumerate(states):
            for m in MASKS:
                g.load_state(st)
                p=poll(g,s,plan[i],m)
                assert motion(g,p)==baseline[i][0]
                delayed['camera change']+=p['cam']!=baseline[i][1]
                if i+1<len(plan):
                    p=poll(g,s,plan[i+1])
                    delayed['next move changes']+=motion(g,p)!=baseline[i+1][0]
        print(name,'pulses',len(states)*len(MASKS),delayed,flush=True)
        g.load_state(states[len(pads)-2])
        assert g.read('gMarioState.action')==0x0300088e
        assert g.read('gMarioState.faceAngle[1]')==stored
        print('two-air ceiling',stored+1024,'target',goal)
        camera_turn(g,s,tab,TURNS[name][0])
        for j,stick in enumerate(TURNS[name],1):
            assert g.read('gMarioState.action')==0x0300088e
            p=poll(g,s,stick)
            result=tuple(p[k] for k in FIELDS)
            print('turn',j,stick,result,p['action'],p['pushes'])
            if j==1 and name in ('three','turn'):
                assert p['action']=='butt slide air' and p['floor']==1591 and p['vy']==2.
            elif j==2 and name in ('three','turn'):
                assert result==EXPECTED[name] and p['action']=='butt slide'
            elif j==5:
                assert result==EXPECTED[name] and p['yaw']==goal
                assert p['action']=='butt slide air'
                if '--last' in sys.argv:all_next(g,name)
            elif j==6:
                assert p['action']=='backward air kb'
            else:
                assert p['floor']==1652 and p['action']=='butt slide air'
if __name__=='__main__':
    main()
