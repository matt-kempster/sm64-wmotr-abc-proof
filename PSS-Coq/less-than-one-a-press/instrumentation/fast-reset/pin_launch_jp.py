"""Steer an ordinary JP landing through a first-quarter or second-quarter launch."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, CENTER, prepare, frame, compact, six

def raw_table(g):
    atan=[g.read(f'gArctanTable[{i}]') for i in range(1025)]
    table={}
    for i in range(-122,122):
        for j in range(-122,122):
            if abs(i)==1 or abs(j)==1 or i*i+j*j<4096:continue
            x,z=abs(i),abs(j)
            a=atan[int(.5+1024*min(x,z)/max(x,z))]
            if x>z:a=16384-a
            if j>0:a=32768-a
            if i<0:a=-a
            def full(v):return v+(6 if v>0 else -6 if v<0 else 0)
            table.setdefault(a%65536, (0,full(i),full(j)))
    return table

def aim(table,base,cam,d):
    x=(base-cam+(d//16)*16+8)%65536
    for diff in range(150):
        for k in [x-diff,x+diff]:
            if k%65536 in table:return table[k%65536]
    raise ValueError(x)

def shifted(dx,dz):
    return (2174.4287109375+dx,-1863,-2098.978515625+dz,307.028564453125,-24368)

def attempt(g,s,root,table,held=True,dx=4,dz=-4,launch=8192,early=15488,cut=28,late=11520,
            after=7680,finish=3072,verbose=False,replay=None,scheduled=True,short=False,
            stored=-24368,band=None,small=False):
    if small:
        # Raw (-128,-8) differs from the ideal +5056. Compensate in the
        # supplied start so the landing still matches the target speed.
        x,z=2172.88720703125+(dx-4),-2103.712646484375+(dz+4)
        prepare(g,s,root,(x,-1863,z,305.70245361328125,-24368))
    elif short:
        prepare(g,s,root,(2199.21484375,-1875.6053466796875,-2124.6103515625,307.028564453125,-24368),-16)
    else:
        prepare(g,s,root,shifted(dx,dz))
    g.write("gMarioState.slideYaw",stored)
    pads=[];events={};best=0
    take=land=end=None
    for i in range(-4,183):
        base=g.read('gMarioState.'+('slideYaw' if i==0 else 'faceAngle[1]'))
        cam=g.read('gMarioState.area.camera.yaw')
        if i==0 and not short and dx==4 and dz==-4:
            assert base==stored and cam==-4096
        if i< -1:d=16384 if short else None
        elif i==-1:d=5056 if small else 16384
        elif i==0:d=launch
        elif i<=cut:d=early
        elif i<=40:d=late
        elif i<=56:d=after
        elif i<=65:d=finish
        else:d=None
        if replay is not None:
            pad=replay[i+4]
        elif i==66:pad=(0x2000,0,0)
        elif d is None:pad=CENTER
        else:pad=aim(table,base,cam,d)
        pads.append(pad)
        p=frame(g,s,pad,held)
        if p is None:break
        if i==0 and band is not None:
            assert band[0] <= (p["intend"]-base)%65536 <= band[1]
            assert g.read('gMarioState.intendedMag')==32
        gap=p['y']-p['floorHeight']
        if 40<i<=56 and p['floor'] not in (1652,1653):best=max(best,gap)
        if verbose and (i in [-1,0,1,27,39,40,41,54,55,56,57,65,66,70,79,182] or p['pushes']):
            print(i,pad,compact(p),gap,'target',d,'actual',(p['intend']-base+32768)%65536-32768)
        for k in ('box','child','pickup'):
            if k in p["events"]:events.setdefault(k,i)
        if i==-1:land=six(p)
        if i==0:take=compact(p)
        if i==65:end=six(p)
        if scheduled:
            if i==0 and p["action"]!="butt slide air":break
            if i==57 and p["action"]!="freefall":break
            if i==76 and "box" not in events:break
        if 'pickup' in events:break
    return pads,events,best,land,take,end

INPUTS=Path(__file__).with_name("pin_launch_pads.csv")
CLOSE=Path(__file__).with_name("pin_launch_close.csv")
def encode(seq):
    return 'update,buttons_without_a,x,y\n'+''.join(f"{j},{b},{x},{y}\n" for j,(b,x,y) in enumerate(seq,-4))

def main():
    g,s=S["start"](OPEN,True)
    root=g.save_state()
    t=raw_table(g)
    wanted={'box':70,'child':79,'pickup':182}
    current=attempt(g,s,root,t)
    assert current[1]==wanted and current[3]==(1464.,-1942.6053466796875,-2786.,301.6285400390625,-24368,1220)
    print("planned",current[1:])
    if "--save" in sys.argv:
        INPUTS.write_text(encode(current[0]),encoding="ascii")
    saved=[tuple(map(int,line.split(',')[1:])) for line in INPUTS.read_text().splitlines()[1:]]
    assert saved==current[0] and len(saved)==187
    assert [i for i,(b,x,y) in enumerate(saved,-4) if b]==[66] and saved[70]==(8192,0,0)
    fixed=attempt(g,s,root,t,replay=saved,verbose="--verbose" in sys.argv)
    assert fixed==current
    print("fixed",fixed[1:])
    same=attempt(g,s,root,t,dx=0,dz=0,replay=saved,scheduled=False)
    print("exact B with side",same[1:])
    near=attempt(g,s,root,t,dx=3.125,dz=-3.8828125,replay=saved,scheduled=False)
    print("near",near[1:])
    assert not same[1] and not near[1] and len(same[0])==len(near[0])==187
    short=attempt(g,s,root,t,short=True,scheduled=False)
    print("short",short[0][:6],short[1:])
    assert short[1:]==fixed[1:] and short[0][3:]==saved[3:]
    assert attempt(g,s,root,t,short=True,replay=short[0])==short
    close=attempt(g,s,root,t,small=True,launch=8256,early=15472,scheduled=False)
    print("small",close[0][:6],close[1:])
    if "--fraction" in sys.argv:
        aims=[]
        for d in range(7168,9377,16):
            r=attempt(g,s,root,t,small=True,launch=d)
            if r[1]==wanted:aims.append((d,r[0][4],r[3],r[4],r[5]))
        print("fraction aims",len(aims),aims[:1])
        turns=[]
        for first in range(14720,16769,16):
            r=attempt(g,s,root,t,small=True,launch=8256,early=first)
            if r[1]==wanted:turns.append((first,r[0][5],r[3],r[4],r[5]))
        print("fraction turns",len(turns),turns[:1])
        good=[]
        for i in range(0,9):
            for j in range(0,10):
                r=attempt(g,s,root,t,small=True,launch=8256,dx=4+i/16,dz=-4-j/16)
                if r[1]==wanted:
                    x,_,z,*_=r[3]
                    good.append(((x-1460)**2+(z+2782)**2,i,j,r[3],r[4],r[5]))
        print("fraction wins",len(good),sorted(good)[:1])
    assert close[1]==wanted and close[3]==(1462.2501220703125,-1942.40576171875,
                                         -2784.9384765625,301.6285400390625,-24368,1220)
    if "--save" in sys.argv:
        CLOSE.write_text(encode(close[0]),encoding="ascii")
    fixed_close=[tuple(map(int,line.split(',')[1:])) for line in CLOSE.read_text().splitlines()[1:]]
    assert len(fixed_close)==187 and [p[0] for p in fixed_close]==[p[0] for p in saved]
    assert attempt(g,s,root,t,small=True,replay=fixed_close,scheduled=False)==close
    if "--stored" in sys.argv:
        angles=sorted(t)
        print("sticks",len(t),"maximum yaw gap",max(b-a for a,b in zip(angles,angles[1:]+[angles[0]+65536])))
        wins=[]
        for k in range(-32,33):
            r=attempt(g,s,root,t,stored=-24368+16*k,replay=saved)
            if r[1]==wanted:wins.append(8192-16*k)
        print("bins",sorted(wins))
        # The raw launch pad gives intended yaw -16170 at this camera.
        # Supply the old slide yaw once before the four air updates.
        for d in range(8176,8464):
            r=attempt(g,s,root,t,stored=-16170-d,replay=saved,band=(d,d))
            assert r[1]==wanted,(d,r[1:])
        print("full band",288)
        checked=[]
        for a in range(-32768,32768,1024):
            pad=aim(t,a,-4096,8320)
            r=attempt(g,s,root,t,stored=a,replay=saved[:4]+[pad]+saved[5:],band=(8176,8463))
            if r[1]!=wanted:print("yaw miss",a,pad,r[4])
            else:checked.append(a)
        print("retargeted",len(checked))
        assert len(checked)==64
    if "--grid" in sys.argv:
        wins=[]
        for i in range(-2,11):
            for j in range(-10,3):
                r=attempt(g,s,root,t,dx=i,dz=j,replay=saved)
                if 'pickup' in r[1]:wins.append((i*i+j*j,i,j,r[3],r[4]))
        print("integer winners",len(wins),sorted(wins)[:4])
        assert len(wins)==21 and min(wins)[:3]==(32,4,-4)
        fine=[]
        for i in range(48,65):
            for j in range(60,65):
                r=attempt(g,s,root,t,dx=i/16,dz=-j/16,replay=saved)
                if 'pickup' in r[1]:fine.append((i*i+j*j,i,j,r[3],r[4]))
        print("fine",len(fine),sorted(fine)[:1])
        assert len(fine)==20 and min(fine)[:3]==(6994,55,63)
    g,s=S["start"](OPEN,False)
    up=attempt(g,s,g.save_state(),t,held=False,replay=saved,verbose="--verbose" in sys.argv,scheduled=False)
    print("A up",up[1:])
    assert len(up[0])==187 and not up[1] and up[3:5]==fixed[3:5]
if __name__=="__main__":main()
