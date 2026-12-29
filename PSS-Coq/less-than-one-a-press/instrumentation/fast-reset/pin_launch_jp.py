"""Steer an ordinary JP landing through a first-quarter or second-quarter launch."""
import math
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_land_jp import S, OPEN, CENTER, prepare, frame, compact, six, check_a
from rory_landing import steer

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
            after=7680,finish=3072,verbose=False,replay=None):
    prepare(g,s,root,shifted(dx,dz))
    pads=[];events={};best=0
    for i in range(-4,185):
        base=g.read('gMarioState.'+('slideYaw' if i==0 else 'faceAngle[1]'))
        cam=g.read('gMarioState.area.camera.yaw')
        if i< -1:d=None
        elif i==-1:d=16384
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
        gap=p['y']-p['floorHeight']
        if 40<i<=56 and p['floor'] not in (1652,1653):best=max(best,gap)
        if verbose and (i in [-1,0,1,27,39,40,41,54,55,56,57,65,66,70,79,182] or p['pushes']):
            print(i,pad,compact(p),gap,'target',d,'actual',(p['intend']-base+32768)%65536-32768)
        for k in ('box','child','pickup'):
            if k in p["events"]:events.setdefault(k,i)
        if i==-1:land=six(p)
        if i==0:take=compact(p)
        if i==65:end=six(p)
        if i==0 and p["action"]!="butt slide air":break
        if i==57 and p["action"]!="freefall":break
        if i==76 and "box" not in events:break
        if 'pickup' in events:break
    return pads,events,best,land,take,locals().get("end")

INPUTS=Path(__file__).with_name("pin_launch_pads.csv")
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
    same=attempt(g,s,root,t,dx=0,dz=0,replay=saved)
    print("exact B with side",same[1:])
    if "--grid" in sys.argv:
        wins=[]
        for i in range(-2,11):
            for j in range(-10,3):
                r=attempt(g,s,root,t,dx=i,dz=j,replay=saved)
                if 'pickup' in r[1]:wins.append((i*i+j*j,i,j,r[3],r[4]))
        print("integer winners",len(wins),sorted(wins)[:4])
    g,s=S["start"](OPEN,False)
    up=attempt(g,s,g.save_state(),t,held=False,replay=saved,verbose="--verbose" in sys.argv)
    print("A up",up[1:])
if __name__=="__main__":main()
