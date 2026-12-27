"""JP controller releases from the upper 1220 post. See arch544.md."""
from collections import Counter
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rory_arch import archpad, charged, tick, check_a, B, air_sticks
from rory_arch_sticks import AIR,SLIDE

def show(p):
    return [p[k] for k in ("action","floor","speed","yaw","x","y","z","vy","pushes")]

def survey(movie,held):
    g,s=charged(movie,held,535)
    pads=[(B,x,y) for _,x,y in air_sticks()]
    counts=Counter()
    starts={}
    for n in range(535,2104):
        base=g.save_state()
        for j,pad in enumerate(pads):
            g.load_state(base)
            tick(g,pad,held)
            check_a(g,held)
            act=g.read("gMarioState.action")
            counts[act]+=1
            if act==AIR:
                x,y,z=g.read("gMarioState.pos")
                yaw=g.read("gMarioState.faceAngle[1]")
                v=g.read("gMarioState.forwardVel")
                assert x<=1480 and z>=-1880 and -25080<=yaw<=-24069
                assert g.read("gMarioState.vel[1]")==0
                starts[n,j]=(x,y,z,yaw,v)
        g.load_state(base)
        tick(g,archpad(n),held)
        check_a(g,held)
    print("released",held,counts,len(starts),flush=True)
    for l in range(535,2104,50):
        keys=[k for k in starts if l<=k[0]<l+50]
        if keys:
            print(l,len(keys),min(keys),max(keys),[(min(a),max(a)) for a in zip(*(starts[k] for k in keys))],flush=True)
    assert counts=={AIR:2191,SLIDE:99794}
    assert sum(n<1100 for n,j in starts)==1074
    assert all(987<=n<=1099 or 2027<=n<=2103 for n,j in starts)
    return starts

if __name__=="__main__":
    for held in (True,False):
        q=survey(Path(sys.argv[1]),held)
        if held:
            first=q
        else:
            assert first==q
