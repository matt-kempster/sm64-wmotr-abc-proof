"""Check the 6688 controller arrival across all sticks and button variants."""
import csv
from itertools import product
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from steer784 import opening,replay,components
from climb_continuous import A,STAGE

def check():
    g,mesh,roots=opening([6640])
    with Path("build/steer784-784-charged.csv").open() as f:
        pads=[tuple(int(q[k]) for k in ("buttons","sx","sy")) for q in csv.DictReader(f)]
    end=replay(g,mesh,roots[6640],6640,pads)[-1]
    assert end[0]==6688 and end[12]==784 and end[9]==-27933
    saved=g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    act=read("action")
    stats=Counter()
    best={}
    def trial(buttons,sx,sy,group):
        g.load_state(saved)
        STAGE["advance"](g,buttons,sx,sy)
        assert not g.read("gPlayer1Controller.buttonPressed") & A
        vx,vz=read("slideVelX"),read("slideVelZ")
        w,t=components(vx,vz)
        stats[(group,mesh.get(read("wall")),read("faceAngle[1]"),read("action")==act,w>0)]+=1
        for k,v in (("inward",w),("slow",-t),("fast",t),("lowX",-vx),("highX",vx)):
            if k not in best or best[k][0]<v:
                best[k]=(v,buttons,sx,sy,vx,vz,read("pos"))
    for x,y in product(range(-128,128),repeat=2):
        trial(A,x,y,"sticks")
    for b in range(16):
        buttons=(b&7)<<13 | (b&8)
        if buttons==A:continue
        for x,y in product((-128,-64,0,64,127),repeat=2):
            trial(buttons,x,y,"buttons")
    print("group, wall, facing, same action, still inward")
    for q,count in stats.items():
        print(*q,count)
    for k,v in best.items():
        print(k,v)
    assert stats["sticks",784,-27421,True,False]==65536
    assert stats["buttons",784,-27421,True,False]==15*25

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    check()
