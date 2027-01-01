"""Keep the exact first press into 784. Optimize only the next 20 sticks."""
from pathlib import Path
from random import Random
import csv
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from brush_alt784 import history, origin, sticks, tick
from steer784 import components, replay, write


def run(mode):
    pair=mode=='pair'
    early=mode=='early'
    with Path(__file__).with_name("brush_alt784_least.csv").open() as f:
        original=[tuple(int(q[k]) for k in ("buttons","sx","sy")) for q in csv.DictReader(f)]
    g,mesh,root=origin(history("belly"),[6636])
    tab=sticks(g)
    r=lambda k:g.read("gMarioState."+k)
    act=r("action")
    prefix=original[:28]
    for pad in prefix:tick(g,pad)
    assert mesh.get(r("wall"))==784 and r("faceAngle[1]")==27363
    first=g.save_state()
    rng=Random(211)
    checked=0
    def suffix(i,pads):
        nonlocal checked
        checked+=1
        for j,pad in enumerate(pads[i:],i):
            tick(g,pad)
            if mesh.get(r("wall"))!=784 or r("action")!=act or r("slideVelZ")>18.4:
                return -1000.
            if early and j==13:
                return r("slideVelX")/r("slideVelZ")
            if pair and j==18:
                ux,uz=r('slideVelX'),r('slideVelZ')
        vx,vz=r("slideVelX"),r("slideVelZ")
        if pair:
            return -max(uz,vz)-4*max(0,24-min(ux,vx))
        w,t=components(vx,vz)
        if vx<24 or w<24.52:return -1000.
        return -t
    top=suffix(0,original[28:])
    best=original[28:]
    for sweep in range(6):
        order=list(range(14 if early else 19 if pair else 20))
        if sweep==0:order.reverse()
        elif sweep>1:rng.shuffle(order)
        for i in order:
            g.load_state(first)
            for pad in best[:i]:tick(g,pad)
            state=g.save_state()
            angle=r("slideYaw")-r("area.camera.yaw")
            options={tab[(angle+a)%65536] for a in range(0,32768,256)}
            _,x,y=best[i]
            for dx in range(-4,5):
                for dy in range(-4,5):
                    if -128<=x+dx<128 and -128<=y+dy<128:
                        options.add((32768,x+dx,y+dy))
            for pad in sorted(options):
                test=best.copy()
                test[i]=pad
                g.load_state(state)
                score=suffix(i,test)
                if score>top:
                    best=test
                    top=score
        print(sweep,checked,top,flush=True)
    h,faces,starts=origin(history("belly"),[6636])
    rows=replay(h,faces,starts[6636],6636,prefix+best,"stomach slide")
    assert all(v[12:14]==(784,4) for v in rows[-21:])
    print("final",rows[-1],flush=True)
    if pair:
        print("previous",rows[-2])
    if early:
        print("at 6678",rows[-7])
        assert rows[-7][7]/rows[-7][8]==top
    write(Path("build/brush784-"+mode+".csv"),rows)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    mode=sys.argv[1] if len(sys.argv)>1 else "trim"
    if mode not in ("trim","pair","early"):raise SystemExit("Choose trim, pair or early")
    run(mode)
