"""JP climb. Vary the time of taking up lighter steering and the 1067 inputs."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from uphill import start,tick,row
from glance1067 import pads
from pin_launch_jp import raw_table,aim


def test(movie):
    g,s=start(movie,True)
    tab=raw_table(g)
    m=pads()
    for n in range(4411,6579):
        tick(g,m[n],True)
    saved=g.save_state()

    def move(d):
        p=aim(tab,g.read('gMarioState.slideYaw'),g.read('gMarioState.area.camera.yaw'),d)
        tick(g,p,True)
        return p
    results={}
    count=0
    for first in range(6579,6605):
        g.load_state(saved)
        for n in range(6579,6699):
            tick(g,(0,64,121) if n<first else (0,17,66) if n<6683 else m[n],True)
        a=g.save_state()
        for i in (-16384,-15700,-14900,-14300,-13500,-12400):
            g.load_state(a)
            u=move(i)
            if s.get(g.read("gMarioState.wall"))!=1067:
                continue
            b=g.save_state()
            for j in range(-16384,16385,1024):
                g.load_state(b)
                v=move(j)
                if g.read('gMarioState.faceAngle[1]')!=25315:
                    continue
                c=g.save_state()
                for k in range(-16384,16385,1024):
                    g.load_state(c)
                    w=move(k)
                    count+=1
                    if g.read('gMarioState.slideVelZ')>-3.5:
                        continue
                    tail=[move(-13000) for _ in range(3)]
                    if s[g.read('gMarioState.floor')]!=1412:
                        continue
                    x,y,z=g.read("gMarioState.pos")
                    key=(int(x),int(z))
                    if key not in results or z<results[key][0]:
                        results[key]=(z,y,first,i,j,k,[u,v,w]+tail,x)
    print("Trials",count,"integer positions on 1412",len(results))
    for key,val in sorted(results.items()):
        print(key,val)
    assert count==62073 and set(results)=={(-5875,-2620)}
    z,y,first,i,j,k,inputs,x=results[-5875,-2620]
    # Replay the selected inputs without restoring a search checkpoint.
    g,s=start(movie,True)
    assert first==6585
    for n in range(4411,6706):
        tick(g,inputs[n-6699] if 6699<=n<=6704 else m[n],True)
        if n>=6698:
            r=row(g,s,n)
            assert 'child' in r['events'] and r['action']=='butt slide'
            if n==6704:
                assert (r['x'],r['y'],r['z'])==(x,y,z)
                assert y==-3940.995849609375 and z==-2620.28515625
                print("Uninterrupted replay",r)
            if n==6705:
                assert r['floor']==1409 and r['y']<y

if __name__=='__main__':
    test(Path(sys.argv[1]))
