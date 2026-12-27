"""Upper PSS controller screening for early steered takeoffs past the arch.

Start at the fixed Kieran opening and +117.789 braking state on 520.
After 520 all headings below describe stick aim relative to facing, never
assignments to Mario. Run early_skip.py fast44.m64 12288 clean.json clean
to keep the tested crossing through 524. Without clean, the exploratory
search may clip the short wall 894. Use only clean JSON for early_skip_verify.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from carry544 import B, LINE, prefix, step, tick, aim
from skip_pin import bounds

SLIDE = 0x00840452
AIR = 0x0300088E

def launch_zone(row):
    x,y,z,o,speed,vy = row[:6]
    inside, gaps = bounds(*map(Fraction, (x,y,z,o,speed)))
    if vy or not inside:
        return 'outside'
    return 'inside' if min(gaps.values()) > 0 else 'inequality open'

def summary(g):
    return [*g.read("gMarioState.pos"), g.read("gMarioState.faceAngle[1]"),
            g.read("gMarioState.forwardVel"), g.read("gMarioState.vel[1]")]

def search(movie, total, output, clean=False, collect=None):
    g,s = prefix(movie,True,-18,-6)
    root = g.save_state()
    counts = Counter()
    origins = Counter()
    landings = Counter()
    best = {}
    rng = random.Random(10471028)
    for i in range(total):
        if i < 3072:
            # Eight possible braking releases. Six directions across the arch.
            # Eight choices on the approach. Eight ways to turn after launch.
            kick = [36,48,60,72,80,92,104,120][i//384]
            a = [-8192,-4096,0,4096,8192,16384][i//64%6]
            b = [2048,4096,6144,8192,10240,12288,14336,16384][i//8%8]
            c = [-8192,0,4096,8192,12288,14336,16384,20480][i%8]
            plan = [kick]+[a]*8+[b]*9+[c]*41
            if clean:
                k = i//384+1
                plan = [0]*4+[a]*k+[b]*(14-k)+[c]*41
        elif i==3072:
            plan = [80]+[0]*3+[16384]*55
        else:
            record = rng.choice(list(best.values()))
            plan = record['plan'][:]
            for _ in range(1+rng.randrange(3)):
                ends = [5,14,24,40,59] if clean else [1,5,14,24,40,59]
                j = rng.randrange(4 if clean else 0,rng.choice(ends))
                if j==0:
                    plan[0] = min(127,max(-128,plan[0]+rng.choice((-24,-6,-1,1,6,24))))
                else:
                    delta = rng.choice((64,256,1024,2048,4096,8192,16384))*rng.choice((-1,1))
                    for k in range(j,min(len(plan),j+rng.randint(1,10))):
                        plan[k] += delta
        g.load_state(root)
        launch = None
        prev = None
        ground = None
        turned = 0
        tags = set()
        def offer(key,score):
            if key not in best or score>best[key]['score']:
                best[key]=dict(score=score,trial=i,plan=plan,n=n,origin=ground,launch=launch,
                               event=[floor,act,*summary(g)])
        for n,d in enumerate(plan,521):
            cmd = LINE[n-521] if clean and n<=524 else (B,d,127) if n==521 else aim(g,d)
            tick(g,cmd,True)
            act = g.read('gMarioState.action')
            if act not in (AIR,SLIDE):
                if launch:
                    tags.add('other')
                break
            floor = s.get(g.read('gMarioState.floor'))
            if n<531:
                if n==521 and act!=AIR:
                    break
                continue
            if act==SLIDE and not launch:
                ground = floor
                prev = act
                if n>=553:
                    break
                continue
            if prev==SLIDE and act==AIR:
                launch = [n,*summary(g)]
                if collect is not None:
                    collect('launch', i, ground, tuple(launch), None)
                origins[ground]+=1
                tags.add(launch_zone(launch[1:]))
                tags.add('launch')
                lx,ly,lz,yaw,v,vy=launch[1:]
                offer('end'+str(ground),yaw if yaw<0 else yaw-65536)
                offer('speed'+str(ground),v)
                offer('height'+str(ground),ly)
            prev = act
            if launch is None:
                if n>=553:break
                continue
            x,y,z = g.read('gMarioState.pos')
            vx,vy,vz = g.read('gMarioState.vel')
            if act==SLIDE or vy>0:
                if 'contact' not in tags:
                    landings[ground,floor,'bounce' if vy>0 else 'slide']+=1
                    tags.add('contact')
                    offer('land'+str(floor),-vx+vz)
                    offer('westland',-x)
                    if vy>0:
                        if collect is not None:
                            collect('bounce', i, ground, tuple(launch), (n, floor, plan[:n-520]))
                        tags.add('bounce')
                        offer('bounce'+str(floor),-vx+vz)
                    else:
                        if collect is not None:
                            collect('landing', i, ground, tuple(launch), (n, floor, plan[:n-520], tuple(summary(g))))
                        break
                elif act==SLIDE:
                    tags.add('post')
                    offer('post'+str(floor),-vx+vz)
                    break
            if act!=AIR:break
            if x<0 and -5300<z<-4100:
                offer('cross',y-abs(x+700)*0.7-abs(z+4526)*0.5)
                offer('earlywest',-x+0.9*(y+2825))
            if y>-2825:
                offer('west',-x)
            if vx<0 and vz>0:
                tags.add('turn')
                turned+=1
                offer('best',-vx+vz+0.06*(y+2200))
                offer('earliest',-n+vz/1000)
                offer('high',y)
                offer('time',turned)
                offer('useful',-vx+vz)
                offer('forward',vz)
                offer('project',z-x+y)
            if y<-3800:break
        counts.update(tags)
        if (i+1)%3072==0 or i+1==total:
            print(i+1,counts,origins,flush=True)
            print('landing',landings,flush=True)
            for k in ('cross','west','westland','high','forward','time','best','earliest'):
                if k in best:print(k,best[k]['origin'],best[k]['n'],best[k]['event'],flush=True)
            output.write_text(json.dumps(best))
    return best

if __name__=='__main__':
    search(Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]),'clean' in sys.argv)
