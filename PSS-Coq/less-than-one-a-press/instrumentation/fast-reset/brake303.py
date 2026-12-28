"""Inherited-A brake and delayed crouch branches from Kieran's 982 opening.

Stop each brake carry at the first action change. No in-course pose edits.
Export one real braking checkpoint per recorded state for brake303.cpp.
"""
import sys, math, runpy
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from rear_incoming import opening, tick, check_a, approaches, _driver
from grounded import B,Z,N,UP,BRAKE,DECEL,WALK,SLIDE
from fresh_brake import AIR,CROUCH
from regain3629 import approaches as turns

def paths():
    base=_driver()["S"]["paths"]()
    yield from base.items()
    fast=base['fast44']
    for name,p in turns(lambda n:fast[n-3585]).items():
        yield name,fast[:22]+p
    lib=runpy.run_path(str(HERE/'west-gap.py'))
    for name in ("SHORT","LONG"):
        yield name,lib["inputs"](lib[name])
    east=runpy.run_path(str(HERE.parent/'rear-walk'/'alternatives.py'))['EAST']
    for key,walk in [('early',[(96,-78),(88,-87),(80,-94),(71,-101),(61,-107),(32,-118)]),
                     ('late',[(99,-74),(94,-80),(87,-88),(75,-98),(53,-111)])]:
        yield 'east-'+key,fast[:25]+[(0,x,y) for x,y in east[:20]+walk]
    for name,pads,_ in approaches():
        if name in ("6828","44","13","3425","2282","789","lip-landing","delayed-slide","corner-1787"):
            yield name,[pads.get(n,N) for n in range(3585,3645)]

def scan(movie,out):
    g,s=opening(movie,True,"982")
    root=g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    def move(m):
        tick(g,m,True)
        check_a(g,True)
        return read('action')
    def pose():
        return (s.get(read('floor')),read('forwardVel'),read('faceAngle[1]'),*read('pos'))
    def key():
        return pose()+(read('action'), read('actionState'),read('input'),read('area.camera.yaw'),
                       g.read('gCameraMovementFlags'), read('slideYaw'), read('slideVelX'), read('slideVelZ'))
    def hor():
        x,_,z=read('vel')
        return math.hypot(x,z)
    trials=Counter()
    results=Counter()
    ends=Counter()
    walls=Counter()
    items={}
    def keep(label,v,row):
        if label not in items or items[label][0]<v:items[label]=v,row
    release=[(0,0),(7,0),(8,0),(-35,-104),(21,-120),(38,-117),(-29,-62),(73,26),(94,-58)]
    release.extend((round(r*math.sin(i*math.pi/16)),round(r*math.cos(i*math.pi/16)))
                   for r in (40,119) for i in range(32))
    seen=set()
    braking=set()
    def carry(plan):
        delay=0
        while read('action')==BRAKE and abs(read('forwardVel'))>295 and delay<92:
            site=key()
            if site in braking:return
            braking.add(site)
            p=pose()
            walls[p[0]]+=1
            keep('last',delay,(plan,p))
            keep('farthest',-p[-1],(plan,delay,p))
            results['positive_brake']+=p[1]>0
            cp=g.save_state()
            action=move((B,0,0))
            log=[e for e in g.frame_log() if e['type']=='FLT_EXECUTE_ACTION']
            slide=next((e for e in log if e['action']==SLIDE),None)
            if slide:
                results["slide"]+=1
                assert tuple(e['action'] for e in log)==(BRAKE,0x00800457,SLIDE)
                assert slide["forwardVel"]<0
                after=pose()
                h=hor()
                results['positive_slide']+=after[1]>0
                results['fast_scalar']+=abs(after[1])>303
                results['fast_motion']+=h>303
                results['air']+=action==AIR
                results['wall903']+=any(ev["type"]=="FLT_WALL_PUSH" and s.get(g.address(f"sSurfacePool[{ev['surface']}]"))==903 for ev in g.frame_log())
                later=move(N)
                h2=hor()
                results['next_air']+=later==AIR
                results['next_fast']+=h2>303
                row=(plan,delay,p,after,h,pose(),h2)
                keep('motion',h,row)
                keep('next',h2,row)
                print(*slide["pos"],slide["forwardVel"],slide["faceAngle"][1],*slide["vel"],*after[3:],after[1],h,*plan,delay,file=out)
            else:
                results['other']+=1
            g.load_state(cp)
            move(N)
            delay+=1
        ends[hex(read('action'))]+=1
    for name,pads in paths():
        g.load_state(root)
        for n,raw in enumerate(pads+[N],3585):
            if n>=3601 and read('action')==WALK and abs(read('forwardVel'))>305 and not g.read("gCameraMovementFlags")&0x2000:
                state=key()
                if state not in seen:
                    seen.add(state)
                    start=g.save_state()
                    # Centering from a non-sidle walk can give neutral
                    # deceleration. Try crouch now and one poll later.
                    for pause in (0,1):
                        g.load_state(start)
                        if pause and (move(N)!=DECEL or abs(read('forwardVel'))<305):continue
                        launch=g.save_state()
                        trials['bases']+=1
                        for x,y in release:
                            if abs(x)<8 and abs(y)<8:continue
                            g.load_state(launch)
                            trials['z']+=1
                            a=move((Z|UP,x,y))
                            if a==CROUCH:
                                trials['crouch']+=1
                                a=move(N)
                                if a==BRAKE and abs(read('forwardVel'))>295:
                                    trials['brake']+=1
                                    carry((name,n,pause,x,y))
                            elif a==AIR:
                                trials['direct_air']+=1
                    g.load_state(start)
            move(raw)
        print(name,len(seen),len(braking),trials,results,flush=True)
    print('stops',ends,'floors',walls)
    for k,v in items.items():print(k,v)
if __name__=='__main__':
    with Path(sys.argv[2]).open("w") as f:scan(Path(sys.argv[1]),f)
