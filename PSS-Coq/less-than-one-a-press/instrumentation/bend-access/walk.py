"""Inherited-A controller approaches to the three additional braking holds."""
import math
from collections import Counter
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'fast-reset'))
from controller_starts import tick, UP, Z, CENTER
from grounded import BRAKE, WALK
from rory_arch import E, check_a, enter, archpad
from rory_landing import steer

def move(g,p):
    tick(g,p,True)
    check_a(g,True)
    return g.read('gMarioState.action')

def pose(g,s):
    read=lambda k:g.read('gMarioState.'+k)
    return (s.get(read('floor')),read('faceAngle[1]'),read('forwardVel'),*read('pos'))

def improve(best,key,score,route,p):
    if key not in best or score<best[key][0]:
        best[key]=score,route,p

def upper():
    g=E["STAGE"]["enter_slide"](True)
    s={g.address(f"sSurfacePool[{i}]"):683+i+sum(i>=c for c in (968,970,972,974,1094)) for i in range(1126)}
    for k in range(34,70):
        move(g,(0,0,127))
    root=g.save_state()
    stats=Counter()
    best={}
    for shift in range(-35,36,5):
        g.load_state(root)
        for k in range(70,121):
            move(g,(0,shift if k<101 else 0,127))
        base=g.save_state()
        for last in range(123,129):
            for x in (-71,-69,-68,-67,-66,-65,-64,-63,-62,-61,-59,-55):
                g.load_state(base)
                for k in range(121,last+1):
                    move(g,(0,x if k>last-4 else 0,127))
                route=(shift,last,x)
                stats['starts']+=1
                hits=set()
                floors=set()
                for n in range(last+1,350):
                    if move(g,(UP,0,0))!=BRAKE:
                        break
                    if n==last+1: stats['braking']+=1
                    p=pose(g,s)
                    floor,yaw,v,px,py,pz=p
                    if floor in (None,1652,1653):
                        break
                    if px>-3000: continue
                    floors.add(floor)
                    for tag,tx,tz in [('840',-5097,-4685),('828',-5233,1164)]:
                        d=math.hypot(tx-px,tz-pz)
                        improve(best,'nearest '+tag,d,(route,n),p)
                        if d<200: improve(best,'fast '+tag,-v,(route,n),p)
                        if d<200 and g.read('gMarioState.vel[0]')>0: hits.add('east '+tag)
                        if d<200:
                            for e in g.frame_log():
                                if e['type']=='FLT_WALL_PUSH':
                                    wall=s.get(g.address(f"sSurfacePool[{e['surface']}]"))
                                    if wall in (828,829,840,852):
                                        hits.add('hit '+str(wall))
                                        improve(best,'hit '+str(wall),-v,(route,n),p)
                stats.update(hits)
                stats.update(floors & {851,855,826,830})
    print('upper',stats,best,flush=True)

def lower(movie):
    g,s=enter(movie,True)
    root=g.save_state()
    stats=Counter()
    best={}
    headings=set()
    for shift in range(-27,31,3):
        g.load_state(root)
        for n in range(462,502):
            move(g,(0,shift,127) if n<480 else archpad(n))
        base=g.save_state()
        for late in range(508,516):
            for angle in (-34100,-32800,-31800,-30700):
                g.load_state(base)
                for n in range(502,late):
                    move(g,steer(angle if n<late-4 else -25552,g.read('gMarioState.area.camera.yaw')))
                if g.read('gMarioState.action')!=WALK:continue
                before=g.save_state()
                for goal in range(-25848,-25168,48):
                    g.load_state(before)
                    if move(g,steer(goal,g.read('gMarioState.area.camera.yaw')))!=WALK:continue
                    p=pose(g,s)
                    if not -25856<=p[1]<=-25169: continue
                    headings.add(p[1])
                    stats['walk']+=1
                    branch=g.save_state()
                    for button in (UP,UP|Z):
                        g.load_state(branch)
                        route=shift,late,angle,goal,button
                        p0=move(g,(button,0,0) if button==UP else (button,0,127))
                        if p0!=BRAKE:
                            p0=move(g,CENTER)
                        if p0!=BRAKE:continue
                        stats['brake '+str(button)]+=1
                        for delay in range(2300):
                            p=pose(g,s)
                            floor,yaw,v,x,y,z=p
                            if floor in (None,1652,1653):stats['void']+=1;break
                            if not -25856<=yaw<=-25169:stats['yaw changed']+=1;break
                            if floor in (1458,1466,1467):stats['target']+=1
                            improve(best,'closest',math.hypot(x+1940,z+4136),(route,delay),p)
                            improve(best,'fastest',-v,(route,delay),p)
                            action=move(g,CENTER)
                            if action!=BRAKE:
                                stats['exit '+hex(action)]+=1
                                break
                        else:
                            stats['limit']+=1
    print('arch',stats,len(headings),best,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('movie',type=Path)
    ap.add_argument('--only',choices=['upper','lower'])
    args=ap.parse_args()
    if args.only!='lower':upper()
    if args.only!='upper':lower(args.movie)
