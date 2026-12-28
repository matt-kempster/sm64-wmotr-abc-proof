"""Does a backward crouch-brake from floor 982 reach the lower bend?"""
import math
from collections import Counter
from pathlib import Path
import argparse
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk import move, improve, pose, BRAKE, WALK, CENTER, UP, Z
from brake303 import paths, opening
from grounded import DECEL

def search(movie):
    g,s=opening(movie,True,"982")
    root=g.save_state()
    read=lambda k:g.read("gMarioState."+k)
    def key():
        return pose(g,s)+(read("action"),read("actionState"),read("input"),
           read("area.camera.yaw"),g.read("gCameraMovementFlags"),
           read("slideYaw"),read("slideVelX"),read("slideVelZ"))
    totals=Counter()
    best={}
    walks=set()
    entries=set()
    sticks=[(round(r*math.sin(j*math.pi/32)),round(r*math.cos(j*math.pi/32)))
            for r in (35,123) for j in range(64)]
    for name,pads in paths():
        g.load_state(root)
        for n,raw in enumerate(pads+[CENTER],3585):
            if n>=3601 and read("action")==WALK and read("forwardVel")<-220 and not g.read("gCameraMovementFlags")&0x2000 and key() not in walks:
                walks.add(key())
                cp=g.save_state()
                for pause in (0,1):
                    g.load_state(cp)
                    if pause and move(g,CENTER)!=DECEL:continue
                    base=g.save_state()
                    for x,y in sticks:
                        g.load_state(base)
                        totals['tests']+=1
                        move(g,(Z|UP,x,y))
                        if move(g,CENTER)!=BRAKE or abs(read("forwardVel"))<190:continue
                        totals['fast']+=1
                        if key() in entries:continue
                        entries.add(key())
                        route=name,n,pause,x,y
                        p=pose(g,s)
                        floor,yaw,v,px,py,pz=p
                        close=6912<=yaw<=7599 if v<0 else -25856<=yaw<=-25169
                        if close:
                            totals["heading"]+=1
                            improve(best,"heading speed",-abs(v),route,p)
                        for delay in range(100):
                            p=pose(g,s)
                            floor,yaw,v,px,py,pz=p
                            if floor in (None,1652,1653):totals["void"]+=1;break
                            d=math.hypot(px+1940,pz+4136)
                            improve(best,"any",d,(route,delay),p)
                            if close:improve(best,"aligned",d,(route,delay),p)
                            if floor in (1458,1466,1467):totals["support"]+=1
                            if move(g,CENTER)!=BRAKE:totals["ended"]+=1;break
                        else:totals["limit"]+=1
                g.load_state(cp)
            move(g,raw)
    print('982',len(walks),len(entries),totals,best,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('movie',type=Path)
    search(ap.parse_args().movie)
