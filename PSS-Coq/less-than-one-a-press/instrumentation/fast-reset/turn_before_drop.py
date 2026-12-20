"""PSS right before the last walk. Only the held-A controller creates prefixes.
Replays start with Kieran's opening and normal PSS warp. nim identified T11.
The matching calculator predicts one more raw-stick walk and centered travel.
"""
import argparse
from collections import Counter
from pathlib import Path
from random import Random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from controller_starts import _driver, tick, UP, MOVE, CENTER
from heading_replays import late_choices
from movement1512 import advance
from joint3603 import WALK, DECEL, EVENTS

OUT=Path("build/pss-tyler/drop-direction")

def templates():
    paths=_driver()["S"]["paths"]()
    for name,pads in paths.items():
        if pads[-2][0]==UP and len(pads)>=24:
            yield name,list(pads[:-2])
    for name,pads in late_choices():
        yield name,[pads[n] for n in range(3585,max(pads)-1)]


def seed(movie,count):
    OUT.mkdir(parents=True,exist_ok=True)
    g,s=_driver()["S"]["start"](movie,True)
    root=g.save_state()
    rng=Random(45119)
    seen=set()
    read=lambda key:g.read("gMarioState."+key)
    with (OUT/"paths").open("w") as keys,(OUT/"seeds").open("w") as seeds:
        for name,pads in templates():
            g.load_state(root)
            checkpoints={}
            for i,pad in enumerate(pads):
                if i in (17,18,19,len(pads)-7,len(pads)-5,len(pads)-4,len(pads)-3,len(pads)-2):
                    checkpoints[i]=g.save_state()
                tick(g,pad,True)
            initial=len(seen)
            for i in range(count):
                j=rng.choice(list(checkpoints))
                g.load_state(checkpoints[j])
                path=list(pads)
                def stick():
                    return rng.randint(-128,127),rng.randint(-128,127)
                if i:
                    path[j]=(path[j][0],*stick())
                    if i%3==0:
                        path[-1]=(path[-1][0],*stick())
                    if i%4==0:
                        path.append((0,*stick()))
                    if i%5==0:
                        path.pop()
                for pad in path[j:]:
                    tick(g,pad,True)
                if read("action")!=WALK or read("forwardVel")>-340:
                    continue
                if g.read("gCameraMovementFlags")&0x2000 or read("floor.normal.y")<.99999:
                    continue
                xy=read("pos")
                if xy[1]!=-4587:continue
                fields=(3584+len(path),*xy,read("forwardVel"),read("faceAngle[1]"),
                        s[read("floor")],read("area.camera.yaw"))
                if fields in seen:continue
                seen.add(fields)
                print(len(seen),*fields,file=seeds)
                print(name,*[a for pad in path for a in pad],file=keys)
            print(name,len(seen)-initial,len(seen),flush=True)
            keys.flush();seeds.flush()
    print("prefixes",len(seen))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("--count",type=int,default=480)
    args=parser.parse_args()
    seed(args.movie,args.count)
