"""New floor 982 controller prefixes leading into a C-up walk.

Use the held-A JP engine up to the walk. The companion rory890.cpp models
the final walk, out to the corner. Never use the projection as a replay.
"""
import argparse
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from turn_before_drop import tick, _driver, WALK, templates

OUT = Path("build/pss-tyler/rory890")


def main(movie, count):
    OUT.mkdir(parents=True, exist_ok=True)
    g, surfaces = _driver()["S"]["start"](movie, True)
    cp = g.save_state()
    rng = Random(8901050)
    seen = set()
    read = lambda k: g.read("gMarioState." + k)
    with (OUT / "seeds").open("w") as seeds, (OUT / "paths").open("w") as pads:
        for key, steps in templates():
            if key not in ("fast44", "close", "short", "near44", "via1136", "via1139",
                           "batch10-5570", "batch10-6916", "batch2-1181", "side"):
                continue
            g.load_state(cp)
            states = {}
            for j, pad in enumerate(steps):
                if j in (16, 17, 18, 19) or j >= len(steps)-5:
                    states[j] = g.save_state()
                tick(g, pad, True)
            n = len(seen)
            for i in range(count):
                path = steps[:]
                start = rng.choice(list(states))
                def move(j):
                    b,x,y = path[j]
                    scale = rng.choice((8, 18, 64, 255))
                    def shift(z): return rng.randrange(max(-128,z-scale), min(128,z+scale+1))
                    path[j] = (b,shift(x),shift(y))
                if i:
                    move(start)
                    if i%4==1:
                        move(rng.randrange(start, len(steps)))
                    if i%3==1:
                        move(-1)
                    if i%6==2:
                        path.append((0,rng.randint(-128,127),rng.randint(-128,127)))
                    elif i%6==3 and start<len(steps)-1:
                        path.pop()
                    if start<=19 and i%5==0:
                        path[19]=(rng.choice((1,2)),*path[19][1:])
                g.load_state(states[start])
                for pad in path[start:]:
                    tick(g, pad, True)
                if read("action")!=WALK or read("forwardVel")>-340:
                    continue
                if g.read("gCameraMovementFlags")&0x2000 or read("floor.normal.y")<.99999:
                    continue
                p=read("pos")
                if p[1]!=-4587:
                    continue
                data = (3584+len(path),*p,read("forwardVel"),read("faceAngle[1]"),
                        surfaces[read("floor")],read("area.camera.yaw"))
                if data in seen:
                    continue
                seen.add(data)
                print(len(seen),*data,file=seeds)
                print(key,*(x for pad in path for x in pad),file=pads)
            print(key, len(seen)-n, len(seen), flush=True)
            seeds.flush()
            pads.flush()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--count",type=int,default=3200)
    args=parser.parse_args()
    main(args.movie,args.count)
