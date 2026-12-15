"""Controller states through first bend contact, for the quarter-step comparison."""
import argparse
from collections import Counter
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("controls.py")))
S,E,ENTRY,N,MOVE = (R[k] for k in ("S","E","ENTRY","N","MOVE"))
BEND = {1135,1136,1139}


def sample(movie,held):
    g,floors = S["start"](movie,held)
    def tick(pad=N):
        S["tick"](g,pad,held)
    def read(k):
        return g.read("gMarioState."+k)
    for pad in S["paths"]()["fast44"][:22]:
        tick(pad)
    rear = g.save_state()
    sticks = {}
    for x in range(-128,128):
        for y in range(-128,128):
            g.load_state(rear)
            tick((8,x,y))
            if read("action")==0x04000440 and read("actionState")==1:
                k = (*read("pos"),read("faceAngle[1]"),read("area.camera.yaw"))
                sticks.setdefault(k,(x,y))
    assert len(sticks)==371
    count = Counter()
    rows = []
    for x,y in sticks.values():
        g.load_state(rear)
        tick((8,x,y))
        for n in range(3608,3640):
            tick(MOVE if n==3608 else N)
            if n<3614:
                continue
            speed = read("forwardVel")
            if n==3614 and speed==0:
                count["stopped"]+=1
                break
            assert read("action")==E["DECEL"]
            assert read("input")&16 and g.read("gCameraMovementFlags")&0x2000
            log = g.frame_log()
            steps = [i["stepNum"] for i in log if i["type"]=="FLT_BEGIN_MOVEMENT_STEP"]
            assert steps==[1,2,3,4]
            bend = next((w["surface"]+683 for w in ENTRY["pushes"](g)
                         if w["surface"]+683 in BEND),0)
            rows.append((x,y,n,*read("pos"),speed,read("faceAngle[1]"),floors[read("floor")],bend))
            if bend:
                count[n,bend]+=1
                break
            assert speed==-376.783966064453125+(n-3614) and read("faceAngle[1]")==0
        else:
            raise AssertionError((x,y))
    print("held",held,count,"updates",len(rows),flush=True)
    assert count["stopped"]==44
    return rows


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("out",type=Path)
    args = ap.parse_args()
    rows = sample(args.movie,True)
    assert rows==sample(args.movie,False)
    with args.out.open("w",encoding="ascii") as out:
        for row in rows:
            print(*row,file=out)
