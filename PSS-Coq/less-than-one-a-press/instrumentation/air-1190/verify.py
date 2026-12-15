"""JP controller approaches to the inner side of 1190 and 1191."""
import argparse
from collections import Counter
import csv
from io import StringIO
from itertools import product
from pathlib import Path
import runpy
from struct import pack, unpack

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
E, ENTRY, N = S["E"], S["ENTRY"], S["N"]
# Sticks at 3602, 3603 and 3626. Last sample, quarter, turn, end floor.
LINES = {
    "corner": ((71,-72),(35,21),(-24,-73),3714,2,1190,1653),
    "edge": ((72,-86),(-86,44),(-24,-73),3714,2,1190,1653),
    "inside": ((63,-75),(49,20),(-24,-73),3714,2,1190,1511),
    "west": ((97,-59),(21,-41),(-25,-78),3714,2,1190,1653),
    "early": ((-38,-32),(-20,-119),(-38,-74),3708,1,1191,1653),
    "reverse": ((-15,-96),(39,-125),(-41,-74),3737,3,1190,1653),
}


def f32(v):
    return unpack("f",pack("f",v))[0]


def plane(p):
    return f32(f32(f32(p[0]*0.4792170226573944) + f32(p[2]*-0.8776963949203491))-5403.25)


def verify(movie,held):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    read = lambda k:g.read("gMarioState."+k)
    def step(pad=N):
        S["tick"](g,pad,held)
        assert not ENTRY["pair"](g)
        return [w["surface"]+683 for w in ENTRY["pushes"](g)]
    out = StringIO()
    rows = csv.writer(out,lineterminator="\n")
    rows.writerow("name,sample,quarter,x,y,z,speed,yaw,vx,vz,floor,walls,query_d".split(","))
    grid = (-128,-96,-64,-32,0,32,64,96,127)
    for name,(a,b,c,last,q,wall,end) in LINES.items():
        g.load_state(base)
        pads = ENTRY["controls"](HERE.parent/"into-1042/inputs.csv",3585)["fast42"]
        pads[17:19] = [(0,*a),(0,*b)]
        pads[41] = (8,*c)
        turns = []
        for j in range(3585,last+1):
            s = read("forwardVel")
            w = step(pads[j-3585] if j-3585<len(pads) else N)
            if j<3627:
                continue
            turn = s*read("forwardVel")<0 and w
            if turn and j<last:
                turns.append(w[-1])
            if j<last:
                assert read("action")==E["DECEL"]
            if j in (3627,last-1,last) or turn and j>=3695:
                p = read("pos")
                d = ""
                if j==last:
                    d = plane(ENTRY["pushes"](g)[0]["from"] if w else p)
                rows.writerow([name,j,sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log()),
                               *p,read("forwardVel"),read("faceAngle[1]"),read("vel[0]"),read("vel[2]"),
                               floors[read("floor")]," ".join(map(str,w)),d])
        assert turns[-1]==wall and floors[read("floor")]==end
        print(name,turns[-3:],w,d,read("pos"),read("forwardVel"))
        if name=="inside":
            assert w[0]==1038 and read("action")==E["DECEL"] and d>=-50
            continue
        assert read("action")==E["AIR"] and not w
        assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==q
        if name=="edge":
            assert d==-50.00048828125
        air = g.save_state()
        counts = Counter()
        for delay,x,y in product(range(11),grid,grid):
            g.load_state(air)
            for t in range(1,11):
                step((0x4000 if t==delay else 0,x,y))
                if floors.get(read("floor"))==1033:
                    counts[hex(read("action"))]+=1
        assert not counts,counts
    return out.getvalue()


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    rows = verify(args.movie,True)
    assert rows==verify(args.movie,False)
    path = HERE/"controller.csv"
    if args.write:
        path.write_text(rows,encoding="ascii")
    assert rows==path.read_text(encoding="ascii")
