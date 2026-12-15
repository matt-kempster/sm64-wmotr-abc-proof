"""JP replays of controller positions and assisted joins at six successive walls."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE / "band.py"))
S, E, N, ENTRY = (B[k] for k in ("S", "E", "N", "ENTRY"))
# Wall, Z center, sign, yaw, steering column, count screened, count joining.
CHAIN = [
    (1186, -4782.85,   1, -20519,     0,   1,   1),
    (1044, -4364.365, -1, -11597,  6764, 201, 100),
    (1183, -4029.57,   1, -19971, 17827,   4,   3),
    (1048, -3701.9,   -1, -12797, 25131, 198,  47),
    (890,  -3380.03,   1, -19849, 21708,  17,   5),
    (1050, -3057.82,  -1, -12919, 16633,  10,   4),
]
# The first entry is a separate refinement of fast44. The rest are
# the fastest joining examples at each earlier wall in the sample.
EXAMPLES = [
    (0,     "fast44", 3603,  71, -32,  -54,-120, 3697),
    (6764, "via1135", 3603, -61,  74,  -25,  31, 3690),
    (17827,  "short", 3626, -48,-121,  -48,-121, 3715),
    (25131,  "quick", 3607,  -7, -71,   -7, -71, 3683),
    (21708, "near44", 3603, -51,   8, -114, 108, 3758),
    (16633,  "short", 3603,  49, -88,  -33, -79, 3742),
]


def candidates(starts, positions):
    groups = [[EXAMPLES[0]]] + [[] for _ in CHAIN[1:]]
    rows = starts.read_text().splitlines()
    assert len(rows)==40854
    with positions.open() as src:
        for line in src:
            c = line.split()
            for d,(wall,z,*_) in enumerate(CHAIN):
                if not d or int(c[2])!=wall or abs(float(c[13])-z)>=0.40:
                    continue
                i,n = map(int,c[:2])
                col = rows[i-1].split()
                assert int(col[0])==i
                groups[d].append((i,col[1],*map(int,col[2:7]),n))
    return groups


def verify(movie, groups, held):
    g,floors = S["start"](movie,held)
    checkpoint = g.save_state()
    finish = B["box_check"](g)
    paths = S["paths"]()
    with (HERE/"steering.csv").open() as f:
        steering = list(csv.DictReader(f))
    def read(k):
        return g.read("gMarioState."+k)
    def walls():
        return [p["surface"]+683 for p in ENTRY["pushes"](g)]
    def tick(p=N):
        S["tick"](g,p,held)
    for d,(wall,z,sign,yaw,key,total,required) in enumerate(CHAIN):
        assert len(groups[d]) in (1,total)
        turns = [r[0] for r in CHAIN[:d][::-1]]+[1041,1189]
        speed = sign*(B["SPEED"]+3*d)
        hits = []
        for row in groups[d]:
            i,name,k,x,y,u,v,n = row
            g.load_state(checkpoint)
            pads = paths[name].copy()
            if i==0:
                pads[17] = (0,60,-60)
                pads[19] = (1,*pads[19][1:])
            pads[k-3585] = (pads[k-3585][0],x,y)
            assert pads[-2][0]==8
            pads[-2] = (8,u,v)
            for t in range(3585,n+1):
                tick(pads[t-3585] if t-3585<len(pads) else N)
                if i==0 and t==3627:
                    assert read("forwardVel")==-360.1122741699219
                if i==0 and t==3694:
                    assert walls()[-1]==1045 and read("faceAngle[1]")==-18351
                if i==25131 and t==3637:
                    assert walls()[-1]==1135 and read("pos[0]")<=-5807
                    assert read("forwardVel")==353.7839660644531
                if i==25131 and t in (3614,3662,3671):
                    print(i,t,read("pos"),read("forwardVel"))
            assert walls()[-1]==wall and abs(read("pos[2]")-z)<0.401
            s,a = read("forwardVel"),read("faceAngle[1]")
            assert read("action")==E["DECEL"] and abs(s)<abs(speed) and a!=yaw
            if i==0:
                assert (s,a)==(290.1122741699219,-13765)
            point = g.save_state()
            if i==key:
                assert row==EXAMPLES[d]
                print(held,i,n,wall,read("pos"),s,a,"to",speed,yaw,flush=True)
            for mask in (0,1,2,3):
                g.load_state(point)
                if mask&1:
                    g.write("gMarioState.forwardVel",speed)
                if mask&2:
                    g.write("gMarioState.faceAngle[1]",yaw)
                matched = True
                for j in range(1,3*d+11):
                    tick()
                    if mask!=3:
                        if i==0 and j==3 and mask==0:
                            assert walls()[-1]==1044
                        assert not ENTRY["pair"](g)
                        continue
                    if i==0 and j in (3,6,10):
                        print(n+j,read("pos"),read("forwardVel"),read("faceAngle[1]"),walls())
                    if j%3==0 and j<=len(turns)*3:
                        if not walls() or walls()[-1]!=turns[j//3-1]:
                            matched = False
                            break
                        if j==3*d:
                            assert read("forwardVel")==B["SPEED"] and read("faceAngle[1]")==B["YAW"]
                            if i==key:
                                print("1186",n+j,read("pos"))
                if mask==3:
                    matched = matched and ENTRY["pair"](g) and read("action")==E["AIR"]
            if not matched:
                assert i!=key
                continue
            # Seven 1048 cases have a different camera history.
            col = key
            if wall==1048:
                if i in (7851,35005,36016,38308):
                    col = 7851
                elif i in (25625,26125):
                    col = 25625
                elif i==36267:
                    col = 36267
            sticks = [(int(r[f"{col}_x"]),int(r[f"{col}_y"])) for r in steering]
            events = finish(floors,sticks,held)
            if i==key:
                print("finish",n+183+3*d,events)
            assert events==(("land","break","child","pickup") if held else ("land",)), (i,events)
            if i==0:
                # Also test the decimal as typed, rounded to binary32.
                g.load_state(point)
                g.write("gMarioState.forwardVel",319.696)
                g.write("gMarioState.faceAngle[1]",yaw)
                assert read("forwardVel")==319.696014404296875
                for j in range(1,11):
                    tick()
                    if j in (3,6):
                        assert walls()[-1]==turns[j//3-1]
                assert finish(floors,sticks,held)==events
            hits.append((abs(s),i,a))
        assert len(hits)==(required if len(groups[d])>1 else 1)
        assert max(v for v,i,a in hits)==next(v for v,i,a in hits if i==key)
        print(wall,len(groups[d]),len(hits),Counter(a for v,i,a in hits),flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--scan",nargs=2,type=Path,metavar=("STARTS","POSITIONS"))
    args = parser.parse_args()
    examples = [[e] for e in EXAMPLES]
    verify(args.movie,candidates(*args.scan) if args.scan else examples,True)
    verify(args.movie,examples,False)
