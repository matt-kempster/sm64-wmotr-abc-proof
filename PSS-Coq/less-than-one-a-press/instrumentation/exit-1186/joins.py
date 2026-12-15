"""Check the nine controller positions and the single assisted departure."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE/"band.py"))
S,E,N,ENTRY = (B[k] for k in ("S","E","N","ENTRY"))
# ID, base, modified stick sample, stick X,Y, C-up X,Y, departure sample.
CASES = [
    (9514, "east", 3603, -32,29, -31,-76, 3697),
    (16640, "short", 3603, -60,22, -33,-79, 3697),
    (17142, "short", 3603, 33,11, -33,-79, 3697),
    (18472, "exact44", 3602, -49,59, 27,98, 3744),
    (18541, "exact44", 3603, 124,90, -35,38, 3744),
    (19311, "exact44", 3603, 77,119, -101,125, 3744),
    (19882, "exact44", 3602, 45,6, -121,51, 3744),
    (20400, "exact44", 3602, 46,-28, -2,56, 3744),
    (20450, "exact44", 3603, 103,78, -83,69, 3744),
]
# One shared continuation for each of the two departure times.
STICKS = {
    3697: [
        (85,70), (68,86), (-22,108), (110,-5), (110,-1), (109,11),
        (107,24), (106,-28), (93,59), (96,54), (-1,110), (-54,96),
        (-46,100), (-77,79), (-76,79), (-90,64), (-101,45), (-100,46),
        (-105,34), (-105,32), (-103,40), (-105,34), (-76,80), (-70,85),
        (-73,83), (-73,83), (-69,86), (-73,83), (-76,80), (-75,80),
        (-80,75), (-82,73), (-87,67), (-85,70), (-97,53), (-92,60),
        (-83,72), (-83,72), (-102,42), (-49,-98), (-55,-95), (-51,-98),
        (-53,-96), (-51,-98), (-44,-101), (-83,-72), (-90,-64), (-89,-64),
        (-73,-83), (-77,-78), (-84,-72), (-85,-69), (-83,-72), (-81,-75),
        (-83,-72), (-84,-71), (-85,-70), (-86,-69),
    ],
    3744: [
        (-66,88), (-29,106), (-15,109), (100,47), (98,50), (92,61),
        (84,71), (107,24), (55,95), (60,92), (-52,97), (-92,60),
        (-87,67), (-105,34), (-102,42), (-104,37), (-106,31), (-100,46),
        (-105,34), (-105,32), (-102,40), (-105,34), (-76,80), (-70,85),
        (-73,83), (-72,83), (-69,86), (-73,83), (-76,80), (-75,80),
        (-80,75), (-82,73), (-87,67), (-85,70), (-96,53), (-92,60),
        (-83,72), (-83,72), (-102,42), (-49,-98), (-55,-95), (-51,-98),
        (-53,-96), (-51,-98), (-44,-101), (-83,-72), (-90,-63), (-89,-65),
        (-73,-83), (-77,-78), (-84,-72), (-86,-69), (-84,-72), (-81,-74),
        (-83,-72), (-84,-71), (-85,-70), (-86,-69),
    ],
}


def compare(path):
    hits = []
    with path.open() as f:
        for row in f:
            c = row.split()
            if (int(c[2])==1186 and int(c[16])==1621 and 2201.90<=float(c[11])<=2201.93
                    and B["LO"]<=round(2048*float(c[13]))<=B["HI"]):
                hits.append((int(c[0]),int(c[1])))
    assert sorted(hits)==[(c[0],c[-1]) for c in CASES]


def verify(movie,held):
    g,floors = S["start"](movie,held)
    point = g.save_state()
    finish = B["box_check"](g)
    read = lambda k:g.read("gMarioState."+k)
    walls = lambda:[h["surface"]+683 for h in ENTRY["pushes"](g)]
    paths = S["paths"]()
    for i,name,k,x,y,u,v,n in CASES:
        g.load_state(point)
        pads = paths[name].copy()
        pads[k-3585] = (pads[k-3585][0],x,y)
        assert pads[-2][0]==8 and 3585+len(pads)-2==3626
        pads[-2] = (8,u,v)
        for j in range(3585,n+1):
            if j==n:
                before = read("faceAngle[1]")
            S["tick"](g,pads[j-3585] if j-3585<len(pads) else N,held)
            if j==n-3 and i==9514:
                assert walls()[-1]==1045 and read("faceAngle[1]")==-18371
        speed,yaw = read("forwardVel"),read("faceAngle[1]")
        x,y,z = read("pos")
        print(i,held,n,x,y,z,before,speed,yaw)
        assert 2201.90<=x<=2201.93 and B["LO"]<=2048*z<=B["HI"]
        assert floors[read("floor")]==1621 and read("action")==E["DECEL"]
        assert walls()[-1]==1186 and 0<speed<=289.56866455078125 and -16384<yaw<0
        if i==9514:
            assert (speed,yaw)==(289.56866455078125,-13745)
        save = g.save_state()
        for mask in range(4):
            g.load_state(save)
            if mask&1:
                g.write("gMarioState.forwardVel",B["SPEED"])
            if mask&2:
                g.write("gMarioState.faceAngle[1]",B["YAW"])
            for j in range(1,11):
                S["tick"](g,N,held)
                if mask==3 and j in (3,6,10):
                    if i==9514:
                        print(n+j,read("pos"),read("forwardVel"),read("faceAngle[1]"),walls())
                    assert walls()[-1]=={3:1041,6:1189,10:1034}[j]
                assert ENTRY["pair"](g)==(mask==3 and j==10)
        events = finish(floors,STICKS[n],held)
        print(i,n+183,events)
        assert events==(("land","break","child","pickup") if held else ("land",))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    parser.add_argument("--positions",type=Path)
    args = parser.parse_args()
    if args.positions:
        compare(args.positions)
    for held in (True,False):
        verify(args.movie,held)
