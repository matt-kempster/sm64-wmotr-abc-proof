"""Compare four unmodified controller arrivals with their JP assisted finishes.

The same controller prefixes as air-1044/starts.py put Mario on 1508 or 1516.
Only forwardVel and faceAngle[1] may be supplied at that point. Verify
the single-variable controls and the box's specific child object.
"""
import argparse
import csv
from io import StringIO
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE.parent/"air-1044/starts.py"))
E, ENTRY, N = S["E"], S["ENTRY"], S["N"]
# Prefix name, sample and stick, C-up stick, final controller sample,
# natural speed and yaw, replacement speed and yaw, pair sample, landing delay.
CASES = {
    30480: ("positive",3621,(-119,111),(-14,-41),3695,-293.6604919433594,-11479,
            -314.7265930175781,-7505,3700,2),
    22450: ("near44",3626,(-23,-75),(-23,-75),3700,-283.6192626953125,-17962,
            -316.3664855957031,-7538,3707,2),
    9284: ("tight",3603,(-55,48),(99,80),3716,-271.453369140625,28208,
           -313.9797668457031,-7601,3721,2),
    10860: ("east",3603,(80,-14),(-31,-76),3689,-297.66046142578125,-18701,
            -363.94195556640625,-8146,3693,1),
}


def pads_for(i):
    name,n,stick,cam,*_ = CASES[i]
    pads = S["paths"]()[name].copy()
    pads[n-3585] = (pads[n-3585][0],*stick)
    assert pads[-2][0]==8
    pads[-2] = (8,*cam)
    return pads


def verify(movie,held,rows):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    read = lambda k:g.read("gMarioState."+k)
    pool = [f"gObjectPool[{i}]" for i in range(240)]
    box, = [p for p in pool if g.read(p+".behavior")==g.address("bhvExclamationBox")
            and g.read(p+".oPosX")==-6385 and g.read(p+".oPosZ")==5770]
    star = g.address("bhvSpawnedStar")
    def tick(p=N):
        S["tick"](g,p,held)

    def record(label,n):
        walls = [w["surface"]+683 for w in ENTRY["pushes"](g)]
        rows.writerow([i,int(held),label,n,*read("pos"),read("forwardVel"),read("faceAngle[1]"),
                       floors.get(read("floor"),-1),hex(read("action"))," ".join(map(str,walls))])
        return walls

    with (HERE/"sticks.csv").open() as f:
        sticks = list(csv.DictReader(f))
    for i,(_,_,_,_,end,s,yaw,new_s,new_yaw,pair,delay) in CASES.items():
        g.load_state(base)
        pads = pads_for(i)
        for n in range(3585,end+1):
            tick(pads[n-3585] if n-3585<len(pads) else N)
            if n>=end-5 or n==3584+len(pads):
                record("prefix",n)
        assert read("forwardVel")==s and read("faceAngle[1]")==yaw
        assert read("action")==E["DECEL"] and floors[read("floor")]==(1516 if i==22450 else 1508)
        if i==22450:
            assert ENTRY["pushes"](g)[-1]["surface"]+683==1041
        point = g.save_state()
        for variant in ("unchanged","speed","yaw","both"):
            g.load_state(point)
            if variant in ("speed","both"):
                g.write("gMarioState.forwardVel",new_s)
            if variant in ("yaw","both"):
                g.write("gMarioState.faceAngle[1]",new_yaw)
            for n in range(end+1,pair+1):
                tick()
                w = record(variant,n)
                if variant=="both" and n==end+(3 if i==22450 else 1):
                    assert 1190 in w and w[-1]==(1190 if i==10860 else 1189)
                assert ENTRY["pair"](g)==(variant=="both" and n==pair)
        assert w==[903,1034] and read("action")==E["AIR"]
        assert sum(e["type"]=="FLT_BEGIN_MOVEMENT_STEP" for e in g.frame_log())==(3 if i==10860 else 1)
        seq = [(0,int(r["x"]),int(r["y"])) for r in sticks if int(r["id"])==i]
        assert len(seq)==58
        child,events = None,{}
        for j in range(1,174):
            tick(seq[j-1] if j<=58 else (0x2000,0,0) if j==59 else N)
            if j in (1,2,3,38,58,59,61,70,173):
                record("finish",pair+j)
            if j==delay:
                assert read("action")==E["LAND"] and floors[read("floor")]==1033
            if j==delay+1:
                assert read("action")==0x300088e
            if g.read(box+".oAction")==3:
                events.setdefault("break",j)
            if "break" in events and child is None:
                kids = [g.address(p) for p in pool if g.read(p+".behavior")==star
                        and g.read(p+".parentObj")==g.address(box)]
                if kids:
                    child, = kids
                    events["spawn"] = j
            if child is not None and read("usedObj")==child and read("action")==0x1904:
                events.setdefault("pickup",j)
        print(i,"held",held,"after pair",events)
        assert events==({"break":61,"spawn":70,"pickup":173} if held else {})


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    out = StringIO()
    rows = csv.writer(out,lineterminator="\n")
    rows.writerow("id,held,variant,sample,x,y,z,speed,yaw,floor,action,walls".split(","))
    for held in (True,False):
        verify(args.movie,held,rows)
    path = HERE/"arrivals.csv"
    if args.write:
        path.write_text(out.getvalue(),encoding="ascii")
    assert path.read_text(encoding="ascii")==out.getvalue()
