"""ClimbRoad.v and ClimbPeak.v calculator. Inputs are static triangle vertices.
Net movement includes any corrections. No inference of controller access.
"""
import argparse
import csv
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from glance_interval import advance, from_783

RAILS = [981,982,983,984,1131,1133,1132,1125]
AXES = [(0,175),(30,110),(-25,140),(0,255),(-85,125)]
HERE = Path(__file__).resolve().parent


def mesh(path):
    faces = {}
    for line in path.read_text().splitlines():
        words = line.split()
        if float(words[2]) > 0:
            faces[int(words[0])] = list(zip(*[iter(map(int,words[5:]))]*3))
    return faces


def plane(points,a,b):
    return [a*x+b*z+1000*y for x,y,z in points]


def screen(faces):
    road = {i:p for i,p in faces.items() if i not in RAILS
            and min(y for x,y,z in p)<=-3815 and max(y for x,y,z in p)>-8191}
    print(len(road),"clipped departure faces")
    for i,p in faces.items():
        if min(y for x,y,z in p)>-3815 or max(y for x,y,z in p)<=-8191:
            continue
        assert min(plane(p,0,140))>=-4309060
        if i in road and max(y for x,y,z in p)>-3938:
            assert any(max(k*(y+3815)+100*(z+3275) for x,y,z in p)<=0
                       for k in (700,643,600,400))
    # Movement n starts after n-1 completed movements. Grant the
    # highest Y in the movement, plus the full snap and two units.
    count = Counter()
    for target in RAILS:
        u = faces[target]
        assert min(y for x,y,z in u)>=-3931
        # From movement 12 onward the flight is already 220 below launch.
        assert -3815+80-220 < min(y for x,y,z in u)
        for src,t in road.items():
            for n in range(1,12):
                span = 32*n + 2
                rise = 80 - 2*(n-1)*(n-2)
                if any(max(p[axis] for p in a)+span < min(p[axis] for p in b)
                       for axis in (0,2) for a,b in ((t,u),(u,t))):
                    count["separate in X or Z"] += 1
                    continue
                if max(y for x,y,z in t)+rise < min(y for x,y,z in u):
                    count["separate in Y"] += 1
                    continue
                # Axis cuboids still overlap. Use the correlation between
                # road height and horizontal position on the two faces.
                margin,a,b=max((min(plane(u,a,b))-max(plane(t,a,b))-
                                (1000*rise+span*(abs(a)+abs(b))),a,b) for a,b in AXES)
                assert margin>0,(target,src,n)
                count["separate along slope"] += 1
                yield (src,target,n,span,rise,a,b,margin)
    assert sum(count.values())==len(road)*len(RAILS)*11
    print(count)


def bend(faces):
    assert [max(plane(faces[i],-k,4*k))+k*4642 for i,k in
            [(1409,0),(1412,37),(1420,42)]]==[-3941000,-3939187,-3939992]
    assert max(y for x,y,z in faces[1408])==-3890
    state=from_783()
    for end,floor in [(2924,571),(1918,450),(922,383)]:
        state=advance(*state)
        assert state[0]<=F(end,1000) and state[1]>=F(floor,1000)
    assert advance(*state)[0]<0
    # Check that the measured path enters the specified cell and
    # stays inside the two projected movement budgets.
    with (HERE/'glance1067.csv').open() as f:
        r={int(p["sample"]):p for p in csv.DictReader(f)}
    def progress(i):
        return F(r[i]['x'])-4*F(r[i]['z'])
    assert -5874<=F(r[6699]['x'])<=-5872 and -2612<=F(r[6699]['z'])<=-2610
    for first,last in [(6699,6701),(6701,6704)]:
        ds=[progress(i)-progress(i-1) for i in range(first+1,last+1)]
        print('Measured',first,last,[round(float(d),5) for d in ds])
        assert all(0<d<=F(1652-357*j,100) for j,d in enumerate(ds,1))
    assert progress(6704)+5<=4642


def ledges():
    # Height at each query, without granting the ordinary 78-unit snap.
    # In freefall the feet must still be strictly ABOVE the low road.
    # Use fractions so the quarter at exactly road height is excluded.
    with (HERE/'glance1067.csv').open() as f:
        east={int(p["sample"]):p for p in csv.DictReader(f)}
    with (HERE/'west_crest.csv').open() as f:
        west={int(p["sample"]):p for p in csv.DictReader(f)}
    def times(top,road):
        groups=[]
        # Half a unit of total positive vertical error.
        for n in range(1,13):
            for q in range(1,5):
                if top+F(1,2)-2*(n-1)*(n-2)-q*(n-1)>road:
                    groups.append((n,q))
        assert top+F(1,2)-220<road
        return groups
    for trail,n in [(east,6698),(west,6733)]:
        road=F(trail[n]["y"])
        assert all(F(p["y"])<=road for i,p in trail.items() if 4457<=i<=n)
        t=times(max(F(p["y"]) for i,p in trail.items() if i>=4457),road)
        print("Quarters still above the road from the recorded peak with +0.5 error",n,t)
        assert t==[(1,j) for j in range(1,5)]+([(2,1)] if n==6698 else [])
    assert times(F(-3939062,1000),F(east[6698]["y"]))==(
        [(1,j) for j in range(1,5)]+[(2,j) for j in range(1,4)])
    # Even granting ordinary freefall from the actual 6704 state,
    # bound the return in +Z to the particular ledge cell on 783.
    # With yaw fixed, allow .76 on forward Z and .66 on side Z.
    import math
    peak=east[6704]
    angle=(int(peak["yaw"])//16)*math.pi/2048
    assert abs(math.sin(angle))<.66 and abs(math.cos(angle))<.76
    assert abs(F(peak["speed"]))<F("1.46")
    # Approach by .35, add up to 1.5. Round up each magnitude.
    full=F(".76")*F("2.62")+F(".66")*10
    part=F(".76")*F("3.78")+F(".66")*10
    gap=-2608-F(peak["z"])
    bound=full+part/4+1
    assert bound<gap
    print("East 6704 ordinary air toward the 6698 cell, Z bound",float(bound),"gap",float(gap))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",type=Path)
    parser.add_argument("--record",action="store_true")
    args=parser.parse_args()
    faces=mesh(args.path)
    bend(faces)
    ledges()
    rows=[("source","rail","update","axisSpan","maxRise","xWeight","zWeight","marginThousandths")]
    rows.extend(screen(faces))
    path=HERE/'climb_boxes.csv'
    if args.record:
        with path.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(rows)
    with path.open(newline='') as f:
        assert list(csv.reader(f))==[list(map(str,r)) for r in rows]
