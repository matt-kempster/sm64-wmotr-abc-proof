"""Backward geometry and controller travel bounds before 1008. See east1008.md.

Local finite calculation using the Wafel Python and the JP surface dump.
Assumptions for the final quarters follow before-1190/reverse.py. The
older turn screen uses even-1189/prior.py. Travel uses skip-1008/budget.py.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(ROOT/"exit-1186/prior1630.py"))
B, P = R["R"], R["P"]
ROAD = runpy.run_path(str(ROOT/"skip-1008/budget.py"))
S = 317.2113037109375
STRIP = (1622.33544921875, -5041.17431640625, -5040.7373046875)
BEFORE = (2050.531982421875, -4663.54296875, -4663.10888671875)
# Lower corners, speed costs relative to S, and mouth increment bounds.
COSTS = [((2050,-4664),3,49), ((1478,-4385),5,50), ((2223,-4064),8,55)]


def corridor(strip, yaw, sign, speed, count):
    """Walk backwards until the indicated number of quarters is covered."""
    x,z,Z = map(Q,strip)
    box = (x,x,z,Z)
    expected = {7: (50,(1187,1188),158), 8: (24,(1185,1186),36)} if strip == STRIP else {
        7: (50,(1044,1049),120)}
    floors = []
    for q in range(count):
        def prior(b):
            return list(R["probes"](b[:4],yaw,sign,q,speed,speed))

        # Exclude the last query with any contact after the turn. Before
        # each update the game queries 50 then 24, each quarter 24 then 50.
        hits = list(B["last_queries"](box))
        assert len(hits) == int(q in expected)
        for radius,walls,b in hits:
            r,w,gap = expected[q]
            assert (radius,walls) == (r,w)
            offset = 60 if r == 50 else 30
            lo,hi = b[4]-offset-Q(1,10), b[5]-offset+Q(1,10)
            if q == 7:
                assert r == 50 and not list(B["last_queries"](b[:4],(24,)))
            else:
                assert q == 8 and r == 24
                # Could be pre-movement instead. Rule out the preceding
                # upper push and check each possible floor under the input.
                assert not list(B["last_queries"](b[:4],(50,)))
                a,A,c,C = map(int,b[:4])
                for p in product(range(a,A+1),range(c,C+1)):
                    assert Q(B["floor"](p)[1]) < lo-70
            # An upper hit on the first quarter cannot turn Mario. Neither
            # can a lower-only hit on the final quarter.
            prev = prior(b)
            assert prev
            for i,h,old in prev:
                if q == 7:
                    assert not list(B["last_queries"](old))
                assert Q(h) > hi+gap
            print("q",q,walls,"needs Y",float(lo),float(hi),
                  "smallest previous floor",min(h for _,h,_ in prev))
        previous = prior(box)
        i, = {i for i,_,_ in previous}
        ys = [y for _,y,_ in previous]
        floors.append((i,min(ys),max(ys)))
        box = tuple((max if j%2 else min)(b[j] for _,_,b in previous) for j in range(4))
    print("q",count,tuple(map(float,box)),floors[-2:])
    return box,floors


def geometry():
    # After ruling out corrections, every remaining predecessor would
    # take the 1180 to 1621 drop as a grounded movement.
    _,floors = corridor(STRIP,-20470,1,S,9)
    assert [t[0] for t in floors[-2:]] == [1621,1180]
    drop = floors[-1][1]-floors[-2][2]
    assert drop == 106.52099609375
    print("Minimum 1180 to 1621 drop",drop)
    # Nearby 890 verified entries, one update before 1186. Reverse only
    # through the first movement after 1044, allowing an initial correction.
    (x,X,z,Z),_ = corridor(BEFORE,-11646,-1,S+3,8)
    assert 1478.736 < x <= X < 1478.753 and -4384.479 < z <= Z < -4384.028
    corners = list(product((1478.736,1478.753),(-4384.479,-4384.028)))
    # For this additional branch require a genuine 1044/1049 reflection,
    # no intervening initial correction, and the alternating corridor.
    assert P["W"][1044][0] == P["W"][1049][0]
    assert P["incoming"](1044,-11646) == -19922
    turns = P["reverse"](corners,S+5,1044,*P["dyaw"](-19922,1))
    assert set(turns) == {(3,i) for i in (890,1183,1185,1186)}
    assert all(a>2223 and b>-4064 for poly in turns.values() for a,b in poly)


def travel(movie):
    # If the mouth speed is strictly below S+k, at most k-cost movements
    # including the mouth crossing are available. Give them full speed.
    for pt,cost,k in COSTS:
        need = ROAD["length"](pt)
        moves = k-cost
        have = moves*Q(S+k)-Q(moves*(moves-1),2)
        assert need > have
        print("Endpoint lower corner",pt,"need",float(need),"mouth >=",S+k)
    e,entry,A = ROAD["E"],ROAD["ENTRY"],ROAD["A"]
    g = e["STAGE"]["enter_slide"](True)
    read = lambda k: g.read("gMarioState."+k)
    for _,pad in e["inputs"](e["pads"](movie)[:3584],True):
        e["advance"](g,True,pad)
    assert read("forwardVel") == e["PEAK"]
    cp = g.save_state()
    routes = {
        "even": runpy.run_path(str(ROOT/"even-1189/verify.py"))["PADS"],
        "west": runpy.run_path(str(ROOT/"skip-1008/verify.py"))["sequences"]()["west"],
        "high": entry["controls"](ROOT/"bypass-1192/inputs.csv",3585)["high"],
        "fork": ROAD["R"]["sequences"]()["fork"]}
    first = {"even":(3649,3637,3630), "west":(3653,3641,3632),
             "high":(3643,3640,3629), "fork":(3647,3645,3638)}
    for name,pads in routes.items():
        g.load_state(cp)
        rows = {}
        for n in range(3585,max(first[name])+1):
            b,a,c = pads[n-3585] if n-3585<len(pads) else (0,0,0)
            assert not b&A
            e["advance"](g,True,(b|A,a,c))
            x,_,z = read("pos")
            v = abs(read("forwardVel"))
            if n>=3614 and z<=4067:
                assert read("action")==e["DECEL"] and x<-465
                if not rows:
                    print(name,"mouth",n,v)
                    mouth = n,v
                assert v == mouth[1]-(n-mouth[0])
                rows[n] = ((x,z),v)
        for (pt,cost,_),cutoff in zip(COSTS,first[name]):
            for n,(pos,v) in rows.items():
                if n > cutoff:
                    break
                # Use the completed-checkpoint allowance with no reserved
                # tail. Convert the target magnitude, not the starting speed.
                x,z = pos
                need = ROAD["BEND"]["shortest"](pos,pt)
                if x < -2003:
                    need = max(need,-2003-x+float(ROAD["length"](pt,6)))
                have = ROAD["BEND"]["budget"](v,int(v-S-cost))
                assert (need>have) == (n==cutoff)
                if n>=cutoff-1:
                    print(name,pt,n,"margin",round(have-need,6))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    args = parser.parse_args()
    geometry()
    travel(args.movie)
