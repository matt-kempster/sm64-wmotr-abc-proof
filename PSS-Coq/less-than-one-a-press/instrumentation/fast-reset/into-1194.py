"""Controller-only starts and JP replays for 1194 → 1038 → 1189."""
import argparse
from bisect import bisect
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
R = runpy.run_path(str(HERE/"second-turn.py"))
S, FAST, WALK, wrap, E = (R[k] for k in ("S", "FAST", "WALK", "wrap", "E"))
N = S["N"]
MOVE = (0, 0, -120)


def generate(movie, out):
    g, floors = S["start"](movie, True)
    sticks = R["R"]["sticks"](g)
    angles = sorted(sticks)

    def read(k):
        return g.read("gMarioState."+k)
    def aim(a, b=0):
        diff = wrap(a - read("area.camera.yaw"))
        i = bisect(angles, diff)
        raw = min(angles[i-1], angles[i%len(angles)], key=lambda v: abs(wrap(v-diff)))
        return b, *sticks[raw]

    seen = set()
    attempted = 0
    for pad in FAST[:38]:
        S["tick"](g, pad, True)
    base = g.save_state()
    with out.open("w") as f:
        for target, walks, aims in (
            ("east", range(-6500, -1499, 50), range(-3400, -2199, 12)),
            ("wide", range(-10000, -3999, 60), range(-7780, -6979, 10)),
        ):
            for prefix in (40, 38):
                g.load_state(base)
                for pad in FAST[38:prefix]:
                    S["tick"](g,pad,True)
                root = g.save_state()
                for heading in walks:
                    g.load_state(root)
                    path = []
                    for t in range(3585+prefix,3632):
                        if read("action")!=WALK or read("pos[2]")<4067:
                            break
                        if t>=3625:
                            step = g.save_state()
                            tried = set()
                            for a in aims:
                                g.load_state(step)
                                pad = aim(a,8)
                                yaw = read("faceAngle[1]")
                                limit = max(-2048,min(2048,wrap(a-yaw)))
                                if abs(limit)==2048 and limit in tried:
                                    continue
                                tried.add(limit)
                                attempted += 1
                                S["tick"](g,pad,True)
                                if read("action")!=WALK:
                                    continue
                                S["tick"](g,MOVE,True)
                                if read("action")!=E["DECEL"] or read("forwardVel") >= -330:
                                    continue
                                key = (*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])
                                if key in seen or key[2]>4067 or key[4]>=0 or key[1]<-4600:
                                    continue
                                seen.add(key)
                                print(len(seen),target,prefix,heading,t,*pad[1:],t+1,*key,
                                      *[v for p in path for v in p[1:]],file=f)
                            g.load_state(step)
                        pad = aim(heading)
                        path.append(pad)
                        S["tick"](g,pad,True)
                print(target,prefix,attempted,len(seen),flush=True)
                f.flush()



def delay(movie, out):
    g, floors = S["start"](movie, True)
    sticks = R["R"]["sticks"](g)
    angles = sorted(sticks)

    def read(k):
        return g.read("gMarioState."+k)
    def aim(a, b=0):
        diff = wrap(a - read("area.camera.yaw"))
        i = bisect(angles, diff)
        raw = min(angles[i-1], angles[i%len(angles)], key=lambda v: abs(wrap(v-diff)))
        return b, *sticks[raw]

    seen = set()
    attempted = 0
    for pad in FAST[:18]:
        S["tick"](g, pad, True)
    base = g.save_state()
    with out.open("w") as f:
        for x,y in ((-110,-87),(-80,84),(-110,12),(-112,-128),(-96,80),(0,-70),(-28,-117)):
            g.load_state(base)
            S["tick"](g,(0,x,y),True)
            for pad in FAST[19:38]:
                S["tick"](g,pad,True)
            if read("action")!=WALK:
                continue
            root = g.save_state()
            for heading in range(-4300,-649,25):
                g.load_state(root)
                path = []
                for t in range(3623,3644):
                    if read("action")!=WALK or read("pos[2]")<4067:
                        break
                    if t>=3627 and read("pos[0]") > -7160:
                        step = g.save_state()
                        for a in range(-2760,-2520,12):
                            g.load_state(step)
                            pad = aim(a,8)
                            attempted += 1
                            S["tick"](g,pad,True)
                            if read("action")!=WALK:
                                continue
                            S["tick"](g,MOVE,True)
                            if read("action")!=E["DECEL"] or read("forwardVel") >= -330:
                                continue
                            key = (*read("pos"),read("forwardVel"),read("faceAngle[1]"),floors[read("floor")])
                            if key in seen or key[2]>4067 or key[4]>=0 or key[1]<-4600:
                                continue
                            seen.add(key)
                            print(len(seen),"delay",x,y,t,*pad[1:],t+1,*key,
                                  *[v for p in path for v in p[1:]],file=f)
                        g.load_state(step)
                    pad = aim(heading)
                    path.append(pad)
                    S["tick"](g,pad,True)
            print("delayed",x,y,attempted,len(seen),flush=True)
            f.flush()


def exact(movie, out):
    g, floors = S["start"](movie, True)
    sticks = R["R"]["sticks"](g)
    r = lambda k:g.read("gMarioState."+k)
    pads = FAST[:38].copy()
    pads[18] = (0,-110,-87)
    path = [(-47,-121),(-37,-127),(-31,-124),(-26,-126),(-21,-128),(-15,-119),
            (-10,-118),(-7,-128),(8,-45),(9,-38),(9,-28),(11,-34),(19,-65),
            (17,-48),(13,-29),(14,-29)]
    for pad in pads:
        S["tick"](g,pad,True)
    seen = set()
    with out.open("w") as f:
        for j, (x,y) in enumerate(path):
            base = g.save_state()
            for a in range(max(-128,x-12),min(128,x+13)):
                for b in (y, y+4, y+8):
                    g.load_state(base)
                    seq = path.copy()
                    seq[j] = (a,b)
                    for q in seq[j:]:
                        S["tick"](g,(0,*q),True)
                    goal = wrap(-2658-r("area.camera.yaw"))
                    if goal not in sticks:
                        continue
                    up = sticks[goal]
                    S["tick"](g,(8,*up),True)
                    S["tick"](g,MOVE,True)
                    if r("action")!=E["DECEL"] or r("faceAngle[1]")!=-2658 or r("pos[2]")>4067:
                        continue
                    key = (*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
                    if key in seen:
                        continue
                    seen.add(key)
                    print(len(seen),"exact",-110,-87,3639,*up,3640,*key,*[v for q in seq for v in q],file=f)
            g.load_state(base)
            S["tick"](g,(0,x,y),True)
    print("exact",len(seen))


def from_air(name, k, xy, up):
    pads = S["paths"]()[name].copy()
    pads[k-3585] = (pads[k-3585][0], *xy)
    pads[-2] = (8, *up)
    return pads


def walk(prefix, *sticks):
    return FAST[:prefix] + [(0, *xy) for xy in sticks[:-1]] + [(8,*sticks[-1]), MOVE]


def delay_pads(xy,*sticks):
    pads = walk(38,*sticks)
    pads[18] = (0,*xy)
    return pads


CASES = [
    # Label, controls from 3585, sample, checkpoint X/Z/speed/yaw, final turns.
    ("22940", from_air("fast44",3625,(10,101),(-49,-105)), 3694,
        (1933.393921,-5744.467285,294.883850,-6514), (1128,1209,1054,1194,1038,1189)),
    ("21031", from_air("near44",3603,(-80,84),(-56,-118)), 3696,
        (1886.586304,-5823.761230,285.427155,-6533), (1129,1209,1054,1194,1038,1189)),
    ("20492", from_air("exact44",3603,(-110,-87),(-56,-120)), 3696,
        (1864.434570,-5861.286133,283.763397,-6573), (1129,1209,1054,1194,1038,1189)),
    ("25232", from_air("quick",3606,(-94,-49),(21,-85)), 3666,
        (655.090149,-6715.437500,-317.086304,-24158), (1135,1008,1199,1194)),
    ("delay-6153", delay_pads((-28,-117),
        (-50,-127),(-35,-117),(-32,-128),(-26,-127),(-20,-125),(-14,-118),
        (-9,-128),(8,-93),(8,-35),(10,-41),(11,-37),(12,-35),
        (8,-14),(17,-43),(8,-18)), 3700,
        (1916.942749,-5772.336426,287.783783,-6883), (1140,1000,1194,1038,1189)),
    ("delay-6242", delay_pads((-28,-117),
        (-47,-123),(-31,-105),(-30,-121),(-26,-127),(-21,-127),(-16,-125),
        (-11,-123),(-7,-128),(8,-65),(8,-33),(10,-41),(8,-19),
        (13,-42),(10,-23),(29,-90),(22,-57),(29,-71),(22,-85)), 3703,
        (1889.397949,-5818.998047,284.4837646,-6888), (1140,1000,1194,1038,1189)),
    ("delay-782", delay_pads((-110,-87),
        (-47,-121),(-37,-127),(-31,-124),(-26,-126),(-21,-128),(-15,-119),
        (-10,-118),(-7,-128),(8,-45),(9,-38),(9,-28),(11,-34),
        (19,-65),(17,-48),(13,-29),(14,-29),(15,-47)), 3702,
        (1852.420044,-5881.63916,285.2180786,-7048), (1140,1000,1194,1038,1189)),
    ("exact-1", delay_pads((-110,-87),
        (-47,-121),(-37,-127),(-31,-124),(-26,-126),(-21,-128),(-15,-119),
        (-10,-118),(-7,-128),(8,-45),(9,-38),(9,-28),(11,-34),
        (19,-65),(15,-40),(13,-29),(14,-29),(12,-35)), 3702,
        (1875.298096,-5842.883301,285.2180786,-6962), (1140,1000,1194,1038,1189)),
    ("exact-2", delay_pads((-110,-87),
        (-47,-121),(-37,-127),(-31,-124),(-26,-126),(-21,-128),(-15,-119),
        (-10,-118),(-7,-128),(8,-45),(9,-38),(9,-28),(11,-34),
        (19,-65),(16,-44),(13,-29),(14,-29),(12,-35)), 3702,
        (1875.341064,-5842.811035,285.2180786,-6962), (1140,1000,1194,1038,1189)),
    ("east-3191", walk(38,
        (-92,-114),(-81,-122),(-57,-105),(-54,-127),(-23,-124)), 3669,
        (-1508.951294,-4324.204102,-319.783844,-7180), (1140,1000)),
    ("east-2800", walk(38,
        (-110,-128),(-88,-124),(-73,-126),(-58,-125),(-20,-123)), 3680,
        (565.3626099,-6726.609863,308.783844,4336), (1140,1000,1194)),
    ("wide-5308", walk(40,
        (-122,-97),(-81,-125)), 3694,
        (1937.534302,-5737.453613,294.8838501,-6503), (1128,1209,1054,1194,1038,1189)),
]


def replay(movie, held):
    g,floors = S["start"](movie,held)
    base = g.save_state()
    r = lambda k: g.read("gMarioState."+k)
    for label,pads,sample,check,tail in CASES:
        g.load_state(base)
        for pad in pads:
            S["tick"](g,pad,held)
        assert r("action")==E["DECEL"]
        print(label,held,"mouth",3584+len(pads),r("pos"),r("forwardVel"),r("faceAngle[1]"))
        turns = []
        for n in range(3585+len(pads),3751):
            old = r("forwardVel")
            S["tick"](g,N,held)
            walls = [e["surface"]+683 for e in S["ENTRY"]["pushes"](g)]
            assert not any(u==903 and v in (1034,1038) for u,v in zip(walls,walls[1:]))
            pos = r("pos")
            speed = r("forwardVel")
            yaw = r("faceAngle[1]")
            if speed*old<0 and walls:
                turns.append(walls[-1])
                if n>=3650:
                    print(label,n,walls,*pos,speed,yaw,floors.get(r("floor")))
            if label.startswith("exact-") and n in (3678,3694,3698,3702):
                w,a = {3678:(1000,-6858),3694:(1194,4264),
                       3698:(1038,-14688),3702:(1189,-6962)}[n]
                assert yaw==a and speed*old<0 and walls[-1]==w
            if label.startswith("exact-") and n==3693:
                assert yaw==-6858 and abs(speed+294.218079)<.001
            if n==sample:
                assert 1204 not in turns
                assert tuple(turns[-len(tail):])==tail
                actual = pos[0],pos[2],speed,yaw
                print(label,held,sample,actual,turns)
                assert all(abs(a-b)<.001 for a,b in zip(actual,check))
            if r("action")!=E["DECEL"]:
                break
        assert n>=sample
        print(label,held,"end",n,hex(r("action")),flush=True)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--generate", type=Path)
    ap.add_argument("--delay", type=Path)
    ap.add_argument("--exact", type=Path)
    args = ap.parse_args()
    if args.exact:
        exact(args.movie, args.exact)
    elif args.delay:
        delay(args.movie, args.delay)
    elif args.generate:
        generate(args.movie, args.generate)
    else:
        for held in (True,False):
            replay(args.movie,held)
