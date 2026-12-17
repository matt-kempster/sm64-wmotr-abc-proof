"""JP controller approaches to rail 1181. No in-level motion changes."""
import argparse
from collections import Counter
from itertools import product
from math import hypot
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE.parent/"bypass-1192/angled-downhill.py"))
S = A["S"]
N, MOVE = S["N"], A["MOVE"]
B, Z = 0x4000, 0x2000
DECK = {888,889,1180,1181,1043}


def generate(movie,out):
    g,floors = S["start"](movie,True)
    r = lambda k:g.read("gMarioState."+k)
    base = g.save_state()
    rng = Random(11811044)
    seen = set()
    tests = 0
    with out.open("w") as f:
        for name,cam,poll,x,y,u,v in (
            ("east",0,3602,-117,75,-31,-76),
            ("outer",0,3624,-74,115,-46,-114),
            ("short",0,3603,79,-98,-33,-79),
            ("fast44",0,3621,-74,-112,-36,-77),
            ("short",1,3603,48,35,-24,-42),
        ):
            pads = A["prefix"](name,cam,3626)
            g.load_state(base)
            j=poll-3585
            for p in pads[:j]:
                S["tick"](g,p,True)
            root = g.save_state()
            def adjust(k,d):
                return max(-128,min(127,k+rng.randint(-d,d)))
            for i in range(240):
                g.load_state(root)
                d=(8,30,90)[i%3]
                xy=adjust(x,d),adjust(y,d)
                for p in [(0,*xy)]+pads[j+1:]:
                    S["tick"](g,p,True)
                pre = g.save_state()
                for dx,dy in [(0,i) for i in range(-6,7)]+[(-1,0),(1,0)]:
                    g.load_state(pre)
                    S["tick"](g,(8,u+dx,v+dy),True)
                    S["tick"](g,MOVE,True)
                    tests+=1
                    if r("action")!=S["E"]["DECEL"] or r("forwardVel")>-330:
                        continue
                    key=(*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
                    if key not in seen:
                        seen.add(key)
                        print(len(seen),name+str(cam),poll,*xy,u+dx,v+dy,3627,*key,file=f)
            print(name,cam,tests,len(seen),flush=True)
            f.flush()

# Label, path name, changed poll, stick, C-up stick, camera override,
# checkpoint, X/Z, speed, yaw. None keeps the original template's last poll.
CASES = (
    ("ground", "outer",3624,(-74,115),(-46,-114),None,3767,1699.273315,-4294.675293,-219.169251,-14318),
    ("positive","short",3603,(48,35),(-23,-78),0,3722,1693.562988,-4296.701172,263.360779,-15667),
    ("west","east",3602,(-128,-13),(-31,-77),0,3735,1721.955811,-4283.727051,250.444824,-17115),
    ("rail","east",3602,(-111,26),(-31,-76),None,3721,2223.824951,-4079.922363,264.077789,-15993),
    ("westRail","short",3603,(39,-18),(-33,-82),0,3727,2223.597412,-4087.213867,259.113586,-16531),
    ("back","fast44",3621,(-70,-110),(-36,-77),0,3714,1464.505493,-4632.756348,-274.883850,-15939),
    ("early","via1136",3602,(-16,-126),(62,-78),None,3689,1469.229126,-4550.274902,301.265442,12742),
    ("fast","quick",3607,(12,-47),(12,-47),None,3680,1996.779175,-4367.884766,-310.783966,24912),
    ("drop","short",3603,(108,-78),(-33,-78),0,3754,2317.925049,-2760.414307,-232.654541,-17235),
    ("uphill","short",3603,(23,-50),(-24,-42),1,3711,2324.638184,-2760.479248,275.733002,24453),
    ("fastDrop","tight",3602,(-82,-40),(109,98),None,3688,2303.405029,-2731.802979,301.823273,7978),
)


def replay(movie,held):
    g,floors=S["start"](movie,held)
    r=lambda k:g.read("gMarioState."+k)
    root=g.save_state()
    checks = []
    def tick(p=N):
        S["tick"](g,p,held)
        walls=tuple(w["surface"]+683 for w in S["ENTRY"]["pushes"](g))
        assert not any(a==903 and b in (1034,1038) for a,b in zip(walls,walls[1:]))
        return (*r("pos"),r("forwardVel"),r("faceAngle[1]"),r("action"),floors.get(r("floor")),walls)
    for name,template,j,stick,up,cam,k,x,z,s,a in CASES:
        g.load_state(root)
        if cam is None:
            path=S["paths"]()[template].copy()
        else:
            path=A["prefix"](template,cam,3626)+[(8,*up),MOVE]
        path[j-3585]=(path[j-3585][0],*stick)
        path[-2]=(8,*up)
        for p in path:
            S["tick"](g,p,held)
        history=[]
        for n in range(3585+len(path),k+1):
            if n==k-2:
                before=g.save_state()
            old=r("forwardVel")
            state=tick()
            if old*state[3]<0 and state[-1]:
                history.append((n,state[-1][-1]))
            assert n==k or state[5]==S["E"]["DECEL"]
        print(name,held,k,history[-5:],state,flush=True)
        assert all(abs(t-u)<.001 for t,u in zip((state[0],state[2],state[3],state[4]),(x,z,s,a)))
        checks.append(state)
        if state[5]==S["E"]["DECEL"]:
            for n in range(k+1,k+9):
                old=r("forwardVel")
                state=tick()
                if old*state[3]<0 or state[5]!=S["E"]["DECEL"]:
                    print("next",name,n,state)
                    break
            if name not in ("west","rail","westRail"):
                continue
            g.load_state(before)
            expected=[tick() for _ in range(5)]
            for mask,x,y in product((0,B,Z,B|Z,8,B|8,Z|8,0x30),(-120,0,120),(-120,0,120)):
                g.load_state(before)
                result=[tick((mask,x,y)) for _ in range(5)]
                assert result==expected
            print("ground holds",name,held,72)
        else:
            assert state[5]==S["E"]["AIR"]
    return checks


def approach(folder, held, movie):
    # Reconstruct controllers, never load the motion fields as game state.
    paths = S["paths"]()
    paths["30480"] = runpy.run_path(str(HERE.parent/"air-1190/arrivals.py"))["pads_for"](30480)
    g,floors = S["start"](movie,held)
    base = g.save_state()
    r = lambda k:g.read("gMarioState."+k)
    rows = {}
    stats = Counter()
    closest = {}
    spans = {}
    for source in ("drops","more"):
        for line in (folder/source).read_text().splitlines():
            _,file,i,k,fl,x,y,z,s,a,vx,vz,f = line.split()
            if float(vz)>=0:
                continue
            assert int(fl)==1541 and float(vx)>0
            if file not in rows:
                assert file in ("../air1044/starts","../before1190/variants","../angled-downhill/gen.starts",
                                "../into-1194/new","../access1181/fresh")
                rows[file] = (folder/file).read_text().splitlines()
            row = rows[file][int(i)-1].split()
            name = row[1]
            j,p,q,u,v,n = map(int,row[2:8])
            if file=="../angled-downhill/gen.starts":
                pads=A["prefix"](name,u,j)+[(8,p,q),MOVE]
            elif file=="../into-1194/new":
                walk=list(map(int,row[14:]))
                pads=paths["fast44"][:j]+[(0,*xy) for xy in zip(walk[::2],walk[1::2])]+[(8,u,v),MOVE]
            else:
                if file=="../access1181/fresh":
                    pads=A["prefix"](name[:-1],int(name[-1]),3626)+[(8,u,v),MOVE]
                else:
                    pads=paths[name].copy()
                pads[j-3585]=(pads[j-3585][0],p,q)
                pads[-2]=(8,u,v)
            assert 3584+len(pads)==n
            g.load_state(base)
            for pad in pads+[N]*(int(k)-n):
                S["tick"](g,pad,held)
            actual=(*r("pos"),r("forwardVel"),r("faceAngle[1]"),floors[r("floor")])
            assert r("action")==S["E"]["AIR"] and all(
                abs(t-float(v))<.001 for t,v in zip(actual,(x,y,z,s,a,f))),(file,i,actual)
            stats["drops"]+=1
            start=g.save_state()
            for btn in (0,B,Z):
                for h,v in ([(0,0)] if btn==Z else product((-120,0,120),repeat=2)):
                    g.load_state(start)
                    stats[btn]+=1
                    for j in range(1,11):
                        S["tick"](g,(btn,h,v) if j==1 else N,held)
                        px,py,pz=r("pos")
                        floor=floors.get(r("floor"))
                        if floor in DECK:
                            stats["over",floor]+=1
                        if j==1:
                            spans.setdefault(btn,[]).append((px,pz,r("forwardVel")))
                        key=(hypot(px-2305.13,pz+4082.58),file,i,j,px,py,pz)
                        closest[btn]=min(key,closest.get(btn,key))
    print("controller trials",held,stats,closest)
    for btn,values in spans.items():
        print("first",btn,[(min(v),max(v)) for v in zip(*values)])
    assert stats==Counter({"drops":197,0:1773,B:1773,Z:197})
    return stats,closest,spans


def first_poll(movie):
    g,floors=S["start"](movie,True)
    path=A["prefix"]("short",1,3626)
    path[18]=(0,23,-50)
    path += [(8,-24,-42),MOVE]
    for pad in path+[N]*(3711-3584-len(path)):
        S["tick"](g,pad,True)
    r=lambda k:g.read("gMarioState."+k)
    assert r("action")==S["E"]["AIR"] and r("faceAngle[1]")==24453
    base=g.save_state()
    for mask in (0,B):
        tests=Counter()
        ranges=[]
        for x,y in product(range(-128,128),repeat=2):
            g.load_state(base)
            S["tick"](g,(mask,x,y),True)
            px,_,pz=r("pos")
            if mask==0:
                assert px>2378 and pz<-2811
            else:
                assert pz>-2810
            tests[hex(r("action")),floors.get(r("floor"))]+=1
            ranges.append((px,pz,r("forwardVel")))
        print("first poll",mask,tests,[(min(v),max(v)) for v in zip(*ranges)],flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--generate",type=Path)
    ap.add_argument("--approach",type=Path)
    ap.add_argument("--sticks",action="store_true")
    args=ap.parse_args()
    if args.sticks:
        first_poll(args.movie)
    if args.generate:
        generate(args.movie,args.generate)
    if args.approach:
        inherited = approach(args.approach,True,args.movie)
        released = approach(args.approach,False,args.movie)
        assert inherited == released
    if not args.generate and not args.approach and not args.sticks:
        inherited=replay(args.movie,True)
        released=replay(args.movie,False)
        assert released==inherited
