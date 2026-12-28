"""Generate and replay inherited-A JP walks into the 1187/1188 search.

Use fast44.m64 after the usual window setup. The only branches in PSS
are on the input pad. Output indices are paired with a JSONL pad file.
"""
import json
import runpy
import sys
from bisect import bisect_left
from collections import Counter
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from controller_starts import MOVE, CENTER, UP, B, Z
from controller_transitions import alternatives
from rory_arch import check_a

W = runpy.run_path(str(HERE.parent / "rear-walk/walk.py"))
S, WALK, wrap = W["S"], W["WALK"], W["wrap"]
DECEL = S["E"]["DECEL"]
BUTT, AIR = 0x00840452, 0x0300088e


def generate(movie, out, reps):
    g, surfaces = S["start"](movie, True)
    root = g.save_state()
    fast = S["paths"]()["fast44"]
    east = runpy.run_path(str(HERE / "west-gap.py"))["inputs"]([(0,0)])[:45]
    sticks = W["sticks"](g)
    angles = sorted(sticks)
    read = lambda k: g.read('gMarioState.' + k)
    rng = Random(11871188)
    counts = Counter()
    seen = set()

    def aim(face, button):
        a = wrap(face - read("area.camera.yaw"))
        i = bisect_left(angles, a)
        target = min(angles[i-1], angles[i % len(angles)], key=lambda y: abs(wrap(a-y)))
        return button, *sticks[target]

    def step(pad):
        S["tick"](g, pad, True)
        check_a(g, True)

    with out.open("w") as rows, out.with_suffix(".jsonl").open("w") as pads:
        for label, opening, first in (("west", fast[:39], -2048), ("east", east, 1248)):
            for camera in (0, 3609, 3612, 3618):
                g.load_state(root)
                base = [(2 if i == camera else b,x,y) for i,(b,x,y) in enumerate(opening,3585)]
                for p in base:
                    step(p)
                if read("action") != WALK:
                    continue
                cp = g.save_state()
                for j in range(reps):
                    g.load_state(cp)
                    path = base.copy()
                    if label == "west":
                        # Approach 770 from ahead of the usual final two walks.
                        goals = [rng.randint(-4200,-2600), rng.randint(-6800,-4050)]
                        if j%3:
                            goals += [rng.randint(-6700,-3200)] * (1 + (j%5 == 1))
                        final = rng.choice([rng.randint(-7150,-6150), rng.randint(-3550,-1100),
                                            rng.randint(-8000,-3000)])
                    else:
                        goals = [rng.randint(first-900,1800),rng.randint(2100,4200),
                                 rng.randint(2900,5700),rng.randint(2850,6800)]
                        if j%3:
                            goals += [rng.randint(1300,4300)]
                        if j%4 == 0:
                            goals += [rng.randint(0,2150)]
                        final = rng.choice([rng.randint(55,1100),rng.randint(650,2100),
                                            rng.randint(2000,7300)])
                    for goal in goals:
                        pad = aim(goal, 0)
                        path.append(pad)
                        step(pad)
                        if read("action") != WALK or read("pos[2]") < 4118:
                            break
                    if read("action") != WALK:
                        continue
                    pad = aim(final, UP)
                    path += [pad,MOVE]
                    step(pad)
                    step(MOVE)
                    counts[label,"tried"] += 1
                    if read("action") != DECEL or read("forwardVel") > -340:
                        continue
                    row = (*read("pos"),read("forwardVel"),read("faceAngle[1]"),surfaces[read("floor")])
                    if row in seen:
                        continue
                    print(len(seen), *row, file=rows)
                    print(json.dumps(path,separators=(',',':')),file=pads)
                    seen.add(row)
                    counts[label,"distinct"] += 1
                print(label, camera, counts, flush=True)


def verify(movie, held):
    g, surfaces = S["start"](movie, held)
    fast = S["paths"]()["fast44"][:39]
    fast[3609 - 3585] = (2, -90, 38)
    path = fast + [(0,-56,-125), (0,-69,-128), (UP,-59,-119), MOVE]
    assert len(path) == 3627 - 3584
    read = lambda k: g.read("gMarioState." + k)

    def step(p):
        S["tick"](g,p,held)
        check_a(g,held)

    def state():
        return read('action'), read('forwardVel'), read('faceAngle[1]'), *read('pos')

    def pad(n):
        return path[n-3585] if n<=3627 else CENTER

    checkpoints, history, walls = {}, {}, []
    for t in range(3585,3698):
        old = read("forwardVel")
        step(pad(t))
        if t < 3622:
            continue
        checkpoints[t] = g.save_state()
        history[t] = state()
        if old*read("forwardVel") < 0:
            walls.append(surfaces[read('wall')])
        if t in (3627,3679,3690,3691,3692,3693,3696):
            print(held,t,surfaces[read('floor')],state(),read('floorAngle'),read('input'))
        if t==3690:
            assert state()[:3] == (DECEL,298.88385009765625,-9711)
            assert surfaces[read('floor')]==1513
            assert walls==[770,779,770,772,1212,1059,1008,1198,1188]
        if t==3691:
            assert read('floorAngle') == -20634 and read('input') & 0x10
            assert read('input') & 8
    totals = Counter()
    active = []

    def trial(first, seq, end):
        g.load_state(checkpoints[first-1])
        flags = set()
        for i in range(first, end+1):
            step(seq[i-first] if i-first<len(seq) else pad(i))
            a, v, *rest = state()
            if history[i] != (a, v, *rest):
                flags.add("change")
            if not read("input") & 16:
                flags.add("control")
            if a == BUTT:
                flags.add("butt")
            if a == AIR:
                flags.add("air")
                if v>303:
                    flags.add("air303")
            if i==3690 and surfaces.get(read('wall'))==1188 and a==DECEL:
                flags.add("1188")
            if i==3691 and read("input") & 8 and not read("input") & 16:
                flags.add("slope_unlocked")
            if i==3691 and a==BUTT:
                flags.add("butt_at_3691")
                active.append((v,surfaces.get(read("floor")),first))
        return flags

    for first in range(3623,3694):
        for _,_,seq in alternatives(pad(first)):
            group = "before" if first<=3626 else "after"
            totals[group,"total"] += 1
            totals.update((group,k) for k in trial(first,seq,3697))
    print("schedule",held,totals,"butt on 3691",max(active,default=None),
          "floors",Counter(x[1] for x in active),flush=True)
    local = Counter()
    for mask in range(64):
        for b in (0,B,Z,B|Z):
            for x,y in ((0,0),(7,0),(8,0),(0,-128),(0,127),(-128,0),(127,0),(9,60)):
                local.update(trial(3691,[(mask|b,x,y)],3693))
                local["total"]+=1
    print("on 1513",held,local,flush=True)


def window(movie, out):
    """Aim for the necessary +956..+1015 headings via the east turn."""
    g, ids = S["start"](movie, True)
    read = lambda k: g.read("gMarioState."+k)
    sticks = W["sticks"](g)
    angles = sorted(sticks)

    def step(pad):
        S["tick"](g, pad, True)
        check_a(g,True)
        return pad

    def aim(goal):
        a = wrap(goal-read("area.camera.yaw"))
        j = bisect_left(angles,a)
        h = min(angles[j-1],angles[j%len(angles)],key=lambda b:abs(wrap(b-a)))
        return step((0,*sticks[h]))

    fast = S["paths"]()["fast44"][:25]
    for p in fast:
        step(p)
    root = g.save_state()
    seen, facings = set(), set()
    with out.open("w") as rows, out.with_suffix(".jsonl").open("w") as pads:
        for offset in range(0,1530,35):
            g.load_state(root)
            prefix = []
            for i in range(20):
                prefix.append(aim(26624+offset if i==0 else read("faceAngle[1]")+4096))
                if read("action") != WALK:
                    break
            if len(prefix)!=20:
                continue
            walk = g.save_state()
            for a in range(2000,5100,38):
                g.load_state(walk)
                end = [aim(a) for _ in range(3)]
                if not -5750<read('pos[0]')< -5560:
                    continue
                cp = g.save_state()
                for last in (2800,2900,2990,3040,3190):
                    g.load_state(cp)
                    pen = aim(last)
                    if not -5790<read("pos[0]")< -5680:
                        continue
                    pos = g.save_state()
                    camera = read('area.camera.yaw')
                    for h in range(956,1016):
                        xy = sticks.get(wrap(h-camera))
                        if xy is None:
                            continue
                        g.load_state(pos)
                        cu = step((UP,*xy))
                        if read("actionState")!=0 or ids.get(read("floor"))!=1783:
                            continue
                        step(MOVE)
                        if read("faceAngle[1]")!=h or read("action")!=DECEL:
                            continue
                        row = (*read("pos"),read("forwardVel"),h,ids[read("floor")])
                        if row not in seen:
                            print(len(seen),*row,file=rows)
                            print(json.dumps(fast+prefix+end+[pen,cu,MOVE],separators=(',',':')),file=pads)
                            seen.add(row)
                            facings.add(h)
    print("distinct",len(seen),"headings",len(facings),sorted(facings))


def turns(movie,out):
    """Replay each unique eastern entry. Count sign-changing turns in JP."""
    g, ids = S["start"](movie,True)
    read = lambda k:g.read('gMarioState.'+k)

    def step(pad):
        S["tick"](g,pad,True)
        check_a(g,True)

    fast = S["paths"]()["fast44"][:25]
    for p in fast:
        step(p)
    root = g.save_state()
    counts, headings, speeds = Counter(), set(), set()
    ends=Counter()
    arrivals=[]
    fastest = {}
    with out.open() as rows, out.with_suffix(".jsonl").open() as pads:
        for i,line in enumerate(rows):
            key,x,y,z,v,h,floor = map(float,line.split())
            path = list(map(tuple,json.loads(next(pads))))
            assert key==i and path[:25]==list(map(tuple,fast)) and len(path)==51
            g.load_state(root)
            for p in path[25:]:
                step(p)
            assert (*read("pos"),read('forwardVel'),read('faceAngle[1]'),ids[read("floor")])==(x,y,z,v,h,floor)
            speeds.add(v)
            sequence = []
            for t in range(3636,3736):
                old=read('forwardVel')
                step(CENTER)
                if read("action")!=DECEL:
                    ends[hex(read('action'))]+=1
                    break
                v = read("forwardVel")
                if old*v<0:
                    sequence.append((t,ids.get(read("wall"))))
                    if len(sequence)==1 and sequence[0][1] in (1135,1136):
                        headings.add(int(h))
                        arrivals.append((*read("pos"), v, i))
                        assert read("faceAngle[1]")==15514-h
                    wall = sequence[-1][1]
                    if wall in (1187,1188,1189,1190,1191,1192,1193,1194,1198,1041,1042):
                        sign = wall, v>0
                        previous = fastest.get(sign, (0,))
                        if abs(v)>previous[0]:
                            fastest[sign] = abs(v),i,t,read("faceAngle[1]"),ids[read("floor")]
            else:
                ends['timeout']+=1
            counts[tuple(sequence[:2])]+=1
    print("JP entries",sum(counts.values()),"speeds",speeds,"headings at first turn",len(headings))
    print(counts,ends,fastest)
    print("first-turn ranges",[(min(a),max(a)) for a in zip(*arrivals)])


if __name__ == "__main__":
    if len(sys.argv)==4 and sys.argv[3]=="turns":
        turns(Path(sys.argv[1]),Path(sys.argv[2]))
    elif len(sys.argv) == 3:
        window(Path(sys.argv[1]),Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        for held in (True,False):
            verify(Path(sys.argv[1]),held)
    else:
        generate(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
