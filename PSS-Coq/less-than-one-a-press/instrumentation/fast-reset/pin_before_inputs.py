"""Controller JP comparisons before 1050, branching from the backward approach."""
import argparse
from collections import Counter
from math import hypot
from pathlib import Path
import sys
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin_backward_inputs import PADS, STATE, show
from controller_starts import _driver, UP, CENTER, MOVE, tick
from controller_transitions import alternatives, MOTION
from movement1512 import advance
from rory_arch import check_a
from drop_checks import fields

ANGLES = Path("build/pss-tyler/joint3603/angles")
TARGET = 281.6334228515625

def start(movie, held, pads=PADS):
    g,s = _driver()["S"]["start"](movie,held)
    for n in range(3585,3626):
        tick(g, pads[n], held)
        check_a(g,held)
    return g,s

def headings(g, s, held):
    """All 3626 walking facings from the existing stick table, one stick each."""
    sticks=[tuple(map(int,r.split())) for r in ANGLES.read_text().splitlines()]
    cp=g.save_state()
    yaw={}
    for a,x,y in sticks:
        g.load_state(cp)
        p=advance(g,s,(0,x,y),held)
        check_a(g,held)
        assert p['action']=='walking'
        yaw.setdefault(p["yaw"], (x,y))
    assert len(yaw)==462 and yaw[-4947]==(-56,-123)
    g.load_state(cp)
    return yaw, sticks

def final(sticks,delta):
    _,x,y=min(sticks,key=lambda p:abs(p[0]+4086-delta))
    return x,y

def search(movie,held):
    g,s=start(movie,held)
    t0=perf_counter()
    yaw,sticks=headings(g,s,held)
    cp=g.save_state()
    stats=Counter()
    arrivals=Counter()
    best={}
    offsets=[0,-9,9,-17,17,-35,35,-70,70,-140,140,-280,280,-560,560,-1120,1120]
    choices=[final(sticks,delta) for delta in offsets]
    for i,first in enumerate(yaw.values()):
        g.load_state(cp)
        tick(g,(0,*first),held)
        check_a(g,held)
        first_cp=g.save_state()
        for second in choices:
            g.load_state(first_cp)
            p=advance(g,s,(UP,*second),held)
            check_a(g,held)
            tags={"trials"}
            flips=[]
            old=p["speed"]
            for n in range(3628,3715):
                tick(g,MOVE if n==3628 else CENTER,held)
                check_a(g,held)
                a=g.read("gMarioState.action")
                if a&0x800:
                    tags.add("drops")
                    break
                speed=g.read("gMarioState.forwardVel")
                if old*speed<0:
                    w=s.get(g.read("gMarioState.wall"))
                    flips.append(w)
                    tags.add(f"w{w}")
                old=speed
                if abs(speed)<TARGET:
                    break
                if n<3670:
                    continue
                fl=s.get(g.read("gMarioState.floor"))
                x,y,z=g.read("gMarioState.pos")
                if x<300 or z< -6200:
                    continue
                vx,_,vz=g.read("gMarioState.vel")
                angle=g.read("gMarioState.faceAngle[1]")
                missing=abs((angle+24544+32768)%65536-32768)
                at=fl in (1541,1220)
                near=y>=-2300
                if not at and not near:
                    continue
                classes=['road' if at else 'near']
                if at and "road" not in tags:
                    arrivals[tuple(flips)]+=1
                if speed>=TARGET:
                    classes+=[k+" positive" for k in list(classes)]
                if vx<0:
                    classes+=[k+" west" for k in list(classes)]
                if vz<0:
                    classes+=[k+" downhill" for k in list(classes)]
                distance=hypot(x-1480,z+2786.16)
                for k in classes:
                    for key,metric in [(k,distance),(k+" yaw",missing+.01*distance)]:
                        if key not in best or metric<best[key][0]:
                            best[key]=(metric,first,second,n,fl,speed,angle,vx,vz,x,y,z,a,flips.copy())
                tags.update(classes)
            stats.update(tags)
        if i%50==0:
            print("progress",i,round(perf_counter()-t0,1),dict(stats),flush=True)
    print("summary",held,round(perf_counter()-t0,1),stats,arrivals.most_common(10),flush=True)
    for k,b in sorted(best.items()):
        print("best",held,k,b,flush=True)

def replay(g,s,cp,held,name,first,second):
    """Controller route and alternative motion schedules at the upper road."""
    g.load_state(cp)
    pads={3626:(0,*first),3627:(UP,*second),3628:MOVE}
    ref,steps={},{}
    turns=[]
    for n in range(3626,3717):
        if 3680<=n<=3706:
            steps[n]=g.save_state()
        p=advance(g,s,pads.get(n,CENTER),held)
        if not p:
            break
        check_a(g,held)
        ref[n]=p
        if n>3627 and ref[n-1]['speed']*p['speed']<0:
            turns.append((n,p["wall"]))
        if n in (3626,3627,3628) or n>=3680:
            print("state",held,name,n,show(p))
    if name=="control":
        assert fields(ref[3704])==STATE
    print("turns",held,name,turns,flush=True)
    return ref,steps

def poll(g,s,ref,steps,held):
    """Check a single button poll and its centered follow-up."""
    for n in range(3683,3699):
        stats=Counter()
        for mask in range(256):
            keys=(mask&63)|((mask>>6)<<13)
            for x,y in [(0,0),(-56,-127),(0,120),(-120,0),(120,0)]:
                g.load_state(steps[n])
                tags={'trials'}
                for j,pad in [(n,(keys,x,y)),(n+1,CENTER)]:
                    p=advance(g,s,pad,held)
                    check_a(g,held)
                    if any(p[k]!=ref[j][k] for k in (*MOTION,'act')):
                        tags.add('changed')
                    if not p["request"] or not p["first"]:
                        tags.add('clear')
                stats.update(tags)
        print('poll',held,n,dict(stats),flush=True)

# The joint-walk winners, the original route and the earlier camera capture.
ENDS = {
    "control": ((-56,-123),(-56,-127)),
    "via1191": ((-49,-121),(-59,-125)),
    "via1183": ((-79,-118),(-57,-125)),
    "via1188": ((-37,-118),(-56,-127)),
    "west": ((-43,-99),(-67,-118)),
    "down": ((-59,-126),(-45,-117)),
    "camera": ((-56,-123),(-47,-116)),
}

def vary(g,s,held,xy,cam):
    for n in range(3602,3626):
        pad=PADS[n]
        if n==3602:
            pad=(0,*xy)
        if n==3604:
            pad=(cam,*pad[1:])
        tick(g,pad,held)
        check_a(g,held)

def earlier(movie):
    held=True
    g,s=_driver()["S"]["start"](movie,held)
    for n in range(3585,3602):
        tick(g,PADS[n],held)
        check_a(g,held)
    cp=g.save_state()
    stats=Counter()
    best={}
    t0=perf_counter()
    land={(x,y) for x in range(-128,128,16) for y in range(-128,128,16)}
    land.update((x,y) for x in range(-56,-41) for y in range(-101,-86))
    for i,xy in enumerate(sorted(land)):
        for cam in [2,1,0]:
            g.load_state(cp)
            vary(g,s,held,xy,cam)
            before=g.save_state()
            for name,(first,second) in ENDS.items():
                g.load_state(before)
                tags={"trials"}
                turns=[]
                old=0
                for n in range(3626,3715):
                    pad={3626:(0,*first),3627:(UP,*second),3628:MOVE}.get(n,CENTER)
                    tick(g,pad,held)
                    check_a(g,held)
                    speed=g.read("gMarioState.forwardVel")
                    if abs(speed)<TARGET:
                        break
                    if old*speed<0:
                        turns.append(s.get(g.read("gMarioState.wall")))
                    old=speed
                    if n<3670:
                        continue
                    x,y,z=g.read("gMarioState.pos")
                    a=g.read("gMarioState.action")
                    if x<300 or y< -2300 or z< -6200:
                        continue
                    fl=s.get(g.read("gMarioState.floor"))
                    vx,_,vz=g.read("gMarioState.vel")
                    yaw=g.read("gMarioState.faceAngle[1]")
                    at=fl in (1220,1541)
                    classes=["road" if at else "near"]
                    if speed>=TARGET:
                        classes+=[k+" positive" for k in list(classes)]
                    if vx<0:
                        classes+=[k+" west" for k in list(classes)]
                    if vz<0:
                        classes+=[k+" downhill" for k in list(classes)]
                    distance=hypot(x-1480,z+2786.16)
                    for k in classes:
                        key=k+(" air" if a&0x800 else "")
                        tags.add(key)
                        if key not in best or distance<best[key][0]:
                            best[key]=(distance,xy,cam,name,n,fl,speed,yaw,vx,vz,x,y,z,a,turns.copy())
                stats.update(tags)
        if i%100==0:
            print("earlier",i,round(perf_counter()-t0,1),stats,flush=True)
    print("earlier",len(land),round(perf_counter()-t0,1),stats,flush=True)
    for k,b in sorted(best.items()):
        print("earlier best",k,b,flush=True)
def variants(movie):
    chosen=["via1191","via1183","via1188","west","down"]
    checks={}
    for held in [True,False]:
        g,s=start(movie,held)
        cp=g.save_state()
        for name in chosen:
            ref,steps=replay(g,s,cp,held,name,*ENDS[name])
            if held:
                checks[name]=ref
            else:
                assert all(fields(p)==fields(checks[name][j]) for j,p in ref.items())
            menu(g,s,held,name,ref,steps)

def menu(g,s,held,name,ref,steps):
    count=Counter()
    for n,mark in steps.items():
        for family,label,seq in alternatives(CENTER):
            g.load_state(mark)
            tags={'trials'}
            for j in range(n,3715):
                p=advance(g,s,seq[j-n] if j-n<len(seq) else CENTER,held)
                if not p:break
                check_a(g,held)
                if p['action']=='braking':tags.add('brake')
                if any(p[k]!=ref[j][k] for k in (*MOTION,'act')):
                    tags.add('change')
                    if abs(p["speed"])>=TARGET:
                        tags.add('fast change')
                    if p['floor'] in (1220,1541) and 'air' not in p['events']:
                        tags.add('new road motion')
                if p['speed']>=TARGET and p['vx']<0 and p['vz']<0 and p['floor'] in (1220,1541):
                    tags.add('aimed')
                if abs(p['speed'])<TARGET:
                    break
            count.update(tags)
    print("menu",held,name,count,flush=True)
def confirm(movie):
    chosen=[((112,48),2,"via1191"),((-56,-88),2,"via1183"),((-16,-112),2,"via1191")]
    checks={}
    for held in (True,False):
        g,s=_driver()["S"]["start"](movie,held)
        for n in range(3585,3602):
            tick(g,PADS[n],held)
            check_a(g,held)
        cp=g.save_state()
        for xy,cam,name in chosen:
            g.load_state(cp)
            vary(g,s,held,xy,cam)
            name2=name+str(xy)
            ref,steps=replay(g,s,g.save_state(),held,name2,*ENDS[name])
            if held:
                checks[name2]=ref
            else:
                delta=[j for j,p in ref.items() if fields(p)!=fields(checks[name2][j])]
                print("differ",name2,delta,flush=True)
            menu(g,s,held,name2,ref,steps)

def forks(movie):
    """Replay four final walk choices per archived pad prefix. Log fast exits."""
    from bisect import bisect_left
    from controller_observe import observe
    from turn_before_drop import OUT

    sticks = [tuple(map(int, line.split())) for line in ANGLES.read_text().splitlines()]
    sticks.sort()
    labels = Counter()
    best = {}
    held = True
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    t0 = perf_counter()
    lines = (OUT / "paths").read_text().splitlines()
    for i, line in enumerate(lines, 1):
        name, *values = line.split()
        pad = list(map(int, values))
        g.load_state(root)
        for j in range(0, len(pad), 3):
            tick(g, tuple(pad[j:j+3]), held)
            check_a(g, held)
        t = 3585 + len(pad)//3
        yaw = g.read("gMarioState.faceAngle[1]")
        cam = g.read("gMarioState.area.camera.yaw")
        cp = g.save_state()
        for k in range(4):
            # Stratify the last turn into four bins. Offset per prefix for diversity.
            delta = -2048 + 1024*k + ((i*397 + 59*k) % 1024)
            goal = (yaw + delta - cam + 32768) % 65536 - 32768
            j = bisect_left(sticks, (goal,)) % len(sticks)
            _, x, y = min([sticks[j-1], sticks[j]], key=lambda p: abs((p[0]-goal+32768)%65536-32768))
            g.load_state(cp)
            tick(g, (UP, x, y), held)
            check_a(g, held)
            old = g.read("gMarioState.forwardVel")
            turns = []
            tags = {"trials"}
            for n in range(t+1, 3731):
                tick(g, MOVE if n == t+1 else CENTER, held)
                check_a(g, held)
                speed = g.read("gMarioState.forwardVel")
                if abs(speed) <= TARGET + 1 or g.read("gMarioState.action") & 0x800:
                    break
                if speed*old < 0:
                    w = s.get(g.read("gMarioState.wall"))
                    turns.append(w)
                    if w in (1185, 1186):
                        p = observe(g, s)
                        a = p["yaw"]
                        kind = str(w) + (" negative" if speed < 0 else " positive")
                        gap = max(0, abs((a-24536.5+32768)%65536-32768)-7.5)
                        entry = gap, i, name, x, y, t, n, turns.copy(), show(p)
                        tags.add(kind)
                        if 23796 <= a <= 27632:
                            tags.add(kind+" broad")
                        if gap == 0:
                            tags.add(kind+" exact")
                        if kind not in best or gap < best[kind][0]:
                            best[kind] = entry
                            print("new exit", kind, entry, flush=True)
                        print("exit", w, i, name, x, y, t, n, speed, a, *turns)
                old = speed
            labels.update(tags)
        if i % 400 == 0 or i == len(lines):
            print("forks", i, round(perf_counter()-t0, 2), labels, flush=True)
    for kind, entry in sorted(best.items()):
        print("closest", kind, entry, flush=True)

def quick(movie, held, dense):
    """Vary the earlier release around the fast 1135 → 1184 → 1186 approach."""
    from controller_observe import observe

    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    choices = [(8, -46), (-11, -123), (11, -59)]
    base = [(-15,-120)] + [(-15,-119)]*5 + [(-16,-120)]*4 + [(-17,-127)]*3
    base += [(-17,-121), (-18,-128), (-65,-78), (0,-117), (-17,-118), (-28,-117)]
    base += [(0,0)]*3 + [(-109,-93)]
    assert len(base) == 23
    stats = Counter()
    best = {}
    for k in ([15,17,18,22] if dense else [15]):
        g.load_state(root)
        for xy in base[:k]:
            tick(g, (0,*xy), held)
            check_a(g, held)
        cp = g.save_state()
        samples = [(x,y) for x in range(-128,128,16) for y in range(-128,128,16)]
        if dense:
            samples += [(base[k][0]+x,base[k][1]+y) for x in range(-7,8) for y in range(-7,8)]
        else:
            samples = [base[k]]
        for xy in sorted(set(samples)):
            g.load_state(cp)
            for u in [xy]+base[k+1:]:
                tick(g, (0,*u), held)
                check_a(g, held)
            mark = g.save_state()
            for end in choices if dense else choices[:1]:
                g.load_state(mark)
                tick(g, (UP,*end), held)
                check_a(g, held)
                old = g.read("gMarioState.forwardVel")
                tags = {"trials"}
                turns = []
                exit_wall = None
                for n in range(3609,3711):
                    tick(g, MOVE if n == 3609 else CENTER, held)
                    check_a(g, held)
                    speed = g.read("gMarioState.forwardVel")
                    if not dense and (n <= 3610 or n >= 3677 or old*speed<0):
                        print("early", held, n, show(observe(g,s)), flush=True)
                    if abs(speed) < TARGET:
                        break
                    if old*speed < 0:
                        w = s.get(g.read("gMarioState.wall"))
                        turns.append(w)
                        if exit_wall is not None:
                            tags.add("then "+str(w))
                            exit_wall = None
                        if w in (1185,1186) and speed < -TARGET-1:
                            p = observe(g,s)
                            a = p["yaw"]
                            tags.add("exit")
                            gap = max(0, abs((a-24536.5+32768)%65536-32768)-7.5)
                            if 23796 <= a <= 27632:
                                tags.add("broad")
                                exit_wall = w
                            if gap == 0:
                                tags.add("exact")
                            key = "exit " + str(w)
                            if key not in best or best[key][0] > gap:
                                best[key] = gap, k+3585, xy, end, n, turns.copy(), show(p)
                    old = speed
                    if n < 3670:
                        continue
                    if g.read("gMarioState.action") & 0x800:
                        if exit_wall is not None:
                            tags.add("then air")
                        break
                    fl = s.get(g.read("gMarioState.floor"))
                    if fl in (1220,1541):
                        tags.add("road")
                        if speed > 0:
                            tags.add("road positive")
                            p = observe(g,s)
                            if p["vx"]<0 and p["vz"]<0:
                                tags.add("road diagonal")
                stats.update(tags)
        print("quick", held, k, stats, best, flush=True)

def rematch(movie):
    """Change the rear approach, aiming to move the 890 turn farther downhill."""
    from controller_observe import observe
    from random import Random
    from turn_before_drop import OUT

    held = True
    g, s = _driver()["S"]["start"](movie, held)
    root = g.save_state()
    rng = Random(1186890)
    stats, exits = Counter(), Counter()
    best = {}
    lines = (OUT / "paths").read_text().splitlines()
    for k in range(16000):
        i = rng.choice([1865,1886,1896,1905,2377,2395])
        name, *values = lines[i-1].split()
        pads = [tuple(map(int, values[j:j+3])) for j in range(0,len(values),3)]
        def stick():
            return rng.randint(-128,127), rng.randint(-128,127)
        changes = {}
        for j in range(1+k%3):
            t = rng.randint(3585,3607)
            changes[t] = (0,*stick())
            pads[t-3585] = changes[t]
        start = 3608 + rng.choice([0,0,-1,1])
        if start == 3609:
            pads.append((0,*stick()))
            changes[3608] = pads[-1]
        pads = pads[:start-3585]
        end = rng.choice([(8,-46),(-11,-123),(11,-59),stick()])
        pads.extend([(UP,*end),MOVE])
        g.load_state(root)
        for pad in pads:
            tick(g,pad,held)
            check_a(g,held)
        old = g.read("gMarioState.forwardVel")
        tags = {"trials"}
        turns = []
        probe = None
        for n in range(start+2,3715):
            tick(g,CENTER,held)
            check_a(g,held)
            speed = g.read("gMarioState.forwardVel")
            if abs(speed)<TARGET:
                break
            if old*speed<0:
                w = s.get(g.read("gMarioState.wall"))
                turns.append(w)
                if probe:
                    tags.add("after 890 "+str(w))
                    probe = None
                if w in (1185,1186,890):
                    p = observe(g,s)
                    if speed < 0:
                        tags.add(str(w))
                        if 24064<=p["yaw"]<=24900:
                            tags.add("aim "+str(w))
                    if w == 890 and speed < 0 and p["vx"]<0 and p["vz"]>0:
                        probe = p
                        tags.add("890 west")
                        exits[p["yaw"]] += 1
                        # A straight projection ranks candidates only. Continue the actual replay.
                        z = p["z"] + (1480-p["x"])*p["vz"]/p["vx"]
                        key = "890 aim" if 24064<=p["yaw"]<=24900 else "890 rest"
                        if key not in best or abs(z+2786.16)<best[key][0]:
                            best[key] = abs(z+2786.16), z, i, changes, start, end, n, turns.copy(), show(p)
                            print("project", key, best[key], flush=True)
            old = speed
            if n<3660:
                continue
            if g.read("gMarioState.action") & 0x800:
                if probe:
                    tags.add("after 890 air")
                break
            fl = s.get(g.read("gMarioState.floor"))
            if fl not in (1220,1541):
                continue
            p = observe(g,s)
            tags.add("road")
            if speed>0 and p["vx"]<0 and p["vz"]<0:
                tags.add("positive diagonal")
            if 894 in p["pushes"]:
                tags.add("894")
            key = "road 890" if probe else "other"
            d = hypot(p["x"]-1480,p["z"]+2786.16)
            if key not in best or d<best[key][0]:
                best[key] = d, i, changes, start, end, n, turns.copy(), show(p)
        stats.update(tags)
        if (k+1)%2000==0:
            print("rematch", k+1, stats, exits.most_common(5), flush=True)
    for key, row in best.items():
        print("final",key,row,flush=True)

def exit_menu(movie):
    """Two 890 turns and one close pass via 1188. Test both A histories and starts around C-up and the turns."""
    from turn_before_drop import OUT
    rows = (OUT / "paths").read_text().splitlines()
    choices = [
        ("corner", 1896, {3589:(0,-45,-79),3600:(0,-2,101)}, 3607, (8,-46)),
        ("early", 1865, {}, 3608, (8,-46)),
        ("late", 1865, {3598:(0,-122,-45),3608:(0,39,80)}, 3609, (11,-59)),
    ]
    compare = {}
    for held in (True,False):
        g,s = _driver()["S"]["start"](movie, held)
        root = g.save_state()
        for label, i, changes, start, end in choices:
            g.load_state(root)
            name,*values = rows[i-1].split()
            pads = {3585+j//3:tuple(map(int,values[j:j+3])) for j in range(0,len(values),3)}
            pads.update(changes)
            pads[start] = (UP,*end)
            pads[start+1] = MOVE
            marks, ref = {}, {}
            for n in range(3585,3715):
                if 3599 <= n <= 3611 or 3670 <= n <= 3707:
                    marks[n] = g.save_state()
                p = advance(g,s,pads.get(n,CENTER),held)
                check_a(g,held)
                ref[n] = p
                if p["wall"] == 890 or n>=3680:
                    print("path", label, held, n, show(p))
            if held:
                compare[label] = ref
            else:
                print("difference",label,[j for j,p in ref.items()
                       if (fields(p),p['act']) != (fields(compare[label][j]),compare[label][j]['act'])])
            for region in ("rear","return"):
                stats = Counter()
                for n, cp in marks.items():
                    if (n<=3611) != (region=="rear"):
                        continue
                    for _,_,seq in alternatives(pads.get(n,CENTER)):
                        g.load_state(cp)
                        tags = {"trials"}
                        for j in range(n,3715):
                            pad = seq[j-n] if j-n<len(seq) else pads.get(j,CENTER)
                            p = advance(g,s,pad,held)
                            if not p:
                                break
                            check_a(g,held)
                            if abs(p["speed"]) < TARGET:
                                break
                            changed = any(p[k]!=ref[j][k] for k in (*MOTION,'act'))
                            if changed:
                                tags.add("motion or action")
                            if p["action"] == "braking":
                                tags.add("brake")
                            if p["floor"] in (1220,1541) and 'air' not in p["events"]:
                                tags.add("road")
                                if changed:
                                    tags.add("changed road")
                                if p["action"]=="braking":
                                    tags.add("road brake")
                                if p["speed"]>=TARGET and p["vx"]<0 and p["vz"]<0:
                                    tags.add("aimed")
                        stats.update(tags)
                print("transition",label,held,region,stats,flush=True)

def tune(movie):
    """Keep the 1188 timing. Tune 3589 and 3600, still using only stick inputs."""
    from controller_observe import observe
    from turn_before_drop import OUT
    g,s = _driver()["S"]["start"](movie,True)
    root = g.save_state()
    _,*values = (OUT / "paths").read_text().splitlines()[1895].split()
    pads = {3585+j//3:tuple(map(int,values[j:j+3])) for j in range(0,len(values),3)}
    pads.update({3607:(UP,8,-46),3608:MOVE})
    best = {}
    count = Counter()
    for a in range(-3,4):
        for b in range(-3,4):
            g.load_state(root)
            pads[3589] = (0,-45+a,-79+b)
            for n in range(3585,3600):
                tick(g,pads[n],True)
                check_a(g,True)
            cp = g.save_state()
            for c in range(-3,4):
                for d in range(-3,4):
                    g.load_state(cp)
                    pads[3600] = (0,-2+c,101+d)
                    count["trials"] += 1
                    old = g.read("gMarioState.forwardVel")
                    for n in range(3600,3690):
                        tick(g,pads.get(n,CENTER),True)
                        check_a(g,True)
                        speed = g.read("gMarioState.forwardVel")
                        if not any((a,b,c,d)) and (old*speed<0 or n==3682):
                            print("base turn", n, s.get(g.read("gMarioState.wall")), show(observe(g,s)), flush=True)
                        old = speed
                        if n < 3650:
                            continue
                        if abs(speed) < TARGET or g.read("gMarioState.action") & 0x800:
                            break
                        if speed <= 0 or s.get(g.read("gMarioState.floor")) not in (1541,1220):
                            continue
                        p = observe(g,s)
                        count["road updates"] += 1
                        if p["vx"]<0 and p["vz"]<0:
                            count["diagonal"] += 1
                        dist = hypot(p["x"]-1480,p["z"]+2786.16)
                        if not best or dist < best["d"]:
                            best = dict(d=dist,first=pads[3589],second=pads[3600],n=n,state=show(p))
    print("tune",count,best,flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--search",action="store_true")
    ap.add_argument("--poll",action="store_true")
    ap.add_argument("--earlier",action="store_true")
    ap.add_argument("--variants",action="store_true")
    ap.add_argument("--confirm",action="store_true")
    ap.add_argument("--forks",action="store_true")
    ap.add_argument("--quick",action="store_true")
    ap.add_argument("--dense",action="store_true")
    ap.add_argument("--rematch",action="store_true")
    ap.add_argument("--exit-menu",action="store_true")
    ap.add_argument("--tune",action="store_true")
    args=ap.parse_args()
    if not any((args.search,args.poll,args.earlier,args.variants,args.confirm,args.forks,args.quick,args.dense,args.rematch,args.exit_menu,args.tune)):
        ap.error("select one or more searches or replays")
    if args.search:search(args.movie,True)
    if args.poll:
        for held in (True,False):
            g,s=start(args.movie,held)
            ref,steps=replay(g,s,g.save_state(),held,"control",PADS[3626][1:],PADS[3627][1:])
            poll(g,s,ref,steps,held)
    if args.earlier:earlier(args.movie)
    if args.variants:variants(args.movie)
    if args.confirm:confirm(args.movie)
    if args.forks:forks(args.movie)
    if args.quick:
        for held in [True,False]:quick(args.movie,held,False)
    if args.dense:quick(args.movie,True,True)
    if args.rematch:rematch(args.movie)
    if args.exit_menu:exit_menu(args.movie)
    if args.tune:tune(args.movie)
