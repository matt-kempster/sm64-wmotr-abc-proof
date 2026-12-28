"""Search for JP immediate relaunches using only controller input inside PSS.

Pass Kieran's fast44.m64 opening to the workspace JP Wafel Python with -B.
--examples checks the recorded 14 sites and both wall pairs without a screen.
--setup exports the right-post controls for the optional model comparison.

Full search, after compiling relaunch_jp.cpp as in arch-edge.md, uses:
    relaunch_jp ../rory890/arch-launches 1600 > relaunch_jp.txt
    relaunch_jp ../rory890/arch-launches 2600 extra > relaunch_jp_ext.txt
Run in build/pss-tyler/corner-study and direct both outputs to this project's
build directory. The optional comparison is relaunch_jp relaunch_jp_right.txt
800 with the input path from the same project build directory.

From the workspace, run this script with the movie and no switches to replay
the two left-arch shortlists, or add --follow for the 28-update extensions.
No new A presses. Checkpoints always come from the current controller run.
"""
import argparse
from collections import Counter, defaultdict
import csv
from itertools import groupby
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from arch_edge import B, CASES, aim, archpad, charged, check_a, observe, steer, step, tick

BUILD=Path(__file__).resolve().parents[2]/"build"

# Fastest observed controller input per landing triangle in the search,
# plus the fastest examples of both measured Q2 wall pairs.
# B poll, stick X/Y, first relative angle, inclusive switch, second angle,
# then the first ground input relative to the stored slide yaw.
EXAMPLES = {
    1125: (2084, -46, 111, 51969, 3, 10843, 0),
    1131: (2097, -111, -46, 60152, 3, 9920, 0),
    1132: (2101, 46, 111, 52681, 2, 10966, 0),
    1133: (2077, 46, 111, 58437, 2, 11701, 0),
    1137: (2056, 118, -23, 25265, 23, 1141, 0),
    1138: (2074, 111, -46, 25607, 24, 427, 0),
    1167: (2072, -111, 46, 45316, 6, -2497, 0),
    1168: (2075, -120, 0, 58800, 15, -2960, 0),
    1169: (2103, 46, 111, 57734, 9, -4626, 0),
    1481: (2097, -111, -46, 42941, 12, 6096, 0),
    1483: (2088, -85, 85, 40672, 15, 10361, 0),
    '955/967': (2076, -118, -23, 43748, 12, 7903, -8192),
    '965/967': (2072, -111, 46, 43571, 13, 17165, 16384),
    977: (2076, 111, -46, 29645, 7, 15508, 0),
    984: (2048, 85, 85, 29448, 7, 17775, 0),
    985: (2032, 111, 46, 32146, 5, 15939, 0),
}


def right_starts(movie,output):
    from right_release import hold, rightpad, air_sticks
    g,s=hold(movie,True,2037)
    with output.open("w") as out:
        for n in range(2037,2113):
            cp=g.save_state()
            seen=set()
            for _,x,y in air_sticks():
                g.load_state(cp)
                p=step(g,s,(B,x,y),True)
                if p["action"]!="butt slide air":
                    continue
                motion=tuple(p[k] for k in ("x","y","z","speed","yaw","floor","vy"))
                if motion not in seen:
                    print(n,x,y,*motion,file=out)
                    seen.add(motion)
            g.load_state(cp)
            tick(g,rightpad(n),True)
            check_a(g,True)


def candidates(path):
    by = defaultdict(list)
    for row in map(str.split, path.read_text().splitlines()):
        by[int(row[7]), int(row[10]), int(row[9])].append(row)
    plans = {tuple(CASES[k][:7]) for k in ("speed","chain","full","outside")}
    for rows in by.values():
        ranked = sorted(rows, key=lambda row:-float(row[11]))
        for row in ranked[:12] + ranked[::max(1,len(ranked)//12)]:
            plans.add(tuple(map(int,row[:7])))
    # One known controller release on each previously measured support.
    plans.add((2048,85,85,29448,7,17775,0))
    return sorted(plans)


def push_log(g, s):
    # Distinct wall IDs alone do not establish a pair. Consecutive
    # corrections must share both a quarter and the corrected position.
    walls=[]
    quarter=0
    for event in g.frame_log():
        if event["type"]=="FLT_BEGIN_MOVEMENT_STEP":
            quarter=event["stepNum"]
        elif event["type"]=="FLT_WALL_PUSH":
            key=g.address(f"sSurfacePool[{event['surface']}]")
            walls.append((quarter,s.get(key),event["from"],event["to"]))
    for (i,a,start,mid),(j,b,last,final) in zip(walls,walls[1:]):
        if i and i==j and a!=b and mid==last:
            return i,f"{a}/{b}",start[0],start[2],final[0],final[2]
    return 0,"",None,None,None,None


def catch(g,s,air):
    # Apply opposite turns for a whole new flight. A live floor under
    # Mario can be crossed without an actual landing on it.
    cp=g.save_state()
    outcomes=[]
    for rel in (-16384,0,16384):
        g.load_state(cp)
        support=0
        for j in range(1,66):
            tick(g,aim(g,rel),True)
            check_a(g,True)
            floor=s.get(g.read("gMarioState.floor"))
            if floor and floor not in (1652,1653) and not support:
                support=floor
            act=g.read("gMarioState.action")
            if act!=air:
                break
        p=observe(g,s)
        outcomes.extend((support,p["action"],p["floor"]))
    g.load_state(cp)
    return outcomes


def trial(g,s,plan):
    n,x,y,a,t,b,rel = plan
    p=step(g,s,(B,x,y),True)
    assert p["action"]=="butt slide air"
    for age in range(1,76):
        tick(g,aim(g,a if age<=t else b),True)
        check_a(g,True)
        if g.read("gMarioState.action")!=p["act"]:
            break
    hit=observe(g,s)
    if hit["action"]!="butt slide":
        return None
    assert g.read("gMarioState.actionTimer")==g.read("gMarioState.actionState")==0
    pad = steer(g.read("gMarioState.slideYaw")+rel,hit["cam"])
    q=step(g,s,pad,True)
    if q["act"]!=p["act"] or q["speed"]<=200:
        return None
    assert q["timer"]==q["state"]==q["vy"]==0
    pushes=push_log(g,s)
    extra=catch(g,s,q["act"]) if q["floor"] in (1652,1653) else ("",)*9
    cp=g.save_state()
    responses=[]
    for turn in (-16384,16384):
        g.load_state(cp)
        nxt=step(g,s,aim(g,turn),True)
        responses.extend((nxt["action"],nxt["yaw"],nxt["speed"],nxt["floor"]))
    # Follow one full turn toward positive Z. Count live landings separately
    # from a fresh timer and steering response over the death floor.
    g.load_state(cp)
    bounce=0
    for j in range(1,66):
        face=g.read("gMarioState.faceAngle[1]")
        angle=16384 if face < -512 else -16384 if face>512 else 0
        tick(g,aim(g,angle),True)
        check_a(g,True)
        if g.read("gMarioState.action")!=q["act"]:
            break
        if not bounce and g.read("gMarioState.actionState"):
            bounce=s.get(g.read("gMarioState.floor"))
    end=observe(g,s)
    return (*plan,age,hit["floor"],hit["speed"],*pad[1:],
            *(q[k] for k in ("x","y","z","speed","yaw","floor")),
            "/".join(map(str,q["pushes"])),*responses,
            bounce,j,end["action"],end["floor"],end["speed"],end["z"],*pushes,*extra)


def replay(movie,plans,dest):
    now=plans[0][0]
    g,s=charged(movie,True,now)
    with dest.open("w",newline="") as out:
        writer=csv.writer(out)
        writer.writerow(("release x y first through second offset age landing incoming "
                        "stickX stickY offX offY offZ speed yaw floor pushes "
                        "left leftYaw leftSpeed leftFloor right rightYaw rightSpeed rightFloor "
                        "bounce duration end endFloor endSpeed endZ "
                        "pairQuarter pair beforeX beforeZ afterX afterZ "
                        "liveLeft actionLeft floorLeft liveCenter actionCenter floorCenter "
                        "liveRight actionRight floorRight").split())
        for n,group in groupby(plans,lambda r:r[0]):
            while now<n:
                tick(g,archpad(now),True)
                check_a(g,True)
                now+=1
            cp=g.save_state()
            for plan in group:
                g.load_state(cp)
                result=trial(g,s,plan)
                if result:
                    writer.writerow(result)
            g.load_state(cp)
            out.flush()
    print("plans",len(plans))


def summary(path):
    by=defaultdict(list)
    with path.open() as f:
        for row in csv.DictReader(f):
            by[int(row["landing"])].append(row)
    print("confirmed",sum(map(len,by.values())))
    for floor,rows in sorted(by.items()):
        responsive=[r for r in rows if r["left"]==r["right"]=="butt slide air"
                    and r["leftYaw"]!=r["rightYaw"]]
        best=max(rows,key=lambda r:float(r["speed"]))
        print(floor,len(rows),len(responsive),round(float(best["speed"]),3),
              Counter(int(r["floor"]) for r in rows),
              Counter(r["end"] for r in rows),
              "pairs",Counter(r["pair"] for r in rows),
              "plan",list(best.values())[:7])


def recover(g,s,air):
    # Direction choices here are relative to Mario rather than fixed raw
    # sticks. Also test one B press just after a switch to freefall.
    from movement1512 import advance
    cp=g.save_state()
    checks=[]
    for rel in (-16384,0,16384):
        g.load_state(cp)
        for i in range(65):
            tick(g,aim(g,rel),True)
            check_a(g,True)
            if g.read("gMarioState.action")!=air:
                break
        end=observe(g,s)
        hit=g.save_state()
        for button in ((0,B) if end["action"]=="freefall" else (0,)):
            g.load_state(hit)
            support=0
            first=None
            for j in range(1,29):
                _,x,y=aim(g,rel)
                p=advance(g,s,(button if j==1 else 0,x,y),True)
                if not p:
                    break
                check_a(g,True)
                if not first:
                    first=(p['action'],p['speed'])
                if p['floor'] and p['floor'] not in (1652,1653):
                    support=p['floor']
                    break
            checks.append((rel,end["action"],button,*first,support,j,p['action'] if p else "left"))
    g.load_state(cp)
    return checks


def landing_sweep(movie,source,dest):
    from rory_arch import air_sticks
    plans=[]
    with source.open() as f:
        for r in csv.DictReader(f):
            if r['floor']=='1653':
                plans.append(tuple(map(int,(r[k] for k in
                    "release x y first through second offset age landing".split()))))
    now=plans[0][0]
    g,s=charged(movie,True,now)
    samples=Counter()
    alt=Counter()
    best={}
    with dest.open('w',newline='') as out:
        writer=csv.writer(out)
        writer.writerow(("release x y first through second offset age landing "
                         "rel after B next nextSpeed support length final").split())
        for n,group in groupby(plans,lambda r:r[0]):
            while now<n:
                tick(g,archpad(now),True)
                check_a(g,True)
                now+=1
            cp=g.save_state()
            for plan in group:
                _,x,y,a,t,b,rel,age,landing=plan
                g.load_state(cp)
                tick(g,(B,x,y),True)
                check_a(g,True)
                for i in range(1,age+1):
                    tick(g,aim(g,a if i<=t else b),True)
                    check_a(g,True)
                hit=observe(g,s)
                assert hit['floor']==landing and hit['action']=="butt slide"
                if landing in (1481,1483,1133):
                    before=g.save_state()
                    for pad in air_sticks():
                        g.load_state(before)
                        p=step(g,s,pad,True)
                        fast=p["speed"]>200 and p["action"]=="butt slide air"
                        k=(landing,p["action"],fast,p["floor"] if fast else None)
                        alt[k]+=1
                        if fast:
                            best[k]=max(best.get(k,()),(p['speed'],plan,pad))
                    g.load_state(before)
                q=step(g,s,steer(g.read("gMarioState.slideYaw")+rel,hit["cam"]),True)
                assert q["floor"]==1653 and q["action"]=="butt slide air"
                for r in recover(g,s,q["act"]):
                    writer.writerow((*plan,*r))
                    samples[r[1],r[2],r[3],r[5]]+=1
            g.load_state(cp)
    print("followups",samples,"landing sticks",alt,"best",best)


def verify(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    for key, plan in EXAMPLES.items():
        matching = [row for row in rows if tuple(map(int, list(row.values())[:7])) == plan]
        assert len(matching) == 1
        row = matching[0]
        if isinstance(key, int):
            assert int(row["landing"]) == key
        else:
            assert row["landing"] == "1481"
            assert row["pair"] == key and row["pairQuarter"] == "2"
    launches = {tuple(list(r.values())[12:18]) for r in rows}
    assert len(rows) == len(launches)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--setup", action="store_true")
    mode.add_argument("--examples", action="store_true")
    mode.add_argument("--follow", action="store_true")
    args = parser.parse_args()
    if args.setup:
        right_starts(args.movie, BUILD / "relaunch_jp_right.txt")
    else:
        if args.examples:
            dest = BUILD / "relaunch_jp_examples.csv"
            plans = EXAMPLES.values()
        else:
            dest = BUILD / "relaunch_jp.csv"
            plans = set(candidates(BUILD / "relaunch_jp.txt"))
            plans.update(candidates(BUILD / "relaunch_jp_ext.txt"))
        replay(args.movie, sorted(plans), dest)
        verify(dest)
        summary(dest)
        if args.follow:
            landing_sweep(args.movie, dest, BUILD / "relaunch_jp_after.csv")
