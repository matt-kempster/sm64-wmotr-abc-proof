"""JP replay of upper-road landings from the high-lip projection."""
import sys
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from highLip import controls, OUT
from bidirectional_forward import opening, run_suffix, CENTER, alternatives
from rory_bounces import aim

PADS = HERE/"highRoad.pads"


def extract():
    rows = set()
    for line in (OUT/"all-landings").read_text().splitlines():
        w = line.split()
        if float(w[9]) > -2250:
            rows.add(tuple(map(int, w[:8])))
    with PADS.open("w") as f:
        for b,i,k,t,a,r,n,s in sorted(rows):
            assert n<=3
            print(b,i,k,t,a,n,s,"|",*(v for pad in controls(b,i,k) for v in pad),file=f)


def check(movie,held):
    stats = Counter()
    for line in PADS.read_text().splitlines():
        src,tail = line.split("|")
        b,i,k,t,a,n,f = map(int,src.split())
        g,s = opening(movie,held,"982")
        it = iter(map(int,tail.split()))
        pads = list(zip(it,it,it))
        pads += [CENTER]*(t-3584-len(pads))
        prefix = list(run_suffix(g,s,held,3585,pads))
        p = prefix[-1]
        stats["drop",p["action"]] += 1
        if p["sample"]!=t or p["action"]!="freefall":
            print("mismatch",src,p["action"],p["sample"],flush=True)
            continue
        air = []
        for j in range(n):
            pad = CENTER if a<0 else aim(g,a)
            p = next(run_suffix(g,s,held,t+j+1,[pad]))
            air.append(pad)
        stats[f,p["action"],p["floor"]] += 1
        if p["action"]!="freefall land":
            continue
        save = g.save_state()
        if p["floor"]==1231:
            g.load_state(save)
            q = next(run_suffix(g,s,held,t+n+1,[CENTER]))
            if q["action"]=="freefall land":
                extra = g.save_state()
                for angle in range(0,65536,512):
                    g.load_state(extra)
                    stick = aim(g,angle)
                    r = next(run_suffix(g,s,held,t+n+2,[stick]))
                    previous = g.mario_action_names()[g.read("gMarioState.prevAction")]
                    stats["before exit",previous] += 1
                    extra_rows = [r]+list(run_suffix(g,s,held,t+n+3,[stick]*3))
                    stats["1240 test",r["action"],bool(r["input"] & 8)] += 1
                    stats["1240 air"] += any(x["action"]=="butt slide air" for x in extra_rows)
        for _,tag,seq in alternatives(CENTER):
            g.load_state(save)
            rows = list(run_suffix(g,s,held,t+n+1,seq+[CENTER]*3))
            q = rows[0]
            stats[f,"next",q["action"]] += 1
            stats["slide flag",bool(q["input"] & 8)] += 1
            stats["airborne"] += any(r["action"]=="butt slide air" for r in rows)
            if q["action"]=="freefall land":
                stats["extra",q["floor"],rows[1]["action"],bool(rows[1]["input"] & 8)] += 1
            if stats[f,"next",q["action"]]==1:
                print("case",src,held,air,seq,[(r["action"],r["floor"],round(r["speed"],4),r["yaw"],round(r["x"],1),round(r["y"],1),round(r["z"],1),r["pushes"]) for r in [p]+rows],flush=True)
    print(held,stats,flush=True)


if __name__=="__main__":
    if "--extract" in sys.argv:
        extract()
    for held in (True,False):
        check(Path(sys.argv[1]),held)
