"""Try to reach the steep road facing downhill after a backward landing on 1230."""
import sys
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from highLip import OUT, ROOT
from bidirectional_forward import opening, run_suffix, CENTER
from rory_bounces import aim


def sources():
    table = (ROOT/"sweep1184/tune-paths").read_text().splitlines()
    with (OUT/"drops").open() as f:
        for line in f:
            w = line.split()
            if float(w[5]) <= -1700 or float(w[7]) >= 0:
                continue
            b,i,k,t = map(int,w[:4])
            assert b==5 and w[10]=="1230"
            it = iter(map(int,table[i-1].split()))
            path = list(zip(it,it,it)) + [(8,k//256-128,k%256-128),(0,0,-120)]
            yield (i,k,t), path+[CENTER]*(t-3584-len(path)), list(map(float,w[4:10]))


def test(movie, held, cases):
    stats = Counter()
    angles = [-1]+list(range(0,65536,8192))
    for (i,k,t),pads,xyz in cases:
        g,s = opening(movie,held,"982")
        p = list(run_suffix(g,s,held,3585,pads))[-1]
        if p["action"]!="freefall" or any(abs(p[q]-v)>.001 for q,v in
                                         zip(("x","y","z","speed","yaw","floor"),xyz)):
            stats["miss"] += 1
            continue
        stats["matches"] += 1
        base = g.save_state()
        for a in angles:
            g.load_state(base)
            u = CENTER if a<0 else aim(g,a)
            r = next(run_suffix(g,s,held,t+1,[u]))
            mid = g.save_state()
            for b in angles:
                g.load_state(mid)
                v = CENTER if b<0 else aim(g,b)
                landing = next(run_suffix(g,s,held,t+2,[v]))
                if landing["action"]=="freefall land":
                    checkpoint = g.save_state()
                    for angle in range(0,65536,512):
                        g.load_state(checkpoint)
                        stick = aim(g,angle)
                        after = list(run_suffix(g,s,held,t+3,[stick]*4))
                        stats["angled",after[0]["action"]] += 1
                        stats["angled air"] += any(z["action"]=="butt slide air" for z in after)
                    g.load_state(checkpoint)
                rows = [r,landing]+list(run_suffix(g,s,held,t+3,[CENTER]*4))
                stats["branches"] += 1
                for j,q in enumerate(rows):
                    if q["action"]=="freefall land":
                        stats["land",q["floor"],j+1] += 1
                    if q["action"]=="butt slide air":
                        stats["air"] += 1
                        if stats["air"]==1:
                            print("launch",i,k,t,u,v,q,flush=True)
                        break
    print(held,stats,flush=True)


if __name__=="__main__":
    cases = list(sources())
    for held in (True,False):
        test(Path(sys.argv[1]),held,cases)
