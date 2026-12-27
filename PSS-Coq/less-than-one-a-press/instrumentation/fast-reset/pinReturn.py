"""Reconstruct selected floor 982 histories and try the high 1701 drop in JP."""
from collections import Counter
from math import hypot
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
PADS = HERE/"pinReturn.pads"
OUT = Path("build/pss-tyler/pinReturn")


def save(src):
    from highLip import controls
    seen = set()
    with PADS.open("w") as out:
        for line in src.read_text().splitlines():
            tag, _, _, *row = line.split()
            if not (tag.startswith(("special", "fastDrop")) or tag in {"out270", "downPossible"}):
                continue
            b, i, k, t = map(int, row[:4])
            if (b,i,k) in seen:
                continue
            seen.add((b,i,k))
            if b == i == 0:
                from rory_access import cases
                d = next(d for name,_,d,_ in cases() if name == str(k))
                path = [d.get(j,(0,0,0)) for j in range(3585,max(d)+1)]
            else:
                path = controls(b,i,k)
            print(tag,*row[:10],"|",*(v for pad in path for v in pad),file=out)


def short(p):
    return tuple(p[j] for j in ("sample","action","floor","x","y","z","speed","yaw","pushes"))


def play(movie):
    from bidirectional_forward import opening, run_suffix, CENTER
    from controller_transitions import alternatives
    from rory_bounces import aim
    for held in (True, False):
        stats = Counter()
        best = {}
        def record(key, score, label, p):
            if key not in best or score < best[key][0]:
                best[key] = score,label,short(p)
        for line in PADS.read_text().splitlines():
            left,right = line.split("|")
            tag,b,i,k,t,*end = left.split()
            t = int(t)
            it = iter(map(int,right.split()))
            pads = list(zip(it,it,it))
            g,s = opening(movie,held,"982")
            saves = {}
            for p in run_suffix(g,s,held,3585,pads+[CENTER]*(t-3584-len(pads))):
                if p["sample"]>=t-4:
                    saves[p["sample"]] = g.save_state()
                if tag=="downPossible" and (p["turn"] or p["sample"]>=t-3):
                    print("history",held,short(p))
            match = p["sample"]==t and all(abs(p[j]-float(v))<.001 for j,v in
                      zip(("x","y","z","speed","yaw","floor"),end))
            stats["prefix"] += 1
            stats["match"] += match
            print("drop",held,tag,match,short(p),flush=True)
            assert match and p["action"]=="freefall", (tag,held,short(p))
            high = tag.startswith("special") or tag=="downPossible"
            # Use the standard menu for the movement comparisons. For the
            # compass tests continually re-aim relative to current facing.
            for base in ([t-4,t-2,t-1,t] if high else [t]):
                menu = [(name,seq,None) for _,name,seq in alternatives(CENTER)]
                if base==t:
                    menu += [(off,[],off) for off in range(0,65536,2048)]
                    menu.append(("center",[],None))
                for name,seq,off in menu:
                    label = tag,base,name
                    g.load_state(saves[base])
                    family = "high" if high else "other"
                    stats[family] += 1
                    def schedule():
                        for j in range(1,t+41-base):
                            yield seq[j-1] if j<=len(seq) else CENTER if off is None else aim(g,off)
                    flags = set()
                    for q in run_suffix(g,s,held,base+1,schedule()):
                        if q["sample"]<=t:
                            continue
                        if tag=="downPossible" and held and name=="center" and q["sample"]<=t+16:
                            print("center",short(q))
                        if q["pushes"]:
                            flags.add("contact")
                        if q["action"]=="freefall land":
                            flags.add("land")
                            if q["floor"] in (1541,1220):
                                flags.add("upper")
                            record(family+" land",-abs(q["speed"]),label,q)
                        if q["action"]=="butt slide air":
                            flags.add("slide")
                            record(family+" slide",-abs(q["speed"]),label,q)
                        if q["y"]>=-2024:
                            record(family+" XZ",hypot(q["x"]-1480,q["z"]+2786.16),label,q)
                            if high and q["x"]<=2283 and abs(q["speed"])>=200:
                                flags.add("west")
                        flags.update(set(q["events"]) & {"box","pickup"})
                    for key in flags:
                        stats[family+" "+key] += 1
        print(held,stats,best,flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "select":
        save(OUT/sys.argv[2])
    else:
        play(sys.argv[1])
