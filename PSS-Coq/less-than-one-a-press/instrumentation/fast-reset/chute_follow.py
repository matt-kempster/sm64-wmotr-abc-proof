"""Vary the air input on poll two at the three chute exits of air_landing.py."""
import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from air_landing import (B, CENTER, _driver, advance, air_sticks, alternatives,
                         describe, early, valid)


def probe(movie,held):
    g,s = _driver()["S"]["start"](movie,held)
    root = g.save_state()
    air = list(air_sticks())
    tests = Counter()
    landings = Counter()
    saved = set()
    continuation = Counter()
    for name,t,pads in early():
        g.load_state(root)
        for i in range(3585,t+1):
            a = advance(g,s,pads.get(i,CENTER),held)
            assert valid(a)
        drop = g.save_state()
        for one in air:
            g.load_state(drop)
            p = advance(g,s,one,held)
            assert valid(p)
            if p["action"]!="freefall":
                continue
            tests["missed first"]+=1
            cp = g.save_state()
            for two in air+[(B,*pad[1:]) for pad in air]:
                g.load_state(cp)
                tests["branches"]+=1
                for elapsed in range(2,7):
                    q = advance(g,s,two if elapsed==2 else CENTER,held)
                    assert valid(q)
                    if "air" in q["events"]:
                        continue
                    key = elapsed,q["floor"],q["action"]
                    landings[key]+=1
                    if abs(q["speed"])<300:
                        break
                    result = Counter()
                    land = g.save_state()
                    for _,_,path in alternatives(CENTER):
                        g.load_state(land)
                        for i in range(2):
                            r = advance(g,s,path[i] if i<len(path) else CENTER,held)
                            assert valid(r)
                            if abs(r["speed"])>=300:
                                result[i+1,r["action"]]+=1
                    if key not in saved:
                        print("first fast example",held,name,t,one,two,elapsed,describe(q),result,flush=True)
                        saved.add(key)
                    continuation.update(result)
                    continuation["trials"]+=30
                    break
                else:
                    tests["still airborne"]+=1
    print(held,tests,landings,continuation,flush=True)
    assert tests["missed first"]==113
    return tests,landings,continuation


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    m = ap.parse_args().movie
    held = probe(m,True)
    released = probe(m,False)
    print("Same counts",held==released)
