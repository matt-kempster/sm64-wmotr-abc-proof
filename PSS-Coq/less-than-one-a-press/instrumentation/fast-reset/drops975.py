"""Continue every nearby negative drop in outer975.cjs with real JP pads."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bidirectional_forward as fw
from controller_starts import UP, MOVE, CENTER
from controller_transitions import alternatives
from approach975 import sources, archive
from access1181 import A

OUT = fw.OUT.parent/"outer975"


def schedule(row):
    file = row["file"]
    _,name,t,a,b,c,d,_ = row["seed"]
    t,a,b,c,d = map(int,(t,a,b,c,d))
    if file == "air1044/starts":
        assert row["seed"][0]=="32418"
        return sources()["air32418"]
    if file == "angled-downhill/gen.starts":
        return A["prefix"](name,c,t)+[(UP,a,b),MOVE]
    assert file in ("access1181/fresh","angled-downhill/all.starts")
    pads = A["prefix"](name[:-1],int(name[-1]),3626)
    if file=="angled-downhill/all.starts":
        assert name=="east0"
        pads[19] = (0,*pads[19][1:])
        a,b,c,d = c,d,a,b
    pads[t-3585] = (0,a,b)
    return pads+[(UP,c,d),MOVE]


def run(movie):
    data = json.loads(fw.OUT.read_bytes())
    drops = json.loads((OUT/"drops.json").read_bytes())
    saved = []
    totals = Counter()
    trials = []
    for held in (True,False):
        g,s = fw.opening(movie,held,"982")
        root = g.save_state()
        route = next(r for r in data["routes"] if r["source"]=="982" and r["held"]==held)
        for row in drops:
            g.load_state(root)
            n = row["sample"]
            pads = schedule(row)
            pads += [CENTER]*(n-3584-len(pads))
            prefix = list(fw.run_suffix(g,s,held,3585,pads))
            p = prefix[-1]
            assert p["sample"]==n and p["action"]=="freefall" and all(
                p[k]==v for k,v in row["start"].items()), (row,p)
            snap = g.save_state()
            name = "drop-"+row["seed"][0]
            for i,(family,side,repl) in enumerate([("unchanged","base",[]),*alternatives(CENTER)]):
                g.load_state(snap)
                cont = list(repl)+[CENTER]*(120-len(repl))
                rows = list(fw.run_suffix(g,s,held,n+1,cont))
                contacts = [dict(sample=q["sample"],pushes=q["pushes"],turn=q["turn"],
                            speed=q["speed"],yaw=q["yaw"],action=q["action"]) for q in rows
                            if set(q["pushes"]) & {975,976}]
                events = {e for q in prefix+rows for e in q["events"] if e in ("pair","box","child","pickup")}
                for w in (975,976):
                    if any(w in q["pushes"] for q in contacts):
                        totals[str(w)]+=1
                    if any(q["turn"]==w for q in contacts):
                        totals["turn"+str(w)]+=1
                totals.update(events)
                trials.append(dict(name=name,held=held,sample=n,family=family,side=side,
                              pads=repl,contacts=contacts,events=sorted(events)))
                if i==0 or events or any(q["turn"] or 976 in q["pushes"] for q in contacts):
                    saved.append(archive(data,route,pads+cont[:len(rows)],prefix+rows,
                                         name+"-"+str(i)))
    bundle=dict(schema=1,openings={k:v for k,v in data["openings"].items()
                if k.startswith("982-")},routes=saved)
    (OUT/"continued.json").write_text(json.dumps(bundle,separators=(",",":")),encoding="utf8")
    (OUT/"trials.json").write_text(json.dumps(trials,separators=(",",":")),encoding="utf8")
    fw.validate(movie,json.loads((OUT/"continued.json").read_bytes()))
    print(len(drops),len(trials),totals,len(saved),"saved histories validated")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie",type=Path)
    run(parser.parse_args().movie)
