"""Two-poll JP census at the last walk on the direct 1184 line."""
from collections import Counter
from pathlib import Path
import argparse
import json

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bidirectional_forward as fw
from controller_starts import UP, MOVE, tick

OUT = fw.OUT.parent / "rear3668"


def census(movie, root, held):
    g, _ = fw.restore(movie, root, 3606)
    snap = g.save_state()
    names = g.mario_action_names()
    fields = ["gMarioState." + f for f in
              ("action", "faceAngle[1]", "forwardVel", "pos[0]", "pos[1]", "pos[2]")]
    first = Counter()
    states = {}
    for x in range(-128, 128):
        for y in range(-128, 128):
            g.load_state(snap)
            tick(g, (UP, x, y), held)
            a, yaw, speed = (g.read(k) for k in fields[:3])
            first[names[a], yaw, speed] += 1
            tick(g, MOVE, held)
            assert not g.read("gMarioState.controller.buttonPressed") & 0x8000
            b, h, v, *pos = (g.read(k) for k in fields)
            post = (names[b], h, v, *pos)
            states.setdefault(post, []).append([x, y])
    assert sum(first.values()) == sum(map(len, states.values())) == 65536
    print(held, len(first), len(states), Counter((s[0],s[1]) for s in states).most_common(6), flush=True)
    return dict(first=[[*k,n] for k,n in first.items()],
                outcomes=[dict(state=k,sticks=pads) for k,pads in states.items()])


def follow(movie, data, root, held, key):
    """One real continuation per two-poll visible outcome, including neutral."""
    from hashlib import sha256
    c = json.loads((OUT / (key+".json")).read_text(encoding="utf8"))
    g, s = fw.restore(movie,root,3606)
    snap = g.save_state()
    first = root["history"]["first"]
    before = root["history"]["pads"][:3607-first]
    start = data["openings"][root["opening"]]["pads"]
    reps = []
    for outcome in c["outcomes"]:
        x,y = outcome["sticks"][0]
        g.load_state(snap)
        trial = [[UP,x,y],list(MOVE)] + [list(fw.CENTER)]*(3680-3608)
        rows = list(fw.run_suffix(g,s,held,3607,trial))
        assert len(rows)==len(trial)
        assert ["ACT_"+rows[1]["action"].upper().replace(" ","_"),
                *[rows[1][k] for k in ("yaw","speed","x","y","z")]] == outcome["state"]
        pads = before + trial
        reps.append(dict(id=f"rear-{x+128:03}-{y+128:03}-{key}",source="982",held=held,
                         controller=True,opening=root["opening"],history=dict(first=first,pads=pads),
                         padSHA256=sha256(fw.encoded(start+pads,held)).hexdigest(),
                         rows=rows,transitions=[],exited=False))
    print(key,len(reps),Counter(tuple(p["turn"] for p in r["rows"] if p["turn"]) for r in reps).most_common(6), flush=True)
    data["routes"].extend(reps)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie",type=Path)
    ap.add_argument("--follow",action="store_true",help="use the saved census and replay representative continuations")
    a = ap.parse_args()
    data = json.loads(fw.OUT.read_text(encoding="utf8"))
    OUT.mkdir(parents=True, exist_ok=True)
    for held in (True, False):
        key = "held" if held else "up"
        r = next(r for r in data["routes"] if r["id"]=="direct-14485-"+key)
        assert r["history"]["pads"][3607-3585:3609-3585] == [[UP,9,-31],list(MOVE)]
        if a.follow:
            follow(a.movie, data, r, held, key)
            continue
        out = census(a.movie, r, held)
        (OUT / (key+".json")).write_text(json.dumps(out,separators=(",",":")),encoding="utf8")


    if a.follow:
        out = OUT/"forward.json"
        out.write_text(json.dumps(data,separators=(",",":")),encoding="utf8")
        fw.validate(a.movie,json.loads(out.read_text(encoding="utf8")))
        print("Reproduced",out)


if __name__ == "__main__":
    main()
