"""JP controller prefixes for the two turns on 1026 and 1184."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from front1191 import routes
from controller_starts import _driver, tick

OUT = Path("build/pss-tyler/air1026")
DIRECT = dict(enumerate(routes()["direct"], 3585))


def generate(movie, sample):
    driver = _driver()["S"]
    g, surfaces = driver["start"](movie, True)
    for t in range(3585,sample):
        tick(g,DIRECT[t],True)
    root = g.save_state()
    seen = set()
    actions = Counter()
    read = lambda k:g.read("gMarioState."+k)
    OUT.mkdir(exist_ok=True, parents=True)
    with (OUT/f"sample{sample}").open("w") as out:
        for x,y in product(range(-128,128), repeat=2):
            g.load_state(root)
            tick(g,(DIRECT[sample][0],x,y),True)
            for t in range(sample+1,3609):
                tick(g,DIRECT[t],True)
            act = read("action")
            actions[hex(act)] += 1
            if act != driver["E"]["DECEL"] or not read("input") & 0x10:
                continue
            state = (*read("pos"),read("forwardVel"),read("faceAngle[1]"),surfaces[read("floor")])
            if state not in seen:
                print(sample,x,y,*state,file=out)
                seen.add(state)
    print(sample, len(seen), actions)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("movie",type=Path)
    parser.add_argument("sample",type=int,choices=[3601,3602,3603,3607])
    args=parser.parse_args()
    generate(args.movie,args.sample)
