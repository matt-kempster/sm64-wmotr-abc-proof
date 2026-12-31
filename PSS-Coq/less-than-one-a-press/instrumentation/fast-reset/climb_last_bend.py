"""Continuous JP climb. Test alternative stick inputs at the last bend.

At the first contact try the entire raw square followed by the same five
recorded pads. Separately vary the whole six-stick suffix. All checkpoints
come from the continuous window-to-6698 pad history.
"""
from collections import Counter
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import A, CREST, read_csv, verify_stream
from climb_retreat import confirm, roots, tick


def joint(raw):
    yield raw
    rng = random.Random(86)
    for _ in range(23999):
        path = []
        for _, x, y in raw:
            if rng.random() < .2:
                x, y = rng.randint(-128, 127), rng.randint(-128, 127)
            elif rng.random() < .77:
                x, y = (min(127, max(-128, round(rng.gauss(t, 25)))) for t in (x, y))
            path.append((A, x, y))
        yield path


def check(pads):
    g, faces, cache = roots(pads, [6698])
    end = [pads[n] for n in range(6699, 6705)]
    complete = ([(A, x, y)] + end[1:] for x in range(-128, 128) for y in range(-128, 128))
    read = lambda k: g.read("gMarioState." + k)
    for mode, paths in (("first", complete), ("joint", joint(end))):
        best = {}
        count = Counter()
        for path in paths:
            g.load_state(cache[6698])
            count["trials"] += 1
            for j, pad in enumerate(path):
                tick(g, pad)
                x, y, z = read("pos")
                if y < CREST:
                    continue
                count["ties" if y == CREST else "higher"] += 1
                count[(int(x), int(z))] += 1
                for key, score in (("east", x), ("north", -z), ("height", y)):
                    if key not in best or best[key][0] < score:
                        state = (read("pos"), read("slideYaw"), read("faceAngle[1]"),
                                 read("slideVelX"), read("slideVelZ"), faces.get(read("wall")))
                        best[key] = (score, 6698, path[:j+1], state)
        print(mode, count, flush=True)
        for k in ["east", "north"] + (["height"] if count["higher"] else []):
            print(k, best[k][2], best[k][3])
            confirm(mode + "_" + k, best[k], pads)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the calculator replay")
    stream = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(stream)
    check(stream)
