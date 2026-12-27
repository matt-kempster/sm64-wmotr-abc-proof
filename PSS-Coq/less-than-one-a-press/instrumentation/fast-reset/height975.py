"""Replay the contact trials from drops975.py and measure the 975/976 seam."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bidirectional_forward as fw


def run(movie):
    root = fw.OUT.parent / "outer975"
    routes = {r["id"]: r for r in json.loads((root/"continued.json").read_bytes())["routes"]}
    trials = defaultdict(list)
    for q in json.loads((root/"trials.json").read_bytes()):
        if q["contacts"]:
            key = "outer-" + q["name"] + "-0-" + ("held" if q["held"] else "up")
            trials[key].append(q)

    heights = []
    for key, cases in trials.items():
        r = routes[key]
        n = cases[0]["sample"]
        g, s = fw.restore(movie, r, n)
        snap = g.save_state()
        for q in cases:
            assert q["sample"] == n and len(q["contacts"]) == 1
            g.load_state(snap)
            p = next(fw.run_suffix(g, s, r["held"], n+1, q["pads"] or [fw.CENTER]))
            assert all(p[k] == v for k, v in q["contacts"][0].items())
            pushes = [e for e in g.frame_log() if e["type"] == "FLT_WALL_PUSH"]
            assert p["pushes"] == [974, 975] and len(pushes) == 2
            # find_wall_collisions_from_list tests each triangle against the
            # original query point, even after the displacement by 974.
            x, y, z = pushes[0]["from"]
            # The X projection compares Z/Y. This is the shared diagonal
            # from (1757,-3194,-6338) to (2180,-2129,-5624).
            assert -6338 <= z <= -5624
            top = -3194 + (z+6338)*1065/714
            assert top < y <= -2170 + (z+6338)*41/714
            heights.append(dict(gap=y-top, top976=top, xyz=[x,y,z], route=key,
                                sample=n+1, family=q["family"], side=q["side"]))
    heights.sort(key=lambda h: h["gap"])
    print(json.dumps(dict(contacts=len(heights), minimum=heights[0], maximum=heights[-1],
                          baseline=next(h for h in heights if h["route"] == "outer-drop-32418-0-held"
                                        and h["family"] == "unchanged")), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("movie", type=Path)
    run(parser.parse_args().movie)
