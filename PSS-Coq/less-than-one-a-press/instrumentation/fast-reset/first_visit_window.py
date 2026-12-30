"""Move only the rollout request on the JP first visit.

Use first_visit.csv up to the pre-rollout sample, extending the last
stick (5, -112) if necessary. Try fresh B on each sample 4215..4255,
with that sample's stick, then center. Both A histories use these pads.
This is a finite sensitivity test, not a proof between observations.
"""
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from first_visit import inputs, _driver, tick, observe, hitboxes, separation
from controller_starts import B, CENTER


def trials(movie, held):
    g, surfaces = _driver()["S"]["start"](movie, held)
    objects = hitboxes(g)
    pads = inputs()
    for i in range(3585, 4215):
        tick(g, pads[i], held)
    observe(g, surfaces)
    rows = []
    for t in range(4215, 4256):
        save = g.save_state()
        stick = (0, *pads[min(t, 4237)][1:])
        p0 = observe(g, surfaces)
        overlap, box, child = None, None, None
        for j in range(t, t + 35):
            tick(g, (B, *stick[1:]) if j == t else CENTER, held)
            p = observe(g, surfaces)
            if j == t:
                action = p["action"]
            if "box" in p["events"] and box is None:
                box = j
            if "child" in p["events"]:
                child = j
                break
            if not overlap and not box:
                distance, radius, _, _, gap = separation(g, *objects)
                if distance < radius and gap <= 0:
                    overlap = (j, p["x"], p["y"], p["z"], p["vy"], distance)
        assert bool(child) == bool(box)
        rows.append((t, *stick[1:], p0["x"], p0["y"], p0["z"], p0["speed"], action,
                     *(overlap or (None,) * 6), box, child))
        g.load_state(save)
        tick(g, stick, held)
    return rows


if __name__ == "__main__":
    held = trials(Path(sys.argv[1]), True)
    released = trials(Path(sys.argv[1]), False)
    assert held == released
    passing = [r[0] for r in held if r[-1]]
    assert passing == list(range(4231, 4251))
    print("Both histories agree. B timings with box child", passing)
    with Path(__file__).with_suffix(".csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(("press", "stickX", "stickY", "startX", "startY", "startZ", "startSpeed",
                    "action", "overlap", "x", "y", "z", "vy", "distance", "box", "child"))
        w.writerows(held)
