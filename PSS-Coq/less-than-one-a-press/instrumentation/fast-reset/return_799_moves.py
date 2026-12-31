"""Controller alternatives after the same single relocation as return_799.py."""
from pathlib import Path
import csv
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import STAGE
from return_799 import A, B, Z, ROOM, STAR, OUT, RUNS, prepare, observe, _objects

DIR = OUT / "moves"


def program(name, kind, aim, steer, read):
    east = name.startswith("east")
    up = name.endswith("-up")
    shift = (2 if east else 4) if up else 0

    def control(i):
        j = i - shift
        if kind in ("punch", "held", "air-dive"):
            if not east:
                if j < 132:
                    return steer(i)
                if j == 132:
                    return aim(0, B)
                if j == 133:
                    return A, 0, 0
                if j < 280:
                    return aim(32768 if read("forwardVel") >= 0 else 0, B if j == 179 else 0)
                if j < 329:
                    return aim(3520)
                if j == 329:
                    return aim(16384, B)
                j += 33  # The same landing sequence, mirrored on the east corner.
            if j <= 314:
                return steer(i)
            if j < 362:
                return aim(-2012)
            if j == 362:
                return aim(-16384, B)
            # A neutral poll renews B. Only the comparison keeps A down.
            keep = A if kind == "held" else 0
            if j <= 364:
                return keep | (B if j == 364 else 0), 0, 0
            if j <= 375:
                return keep, *aim(4352 if east else -5376)[1:]
            if j == 376:
                return keep | (B if kind == "air-dive" else Z), 0, 0
            return keep, 0, 0

        if east:
            if kind == "dive":
                if j <= 205:
                    return steer(i)
                if j < 278:
                    return aim(0)
                return aim(0 if up else 1024, B if j == 278 else Z if j == 283 else 0)
            turn = (179 if up else 178) if kind == "slide" else 174
            if j <= turn:
                return steer(i)
            start = (213 if up else 212) if kind == "slide" else 203
            press_z = (220 if up else 218) if kind == "slide" else 209
        else:
            if j < 132:
                return steer(i)
            if j == 132:
                return aim(0, B)
            if j == 133 and kind in ("jump", "slide"):
                return A, 0, 0
            start = {"jump": 152, "slide": 149, "dive": 139 if up else 138, "edge": 0}[kind]
            press_z = start + 6
        if kind == "edge":
            return aim(0, Z if read("action") == 0x0100088C else 0)
        button = B if j == start else 0
        if j == press_z or (kind == "slide" and j in (start-1, start)):
            button |= Z
        return aim(0, button)

    last = {"jump": 254 if east else 204, "slide": 266 if east else 204,
            "dive": 335 if east else 195, "punch": 430, "held": 430,
            "air-dive": 430, "edge": 280 if east else 212}[kind]
    return control, last + shift


def run(name, kinds):
    g, faces, prefix, aim, steer = prepare(name)
    sample = RUNS[name][0]
    root = g.save_state()

    def read(key):
        return g.read("gMarioState." + key)

    for kind in kinds:
        g.load_state(root)
        pads = prefix.copy()
        control, last = program(name, kind, aim, steer, read)
        rows = []
        for i in range(last+1):
            if i:
                pad = control(i)
                assert not (pad[0] & A) or (pads[-1][0] & A)
                STAGE["advance"](g, *pad)
                assert g.read("gCurrLevelNum") == 27
                assert not (g.read("gPlayer1Controller.buttonPressed") & A)
                pads.append(pad)
            p = observe(g, faces)
            assert "child" in p["events"] and "pickup" not in p["events"], (name, kind, i, p)
            child = _objects(g).child_hint
            fields = ("oPosX", "oPosY", "oPosZ", "oIntangibleTimer")
            assert tuple(g.read(child + "." + k) for k in fields) == (*STAR, 0)
            d = math.hypot(p["x"] - STAR[0], p["z"] - STAR[2])
            pad = pads[-1]
            rows.append(dict(n=i, sample=sample+i, x=p["x"], y=p["y"], z=p["z"],
                             signed=p["speed"], yaw=p["yaw"], vy=p["vy"], action=p["action"],
                             act="%08x" % p["act"], floor=p["floor"], wall=p["wall"], range=d,
                             buttons=pad[0], sx=pad[1], sy=pad[2]))
        tag = name + "-" + kind
        action = {"jump": "jump kick", "slide": "slide kick", "dive": "dive",
                  "punch": "ground pound", "edge": "ground pound",
                  "held": "jump kick", "air-dive": "dive"}[kind]
        choices = [r for r in rows if r["action"] == action
                   and (kind != "air-dive" or r["n"] > 310)]
        if not choices:
            raise AssertionError((tag, sorted(set(r["action"] for r in rows))))
        best = min(choices, key=lambda r: (-r["y"], r["range"]))
        if kind in ("jump", "slide", "dive"):
            assert best["range"] < 117
            assert best["y"] == (-4442 if kind == "slide" else -4424)
            assert next(r for r in reversed(rows) if r["buttons"] & Z)["action"] == action
        if kind in ("punch", "edge"):
            assert best["range"] > 117
            assert best["y"] == (-4308 if kind == "punch" else -4374)
        if kind in ("punch", "held", "air-dive"):
            stop = next(r for r in rows if r["n"] > 310 and r["vy"] == 26
                        and r["action"] == "freefall land stop")
            follow = rows[stop["n"] + 2]
            assert follow["action"] == ("jump kick" if kind == "held" else "punching")
            if kind != "held":
                assert follow["vy"] == 26 and not (follow["buttons"] & A)
                assert rows[stop["n"] + 3]["action"] == "freefall"
        print(tag, best["n"], best["y"]-ROOM, round(best["range"], 3),
              [(r["n"], r["action"]) for r in rows if r["buttons"] & Z][:5], flush=True)
        with (DIR / (tag + "-data.csv")).open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
        with (DIR / (tag + "-pads.csv")).open("w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["frames", "buttons", "stick_x", "stick_y"])
            w.writerows((1, *pad) for pad in pads + [(pads[-1][0] & A, 0, 0)] * 12)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    DIR.mkdir(parents=True, exist_ok=True)
    for case in ("east-up", "west", "west-up", "east"):
        routes = ["jump", "slide", "dive", "edge"]
        routes.extend(["punch", "held", "air-dive"])
        run(case, routes)
