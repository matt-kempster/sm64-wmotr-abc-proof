"""Vary the delayed turn across the lower straight on continuous JP inputs."""
import sys
from pathlib import Path
from math import hypot

sys.path.insert(0, str(Path(__file__).resolve().parent))
import climb_retreat as climb
from climb_continuous import CREST, read_csv, tick, verify_stream


def delayed(pads):
    g, faces, roots = climb.roots(pads, [6408, 6500, 6600, 6704])
    tab = climb.sticks(g)
    read = lambda k: g.read("gMarioState." + k)

    def go(d):
        pad = tab[(read("slideYaw") + d - read("area.camera.yaw")) % 65536]
        tick(g, pad)
        return pad

    def record(tag, score, raw):
        if tag not in best or score > best[tag][0]:
            state = (read("pos"), read("slideYaw"), read("faceAngle[1]"),
                     read("slideVelX"), read("slideVelZ"), faces.get(read("wall")))
            best[tag] = score, n, raw, state

    best = {}
    cnt = dict(west=0, hit=0, returns=0, east=0, perpendicular=0,
               near_east=0, uphill_samples=0, record=0, overshoot=0, aligned=0)
    for n, root in roots.items():
        g.load_state(root)
        coast = []
        for delay in range(1, 81):
            coast.append(go(-6000 if delay <= 8 else 0))
            if delay < 10 or delay % 2:
                continue
            wait = g.save_state()
            for turn in range(-16384, -2047, 256):
                cnt["west"] += 1
                g.load_state(wait)
                west = []
                for _ in range(110):
                    west.append(go(turn))
                    if read("pos")[1] > CREST:
                        cnt["record"] += 1
                        record("peak", read("pos")[1], coast + west)
                    if read("pos")[2] >= 3900 or read("action") != 0x00840452:
                        break
                    if faces.get(read("wall")) not in (772, 779):
                        continue
                    cnt["hit"] += 1
                    if read("slideVelX") < 15 or read("pos")[2] > 3300:
                        break
                    rebound = g.save_state()
                    for d in (8192, 12288, 16384):
                        cnt["returns"] += 1
                        g.load_state(rebound)
                        east = []
                        arrived = False
                        while len(east) < 85:
                            east.append(go(d))
                            x, y, z = read("pos")
                            if y > CREST:
                                cnt["record"] += 1
                                record("peak", y, coast + west + east)
                            if z >= 4000 or read("action") != 0x00840452:
                                break
                            side = faces.get(read("wall")) in (770, 783, 784)
                            # Before a first perpendicular angle of +16272, the
                            # previous facing must already be -112. Test the
                            # overshoot alternative throughout the crossing.
                            prev = read("slideYaw")
                            if 16791 <= prev <= 24576 and read("slideVelX") >= 21:
                                cnt["overshoot"] += 1
                                miss = abs(climb.wrap(read("faceAngle[1]") + 112))
                                if not miss:
                                    cnt["aligned"] += 1
                                record("overshoot", -miss, coast + west + east)
                            if not side:
                                if arrived:
                                    break
                                continue
                            if not arrived:
                                arrived = True
                                cnt["east"] += 1
                            vx, vz = read("slideVelX"), read("slideVelZ")
                            if vx <= 0:
                                break
                            if hypot(vx, vz) < 21:
                                continue
                            yaw, face = read("slideYaw"), read("faceAngle[1]")
                            err = abs(climb.wrap(face - yaw + 16384))
                            if err == 0:
                                cnt["perpendicular"] += 1
                                record("exact", y, coast + west + east)
                            if 15872 <= yaw <= 16384:
                                cnt["near_east"] += 1
                                record("late", -err, coast + west + east)
                            if vz < 0:
                                cnt["uphill_samples"] += 1
                                record("turned", -err, coast + west + east)
                    break
            g.load_state(wait)
        print(n, cnt, flush=True)
    return best


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to validate replays")
    stream = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(stream)
    for key, data in delayed(stream).items():
        print(key, data[0])
        climb.confirm(key, data, stream)
