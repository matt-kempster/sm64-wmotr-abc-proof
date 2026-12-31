"""Shift the approach to the first 1067 contact using raw JP controller inputs."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from climb_continuous import CREST, observe, read_csv, start, tick, verify_stream
from climb_retreat import sticks


def approach():
    stream = read_csv(Path("build/climb-continuous.csv"))
    verify_stream(stream)
    g, faces = start()
    table = sticks(g)
    read = lambda k: g.read("gMarioState." + k)

    def aim(offset):
        return table[(read("slideYaw") + offset - read("area.camera.yaw")) % 65536]

    for i in range(34, 6551):
        tick(g, stream[i])
        if i == 4245:
            assert "box" in observe(g, faces)["events"]
        if 6408 <= i <= 6549:
            p = observe(g, faces)
            assert p["action"] == "butt slide" and p["floor"] == 1404
            if i % 2:
                assert p["yaw"] == 16099 and p["wall"] == 784 and p["pushes"]
            else:
                assert p["yaw"] == 15587 and p["wall"] is None and not p["pushes"]
    assert "child" in observe(g, faces)["events"]
    checkpoint = g.save_state()
    for i in range(6551, 6705):
        tick(g, stream[i])
        p = observe(g, faces)
        assert "child" in p["events"] and "pickup" not in p["events"]
        if i <= 6698:
            assert p["wall"] in (783, 784) and p["pushes"]
    assert p["floor"] == 1412 and p["y"] == CREST
    print("East replay", i, p["y"], "gain", p["y"] + 4587)
    counts = Counter()
    maxima = {}
    groups = Counter()
    for change in range(6551, 6684):
        g.load_state(checkpoint)
        # Vary how long the first stick is held, through the 784/783 seam.
        for i in range(6551, 6683):
            tick(g, stream[6551 if i < change else 6585])
            if faces.get(read("wall")) not in (783, 784):
                break
        else:
            counts["through_6682"] += 1
            base = g.save_state()
            for fast in range(17):
                g.load_state(base)
                # Change the forward component during the 16 facing corrections.
                for i in range(6683, 6699):
                    tick(g, aim(-11620) if i < 6683 + fast else stream[i])
                    if faces.get(read("wall")) != 783:
                        break
                else:
                    counts["through_6698"] += 1
                    bend = g.save_state()
                    for turn in [None, *range(-32768, 32768, 1024)]:
                        g.load_state(bend)
                        pad = stream[6699] if turn is None else aim(turn)
                        tick(g, pad)
                        seen = tuple(observe(g, faces)["pushes"])
                        reports = faces.get(read("wall")) == 1067
                        groups[(seen, reports)] += 1
                        high = (-1e5,)
                        for n in range(6700, 6707):
                            tick(g, stream[n])
                            x, y, z = read("pos")
                            high = max(high, (y, -z, x, n))
                        counts["trials"] += 1
                        counts["equal"] += int(high[0] == CREST)
                        counts["higher"] += int(high[0] > CREST)
                        if high > maxima.get((seen, reports), ((-1e5,),))[0]:
                            maxima[(seen, reports)] = high, change, fast, pad

    print(counts)
    assert counts == Counter(through_6682=31, through_6698=527, trials=34255,
                             equal=587, higher=0)
    for k, v in groups.items():
        print(k, v, maxima[k])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    approach()
