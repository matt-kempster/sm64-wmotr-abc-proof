"""Prepared JP experiments. Requires the private input movie. See short1191.md."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controller_observe import observe
from controller_starts import begin, tick, CENTER


def verify(movie, held):
    game, surfaces, pad = begin(movie, held, "fast-5057")
    for t in range(3629, 3671):
        tick(game, CENTER, held)
        if t == 3629:
            game.write("gMarioState.faceAngle[1]", 1130)
    ref = observe(game, surfaces)
    assert ref["floor"] == 1502 and ref["yaw"] == 19774
    assert abs(ref["speed"] - 320.780701) < .00001
    save = game.save_state()

    def prepare(x, y, z, speed, yaw, floor):
        game.load_state(save)
        game.write("gMarioState.pos", [x, y, z])
        game.write("gMarioState.floorHeight", y)
        if floor != ref["floor"]:
            address = next(a for a, i in surfaces.items() if i == floor)
            game.write("gMarioState.floor", address)
        game.write("gMarioState.forwardVel", speed)
        if yaw != ref["yaw"]:
            game.write("gMarioState.faceAngle[1]", yaw)

    def play(correct, adjust):
        events, states = {}, {}
        for t in range(3671, 3854 if correct else 3684):
            stick = pad(t + 2 if correct else t)
            if adjust and t == 3685:
                stick = (0, 78, -78)
            tick(game, stick, held)
            p = states[t] = observe(game, surfaces)
            if correct and t == 3673:
                game.write("gMarioState.faceAngle[1]", -7408)
            for tag in p["events"]:
                events.setdefault(tag, t)
        assert states[3671]["wall"] == 1191
        return events, states

    for z, y in [(-6109, -2320.91089), (-6108, -2320.94824)]:
        for adjust in (False, True):
            prepare(1385, y, z, ref["speed"] - 2, ref["yaw"], 1502)
            events, states = play(True, adjust)
            assert states[3671]["pushes"] == [1190, 1191]
            assert states[3671]["yaw"] == -32044
            assert states[3674]["wall"] == 1189 and states[3674]["yaw"] == -14242
            assert states[3678]["pushes"] == [903, 1034]
            assert states[3680]["floor"] == 1033
            print("corrected", held, z, adjust, events)
            assert events["pair"] == 3678
            if held and adjust:
                assert (events["box"], events["child"], events["pickup"]) == (3739, 3748, 3851)
            else:
                assert "box" not in events and "pickup" not in events

    for case in [(1532, -2304.84253, -5930, -ref["speed"], -5166, 1507),
                 (1521, -2306.07129, -5945, -395, -4422, 1507)]:
        prepare(*case)
        events, states = play(False, False)
        assert [states[t]["wall"] for t in (3674, 3677)] == [1037, 1190]
        if case[3] == -395:
            assert states[3680]["pushes"] == [903, 1038]
            assert states[3682]["floor"] == 1032 and events["pair"] == 3680
        else:
            assert [states[t]["wall"] for t in (3680, 3683)] == [1037, 1190]
            assert states[3683]["yaw"] == -13988 and "pair" not in events
        print("coast", held, case[3], events)


if __name__ == "__main__":
    for inherited in (True, False):
        verify(Path(sys.argv[1]), inherited)
