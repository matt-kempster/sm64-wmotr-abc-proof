"""Test alternative facing yaw at the reached pre-1044 sample, using the recorded speed."""
import argparse
from pathlib import Path
import runpy


def sweep(game, advance):
    start = game.save_state()
    counts = [0] * 5
    last_yaws = []
    goal = {1: 1044, 4: 1186, 7: 1041, 10: 1189}
    for yaw in range(-32768, 32768):
        game.load_state(start)
        game.write("gMarioState.faceAngle[1]", yaw)
        for tick in range(1, 14):
            advance()
            if tick in goal:
                pushes = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
                if not pushes or pushes[-1]["surface"] + 683 != goal[tick]:
                    break
                # Ignore contacts which did not actually reverse the sign.
                if (game.read("gMarioState.forwardVel") < 0) != (tick in (1, 7)):
                    break
                counts[(tick - 1) // 3] += 1
            if tick == 10:
                last_yaws.append(yaw)
            if tick == 13:
                events = [e for e in game.frame_log() if e["type"] == "FLT_WALL_PUSH"]
                if ([e["surface"] for e in events] == [220, 351] and events[0]["to"] == events[1]["from"]
                        and game.read("gMarioState.action") == 0x0100088C):
                    counts[4] += 1
    print("Counts after the ordered 1044, 1186, 1041, 1189 and T11 checks:", counts)
    print("First and last four-contact yaws:", last_yaws[:2], last_yaws[-2:])
    assert counts == [8626, 2480, 1201, 913, 0]
    assert last_yaws == list(range(-20032, -19119))
    game.load_state(start)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("held_movie", type=Path)
    args = parser.parse_args()
    tools = runpy.run_path(str(Path(__file__).with_name("west-replay.py")))
    game, advance, _ = tools["approach"](args.held_movie, "before")
    sweep(game, advance)
