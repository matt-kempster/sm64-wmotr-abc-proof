"""Check the four road sections on the uninterrupted return to 1044."""
import math
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BUDGET = runpy.run_path(str(HERE.parent / "pre-1186/budget.py"))
# This check verifies the section limits, including the last Z <= -5640.
PREVIOUS = BUDGET["length_bound"]()
OLD_END = (2050, -4647.66943359375)
LAST_GATE = (0, -5640)
BEFORE = (1571.852783203125, -4239.052734375)
REACHED = (1588.897216796875, -4239.7958984375)
AFTER = (1480.072998046875, -4360.9228515625)
SPEED = 346.845001220703125
MOUTH = 377.082489013671875


def budget(endpoint, speed):
    # The projection test is unchanged at the three prior gates. At the
    # final gate the incoming Z direction is negative and outgoing positive,
    # so the coefficient for the Z <= -5640 constraint is still negative.
    assert endpoint[1] > LAST_GATE[1] and endpoint[0] > 0
    distance = PREVIOUS - math.dist(LAST_GATE, OLD_END) + math.dist(LAST_GATE, endpoint)
    n = 1
    while n * speed + n * (n - 1) / 2 < distance:
        n += 1
    remaining = distance - (4067 + 1778)
    turns = 1
    while turns * speed + turns * (turns - 1) / 2 < remaining:
        turns += 1
    count = math.floor(MOUTH - speed) + 1
    nominal = count * MOUTH - count * (count - 1) / 2
    print("Endpoint, distance, updates, mouth speed, first bend speed, shortfall at recorded speed",
          endpoint, distance, n, speed + n - 1, speed + turns - 1, distance - nominal)
    assert n == 41 and turns == 26 and nominal < distance


if __name__ == "__main__":
    budget(BEFORE, SPEED)
    budget(REACHED, SPEED)
    budget(AFTER, SPEED - 1)
