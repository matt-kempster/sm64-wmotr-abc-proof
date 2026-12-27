"""Turn limits at the left post, using only the generated JP and US tables.

The inexpensive X+Z screen does not assign a stick or claim a route.
Real forward speed, heading and partial contact times can only restrict
the flight further if its hypotheses hold. See ArchBudget and ArchExit.
"""
from wall_geometry import read_sines

FIRST, LAST = -25080, -24069
K = 513
SCALE = 2**34
MINIMUM_Z = 5400
WEST_EDGE = -6800


def projection(max_turns):
    s = read_sines()
    xz = []
    for i in range(4096):
        a, c = s[i], s[(i + 1024) % 4096]
        assert (a * SCALE).is_integer() and (c * SCALE).is_integer()
        xz.append(int(a * SCALE) + int(c * SCALE))
    result = []
    for n in range(max_turns + 1):
        lo, hi = (FIRST - K*n) // 16, (LAST + K*n) // 16
        peak = max(xz[k % 4096] for k in range(lo, hi + 1))
        result.append(-((-1000 * peak) // SCALE))
    return result


def upper(factors, q, low, high=274, steps=73):
    # Units are 1/100000 of X+Z. Round the sideways coefficient
    # up to 1.415. Grant the sideways term on every update.
    total = 0
    for i in range(1, steps + 1):
        g = factors[min(i, q)]
        speed = max(0, low*100 - 286*i) if g < 0 else high*100 + 16*i
        total += g*speed + 1415000
        if i >= 20:
            yield total, i


def report():
    f = projection(40)
    print("Upper bounds on 1000*(sine+cosine), index = update")
    print(f[:35])
    print("minV  turns  max(X+Z change) at step  correction needed from X+Z=0")
    for lo, q in [(160, 30), (170, 30), (180, 31), (200, 32), (230, 33),
                  (260, 34), (260, 35), (260, 36)]:
        value, frame = max(upper(f, q, lo))
        print(f"{lo:4d} {q:5d} {value/100000:16.5f} {frame:8d} "
              f"{WEST_EDGE+MINIMUM_Z - value/100000:18.5f}")


if __name__ == "__main__":
    report()
