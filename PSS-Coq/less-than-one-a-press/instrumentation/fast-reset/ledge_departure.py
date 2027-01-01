"""Which actions can start a rail catch on the return from the box?

Use both generated PSS maps, with exact integer supports on whole triangles.
No replay input, savestate or supplied Mario state. Optional source-text checks
are a guard against a stale action inventory, not a C execution proof.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "docs"))
from wall_geometry import _normal, read_mesh

ROAD = (1389, *range(1404, 1431), 1585)
RAILS = (981, 982, 983, 984, 1131, 1133, 1125, 1132)
DEATH = (1652, 1653)
PLANE_ERROR = Q(1, 8)  # RoadPoll.heights, for each passing integer cell


def upward(face):
    x, y, z = _normal(face[4])
    return y > 0 and 10000*y*y > x*x + y*y + z*z


def support(face, direction):
    values = [sum(a*b for a, b in zip(v, direction)) for v in face[4]]
    return min(values), max(values)


def coefficients(mesh, live):
    """Upper bounds on q_old - q_new for every ordered road to live pair.

    For projected cells differing by at most r per axis,
        b * (q_old - q_new) <= max_old L - min_new L + r*(|a|+|c|)
    where L = ax + by + cz, b > 0. Each bound holds independently.
    Check the two horizontal axes separately for disjoint projections.
    """
    axes = ((1, 0, 0), (0, 0, 1))
    directions = [(0, 1, 0)] + [_normal(mesh[i][4]) for i in ROAD]
    bounds = {i: [support(mesh[i], d) for d in (*axes, *directions)]
              for i in live}
    for old in ROAD:
        for new in live:
            a, b = bounds[old], bounds[new]
            gap = max(max(u-t, s-v, 0) for (u, v), (s, t) in zip(a[:2], b[:2]))
            if gap > 600:
                continue
            lines = [(hi-lo, abs(x)+abs(z), y)
                     for (x, y, z), (_, hi), (lo, _) in zip(directions, a[2:], b[2:])]
            yield old, new, gap, lines


def ground(mesh, live):
    lines = list(coefficients(mesh, live))
    print("ground r | returned Y drop at most | limiting pair | prospective floors")
    for r in (26, 129, 258, 287, 288, 368, 369, 600):
        drops = {(a, b): min(Q(v+s*r, k) for v, s, k in constraints)
                 for a, b, gap, constraints in lines if gap <= r}
        pair = max(drops, key=drops.get)
        limit = drops[pair] + 2*PLANE_ERROR
        # For negative queried Y, truncation helps by less than one.
        # Add the 78-unit buffer plus both plane errors and round out to 80.
        candidates = {b for (a, b), value in drops.items() if value >= -80}
        assert all(0.967 < mesh[i][1] < 0.9995 for i in candidates)
        if r == 368:
            assert len(candidates) == 61
            print("normal.y range", min(mesh[i][1] for i in candidates),
                  max(mesh[i][1] for i in candidates))
        if r <= 287:
            assert limit < Q(7791, 100)  # reverse the ordered pair for rises
        if r <= 368:
            assert limit < Q(9983, 100)
        if r == 600:
            assert limit < 157
        print(r, limit, pair, len(candidates))


def timer(mesh, live):
    """Upper bound the vertical gap from *any* live floor to the rail.

    On timer conversion Y exceeds its support by >500. At grab, Y is
    >100 below the rail. Allow 1 unit total for both returned floor errors
    and the subtractions. Grant 76 units of vertical loss per update.
    """
    d = (0, 1000, 95)
    floor_min = min(support(mesh[i], d)[0] for i in live)
    tops = {i: support(mesh[i], d)[1] for i in RAILS}
    assert floor_min == -4202910 and max(tops.values()) == -3995295
    print("timer floor minimum", floor_min)
    print("rail | maximum | minimum integer Z_poll - Z_hand, updates 1..6")
    for rail, top in tops.items():
        required = [(1000*(599 - 76*n) - top + floor_min)//95 + 1
                    for n in range(1, 7)]
        assert required[0] >= 3320 and required[3] >= 920
        print(rail, top, *required)


def actions(path):
    """Textual inventory only. Preconditions and call order are in the report."""
    source = (path / "mario_actions_airborne.c").read_text(encoding="utf8")
    bodies = dict(re.findall(r"^s32 act_(\w+)\(struct MarioState \*m\) \{(.*?)^\}",
                             source, re.M | re.S))
    grab = "AIR_STEP_CHECK_LEDGE_GRAB"
    enabled = {name for name, body in bodies.items() if grab in body}
    assert enabled == {"jump", "double_jump", "freefall", "hold_jump",
                       "hold_freefall", "side_flip", "wall_kick_air",
                       "long_jump", "water_jump", "top_of_pole_jump"}
    assert len(enabled) == source.count(grab)
    for name in ("jump_kick", "dive", "backward_rollout", "forward_rollout",
                 "butt_slide_air", "hold_butt_slide_air", "slide_kick"):
        assert "perform_air_step(m, 0)" in bodies[name]
    for name in ("butt_slide_air", "hold_butt_slide_air", "slide_kick"):
        assert "30 && m->pos[1] - m->floorHeight > 500.0f" in bodies[name]
    print("air handlers with ledge flag", *sorted(enabled))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--game", type=Path, help="optional SM64 src/game directory")
    args = parser.parse_args()
    mesh = read_mesh()
    live = [i for i, f in mesh.items() if upward(f) and i not in DEATH]
    assert len(live) == 465 and set(ROAD+RAILS) <= set(live)
    assert all(-4600 <= v[1] < -3000 for i in ROAD for v in mesh[i][4])
    assert min(mesh[i][4][0][1] for i in ROAD) > max(mesh[i][4][0][1] for i in DEATH)
    print("road faces", len(ROAD), "live faces", len(live), "pairs", len(ROAD)*len(live))
    ground(mesh, live)
    timer(mesh, live)
    if args.game:
        actions(args.game)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
