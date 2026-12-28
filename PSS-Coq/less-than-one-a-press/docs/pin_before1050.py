"""Enumerate yaw paths, relaxing position, height, speed and wall ordering.
One reflection flips speed sign. Non-turning contacts do not change yaw.
Run with python -B pin_before1050.py in docs. No controller access implied.
"""
from charge_sites import EXTENTS, MESH, SIN, WALLS, wrap, yaw


def near(i):
    (x0, x1), _, (z0, z1) = EXTENTS[i]
    return 1150 <= x1 and x0 <= 2500 and -4697 <= z1 and z0 <= -1300


def normal(i):
    return yaw(MESH[i][0], MESH[i][2])


def passes(n, a):
    return not 10922 <= abs(wrap(n-a)) <= 21845


def bend(a):
    for i in (1193, 1186):
        n = normal(i)
        if not passes(n, a):
            return None
        a = wrap(2*n-a)
    return a


def positive_west_down(a):
    k = (a % 65536) // 16
    return SIN[k] < 0 and SIN[(k + 1024) % 4096] < 0


def first(starts, normals, negative, expected):
    # Collapse identical yaws at a fixed depth. The inverse of a reflection
    # is unique given the normal, so the layers also recover a witness.
    layers = [starts]
    goals = dict(southwest=positive_west_down, pin=lambda y: -24544 <= y <= -24529)
    counts = {}
    for k in range(max(expected)+1):
        if k % 2 == int(negative):
            for name, test in list(goals.items()):
                a = next((h for h in sorted(layers[k]) if test(h)), None)
                if a is None:
                    continue
                path = []
                y = a
                for prior in reversed(layers[:-1]):
                    n, a = next((n, wrap(2*n-a)) for n in normals
                                if wrap(2*n-a) in prior and passes(n, wrap(2*n-a)))
                    path.append(normals[n])
                print(name, k, 'turns from', a, 'to', y, 'via', path[::-1])
                counts[name] = k
                del goals[name]
        if not goals:
            break
        layers.append({wrap(2*n-a) for a in layers[k] for n in normals if passes(n, a)})
    assert (counts['southwest'], counts['pin']) == expected


if __name__ == '__main__':
    region = [i for i in sorted(WALLS) if near(i)]
    normals = {}
    for i in region:
        normals.setdefault(normal(i), i)
    assert len(region) == 58 and len(normals) == 12
    assert all(n % 32768 <= 102 or 16384 <= n % 32768 <= 16984 for n in normals)
    print('normal to representative wall', normals)
    assert bend(23983) == -5539
    for negative, incoming, bounds in [(False, range(16384, 32768), (-8973, -5137)),
                                       (True, range(-16384, 0), (23796, 27632))]:
        starts = {bend(h) for h in incoming} - {None}
        assert starts == set(range(bounds[0], bounds[1]+1))
        print('negative' if negative else 'positive', 'exit from 1186', bounds)
        first(starts, normals, negative, (1, 1) if negative else (14, 26))
    print('recorded positive exit')
    first({-5539}, normals, False, (20, 32))
