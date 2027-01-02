"""Check a JP controller reposition on 982, charge and release.

Run in the PSS project with the Wafel Python. Use the previous pass.csv input
archive, with A already held at the normal spawn. Each branch starts from boot.
"""
from pathlib import Path
from hashlib import sha256
from struct import pack, iter_unpack
import argparse
import csv
import math
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from wall_carry import JP, tick, load_inputs, observe

A = 32768
DIGEST = '7d6021aee57ff636bc5a2a611779cea13eeee23f40b3cde545218ba4bd861588'


def stream():
    original, archived = load_inputs('pass')
    pads = {n: p for n, p in original.items() if n <= 906}
    with (HERE / 'wall_charge.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            i = int(row['first_sample'])
            assert i == 34 + len(pads)
            for n, xy in enumerate(iter_unpack('bb', bytes.fromhex(row['stick_pairs_hex'])), i):
                pads[n] = (A, *xy)
    assert list(pads) == list(range(34, 4057))
    assert sha256(b''.join(pack('>Hbb', *p) for p in pads.values())).hexdigest() == DIGEST
    return pads, original, archived


def run(changes, stop, *, verbose=True):
    pads, original, archive = stream()
    for n in range(4057, stop + 1):
        pads[n] = original[n-472]
    for n, p in changes.items():
        assert 4050 <= n <= stop and p[0] & A
        pads[n] = p
    g = JP['boot']()
    faces = {g.address(f"sSurfacePool[{i}]"):
             683 + i + sum(i >= cut for cut in (968, 970, 972, 974, 1094))
             for i in range(1126)}
    events = []
    out = {}
    for n, pad in pads.items():
        if n > stop:
            break
        tick(g, pad)
        if n <= 906:
            assert tuple(g.read("gMarioState.pos")) == tuple(float(archive[n][k]) for k in ('x', 'y', 'z'))
            assert g.read("gMarioState.action") == int(archive[n]['action'], 16)
        p = observe(g, faces)
        assert pad[0] & A and not g.read("gPlayer1Controller.buttonPressed") & A
        assert not {'box', 'child', 'pickup'}.intersection(p['events'])
        p['sx'], p['sz'] = (g.read('gMarioState.slideVel' + k) for k in ('X', 'Z'))
        p['slide'] = g.read('gMarioState.slideYaw')
        out[n] = p
        if n < 905:
            continue
        if n <= 1167:
            assert p['floor'] in (981, 982) and p['action'] == 'stomach slide'
            if p['wall'] == 768:
                events.append(n)
        elif n < 4050:
            assert p['y'] == -3925.2431640625 and p['z'] == -1828.
            assert (p['floor'], p['action']) == ((982, 'freefall land') if n % 2 else (1653, 'freefall'))
        if verbose and (n in (905, 906, 1073, 1168, 1169, 1170, 4050)
                        or (events and n == events[-1]) or 4052 <= n <= 4059):
            show(n, p)
    assert events == [916, 967, 1000, 1023, 1040, 1053, 1063, 1071, 1078, 1084,
                      1090, 1096, 1102, 1108, 1114, 1120, 1126, 1133, 1140, 1147, 1154, 1161]
    assert all(math.isclose(math.hypot(out[n]["sx"], out[n]["sz"]), 4, abs_tol=1e-6)
               for n in events if n >= 1071)
    assert all(out[n]["x"] >= out[n-1]["x"] for n in range(1074, 1169))
    if verbose:
        print('Contacts', events, 'count', len(events))
        for milestone in (42.899, 290, 333, 400):
            n = next(n for n,p in out.items() if n >= 1168 and p['speed'] <= -milestone)
            show(n, out[n])
    return pads, out


def show(n, p):
    print(n, p['action'], p['floor'], p['wall'], p['yaw'], p['slide'], p['cam'],
          *(round(p[k], 6) for k in ('x', 'y', 'z', 'speed', 'sx', 'sz')))


def approach(x, x2):
    changes = {n: (A, x if n <= 4067 else x2, -128) for n in range(4057, 4071)}
    pads, out = run(changes, 4220, verbose=False)
    def closest(target):
        return min((math.dist((p['x'], p['z']), target), n) for n,p in out.items() if n >= 4100)
    d, n = closest((919, -5600))
    e, m = closest((680.34, -5775.43))
    print(x, x2, out[4071]['pushes'], 'T11', round(d,6), n,
          '1033', round(e,6), m, flush=True)
    return pads, out, d, n


def check_movie(pads, out, export):
    root = JP["CAPTURES"] / "near-film"
    path = root / "wall-charge-pads.csv"
    rows = [(1, *pad) for pad in pads.values()] + [(5, A, 0, 0)]
    if export:
        with path.open('x', newline='') as fh:
            w = csv.writer(fh)
            w.writerow(('frames','buttons','stick_x','stick_y'))
            w.writerows(rows)
        return
    assert [tuple(map(int, r.values())) for r in JP['rows'](path)] == rows
    folder = root / "check-wall-charge"
    log = (folder / "play.log").read_text(errors="replace")
    assert "Rom closed." in log and "R4300 emulator finished." in log
    assert "Captured screenshot for frame 4645." in log
    states = JP['rows'](folder / 'states.csv')
    assert len(states) == 42 + len(out) == 4229
    JP['compare'](states[41], dict(action="0c400201", speed=0, x=5632, y=6144,
                                 z=-5631, floor_y=6144, face_yaw=-16384), 41)
    for n,p in out.items():
        assert int(states[n+8]['tick']) == n+8
        state = dict(action=f"{p['act']:08x}", speed=p['speed'], x=p['x'],
                     y=p['y'], z=p['z'], floor_y=p['floorHeight'], face_yaw=p['yaw'])
        JP['compare'](states[n+8], state, n)
    print("JP matched", len(out), "samples, 34 through 4220")


def main():
    if not __debug__:
        raise SystemExit("Leave assertions enabled to check the controller run")
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--export', action='store_true')
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--grid', action='store_true')
    args = parser.parse_args()
    if args.grid:
        near = []
        for x in range(-18, -23, -1):
            for x2 in range(-15, -31, -3):
                _, out, d, n = approach(x, x2)
                if d < 300:
                    near.append((x, x2, n))
        assert near == [(-20,-24,4164), (-21,-21,4164)]
        return
    pads, out, d, n = approach(-21, -21)
    assert sha256(b''.join(pack('>Hbb', *p) for p in pads.values())).hexdigest() == (
        'dfe82fd73efc1617e188cbcbc421c118b977861b90134dafa0123f781d99bc4b')
    assert n == 4164 and abs(d - 125.670656) < 1e-6
    assert out[4071]["pushes"] == [695, 780] and out[n]["floor"] == 1511
    assert out[n]["action"] == "decelerating" and out[n]["yaw"] == -2512
    for i,p in out.items():
        if i in (4057,4071,4158,4164,4165) or (4100 <= i < 4164 and p["wall"]):
            show(i,p)
    if args.export or args.check:
        return check_movie(pads, out, args.export)
    _, copied = run({}, 4071, verbose=False)
    assert copied[4071]['pushes'] == [695,695] and copied[4071]['speed'] == 0
    pads, out = run({4057: (A, -8, -128)}, 4057)
    assert out[4056]["speed"] == -400.8634948730469
    assert out[4057]["speed"] == -400.0132751464844
    assert not out[4057]["pushes"] and out[4057]["action"] == "freefall"


if __name__ == "__main__":
    main()
