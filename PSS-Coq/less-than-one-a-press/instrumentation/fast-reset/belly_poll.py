"""Check the 70 stomach-slide arrivals and their next eight JP controller polls.

Run under the project's JP calculator Python with -B, from the PSS root.
Only the action labelled by FLT_EXECUTE_ACTION is sampled at dispatch.
All 'end_*' values are taken *after* the update, including inputs, floor
and health. Object status then cannot rule out an earlier interaction.
No in-course field is assigned. Restore only checkpoints reached in this run.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from belly_inputs import A, HERE, FIELDS, LEADS, SUFFIXES, controls, history, observe, position, prefix, start, tick
from brush_alt784 import origin

BELLY = 0x008C0453
SLIDE = 0x0008
ATTACK = 0x700000
PULSE = 0x4000 | 0x2000 | 0x0008  # B, Z, C-up
FIELDS_AFTER = ("actionTimer", "health", "waterLevel", "squishTimer", "quicksandDepth",
                "flags", "collidedObjInteractTypes", "marioObj.collidedObjInteractTypes",
                "marioObj.oInteractStatus", "floor.type", "floor.flags", "floor.normal.y")


def record(g, mesh, name, arrival, branch, k, pad, source):
    p = observe(g, mesh)
    log = g.frame_log()
    acts = [e["action"] for e in log if e["type"] == "FLT_EXECUTE_ACTION"]
    steps = [(e["stepNum"], e["stepType"]) for e in log if e["type"] == "FLT_BEGIN_MOVEMENT_STEP"]
    assert acts == [BELLY] and p["act"] == BELLY, (name, arrival, k, acts, p)
    assert steps == [(q, 2) for q in range(1, 5)]
    assert "child" in p["events"] and "pickup" not in p["events"]
    assert p["y"] == p["floorHeight"] and p["vy"] == 0
    bits = p["input"]
    pressed = g.read("gPlayer1Controller.buttonPressed")
    assert pressed & PULSE == pad[0] & PULSE
    assert bits & SLIDE and bits & 0x80  # Above slide and A held
    assert not bits & (0x0002 | 0x0004 | 0x0010 | 0x0040 | 0x0400)
    extra = {k: g.read("gMarioState." + k) for k in FIELDS_AFTER}
    assert extra["actionTimer"] == 5 and extra["waterLevel"] == -11000
    assert extra["health"] == 2176 and extra["squishTimer"] == extra["quicksandDepth"] == 0
    assert not extra["flags"] & ATTACK
    assert extra["floor.flags"] == extra["marioObj.collidedObjInteractTypes"] == 0
    assert extra["collidedObjInteractTypes"] == extra["marioObj.oInteractStatus"] == 0
    assert extra["floor.type"] == 0 and extra["floor.normal.y"] < .9998477
    row = dict(suffix=name, arrival=arrival, branch=branch, offset=k, sample=arrival+k,
               source=source, buttons=pad[0], sx=pad[1], sy=pad[2], pressed=pressed,
               dispatch_action=acts[0], ground_quarters=len(steps),
               end_action=p["act"], end_input=bits, end_floor=p["floor"])
    row.update(("end_" + key.replace(".", "_"), v) for key, v in extra.items())
    return row


def follow(g, mesh, name, arrival, pads):
    saved = g.save_state()
    baseline = {}
    for branch in ("continue", "pulse"):
        g.load_state(saved)
        for k in range(1, 9):
            i = arrival+k
            source = "suffix" if i in pads else "neutral"
            buttons, x, y = pads.get(i, (A, 0, 0))
            assert buttons == A
            if branch == "pulse" and k % 2:
                buttons |= PULSE
            pad = (buttons, x, y)
            tick(g, pad)
            row = record(g, mesh, name, arrival, branch, k, pad, source)
            expected = 0x89 if source == "suffix" else 0xA8
            if buttons & PULSE:
                expected |= 0xE000  # B pressed, Z down and Z pressed
            assert row["end_input"] == expected
            movement = position(g, mesh, True)
            if branch == "continue":
                baseline[k] = movement
            else:
                assert baseline[k] == movement, (name, arrival, k, baseline[k], movement)
            yield row
    g.load_state(saved)


def ledge_input(g, mesh, name, arrival, stick):
    """The hypothetical grab's stick may differ from the recorded next input."""
    before = g.save_state()
    for buttons in (A, A | PULSE):
        g.load_state(before)
        pad = (buttons, *stick)
        tick(g, pad)
        row = record(g, mesh, name, arrival, "ledge", 1, pad, "lead")
        assert row["end_floor"] == 1404
        if buttons == A:
            reference = position(g, mesh, True)
        else:
            assert reference == position(g, mesh, True)
    g.load_state(before)
    print("Lead", name, arrival, stick, "same movement and slide on 1404")


def replay():
    with (HERE / "belly_inputs_windows.csv").open(newline="") as f:
        targets = {(r["suffix"], int(r["stomach_sample"])): r for r in csv.DictReader(f)}
    assert len(targets) == 70
    leads = {(name, sample+5): stick for (name, sample), stick in LEADS.items()}
    for line, delay in (("east", 5), ("belly", 0)):
        base = prefix(True) if delay else history("belly")
        branches = {n+delay: names for n, names in SUFFIXES[line].items()}
        g, mesh, saved = origin(base, branches)
        for n, names in branches.items():
            for name in names.split():
                g.load_state(saved[n])
                pads = {i+delay: pad for i, pad in controls(name).items()}
                for i, (sample, pad) in enumerate(pads.items(), n+1):
                    assert i == sample
                    tick(g, pad)
                    if (name, i) not in targets:
                        continue
                    old = targets.pop((name, i))
                    assert tuple(int(old[k]) for k in ("buttons", "sx", "sy")) == pad
                    fields = [*FIELDS, "slideVx", "slideVz", "slideYaw"]
                    assert position(g, mesh, True)[:-1] == tuple(float(old[k]) for k in fields)
                    row = record(g, mesh, name, i, "arrival", 0, pad, "suffix")
                    assert row["end_input"] == 0x89
                    yield row
                    yield from follow(g, mesh, name, i, pads)
                    if (name, i) in leads:
                        ledge_input(g, mesh, name, i, leads.pop((name, i)))
    assert not targets and not leads


def approach(buttons):
    """Track both climbs from the jump kick. Optionally branch one poll at a time."""
    # PSS is entered once for each full history. Never branch from a supplied position.
    masks = (8, 0x2000, 0x2008, 0x4000, 0x4008, 0x6000, 0x6008)
    for line, kick, first in (("183", 4478, 4489), ("204", 4485, 4496),
                              ("belly", 4448, 4459), ("transfer", 4448, 4459)):
        base = prefix(True) if line == "transfer" else history(line)
        g, mesh = start()
        probes = 0
        changed = Counter()
        attack = []
        for n in range(34, max(base) + 1):
            check = buttons and n >= first
            if check:
                before = g.save_state()
            tick(g, base[n])
            if n == 4245:
                assert "box" in observe(g, mesh)["events"]
            if n < kick:
                continue
            p = observe(g, mesh)
            assert "child" in p["events"] and "pickup" not in p["events"]
            if g.read("gMarioState.flags") & ATTACK:
                attack.append(n)
                assert p["action"] == "jump kick"
            if n < first:
                continue
            assert p["act"] == BELLY and p["input"] & SLIDE
            assert not p["input"] & (64 | 1024)
            assert g.read("gMarioState.actionTimer") == min(5, n-first+1)
            assert g.read("gMarioState.health") >= 256 and g.read("gMarioState.waterLevel") == -11000
            for field in ("collidedObjInteractTypes", "marioObj.collidedObjInteractTypes",
                          "marioObj.oInteractStatus"):
                assert not g.read("gMarioState." + field)
            acts = [e["action"] for e in g.frame_log() if e["type"] == "FLT_EXECUTE_ACTION"]
            assert acts == ([0x04000471, BELLY] if n == first else [BELLY])
            if not check:
                continue
            after = g.save_state()
            ref = position(g, mesh, True)
            a, x, y = base[n]
            assert a == A
            for mask in masks:
                g.load_state(before)
                tick(g, (a | mask, x, y))
                assert g.read("gPlayer1Controller.buttonPressed") & PULSE == mask
                probes += 1
                other = observe(g, mesh)
                steps = [e["action"] for e in g.frame_log() if e["type"] == "FLT_EXECUTE_ACTION"]
                if steps != acts or other["act"] != BELLY:
                    key = ("action", mask, tuple(steps), other["action"])
                elif ref != position(g, mesh, True):
                    key = ("movement", mask)
                else:
                    continue
                if not changed[key]:
                    print(line, n, key)
                changed[key] += 1
            g.load_state(after)
        assert attack == list(range(kick+1, kick+9))
        assert not changed, (line, changed)
        print(line, "last attack", attack[-1], "stomach", first, max(base),
              "samples", max(base)-first+1, "probes", probes, "changed", sum(changed.values()), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--approach", action="store_true", help="check the four continuous climbs")
    ap.add_argument("--buttons", action="store_true", help="try seven one-poll button changes at every sample of all four climbs")
    ap.add_argument("--rows", type=Path, help="optional CSV of all sampled updates")
    args = ap.parse_args()
    if args.approach or args.buttons:
        approach(args.buttons)
        return
    rows = list(replay())
    for branch, count in (("arrival", 70), ("continue", 560), ("pulse", 560)):
        subset = [r for r in rows if r["branch"] == branch]
        assert len(subset) == count
        print(branch, count, "samples", count*4, "ground quarters")
        for field in ("source", "dispatch_action", "end_input", "end_floor", "end_actionTimer",
                      "end_waterLevel", "end_health", "end_floor_flags", "end_marioObj_collidedObjInteractTypes"):
            print(field, dict(Counter(r[field] for r in subset)))
    print("560 matched movement and wall comparisons, with 280 fresh B + Z + C-up presses")
    if args.rows:
        with args.rows.open("w", newline="") as f:
            out = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
            out.writeheader()
            out.writerows(rows)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
