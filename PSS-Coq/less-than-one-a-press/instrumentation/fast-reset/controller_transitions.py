"""Bounded, controller-only alternatives to an existing JP input schedule."""
from collections import Counter
from controller_starts import B, Z, UP, CENTER, MOVE

MAX_WINDOWS = 8
AIM = (-34, -128)
# Compare actual motion separately from action, input bits and camera flags.
MOTION = ("x", "y", "z", "vx", "vy", "vz", "speed", "yaw", "floor", "pushes")


def original_alternatives(pad):
    """Return named pad sequences. No action, facing or A bit is assigned."""
    _, x, y = pad
    yield "Neutral threshold", "7", [(0, 7, 0), (0, *AIM)]
    yield "Neutral threshold", "8", [(0, 8, 0), (0, *AIM)]
    yield "C-up timing", "early", [(UP, *AIM), (0, *AIM), (0, -120, 0), CENTER]
    yield "C-up timing", "omit C-up", [(0, x, y), CENTER, MOVE]
    yield "Kick or punch", "aimed", [(B | UP, *AIM), MOVE, CENTER, CENTER]
    yield "Kick or punch", "original stick", [(B | UP, x, y), MOVE, CENTER, CENTER]
    yield "Additional kick", "flat lip", [(0, 12, -18), (B, -120, 0), CENTER]
    yield "Additional kick", "after landing", [(B, x, y), MOVE, CENTER]
    for dx in (-120, 120):
        side = str(dx)
        steer = (0, dx, 0)
        yield "Walk and slide", side, [steer, CENTER]
        yield "Delayed C-up", side, [(0, *AIM), (UP, *AIM), steer, CENTER]
        yield "Braking", side, [(Z | UP, -35, -104), CENTER, steer, CENTER]
        yield "Braking with B", side, [(Z | UP, -35, -104), CENTER, (B, dx, 0), CENTER]
        yield "B steering", side, [(B, dx, 0), steer, CENTER]
        yield "Z steering", side, [(Z, dx, 0), steer, CENTER]
        yield "Camera turn", side, [(2 if dx < 0 else 1, x, y), steer, (UP, dx, 0), MOVE]
        yield "Sustained stick", side, [steer] * 4


# Preserve the earlier 24-way comparisons in the archived studies.
ORIGINAL_WIDTH = len(list(original_alternatives(CENTER)))


def alternatives(pad):
    """Current search menu, including first-slide redirection and rollout timing."""
    yield from original_alternatives(pad)
    dive, released = (B, 0, 127), (0, 0, 127)
    yield "Dive rollout", "immediate", [dive, released, dive, released]
    yield "Dive rollout", "steer left", [dive, released, (0, -124, 18), dive]
    yield "Dive rollout", "steer right", [dive, released, (0, 124, 18), dive]
    yield "Crouch redirect", "brake", [(Z | UP, -100, -3), CENTER, CENTER, CENTER]
    yield "Crouch redirect", "immediate B", [(Z | UP, -100, -3), (B, 0, 0), CENTER, CENTER]
    yield "Crouch redirect", "west B", [(Z | UP, -97, -126), (B, 0, 0), CENTER, CENTER]


WIDTH = len(list(alternatives(CENTER)))


def windows(path, q):
    """One-based input indices. Explicit windows may include shorter tails."""
    last = len(path)
    if q["starts"]:
        return [i for i in q["starts"] if i <= last]
    if not last:
        return []
    # Prefer a full four-poll observation, including at the end of short jobs.
    end = min(q["through"], max(1, last - 3))
    cu = [p["index"] for p in path if p["pad"][0] & UP]
    turns = [p["index"] for p in path if "reverse" in p["events"]]
    changes = [p["index"] for p in path if "change" in p["events"]]
    air = [p["index"] + 1 for p in path if "landing" in p["events"] or "takeoff" in p["events"]]
    choices = (cu[:1] + [i - 1 for i in cu[:1]] + [end, q["after"] - 3] +
               turns[-1:] + air[-1:] + [1] + [i - 1 for i in turns[-1:]] +
               cu[1:] + changes[::-1] + turns[::-1] + [1 + (end - 1) * i // 7 for i in range(8)])
    return list(dict.fromkeys(max(1, min(i, end)) for i in choices))[:MAX_WINDOWS]


def counts():
    return dict(tested=0, hits=0, motion=0, actions=0, flags=0, atTarget=0, ended=0,
                shortened=0, events=Counter(), observed=Counter())


def compare(path, original, start, hit, ticks, through):
    """Count each schedule once per observation, even for persistent flags."""
    offset = start - 1
    obs = counts()
    obs.update(tested=1, hits=int(hit), ended=int(len(path) < ticks))
    for cur, ref in zip(path[offset:], original[offset:]):
        if (not obs["motion"] or cur["index"] == through) and any(cur[k] != ref[k] for k in MOTION):
            obs["motion"] = 1
            if cur["index"] == through:
                obs["atTarget"] = 1
        if cur["act"] != ref["act"]:
            obs["actions"] = 1
        if any(cur[k] != ref[k] for k in ("request", "first", "neutral")):
            obs["flags"] = 1
    obs["events"].update(sorted({tag for p in path[offset:] for tag in p["events"]}))
    obs["observed"].update(sorted({p["action"] for p in path[offset:] if "change" in p["events"]}))
    return obs


def add(dest, obs):
    for key, value in obs.items():
        if isinstance(value, Counter):
            dest[key].update(value)
        else:
            dest[key] += value
