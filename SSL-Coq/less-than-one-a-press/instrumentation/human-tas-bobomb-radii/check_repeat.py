"""Check a second shove from the stationary right Bob-omb in the human TAS.

Run with the SM64 decomp directory followed by one or both of the 780 x 546
frames used by measure_shadows.py. The sweep varies the first shove direction,
keeping its endpoint if a floor query there can be over the entrance pad.
It assumes the two slide steps stop before committing further X/Z motion.
This is a geometry check. It does not play the input movie or test other routes.
"""

import argparse
import re
from pathlib import Path

import numpy as np

from measure_shadows import measure_centers


PAD_CENTER = np.array([-2047, -1023], np.float32)
PAD_HALF_WIDTH = 102
WALL_REACH = 50
FIRST_DISTANCE = 91 + 37 - 5
REPEAT_DISTANCE = 104 + 37 - 5


def game_tables(decomp):
    data = (decomp / "include/trig_tables.inc.c").read_text(encoding="utf-8")
    waves, angles = data.split("s16 gArctanTable")
    values = np.array(re.findall(r"(-?\d+\.\d+)f", waves), dtype=np.float32)
    arctan = np.array([int(v, 16) for v in re.findall(r"0x[0-9A-Fa-f]+", angles.split("{")[1])])
    if len(values) != 5120 or len(arctan) != 1025:
        raise ValueError("Unexpected SM64 trigonometric table layout")
    return np.column_stack((values[:4096], values[1024:])), arctan


def right_offsets(measurements, directions):
    # The fitted UV map unwraps the repeating tile. Choose the apex adjacent
    # to both visible ridges, one tile left and one down from the mesh UV.
    apex = np.array([2522 / 32 - 32, -1900 / 32 + 32])
    local = [((right - apex) * [8, 5.657]) for _, _, right in measurements.values()]
    # Timer 128. A different quarter turn changes the labels of the axes
    # but preserves both the norm and the largest absolute component.
    sine, cosine = directions[0x6400 >> 4]
    return np.array(local) @ np.array([[cosine, -sine], [sine, cosine]])


def over_pad(points):
    # find_floor casts the negative *world* coordinates to signed integers.
    return np.all(np.abs(np.trunc(points) - PAD_CENTER) <= PAD_HALF_WIDTH, axis=1)


def sweep(offset, directions, arctan):
    center = PAD_CENTER + np.asarray(offset, dtype=np.float32)
    first = center + FIRST_DISTANCE * directions
    first = first[over_pad(first)]
    dx, dz = (first - center).T
    # All retained rays here are in the +Z octant or its mirror.
    if not len(first) or np.any(dz <= np.abs(dx)):
        raise ValueError("Unexpected first contact geometry for this camera pose")
    slope = np.abs(dx) / dz
    angle = arctan[(slope * 1024 + 0.5).astype(int)]
    yaw = np.where(dx < 0, -angle, angle) & 0xFFFF
    second = center + REPEAT_DISTANCE * directions[yaw >> 4]
    outside = second[~over_pad(second)]
    # Inward wall faces span the pad along the perpendicular axis. A corner
    # beyond both spans must be counted as a possible escape.
    distances = np.abs(outside - PAD_CENTER)
    side = distances.min(axis=1) <= PAD_HALF_WIDTH
    within_reach = distances.max(axis=1) <= PAD_HALF_WIDTH + WALL_REACH
    escaped = np.count_nonzero(~(side & within_reach))
    overshoot = distances.max(initial=PAD_HALF_WIDTH) - PAD_HALF_WIDTH
    return len(first), len(outside), escaped, overshoot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("decomp", type=Path)
    parser.add_argument("frames", nargs="+", type=Path)
    args = parser.parse_args()
    directions, arctan = game_tables(args.decomp)
    texture = args.decomp / "textures/generic/bob_textures.00800.rgba16.png"
    print("Reference offset (52, -216), all 4,096 directions")
    print("On pad after first, outside after repeat, clear of walls, largest overshoot")
    print(sweep([52, -216], directions, arctan))
    for frame in args.frames:
        _, _, measurements = measure_centers(frame, texture)
        offsets = right_offsets(measurements, directions)
        print(frame.name, "right shadow offsets from pad center")
        print("cutoff       X       Z    radius   on pad   outside   clear   overshoot")
        for cutoff, offset in zip(measurements, offsets):
            count, outside, clear, maximum = sweep(offset, directions, arctan)
            print(f"{cutoff:6.2f} {offset[0]:7.2f} {offset[1]:7.2f} {np.linalg.norm(offset):9.2f}"
                  f" {count:8d} {outside:9d} {clear:7d} {maximum:11.3f}")


if __name__ == "__main__":
    main()
