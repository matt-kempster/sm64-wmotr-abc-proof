"""Estimate Mario-to-Bob-omb horizontal distances from one published TAS image.

Pass the 780 x 546 RGB frame immediately before the first shove (9:12.533
or 10:18.200 in the original release) and the extracted decomp texture
textures/generic/bob_textures.00800.rgba16.png. For the matching frame resize,
use FFmpeg's scale=780:546:flags=lanczos without cropping. The two visits show
the same camera pose. Crop, zoom or timing changes require new image landmarks.

Dependencies: NumPy, Pillow and SciPy. The threshold sweep measures sensitivity
to the choice of shadow edge; it is not an error bound for the reconstruction.
"""

import argparse

import numpy as np
from PIL import Image
from scipy.ndimage import map_coordinates, median_filter
from scipy.optimize import least_squares


def texture_coordinates(parameters, x, y):
    """Map this image plane to the sloping roof's unwrapped texture plane."""
    x = (x - 330) / 200
    y = (y - 400) / 150
    a, b, c, d, e, f, g, h = parameters[:8]
    denominator = 1 + g * x + h * y
    return (a * x + b * y + c) / denominator, (d * x + e * y + f) / denominator


def roof_brightness(texture, parameters, x, y):
    u, v = texture_coordinates(parameters, x, y)
    samples = map_coordinates(texture, [v, u], order=1, mode="grid-wrap")
    gain, offset = parameters[8:]
    return gain * samples + offset


def fit_roof(texture, frame, x, y):
    # Sample one roof face below its ridge. Exclude the two bombs and Mario,
    # including their shadows, so the floor calibration is independent of them.
    sample = (x > 170) & (x < 535) & (y > 242 + (x - 160) * 0.55) & (y < 545)
    for cx, cy, rx, ry in [(156, 220, 79, 108), (347, 325, 72, 92), (312, 442, 75, 54)]:
        sample &= ((x - cx) / rx) ** 2 + ((y - cy) / ry) ** 2 >= 1
    sx, sy = x[sample][::21], y[sample][::21]

    # A brick-row alignment gives a starting transform for this repeated tile.
    # Fit all eight homography coefficients and the two brightness parameters.
    initial = [21, -10, 54, 18, 20, 9, -0.185, 0.097, 1, 0]
    observed = frame[sy, sx]

    def residual(parameters):
        return roof_brightness(texture, parameters, sx, sy) - observed

    fit = least_squares(residual, initial, loss="soft_l1", f_scale=9, x_scale="jac")
    if not fit.success or np.mean(np.abs(fit.fun)) > 12:
        raise ValueError("Roof registration failed. Check the frame, crop and texture.")
    return fit.x, np.mean(np.abs(fit.fun))


def exposed_shadow_edges(x, y):
    # Hand-marked windows isolate the visible lower arcs. The extra boundaries
    # cut out feet, Mario's body, and dark mortar intersecting the right shadow.
    left = (x >= 164) & (x < 206) & (y > 303) & (y < 324)
    mario = (x >= 256) & (x < 317) & (y > 462) & (y < 499)
    mario &= (y > 460 - (x - 259)) & ((y > 457 + 1.2 * (x - 280)) | (x < 271))
    right = (x >= 312) & (x < 381) & (y < 416)
    right &= ((y > 372) & (x > 327)) | ((y > 355) & (x < 327))
    right &= ((y < 407) | (x > 342)) & ((y < 402) | (x < 373))
    return [(left, (171, 293)), (mario, (290, 452)), (right, (347, 382))]


def shadow_center(parameters, x, y, seed):
    # The native shadow tilts with the face. Fit a circle in its texture plane,
    # where the pitch is approximately eight surface units along both axes.
    if x.size < 10:
        raise ValueError("Insufficient shadow-edge samples. Check the supplied frame.")
    u, v = texture_coordinates(parameters, x, y)
    start_u, start_v = texture_coordinates(parameters, *seed)

    def residual(circle):
        cu, cv, radius = circle
        return np.hypot(u - cu, v - cv) - radius

    fit = least_squares(residual, [start_u, start_v, 5.7], loss="soft_l1", f_scale=0.12)
    if not fit.success or not 3.8 < fit.x[2] < 7.8:
        raise ValueError("Shadow arc did not give a plausible circle for this frame.")
    return fit.x[:2]


def horizontal_distance(first, second):
    # levels/ssl/pyramid_top/model.inc.c: one 1,023-unit horizontal edge
    # spans ~4,088/32 texels. From edge to apex, the horizontal component
    # is ~511 units for 2,890/32 v texels (the face slopes about 45 degrees).
    du, dv = first - second
    return np.hypot(8 * du, 5.657 * dv)


def measure_centers(frame_path, texture_path):
    """Return the fitted camera-to-roof map and the three centers at each cutoff."""
    with Image.open(frame_path) as image:
        frame = np.asarray(image.convert("L"), dtype=float)
    with Image.open(texture_path) as image:
        texture = np.asarray(image.convert("L"), dtype=float)
    if frame.shape != (546, 780) or texture.shape != (32, 32):
        raise ValueError("Expected a 780 x 546 frame and a 32 x 32 roof texture.")

    y, x = np.indices(frame.shape)
    parameters, error = fit_roof(texture, frame, x, y)
    roof = roof_brightness(texture, parameters, x, y)
    brightness_ratio = median_filter((frame + 2) / (roof + 2), size=3)
    windows = exposed_shadow_edges(x, y)
    measurements = {}
    for cutoff in (0.45, 0.50, 0.55, 0.60, 0.65, 0.70, 0.75, 0.80):
        # Lower edge: dark sample directly above a brighter one. Reject mortar.
        edge = (brightness_ratio < cutoff) & (np.roll(brightness_ratio, -1, axis=0) >= cutoff)
        edge &= roof > 52
        centers = []
        for window, seed in windows:
            selected = window & edge
            centers.append(shadow_center(parameters, x[selected], y[selected], seed))
        measurements[cutoff] = np.array(centers)
    return parameters, error, measurements


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frame", help="780 x 546 pre-shove frame")
    parser.add_argument("texture", help="32 x 32 native roof texture")
    args = parser.parse_args()
    try:
        _, error, measurements = measure_centers(args.frame, args.texture)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"Roof registration mean absolute grayscale error: {error:.2f} / 255")
    print("Cutoff   Left–Mario   Right–Mario  (horizontal game units)")
    distances = []
    for cutoff, (left, mario, right) in measurements.items():
        distances.append([horizontal_distance(left, mario), horizontal_distance(right, mario)])
        print(f"{cutoff:5.2f} {distances[-1][0]:12.1f} {distances[-1][1]:13.1f}")

    for label, series in zip(("Left", "Right"), np.transpose(distances)):
        print(f"{label} range: {min(series):.1f} to {max(series):.1f}")


if __name__ == "__main__":
    main()
