"""Read PSS static surfaces and game trig data from the JP and US Clight files."""
from math import sqrt
from pathlib import Path
import re
import struct

PSS = Path(__file__).resolve().parents[1]
MATH = PSS.parents[1] / "SSL-Coq" / "less-than-one-a-press" / "generated"


def _shared_words(folder, source, name, count, constructor):
    """Check every initializer, including the region outside the displayed data."""
    values = {}
    entry = re.compile(constructor)
    for region in ("jp", "us"):
        path = folder / f"{region}_{source}.v"
        text = path.read_text(encoding="utf8")
        _, found, rest = text.partition(f"Definition v_{name} := {{|")
        init = rest.partition("|}.")[0].partition("gvar_init := (")[2]
        words, end, _ = init.partition("nil);")
        items = words.split("::")
        if not found or not end or items.pop().strip() or len(items) != count:
            raise ValueError(f"Unexpected initializer for {name} in {path}")
        values[region] = []
        for i, item in enumerate(items):
            match = entry.fullmatch(item.strip())
            if not match:
                raise ValueError(f"Unexpected word {i} of {name} in {path}")
            values[region].append(int(match[1]))
    if values["jp"] != values["us"]:
        raise ValueError(f"JP and US disagree on {name}")
    return values["jp"]


def _normal(triangle):
    # Mesh.normal uses the integer cross product, equivalent to (B-A) x (C-B).
    (a, b, c), (d, e, f), (g, h, i) = triangle
    x = (e - b) * (i - c) - (f - c) * (h - b)
    y = (f - c) * (g - a) - (d - a) * (i - c)
    z = (d - a) * (h - b) - (e - b) * (g - a)
    return x, y, z


def _triangles():
    words = _shared_words(
        PSS / "generated", "pss_collision", "pss_seg7_collision", 5432,
        r"Init_int16 \(Int\.repr \(?(-?\d+)\)?\)",
    )
    if words[:2] != [64, 677] or any(not -32768 <= w <= 32767 for w in words):
        raise ValueError("Unexpected PSS vertex header or signed word")
    offset = 2 + 3 * words[1]
    vertices = [words[i:i+3] for i in range(2, offset, 3)]
    triangles = {}
    # Each surface group starts with a header on its own source line.
    line = 683
    for kind, count in ((0, 968), (10, 2), (51, 2), (52, 2), (118, 120), (121, 32)):
        if words[offset:offset+2] != [kind, count]:
            raise ValueError(f"Unexpected surface group before line {line}")
        offset += 2
        for _ in range(count):
            ids = words[offset:offset+3]
            if len(ids) != 3 or any(not 0 <= k < len(vertices) for k in ids):
                raise ValueError(f"Bad vertex indices at line {line}")
            triangles[line] = [vertices[k] for k in ids]
            offset += 3
            line += 1
        line += 1
    if words[offset] != 65 or len(triangles) != 1126:
        raise ValueError("Unexpected PSS triangle terminator or face count")
    return triangles


def read_geometry():
    """Map wall source lines to three ordered [x, y, z] vertices."""
    walls = {}
    for line, triangle in _triangles().items():
        x, y, z = _normal(triangle)
        if 10000 * y * y <= x * x + y * y + z * z:  # InsideRail.wall
            walls[line] = triangle
    if len(walls) != 606:
        raise ValueError("Unexpected PSS wall count")
    return walls


def _f32(value):
    return struct.unpack(">f", struct.pack(">f", value))[0]


def _dot(a, b):
    x, y, z = (_f32(u * v) for u, v in zip(a, b))
    return _f32(_f32(x + y) + z)


def read_mesh():
    """Map all source lines to [nx, ny, nz, originOffset, vertices]."""
    mesh = {}
    for line, triangle in _triangles().items():
        # surface_load.c read_surface_data. Round at each single-precision
        # operation, including sqrtf before the double reciprocal and cast.
        raw = list(map(_f32, _normal(triangle)))
        magnitude = _f32(sqrt(_dot(raw, raw)))
        if magnitude < 0.0001:
            raise ValueError(f"Degenerate PSS triangle at line {line}")
        scale = _f32(1.0 / magnitude)
        normal = [_f32(x * scale) for x in raw]
        mesh[line] = [*normal, -_dot(normal, triangle[0]), triangle]
    return mesh


def read_sines():
    """Return one period of binary32 sines. Cosine uses an offset of 1024."""
    bits = _shared_words(
        MATH, "math_util", "gSineTable", 5120,
        r"Init_float32 \(Float32\.of_bits \(Int\.repr \(?(-?\d+)\)?\)\)",
    )
    if bits[4096:] != bits[:1024]:
        raise ValueError("Unexpected cosine extension of gSineTable")
    return list(struct.unpack(">4096f", struct.pack(">4096i", *bits[:4096])))
