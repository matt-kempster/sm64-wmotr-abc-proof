"""Make one portable PSS movement guide from the local reports and collision mesh."""
import json
import re
from collections import Counter
from html import escape
from pathlib import Path

from wall_geometry import read_mesh

DOCS = Path(__file__).resolve().parent
OUT = DOCS.parents[3] / "build" / "pss-tyler" / "techniques.html"
GROUPS = {"aim", "camera", "charge", "slide", "air", "wall", "finish"}
CATEGORIES = {"replay", "prepared", "model", "source"}


def read_actions():
    body = (DOCS / "technique-index.md").read_text(encoding="utf-8")
    labels = body.split("## Action labels by dispatcher")[1]
    actions = {}
    for part in labels.split("### mario_actions_")[1:]:
        group = part.split(".c")[0]
        for name, lines in re.findall(r"^\| `(ACT_\w+)` \| ([^|]+) \|", part, re.M):
            actions[name] = [group, lines]
    assert len(actions) == 229
    for name in ("ACT_UNINITIALIZED", "ACT_UNKNOWN_0002020E"):
        actions[name] = ["stationary", "No dispatcher label"]
    for name in ("ACT_BEGIN_SLIDING", "ACT_HOLD_BEGIN_SLIDING"):
        actions[name] = ["moving", "Resolved in mario.c"]
    assert len(actions) == 233
    return dict(sorted(actions.items()))


def report(path):
    file = (DOCS / path).resolve()
    relative = file.relative_to(DOCS.parent)
    assert file.suffix == ".md"
    source = file.read_text(encoding="utf-8")
    # Retain the study's own qualifications. The standalone reader does not
    # need dependency lists, shell commands, link destinations or other assets.
    source = re.sub(r"```.*?```", "", source, flags=re.S)
    source = re.sub(r"!?\[([^\]\n]*)\]\([^)\n]*\)", r"\1", source)
    source = re.sub(r"(?m)^#{2,} (?:Reproduction|How to reproduce|Repeating the checks|Reproduce the tests)\s*$[\s\S]*", "", source)
    source = re.sub(r"\n{3,}", "\n\n", source).strip()
    title, _, text = source.partition("\n")
    return [relative.as_posix(), title.lstrip("# "), text.strip()]


def course():
    """Project the floor triangles for orientation. Omit the death plane."""
    mesh = read_mesh()

    def p(v):
        x, y, z = v
        return 263 + .022*x - .009*z, 115 + .003*x + .007*z - .008*y

    def point(v):
        x, y = p(v)
        return f"{x:.1f},{y:.1f}"

    floors = sorted((sum(q[1] for q in v)/3, k, v)
                    for k, (_, ny, _, _, v) in mesh.items()
                    if ny > .01 and min(q[1] for q in v) > -8100)
    edges = Counter()
    top = []
    for y, k, verts in floors:
        for a, b in zip(verts, verts[1:] + verts[:1]):
            edges[tuple(sorted((tuple(a), tuple(b))))] += 1
        shade = max(0, min(4, int((y + 5000) / 2300)))
        top.append(f'<path class="h{shade}" d="M{" ".join(map(point,verts))}Z"/>')
    outlines = "".join(f"M{point(a)}L{point(b)}" for (a,b), n in edges.items() if n == 1)
    pins = []
    for label, v, dx, dy in (
            ("Start", (5632, 6144, -5631), 33, -12),
            ("T11", (919, -2369, -5600), 42, 28),
            ("982", (-5742, -3931, -1828), -52, -27),
            ("Box", (-6385, -4484, 5770), 43, 17)):
        x, y = p(v)
        anchor = "end" if dx < 0 else "start"
        sign = 1 if dx > 0 else -1
        pins.append(f'<g transform="translate({x:.1f} {y:.1f})">'
                    f'<path d="M0 0 L{dx} {dy} h{sign*13}" fill="none" stroke="#d4f4f2"/>'
                    '<circle r="5" fill="#ffaf56" stroke="#113a43" stroke-width="2"/>'
                    f'<text x="{dx+sign*18}" y="{dy+4}" text-anchor="{anchor}">{label}</text></g>')
    return ('<svg viewBox="0 0 532 230" aria-label="PSS floor geometry. The markers show the entrance, floor 982, T11 and the box." role="img">'
            + '<g id="track">' + "".join(top)
            + f'<path stroke="#a2efdb" stroke-width=".95" fill="none" d="{outlines}"/></g>'
            + "".join(pins) + '</svg>')


def basic_list(cards):
    """Keep every entry readable even in a viewer that disables JavaScript."""
    labels = {"replay": "Controller", "prepared": "Prepared",
              "model": "Calculation", "source": "Source only"}
    histories = {"b": "0.5× and 0× compared", "h": "0.5× · inherited A",
                 "u": "0× · A up", "x": "A history unspecified"}
    for row in cards:
        yield '<article class="basic">'
        yield f'<h3>{escape(row["name"])}</h3>'
        yield (f'<p class="meta">{labels[row["evidence"]]} · {histories[row["a"]]}'
               f' · {escape(row["setup"])}</p>')
        for key, label in (("how", "How it works"), ("turn", "Steering"),
                           ("speed", "Speed and travel"), ("limit", "Limitations")):
            yield f'<h4>{label}</h4><p>{escape(row[key])}</p>'
        yield '</article>'


def inline(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False).replace("<", r"\u003c")


def main():
    cards = json.loads((DOCS / "movement-guide.json").read_text(encoding="utf-8"))
    assert len({r["id"] for r in cards}) == len(cards)
    assert {r["group"] for r in cards} == GROUPS
    assert {r["evidence"] for r in cards} == CATEGORIES
    sources = {}
    for row in cards:
        assert re.fullmatch("[a-z0-9]+", row["id"])
        assert row["a"] in ("h", "u", "b", "x")
        assert not row["precise"] or row["evidence"] == "replay"
        assert all(row[key] for key in ("name", "setup", "pace", "yaw", "how", "turn", "speed", "limit", "refs"))
        for ref in row["refs"]:
            if ref not in sources:
                sources[ref] = report(ref)
    template = (DOCS / "movement-template.html").read_text(encoding="utf-8")
    data = {"map": course(), "basic": "\n".join(basic_list(cards)),
            "rows": inline(cards), "notes": inline(sources),
            "actions": inline(read_actions()), "total": str(len(cards))}
    html = re.sub(r"@@(\w+)@@", lambda m: data[m[1]], template)
    assert all(k in template for k in ("@@map@@", "@@rows@@", "@@notes@@", "@@actions@@", "@@total@@"))
    assert not re.search(r'(?:src|href)="(?:https?:|//)|@import|fetch\(', html)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(html, encoding="utf-8")
    print(OUT, len(cards), "entries,", len(sources), "studies,", len(html.encode()), "bytes")


if __name__ == "__main__":
    main()
