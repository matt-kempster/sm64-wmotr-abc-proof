"""Build an offline route comparison from the PSS notes and recorded checkpoints."""
import csv
import os
import re
from html import escape
from pathlib import Path

DOCS = Path(__file__).resolve().parent
PSS = DOCS.parent
OUTPUT = PSS.parents[2] / "build" / "pss-tyler" / "t11-routes.html"
GUIDE = DOCS / "t11-routes.md"


def local_link(match):
    label, link = match.groups()
    name, _, fragment = link.partition("#")
    # The private wiki is an HTTPS link even in the offline reading copy.
    if name and not name.startswith("https://"):
        path = DOCS / name
        if not path.is_file():
            raise ValueError(f"Missing guide source {name}")
        link = Path(os.path.relpath(path, OUTPUT.parent)).as_posix()
        if fragment:
            link += "#" + fragment
    return f'<a href="{link}">{label}</a>'


def inline(text):
    # The guide only uses links, emphasis and short literal identifiers.
    text = re.sub(r"\[([^]]+)\]\(([^)]+)\)", local_link, escape(text))
    text = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", text)
    return re.sub(r"\x60([^\x60]+)\x60", r"<code>\1</code>", text)


def section_body(lines, index=False):
    for block in "\n".join(lines).strip().split("\n\n"):
        rows = block.splitlines()
        if block.startswith("|"):
            table_id = ' id="route-index"' if index else ''
            if index:
                yield '<!-- FILTERS -->'
            yield f'<div class="scroll"><table{table_id}>'
            for i, row in enumerate(rows):
                if i == 1:
                    continue
                tag = "th" if i == 0 else "td"
                cells = row.strip("|").split("|")
                yield "<tr>" + "".join(
                    f"<{tag}>{inline(c.strip())}</{tag}>" for c in cells
                ) + "</tr>"
            yield "</table></div>"
        elif block.startswith("- "):
            yield "<ul>" + "".join(f"<li>{inline(r[2:])}</li>" for r in rows) + "</ul>"
        else:
            yield f"<p>{inline(block)}</p>"


def guide():
    parts = GUIDE.read_text(encoding="utf-8").split("\n## ")
    intro = parts.pop(0).splitlines()[1:]
    yield from section_body(intro)
    for section in parts:
        title, *lines = section.splitlines()
        slug = re.sub("[^a-z0-9 -]", "", title.lower()).replace(" ", "-")
        if re.match(r"^\d+\.", title):
            if title.startswith("1."):
                yield ('<h2 id="route-evidence">Evidence by route</h2><div id="detail-controls" hidden>'
                       '<button id="expand">Expand all</button> <button id="fold">Collapse all</button></div>')
            yield f'<details id="{slug}"><summary>{escape(title)}</summary>'
            if title.startswith("14."):
                image = PSS / "instrumentation/fast-reset/second-turn.svg"
                src = Path(os.path.relpath(image, OUTPUT.parent)).as_posix()
                yield (f'<a href="{src}"><img src="{src}" width="1120" height="730" '
                       'alt="Three returns on 1000. The 1193 and 1194 paths miss the speed window."></a>')
            yield from section_body(lines)
            yield '<a href="#the-route-map">Back to route index</a></details>'
        else:
            yield f'<h2 id="{slug}">{escape(title)}</h2>'
            yield from section_body(lines, index=title == "The route map")
            if title == "The route map":
                yield '<!-- COMPARISON -->'


def read_rows(path):
    with (PSS / path).open(encoding="utf-8", newline="") as handle:
        yield from csv.DictReader(handle)


def checkpoints(folder, route, trial, base, offsets, labels):
    rows = {int(row.get("sample") or row["step"]) - base: row
            for row in read_rows(f"instrumentation/{folder}/observations.csv")
            if (row["route"], row["trial"]) == (route, trial)}
    points = []
    for delta, label in zip(offsets, labels, strict=True):
        row = rows[delta]
        walls = row["walls"].split()
        if (label == "T11" and walls[-2:] != ["903", "1034"]) or (
                label != "T11" and walls[-1] != label):
            raise ValueError(f"Unexpected push at {folder} +{delta}")
        points.append((label, delta, float(row["x"]), float(row["z"]),
                       float(row["speed"]), int(row["yaw"])))
    return points


def paths():
    original = []
    for row in read_rows("hsg/pre-1186/geometry-us.csv"):
        t = int(row["tick"])
        if t in range(0, 28, 3):
            label = {0: "Start", 27: "T11"}.get(t, row["quarter4_upper_surfaces"])
            original.append((label, t, float(row["x"]), float(row["z"]),
                             float(row["forward"]), int(row["face_yaw"])))
    tail = ["1185", "1044", "1186", "1041", "1189", "T11"]
    labels = ["1050", "890", "1048"] + tail
    ticks = [3, 6, 9, 12, 15, 18, 21, 24, 28]
    # These two traces start recording after the preparation. The initial
    # coordinates are from incoming-1189/README.md and into-1044/verify.py.
    upper = [("Start", 0, 2225, -2556.415, 337.2113, -20330)]
    upper += checkpoints("incoming-1189", "upper", "prepared", 0, ticks, labels)
    long = [("Start", 0, 2225, -2592.620396657381, 336.975891, -20289)]
    long += checkpoints("into-1044", "long", "long", 3672, ticks, labels)
    late = checkpoints("into-1185", "near", "prepared", 3684, [0, 3, 6, 9, 12, 16], tail)
    control = checkpoints("sequence-entry", "chain", "controller", 3781,
                          [0, 4, 9, 14, 19], tail[1:-1] + ["1041"])
    return original, upper, long, late, control


def xy(point):
    return (100 + (point[2] - 800) * .15, 28 + (-point[3] - 2500) * .15)


def trace(points, color, dashed=False):
    coords = " ".join("%.2f,%.2f" % xy(p) for p in points)
    style = 'stroke-dasharray="6 5"' if dashed else ""
    yield f'<polyline points="{coords}" stroke="{color}" stroke-width="3" fill="none" {style}/>'
    for i, point in enumerate(points):
        name, tick, x, z, speed, yaw = point
        sx, sy = xy(point)
        radius = 4 if dashed else 6
        desc = f"{name} · update {tick} · X {x:.3f}, Z {z:.3f} · {speed:+.6f} · yaw {yaw}"
        yield (f'<circle cx="{sx}" cy="{sy}" r="{radius}" stroke="white" stroke-width="1.5"'
               f' fill="{color}"><title>{desc}</title></circle>')
        if not dashed:
            side = 1 if x > 1800 else -1
            align = "start" if side == 1 else "end"
            yield (f'<text x="{sx + 11 * side}" y="{sy+5}" text-anchor="{align}" '
                   f'fill="{color}">{name}</text>')


def charts():
    choices = [
        ("1183 · +333.845", "Original eight reflections", 3),
        ("1185 · +309.211", "Eight reflections through 1185", 4),
        ("1185 · +308.976", "Eight reflections with the exact 1044 position", 4),
        ("Late · +308.842", "Five reflections from 1185", 5),
    ]
    *prepared, control = paths()
    yield '<div class="plots">'
    for i, (label, _, _) in enumerate(choices):
        checked = " checked" if i == 2 else ""
        yield (f'<input id="pick{i}" type="radio" name="line"{checked}>'
               f'<label for="pick{i}">{label}</label>')
    yield '<input id="overlay" type="checkbox" checked><label for="overlay">Show controller line</label>'
    for i, (_, title, section) in enumerate(choices):
        points = prepared[i]
        yield f'<div class="panel" id="panel{i}">'
        yield f'<svg viewBox="0 0 440 580" role="img" aria-label="{title} on the X and Z axes">'
        for z in range(3000, 6001, 500):
            y = 28 + (z - 2500) * .15
            yield f'<path d="M55 {y} H426" stroke="#dde3e3"/><text x="4" y="{y+4}" class="axis">−{z}</text>'
        for x in range(1000, 2501, 500):
            sx = 100 + (x - 800) * .15
            yield f'<path d="M{sx} 18 V553" stroke="#dde3e3"/><text x="{sx-15}" y="573" class="axis">{x}</text>'
        yield '<text class="axis" x="5" y="24">Z ↓</text><text class="axis" x="395" y="573">X →</text>'
        yield '<g class="controller">'
        yield from trace(control, "#b75215", True)
        yield '</g>'
        yield from trace(points, "#006856")
        yield '</svg><div>'
        yield f'<h3>{title}</h3><p class="key">Prepared · signed speed and facing after each turn</p>'
        yield '<table><tr><th>Point</th><th>Elapsed</th><th>Speed</th><th>Yaw</th></tr>'
        for name, tick, _, _, speed, yaw in points:
            yield f'<tr><td>{name}</td><td>+{tick}</td><td>{speed:+.3f}</td><td>{yaw}</td></tr>'
        yield '</table><div class="controller">'
        yield '<p class="other">Controller · same four walls, then back to 1041</p>'
        yield '<p>' + " → ".join(f"{p[0]} ({p[4]:+.3f})" for p in control) + '</p>'
        yield ('<p>From 1044, the controller takes 4, 5 and 5 updates to the next three turns. '
               'The prepared line takes 3, 3 and 3. The dashed line misses T11.</p></div>')
        yield f'<a href="#route{section}">Read the evidence for route {section}</a></div></div>'
    yield '</div>'


def main():
    content = "\n".join(guide())
    figure = "\n".join(charts())
    for slug in re.findall(r'<details id="([^"]+)"', content):
        figure = figure.replace(f'#route{slug.split("-")[0]}"', f'#{slug}"')
    page = (DOCS / "t11-template.html").read_text(encoding="utf-8")
    # Keep the controls next to their table, ahead of the longer route notes.
    frame, tail = page.split("<!-- CHART TEMPLATE -->")
    comparison, tail = tail.split("<!-- FILTER TEMPLATE -->")
    filters, footer = tail.split("<!-- END TEMPLATES -->")
    content = content.replace("<!-- FILTERS -->", filters.strip())
    content = content.replace("<!-- COMPARISON -->", comparison.strip().replace("<!-- CHARTS -->", figure))
    page = frame + content + footer
    ids = re.findall(r' id="([^"]+)"', page)
    missing = set(re.findall(r'href="#([^"]+)"', page)) - set(ids)
    index = page.split('id="route-index">', 1)[1].split('</table>', 1)[0]
    entries = re.findall(r'<td><a href="#([^"]+)">(\d+) · ', index)
    sections = re.findall(r'<details id="([^"]+)">', page)
    if entries != [(slug, str(i)) for i, slug in enumerate(sections, 1)] or len(entries) != 14:
        raise ValueError("Route index and evidence sections disagree")
    if missing or len(ids) != len(set(ids)):
        raise ValueError(f"Check route headings and anchors {missing}")
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    OUTPUT.write_text(page, encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
