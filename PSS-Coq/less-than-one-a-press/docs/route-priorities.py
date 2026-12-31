"""Render the PSS research order from the wiki's shared records."""
import argparse
import json
from pathlib import Path

DOCS = Path(__file__).resolve().parent
WIKI = DOCS / "wiki"
OUT = DOCS / "route-priorities.md"
SITE = "https://pss-route-wiki.tra38.chatgpt.site"


def load(name):
    return json.loads((WIKI / name).read_text(encoding="utf-8"))


def render():
    index = load("index.json")
    review = load("priorities.json")
    routes = {name: ids for name, ids, _ in index["routes"]}
    ranks = review["ranking"]
    assert len(routes) == len(ranks) == len(index["routes"])
    assert set(routes) == {q["name"] for q in ranks}
    assert len({q["id"] for q in ranks}) == len(ranks)
    spots = {p["id"]: p for part in index["parts"] for p in load(part)}
    assigned = review["shared"] + [k for q in ranks for k in q["focus"]]
    assert sorted(assigned) == sorted(spots)
    yield "# PSS box-star research priorities"
    yield f"**[Private ranking]({SITE}/#routes) · [Route evidence](t11-routes.md) · [Editable estimates](wiki/priorities.json)**"
    yield review["goal"]
    yield review["method"]
    yield review["order"]
    yield "This review follows the SSL atlas’s convention for low-confidence estimates. It changes no replay or Rocq verdict. Both A histories remain open."
    yield "\n".join(f"* **{band}**  {meaning}" for band, meaning in review["scale"].items())
    yield "## Research order"
    table = ["| Priority | Family and private page | Full pickup |", "| ---: | --- | ---: |"]
    for i, q in enumerate(ranks, 1):
        assert q["chance"] in review["scale"]
        table.append(f"| {i} | [{q['name']}]({SITE}/#route/{q['id']}) | {q['chance']} |")
    yield "\n".join(table)
    yield "## What would change the order?"
    yield "Move a family up when one controller history closes a gap in action, speed, direction or position. Move it down when a proof eliminates its useful approaches or a replay shows that two requirements conflict. A new supplied finish can refine a target without improving access to it."
    for i, q in enumerate(ranks, 1):
        yield f"### {i}. {q['name']} · {q['chance']}"
        yield q["why"]
        yield "**Next test**  " + q["test"]
        if q.get("reading"):
            for _, target in q["reading"]:
                assert (DOCS / target.split("#")[0]).is_file(), target
            yield " · ".join(f"[{label}]({target})" for label, target in q["reading"])
        yield " · ".join(f"[{spots[k]['title']}]({SITE}/#spot/{k})" for k in routes[q["name"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    content = "\n\n".join(render()) + "\n"
    if parser.parse_args().check:
        if OUT.read_text(encoding="utf-8") != content:
            raise SystemExit("Regenerate route-priorities.md with this script.")
    else:
        OUT.write_text(content, encoding="utf-8")
    print(OUT)
