"""Editorial checks for the PSS Route Wiki. Run here or via the site exporter."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import random
import re


def passages(data, spots):
    for spot in spots:
        for field in ("talk", "intro"):
            yield field, spot["id"], spot["author"], spot[field]
    for spot, name, text in data["notes"]:
        yield "note", spot, name, text
    for i, proof in enumerate(data["proofs"]):
        yield "proof", str(i), proof.get("author"), proof["claim"]


def words(text):
    return re.findall(r"[^\W_]+(?:'[^\W_]+)*", text.casefold().replace("’", "'"))


def review(data, spots):
    """Attribution errors stop export. Repetition is a prompt for human review."""
    people = data["people"]
    for name, profile in people.items():
        if len(profile) != 2 or not all(s.strip() for s in profile):
            raise ValueError(f"Missing role or first-person profile for {name}")
    seen = defaultdict(list)
    starts = defaultdict(list)
    comments = Counter()
    authors = Counter()
    for kind, key, name, text in passages(data, spots):
        tag = f"{kind}/{key}"
        if name not in people:
            raise ValueError(f"{tag} needs a named wiki contributor")
        parts = words(text)
        if not parts:
            raise ValueError(f"{tag} needs readable text")
        here = f"{name} {tag}"
        seen[tuple(parts)].append(here)
        starts[tuple(parts[:4])].append(here)
        if kind in ("talk", "note"):
            comments[(name, parts[0])] += 1
            authors[name] += 1
    print(f"Editorial review | {sum(authors.values())} posts, {len(people)} bylines")
    for locations in seen.values():
        if len(locations) > 1:
            print("Repeated passage · " + ", ".join(locations))
    for opening, locations in starts.items():
        if len(locations) > 1:
            print("Shared opening · " + " ".join(opening) + " … · " + ", ".join(locations))
    for (name, opening), count in comments.items():
        if count >= 3 and count * 4 >= authors[name]:
            print(f"Check the rhythm · {name} starts {count}/{authors[name]} posts with {opening!r}")
    return authors


def sample(data, spots, seed, count, reveal):
    rng = random.Random(seed)
    pool = defaultdict(list)
    for kind, key, name, text in passages(data, spots):
        if kind != "intro":
            pool[name].append((name, kind, key, text))
    rows = []
    for entries in pool.values():
        rows.extend(rng.sample(entries, min(count, len(entries))))
    rng.shuffle(rows)
    for i, (name, kind, key, text) in enumerate(rows, 1):
        print(i, f"{name} {kind}/{key}" if reveal else text)


if __name__ == "__main__":
    import sys
    if not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--blind", metavar="SEED", help="Print shuffled passages without bylines")
    mode.add_argument("--key", metavar="SEED", help="Print the byline key for the same sample")
    parser.add_argument("--count", type=int, default=5, help="Passages per writer")
    args = parser.parse_args()
    if args.count < 1:
        parser.error("--count must be positive")
    root = Path(__file__).resolve().parent

    def read(file):
        return json.loads((root / file).read_text(encoding="utf8"))

    data = read("index.json")
    data["proofs"].extend(read("proofs.json"))
    spots = [s for f in data["parts"] for s in read(f)]
    if args.blind is None and args.key is None:
        review(data, spots)
    else:
        seed = args.blind if args.blind is not None else args.key
        sample(data, spots, seed, args.count, args.key is not None)
