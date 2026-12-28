"""Build and run the offline bidirectional PSS calculator from the JP archive."""
from pathlib import Path
import argparse
import json
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE / "wall-orders.py"))
ROOT = base["OUT"] / "bidirectional"


def dump(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False, allow_nan=False).replace("<", "\\u003c")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--forward", type=Path, default=ROOT/"forward.json")
    ap.add_argument("--out", type=Path, default=ROOT)
    ap.add_argument("--report", action="store_true", help="refresh HTML with saved JP verification")
    ap.add_argument("--only-search", action="store_true", help="skip HTML for larger archives")
    ap.add_argument("--timers",action="store_true",help="queue the 1510 landing and immediate T11 reset targets")
    ap.add_argument("--ticks", type=int, default=6)
    ap.add_argument("--turns", type=int, default=3)
    args = ap.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    records = json.loads((HERE/"wall-checkpoints.json").read_text(encoding="utf8"))
    example = next(v for v in records["cases"] if v["name"] == "exit-13292")
    model = dict(mesh=base["read_mesh"](), rows=base["read_table"](), sines=base["read_sines"](),
                 exit=example["end"], calibration=example["start"])
    (out/"model.json").write_text(dump(model), encoding="utf8")
    if not args.report:
        subprocess.run(["node", str(HERE/"bidirectional.cjs"), str(out),
                        str(args.forward.resolve()), str(args.ticks), str(args.turns),
                        "timers" if args.timers else "ground"], check=True)
    if args.only_search:
        return
    page = (HERE/"bidirectional.html").read_text(encoding="utf8")
    # Reuse the ground and join modules byte-for-byte on either side of the CLI.
    forward = json.loads(args.forward.read_text(encoding="utf8"))
    verification = None
    if args.report:
        v = json.loads((out/"verification.json").read_text(encoding="utf8"))
        jobs = json.loads((out/"candidates.json").read_text(encoding="utf8"))["candidates"]
        if [(r["id"],r["route"],r["end"]) for r in v["runs"]] != [
                (r["id"],r["route"],r["sample"]+r["steps"]) for r in jobs]:
            raise ValueError("JP results are from different candidate checkpoints")
        verification = dict(counts=v["counts"], groups=v["groups"])
    for token, val in [("KERNEL", "\n".join((HERE/f).read_text(encoding="utf8") for f in
                                          ["wall-ground.js", "wall-join.js"])),
                       ("MODEL", dump(model)), ("FORWARD", dump(forward)),
                       ("TIMER_SELECTED"," selected" if args.timers else ""),
                       ("RESULTS", dump(verification))]:
        if "@@"+token+"@@" not in page:
            raise ValueError(token)
        page = page.replace("@@"+token+"@@", val)
    (out/"index.html").write_text(page, encoding="utf8")
    print(out/"index.html")


if __name__ == "__main__":
    main()
