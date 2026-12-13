#!/usr/bin/env python3
"""PSS entry point for the SSL toolchain's source, dependency and axiom checks."""
import argparse
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / "SSL-Coq/less-than-one-a-press/pipeline"))
import discipline_audit as ssl

# The shared implementation also uses this namespace for its import graph.
ssl.NAMESPACE = "PSS.Proofs."
ssl.MAIN = ssl.NAMESPACE + "MainTheorem"
ssl.DEFAULT_THEOREMS = [(ssl.MAIN, "pss_speed_boundary")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-build", action="store_true")
    parser.add_argument("--build-timeout", type=float, default=600)
    parser.add_argument("--assumption-timeout", type=float, default=240)
    parser.add_argument("theorems", nargs="*", metavar="MODULE THEOREM")
    args = parser.parse_args()
    if any(not math.isfinite(t) or t <= 0
           for t in (args.build_timeout, args.assumption_timeout)):
        parser.error("timeouts must be finite and positive")
    try:
        pairs = ssl.parse_pairs(args.theorems)
        print("Running the shared SSL audit on the PSS project.", flush=True)
        return ssl.audit(ROOT, pairs, args.full_build, args.build_timeout,
                         args.assumption_timeout)[0]
    except (OSError, ValueError) as error:
        print(f"FAIL: audit could not complete: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
