"""Check direct writer coverage separately from the Rocq mask proof.

Compare the generated definitions with the two lists per edition in
CameraRequest.v. Deliberately fail if the printer changes the expected
form. This does not check aliasing or dynamic call paths.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SHARED = ROOT / "../../SSL-Coq/less-than-one-a-press/generated"
PROOF = (ROOT / "proofs/CameraRequest.v").read_text(encoding="utf8")


def writers(prefix, unit, expected):
    text = unit.read_text(encoding="utf8")
    target = r"\bSassign\s+\(Evar\s+_gCameraMovementFlags\b"
    all_writes = re.findall(target, text)
    if len(all_writes) != expected or len(re.findall(target + r"\s+tshort\)", text)) != expected:
        raise ValueError(f"{unit.name} expected {expected} direct signed-short writes")
    by_function = {}
    for part in re.split(r"^Definition ", text, flags=re.M):
        n = len(re.findall(target, part))
        if n:
            name = part.partition(" ")[0]
            if not name.startswith("f_") or name in by_function:
                raise ValueError(f"Unexpected writer in {unit.name} at {name}")
            by_function[name] = n
    return [prefix + "." + name for name in by_function]


def check(version, prefix):
    functions = writers(prefix, ROOT / f"generated/{version}_pss_camera.v", 57)
    functions += writers(prefix + "L", SHARED / f"{version}_level_update.v", 6)
    functions += writers(version + "_mario", SHARED / f"{version}_mario.v", 2)
    listed = []
    for suffix, operator in (("", "sites"), ("_other", "groups")):
        match = re.search(r"Definition " + version + suffix + " := " + operator +
                          r"\s*\[([^\]]+)\]\.", PROOF)
        if match is None:
            raise ValueError(f"Missing proof list {version}{suffix}")
        listed.extend(item.strip() for item in match[1].split(";"))
    if sorted(functions) != sorted(listed):
        raise ValueError(f"{version} mismatched or duplicated writers {set(functions) ^ set(listed)}")
    print(f"{version} camera request inventory matches {len(functions)} functions, 65 direct writes")


if __name__ == "__main__":
    check("jp", "J")
    check("us", "U")
