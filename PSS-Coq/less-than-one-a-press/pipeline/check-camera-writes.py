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
    # Check every unit the PSS Makefile builds through SSL. Any new
    # direct writer has to be reviewed even in a previously silent unit.
    counts = {"level_update": 6, "mario": 2, "mario_actions_cutscene": 1}
    make = (ROOT / "Makefile").read_text(encoding="utf8")
    units = re.findall(r"^UNITS := (.+)$", make, flags=re.M)
    if len(units) != 1 or not set(counts).issubset(units[0].split()):
        raise ValueError("Expected the shared movement and cutscene units in UNITS")
    for unit in units[0].split():
        name = f"{version}_{unit}"
        alias = prefix + "L" if unit == "level_update" else name
        functions += writers(alias, SHARED / f"{name}.v", counts.get(unit, 0))
    functions += writers(prefix, ROOT / f"generated/{version}_pss_collision.v", 0)
    listed = []
    for suffix, operator in (("", "sites"), ("_other", "groups")):
        match = re.search(r"Definition " + version + suffix + " := " + operator +
                          r"\s*\[([^\]]+)\]\.", PROOF)
        if match is None:
            raise ValueError(f"Missing proof list {version}{suffix}")
        listed.extend(item.strip() for item in match[1].split(";"))
    if sorted(functions) != sorted(listed):
        raise ValueError(f"{version} mismatched or duplicated writers {set(functions) ^ set(listed)}")
    print(f"{version} camera request inventory matches {len(functions)} functions, 66 direct writes")


if __name__ == "__main__":
    check("jp", "J")
    check("us", "U")
