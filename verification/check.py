"""Check the release manifest, project Lean sources, and Lean dependency reports."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
V1 = ROOT / "provenance" / "v1.0.0"
V1_MANIFEST = "32bc3fb23e2d400f4ff888759046b32cd678583bc04800688c7ed2fdf300b2d7"
V1_RECORD = "fea223a5efdfe6831fcfbdaf9c30252b4039f9748f318145f85d3bdd8ac5084c"
FROZEN = "Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture"
FORBIDDEN = (
    "sorry", "admit", "axiom", "opaque", "unsafe", "partial",
    "native_decide", "bv_decide", "ofReduceBool", "implemented_by",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MAIN = (
    FROZEN,
    "audit_target_fon_der_flaass_conjecture",
    "audit_fdf_exact_all_N",
    "FonDerFlaassV2.fdf_exact_all_N",
    "FonDerFlaassV2.fdf_exact_all_N_card",
    "FonDerFlaassV2.fdf_exact_sharp_all_N",
    "FonDerFlaassV2.cyclic_upper_bound",
    "FonDerFlaassV2.turan34_exact_all_N",
    "FonDerFlaassV2.turan34_exact_sharp_all_N",
    "FonDerFlaassV2.turan34_asymptotic_all_N",
    "FonDerFlaassV2.fdf_arc_nonuniqueness_all_N",
    "FonDerFlaassV2.fdf_triple_nonuniqueness_all_N",
    "FonDerFlaassV2.fdf_dense_equality_structure",
    "FonDerFlaassV2.clean_iff_nested",
    "FonDerFlaassV2.balanced_structure_iff",
    "FonDerFlaassV2.perturbation",
    "FonDerFlaassV2.fdf_exact_near_balanced",
    "FonDerFlaassV2.local_rigidity",
    "FonDerFlaassV2.multipartite_rigidity",
    "FonDerFlaassV2.multipartite_equality_iff",
    "FonDerFlaassV2.multipartite_equality_realizable_iff",
    "FonDerFlaassV2.realizableSizePatterns_realized",
    "FonDerFlaassV2.excluded_row_11m2_sharp",
    "FonDerFlaassV2.excluded_row_2m2m2_sharp",
    "FonDerFlaassV2.balanced_representation_of_multipartite_extremizer",
    "FonDerFlaassV2.two_moves_needed_at_7",
    "FonDerFlaassV2.balanced_mul3_self_conjugate_ferrers",
    "FonDerFlaassV2.selfConjFerrers_is_extremizer",
    "FonDerFlaassV2.card_selfConjFerrers",
)
COROLLARIES = (
    "FonDerFlaassCorollaries.target_fon_der_flaass_any_N",
    "FonDerFlaassCorollaries.target_fon_der_flaass_poly_any_N",
    "FonDerFlaassCorollaries.target_fon_der_flaass_complement_density",
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(path):
    entries = {}
    for line in path.read_bytes().splitlines(keepends=True):
        match = re.fullmatch(rb"([0-9a-f]{64})  ([^\r\n]+)\r?\n?", line)
        require(match, f"Malformed entry in {path}: {line!r}")
        name = match[2].decode("utf-8")
        require(not Path(name).is_absolute() and ".." not in Path(name).parts,
                f"Invalid manifest path {name}")
        require(name not in entries, f"Duplicate manifest entry {name}")
        entries[name] = (match[1].decode("ascii"), line)
    return entries


def lean_sources():
    return sorted(path for path in ROOT.rglob("*.lean")
                  if not {".lake", ".git"}.intersection(path.relative_to(ROOT).parts))


def source_fingerprint(files):
    # Sorting the original path components avoids WindowsPath case folding.
    ordered = sorted(files, key=lambda f: f.relative_to(ROOT).parts)
    lines = (f"{digest(f)}  {f.relative_to(ROOT).as_posix()}\n" for f in ordered)
    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


def strip_lean_comments(text):
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
                out.append(" ")
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text.startswith("/-", i):
                depth = 1
                i += 2
            elif text.startswith("--", i):
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def static_checks():
    require(digest(V1 / "SHA256SUMS") == V1_MANIFEST, "Changed historical manifest")
    require(digest(V1 / "verification.json") == V1_RECORD, "Changed historical record")
    original = manifest(V1 / "SHA256SUMS")
    current = manifest(ROOT / "SHA256SUMS")
    frozen = [p for p in original if p.startswith("lean/Conjectures/")]
    require(len(frozen) == 75, "Expected 75 frozen Lean files")
    for name in frozen:
        require(current.get(name) == original[name], f"Changed frozen manifest line {name}")
    for name in ("lean-toolchain", "lake-manifest.json"):
        require(name in current and current[name][0] == original[name][0],
                f"Dependency pin changed for {name}")
    for name, (expected, _) in current.items():
        require(digest(ROOT / name) == expected, f"SHA-256 mismatch for {name}")

    files = lean_sources()
    paths = {f.relative_to(ROOT).as_posix() for f in files}
    require(paths == {name for name in current if name.endswith(".lean")},
            "Lean source list and root manifest differ")
    require(set(frozen) == {p for p in paths if p.startswith("lean/Conjectures/")},
            "Unexpected changes to the frozen source tree")
    blocked = re.compile(r"\b(?:" + "|".join(FORBIDDEN) + r")\b")
    imports = re.compile(r"(?:^|[\s;])(?:public\s+)?import\s+([A-Za-z0-9_.]+)")
    for file in files:
        raw_text = file.read_text(encoding="utf-8")
        for line_no, line in enumerate(raw_text.splitlines(), 1):
            hit = blocked.search(line)
            if hit:
                raise SystemExit(f"{file}:{line_no}: forbidden token {hit[0]}")
        stripped = strip_lean_comments(raw_text)
        for match in imports.finditer(stripped):
            module = match[1]
            line_no = stripped.count("\n", 0, match.start()) + 1
            require(module == FROZEN or module.startswith(
                ("Mathlib.", FROZEN + ".", "FonDerFlaassV2.")),
                f"{file}:{line_no}: external import {module}")
    record = json.loads((ROOT / "verification.json").read_text(encoding="utf-8"))
    run = record["local_verification"]
    require(run["lean_sources_sha256"] == source_fingerprint(files),
            "Lean sources changed since the recorded local audits")
    for path, expected in run["source_hashes"].items():
        require(digest(ROOT / path) == expected, f"Changed build input {path}")
    for command in run["commands"]:
        require(command["exit_code"] == 0 and
                digest(ROOT / command["log"]) == command["log_sha256"],
                f"Invalid recorded result for {command['command']}")
    require(record["forbidden_tokens"] == dict.fromkeys(FORBIDDEN, 0),
            "Unexpected token counts in verification.json")
    require(record["modules"] == sum(p.startswith("lean/") for p in paths),
            "Wrong Lean module count in verification.json")
    require(record["total_bytes"] == sum(p.stat().st_size for p in files),
            "Wrong byte count in verification.json")
    require(record["total_lines"] == sum(len(p.read_bytes().splitlines()) for p in files),
            "Wrong line count in verification.json")
    print(f"Verified {len(current)} hashes and all {len(files)} project Lean sources, "
          f"including {len(frozen)} frozen files. All {len(FORBIDDEN)} token checks passed.")


def reports(path, expected, required_checks=()):
    text = Path(path).read_text(encoding="utf-8")
    for sig in required_checks:
        require(re.search(rf"^{re.escape(sig)}\s*:", text, re.MULTILINE),
                f"Missing required #check signature {sig} in {path}")
    results = {}
    for line in text.splitlines():
        if "depends on axioms" in line or "does not depend on any axioms" in line:
            require(line.startswith("'"), f"Malformed or indented axiom line in {path}: {line!r}")
    for name, raw in re.findall(r"^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]",
                                 text, re.MULTILINE):
        require(name not in results, f"Duplicate dependency report for {name}")
        names = [item.strip() for item in raw.split(",") if item.strip()]
        require(len(names) == len(STANDARD) and set(names) == STANDARD,
                f"Unexpected dependencies for {name}: {names}")
        results[name] = names
    for name in re.findall(r"^'([^'\n]+)' does not depend on any axioms",
                           text, re.MULTILINE):
        require(name not in results, f"Duplicate dependency report for {name}")
        raise SystemExit(f"Missing standard dependencies for {name}")
    require(set(results) == set(expected),
            f"Wrong theorem list for {path}: {sorted(set(expected) ^ set(results))}")
    return results


def check_reports(main, corollaries):
    combined = {
        **reports(main, MAIN, ("audit_target_fon_der_flaass_conjecture", "audit_fdf_exact_all_N")),
        **reports(corollaries, COROLLARIES),
    }
    record = json.loads((ROOT / "verification.json").read_text(encoding="utf-8"))
    stored = record["axioms"]
    require(set(stored) == set(combined) and
            all(sorted(stored[name]) == sorted(actual) for name, actual in combined.items()),
            "Dependency reports disagree with verification.json")
    print(f"Verified exactly three standard axioms for each of {len(combined)} declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", nargs=2, metavar=("MAIN", "COROLLARIES"))
    args = parser.parse_args()
    if args.reports:
        check_reports(*args.reports)
    else:
        static_checks()
