#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
"""Build the pinned Holland library and check its statements and axiom dependencies."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
SELECTIONS = (
    ("main-comparison.json", "Main"),
    ("counterexample-comparison.json", "Theorem 1.1"),
    ("single-square.json", "Proposition 3.2"),
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    manifest = (ROOT / "proof-sources.sha256").read_text().splitlines()
    listed = set()
    for line in manifest:
        digest, filename = line.split("  ", 1)
        if filename in listed or hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source manifest mismatch for {filename}")
        listed.add(filename)
    files = {p.relative_to(ROOT).as_posix() for p in (ROOT / "Holland").rglob("*.lean")}
    files.update(("Holland.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"))
    if files != listed:
        raise SystemExit(f"Source file list differs from the manifest: {sorted(files ^ listed)}")


def check_axiom_report(report, selections):
    rows = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report, re.M)
    if [name for name, _ in rows] != [name for _, name, _ in selections]:
        raise SystemExit("Lean did not return an axiom report for every selected declaration")
    table = ["| Selection | Declaration | Kind | Transitive axioms |", "| --- | --- | --- | --- |"]
    for (label, name, kind), (_, text) in zip(selections, rows):
        axioms = {a.strip() for a in text.split(",") if a.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(axioms - ALLOWED)}")
        shown = ", ".join(f"`{a}`" for a in sorted(axioms)) or "None"
        table.append(f"| {label} | `{name}` | {kind} | {shown} |")
    recorded = [line for line in (ROOT / "AUDIT.md").read_text().splitlines() if line.startswith("|")]
    if recorded != table:
        raise SystemExit("AUDIT.md differs from the freshly computed selection, declaration, kind or axiom rows")


def axiom_selections():
    selections = []
    for selection, label in SELECTIONS:
        config = json.loads((ROOT.parent / "comparator" / selection).read_text())
        for key, kind in (("theorem_names", "Theorem"), ("definition_names", "Definition")):
            selections.extend((label, name, kind) for name in config[key])
    names = [name for _, name, _ in selections]
    if len(names) != 44 or len(set(names)) != 44:
        raise SystemExit("Expected 44 distinct comparison targets")
    proof_steps = [
        line for line in (SCRIPTS / "proof-step-theorems.txt").read_text().splitlines()
        if line and not line.startswith("#")
    ]
    if len(proof_steps) != 86 or any(not name.startswith("Holland.") for name in proof_steps):
        raise SystemExit("Expected 86 qualified proof-step theorem names")
    if len(set(names + proof_steps)) != len(names) + len(proof_steps):
        raise SystemExit("Repeated declaration in the axiom selections")
    selections.extend(("Proof steps", name, "Theorem") for name in proof_steps)
    return selections


def check_propositions(build_dir):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build_dir), env.get("LEAN_PATH")]))

    def lean(*args, **kwargs):
        return subprocess.run(["lean", "-j1", *map(str, args)], cwd=ROOT, env=env, check=True, **kwargs)

    lean("-R", SCRIPTS, "-o", build_dir / "HeadlineSpec.olean", SCRIPTS / "HeadlineSpec.lean")
    for name in ("StatementAgreement", "DefinitionAgreement", "SingleSquareProbe", "HeadlineProofProbe"):
        lean("-R", SCRIPTS, SCRIPTS / f"{name}.lean")

    selections = axiom_selections()
    names = [name for _, name, _ in selections]
    query = build_dir / "SelectedAxioms.lean"
    query.write_text("module\nimport Holland\n" + "".join(f"#print axioms {n}\n" for n in names))
    report = lean("-R", build_dir, query, stdout=subprocess.PIPE, text=True).stdout
    check_axiom_report(report, selections)


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 2 and sys.argv[1] == "--inside-lake":
        with tempfile.TemporaryDirectory(prefix="holland-check-", dir=ROOT / ".lake") as tmp:
            check_propositions(Path(tmp))
    elif len(sys.argv) == 1:
        check_sources()
        if not (ROOT / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
            subprocess.run(["lake", "exe", "cache", "get"], cwd=ROOT, check=True)
        subprocess.run(["lake", "--no-cache", "build"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", sys.executable, "-I", str(Path(__file__).resolve()), "--inside-lake"],
                       cwd=ROOT, check=True)
        check_sources()
        print("PASS Holland proofs, statement agreement and 130 axiom checks (44 comparator targets and 86 proof-step theorems).")
    else:
        raise SystemExit("Run python3 scripts/verify.py")
