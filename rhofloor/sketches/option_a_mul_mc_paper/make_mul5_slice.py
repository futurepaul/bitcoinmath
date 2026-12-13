#!/usr/bin/env python3
"""Extract a three-declaration review candidate at the documented revision. Requires PyYAML."""

import argparse
import json
import re
import subprocess
from pathlib import Path

import yaml

PIN = "f3863292ebafe1c6f2aeed6f841ffc691950370d"
p = argparse.ArgumentParser(description=__doc__)
p.add_argument(
    "destination", type=Path, help="new directory outside the source checkout"
)
p.add_argument("--repo", type=Path, default=Path("/home/futurepaul/dev/math"))
args = p.parse_args()
repo, dest = args.repo.resolve(), args.destination.resolve()
if dest.is_relative_to(repo) or dest.exists():
    p.error("choose a new directory outside the source checkout")


def fetch(name):
    return subprocess.check_output(
        ["git", "-C", str(repo), "show", PIN + ":mul-mc-finite-ladder/" + name]
    )


def source(name):
    return fetch(name).decode()


def lines(name, *pairs):
    rows = source(name + ".lean").splitlines(keepends=True)
    return "".join("".join(rows[a - 1 : b]) for a, b in pairs)


root = "MulMCFiniteLadder"
keep = {root + "." + s for s in ["Spec", "Foundation.B2Bridge"]}
keep |= {
    root + ".Mul5." + s
    for s in [
        "Core",
        "ZeroSATBase",
        "GenFastBase",
        "CleanTier1Engine",
        "GenZeroSATEngine",
        "Floor",
    ]
    + ["Shard" + str(i) for i in range(20)]
}
files = {
    f: fetch(f)
    for f in [
        "LICENSE",
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        ".gitignore",
    ]
}
seen = set()


def visit(mod):
    if mod in seen:
        return
    seen.add(mod)
    name = mod.replace(".", "/") + ".lean"
    files[name] = fetch(name)
    for sub in re.findall(
        r"^(?:public |meta )*import (MulMCFiniteLadder[.\w]*)",
        files[name].decode(),
        re.M,
    ):
        visit(sub)


visit(root + ".Mul5.Floor")
assert seen == keep and len(seen) == 28
cfg = json.loads(source("comparator.json"))
names = [root + ".mul_5_" + s for s in ["mc_ge_12", "b2_nl_ge_12", "mc_le_13"]]
assert set(names) <= set(cfg["theorem_names"])
cfg["theorem_names"] = names
files["comparator.json"] = json.dumps(cfg, indent=2) + "\n"
files[root + ".lean"] = "module\n\npublic import MulMCFiniteLadder.Mul5.Floor\n"
files["Challenge.lean"] = lines("Challenge", (1, 4), (16, 178), (191, 202), (239, 239))
files["Solution.lean"] = lines("Solution", (1, 4), (13, 21), (37, 51), (97, 97))
files["Audit.lean"] = (
    lines("Audit", (1, 5), (21, 23), (27, 29), (40, 46), (50, 52)).rstrip(",\n")
    + "\n"
    + lines("Audit", (62, 133), (138, 138)).replace("15 headline", "3 headline")
)
for name in names:
    assert all(
        name.split(".")[-1] in files[f + ".lean"]
        for f in ["Challenge", "Solution", "Audit"]
    )
meta = yaml.safe_load(source("formalization.yaml"))
title = "Unrestricted multiplicative complexity of five-coefficient binary polynomial multiplication"
meta["project"].update(name="mul-mc-five", description=title)
meta["sources"][0].update(
    title=title, note="See PROOF.md for the three statements and proof outline."
)
meta["sources"][1]["note"] = "Background on the unrestricted four-coefficient problem."
status = meta["status"]
status["scope"] = (
    "Full binary convolution of lengths five and five. At least 12 ANDs or nonlinear binary gates. A 13-AND witness. The exact minimum remains open."
)
status["main_results"] = [
    e for e in status["main_results"] if e["declaration"] in names
]
assert len(status["main_results"]) == 3
meta["review"]["notes"] = (
    "Self-assessment. Audit.lean compares the shared definitions and three theorem types and checks the transitive axioms. No claim of external review."
)
meta["alignment"]["statements"] = [
    dict(source="PROOF.md", lean=name, module="Solution", status="proved")
    for name in names
]
files["formalization.yaml"] = yaml.safe_dump(meta, sort_keys=False, allow_unicode=True)
files["PROOF.md"] = (
    """# Five coefficients over the binary field

Paul Miller, with AI assistance. This is a slice of the finite ladder at """
    + PIN
    + """.
The three claims concern full convolution on ten inputs and nine outputs.
Free affine operations include constants and reuse of earlier AND gates.
Nine independent quadratic outputs leave at most two excess wire dimensions
in an eleven-gate circuit. The first product outside the rank-two closure
can be absorbed by an affine restriction. Kernel-checked certificates show
the restricted problem cannot be generated with only one excess dimension.
The binary truth-table compiler charges exactly one AND per nonlinear gate.
The upper witness checks Montgomery's 13 products by coefficient expansion.
The results do not decide whether twelve gates suffice. See the references
and review disclosure in formalization.yaml.

"""
)
for name in names:
    files["PROOF.md"] += "- `" + name + "`\n"
files["README.md"] = (
    files["PROOF.md"]
    + """
Check with `lake exe cache get`, `lake build Challenge`,
`lake build --wfail MulMCFiniteLadder Solution Audit`, `lake env lean Audit.lean`
and `lake comparator` using the pinned toolchain. Challenge contains three
intentional placeholders. The source is licensed under Apache-2.0.
"""
)
dest.mkdir(parents=True)
for name, data in files.items():
    path = dest / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode())
print(f"{len(files)} files, {len(list(dest.rglob('*.lean')))} Lean files in {dest}")
