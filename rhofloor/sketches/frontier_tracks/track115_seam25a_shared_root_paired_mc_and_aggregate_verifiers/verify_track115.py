#!/usr/bin/env python3
"""Closed Track 115 inventory, independent finite tests and live audit controls."""
import argparse
import ast
import hashlib
import itertools as it
import json
import math
import os
import re
import resource
import shutil
import stat
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from functools import lru_cache
import runpy
from fractions import Fraction as F
from pathlib import Path
from random import Random

SCRIPT = Path(__file__).absolute()
BASE = SCRIPT.parents[3]
TRACK = "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/"
MASTER = LIB + "Track115.lean"
AUDIT = TRACK + "Audit.lean"
SELF_PATH = TRACK + "verify_track115.py"
ORDER = "Aggregate Bypass Cells Collapse Correction Determinant Dispatch Execution Extension Forest Hierarchy Influence Local Majority Masks Oracle Partition Potential Powers Rectangles Sampling Structural Transfer".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "a544410bd11047ea16e85c1f164882657c760e9e1dcb957ea6bfc590686e781f",
    PAPER + "probe_seam25a.py": "8d493d579d94aefbe590889b06ac6d1dd3db721e4e410e5ab5727b86e906f285",
}
PINS = {
    "RhoFloor/Frontier/Track115.lean": "6e05f2e30e278e2d172f346dc4e4dab3100f649d9f2d4a4740f48eb79b8ae7f9",
    "RhoFloor/Frontier/Track115Aggregate.lean": "c3f34020f830a8d1a98c44e378fdb0c6517bae5698ffafd947daba6502873f52",
    "RhoFloor/Frontier/Track115Bypass.lean": "b11345deb1af7d94149066d0ebe8d4ffc0e8c5b47b13017cdd65fe49a42259ac",
    "RhoFloor/Frontier/Track115Cells.lean": "e01ebf1fb2b8810adb6ce1f58d26acb3e25cd64bc71b56f50edb28d3cd4f2cbd",
    "RhoFloor/Frontier/Track115Collapse.lean": "96aff2e444970dd89b0d003e5b0aa964afef68f881919c045c1c40f5cdb4327d",
    "RhoFloor/Frontier/Track115Correction.lean": "3de0bcc695d0a12856754858ab95994daa3b80e6e9f73d72298be57a94c8cae6",
    "RhoFloor/Frontier/Track115Determinant.lean": "447a14c3fb163aa7193edf48030d320a0ddfe05acead6847777a06621326e8d7",
    "RhoFloor/Frontier/Track115Dispatch.lean": "221f5d679f96cb8585472995930ed996f06c338bf259694b08a7bee409beb4b3",
    "RhoFloor/Frontier/Track115Execution.lean": "93f755cb096069d37f504c941288e9018e0248bdb704677ea181649a1f5ed72f",
    "RhoFloor/Frontier/Track115Extension.lean": "4e0eae36dc312ec51f723e3a78c11faafa321fe4eb99c6c030e3735ee3ccf841",
    "RhoFloor/Frontier/Track115Forest.lean": "ae964263184b18a860dd293430b5dda48f028948fa71c0c8586006dbaab736ae",
    "RhoFloor/Frontier/Track115Hierarchy.lean": "7a29b806959b8aeb4b6ab78a1008b614088531618e941a0553be14e4b63b6c02",
    "RhoFloor/Frontier/Track115Influence.lean": "1cb1d0616e532162c5909eb51bac4cacabc041e1d7e0173e5eee43643511c8a0",
    "RhoFloor/Frontier/Track115Local.lean": "1ef8653c7b7984b28969d2c4325105dd284b930525bf8d4b1b22ab460576d765",
    "RhoFloor/Frontier/Track115Majority.lean": "2b5fb10776a84e8656e6a615cd7e60a0e61d4f6ab72155d73114fa879fc5d38a",
    "RhoFloor/Frontier/Track115Masks.lean": "18150d47af7d68e9a0829dce898445075e122b4f9267be57cd52cbb849cf8ade",
    "RhoFloor/Frontier/Track115Oracle.lean": "0c4690e144ced84e4eebae640203f841f314e12fa9a7c7d79178c8c5ef4c2895",
    "RhoFloor/Frontier/Track115Partition.lean": "0c9397a2933ac04437701e65764aaadb81ff8c067cbec612952b4065470348fb",
    "RhoFloor/Frontier/Track115Potential.lean": "8aaf36414e7da92857cadcd0b232cb0e2febd2d0c332b3b77fde66dc395a039f",
    "RhoFloor/Frontier/Track115Powers.lean": "89d5096f35dededb8fa7ffb49f8e6c78de82a177cbc2c334c569de0e4bf4b8e7",
    "RhoFloor/Frontier/Track115Rectangles.lean": "346ac2adb54e8af109c778c0a7195cf7e723499e40e1a22d1f49e627e86506b0",
    "RhoFloor/Frontier/Track115Sampling.lean": "1de8651a32cf32ef6d926885fba28a36d02d6fa57f0a7c2db5b8c3084927f256",
    "RhoFloor/Frontier/Track115Structural.lean": "e9a0872300cb2e4311d529adba43d381be4c34f4bc53d1c1d9f687c7704efbfc",
    "RhoFloor/Frontier/Track115Transfer.lean": "20884b137fdc0bdca7e26b5194ed299dcaed36d85eca7b6ba20d72fb64237fce",
    "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/TRACK115_BRIEF.md": "a64c6dadd80e8b467b8b35b8febc5b17c86483e721701875c776b56ae6d7e44f",
    "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/TRACK115_LEAN_STATUS.md": "04e1c20aa723150eeca8197531fd73172df2a20b9e3a42e52e4ab5067b71bfca",
    "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/TRACK115_PROOF_DRAFT.md": "e459da9b0a7437fb27be420b37965b09112005f2e8d6cf027d82bd3bf8884977",
    "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/Audit.lean": "1b26f78be64c5643a8aac64f599a0f0a9bddd197f3ec80fa35f24479a3e95655",
}
SELF = "b71c7f18bfab3b6c9c02d7f63e51b55c92929a2ef4704e541c8e9f34f3be9989"
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
PASS = b"""PASS 24 modules, 488 declarations (133 private)
PASS 279 ordered signatures, kernel types, body hashes and direct proofs
Closure 30503 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30380 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lean_ok(data):
    return not any(word.encode() in data.lower() for word in FORBIDDEN) and b"#exit" not in data


def regular(path):
    assert path.exists() and stat.S_ISREG(path.lstat().st_mode), path


def scan(base, root):
    assert stat.S_ISDIR(root.lstat().st_mode), root
    for path in sorted(root.iterdir()):
        mode = path.lstat().st_mode
        assert stat.S_ISDIR(mode) or stat.S_ISREG(mode), path
        yield path.relative_to(base).as_posix(), stat.S_ISDIR(mode)
        if stat.S_ISDIR(mode):
            yield from scan(base, path)


def inventory(script=SCRIPT):
    # Keep the lexical path until every directory and the script itself pass.
    base = script.parents[3]
    assert base.name == "rhofloor" and script == base / SELF_PATH, script
    for directory in (base.parent, base, base / "RhoFloor", base / LIB, base / "sketches",
                      base / "sketches/frontier_tracks", base / TRACK,
                      base / "sketches/blueprints", base / PAPER):
        assert stat.S_ISDIR(directory.lstat().st_mode) and directory == directory.resolve(strict=True), directory
    regular(script)
    assert script == script.resolve(strict=True), script
    expected = {LIB + "Track115" + s + ".lean" for s in ["", *ORDER]}
    expected.update(TRACK + name for name in ("Audit.lean", "TRACK115_BRIEF.md",
        "TRACK115_PROOF_DRAFT.md", "TRACK115_LEAN_STATUS.md", "verify_track115.py"))
    assert set(PINS) | {SELF_PATH} == expected and len(expected) == 29
    files = [name for name, _ in scan(base, base / TRACK)]
    names = {Path(x).name for x in expected}
    prior = []
    for name, directory in scan(base, base / LIB):
        if name in expected:
            assert not directory
            files.append(name)
            continue
        assert not Path(name).name.startswith("Track115"), base / name
        assert Path(name).name not in names, name
        if directory:
            assert name in {LIB + "Track" + n for n in ("28", "38", "43", "51")}, name
            continue
        other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9]\d*)([A-Za-z][A-Za-z0-9_]*)?\.lean", name)
        if other and int(other[1]) > 105:
            regular(base / (LIB + "Track" + other[1] + ".lean"))
            continue
        prior.append(name)
    assert digest("".join(x + "\n" for x in sorted(prior)).encode()) == (
        "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c")
    assert len(files) == len(expected) and set(files) == expected, set(files) ^ expected
    header = b"module\n" + b"".join(
        b"public import RhoFloor.Frontier.Track115" + stem.encode() + b"\n" for stem in ORDER)
    master = (base / MASTER).read_bytes()
    head, sep, _ = master.partition(b"theorem track115_master_capstone :\n")
    assert sep and head == header + b"@[expose] public section\nnamespace RhoFloor.Track115\n\n"
    for name, pin in (FROZEN | PINS | {SELF_PATH: SELF}).items():
        file = base / name
        regular(file)
        data = file.read_bytes()
        if name == SELF_PATH:
            line = b'SELF = "' + SELF.encode() + b'"'
            assert data.count(line) == 1
            data = data.replace(line, b'SELF = "' + b"0"*64 + b'"')
        assert digest(data) == pin, name
        assert len(data.decode().splitlines()) < 1500
        assert b"file" + b"://" not in data and b"/ho" + b"me/" not in data
        if name.endswith(".lean"):
            assert lean_ok(data), name
    # The Stage 1 anchor is intentionally left unchanged. P3-4 applies
    # to this track's account, printed page 7 in the eighth PDF page.
    reference = "https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8"
    for suffix in ("BRIEF", "PROOF_DRAFT", "LEAN_STATUS"):
        doc = (base / TRACK / f"TRACK115_{suffix}.md").read_text()
        assert reference in doc and "21,381" in doc and "28,914" in doc
    modules = sum(name.startswith(LIB) for name in files)
    assert modules == 24 and len(FROZEN) == 2
    return f"Inventory | {len(files)} additions, {modules} modules, {len(FROZEN)} frozen inputs, canonical imports"




WRAP = ("systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 "
        "taskset -c 0 env LEAN_NUM_THREADS=1").split()
MODES = (tuple(STRICT), ("--run",), (*STRICT, "--run"))


def accepts(data, proc):
    return (digest(data) == PINS[AUDIT] and lean_ok(data) and proc.returncode == 0
            and proc.stderr == b"" and proc.stdout == PASS)


@lru_cache(None)
def lean_path():
    p = subprocess.run([*WRAP, "lake", "env", "printenv", "LEAN_PATH"], cwd=BASE,
                       capture_output=True, timeout=120)
    assert p.returncode == 0 and not p.stderr and p.stdout.strip(), p
    return p.stdout.decode().strip()


def run_lean(path, mode=STRICT, extra=()):
    env = dict(os.environ, LEAN_PATH=str(path.parent) + os.pathsep + lean_path())
    return subprocess.run([*WRAP, "lean", *mode, *extra, str(path)],
                          cwd=BASE, env=env, capture_output=True, timeout=240)


def audit_controls():
    src = (BASE / AUDIT).read_bytes()
    row = next(x for x in src.splitlines(True) if b"RhoFloor.Track115.support_cover," in x)
    sig, typ, proof = re.findall(rb"\d+", row.split(b", ", 1)[1])
    main = b"def main : IO Unit := do"
    guard = b"run_cmd do\n  let some pos :="
    first = b"run_cmd do\n  if"
    assert all(src.count(k) == 1 for k in (row, main, guard, first))
    early = b"axiom stray : False\nset_option warningAsError false\n#exit\n"
    master_body = re.search(rb"hash body == (\d+)", src)[1]
    stamp = re.search(rb"let stamp : UInt64 := (\d+)", src)[1]
    with tempfile.TemporaryDirectory(prefix="audit115-") as tmp:
        root = Path(tmp)
        test, helper = root / "Audit.lean", root / "Refresh.lean"
        helper.write_text('import Lean\n#eval do IO.println (hash (← IO.FS.readFile "' +
                          test.as_posix() + '"))\n')

        def refresh(data):
            assert data.count(stamp) == 1
            test.write_bytes(data.replace(stamp, b""))
            result = run_lean(helper)
            assert not result.returncode and result.stdout.strip().isdigit(), result
            edited = data.replace(stamp, result.stdout.strip())
            assert edited != data
            return edited

        def outsider(name, visibility):
            module = root / (name + ".lean")
            module.write_text("module\n" + visibility +
                              " theorem RhoFloor.Track115.outside : True := True.intro\n")
            result = run_lean(module, extra=("-R", str(root), "-o", str(module.with_suffix(".olean"))))
            assert not result.returncode and not result.stderr, result
            return src.replace(b"import Lean\n", b"import Lean\nimport " + name.encode() + b"\n")

        mutants = {
            "public": (outsider("PublicGuest", "public"), b"Outside inventory"),
            "private": (outsider("PrivateGuest", "private"), b"Outside inventory"),
            "assumption": (refresh(src.replace(main, b"axiom stray : False\n" + main)),
                           b"Unexpected local declaration stray"),
            "opaque": (refresh(src.replace(main, b"opaque stray : Nat := 0\n" + main)),
                       b"Unexpected local declaration stray"),
            "missing": (src.replace(row, b""), b"Signature inventory"),
            "signature": (src.replace(row, row.replace(sig, b"17")), b"Signature mismatch"),
            "type": (src.replace(row, row.replace(typ, b"13")), b"Kernel type"),
            "body": (src.replace(row, row.replace(proof, b"11")), b"Kernel type"),
            "master": (src.replace(b"hash body == " + master_body, b"hash body == 27"), b"Master changed"),
            "before-main": (src.replace(main, early + main), b"Unexpected early exit"),
            "before-guard": (src.replace(guard, early + guard), b"Unexpected early exit"),
            "interposed": (src.replace(guard, b"#check Nat\n" + guard), b"Interposed command"),
            "trailing": (src + b"#check Nat\n", b"Final body"),
            "seal": (src.replace(stamp, b"1"), b"Audit source seal"),
            "pre-guard": (src.replace(first, early + first), None),
            "dummy-main": (src.replace(first, b"def main : IO Unit := pure ()\n" + early + first), None),
        }
        positives, rejections = [], []
        for mode in MODES:
            test.write_bytes(src)
            good = run_lean(test, mode)
            assert accepts(src, good), good
            for name, (bad, reason) in mutants.items():
                test.write_bytes(bad)
                proc = run_lean(test, mode)
                if reason is not None:
                    assert proc.returncode and reason in proc.stdout + proc.stderr, (name, proc)
                else:
                    assert b"PASS" not in proc.stdout and b"#exit" in bad
                    assert proc.returncode == int("--run" in mode and name == "pre-guard"), (name, proc)
                assert not accepts(bad, proc) and not accepts(bad, good)
                assert not accepts(src, proc) and proc.stdout != PASS
                rejections.append((mode, name))
            for altered in (PASS[:-1], PASS + b"\n", PASS.replace(b"279", b"217"), PASS*2):
                assert not accepts(src, subprocess.CompletedProcess([], 0, altered, b""))
            positives.append(mode)
        families = ("public private assumption opaque missing signature type body master before-main "
                    "before-guard interposed trailing seal pre-guard dummy-main").split()
        assert positives == [tuple(STRICT), ("--run",), (*STRICT, "--run")]
        assert rejections == list(it.product(positives, families))
        print(f"Audit controls | {len(positives)} positives, {len(families)} families, {len(rejections)} rejections")


# The original probe emits peak RSS only. Observe its completed frames without
# rewriting or importing a modified copy. CPU time is tracked separately.
OBSERVER = r"""
import json, resource, runpy, sys
from collections import Counter
m = sys.monitoring
m.use_tool_id(4, "track115")
seen = Counter()
def completed(code, offset, result):
    if code.co_filename != sys.argv[1] or code.co_name not in {"paired", "forest"}:
        return m.DISABLE
    scope = sys._getframe(1).f_locals
    if code.co_name == "paired":
        if scope["audit"]:
            seen["descriptions"] += 1
            seen["leaves"] += len(scope["floor"])
    else:
        seen["ordinary" if scope["correction"] is None else "correction"] += 1
m.register_callback(4, m.events.PY_RETURN, completed)
m.set_events(4, m.events.PY_RETURN)
runpy.run_path(sys.argv[1], run_name="__main__")
m.set_events(4, 0)
with open(sys.argv[2], "w") as fp:
    json.dump([seen, str(resource.getrusage(resource.RUSAGE_SELF).ru_utime)], fp)
"""


def validate_probe(data, cpu, seen):
    assert re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", cpu) and 0 < float(cpu) < math.inf
    assert seen == dict(descriptions=21381, leaves=28914, ordinary=1202, correction=1092)
    lines = data.splitlines(keepends=True)
    assert len(lines) == 11 and re.fullmatch(rb"PASS [1-9][0-9]* KiB\n", lines[-1])
    fixed = b"".join(lines[:-1])
    assert digest(fixed) == "52741e8e0153b8d7518af6175a66a98dbb1134c8fc1ae25cecc58b3943514a63"
    assert digest(fixed + b"PASS <rss> KiB\n") == "24a42ebf27210b50e8123d15e658c474060cb54af1351031a6028b47c0df655c"
    for i, label, want in (
        (1, b"structural checks", {"forests": 2294, "seal bypass": 373, "ordinary bypass": 367, "only on graph": 78}),
        (5, b"cyclic and Gaussian checks", {"cyclic primal": 879, "cyclic dual": 321}),
        (6, b"joint masks passed", {"complete joint guess": 1037, "pruned": 319, "mask trials": 62770}),
        (7, b"circuits", {"empty": 1, "all one": 4096, "all two": 16384, "random": 1300,
                          "per-history audits": 21381, "skipped rows": 167727, "both streams": 759,
                          "mask trials": 260810, "b avoided": 5405, "pruned": 4289})):
        hit = re.fullmatch(label + rb" Counter\((\{[^\n]+\})\)\n", lines[i])
        actual = ast.literal_eval(hit[1].decode())
        assert all(type(v) is int for v in actual.values()) and want.items() <= actual.items()
    assert lines[9] == b"local checks passed 11 289\n"


def frozen_replay():
    with tempfile.TemporaryDirectory(prefix="probe115-") as tmp:
        meta = Path(tmp) / "stats"
        proc = subprocess.run([*WRAP, "nice", "-n", "10", "prlimit", "--as=1073741824:1073741824",
                               "python3", "-W", "error", "-B", "-c", OBSERVER,
                               str(BASE / PAPER / "probe_seam25a.py"), str(meta)],
                              cwd=BASE, capture_output=True, timeout=600)
        assert not proc.returncode and not proc.stderr, proc
        seen, cpu = json.loads(meta.read_text())
        validate_probe(proc.stdout, cpu, seen)
        print(f"Frozen replay | {seen['descriptions']} descriptions audited per history, "
              f"{seen['leaves']} compared leaves, {seen['ordinary']} ordinary + "
              f"{seen['correction']} correction calls through one simulator")
        return proc.stdout, cpu, seen


EPS, NU, MU = F(4857, 100000), F(1483, 1000), F(1237, 200000)
SAVE, DELTA = 1-2*EPS, F(1779, 20000)
B0 = F(2777, 4000)


def certificates():
    q = 10**9

    def upper(n, d, u):
        assert (u-1)**d << n < q**d <= u**d << n
        return F(u, q)

    a, x, v = upper(11451, 20000, 672427206), upper(8371, 20000, 748176212), upper(2777, 4000, 618030525)
    assert (a+a*a)**20000 < 1 << 3388 and (x*(1+x*a))**20000 < 1 << 3388
    assert 3**8549 < 2**13552 and v+v*v < 1 and B0*(1+2*F(1101, 5000)) <= 1
    assert F(1101, 5000)*F(399, 250)+F(2798, 5000) == F(9110392, 10**7)
    assert F(31581*250-8371*399, 250*20000) == F(9110442, 10**7) < 1-DELTA
    phi = F(161804, 100000)
    assert 1+1/phi < phi and phi**4000 < 2**2777
    assert (1-F(5871, 10000))/(2*(1+F(13, 4)))-EPS == F(11, 1700000)
    assert NU-(1-EPS+F(13, 17)*B0) == F(143, 212500)
    assert F(2239, 46000) > F(73, 1500)
    assert F(50220, 100000)**16000 * 2**15899 > 1 and F(150220, 100000)**10000 < 2**5871
    assert F(46630, 100000)**10000 * 2**11007 > 1 and F(146630, 100000)**5000 < 2**2761
    B, Z, T = (F(u, 10**6) for u in (1010702, 940762, 996137))
    assert (1+NU)*MU < F(61, 3972) and B**3972 > 2**61
    assert -DELTA+(DELTA+EPS)*MU < -F(305, 3462) and Z**3462*2**305 > 1
    assert -SAVE*MU < -F(12, 2149) and T**2149*2**12 > 1
    assert B/2+B*B*(T+Z)/4 == F(999995556167383699, 10**18) < 1 < B/2+B*B*(1+Z)/4
    assert B*(1+Z)/2 == F(490383008731, 500000000000) < 1 and 0 < Z < T < 1
    assert 1-EPS*MU == F(19993991891, 20000000000) < F(149959339, 150000000)
    assert 1/(1-EPS*MU) == F(20000000000, 19993991891)
    assert 2+88 == 90 and F(1, 2**89) < F(1, 2) and F(23210*90, 28371)+9 < F(92, 100)*90


def dispatch(l, b, f, q, j):
    A, L, e = (F(13, 4), F(5871, 10000), EPS) if f else (F(18, 5), F(5522, 10000), F(2239, 46000))
    X, Y, V = l+(1+B0)*f, q+j+q*L, l+f-q+q*L
    bound = (1-e)*l+e*b+NU*f
    assert (Y <= V) == (2*q+j <= l+f)
    assert (A*X+min(Y, V))/(1+A) <= bound
    M = math.ceil((X-Y)/((1+A)*(1-B0))) if Y <= V else 0
    if Y <= V:
        assert M >= 0 and max(Y+A*(1-B0)*M, X-(1-B0)*M) <= bound+A*(1-B0)
    return M, bound


def parity(v):
    return v.bit_count() & 1


def span(rows):
    vectors = {0}
    for r in rows:
        vectors |= {x ^ r for x in vectors}
    return vectors


def selected(rows, mask):
    v = 0
    for i, row in enumerate(rows):
        if mask >> i & 1:
            v ^= row
    return v


def mask_keys(m):
    # Explicitly enumerate all triangular matrices and both choices of a
    # possibly dependent check family, independently of the replay loop.
    return it.product(range(2**(m*(m-1)//2)), range(2**m), range(4))


def reverse_case(m, matrix, base, family):
    rows = [matrix >> (i*(i-1)//2) & ((1 << i)-1) for i in range(m)]
    bits = (1 << m)-1
    live = sum(bool(r) << i for i, r in enumerate(rows))
    l, b = live.bit_count(), m-live.bit_count()
    common = ((), (0,), (bits,), (base, base))[family]
    f = len(common)
    full = span(rows+list(common))
    proj = {x & live for x in full}
    q = len(proj).bit_length()-1
    j = len(full).bit_length()-1-q
    assert 0 <= j <= b and len(full) == 1 << (q+j)
    cut, bill = dispatch(l, b, f, q, j)
    alpha, beta, c1 = live | (base & bits), (matrix ^ 5) & bits, (matrix ^ 3) & bits
    live_order = [i for i in reversed(range(m)) if rows[i]]
    shifts = tuple(selected(common, a) for a in range(1 << f))
    visits = defaultdict(set)
    true, scan, guessed, all_cases = 0, 0, 0, []
    # Enumerate the two masks on all columns and the live projection.
    pivots = 0
    for i in live_order:
        extend = pivots | (1 << i)
        if len({v & extend for v in proj}) > 1 << pivots.bit_count():
            pivots = extend
    assert pivots.bit_count() == q
    attempts, patterns = 0, set()
    for u in full:
        t = base ^ u
        if (pivots & ~t).bit_count() < cut:
            attempts += 1
            if (live & ~t).bit_count() < cut:
                for w in proj:
                    patterns.add((t, w))
                    attempts += 1
    for x in range(1 << m):
        A, B = x, (x >> 1) ^ c1
        y, target = x & ((1 << f)-1), family & ((1 << f)-1)

        def trace(a, d):
            z = 0
            for i, row in enumerate(rows):
                z |= (a >> i & 1) * ((d >> i & 1) ^ parity(row & z)) << i
            return z
        left, right = trace(A, B), trace(A ^ alpha, B ^ beta)
        check = lambda z: sum(parity(z & r) << i for i, r in enumerate(common))
        if check(left) == y and check(left ^ right) == target:
            true += (-1)**(parity(left & (base ^ c1)) ^ parity(right & c1))
        for a, h in it.product(range(1 << f), repeat=2):
            t0, d0 = base ^ shifts[a], c1 ^ shifts[h]
            raw = parity(a & y) ^ parity(h & target)
            # Scan only live rows. Distinct prefixes count the feasible
            # affine fibers before the next branch, with a fixed.
            t, d, path, zeros = t0, d0, 0, 0
            if cut <= l:
                visits[0].add((a, 0))
            for depth, i in enumerate(live_order, 1):
                p = ((t & A) ^ (alpha & d)) >> i & 1
                zeros += 1-(t >> i & 1)
                path = 2*path+p
                if zeros+l-depth >= cut:
                    visits[depth].add((a, path))
                if p:
                    t ^= rows[i]
                    if not (A >> i & 1):
                        d ^= rows[i]
            p, v = (t & A) ^ (alpha & d), d & (A ^ alpha)
            assert t == t0 ^ selected(rows, p) and d == d0 ^ selected(rows, v)
            term = (-1)**(raw ^ parity(p & B) ^ parity(v & beta))
            assert term == (-1)**(raw ^ parity(left & (t0 ^ d0)) ^ parity(right & d0))
            if zeros >= cut:
                scan += term
            hits = []
            for g, w in patterns:
                partial = (c1 ^ w) & live
                pp = ((g & A) ^ (alpha & partial)) & live
                vv = partial & (A ^ alpha)
                recovered = d0 ^ selected(rows, vv)
                if g != t0 ^ selected(rows, pp) or (recovered & live) != partial:
                    continue
                pp, vv = (g & A) ^ (alpha & recovered), recovered & (A ^ alpha)
                hits.append((g, recovered))
                guessed += (-1)**(raw ^ parity(pp & B) ^ parity(vv & beta))
            assert hits == ([(t, d)] if zeros < cut else [])
            all_cases.append((x, a, h))
    assert all_cases == list(it.product(range(2**m), range(2**f), range(2**f)))
    assert scan+guessed == true*4**f
    # The guess-only branch also has a work bill, even when no scan starts.
    work = max([attempts, *(len(level) for level in visits.values())])
    assert work <= 2**(math.ceil(bill)+3), (m, matrix, base, family, cut, work)
    if cut > l:
        assert not visits and attempts > 0
    return cut > l, bool(visits and attempts)


def block(d):
    L = 1 << d
    linear = [sum(((a&x).bit_count()%2)<<x for x in range(L)) for a in range(L)]
    affine = linear + [((1<<L)-1)^v for v in linear]
    @lru_cache(None)
    def canonical(v):
        return min(v^w for w in affine)
    def degree(v):
        for i in range(d):
            v ^= (v & sum(1<<x for x in range(L) if not (x>>i)&1)) << (1<<i)
        return max([x.bit_count() for x in range(L) if v>>x&1]+[0])
    square = Counter(canonical(a&b) for a,b in it.product(affine,repeat=2))
    @lru_cache(None)
    def accepted(v):
        return degree(v)<=2
    @lru_cache(None)
    def nextgate(a,b):
        return Counter(z for u,v in it.product(affine,repeat=2) if accepted(z:=canonical((a^u)&(b^v))))
    good = 0
    for a,b in it.product(square,repeat=2):
        for z,n in nextgate(a,b).items():
            good+=square[a]*square[b]*n*sum(nextgate(z,canonical(a^b)).values())
    return good,len(affine)**8,F(good*L**3,len(affine)**8)


def structure_case(n, code):
    # Two distinguishable operand slots per gate, with actual repeated
    # uses permitted. Slot bits have i predecessors at gate i.
    slots = []
    for i in range(n):
        mask = (1 << i)-1
        slots.append((code & mask, (code >> i) & mask))
        code >>= 2*i
    assert code == 0
    uses = [[(i, side) for i, row in enumerate(slots) for side, v in enumerate(row) if v >> j & 1]
            for j in range(n)]
    shared = {j for j, u in enumerate(uses) if len(u) > 1}
    ancestors = set(shared)
    for i in reversed(range(n)):
        if i in ancestors:
            ancestors.update(j for j in range(i) if (slots[i][0] | slots[i][1]) >> j & 1)
    trees = {j: set() for j in shared}
    for i in range(n):
        k = i
        while len(uses[k]) == 1:
            k = uses[k][0][0]
        if k in shared:
            trees[k].add(i)
    assert set().union(*trees.values()) == ancestors
    assert sum(map(len, trees.values())) == len(ancestors)
    charges, sizes = [], []
    narrow = True
    for i, row in enumerate(slots):
        children = [{j for j in range(i) if v >> j & 1 and j not in shared} for v in row]
        assert children[0].isdisjoint(children[1])
        outgoing = [sum(charges[j] for j in side) for side in children]
        charges.append(max(1, max(outgoing)-1))
        sizes.append(1+sum(sizes[j] for side in children for j in side))
        assert all(x <= charges[-1]+1 for x in outgoing) and charges[-1] <= sizes[-1]
        if i in ancestors:
            narrow &= max(map(len, children)) <= 2
        if i in shared:
            assert sizes[i] == len(trees[i])
    J = sum(charges[i] for i in shared)
    assert len(shared) <= J <= len(ancestors) and (not narrow or J == len(shared))


def degree_case(k, mask):
    rows = [mask >> (i*k) & ((1 << k)-1) for i in range(k)]
    determinant = sum(all(rows[j] >> p[j] & 1 for j in range(k))
                      for p in it.permutations(range(k))) % 2
    x = (mask*19+1) % (1 << k)
    top = sum((x ^ selected(rows, subset)) == (1 << k)-1 for subset in range(1 << k)) % 2
    assert top == determinant == int(len(span(rows)) == 1 << k)
    return top


def sampler():
    points = list(it.product(range(2), repeat=4))
    law = {(x,y,l,t): F(int(l == x*y), 8) for x,y,l,t in points}
    sign = lambda x,y,l,t: (-1)**(x*y ^ l)
    tv = sum(abs(law[z]-F(1,16)) for z in points)/2
    gap = sum((law[z]-F(1,16))*sign(*z) for z in points)
    assert tv == F(1,2) and gap == 1
    assert sum(law[z] for z in points if sign(*z) < 0) == 0
    assert sum(sign(*z) < 0 for z in points) == 8
    assert sum(abs((law[z]-F(1,16))) for z in points) == 1
    assert all(abs(sum((law[z]-F(1,16))*(-1)**parity(a&i) for i,z in enumerate(points))) <= F(1,2)
               for a in range(16))


def rank_q(rows):
    pivots = {}
    for row in rows:
        r = list(map(F, row))
        for i, val in enumerate(r):
            if not val:
                continue
            if i not in pivots:
                pivots[i] = [v/val for v in r]
                break
            r = [v-val*w for v,w in zip(r,pivots[i],strict=True)]
    return len(pivots)


def verifier_case(seed):
    rng = Random(250000+seed)
    universe = set(range(8))
    dictionary = {x for x in universe if rng.randrange(5) == 0}
    shifts = sorted({rng.randrange(1,8) for _ in range(4)})
    image = [{x for x in universe if parity(x & a) == b} for a,b in
             ((rng.randrange(8),rng.randrange(2)) for _ in range(5))]
    terms = [(rng.choice(shifts), rng.randrange(-3,4), rng.choice(image)) for _ in range(6)]
    d, a, im = terms[0]
    terms.append((d,-a,im))
    W = {(x,d): sum(a*((x in im)+((x ^ d) in im)) for e,a,im in terms if d == e)
         for x in universe for d in shifts}
    M = [[W.get((x,x^y),0) for y in range(8)] for x in range(8)]
    R, live = rank_q(M), {x for x in universe if any(M[x])}
    assert R <= len(live) <= len(shifts)*R and M == list(map(list,zip(*M)))
    for k in range(4):
        for i in range(1 << k):
            cylinder = {x for x in universe if x >> (3-k) == i}
            assert (sum(W[x,d]**2 for x in cylinder for d in shifts)>0) == bool(live & cylinder)
    sign = [rng.choice((-1,1)) for _ in range(8)]
    channel = lambda d,f: sum(W[x,d]*f[x]*f[x^d] for x in universe)
    total = lambda f: sum(channel(d,f) for d in shifts)
    assert total(sign) == 2*sum(a*sum(sign[x]*sign[x^e] for x in im) for e,a,im in terms)
    # The identity is itself a separating linear hash here.
    for d in shifts:
        assert sum((-1)**parity(r&d)*total([v*(-1)**parity(r&x) for x,v in enumerate(sign)])
                   for r in universe) == 8*channel(d,sign)
        rep = lambda x: min(x, x^d)
        inserted = 0
        for e,a,im in terms:
            if d != e:
                continue
            for piece in (im, {x^d for x in im}):
                flip = [(-v if x != rep(x) and rep(x) in piece else v) for x,v in enumerate(sign)]
                inserted += a*(channel(d,sign)-channel(d,flip))
        assert inserted == 2*sum(W[x,d]**2*sign[x]*sign[x^d] for x in universe)
    residual = universe-dictionary
    incident = {x: frozenset(i for i,S in enumerate(image) if x in S) for x in residual}
    D = max(map(len,incident.values()),default=0)
    for bound in range(6):
        conflict = any(set.intersection(residual,*(image[i] for i in inds))
                       for inds in it.combinations(range(5),bound+1))
        assert conflict == (D > bound)
    key = {x: frozenset((i,parity((i+1)&x)) for i in incident[x]) for x in residual}
    cells = {}
    for width in reversed(range(D+1)):
        for inds in it.combinations(range(5),width):
            for values in it.product(range(2),repeat=width):
                T = frozenset(zip(inds,values,strict=True))
                cells[T] = sum(T <= k for k in key.values())-sum(n for S,n in cells.items() if T < S)
                assert cells[T] == sum(k == T for k in key.values())
    assert sum(cells.values()) == len(residual)
    # Four prescriptions on cosets, including coincidences and zero directions.
    rows = [(rng.randrange(8),span([rng.randrange(8)]),rng.randrange(-3,4)) for _ in range(4)]
    forced = [{x^a for x in U} for a,U,c in rows]
    conflict = False
    for i,(a,U,c) in enumerate(rows):
        for j,(b,V,e) in enumerate(rows):
            same = (a^b) in {x^y for x in U for y in V}
            assert same == bool(forced[i] & forced[j])
            conflict |= same and c*e < 0
    def penalty(word):
        return sum(c*(word >> x & 1)-min(0,c) for i,(_,_,c) in enumerate(rows) for x in forced[i])
    assert (min(map(penalty, range(256))) == 0) == (not conflict)


def splice_case(tag):
    # Tagged raw affine reads and products. Only zero tag coefficients pass.
    def reads(x, t):
        vals = [parity((i+1)&x) ^ (t & (tag >> i)) for i in range(4)]
        return (vals[0] & vals[1]) ^ (vals[2] & vals[3]) ^ (t & (tag >> 4))
    slices = [tuple(reads(x,t) for x in range(4)) for t in (0,1)]
    assert tag or slices[0] == slices[1]
    diag = {(x,x) for x in range(16)}
    assert all((x,y) not in diag for x,y in it.permutations(range(16),2))
    assert (0,0) in diag and (1,1) in diag and (0,1) not in diag


def check_dispatch():
    done = []
    for l,b,f in it.product(range(7), repeat=3):
        for q in range(l+1):
            for j in range(b+1):
                dispatch(l,b,f,q,j)
                done.append((l,b,f,q,j))
    assert done == [(l,b,f,q,j) for l in range(7) for b in range(7) for f in range(7)
                    for q,j in it.product(range(l+1),range(b+1))], "dispatch sequence"
    print(f"Clocks | {len(done)} dispatch cases, exact powers and late-success discount")


def check_tree():
    trees = []
    for n in range(5):
        for code in range(1 << (n*(n-1))):
            structure_case(n, code)
            trees.append((n, code))
    assert trees == [(n,i) for n,count in enumerate((1,1,4,64,4096)) for i in range(count)], "tree sequence"
    return trees


def check_block():
    ratios = []
    for d in (3,4):
        good, all_forms, ratio = block(d)
        assert 0 < good < all_forms and ratio < 512
        ratios.append((d, good, all_forms, ratio))
    assert ratios == [(3,1308491776,2**32,F(9983,64)),(4,38583402496,2**40,F(9199,64))], "block sequence"
    return ratios


def check_mask():
    masks, omitted, both = [], 0, 0
    for m in range(4):
        for mat,base,family in it.product(range(1 << (m*(m-1)//2)), range(1 << m), range(4)):
            skip, two = reverse_case(m,mat,base,family)
            omitted += skip
            both += two
            masks.append((m,mat,base,family))
    assert masks == [(m,*key) for m in (0,1,2,3) for key in mask_keys(m)], "mask sequence"
    assert omitted and both
    print(f"Reverse | {len(masks)} work checks, {omitted} guess-only, {both} dual-stream")


def check_degree():
    det = []
    for k in range(2,5):
        rank = 0
        for mask in range(1 << (k*k)):
            rank += degree_case(k, mask)
            det.append((k,mask))
        assert rank == math.prod((1 << k)-(1 << i) for i in range(k))
    assert det == [(k,i) for k,count in ((2,16),(3,512),(4,65536)) for i in range(count)], "degree sequence"
    print(f"Sampling | {len(det)} determinant checks, sign gap 1 and total variation 1/2")


def check_verifier():
    verifier = []
    for seed in range(96):
        verifier_case(seed)
        verifier.append(seed)
    assert verifier == list(range(0,96,1)), "verifier sequence"
    return verifier


def check_tag():
    tags = []
    for tag in range(32):
        splice_case(tag)
        tags.append(tag)
    assert tags == list(range(2**5)), "tag sequence"
    return tags



def check_additive():
    completed = []
    for u,v in it.product(range(16),repeat=2):
        # Unequal images use different observations and different predictors.
        left = [u >> i & 1 for i in range(4)]
        right = [v >> i & 1 for i in range(4)]
        def best(word, labels):
            def cost(p):
                return sum(x != y for x,y in zip(word,p,strict=True))
            def vote(label):
                vals = [x for x,l in zip(word,labels,strict=True) if l == label]
                return int(2*sum(vals)>len(vals))
            prediction = [vote(l) for l in labels]
            assert cost(prediction) == min(cost([table[l] for l in labels])
                                           for table in it.product(range(2),repeat=2))
            return prediction,cost(prediction)
        a,e = best(left,[0,0,1,1])
        b,f = best(right,[0,1,0,1])
        distance = lambda x,y: sum(i^j for i,j in zip(x,y,strict=True))
        assert abs(distance(left,right)-distance(a,b)) <= e+f
        completed.append((u,v))
    assert completed == [(i//16,i%16) for i in range(256)], "additive sequence"
    print(f"Additive | {len(completed)} unequal-image prediction comparisons")


def replay():
    # Compare ordered, completed identities. The reference domains below use
    # separate enumerations to detect shifted or repeated cases of equal size.
    certificates()
    sampler()
    check_dispatch()
    trees = check_tree()
    ratios = check_block()
    print(f"Structure | {len(trees)} slot graphs, scaled probabilities {ratios[0][-1]} and {ratios[1][-1]}")
    check_mask()
    check_history()
    check_degree()
    check_additive()
    verifier = check_verifier()
    tags = check_tag()
    print(f"Verifiers | {len(verifier)} signed, cell and local tests, {len(tags)} tag masks")


def val(row, x, z):
    a, b, c = row
    return parity(a & x) ^ parity(b & z) ^ c


def trace(program, x, side):
    z = 0
    for i, (a, b, u, v) in enumerate(program):
        z |= (val(a, x, z) ^ u*side)*(val(b, x, z) ^ v*side) << i
    return z


def row_map(rows):
    return {selected(rows,t):t for t in range(1 << len(rows))}


def history(program, d):
    basis, idle, oriented, answers = [], [], [], 0

    def ask(row):
        nonlocal answers
        if row not in span(basis+[1 << j for j in idle]):
            answers |= parity(row & d) << len(basis)
            basis.append(row)
        return parity(row & d)

    zeros = late = 0
    for i, (a, b, u, v) in enumerate(program):
        known = span(basis+[1 << j for j in idle])
        if a[1] not in known:
            if b[1] in known:
                a, b, u, v = b, a, v, u
            elif a[1] ^ b[1] in known:
                a = (a[0]^b[0], a[1]^b[1], a[2]^b[2]^1)
                u ^= v
        two = a[1] not in known
        start = len(basis)
        failure = ask(a[1]) == u
        if failure:
            if ask(b[1]) != v:
                a, b, u, v = b, a, v, u
            else:
                if d >> i & 1:
                    return None
                idle.append(i)
        if two:
            assert len(basis)-start == 1+failure
        if i not in idle:
            now = span(basis+[1 << j for j in idle])
            assert a[1] in now
            zeros += b[1] in now
            if two and failure:
                assert b[1] in now
                late += 1
        oriented.append((a, b, u, v))
    return tuple(basis), answers, tuple(idle), tuple(oriented), zeros, late


def project(rows, z):
    return sum(parity(r & z) << i for i, r in enumerate(rows))


def audit_leaf(program, leaf, domain):
    rows, w, idle, oriented, zeros, late = leaf
    assert late <= zeros
    s, f, u = len(program), len(rows), len(idle)
    assert len(span(list(rows)+[1 << i for i in idle])) == 2**(f+u)
    assert set(domain) == {d for d in range(1 << s) if project(rows, d) == w
                           and all(not (d >> i & 1) for i in idle)}
    assert len(domain) == 2**(s-f-u)
    fixed, reduced, actual = Counter(), Counter(), Counter()
    for x in range(4):
        left, right = trace(program, x, 0), trace(program, x, 1)
        if left ^ right in domain:
            actual[x, left, right] += 1
        for d, z in it.product(domain, range(1 << s)):
            for i, (a, b, a1, b1) in enumerate(program):
                al, be = a1 ^ parity(a[1] & d), b1 ^ parity(b[1] & d)
                l, r, bit = val(a, x, z), val(b, x, z), d >> i & 1
                if al or be:
                    if bit != (be*l ^ al*r ^ al*be) or z >> i & 1 != bit*(l if al else r):
                        break
                elif bit or z >> i & 1 != l*r:
                    break
            else:
                fixed[x, z, z ^ d] += 1
        for y, pins in it.product(range(1 << f), range(1 << u)):
            z = zz = k = skipped = 0
            for i, (a, b, _, b1) in enumerate(oriented):
                known = row_map(list(rows)+[1 << j for j in idle[:k]])
                common = y | (sum((z >> j & 1) << t for t, j in enumerate(idle[:k])) << f)
                l = val(a, x, 0) ^ parity(common & known[a[1]])
                if i in idle:
                    if pins >> k & 1 != l:
                        break
                    k += 1
                    v = l*(val(b, x, 0) ^ parity(common & known[b[1]]))
                    z |= v << i
                    zz |= v << i
                else:
                    if b[1] in known:
                        skipped += 1
                        r0 = val(b,x,0) ^ parity(common & known[b[1]])
                        r1 = val(b,x,0) ^ parity((common ^ w) & known[b[1]]) ^ b1
                    else:
                        r0, r1 = val(b,x,z), val(b,x,zz)^b1
                    z |= l*r0 << i
                    zz |= (1-l)*r1 << i
            else:
                assert skipped >= zeros
                if project(rows, z) == y and project(rows, z ^ zz) == w:
                    reduced[x, z, zz] += 1
    assert fixed == reduced == actual and all(n == 1 for n in actual.values())


def check_history():
    # Adapt Track 114's fixed-difference test, now substituting both
    # known operands and charging only locally guaranteed zero rows.
    descriptions, total, late = [], 0, 0
    for trial in range(288):
        rng = Random(trial+115000)
        s = trial%6
        def row(i):
            return rng.randrange(4), rng.randrange(1 << i), rng.randrange(2)
        gates = [(row(i),row(i),rng.randrange(2),rng.randrange(2)) for i in range(s)]
        if trial == 5:
            gates = [((1,0,0),(2,0,0),1,0), ((2,0,0),(1,0,0),1,0),
                     ((0,1,0),(0,2,0),0,0)]
        flats = defaultdict(list)
        for d in range(1 << len(gates)):
            leaf = history(gates,d)
            if leaf is not None:
                flats[leaf].append(d)
        assert sum(F(1, 2**len(l[0])) for l in flats) == 1
        B, Z, T = F(1010702,10**6), F(940762,10**6), F(996137,10**6)
        assert sum((B/2)**len(l[0])*Z**len(l[2])*T**l[4] for l in flats) <= 1
        checked = []
        for leaf, domain in flats.items():
            audit_leaf(gates,leaf,domain)
            checked.append((leaf,tuple(domain)))
            late += leaf[5]
        assert checked == [(key,tuple(values)) for key,values in flats.items()]
        total += len(checked)
        descriptions.append(trial)
    assert descriptions == list(range(6*48)), "history sequence"
    assert late > 0
    print(f"History | {len(descriptions)} descriptions, {total} fixed/reduced/actual comparisons, {late} late successes")


def must_fail(action, reason):
    try:
        action()
    except AssertionError as exc:
        if reason is not None:
            assert exc.args == (reason,), exc
        return
    raise AssertionError(f"unexpected acceptance for {reason}")


def inventory_controls():
    with tempfile.TemporaryDirectory(prefix="inventory115-") as tmp:
        base = Path(tmp) / "rhofloor"
        for directory in (LIB, TRACK, PAPER):
            shutil.copytree(BASE / directory, base / directory, symlinks=True)
        script = base / SELF_PATH
        inventory(script)
        symlinks = []
        for path in (base, base / "RhoFloor", base / LIB, base / "sketches",
                     base / "sketches/frontier_tracks", base / TRACK,
                     base / "sketches/blueprints", base / PAPER, script):
            moved = path.rename(path.with_suffix(".moved"))
            path.symlink_to(moved)
            must_fail(lambda: inventory(script), path)
            path.unlink()
            moved.rename(path)
            symlinks.append(path.relative_to(base).as_posix())
        assert symlinks == [".","RhoFloor",LIB.rstrip("/"),"sketches","sketches/frontier_tracks",
                            TRACK.rstrip("/"),"sketches/blueprints",PAPER.rstrip("/"),SELF_PATH]
        lib = base / LIB
        sibling = lib / "Track924713.lean"
        helper = lib / "Track924713Payload.lean"
        assert not sibling.exists() and not helper.exists()
        helper.touch()
        must_fail(lambda: inventory(script), sibling)
        sibling.touch()
        inventory(script)
        stray = []
        for stem in ("Track1150","Track1150Payload","Track115Stray"):
            path = lib / (stem + ".lean")
            path.touch()
            must_fail(lambda: inventory(script), path)
            path.unlink()
            stray.append(stem)
        assert stray == ["Track1150","Track1150Payload","Track115Stray"]
        # Also reject the longer prefix even in the presence of its master.
        (lib / "Track1150.lean").touch()
        (lib / "Track1150Payload.lean").touch()
        must_fail(lambda: inventory(script), lib / "Track1150.lean")
        (lib / "Track1150.lean").unlink()
        (lib / "Track1150Payload.lean").unlink()
        inventory(script)
        print("Inventory controls | 9 symlinks, reserved prefixes, orphan and sibling coexistence")

        # Change live drivers, recompute the normalized source seal and run
        # the edited code. Each rejection must name the completed sequence.
        original = script.read_text()
        cases = {
            "dispatch": ("range(7), repeat=3", "range(7)", 7),
            "tree": ("range(5):\n        for code", "range(5)", 5),
            "block": ("(3,4):\n        good", "(3,4)", 2),
            "mask": ("range(4):\n        for mat", "range(4)", 4),
            "history": ("range(288):\n        rng", "range(288)", 288),
            "degree": ("range(2,5):\n        rank", "range(2,5)", 3),
            "additive": ("range(16),repeat=2):\n        # Unequal", "range(16)", 16),
            "verifier": ("range(96):\n        verifier_case", "range(96)", 96),
            "tag": ("range(32):\n        splice_case", "range(32)", 32),
        }
        rejected = []
        for name, (anchor, seq, n) in cases.items():
            vals = list(range(2,5)) if name == "degree" else [3,4] if name == "block" else list(range(n))
            for kind, change in (("short", vals[:-1]), ("shift", vals[1:]+vals[:1]),
                                 ("duplicate", vals[:-1]+vals[:1])):
                pattern = "for " + {"dispatch":"l,b,f in it.product(", "tree":"n in ", "block":"d in ",
                                    "additive":"u,v in it.product(", "mask":"m in ", "history":"trial in ", "degree":"k in ", "verifier":"seed in ", "tag":"tag in "}[name]
                marker = pattern + anchor
                assert original.count(marker) == 1, marker
                data = original.replace(marker, marker.replace(seq, repr(change))).encode()
                norm = data.replace(SELF.encode(), b"0"*64)
                assert norm != data and data.count(SELF.encode()) == 1
                script.write_bytes(data.replace(SELF.encode(), digest(norm).encode()))
                changed = runpy.run_path(str(script))
                changed["inventory"]()
                must_fail(changed["check_" + name], name + " sequence")
                rejected.append((name,kind))
        assert rejected == list(it.product("dispatch tree block mask history degree additive verifier tag".split(),
                                           ("short","shift","duplicate")))
        print(f"Replay controls | {len(rejected)} refreshed-SELF mutations rejected")


def probe_controls(data, cpu, seen):
    bad = [("infinite","9"*500),("zero","0"),("suffix",cpu+"s")]
    done = []
    for label, value in bad:
        must_fail(lambda: validate_probe(data, value, seen), None)
        done.append(label)
    assert done == ["infinite","zero","suffix"]
    must_fail(lambda: validate_probe(data[:-1],cpu,seen), None)
    must_fail(lambda: validate_probe(data.replace(b"21381",b"213810"),cpu,seen), None)
    must_fail(lambda: validate_probe(data,cpu,dict(seen,leaves=21381)), None)
    print("Probe controls | 500-digit CPU overflow, zero, suffix, truncation and false counts rejected")


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Run with assertions enabled, -W error and -B")
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-controls", action="store_true")
    args = parser.parse_args()
    print(inventory())
    if args.audit_controls:
        inventory_controls()
        probe_controls(*frozen_replay())
        audit_controls()
    else:
        replay()
        frozen_replay()
    print("PASS Track 115")


if __name__ == "__main__":
    main()
