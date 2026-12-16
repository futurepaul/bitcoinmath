#!/usr/bin/env python3
"""Closed Track 114 inventory, independent finite tests and live audit controls."""
import argparse
import ast
import hashlib
import itertools as it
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
from fractions import Fraction as F
from pathlib import Path
from random import Random

SCRIPT = Path(__file__).absolute()
BASE = SCRIPT.parents[3]
TRACK = "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/"
MASTER = LIB + "Track114.lean"
AUDIT = TRACK + "Audit.lean"
SELF_PATH = TRACK + "verify_track114.py"
ORDER = """Assembly Barrier Base Clock Codes Cyclic Filtration Forest Geometry Guess History Holder Images Lower Masks Pair Pins Potential Prefix Reduction Retune Return Reverse Root Routing Scan Sharp Splice Splits Streams Subflat Tags Trace Transfer Transform Walsh Weights Witnesses""".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "a0e6ca27ce4c67a74fc0b502748d1492454ec29635251e9b7254e4ad6bfb838f",
    PAPER + "probe_seam24a.py": "80cc534b4b553e42b3d0c73f9dcb6654b1302573ab97e40b3955af7dcacd41ce",
}
PINS = {
    "RhoFloor/Frontier/Track114.lean": "1a93bdf22f9eed70ac3605170a3a1745d280598946d36ca82844209643081dac",
    "RhoFloor/Frontier/Track114Assembly.lean": "f6e64e05a668791a636c1391a1c0cbd70814fe90cf39b83e27b1ccbfce39c523",
    "RhoFloor/Frontier/Track114Barrier.lean": "f84558276ce7f68eeef7432df237d1f8a231a7f53b014dc99d2f5d2efa38e520",
    "RhoFloor/Frontier/Track114Base.lean": "bf343ac5c1da62bdea0ed986ed5fb128a72062b7964982a1f1090807726f41b6",
    "RhoFloor/Frontier/Track114Clock.lean": "37c1a8ce19018c39ad0891adb462a418d61a1907548a9ec7615f6b6a0935cf48",
    "RhoFloor/Frontier/Track114Codes.lean": "ba0fcdbe0ded4d9f621aa1a8d601a971e6802e1d0a6086a51e52ca6422a9fc9c",
    "RhoFloor/Frontier/Track114Cyclic.lean": "4308420ef6e1bdfe0707bdad05dce7269393b5a41732df93dd8f1e3ae9f1184b",
    "RhoFloor/Frontier/Track114Filtration.lean": "3b82058583854433173cfb90a6219d5487a7bc1d0396b61c9d3c29cd18c42dd7",
    "RhoFloor/Frontier/Track114Forest.lean": "f971c96f8d3e122451ef7ec3ec7869aa7209d7c6923b56fc60af1be91d4b2070",
    "RhoFloor/Frontier/Track114Geometry.lean": "6591b9d93973454ac078d442222aca08127f3aafc561e47a55cb6cd9d395e803",
    "RhoFloor/Frontier/Track114Guess.lean": "d1a36e5f9561aa16d03e79db6c5bc1a571a72183af9c76d9c27553483ea126b4",
    "RhoFloor/Frontier/Track114History.lean": "5a602a6286167b102d0d72f894c366827c20bf278a36e327eabd0105879469f6",
    "RhoFloor/Frontier/Track114Holder.lean": "3479abf5fef91085e179ecb5799f09aa2d2845cbfbe7aaf192a1b11adb530b60",
    "RhoFloor/Frontier/Track114Images.lean": "d89c18af59bbdb1752528682425c35b5681030ff7da59eea20f9d17fd7d5c5c8",
    "RhoFloor/Frontier/Track114Lower.lean": "6bfc356b3ce06cab863a991534dfb879110a8631a0d01ff5b7a17d5ef9e8b074",
    "RhoFloor/Frontier/Track114Masks.lean": "25481a0b956e3faaadc36e08462a5f38e1d9ebda05c3bb6bc20aeea470bea42b",
    "RhoFloor/Frontier/Track114Pair.lean": "b1e0899229ed8e26026786c7178bad295e73f8d351401a62a41ec5475cb9a2b7",
    "RhoFloor/Frontier/Track114Pins.lean": "387b286d41d8c96648ae89b256fcced7561069db213e6aabd6f8e369c252b1bb",
    "RhoFloor/Frontier/Track114Potential.lean": "aea409d321a91850c4df1e37b51743463db1f2c2a613d7751317f8bd22dea912",
    "RhoFloor/Frontier/Track114Prefix.lean": "6483fb61bb5ab623e95cb05562ff61399f778161291af8c314af9f8b55ca433f",
    "RhoFloor/Frontier/Track114Reduction.lean": "e87f867e6a0c4f5a022ca2e5f4fc8dd22cf18acc533888b53957abab5b3dc250",
    "RhoFloor/Frontier/Track114Retune.lean": "3fce62bab68b532cc28c34374b8270856754f782ac86f94b3ed9e0c4ca135069",
    "RhoFloor/Frontier/Track114Return.lean": "66b7d8270b9891b0406cc602777b9badd2a852bc84ec99ad5ce4f2c360b1635a",
    "RhoFloor/Frontier/Track114Reverse.lean": "c454836b388d8414ed97c837b909da3e1fffe132450c7904336c17ce4c60e851",
    "RhoFloor/Frontier/Track114Root.lean": "3c7c85d536e8ec1773cd73c1ba56c958874682130b86704b2c3712e5440215ae",
    "RhoFloor/Frontier/Track114Routing.lean": "43a0fc9db160716c6031167b876f4f2a0390ef0842487c842f4e35c5a18eca49",
    "RhoFloor/Frontier/Track114Scan.lean": "374fc67ea9c423240f54383d1ea9238c65746691db5341d1feeace61a4f7dc0e",
    "RhoFloor/Frontier/Track114Sharp.lean": "1414e2e4c2ea20f9d08b43b629a45abde92ad92ce17d790e53adad9ee36726ee",
    "RhoFloor/Frontier/Track114Splice.lean": "d5a1179c2615fa4c37e653fc449c79bdf6c4a71c76243187dc0a2bff150af132",
    "RhoFloor/Frontier/Track114Splits.lean": "97de40144164fa32aaca0448d49acb31ee5ba01092d5d413d13f34d8f41f0862",
    "RhoFloor/Frontier/Track114Streams.lean": "0390ff1b102e395bead7ec57ba4b846e81df4b682f989f9e02ab4ebada3338a8",
    "RhoFloor/Frontier/Track114Subflat.lean": "29771fa4f092364f9999bdd210a44d90966316c6eb4667f6eaf23a5da1daeab9",
    "RhoFloor/Frontier/Track114Tags.lean": "cd7751b0cacdc2357834fe1e9a473e26d77f151d1c246dc4c11d641d9619e410",
    "RhoFloor/Frontier/Track114Trace.lean": "c189a8fded76e1967e172a394cf9b69ee0201bbf9aa58171b43ffb8336968062",
    "RhoFloor/Frontier/Track114Transfer.lean": "ca63e7ab2cc30fe1c992337570a7e12b1e9abbdc6d2e9f4d7cb5584816e20a24",
    "RhoFloor/Frontier/Track114Transform.lean": "9337688de3555b5de707881eaacd3f228d835d590cb7f3488b59404b600fcd26",
    "RhoFloor/Frontier/Track114Walsh.lean": "f82cd17cb5d59255f106ed827bc031db7dbd9b2f5102fa68b1d46d8349b6a52c",
    "RhoFloor/Frontier/Track114Weights.lean": "6ca2c3cad2d9f6a2e6ae641448cc72dc05860a9f4d9c6499b6c8eecde2e7f427",
    "RhoFloor/Frontier/Track114Witnesses.lean": "02dc364715ac02658357ed421be8a9c62e479d16a446735c40bec32aac18b9c2",
    "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/TRACK114_BRIEF.md": "a258e06fd955d706777e8c26a7b60f556259bf688a9be206bdbd674ea28eedb4",
    "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/TRACK114_LEAN_STATUS.md": "659238d6d9f1ca08c9c70e51abde4024a14d8a468a678a26af519c0d25740ebd",
    "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/TRACK114_PROOF_DRAFT.md": "20a2724518c271456a1b7677477d4539991eececcb61adde4e0fc377d648761f",
    "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/Audit.lean": "7ee59bfeb379ea4b3302950254ed87dd0f3b37846646a8868d0a4e0c749588cc",
}
SELF = "7399b254dac7fc1b54c211b9f9d63d17d53f7781194745f2531fbe0dcc41547d"
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
PASS = b"""PASS 39 modules, 685 declarations (185 private)
PASS 231 ordered signatures, kernel types, body hashes and direct proofs
Closure 30207 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30087 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lean_ok(data):
    return not any(word.encode() in data.lower() for word in FORBIDDEN) and b"#exit" not in data


def regular(path):
    assert stat.S_ISREG(path.lstat().st_mode), path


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
    expected = {LIB + "Track114" + s + ".lean" for s in ["", *ORDER]}
    expected.update(TRACK + name for name in ("Audit.lean", "TRACK114_BRIEF.md",
        "TRACK114_PROOF_DRAFT.md", "TRACK114_LEAN_STATUS.md", "verify_track114.py"))
    assert set(PINS) | {SELF_PATH} == expected and len(expected) == 44
    files = [name for name, _ in scan(base, base / TRACK)]
    names = {Path(x).name for x in expected}
    prior = []
    for name, directory in scan(base, base / LIB):
        if name in expected:
            assert not directory
            files.append(name)
            continue
        assert not Path(name).name.startswith("Track114"), base / name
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
        b"public import RhoFloor.Frontier.Track114" + stem.encode() + b"\n" for stem in ORDER)
    master = (base / MASTER).read_bytes()
    assert master.startswith(header + b"@[expose] public section\nnamespace RhoFloor.Track114\n\n")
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
    modules = sum(name.startswith(LIB) for name in files)
    assert modules == 39 and len(FROZEN) == 2
    return f"Inventory | {len(files)} additions, {modules} modules, {len(FROZEN)} frozen inputs, canonical imports"


def inventory_controls():
    with tempfile.TemporaryDirectory(prefix="inventory114-") as tmp:
        base = Path(tmp) / "rhofloor"
        for directory in (LIB, TRACK, PAPER):
            shutil.copytree(BASE / directory, base / directory, symlinks=True)
        script = base / SELF_PATH
        inventory(script)

        def rejected(path):
            try:
                inventory(script)
            except AssertionError as error:
                assert error.args == (path,), error
                return
            raise AssertionError(f"accepted stray path {path}")

        for path in (base / "RhoFloor", base / PAPER, script):
            moved = path.rename(path.with_suffix(".moved"))
            path.symlink_to(moved)
            rejected(path)
            path.unlink()
            moved.rename(path)
        master = base / LIB / "Track1140.lean"
        payload = base / LIB / "Track1140Payload.lean"
        master.touch()
        rejected(master)
        payload.touch()
        rejected(master)
        master.unlink()
        rejected(payload)
        payload.unlink()
        inventory(script)


def accepts(data, proc):
    return (digest(data) == PINS[AUDIT] and lean_ok(data) and proc.returncode == 0
            and proc.stderr == b"" and proc.stdout == PASS)


def run_lean(path, mode=(), extra=(), env=None):
    # All children inherit the enclosing systemd scope and CPU affinity.
    return subprocess.run(["lake", "env", "lean", *STRICT, *extra, *mode, str(path)],
                          cwd=BASE, env=env, capture_output=True, timeout=180)


def audit_controls():
    src = (BASE / AUDIT).read_bytes()
    row = next(x for x in src.splitlines(True) if x.startswith(b"  (" + bytes([96]) + b"RhoFloor.Track114."))
    sig, typ, proof = re.findall(rb"\d+", row.split(b", ", 1)[1])
    main = b"def main : IO Unit := do"
    guard = b"run_cmd do\n  let some pos :="
    first = b"run_cmd do\n  if"
    assert all(src.count(key) == 1 for key in (row, main, guard, first))
    early = b"axiom stray : False\nset_option warningAsError false\n#exit\n"
    substitute = b"def main : IO Unit := pure ()\n" + early
    local = src.replace(main, b"axiom stray : False\n" + main)
    stamp = re.search(rb"let stamp : UInt64 := (\d+)", src)[1]
    with tempfile.TemporaryDirectory(prefix="audit114-") as tmp:
        root = Path(tmp)
        test = root / "Audit.lean"
        # Compute the Lean hash of the edited canonical bytes so the source seal
        # itself cannot be the reason for rejecting this local declaration.
        test.write_bytes(local.replace(stamp, b""))
        helper = root / "Refresh.lean"
        helper.write_text('import Lean\n#eval do IO.println (hash (← IO.FS.readFile "' +
                          test.as_posix() + '"))\n')
        result = run_lean(helper)
        assert result.returncode == 0 and result.stdout.strip().isdigit(), result
        refreshed = local.replace(stamp, result.stdout.strip())
        assert refreshed != local
        outsider = root / "Foreign.lean"
        outsider.write_text("module\npublic theorem RhoFloor.Track114.extra : True := True.intro\n"
                            "private theorem RhoFloor.Track114.hidden : True := True.intro\n")
        obj = root / "Foreign.olean"
        built = run_lean(outsider, extra=["-R", str(root), "-o", str(obj)])
        assert built.returncode == 0, built
        foreign = src.replace(b"import Lean\n", b"import Lean\nimport Foreign\n")
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.getenv("LEAN_PATH", ""))
        mutants = {
            "missing": (src.replace(row, b""), b"Signature inventory"),
            "signature": (src.replace(row, row.replace(sig, b"17")), b"Signature mismatch"),
            "type": (src.replace(row, row.replace(typ, b"13")), b"Kernel type"),
            "body": (src.replace(row, row.replace(proof, b"11")), b"Kernel type"),
            "outsider": (foreign, b"Outside inventory"),
            "namespace": (src.replace(main, b"axiom RhoFloor.Track114.stray : False\n" + main),
                          b"Outside inventory"),
            "refreshed": (refreshed, b"Unexpected local declaration stray"),
            "opaque": (src.replace(main, b"opaque stray : Nat := 0\n" + main), b"Unexpected local"),
            "before-main": (src.replace(main, early + main), b"Unexpected early exit"),
            "before-guard": (src.replace(guard, early + guard), b"Unexpected early exit"),
            "interposed": (src.replace(guard, b"theorem extra : True := True.intro\n" + guard),
                           b"Interposed command"),
            "command": (src.replace(guard, b"#check Nat\n" + guard), b"Interposed command"),
            "tail": (src + b"theorem extra : True := True.intro\n", b"Final body"),
            "trailing": (src + b"#check Nat\n", b"Final body"),
            "seal": (src.replace(stamp, b"1"), b"Audit source seal"),
            "pre-guard": (src.replace(first, early + first), None),
            "pre-guard-main": (src.replace(first, substitute + first), None),
        }
        positives, rejections = [], []
        for mode in ((), ("--run",)):
            test.write_bytes(src)
            good = run_lean(test, mode)
            assert accepts(src, good), good
            for name, (bad, reason) in mutants.items():
                test.write_bytes(bad)
                proc = run_lean(test, mode, env=env if name == "outsider" else None)
                if reason is not None:
                    assert proc.returncode and reason in proc.stdout + proc.stderr, (name, proc)
                else:
                    assert b"PASS" not in proc.stdout and b"#exit" in bad
                    assert proc.returncode == int(bool(mode) and name == "pre-guard"), (name, proc)
                assert not accepts(bad, proc) and not accepts(bad, good)
                assert not accepts(src, proc) and proc.stdout != PASS
                rejections.append((mode, name))
            for altered in (PASS[:-1], PASS + b"\n", PASS.replace(b"231", b"217"), PASS*2):
                assert not accepts(src, subprocess.CompletedProcess([], 0, altered, b""))
            positives.append(mode)
        families = ("missing signature type body outsider namespace refreshed opaque before-main "
                    "before-guard interposed command tail trailing seal pre-guard pre-guard-main").split()
        assert positives == [(), ("--run",)]
        assert rejections == list(it.product(positives, families))
        print(f"Audit controls | {len(positives)} positives, {len(mutants)} families, {len(rejections)} rejections")


def limits():
    os.nice(10)
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


def validate_probe(data):
    lines = data.splitlines(keepends=True)
    assert len(lines) == 11
    final = re.fullmatch(rb"user CPU seconds ([0-9]+(?:\.[0-9]+)?) peak KiB ([1-9][0-9]*)\n", lines[-1])
    assert final and 0 < float(final[1]) < math.inf and int(final[2]) > 0
    fixed = b"".join(lines[:-1])
    assert digest(fixed) == "4a577af6b72b4525db59b5732de9afba5a10a8411f1153346df733d650a512ae"
    assert digest(fixed + b"user CPU seconds <cpu> peak KiB <rss>\n") == (
        "9b9096e5b4c5eaa05333913fd0ebcea7b1e279769db27a7114e98f0b67b7205a")
    assert re.fullmatch(rb"structural checks 2300 1596 326\n", lines[2])
    counters = {}
    for line, label, counts in [
        (5, b"cyclic and Gaussian checks", {"cyclic primal": 2247, "cyclic dual": 853}),
        (6, b"raw tests", {"full rank reference": 2434, "both streams": 703}),
        (7, b"circuits", {"per-history audits": 22581, "scan leaves": 3275060, "both streams": 2446,
                          "rank3 dual": 134807, "rank2 dual": 27589, "three terms": 5026,
                          "back": 1891, "reverse pruned": 119689, "b avoided": 8967}),
    ]:
        hit = re.fullmatch(label + rb" Counter\((\{[^\n]+\})\)\n", lines[line])
        actual = ast.literal_eval(hit[1].decode())
        assert all(type(x) is int for x in actual.values()) and counts.items() <= actual.items()
        counters[label] = actual
    return counters[b"circuits"]


def frozen_replay():
    result = subprocess.run(["python3", "-W", "error", "-B", str(BASE / PAPER / "probe_seam24a.py")],
                            capture_output=True, preexec_fn=limits, timeout=600, cwd=BASE)
    assert result.returncode == 0 and not result.stderr, result
    circuits = validate_probe(result.stdout)
    overflow = re.sub(rb"user CPU seconds [0-9.]+", b"user CPU seconds " + b"9"*500, result.stdout)
    for bad in [overflow, result.stdout.replace(b"22581", b"225810"), result.stdout[:-1],
                result.stdout.replace(b"peak KiB", b"RSS"), result.stdout + b"extra\n"]:
        try:
            validate_probe(bad)
        except AssertionError:
            continue
        raise AssertionError("unsealed probe output")
    print(f"Frozen replay | {circuits['per-history audits']} descriptions audited per history, "
          f"{circuits['scan leaves']} scan leaves, {circuits['both streams']} dual-stream calls")


def certificates():
    q, a, x, v = 10**9, 672427206, 748176212, 618030525
    for y, m, n in ((a, 11451, 20000), (x, 8371, 20000), (v, 2777, 4000)):
        assert ((y-1)**n << m) < q**n <= (y**n << m)
    assert (a*(q+a))**20000 < (q**40000 << 3388)
    assert (x*(q*q+x*a))**20000 < (q**60000 << 3388)
    assert 3**8549 < 2**13552 and v*(q+v) < q*q
    assert F(2777, 4000)*(1+2*F(1101, 5000)) <= 1
    assert (1101*F(399, 250)+2798)/5000 == F("0.9110392")
    assert (31581-8371*F(399, 250))/20000 == F("0.9110442") < F(18221, 20000)
    assert 5**500 > (2**2*3**3)**100 * 2**485 and 27**500 > 4**500 * 2**1377
    assert 1618**100 > (1000**100 << 69) and 1618**2 < 1000*2618
    assert 1-F(11, 50)*(F(100, 69)-1) > F(9, 10)
    assert F(89, 140)*F(97, 100)+F(33, 100)*F(918, 1000) > F(9, 10)
    assert 2**880*(3**3*7**7)**100 < 10**1000 < 2**882*(3**3*7**7)**100
    assert 2**881*(3**3*7**7)**100 < 10**1000
    assert 10**10*200000**3 < 2**10*161804**3*3**3*7**7
    phi = F(161804, 100000)
    assert phi > 1+1/phi and phi**4000 < 2**2777
    assert (phi/2)**7 < F(47628, 100000)**2
    assert (47628**8000 << 8561) > 100000**8000
    assert 147628**500 < (100000**500 << 281)
    eps, nu, delta = F(73, 1500), F(589, 1000), F(1779, 20000)
    assert eps == (1-F(281, 500))/9 and eps+F(7, 9)*F(2777, 4000) == F(21191, 36000) < nu
    lo, hi = F(557, 100000), F(558, 100000)
    assert (2+nu)*lo < F(61, 4230) and (2+nu)*hi > F(9, 623)
    assert delta-(eps+delta)*lo > F(50, 567) and delta-(eps+delta)*hi < F(147, 1667)
    b, z = F(10100459, 10**7), F(9407066, 10**7)
    assert b**4230 > 2**61 and z**567 * 2**50 > 1 and b*(1+z) < 2
    assert 1-b/2-b*b*(1+z)/4 == F(6727408380564027, 2000000000000000000000)
    b, z = F(1010063, 10**6), F(940707, 10**6)
    assert b**623 < 2**9 and z**1667 * 2**147 < 1 and b/2+b*b*(1+z)/4 > 1
    assert 1-eps*lo == F(149959339, 150000000)
    assert F("1.278") < eps*lo/F(446607, 2106926607) < F("1.280")
    for t in range(1, 31):
        count = math.comb(10*t, 3*t)
        assert count*200000**(3*t) <= 2**(10*t)*161804**(3*t)
        assert 2**(881*t) <= ((10*t+1)*count)**100
    print("Powers | dual, cyclic, entropy, both zero bounds and both root endpoints")


def tuples(n):
    return it.product((0, 1), repeat=n)


def parity(x):
    return x.bit_count() % 2


def finite_identities():
    weights, clauses = [], []
    for bits in tuples(5):
        p = sum(bits) % 2
        quadratic = sum(i*j for i, j in it.combinations(bits+(p,), 2))
        for j in (2, 3):
            first = j**p * (j**3+j + (j-j**3)*(-1)**quadratic)
            second = (j**4-1)*(-1)**bits[0]*j**(1-bits[0]) if len(set(bits)) == 1 else 0
            assert first+2*second == 2*j**bits.count(0)
            weights.append((bits, j))
    for z, u, v in tuples(3):
        total = 0
        for l, a, b in tuples(3):
            weight = 2*int(a == b == 0) if not l else (-1)**(a*b)
            assert 2*weight == sum((-1)**(l*x*y+a*x+b*y) for x, y in tuples(2))
            total += weight*(-1)**(l*z+a*u+b*v)
        assert total == 4*int(z == u*v)
    for u, v, w, z in tuples(4):
        score = u*v-2*u*z-2*v*z+3*z+z*w
        assert score >= u*v*w and (z != u*v or score == u*v*w)
        assert 2*score == -u-v+w+3*z-(u^v)+2*(u^z)+2*(v^z)-(z^w)
        clauses.append((u, v, w, z))
    for b in range(-4, 5):
        for a, c, s, t, flag in tuples(5):
            assert b*(flag^a^c^s^t) <= b*(flag^a^c)+abs(b)*(s^t)
    for alpha, a, l, t in tuples(4):
        p = (t*a) ^ (alpha*l)
        if alpha:
            assert p*(a^1) == l*(a^alpha)
    assert weights == list(it.product(it.product(range(2), repeat=5), (2, 3)))
    assert clauses == list(it.product(range(2), repeat=4))
    print(f"Local | {len(weights)} weight identities, graph transform, {len(clauses)} clause assignments, reference bits")


def mask_sum(rows, mask):
    result = 0
    for i, row in enumerate(rows):
        if mask >> i & 1:
            result ^= row
    return result


def span(rows):
    return {mask_sum(rows, i): i for i in range(1 << len(rows))}


def symbolic():
    # Generate the formal fibers directly, without solving the symbolic tests.
    systems = []
    for packed in range(64):
        rows = [packed >> (i*(i-1)//2) & ((1 << i)-1) for i in range(4)]
        for c in range(16):
            for checks in ([], [c ^ 5], [c, c]):
                g = len(checks)
                level = Counter()
                for raw, h in it.product(range(16), range(1 << g)):
                    l = mask_sum(checks, h)
                    r = l ^ c
                    p = 0
                    for i in reversed(range(4)):
                        a = raw >> i & 1
                        u, v = a*(l >> i & 1), (1-a)*(r >> i & 1)
                        p |= (u^v) << i
                        l ^= u*rows[i]
                        r ^= v*rows[i]
                    level[p] += 1
                moment = F(0)
                for p, card in level.items():
                    t = c ^ mask_sum(rows, p)
                    unused = 4-(t | p).bit_count()
                    assert card & (card-1) == 0 and card >= 2**max(unused, g)
                    moment += F(200000, 161804)**(4-t.bit_count())
                assert moment <= 16*F(161804, 100000)**g
                systems.append((packed, tuple(rows), c, tuple(checks)))
    # Decode the six packed bits independently of the row construction above.
    expected = [(p, (0, p & 1, (p >> 1) & 3, p >> 3), c, checks)
                for p, c in it.product(range(64), range(16))
                for checks in ((), (c ^ 5,), (c, c))]
    assert systems == expected
    print(f"Reverse | {len(systems)} formal fiber systems including repeated common tests")


# Row layout is (raw linear mask, trace mask, constant). Each gate carries two
# separate flips. Enumeration of all differences is practical at these sizes.
def val(row, x, z):
    a, b, c = row
    return parity(a & x) ^ parity(b & z) ^ c


def trace(program, x, side):
    z = 0
    for i, (a, b, u, v) in enumerate(program):
        z |= (val(a, x, z) ^ u*side)*(val(b, x, z) ^ v*side) << i
    return z


def history(program, d):
    basis, idle, oriented, answers = [], [], [], 0

    def ask(row):
        nonlocal answers
        if row not in span(basis+[1 << j for j in idle]):
            answers |= parity(row & d) << len(basis)
            basis.append(row)
        return parity(row & d)

    for i, (a, b, u, v) in enumerate(program):
        known = span(basis+[1 << j for j in idle])
        if a[1] not in known:
            if b[1] in known:
                a, b, u, v = b, a, v, u
            elif a[1] ^ b[1] in known:
                a = (a[0]^b[0], a[1]^b[1], a[2]^b[2]^1)
                u ^= v
        if ask(a[1]) == u:
            if ask(b[1]) != v:
                a, b, u, v = b, a, v, u
            else:
                if d >> i & 1:
                    return None
                idle.append(i)
        oriented.append((a, b, u, v))
    return tuple(basis), answers, tuple(idle), tuple(oriented)


def project(rows, z):
    return sum(parity(r & z) << i for i, r in enumerate(rows))


def audit_leaf(program, leaf, domain):
    rows, w, idle, oriented = leaf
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
            z = zz = k = 0
            for i, (a, b, _, b1) in enumerate(oriented):
                known = span(list(rows)+[1 << j for j in idle[:k]])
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
                    z |= l*val(b, x, z) << i
                    zz |= (1-l)*(val(b, x, zz)^b1) << i
            else:
                if project(rows, z) == y and project(rows, z ^ zz) == w:
                    reduced[x, z, zz] += 1
    assert fixed == reduced == actual and all(n == 1 for n in actual.values())


def histories():
    rng = Random(114)
    descriptions, total = [], 0
    for s in range(6):
        for trial in range(48):
            def row(i):
                return rng.randrange(4), rng.randrange(1 << i), rng.randrange(2)
            gates = [(row(i), row(i), rng.randrange(2), rng.randrange(2)) for i in range(s)]
            flats = defaultdict(list)
            for d in range(1 << s):
                leaf = history(gates, d)
                if leaf is not None:
                    flats[leaf].append(d)
            assert sum(F(1, 2**len(l[0])) for l in flats) == 1
            assert sum(F(10100459, 2*10**7)**len(l[0])*F(9407066, 10**7)**len(l[2])
                       for l in flats) <= 1
            checked = []
            for leaf, domain in flats.items():
                audit_leaf(gates, leaf, domain)
                checked.append(leaf)
            assert checked == list(flats)
            total += len(checked)
            descriptions.append((s, trial))
    assert descriptions == list(it.product(range(6), range(48)))
    assert total == 640, total
    for y in range(8):
        assert parity(5 & y) ^ parity(6 & y) == parity(3 & y)
    print(f"History | {len(descriptions)} descriptions, {total} exact high/low/actual leaf comparisons")


def checkpoints():
    sizes = []
    for q in range(1, 7):
        # Formal test fibers of the repeated pair (2,2), n=1. Source outputs
        # are allowed all valid strings even though actual sources agree.
        repeated = [(2, 2)]*(2*q)
        def repeated_difference(x):
            out = 0
            for j, (a, b) in enumerate(repeated):
                left = parity(a & (x << 1))
                right = parity(b & (x << 1))
                out |= ((left*right) ^ ((left^1)*right)) << j
            return out
        assert {repeated_difference(x) for x in range(2)} == {0, 2**(2*q)-1}
        # On the formal law, every flipped first operand is active.
        # Realize the lazy tests on the 2q freely assigned source positions.
        def formal_run(d):
            transcript, idle = [], []
            for j in range(q):
                for row in (1 << (2*j), 2 << (2*j)):
                    answer = parity(d & row)
                    transcript.append((row, answer))
                    if answer:
                        break
                else:
                    idle.append(j)
            return tuple(transcript), tuple(idle)
        fibers = Counter(formal_run(x) for x in range(1 << len(repeated)))
        assert all(size == 2**(2*q-len(t)) for (t, _), size in fibers.items())
        assert Counter((len(t), len(i)) for t, i in fibers) == Counter(
            {(q+i, j): math.comb(q, i)*math.comb(i, j) for i in range(q+1) for j in range(i+1)})
        formal = Counter()
        real = Counter()
        for x in range(1 << (2*q)):
            def read(d):
                return tuple(0 if d >> (2*i) & 1 else 1 if d >> (2*i+1) & 1 else 2
                             for i in range(q))
            formal[read(x)] += 1
            # A separate translated input toggles only the shared first bit.
            for a in range(2):
                z = sum((a*(x >> j & 1)) << j for j in range(2*q))
                zz = sum(((1-a)*(x >> j & 1)) << j for j in range(2*q))
                assert z ^ zz == x
                real[read(z ^ zz)] += 1
        assert len(formal) == len(real) == 3**q
        for key in it.product(range(3), repeat=q):
            assert real[key] == 2*formal[key] == 2**(1+key.count(0))
        assert Counter((2*q-k.count(0), k.count(2)) for k in formal) == Counter({(q+i, j): math.comb(q, i)*math.comb(i, j)
            for i in range(q+1) for j in range(i+1)})
        sizes.append(q)
    assert sizes == [1, 2, 3, 4, 5, 6], sizes
    print(f"Checkpoints | {len(sizes)} sizes, formal frequencies and independent translated sources, "
          f"q={min(sizes)}..{max(sizes)}")


def degree(values):
    data = list(values)
    for i in range(len(data).bit_length()-1):
        for k in range(len(data)):
            if k & (1 << i):
                data[k] ^= data[k ^ (1 << i)]
    return max((k.bit_count() for k, b in enumerate(data) if b), default=0)


def forest_tests():
    # Process the shared cone, then retire actual vertices. Enumerate the
    # current flat in affine coordinates to test all degree guarantees.
    rng = Random(166)
    forests = []
    charged = bypass = shared = 0
    for trial in range(180):
        n, s, cap = 5, 8, 1+trial % 3
        slots = [[(rng.randrange(1 << n), 0, rng.randrange(2)) for _ in range(2)] for _ in range(s)]
        for j in range(s-1):
            for _ in range(1 + int(trial % 3 == 1)):
                dst = rng.randrange(j+1, s) if trial % 3 else j+1
                side = rng.randrange(2) if trial % 3 else 1
                a, m, c = slots[dst][side]
                slots[dst][side] = a, m | 1 << j, c
                if not trial % 3:
                    slots[dst][0] = (0, 0, 1)
        parents = [[{j for j in range(i) if r[1] >> j & 1} for r in gate]
                   for i, gate in enumerate(slots)]
        uses = Counter(k for gate in parents for side in gate for k in side)
        cone = {k for k, v in uses.items() if v >= 2}
        for i in reversed(range(s)):
            if i in cone:
                cone |= parents[i][0] | parents[i][1]
        shared += bool(cone)
        program = [(a, b, 0, 0) for a, b in slots]
        table = [trace(program, x, 0) for x in range(1 << n)]
        flat = list(range(1 << n))

        def pin(row, at):
            vals = [val(row, x, table[x]) for x in flat]
            assert degree(vals) <= 1
            old = len(flat)
            flat[:] = [x for x, t in zip(flat, vals) if t == val(row, at, table[at])]
            assert at in flat and len(flat) in (old, old//2)

        for i in sorted(cone):
            pin(slots[i][0], 0)
        live, paid = [], set()
        for i in range(s):
            if i in cone:
                live.append(set())
                continue
            left, right = (set().union(*(live[x] for x in side)) for side in parents[i])
            assert not left & right and not (left | right) & paid
            tree = left | right | {i}
            if len(tree) <= cap:
                live.append(tree)
                continue
            swap = len(right) < len(left)
            if swap:
                left, right = right, left
            row = slots[i][swap]
            zero = [x for x in flat if not val(row, x, table[x])]
            if not zero:
                live.append(right)
                bypass += 1
                continue
            for j in sorted(left):
                pin(slots[j][0], zero[0])
            pin(row, zero[0])
            assert 2*(len(left)+1) <= len(tree)+1
            charged += 1
            live.append(set())
            paid |= tree
        codim = n+1-len(flat).bit_length()
        assert 2*(cap+1)*(codim-len(cone)) <= (cap+2)*(s-len(cone))
        assert all(degree(table[x] >> i & 1 for x in flat) <= cap+1 for i in range(s))
        forests.append(trial)
    assert forests == list(range(180)), forests
    assert min(charged, bypass, shared) > 0
    return len(forests)


def guarded():
    circuits = []
    for s in range(1, 10):
        ell = 3+int(math.log2(4*s+10))
        reserved = {0, 3} | {1 << j for j in range(ell)}
        gates, occupied = [], set()

        def append(a, b):
            lines = {a, b, a ^ b}
            assert len(lines) == 3 and 0 not in lines and not occupied & lines
            occupied.update(lines)
            gates.append((a, b))
            return 1 << (ell+2+len(gates)-1)

        prev = 1
        for i in range(s):
            assert 2*len(reserved) < 2**ell
            u = next(t for t in range(2**ell) if t not in reserved)
            v = next(t for t in range(2**ell) if t not in reserved and t ^ u not in reserved)
            reserved.update([u, v, u ^ v])
            prev = append(prev ^ (u << 2), 2 ^ (v << 2))
        tag = next(t << 2 for t in range(2**ell) if t not in reserved)
        guard = 4
        for j in range(1, ell):
            guard = append(guard, 4 << j)
        append(guard, prev ^ tag)
        table = []
        for addr in range(4 << ell):
            z = addr
            for i, (a, b) in enumerate(gates):
                p = parity(a & z) ^ int(i == s)
                q = parity(b & z) ^ int(s <= i < s+ell-1)
                z |= p*q << (ell+2+i)
            output = z >> (ell+1+len(gates))
            assert output == int(addr == 3)
            table.append(output)
        for d in range(4):
            assert sum(v ^ table[i ^ d] for i, v in enumerate(table)) == 2*int(d != 0)
        circuits.append(s)
    assert circuits == list(range(1, 10)), circuits
    return len(circuits)


def structural():
    multiplicities = set()
    dimensions = []
    for n in range(2, 6):
        pairs = list(it.combinations(range(n), 2))
        triples = list(it.combinations(range(n), 3))
        freq = Counter()
        for a, b in it.product(range(2**n), repeat=2):
            matrix = tuple(((a >> i)*(b >> j) ^ (a >> j)*(b >> i)) & 1 for i, j in pairs)
            freq[matrix] += 1
        assert freq.pop((0,)*len(pairs)) == 3*2**n-2 and set(freq.values()) == {6}
        multiplicities.update(freq.values())
        for mask in range(1, 1 << len(pairs)):
            q = {p: mask >> i & 1 for i, p in enumerate(pairs)}
            nullity = sum(all(not ((x >> a)*q[b, c] ^ (x >> b)*q[a, c] ^ (x >> c)*q[a, b]) & 1
                              for a, b, c in triples) for x in range(1 << n))
            assert nullity in (1, 2, 4)
        dimensions.append(n)
    assert dimensions == [2, 3, 4, 5]
    for k in range(8, 65):
        n = k*k
        t = k+((k+1)*n+k)//(k-7)+1
        assert (k+1)*n+t < (k-6)*(t-k)
    assert degree([0, 0, 0, 1]) == 2
    for n in range(2, 8):
        assert len({x ^ int((x & 6) == 6) for x in range(1 << n)}) == 1 << n
    rng = Random(135)
    flats = []
    for d, k, n in ((0, 3, 4), (1, 3, 5), (2, 2, 9), (3, 1, 8)):
        assert n > k+d*sum(math.comb(k, j) for j in range(d))
        monomials = [m for m in range(2**n) if m.bit_count() <= d]
        for trial in range(10):
            poly = [m for m in monomials if rng.randrange(2)]
            vals = [sum(x & m == m for m in poly) % 2 for x in range(2**n)]
            basis = []
            for i in range(k):
                directions = span(basis)
                complement = set(range(2**n))
                for v in basis:
                    complement = {x for x in complement if not x & (v & -v)}
                good = [x for x in sorted(complement)
                        if all(vals[x ^ y] == vals[0] for y in directions)]
                assert good[0] == 0 and len(good) % 2 == 0 and len(good) >= 2
                basis.append(good[1])
            assert len(span(basis)) == 2**k and all(vals[y] == vals[0] for y in span(basis))
            flats.append((d, k, n, trial))
    parameters = enumerate([(3, 4), (3, 5), (2, 9), (1, 8)])
    expected = [(d, k, n, t) for (d, (k, n)), t in it.product(parameters, range(10))]
    assert flats == expected, flats
    bases, = multiplicities
    forests = forest_tests()
    circuits = guarded()
    print(f"Structure | cubic kernels, {bases} bases, {forests} forests, "
          f"{len(flats)} constant flats, {circuits} guarded circuits")


def geometry():
    rng = Random(154)
    trials, inputs = [], []
    cases = set()
    for trial in range(480):
        n = rng.randrange(1, 7)
        a, b = ([rng.randrange(2**n) for _ in range(4)] for _ in range(2))
        aa, bb = span(a), span(b)
        shared = set(aa) & set(bb)
        assert len(shared)*len(span(a+b)) == len(aa)*len(bb)
        groups = defaultdict(Counter)
        for seed in range(1 << n):
            groups[project(sorted(shared), seed)][project(a, seed), project(b, seed)] += 1
        assert len(groups) == len(shared)
        sign = [rng.choice((-1, 1)) for _ in range(16)]
        total = 0
        for group in groups.values():
            count = sum(group.values())
            left = sum(sign[x]*w for (x, _), w in group.items())
            right = sum(sign[y]*w for (_, y), w in group.items())
            both = sum(sign[x]*sign[y]*w for (x, y), w in group.items())
            assert count*both == left*right
            total += F(left*right, count*count)
        assert total/len(groups) == F(sum(sign[project(a, seed)]*sign[project(b, seed)]
                                            for seed in range(1 << n)), 1 << n)
        delta = rng.randrange(1, 16)
        image = {project(a, x) for x in range(2**n)}
        pivots = [delta]
        for y in sorted(image):
            if y not in span(pivots):
                pivots.append(y)
        decode = span(pivots)
        r = len(pivots)-1
        assert 2**r == len(image)//(1+int(delta in image))
        table = [rng.randrange(2) for _ in range(2 << r)]
        influence = sum(table[i] ^ table[i+1] for i in range(0, 2 << r, 2))
        observed = sum(table[decode[y]] ^ table[decode[y ^ delta]] for y in image)
        assert influence * len(image) == observed * 2**r
        trials.append(trial)
        inputs.append((n, tuple(a), tuple(b), tuple(sign), delta, tuple(table)))
        cases.add((delta in image, r == 0))
    assert trials == list(range(480)), trials
    # Pin the ordered seed-154 inputs too, so unchanged indices cannot hide a case swap.
    assert digest(repr(inputs).encode()) == "d63f25dba0085304eac2dccb9396c812de7457e0d90f80c30edb3888313cff58"
    assert cases == set(it.product((False, True), repeat=2))
    print(f"Geometry | {len(trials)} shared-rank factorizations and influence embeddings including rank zero")


def splice():
    # The next pair of images depends on the previous signed answer. Each
    # image may meet Y, X and auxiliary addresses at once.
    def run(x, y, aux, guess):
        word = x | y << 4 | aux << 8
        state, record = guess, [guess]
        for j in range(3):
            score = 0
            for shared in range(2):
                means = []
                for side in range(2):
                    a = (state + shared + side + j) & 3
                    b = (state >> (side+1) & 3) + 4
                    image = {a, b, a ^ 8, b ^ 8}
                    full = sum(word >> i & 1 for i in image)
                    part = sum(word >> i & 1 for i in image if 4 <= i < 8)
                    record.extend((full, part))
                    means.append(4-2*full)
                score += math.prod(means)
            state = (state*7+score+3) % 31
        return tuple(record), state

    seen = defaultdict(list)
    guesses, triples = [], []
    collisions = 0
    for x, guess in it.product(range(16), range(2)):
        record, state = run(x, x, x ^ 255, guess)
        checked = []
        for y in seen[record]:
            assert run(x, y, x ^ 255, guess) == (record, state)
            checked.append(y)
        assert checked == seen[record]
        collisions += len(checked)
        seen[record].append(x)
        guesses.append((x, guess))
    assert guesses == list(it.product(range(16), range(2)))
    # Exercise coincident records even if a particular adaptive family is injective.
    for x in range(16):
        for y in range(16):
            if x == y:
                continue
            for aux in range(16):
                p = run(x, x, aux, 0)
                if run(y, y, aux, 0)[0] == p[0]:
                    assert run(x, y, aux, 0) == p
                    collisions += 1
                triples.append((x, y, aux))
    assert triples == [(x, y, aux) for x, y in it.permutations(range(16), 2) for aux in range(16)]
    assert collisions
    for n in (2, 4, 8):
        code = []
        for x in range(2**n):
            if all((x ^ y).bit_count() > n//4 for y in code):
                code.append(x)
        ball = sum(math.comb(n, j) for j in range(1+n//4))
        assert len(code)*ball >= 2**n and ball**4*3**(3*n) <= 4**(4*n)
    for n in range(1, 5):
        for d in range(n+1):
            rows = [sum(int(x & m == m) << x for x in range(2**n))
                    for m in range(2**n) if m.bit_count() <= d]
            assert len(span(rows)) == 2**sum(math.comb(n, j) for j in range(d+1))
    print("Consistency | adaptive count splices, Hamming packing and Reed-Muller dimensions")


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Run python3 -W error -B with assertions enabled")
    assert os.sched_getaffinity(0) == {2} and os.environ["LEAN_NUM_THREADS"] == "1"
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-controls", action="store_true")
    flags = parser.parse_args()
    print(inventory(), flush=True)
    certificates()
    finite_identities()
    symbolic()
    histories()
    checkpoints()
    structural()
    geometry()
    splice()
    if flags.audit_controls:
        inventory_controls()
        audit_controls()
    frozen_replay()
    print("PASS Track 114")


if __name__ == "__main__":
    main()
