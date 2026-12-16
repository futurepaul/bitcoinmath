#!/usr/bin/env python3
"""Closed Track 116 inventory, independent finite tests and live audit controls."""
import argparse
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

SCRIPT = Path(__file__).absolute()
BASE = SCRIPT.parents[3]
TRACK = "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/"
MASTER = LIB + "Track116.lean"
AUDIT = TRACK + "Audit.lean"
SELF_PATH = TRACK + "verify_track116.py"
ORDER = """Graph Growth Contraction Entropy Selection Branches Intervention Pieces Menu Labels Diagonal Storage Crossings Singleton Orders Static Sampler TwoSlot Exposure Tails Histograms Consequences Endpoints Memo Population Width""".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "58a35c7ab0a5f9c7a8dc25c9778944ffacd4cd87ef616abec5d3575bcd9ef165",
    PAPER + "probe_seam25c.py": "a61a4638a7383d7d0d7d348469730f60706877d1e0b8536daa78d54fd6a9d69e",
}
PINS = {
    "RhoFloor/Frontier/Track116.lean": "5bd9e9fb1121ddb6007a91bc35c4d8e149b95eae7b194a1dd87087f9713d6425",
    "RhoFloor/Frontier/Track116Branches.lean": "0fb6a1bf317862019bd41871a7e43fbe25e2a9ac4846f2bda8244c267e6b58c0",
    "RhoFloor/Frontier/Track116Consequences.lean": "a70a6871c3712b6464fd9cdcc4cf07f5b0ed26737f35c616794569e17f7fbf48",
    "RhoFloor/Frontier/Track116Contraction.lean": "b2389211cc52f35b4f847b0444b297a639945a2caeba5fdeaedfedb16d3ed5c1",
    "RhoFloor/Frontier/Track116Crossings.lean": "9d0c8313bc42b299256c76363fb2c45cb6249ab69263965afef8352360e5953f",
    "RhoFloor/Frontier/Track116Diagonal.lean": "e79582dda24813a8f3e02fc06f29364dbcbcb389106987ae41931cf1f2d9e4c5",
    "RhoFloor/Frontier/Track116Endpoints.lean": "9418ec78b982bafe22a54c0d81fe24c817135c1ef6659d8e68eace10ba43d4fc",
    "RhoFloor/Frontier/Track116Entropy.lean": "b15604d81d8745d7257c06b6f937d07fb34b76d3f4b95c938fe899db27da6d7a",
    "RhoFloor/Frontier/Track116Exposure.lean": "96a74adfe6934dddd8cf4fbc18f58eb8be7044351c15ac04483db0f74fcc487c",
    "RhoFloor/Frontier/Track116Graph.lean": "7aadfcdd5630da4b517ed0b01963e565179120a718f85285041d833bf9341699",
    "RhoFloor/Frontier/Track116Growth.lean": "695c389752b367a0392282e67485dc2cf1827eed81c6ecfc8fce8623be38e7cb",
    "RhoFloor/Frontier/Track116Histograms.lean": "433f4148b5b4daaea3f92338da437af5e689ea38184185f922c79c4b926a5a77",
    "RhoFloor/Frontier/Track116Intervention.lean": "23df941c59f282fda7478a6739861496d6877795bd2c64a20a791ed9f646a668",
    "RhoFloor/Frontier/Track116Labels.lean": "c925f3d48cc8caed4d30fb9655385de9ff42f78bb08aa56b8abe01639e4727b5",
    "RhoFloor/Frontier/Track116Memo.lean": "d8ec38841f439042ac060bd1ddf6f3040f604b5b64ab58c9d014ebea5a1d22c1",
    "RhoFloor/Frontier/Track116Menu.lean": "b3311db2e7f8863ab2aadf7062b4da8289d5784df301dacdaec9083966620113",
    "RhoFloor/Frontier/Track116Orders.lean": "d3d77931e275aa513060df487e48d9766aee572029577a274a308349acda16b0",
    "RhoFloor/Frontier/Track116Pieces.lean": "064d3987f610ec846d907ee01c2250631396f0c066c1f928c76aae3128610c7a",
    "RhoFloor/Frontier/Track116Population.lean": "3dc6a916c0756dc98964e8e377463c5c40d1bba48c923967e8e3a3de3bb428f4",
    "RhoFloor/Frontier/Track116Sampler.lean": "cdca2c53d19236dbd973257d09d1f8f375a9f052c10a4726ceaa892b2c3b4943",
    "RhoFloor/Frontier/Track116Selection.lean": "6dec55de07ce407cd56f6d81361bd7592e1d32af56abc5170806a9f1130d161e",
    "RhoFloor/Frontier/Track116Singleton.lean": "3a060da99f7ab743bfa44e9d30cdd789300e595f6d063ff6a7539f8ebcca7234",
    "RhoFloor/Frontier/Track116Static.lean": "b9aa9fade0335ad0d13376ae8d06b95e32ad6a464b026ecb9ca6e539eeecdd0d",
    "RhoFloor/Frontier/Track116Storage.lean": "eb1814c3c52815aa5d678aec79f1d2933901ecefe67a051d3fb7d26e2eaf5af2",
    "RhoFloor/Frontier/Track116Tails.lean": "dd7b3daa400e4a27c48d130b8f4ce155f93c1d4fe8f5e3ea8a2a52c29bf99f8b",
    "RhoFloor/Frontier/Track116TwoSlot.lean": "aacd2fcc53cf6ed54adb9e97563988a3df39b5499c9d1844b32d6d8cd484a4ad",
    "RhoFloor/Frontier/Track116Width.lean": "df991f5406a1ccc4d20cefd62c4f351dd2add4d9c669e8b4ee0291c14bb57b40",
    "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/Audit.lean": "e44f05ccfdb8a0c2e0cb5d17df8b2910f40bc10ced885b91de49d3fd8e5b93bc",
    "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/TRACK116_BRIEF.md": "e19d3952937ad455a318d0a95d71d10ab359f5296dfa05ef43ce44e67e9f945c",
    "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/TRACK116_PROOF_DRAFT.md": "80a1279e7e8ce967702d0096d5a667d8e152854182c8fc4c18304fc3132f8b99",
    "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/TRACK116_LEAN_STATUS.md": "c3da53da335c274f6d1035e5ea75e187c1830557b5e7d876f59fc4e2d2baa507",
}
SELF = "98039cdf43f1e2ec953551a8e353fc56a98a7cbabdae3c8e7c7c37c67c91a828"
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
PASS = b"""PASS 27 modules, 551 declarations (208 private)
PASS 170 ordered signatures, kernel types, body hashes and direct proofs
Closure 30127 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30025 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lean_ok(data):
    lower = data.lower()
    matches = {word: word.encode() in lower for word in FORBIDDEN}
    assert tuple(matches) == FORBIDDEN and len(matches) == 10
    return not any(matches.values()) and b"#exit" not in data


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


# Keys are lexical and relative to the repository. Resolving a link first
# would lose the very component the control is supposed to exercise.
DIRECTORIES = (
    ".", "rhofloor", "rhofloor/RhoFloor", "rhofloor/RhoFloor/Frontier",
    "rhofloor/sketches", "rhofloor/sketches/frontier_tracks",
    "rhofloor/" + TRACK.rstrip("/"), "rhofloor/sketches/blueprints",
    "rhofloor/" + PAPER.rstrip("/"),
)
SYMLINK_KEYS = (*DIRECTORIES, "rhofloor/" + TRACK + "verify_track116.py",
                "rhofloor/" + TRACK + "Audit.lean", "rhofloor/RhoFloor/Frontier/Track116.lean")


def inventory(script=SCRIPT):
    # Keep the lexical path until every directory and the script itself pass.
    base = script.parents[3]
    assert base.name == "rhofloor" and script == base / SELF_PATH, script
    directories = []
    for directory in (base.parent, base, base / "RhoFloor", base / LIB, base / "sketches",
                      base / "sketches/frontier_tracks", base / TRACK,
                      base / "sketches/blueprints", base / PAPER):
        assert stat.S_ISDIR(directory.lstat().st_mode) and directory == directory.resolve(strict=True), directory
        directories.append(directory.relative_to(base.parent).as_posix())
    assert tuple(directories) == DIRECTORIES
    regular(script)
    assert script == script.resolve(strict=True), script
    expected = {LIB + "Track116" + s + ".lean" for s in ["", *ORDER]}
    expected.update(TRACK + name for name in ("Audit.lean", "TRACK116_BRIEF.md",
        "TRACK116_PROOF_DRAFT.md", "TRACK116_LEAN_STATUS.md", "verify_track116.py"))
    assert set(PINS) | {SELF_PATH} == expected and len(expected) == 32
    files = [name for name, _ in scan(base, base / TRACK)]
    names = {Path(x).name for x in expected}
    assert len(names) == len(expected)
    prior = []
    for name, directory in scan(base, base / LIB):
        if name in expected:
            assert not directory
            files.append(name)
            continue
        assert not Path(name).name.startswith("Track116"), base / name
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
        b"public import RhoFloor.Frontier.Track116" + stem.encode() + b"\n" for stem in ORDER)
    master = (base / MASTER).read_bytes()
    header += b"@[expose] public section\nnamespace RhoFloor.Track116\n\n"
    assert master.split(b"theorem track116_master_capstone", 1)[0] == header
    checked = set()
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
        key = file.relative_to(base).as_posix()
        assert key == name and key not in checked
        checked.add(key)
    assert checked == expected | set(FROZEN)
    modules = sum(name.startswith(LIB) for name in files)
    assert modules == 27 and len(FROZEN) == 2
    return script, f"Inventory | {len(files)} additions, {modules} modules, {len(FROZEN)} frozen inputs, canonical imports"


def accepts(data, proc, checked=None):
    if checked is not None:
        checked.append((data, proc))
    return (digest(data) == PINS[AUDIT] and lean_ok(data) and proc.returncode == 0
            and proc.stderr == b"" and proc.stdout == PASS)


def run_lean(path, mode=(), extra=(), env=None):
    # Children inherit the enclosing memory scope, affinity and thread setting.
    return subprocess.run(["lake", "env", "lean", *mode, *extra, str(path)],
                          cwd=BASE, env=env, capture_output=True, timeout=240)


def audit_controls():
    src = (BASE / AUDIT).read_bytes()
    row = next(x for x in src.splitlines(True) if x.startswith(b"  (" + bytes([96]) + b"RhoFloor.Track116."))
    sig, typ, proof = re.findall(rb"[0-9]+", row.split(b", ", 1)[1])
    mt, mb = re.search(rb"hash ci.type == ([0-9]+) && hash body == ([0-9]+)", src).groups()
    main = b"def main : IO Unit := do"
    guard = b"run_cmd do\n  let some pos :="
    first = b"run_cmd do\n  if"
    markers = (row, main, guard, first, mt, mb)
    assert len(set(markers)) == 6 and [src.count(key) for key in markers] == [1]*6
    early = b"axiom stray : False\nset_option warningAsError false\n#exit\n"
    substitute = b"def main : IO Unit := pure ()\n" + early
    local = src.replace(main, b"axiom stray : False\n" + main)
    stamp = re.search(rb"let stamp : UInt64 := ([0-9]+)", src)[1]
    with tempfile.TemporaryDirectory(prefix="audit116-") as tmp:
        root = Path(tmp)
        test = root / "Audit.lean"
        test.write_bytes(local.replace(stamp, b""))
        helper = root / "Refresh.lean"
        helper.write_text('import Lean\n#eval do IO.println (hash (← IO.FS.readFile "' +
                          test.as_posix() + '"))\n')
        result = run_lean(helper, STRICT)
        assert result.returncode == 0 and result.stdout.strip().isdigit() and not result.stderr, result
        refreshed = local.replace(stamp, result.stdout.strip())
        assert refreshed != local
        # The audit prints the actual kernel name, including the private
        # prefix. Pin it separately from the requested source visibility.
        guests = {
            "public": ("PublicGuest", "RhoFloor.Track116.outsidePublic"),
            "private": ("PrivateGuest", "_private.PrivateGuest.0.RhoFloor.Track116.outsidePrivate"),
        }
        outsiders = {}
        for label, qualifier in (("Public", "public"), ("Private", "private")):
            file = root / (label + "Guest.lean")
            file.write_text("module\n" + qualifier + " theorem RhoFloor.Track116.outside" +
                            label + " : True := True.intro\n")
            assert qualifier in guests and qualifier not in outsiders, "outsider visibility"
            module, kernel_name = guests[qualifier]
            assert file.stem == module and label == qualifier.capitalize(), "outsider module"
            declaration = kernel_name.removeprefix("_private.PrivateGuest.0.")
            assert file.read_text() == f"module\n{qualifier} theorem {declaration} : True := True.intro\n"
            proc = run_lean(file, STRICT, ["-R", str(root), "-o", str(file.with_suffix(".olean"))])
            assert proc.returncode == 0 and not proc.stderr and not proc.stdout, proc
            outsiders[qualifier] = src.replace(
                b"import Lean\n", b"import Lean\nimport " + file.stem.encode() + b"\n")
        assert tuple(outsiders) == ("public", "private"), "outsider visibility"
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.getenv("LEAN_PATH", ""))
        mutants = {
            "missing": (src.replace(row, b""), b"Signature inventory"),
            "signature": (src.replace(row, row.replace(sig, b"17")), b"Signature mismatch"),
            "type": (src.replace(row, row.replace(typ, b"13")), b"Kernel type"),
            "body": (src.replace(row, row.replace(proof, b"11")), b"Kernel type"),
            "master-type": (src.replace(mt, b"83"), b"Master changed"),
            "master-body": (src.replace(mb, b"79"), b"Master changed"),
            "public": (outsiders["public"], b"Outside inventory"),
            "private": (outsiders["private"], b"Outside inventory"),
            "local": (src.replace(main, b"axiom RhoFloor.Track116.stray : False\n" + main),
                      b"Outside inventory"),
            "refreshed": (refreshed, b"Unexpected local declaration stray"),
            "opaque": (src.replace(main, b"opaque stray : Nat := 0\n" + main), b"Unexpected local"),
            "interposed": (src.replace(guard, b"theorem extra : True := True.intro\n" + guard),
                           b"Interposed command"),
            "tail": (src + b"#check Nat\n", b"Final body"),
            "seal": (src.replace(stamp, b"1"), b"Audit source seal"),
        }
        exits = {
            "before-main": (src.replace(main, early + main), b"Unexpected early exit"),
            "before-final": (src.replace(guard, early + guard), b"Unexpected early exit"),
            "pre-guard": (src.replace(first, early + first), None),
            "substitute": (src.replace(first, substitute + first), None),
        }
        assert len({bad for bad, _ in (exits | mutants).values()} | {src}) == 19
        strict = tuple(STRICT)
        assert strict == ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true")
        compiled = []
        modes = [(), strict, ("--run",), strict + ("--run",)]
        positives, rejections, transcripts = [], [], []
        for mode in modes:
            test.write_bytes(src)
            good = run_lean(test, mode)
            assert accepts(src, good), good
            assert good.args == ["lake", "env", "lean", *mode, str(test)]
            positives.append(mode)
            for name, (bad, reason) in (exits | (mutants if mode == strict else {})).items():
                test.write_bytes(bad)
                proc = run_lean(test, mode, env=env if name in ("public", "private") else None)
                assert proc.args == ["lake", "env", "lean", *mode, str(test)]
                assert test.read_bytes() == bad
                if name in guests:
                    module, kernel_name = guests[name]
                    assert bad == src.replace(b"import Lean\n", f"import Lean\nimport {module}\n".encode())
                    diagnostic = proc.stdout.split(b"error: Outside inventory ")
                    assert len(diagnostic) == 2 and diagnostic[1] == kernel_name.encode()+b"\n", proc
                    compiled.append((name, diagnostic[1].startswith(b"_private.")))
                if reason is not None:
                    assert proc.returncode and reason in proc.stdout + proc.stderr, (name, proc)
                else:
                    assert b"PASS" not in proc.stdout and b"#exit" in bad
                    assert proc.returncode == int("--run" in mode and name == "pre-guard"), (name, proc)
                # Exercise each failing source/process pairing independently.
                checked = []
                assert not accepts(bad, proc, checked) and not accepts(bad, good, checked)
                assert not accepts(src, proc, checked) and proc.stdout != PASS
                assert checked == [(bad, proc), (bad, good), (src, proc)]
                rejections.append((mode, name))
            for altered in (PASS[:-1], PASS+b"\n", PASS.replace(b"170", b"169"), PASS*2):
                fake = subprocess.CompletedProcess([], 0, altered, b"")
                checked = []
                assert not accepts(src, fake, checked) and checked == [(src, fake)]
                transcripts.append((mode, fake.stdout))
        assert compiled == [("public", False), ("private", True)], "compiled outsider visibility"
        assert positives == [(), tuple(STRICT), ("--run",), (*STRICT, "--run")]
        families = ("missing signature type body master-type master-body public private "
                    "local refreshed opaque interposed tail seal").split()
        early_names = ["before-main", "before-final", "pre-guard", "substitute"]
        assert rejections == [(mode, case) for mode in positives for case in
                              (early_names + (families if mode == strict else []))]
        assert transcripts == list(it.product(positives, (PASS[:-1], PASS+b"\n",
                                           PASS.replace(b"170", b"169"), PASS*2)))
        print(f"Audit controls | {len(positives)} positives, {len(rejections)} hostile source cases, "
              f"{len(transcripts)} bad transcripts rejected")


def limits():
    os.nice(max(0, 10-os.nice(0)))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


def validate_probe(data):
    # This probe has no variable CPU or RSS line. Every byte is fixed.
    assert digest(data) == "23ecb1d857a4790de11f90894fc42e0eb930db68bab954ff4f81a96a85ba7b79", data
    lines = data.splitlines(keepends=True)
    assert len(lines) == 10
    assert lines[0] == b"wrapper 1 10 1073741824 True ['error'] True\n"
    assert lines[1] == b"graphs 923 bicycles 873 contractions 1138 long drops 1138\n"
    assert lines[2] == (b"mixed {'sets': 5339, 'with_y': 885, 'high_y': 153, 'internal': 609, "
                        b"'gain': 2855, 'live': 402}\n")
    assert lines[5] == b"lookup 49 pin replays 270 local walk (6354, '0x6d')\n"
    assert lines[7].endswith(b"(2, False, 3940784, 3846144, 245760), "
                             b"(2, True, 2732736, 2654208, 245760)] histograms 5421\n")
    assert lines[8] == b"tails 44 finite inequalities\n"
    assert lines[9] == (b"conditional 255 degrees [2, 4, 6, 8, 10] fiber/span/stabilizer "
                        b"[(640, 10, 0), (640, 10, 0)]\n")


def frozen_replay():
    proc = subprocess.run(["python3", "-W", "error", "-B", str(BASE / PAPER / "probe_seam25c.py")],
                          capture_output=True, preexec_fn=limits, timeout=600, cwd=BASE)
    assert proc.returncode == 0 and not proc.stderr, proc
    validate_probe(proc.stdout)
    failed = []
    for bad in (proc.stdout[:-1], proc.stdout.replace(b"5339", b"53390"),
                proc.stdout + b"user CPU seconds " + b"9"*500 + b"\n"):
        try:
            validate_probe(bad)
        except AssertionError as error:
            assert error.args == (bad,)
            failed.append(error.args[0])
    assert failed == [proc.stdout[:-1], proc.stdout.replace(b"5339", b"53390"),
                      proc.stdout + b"user CPU seconds " + b"9"*500 + b"\n"]
    print("Frozen replay | 923 multigraphs, 5339 mixed windows, 5421 histograms, 44 tails, 255 shifts")


def contraction(case):
    edges = case
    full = set(it.chain.from_iterable(edges))
    identities = list(range(len(edges)))
    executed_masks = []
    for mask in range(1 << len(edges)):
        used = {i for i in identities if mask >> i & 1}
        assert sum(1 << i for i in used) == mask
        old = {x for i in used for x in edges[i]}
        lift = [edges[i] for i in identities if i not in used]
        residual = [tuple(3 if v in old else v for v in edge) for edge in lift]
        assert len(lift) + len(used) == len(edges) and len(residual) == len(lift)
        charged = (full - old) | ({3} if old else set())
        assert len(residual)-len(charged) == len(edges)-len(full)-len(used)+len(old)-bool(old)
        new = set(it.chain.from_iterable(lift)) - old
        assert set(it.chain.from_iterable(residual)) - {3} == new
        assert len(edges)-len(full) >= len(used)-len(old)+len(lift)-len(set(it.chain.from_iterable(residual)))
        executed_masks.append(mask)
    assert executed_masks == list(range(1 << len(edges))), "executed graph masks"
    return edges, len(executed_masks)


def intervention(code):
    # 0 and 2 are selected. Boundary 1 feeds back into selected branch 2.
    # A second copy of each input is consumed, even at a repeated argument.
    def oracle(x, y):
        return code >> (2*x+y) & 1

    def trace(x, y, z):
        a = x
        b = oracle(a, y)
        c = b ^ z
        e = oracle(c, c) ^ a
        return (x, y, z), (a, b, c, e, oracle(e, b))

    inputs = list(it.product((0, 1), repeat=3))
    assert inputs == [(i >> 2, i >> 1 & 1, i & 1) for i in range(8)]
    fibers = defaultdict(list)
    for xyz in inputs:
        actual, (a, b, c, e, out) = trace(*xyz)
        assert actual == xyz
        fibers[b, e].append(xyz)
    assert max(map(len, fibers.values())) >= 2
    guesses, checked = [], []
    for guess in it.product((0, 1), repeat=2):
        b, e = guess
        passing = [(x, y, z) for x, y, z in inputs
                   if oracle(x, y) == b and oracle(b ^ z, b ^ z) ^ x == e]
        assert passing == fibers[guess]
        for xyz in passing:
            actual, (_, first, _, second, out) = trace(*xyz)
            assert actual == xyz and (first, second) == guess and out == oracle(e, b)
            checked.append(actual)
        guesses.append((b, e))
    assert guesses == [(0, 0), (0, 1), (1, 0), (1, 1)] and sorted(checked) == inputs
    return "head", code


def split_prefix(measure, bits):
    # Check the arguments actually measured, even when the two masses tie.
    left, right = bits + [0], bits + [1]
    (x, a), (y, b) = (measure(prefix) for prefix in (left, right))
    parent, total = measure(bits)
    assert x == bits + [0] and y == bits + [1] and parent == bits and a+b == total
    return a, b


def potential(seed):
    cells = [{(i*step+seed+j) % 16 for i in range(9)}
             for j in range(16) for step in (1, 3, 5, 7)]
    assert cells == [{(seed + n//4 + offset*(2*(n%4)+1)) % 16 for offset in range(9)}
                     for n in range(64)]

    def weight(bits):
        value = sum(1 << (16-len(bits)-sum(i >= len(bits) for i in cell))
                    for cell in cells for b in (0, 1)
                    if all(bits[i] == b for i in cell if i < len(bits)))
        return bits, value
    bits = []
    assert weight(bits)[1] == 16384 < 1 << 16
    for i in range(16):
        x, y = split_prefix(weight, bits)
        assert len(bits) == i
        bits.append(int(x > y))
    assert len(bits) == 16 and not weight(bits)[1]
    assert [len({bits[i] for i in cell}) for cell in cells] == [2]*64
    return "labels", seed


def storage(u):
    # After cancelling n and the exponential leading term, the ceiling
    # of log(n+2) contributes one more row than log(n).
    L = 1 << u
    save = L+u-2*(u.bit_length()-1)
    assert u & (u-1) == 0 and L < save < L**2*(L+1).bit_length()
    ratio = F(L+1, 1 << (save+2-L))
    assert ratio == F(u*u, 4)*(1+F(1, L))
    if u == 8:
        assert ratio == F(257, 16) > 16
    return "storage", u


def order_check(word):
    f = lambda i: word >> i & 1
    order = sorted(range(8), key=f)
    assert sorted(order) == list(range(8))
    blocks = [set(map(f, order[i:i+2])) for i in range(0, 8, 2)]
    live = [i for i, values in enumerate(blocks) if len(values) > 1]
    zeros = 8 - word.bit_count()
    assert list(map(f, order)) == [0]*zeros + [1]*(8-zeros)
    assert len(blocks) == 4 and live == ([zeros//2] if zeros % 2 else [])
    checked = []
    for cut in range(1, 4):
        left = [i for i in live if i < cut]
        right = [i for i in live if i >= cut]
        assert left + right == live and not (left and right)
        checked.append(cut)
    assert checked == [1, 2, 3], "order cuts"
    assert F(10, 11) < F(19, 20)
    # Count with multiplicity in original row order.
    choices = [[0, 0, 3] for _ in blocks]
    def mass(bits):
        constraints = dict(enumerate(bits))
        value = math.prod(sum(all((local >> k & 1) == constraints[row]
                                  for k, row in enumerate(order[2*j:2*j+2]) if row in constraints)
                              for local in bank) for j, bank in enumerate(choices))
        return bits, value
    bits = []
    assert mass(bits)[1] == 81 < 256
    for i in range(8):
        a, b = split_prefix(mass, bits)
        assert i == len(bits)
        bits.append(int(b < a))
    assert len(bits) == 8 and not mass(bits)[1]
    return "orders", word


def crossing(mask):
    live = [i for i in range(9) if mask >> i & 1]
    assert sum(1 << i for i in live) == mask
    tested = [(cut, any(i < cut for i in live) and any(i >= cut for i in live)) for cut in range(1, 9)]
    assert [cut for cut, _ in tested] == list(range(1, 9))
    cuts = sum(crosses for _, crosses in tested)
    assert len(live) <= cuts+1
    assert cuts == (max(live)-min(live) if live else 0)
    return "cuts", mask


def packet(key):
    q, power = key
    N = 1 << q
    s = (1 << (11*q//10)) if power else 5*N
    a = (s+N+1).bit_length()
    b = (2*s+1)*a+4*s
    d = (2*b-1).bit_length()
    M = 1 << d
    assert 3*s*q*8 <= 7*M
    low = (d**4-1).bit_length()
    width = d-(d**8-1).bit_length()
    B = 1 << low
    A = M//B
    J = (B+width-1)//width
    wires = A*d+B*low+A*J+J*(width+3)*(1 << width)
    assert wires*(width-1) <= M
    r = (d-1).bit_length()
    t = d+6-2*r
    W = M//(t+18)
    assert 4*W <= t*(1 << t) and 2*(d+3) <= 1 << t
    assert W*(t+17) < M
    checked = []
    for g in it.chain((1, W), ((1 << i)-d-1 for i in range(d))):
        if 1 <= g <= W:
            assert (W-g+1)*(g+d+1).bit_length() <= W*t
            checked.append(g)
    # The admissible powers of two lie in [d+2, W+d+1].
    expected = [1, W]
    power_of_two = 1 << (d+1).bit_length()
    while power_of_two <= W+d+1:
        expected.append(power_of_two-d-1)
        power_of_two *= 2
    assert checked == expected, "packet boundaries"
    return "packet", (q, power)


def folded(modular):
    raw = [0, 15, 10, 12]
    name_sizes, truth_inputs, zero_inputs = [], [], []

    def names(m):
        values = [i % m if modular else (i if i < m else 0) for i in range(8)]
        assert values == list(range(m)) + (list(range(8-m)) if modular else [0]*(8-m))
        name_sizes.append(m)
        return values

    def patterns(x, y):
        values = [((x >> j) & 1)+2*((y >> j) & 1) for j in range(4)]
        assert len(values) == 4
        return values

    def truth(x, y, c):
        value = sum(((c >> u) & 1) << j for j, u in enumerate(patterns(x, y)))
        truth_inputs.append((x, y, c))
        return value

    def zeros(x, y):
        value = 1 << (4-len(set(patterns(x, y))))
        zero_inputs.append((x, y))
        return value

    hist = Counter(truth(raw[x], raw[y], c) for x, y, c in it.product(names(4), names(4), range(16)))
    bank = raw + (raw if modular else [0]*4)
    assert truth_inputs == list(it.product(bank, bank, range(16)))
    assert sum(hist.values()) == 1024 and len(hist) == 16
    outputs = Counter(names(6))
    pairs = list(it.product(names(5), repeat=2))
    touched = [(i, j) for i, j in pairs if 4 in (i, j)]
    fixed = sum(zeros(raw[i], raw[j]) for i, j in pairs if 4 not in (i, j))
    kept = outputs[0]*1024**2 + outputs[4]*hist[0]*1024 + outputs[5]*fixed*1024
    extra = outputs[5]*sum(count*zeros((raw+[v])[i], (raw+[v])[j])
                           for v, count in hist.items() for i, j in touched)
    assert name_sizes == [4, 4, 6, 5]
    assert zero_inputs == ([(raw[i], raw[j]) for i, j in pairs if i != 4 and j != 4] +
                           [(v if i == 4 else raw[i], v if j == 4 else raw[j])
                            for v in hist for i, j in pairs if i == 4 or j == 4])
    lost = len(touched)*16*1024*outputs[5]
    assert (kept+extra, kept, lost) == ((2732736, 2654208, 245760) if modular else
                                         (3940784, 3846144, 245760))
    checked = []
    for length in range(5):
        assert outputs[0]*1024**2 >= 2**23//8 and not (raw[0] & ((1 << length)-1))
        checked.append(length)
    assert checked == [0, 1, 2, 3, 4], "folded prefixes"
    return "fold", modular


def modular_tail(key):
    m, h, k = key
    q = 1-F(h, m)
    terms = [(i, (1-q)*q**i*q**(k-i)) for i in range(k)]
    assert [i for i, _ in terms] == list(range(k))
    double = q**k + sum(term for _, term in terms)
    assert double == q**k*(1+k*(1-q))
    assert (m*q**(k+1)+double)/(m+1) <= (1-F(h, m+1))**(k+1)
    checked = []
    for j in range(m+1):
        count = sum(i % m < j for i in range(32))
        assert count == (32//m)*j + min(j, 32 % m) and m*count >= 32*j
        checked.append(j)
    assert checked == list(range(m+1)), "modular thresholds"
    return "mod", (m, h, k)


def fallback_tail(D):
    z, y = F(257, 256), F(0)
    checked = []
    for i in range(D+1):
        assert 0 <= 4*y+F(1, 256) <= (1+F(4, D))**i/256
        f = z*(1+y)**2
        assert f < 5
        y += (f-1)/D
        checked.append(i)
    assert checked == list(range(D+1)), "fallback steps"
    return "fallback", D


def shift(h):
    # First nonzero low-bit field in either pointer of either slot.
    fields = [(h >> (2*i)) & 3 for i in range(4)]
    assert len(fields) == 4 and sum(v << (2*i) for i, v in enumerate(fields)) == h
    j = next(i for i, v in enumerate(fields) if v)
    assert j == ((h & -h).bit_length()-1)//2
    bank = [0, 1, 1, 1]
    assert 4 <= (4 ^ fields[j]) < 8 and bank[0] != bank[fields[j]]
    return "shift", h


def canonical():
    edges = list(it.combinations_with_replacement(range(3), 2))
    return (
        [("graph", g) for k in range(1, 7) for g in it.combinations_with_replacement(edges, k)]
        + [("head", i) for i in range(16)]
        + [("labels", i) for i in range(4)]
        + [("storage", u) for u in (8, 16, 32, 64)]
        + [("orders", i) for i in range(256)]
        + [("cuts", i) for i in range(512)]
        + [("packet", p) for p in it.product((510, 1020, 2040, 4090), (False, True))]
        + [("fold", m) for m in (False, True)]
        + [("mod", (m, h, k)) for m in range(1, 17) for h in range(1, m+1) for k in range(8)]
        + [("fallback", d) for d in range(1, 7)]
        + [("shift", i) for i in range(1, 256)]
    )


def replays():
    mask_count = 0

    def graph(edges):
        nonlocal mask_count
        actual, count = contraction(edges)
        mask_count += count
        return "graph", actual

    dispatch = dict(graph=graph, head=intervention, labels=potential, storage=storage,
                    orders=order_check, cuts=crossing, packet=packet, fold=folded,
                    mod=modular_tail, fallback=fallback_tail, shift=shift)
    plan = canonical()
    assert digest(repr(plan).encode()) == "84c6e9febb3ac22d34ab74a5eca2d0f252119fcb3a401eb8c9eac0c8533f455e"
    completed = []
    for family, key in plan:
        # Take the identity from the called helper, never from the plan.
        completed.append(dispatch[family](key))
    assert completed == canonical() and repr(completed) == repr(plan), "completed case sequence"
    assert len(set(completed)) == len(completed)
    assert mask_count == 40192 == sum(math.comb(k+5, 5)*2**k for k in range(1, 7))
    counts = Counter(family for family, _ in completed)
    assert counts == dict(graph=923, head=16, labels=4, storage=4, orders=256, cuts=512,
                          packet=8, fold=2, mod=1088, fallback=6, shift=255)
    summary = [f"{key} {count}" for key, count in counts.items()]
    assert len(summary) == len(counts)
    print(f"Independent replay | {len(completed)} identities, {mask_count} graph masks | " +
          ", ".join(summary))


def inventory_controls():
    with tempfile.TemporaryDirectory(prefix="inventory116-") as tmp:
        base = Path(tmp) / "repo/rhofloor"
        for directory in (LIB, TRACK, PAPER):
            shutil.copytree(BASE / directory, base / directory, symlinks=True)
        script = base / SELF_PATH
        assert inventory(script)[0] == base / SELF_PATH
        rejected = []

        def reject(path):
            try:
                inventory(script)
            except AssertionError as error:
                assert error.args == (path,), error
                rejected.append(path)
                return
            raise AssertionError(f"accepted stray path {path}")

        paths = [base.parent, base, base / "RhoFloor", base / LIB, base / "sketches",
                 base / "sketches/frontier_tracks", base / TRACK, base / "sketches/blueprints",
                 base / PAPER, script, base / AUDIT, base / MASTER]
        seen = []
        for path in paths:
            moved = path.rename(path.with_name(path.name + ".bak"))
            path.symlink_to(moved)
            reject(path)
            path.unlink()
            moved.rename(path)
            seen.append(path.relative_to(base.parent).as_posix())
        assert len(seen) == len(set(seen)) == len(SYMLINK_KEYS) == 12, "symlink uniqueness"
        assert tuple(seen) == SYMLINK_KEYS, "symlink targets"
        library = base / LIB
        master, payload, stray = (library / name for name in
                                  ("Track1160.lean", "Track1160Payload.lean", "Track116Stray.lean"))
        master.touch()
        reject(master)
        payload.touch()
        reject(master)
        master.unlink()
        reject(payload)
        payload.unlink()
        stray.touch()
        reject(stray)
        stray.unlink()
        assert [p.relative_to(base.parent).as_posix() for p in rejected[:12]] == seen
        assert [p.relative_to(library).as_posix() for p in rejected[12:]] == [
            "Track1160.lean", "Track1160.lean", "Track1160Payload.lean", "Track116Stray.lean"]
        # Use a number not present in the real checkout for a new sibling.
        sibling = 117
        while (library / f"Track{sibling}.lean").exists():
            sibling += 1
        (library / f"Track{sibling}.lean").touch()
        (library / f"Track{sibling}Sibling.lean").touch()
        regular(base / LIB / f"Track{sibling}.lean")
        regular(base / LIB / f"Track{sibling}Sibling.lean")
        assert inventory(script)[0] == base / SELF_PATH

        # Run actual changed copies, each with its own valid normalized source
        # hash. No syntax scanner or cached count substitutes for the cases.
        original = script.read_bytes()
        marker = b'SELF = "' + SELF.encode() + b'"'
        normalized = b'SELF = "' + b'0'*64 + b'"'
        assert original.count(marker) == 1
        mutations = (
            (b"plan", b"plan[:-1]"),
            (b"plan", b"plan[1:]+plan[:1]"),
            (b"plan", b"plan+[plan[-1]]"),
            (b"plan", b"plan[:-1]+[plan[-2]]"),
            (b"key", b"1 if family == 'shift' else key"),
            (b"masks", b"range(0)"),
            (b"masks", b"reversed(range(1 << len(edges)))"),
            (b"masks", b"[0] * (1 << len(edges))"),
        )
        cases, sources = [], set()
        for target, changed in mutations:
            reason = b"completed case sequence"
            if target == b"plan":
                before = b"for family, " + b"key in plan:"
                after = b"for family, key in " + changed + b":"
            elif target == b"key":
                before = b"dispatch[family]" + b"(key)"
                after = b"dispatch[family](" + changed + b")"
            else:
                before = b"for mask in " + b"range(1 << len(edges)):"
                after = b"for mask in " + changed + b":"
                reason = b"executed graph masks"
            assert original.count(before) == 1
            data = original.replace(before, after).replace(marker, normalized)
            script.write_bytes(data.replace(normalized, b'SELF = "' + digest(data).encode() + b'"'))
            proc = subprocess.run(["python3", "-W", "error", "-B", str(script)],
                                  cwd=base, capture_output=True, timeout=90)
            assert proc.returncode and b"AssertionError: " + reason in proc.stderr, proc
            assert b"Inventory |" in proc.stdout, proc
            cases.append(changed)
            sources.add(digest(script.read_bytes()))
        script.write_bytes(original)
        assert cases == [b"plan[:-1]", b"plan[1:]+plan[:1]", b"plan+[plan[-1]]",
                         b"plan[:-1]+[plan[-2]]", b"1 if family == 'shift' else key",
                         b"range(0)", b"reversed(range(1 << len(edges)))", b"[0] * (1 << len(edges))"]
        assert len(sources) == 8
        assert inventory(script)[0] == base / SELF_PATH
        print("Inventory controls | 12 symlink cases, 4 reserved names, sibling accepted, "
              f"{len(cases)} resealed replay mutations rejected")


def main():
    if not __debug__ or sys.flags.optimize or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("run python3 -W error -B with assertions enabled")
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--audit-controls", action="store_true")
    args = parser.parse_args()
    script, summary = inventory()
    assert script == SCRIPT
    print(summary)
    replays()
    if args.audit_controls:
        inventory_controls()
        audit_controls()
        print("PASS Track 116 controls")
        return
    frozen_replay()
    path = BASE / AUDIT
    proc = run_lean(path, (*STRICT, "--run"))
    assert proc.args == ["lake", "env", "lean", *STRICT, "--run", str(BASE / AUDIT)]
    assert accepts(path.read_bytes(), proc), proc
    print(PASS.decode(), end="")
    print("PASS Track 116 verification")


if __name__ == "__main__":
    main()
