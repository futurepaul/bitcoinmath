#!/usr/bin/env python3
"""Closed byte inventory, independent finite checks and live Lean audit controls."""
import itertools as it
import math
import os
import re
import resource
import shutil
import warnings
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).absolute().parents[3]
TRACK = "sketches/frontier_tracks/track117_seam25b_5over2_ratio_n2logn_4bit_coincidence_and_sigma2_oracle/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/"
ORDER = "Codes Support Five Joint Arms ArmA ArmB ArmC ArmD ArmE ArmF SquaresA SquaresB SquaresC SquaresD Chains Four Cone Transition Orbits Prediction Books Adaptive Switching Separation Theta ThetaA ThetaB ThetaC ThetaD ThetaE ThetaF ThetaG ThetaH ThetaI ThetaJ Centers Minimum".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "65340600e234fe8b555ee972755258e7c2e77aee878851b837dc3418952df242",
    PAPER + "probe_seam25b.py": "4450f192f32f880de6f0506df241bcbe63e2b7da9bc0ad4b2e092aa3b758cdc1",
}
PINS = {
    LIB + "Track117.lean": "ebf38f3a928a5e0e985f016c7f5a72602b360e3a5bc481cd1acdbf3945dcb5e2",
    LIB + "Track117Adaptive.lean": "bfdebe32ada48401eb0fd5b6be72b041c12b95b51daf196fee79783230f45d42",
    LIB + "Track117ArmA.lean": "3d80c0b786adcfdbbf49dbb8f578c497cac391c910e1ac89af4c0a19633e4da6",
    LIB + "Track117ArmB.lean": "ed06cd4787a927ece874badde0a334fb8a274b3520b0c71709d6a15f4ef42530",
    LIB + "Track117ArmC.lean": "2836471ce0b906e993fb15043e51a43dcfe1c51b231885712859ed18f9f27cfb",
    LIB + "Track117ArmD.lean": "1e389154c72d788d4f4d3da94c5f8541038b0982dcf3c3aba62c75447adf0300",
    LIB + "Track117ArmE.lean": "5a5d2e623b6d14268f8a2966e829922a5fd1ed69525344c695785906ebcfd47b",
    LIB + "Track117ArmF.lean": "4d5a487643114157443438f4dd69b384e1bc0980fdf8a4f0277696865bed32dc",
    LIB + "Track117Arms.lean": "a2348e157d0c4c14ed483e55f7fea5de035dcf46ec0e117e866578045ff1d0f6",
    LIB + "Track117Books.lean": "9982d27649c91b802138d946c2295ffed91418d4b8e4961c5cfee167f8269ba1",
    LIB + "Track117Centers.lean": "9faee9794aced8ce0d44ff0f49fbb3cf3b503d413405fae718554da468217e64",
    LIB + "Track117Chains.lean": "dd6814dbf33b5c64ffa6a75a4e4122ba5631849e8141eaffa2cebcf80c3d07e5",
    LIB + "Track117Codes.lean": "80d401fb00660f1690b14c354e57fea9c0c37350b6d4be014d7e1da01cf47570",
    LIB + "Track117Cone.lean": "adbf2677750c78ca50fd5276210dfff0869036218f1d4313aa690949c44c8077",
    LIB + "Track117Five.lean": "ea175a8f461deae51d0d16a197cf72c939c1b65095c5b72f36452b7739f68dff",
    LIB + "Track117Four.lean": "c4f8948d747bec3857a4796677d15880d9cc092f607cf580dca1f1dffb9c5b5b",
    LIB + "Track117Joint.lean": "d3ef8eebb16a3293b26c8b55cef6817354e52de9e473ccccf70af91370b850d1",
    LIB + "Track117Minimum.lean": "cd75d54ac7342ae54265cf1757882de64ca097f824cd9c3c9c4a3ae3259263eb",
    LIB + "Track117Orbits.lean": "e198d6f035fe258d632a1654c695b698abbf3986a63c398cd713ee8f87b1f7ec",
    LIB + "Track117Prediction.lean": "fb11a4741faf0e7fa704e048edc0c8e714d31b2c2f47e13b5cd3fb950d53758b",
    LIB + "Track117Separation.lean": "d52c87de96436bb59de117eedddc8fab20d0e0abf67d1235a0b6670eb852b31f",
    LIB + "Track117SquaresA.lean": "c4e39f606951f5ac64a0065ad3e48e23d5193589bc37d13f4f74af1b923f8e51",
    LIB + "Track117SquaresB.lean": "f753e8bac0bc44927ac32f1024db7d0f903e6d5ea332c1efeb0ca163b556e2b1",
    LIB + "Track117SquaresC.lean": "f37ce8d294cf8a290971caf4499af38af0d77101f31839e72ce12e22cc89db1a",
    LIB + "Track117SquaresD.lean": "a873bfa867c3d4bb198c76d64a8f0bf3ba66c3173d9064aeefa06cb5d11e2a5e",
    LIB + "Track117Support.lean": "87b68d192afaea5e3904ca6fbb9a4be60c6f52d4d41b1229aa7f66eb4a83b2c0",
    LIB + "Track117Switching.lean": "310f28ca19566d8937530563c8d5bc853b76b2c01658b11e84f5465de9d189a4",
    LIB + "Track117Theta.lean": "b5bdebc211c36cbad5bc81b45831e58aaf0b8324e16a274241df3106aae17ca2",
    LIB + "Track117ThetaA.lean": "d9226a91ed4dab9ace0e71f78dec5d807d98ae86eb45b639c01b51cba03736f1",
    LIB + "Track117ThetaB.lean": "7f28323abcffdf3ed6f99e2dceae6e39ec0c9392b6ae51e9ae1de88cb99e6d92",
    LIB + "Track117ThetaC.lean": "82db0303e142e0c7fd68ba20fd3f04653583dc7a3b0e7708e5f7f0195350b59d",
    LIB + "Track117ThetaD.lean": "f27af1ad76d4bb1ed2a528ec02198b813c730a262866c065ddb7b176e2a23992",
    LIB + "Track117ThetaE.lean": "b6cb30d334766fd50e86407457b49432ba15a13bfdc8b7c28eabdc0256273f5a",
    LIB + "Track117ThetaF.lean": "a783d255f87e1af15239ef45cc59d476493408b7c0f3d2bead0ce6c504f1e36f",
    LIB + "Track117ThetaG.lean": "dae7a0497736d3066828ed31f87850a5d11cd4cb82e0608ef17b7e9a93dccb6e",
    LIB + "Track117ThetaH.lean": "1867db44f0f7acae35f379899eb515a7c70cea92e2953567f5b6ae333c9fb6bc",
    LIB + "Track117ThetaI.lean": "e0e073bafa3a7ff38a2bae5f182891c4d7f6a119c40117876e29336cdcb7eddd",
    LIB + "Track117ThetaJ.lean": "b450bb7c3509cf1296e5d8cc0059bd059d02d4c6b575d4e8103f1b29566cd8c7",
    LIB + "Track117Transition.lean": "ba1e194a16c0eefdadc52f133e2945d0caa7cb2edef38356541a7c3877ea0de2",
    TRACK + "Audit.lean": "c87995e6ba4dd379a4b764dce7991bff27de479cae2f6a4298d186e570534af0",
    TRACK + "TRACK117_BRIEF.md": "73d635d42096d771ba6d0ef66c2f6a74360f135e1d21e7efa78337c3f3b7ea6d",
    TRACK + "TRACK117_LEAN_STATUS.md": "b8d70055398b7d427cfa9c6c32a2fef25f3bcba94ba8f6e72b93fb0c5e21933b",
    TRACK + "TRACK117_PROOF_DRAFT.md": "4bda36062158e7c721d52e941d79d218f97c00fef971e14c332ccdd91ca9e270",
}
SELF = "628e98d0adc06c8e526da5e3073f53845292bcea5133fbd47f7feafb32999578"
VERIFIER = TRACK + "verify_track117.py"
MASTER = LIB + "Track117.lean"
AUDIT = TRACK + "Audit.lean"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
TRANSCRIPT = b"""PASS 39 modules, 589 declarations (206 private)
PASS 202 ordered signatures, kernel types, body hashes and direct proofs
Closure 24479 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 24415 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""


def digest(data):
    return sha256(data).hexdigest()


def clean_lean(data):
    return not any(word in data.decode().lower() for word in FORBIDDEN) and b"#exit" not in data


def sealed_source(data):
    return digest(data) == PINS[AUDIT] and clean_lean(data)


def audit_pass(data, proc):
    return (sealed_source(data) and proc.returncode == 0 and proc.stdout == TRANSCRIPT
            and proc.stderr == b"")


def process(cmd, **kwargs):
    return subprocess.run(cmd, cwd=BASE, capture_output=True, timeout=300, **kwargs)


MODES = (LEAN, ["lake", "env", "lean", "--run"], LEAN + ["--run"])
# Keep the acceptance criteria independent of both LEAN and the execution plan.
EXPECTED_MODES = (
    ("lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"),
    ("lake", "env", "lean", "--run"),
    ("lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--run"),
)


def check_modes(ran_modes):
    assert len(set(ran_modes)) == 3 and tuple(ran_modes) == EXPECTED_MODES, ("audit modes", ran_modes)


def audit_mode(result, path):
    assert result.args[-1] == str(path), result.args
    return tuple(result.args[:-1])


def strict():
    build = process(["lake", "build", "RhoFloor.Frontier.Track117"])
    assert build.returncode == 0 and b"warning:" not in build.stdout + build.stderr, build
    checked = []
    for stem in [*ORDER, ""]:
        p = process([*LEAN, LIB + "Track117" + stem + ".lean"])
        assert p.returncode == 0 and not p.stderr and not p.stdout, p
        checked.append(stem)
    assert checked == ORDER + [""] and len(checked) == 39
    audits = []
    for cmd in MODES:
        result = process([*cmd, AUDIT])
        assert audit_pass((BASE / AUDIT).read_bytes(), result), result
        audits.append(audit_mode(result, AUDIT))
    check_modes(audits)
    print(f"Lean | targeted build, {len(checked)} strict modules, {len(audits)} sealed audits")
    print(result.stdout.decode(), end="")


def audit_controls():
    src = (BASE / AUDIT).read_text()
    row = next(s for s in src.splitlines(True) if s.startswith("  (`RhoFloor.Track117.read_support,"))
    main = "def main : IO Unit"
    guard = "run_cmd do\n  let some pos :="
    first = src.index("run_cmd do\n")
    assert src.count(row) == src.count(main) == src.count(guard) == 1
    stop = "set_option warningAsError false\n#exit\n"
    before = "axiom stray : False\n" + stop
    fake = "def main : IO Unit := pure ()\n" + before
    mutations = {
        "pre-guard": (src[:first] + before + src[first:], None),
        "pre-guard-main": (src[:first] + fake + src[first:], None),
        "before-main": (src.replace(main, stop + main), "Unexpected early exit"),
        "before-guard": (src.replace(guard, stop + guard), "Unexpected early exit"),
        "interposed": (src.replace(guard, "#check Nat\n" + guard), "Interposed command"),
        "extra": (src.replace(guard, "theorem extra : True := trivial\n" + guard), "Interposed command"),
        "tail": (src + "theorem extra : True := trivial\n", "Final body"),
        "tail-command": (src + "#check Nat\n", "Final body"),
        "tail-assumption": (src + "axiom stray : False\n", "Final body"),
        "outside": (src.replace(main, "def RhoFloor.Track117.extra := 0\n" + main), "Outside inventory"),
        "private-import": ("import Stray117\n" + src, "Outside inventory"),
        "missing": (src.replace(row, ""), "Signature inventory"),
        "signature": (src.replace(row, row.replace("3231783167210108096", "13")), "Signature mismatch"),
        "type": (src.replace(row, row.replace("15448668008161465504", "7")), "Kernel type or proof"),
        "proof": (src.replace(row, row.replace("1964687683", "23")), "Kernel type or proof"),
        "master": (src.replace("1465687711", "5"), "Master changed"),
        "inventory": (src.replace("1020242312082014322", "5"), "Module inventory"),
        "seal": (src.replace(main, "-- insert\n" + main), "Audit preamble changed"),
    }
    with TemporaryDirectory(prefix="controls117-") as temp:
        directory = Path(temp)
        path = directory / "Audit.lean"
        stranger = directory / "Stray117.lean"
        stranger.write_text("namespace RhoFloor.Track117\nprivate def foreign := 7\nend RhoFloor.Track117\n")
        p = process([*LEAN, "--root=" + temp, "-o", str(stranger.with_suffix(".olean")), str(stranger)])
        assert p.returncode == 0 and not p.stdout and not p.stderr, p
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        refresh = directory / "Seal.lean"
        refresh.write_text('''import Lean
def main (args : List String) : IO Unit := do
  for file in args do
    IO.println (hash (← IO.FS.readFile file))
''')
        seal = src.split("hash (String.Pos.Raw.extract source 0 pos) == ")[1].split()[0]
        for tag, declaration in (("local-assumption", "axiom stray : False"),
                                 ("local-opaque", "opaque stray : Nat := 0")):
            data = src.replace(main, declaration + "\n" + main)
            path.write_text(data.split(guard)[0])
            p = process([*LEAN, "--run", str(refresh), str(path)])
            assert p.returncode == 0 and not p.stderr and p.stdout.strip().isdigit(), p
            new = p.stdout.decode().strip()
            assert seal != new
            mutations[tag] = (data.replace(seal, new), "Unexpected local declaration stray")
        assert len(mutations) == 20 and len({d for d, _ in mutations.values()}) == 20
        clean = rejected = edited_rejected = 0
        completed, passed, transcripts = [], [], []
        corrupt = (TRANSCRIPT[:-1], TRANSCRIPT + b"\n", TRANSCRIPT.replace(b"\n", b"\r\n"),
                   TRANSCRIPT * 2, b"")
        for mode in MODES:
            cmd = [*mode, str(path)]
            path.write_text(src)
            good = process(cmd, env=env)
            assert audit_pass(src.encode(), good), good
            passed.append(audit_mode(good, path))
            outsiders = []
            clean += 1
            families = 0
            for key, (text, expected) in mutations.items():
                raw = text.encode()
                path.write_bytes(raw)
                test = process(cmd, env=env)
                assert not sealed_source(raw), key
                assert not audit_pass(raw, test) and not audit_pass(raw, good), key
                assert not audit_pass(src.encode(), test), (key, test)
                if expected is None:
                    line = text[:text.index("#exit")].count("\n") + 1
                    msg = f"{path}:{line}:0: warning: using 'exit' to interrupt Lean\n".encode()
                    assert test.stdout in (b"", msg), (key, test)
                    if "--run" in mode and key == "pre-guard":
                        assert test.returncode and b"unknown declaration 'main'" in test.stderr, test
                    else:
                        assert test.returncode == 0 and not test.stderr, test
                else:
                    assert test.returncode != 0 and expected.encode() in test.stdout + test.stderr, (key, test)
                if expected == "Outside inventory":
                    targets = re.findall(rb"Outside inventory (\S+)", test.stdout + test.stderr)
                    assert len(targets) == 1, (key, test)
                    outsiders.append((key, targets[0]))
                families += 1
                completed.append((audit_mode(test, path), key))
                rejected += 1
            assert families == 20
            assert len(outsiders) == len(set(outsiders)) == 2 and set(outsiders) == {
                ("outside", b"RhoFloor.Track117.extra"),
                ("private-import", b"_private.Stray117.0.RhoFloor.Track117.foreign"),
            }, ("outsider coverage", outsiders)
            for edited in corrupt:
                fake_result = subprocess.CompletedProcess(cmd, 0, edited, b"")
                assert not audit_pass(src.encode(), fake_result)
                transcripts.append((audit_mode(fake_result, path), edited))
                edited_rejected += 1
    check_modes(passed)
    assert transcripts == list(it.product(EXPECTED_MODES, corrupt))
    assert completed == list(it.product(EXPECTED_MODES, mutations))
    assert (clean, rejected, edited_rejected) == (3, 60, 15)
    print(f"Controls | {families} mutation families, {clean} clean audits, "
          f"{rejected} live rejects, {edited_rejected} transcript rejects")


def walk(root):
    # Report directory entries as well. A forbidden directory cannot disappear
    # because it is empty, hidden, unreadable or a symlink to a tree.
    assert root.is_dir() and not root.is_symlink(), root
    for item in root.iterdir():
        assert not item.is_symlink(), item
        yield item
        if item.is_dir():
            yield from walk(item)
        else:
            assert item.is_file(), item


def expected_header():
    return ("module\n" + "".join("public import RhoFloor.Frontier.Track117" + name + "\n"
                                  for name in ORDER) + "\n").encode()


def valid_header(data):
    head, marker, _ = data.partition(b"@[expose] public section\n")
    return bool(marker) and head == expected_header()


def sibling_master(rel):
    other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9][0-9]*)([A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
    if other and not other[1].startswith("117") and int(other[1]) > 105:
        return BASE / LIB / ("Track" + other[1] + ".lean")
    return None


DIRECTORIES = ("", "RhoFloor", LIB, "sketches", "sketches/frontier_tracks", TRACK,
               "sketches/blueprints", PAPER)


def check_paths():
    assert BASE.name == "rhofloor"
    for rel in DIRECTORIES:
        d = BASE / rel
        assert d.is_dir() and not d.is_symlink() and d == d.resolve(strict=True), rel
    this = Path(__file__).absolute()
    assert this == BASE / VERIFIER and this == this.resolve(strict=True) and not this.is_symlink()


def inventory():
    check_paths()
    docs = {TRACK + name for name in ("Audit.lean", "verify_track117.py", "TRACK117_BRIEF.md",
                                      "TRACK117_PROOF_DRAFT.md", "TRACK117_LEAN_STATUS.md")}
    modules = {LIB + "Track117" + s + ".lean" for s in [*ORDER, ""]}
    allowed = docs | modules
    assert len(allowed) == 44 and allowed == set(PINS) | {VERIFIER}
    assert Path(__file__).absolute() == BASE / VERIFIER
    for rel in [*allowed, *FROZEN]:
        path = BASE / rel
        assert path.is_file() and not path.is_symlink() and path == path.resolve(strict=True), rel
        assert all(not p.is_symlink() for p in path.parents if BASE in p.parents)
    manifest = [p.relative_to(BASE).as_posix() for p in walk(BASE / TRACK)]
    assert len(manifest) == len(docs) and set(manifest) == docs, manifest
    sealed = {Path(rel).name for rel in allowed}
    assert sibling_master(LIB + "Track1170.lean") is None
    prior, found = [], set()
    for item in walk(BASE / LIB):
        rel = item.relative_to(BASE).as_posix()
        if rel in modules:
            assert item.is_file() and rel not in found
            found.add(rel)
            continue
        assert item.name not in sealed and not item.name.startswith("Track117"), rel
        if item.is_dir():
            assert rel in {LIB + "Track" + n for n in ("28", "38", "43", "51")}, rel
            continue
        if master := sibling_master(rel):
            assert master.is_file(), rel
        else:
            prior.append(rel)
    assert found == modules
    assert digest("".join(r + "\n" for r in sorted(prior)).encode()) == (
        "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c")
    additions = inputs = 0
    verified = []
    for rel, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():
        data = (BASE / rel).read_bytes()
        if rel == VERIFIER:
            line = ('SELF = "' + SELF + '"').encode()
            assert data.count(line) == 1
            data = data.replace(line, b'SELF = "' + b'0'*64 + b'"')
        assert digest(data) == pin, rel
        assert len(data.splitlines()) < 1500 and data.endswith(b"\n"), rel
        assert b"file" + b"://" not in data and b"/ho" + b"me/" not in data
        if rel.endswith(".lean"):
            assert clean_lean(data), rel
        verified.append(rel)
        additions += rel in allowed
        inputs += rel in FROZEN
    assert verified == [*PINS, *FROZEN, VERIFIER]
    assert (additions, inputs) == (44, 2)
    head = (BASE / MASTER).read_bytes()
    assert valid_header(head)
    assert not valid_header(head.replace(b"Track117Codes", b"Track117Five", 1))
    assert not valid_header(head.replace(b"module\n", b"module\n-- extra\n", 1))
    print(f"Inventory | {additions} sealed additions, canonical header, {inputs} frozen inputs, CPU 2, 8 GiB, no swap")


def limits():
    os.nice(max(0, 10-os.nice(0)))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


PROBE = "37383b6d094067c7ea7bd087ee3f4d46f977e734236913a198e081a6c8415291"
RECORDS = (
    "5 bits: 32 signed and unit contractions, 15 fooling tests",
    "three-site outside masks: {(9, 6, 6, 10): 4, (6, 9, 9, 10): 4, (9, 6, 6, 3): 4, (6, 9, 9, 12): 4}",
    "theta: 240 layouts with fillings, 9690 pairs, 588 separate successes, 0 joint",
    "4-bit exact tests: {'orbits': 402, 'hard': 87, 'tables': 10920, 'forced': 3762, 'short': 278, 'logs': 1032, 'long': 16}",
    "joint laws: 7 connected differences, 21 intersections, 512 systematic signatures",
    "partial matrix: C4-free cores of minimum degree two through 4 x 4: 174",
    "positive tower: degree 16 all 81 products, exact normalized subfamilies",
    "dyadics: 16 incidence rows, 256 two-path sums",
    "switching: 50 formulas x 216 restrictions x 8 assignments, decoded {1: 7476, 2: 3357, 3: 633}",
    "adaptive trees: 32 worlds, 15 actual fibers, 14 need lists",
    "direct product: 8 adaptive trees x 512 cases, 350 transcript fibers",
    "book polynomials: 32 cases; prediction: 59049 orientations, 16 margins",
)


def frozen():
    p = process(["python3", "-W", "error", "-B", PAPER + "probe_seam25b.py"], preexec_fn=limits)
    assert p.returncode == 0 and not p.stderr, p
    for cpu in re.findall(rb"(?im)^cpu(?: time)?\s*[:=]\s*(\S+)", p.stdout):
        seconds = float(cpu)
        assert math.isfinite(seconds) and seconds > 0
    assert digest(p.stdout) == PROBE
    assert tuple(p.stdout.decode().splitlines()) == RECORDS
    print(f"Frozen probe | exact stdout SHA-256 and {len(RECORDS)} anchored records")


B = (0, 1)
VECTORS = ((1, 0), (0, 1), (0, 1), (1, 1))
CORE = (((-1, 1), (1, 0)), ((1, -1), (0, 1)))
CUTS = (1, 2, 4, 8, 16, 3, 5, 9, 17, 6, 10, 18, 12, 20, 24)
ONES, HOLES = 0x9EE1E996, 0x00060001


def bit(x, i):
    return (x >> i) & 1


def unit(a, b, c, d, e):
    # Enumerate all eleven wires directly, without precontracting a chain.
    def on(mask, x, y):
        return bit(mask, 2*x+y)
    return sum(on((1, 8)[b], i, f) * on((9, 6)[c], f, j)
               * on((6, 9)[d], k, g) * on((12, 9)[e], g, l)
               * on((5, 9)[i], p, h) * on((1, 12)[l], h, s)
               * on((6, 9)[j], q, r) * on((4, 9)[k], r, s)
               * on((2, 4)[a], p, q)
               for i, j, k, l, p, q, s, f, g, h, r in it.product(B, repeat=11))


def contractions():
    completed = []
    for w in range(32):
        a, b, c, d, e = (bit(w, i) for i in range(5))
        t = sum(VECTORS[a+2*b][i]*CORE[e][j][i]*VECTORS[c+2*d][j] for i, j in it.product(B, repeat=2))
        u = unit(a, b, c, d, e)
        assert t in (-1, 0, 1) and u in (0, 1), ("local range", w, t, u)
        assert (t, u) == (bit(ONES, w)-bit(HOLES, w), bit(ONES, w))
        assert (t == u) == (w not in (0, 17, 18))
        completed.append(w)
    assert completed == list(range(32)), "contraction sequence"
    tested = []
    ys = [w for w in range(32) if bit(ONES, w)]
    for m in CUTS:
        def blocked(i, j):
            return not bit(ONES | HOLES, (m & i) | (j & (31 ^ m)))
        assert any(all(blocked(i, j) or blocked(j, i) for i, j in it.combinations(group, 2))
                   for group in it.combinations(ys, 1 + m.bit_count()))
        tested.append(m)
    assert tested == [sum(1 << i for i in p) for k in (1, 2) for p in it.combinations(range(5), k)], "cut sequence"
    assert Q(25, 10) == Q(5, 2) > Q(17, 7)
    print(f"Promise | {len(completed)} direct 11-wire and signed contractions, {len(tested)} fooling cuts")


def codes():
    signatures, cases = set(), []
    for matrix in range(512):
        def apply(x):
            return sum(((matrix >> (3*j) & x).bit_count() % 2) << j for j in range(3))
        columns = tuple(apply(x) for x in (1, 2, 4))
        assert matrix == sum(bit(c, j) << (3*j+i) for i, c in enumerate(columns) for j in range(3))
        assert columns not in signatures, "generator sequence"
        signatures.add(columns)
        assert apply(0) == 0 and (0 ^ (1 << 6)).bit_count() == 1
        cases.append(matrix)
    assert cases == list(range(512)), "generator sequence"
    assert 16**16 < 2**6 * 15**15
    assert Q(10, 7)**2 > 2 and (Q(-4, 7)+Q(3, 7))/2 == Q(-1, 14)
    print(f"Codes | {len(cases)} distinct systematic generators, odd distance 1, cone image -1/14")


def permute(m, bits):
    return sum(bit(m, i) << j for j, i in enumerate(bits))


PERMS = [tuple(sum(bit(x, j) << k for j, k in enumerate(p)) for x in range(16))
         for p in it.permutations(range(4))]


def orbit(m):
    return {permute(m, tuple(x ^ d for x in p)) for p in PERMS for d in range(16)}


def rectangles(n, m):
    # All bipartite Cartesian products of subsets, including empty.
    return {sum(b << (m*i) for i in range(n) if bit(a, i))
            for a, b in it.product(range(1 << n), range(1 << m))}


def halfmask(m):
    return tuple(sum(bit(m, 8*x + 4*i + 2*y + j) << (2*i+j)
                     for i, j in it.product(B, repeat=2)) for x, y in it.product(B, repeat=2))


def half_index(rect):
    pure = {halfmask(a | b) for a, b in it.combinations_with_replacement(sorted(rect), 2) if not a & b}
    assert len(pure) == 6976
    index = []
    for h in sorted(pure):
        inv = defaultdict(list)
        for m in range(16):
            cells = [(m & u).bit_count() for u in h]
            if max(cells) <= 1:
                inv[sum(v << i for i, v in enumerate(cells))].append(m)
        index.append(inv)
    return pure, index


def unit_cycle(views, pure, index):
    for m in sorted(views):
        rows = tuple((m >> (4*i)) & 15 for i in range(4))
        for inv in index:
            if all(row in inv for row in rows):
                if any(k in pure for k in it.product(*(inv[row] for row in rows))):
                    return True
    return False


def orbit_partition():
    todo = set(range(65536))
    partition = {}
    while todo:
        m = min(todo)
        members = orbit(m)
        assert m in members and members <= todo
        partition[m] = sorted(members)
        todo.difference_update(members)
    assert len(partition) == 402
    return partition


def census():
    # The upper search uses disjoint rectangles. The weighted exclusions
    # for the failed unit cycles are checked by the separately pinned probe.
    rect = rectangles(4, 4)
    pure, index = half_index(rect)
    split = rect | rectangles(2, 8)
    tree = {a | b for a, b in it.combinations_with_replacement(sorted(rect), 2) if not a & b}
    partition = orbit_partition()
    done, hard, prices = [], [], {}
    for rep in sorted(partition):
        views = {permute(rep, p) for p in PERMS}
        easy = bool(views & split)
        pair = bool(views & tree)
        cycle = unit_cycle(views, pure, index)
        assert not (easy or pair) or cycle
        cost = 6 if easy else 7 if pair else 12 if cycle else 17
        for key in partition[rep]:
            assert key not in prices, "orbit sequence"
            prices[key] = cost
        if cost == 17:
            hard.append(rep)
        done.append(rep)
    assert done == sorted(partition) and len(done) == 402, "orbit sequence"
    source = (BASE / LIB / "Track117Orbits.lean").read_text()
    block = source.split("def representatives : List ℕ := [")[1].split("]")[0]
    assert hard == [int(x, 16) for x in block.split(",")] and len(hard) == 87
    completed, counts = [], Counter()
    for key in range(65536):
        v = prices[key]
        assert v in (6, 7, 12, 17)
        counts[v] += 1
        completed.append(key)
    assert completed == list(range(65536)), "table sequence"
    assert prices[0x17A9] == prices[0x6BBD] == 17
    assert counts == {6: 2602, 7: 11910, 12: 40104, 17: 10920}
    print(f"Census | {len(done)} orbits, {len(hard)} hard, {len(completed)} tables, "
          + " ".join(f"{k}={counts[k]}" for k in sorted(counts)))


def margins():
    completed = []
    for j in range(1, 17):
        gamma = Q(j, 32)
        cutoff = Q(1, 2) + gamma/2
        assert Q(1, 2)+gamma-2*gamma/16 > cutoff and 2*(cutoff-2*gamma/16) > 1
        completed.append(j)
    assert completed == list(range(1, 17)), "margin sequence"
    print(f"Prediction | {len(completed)} exact side margins")


def reseal(text):
    line = 'SELF = "' + SELF + '"'
    assert text.count(line) == 1
    zero = text.replace(line, 'SELF = "' + '0'*64 + '"')
    return text.replace(line, 'SELF = "' + digest(zero.encode()) + '"')


def disk_controls():
    # Use a complete isolated tree. Never mutate the live checkout or the paper.
    with TemporaryDirectory(prefix="track117-") as root:
        base = Path(root) / "rhofloor"
        shutil.copytree(BASE / LIB, base / LIB)
        shutil.copytree(BASE / TRACK, base / TRACK)
        (base / PAPER).mkdir(parents=True)
        for rel in FROZEN:
            shutil.copyfile(BASE / rel, base / rel)
        script = base / VERIFIER
        original = script.read_text()
        def replay(function=""):
            code = ('import runpy,sys; m=runpy.run_path(sys.argv[1]); m["inventory"]()'
                    + ('; m[sys.argv[2]]()' if function else ''))
            return process(["python3", "-W", "error", "-B", "-c", code, str(script), function])
        def clean():
            r = replay()
            assert not r.returncode and not r.stderr and r.stdout.startswith(b"Inventory |"), r
        def reject():
            r = replay()
            assert r.returncode and b"AssertionError" in r.stderr and not r.stdout, r
        clean()
        symlinks = []
        for rel in (*DIRECTORIES, VERIFIER):
            path = base / rel
            target = Path(root) / "copy"
            path.rename(target)
            path.symlink_to(target)
            reject()
            path.unlink()
            target.rename(path)
            symlinks.append(path.relative_to(base))
        assert len(symlinks) == len(set(symlinks)) == 9 and set(symlinks) == {
            Path("."), Path("RhoFloor"), Path("RhoFloor/Frontier"), Path("sketches"),
            Path("sketches/frontier_tracks"), Path(TRACK), Path("sketches/blueprints"),
            Path(PAPER), Path(TRACK) / "verify_track117.py",
        }, ("symlink coverage", symlinks)
        guarded = ("Track1170.lean", "Track1170Payload.lean", "Track117Stray.lean", "Track117.bak")
        checked = []
        for name in guarded:
            bad = base / LIB / name
            bad.write_text("def stray := 1\n")
            reject()
            bad.unlink()
            checked.append(bad.name)
        assert len(checked) == len(set(checked)) == 4 and set(checked) == {
            "Track1170.lean", "Track1170Payload.lean", "Track117Stray.lean", "Track117.bak",
        }, ("reserved-name coverage", checked)
        siblings = []
        for sibling in (109, 110, 111, 112, 113, 114, 115, 116, 211):
            master = base / LIB / f"Track{sibling}.lean"
            example = base / LIB / f"Track{sibling}Example.lean"
            master.touch()
            example.touch()
            siblings.append((master.name, example.name))
        clean()
        assert len(siblings) == len(set(siblings)) == 9 and set(siblings) == {
            (f"Track{n}.lean", f"Track{n}Example.lean") for n in (*range(109, 117), 211)
        }, ("sibling coverage", siblings)
        orphan = base / LIB / "Track212NoMaster.lean"
        orphan.touch()
        reject()
        orphan.unlink()
        (base / TRACK / "unlisted").touch()
        reject()
        (base / TRACK / "unlisted").unlink()
        script.write_text(original+"\n")
        reject()
        script.write_text(original)
        tests = [
            ("contractions", "w", "range(32)", "contraction sequence"),
            ("contractions", "m", "CUTS", "cut sequence"),
            ("codes", "matrix", "range(512)", "generator sequence"),
            ("margins", "j", "range(1, 17)", "margin sequence"),
            ("census", "rep", "sorted(partition)", "orbit sequence"),
            ("census", "key", "range(65536)", "table sequence"),
        ]
        changes = ("items[:-1]", "items[1:]+items[:1]", "items[:-1]+items[:1]")
        runs, mutated_digests = [], []
        for function, var, values, expected in tests:
            old = f"for {var} in {values}:"
            assert original.count(old) == 1
            for change in changes:
                expr = change.replace("items", f"list({values})")
                new = original.replace(old, f"for {var} in {expr}:")
                script.write_text(reseal(new))
                r = replay(function)
                assert r.returncode and r.stdout.startswith(b"Inventory |"), r
                assert expected.encode() in r.stderr, r
                runs.append((function, var, change))
                mutated_digests.append(digest(script.read_bytes()))
        assert len(runs) == len(set(mutated_digests)) == 18, "distinct loop mutations"
        # Six independent replay targets, each shortened, rotated and given a duplicate.
        assert set(runs) == {
            (function, var, change)
            for function, var in (("contractions", "w"), ("contractions", "m"), ("codes", "matrix"),
                                  ("margins", "j"), ("census", "rep"), ("census", "key"))
            for change in ("items[:-1]", "items[1:]+items[:1]", "items[:-1]+items[:1]")
        }, ("loop mutation coverage", runs)
        needle = "        assert " + "t in (-1, 0, 1)"
        assert original.count(needle) == 1
        script.write_text(reseal(original.replace(needle, "        if w == 3:\n            t = u = 2\n"+needle)))
        r = replay("contractions")
        assert r.returncode and r.stdout.startswith(b"Inventory |") and b"('local range', 3, 2, 2)" in r.stderr, r
        script.write_text(original)
        clean()
    print(f"Disk | {len(symlinks)} symlinks, {len(checked)} reserved names, siblings accepted, orphan rejected")
    print(f"Replay | {len(runs)} refreshed loop mutations rejected, t=u=2 rejected at input 3")


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Enable assertions, fatal warnings and disabled bytecode")
    assert warnings.filters[0][:3] == ("error", None, Warning)
    assert sys.argv[1:] in ([], ["--audit-controls"])
    assert os.sched_getaffinity(0) == {2} and os.environ.get("LEAN_NUM_THREADS") == "1"
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::/")[1]
    assert int((group / "memory.max").read_text()) == 8 << 30
    assert int((group / "memory.swap.max").read_text()) == 0
    inventory()
    check_modes([tuple(cmd) for cmd in MODES])
    if sys.argv[1:]:
        disk_controls()
        audit_controls()
        return
    frozen()
    contractions()
    codes()
    census()
    margins()
    strict()
    print("PASS Track 117")


if __name__ == "__main__":
    main()
