"""Closed byte inventory, independent finite checks and live Lean audit controls."""
import itertools as it
import math
import os
import re
import resource
import shutil
import subprocess
import sys
import warnings
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).absolute().parents[3]
TRACK = "sketches/frontier_tracks/track120_seam26b_ratio_3_real_rat_unit_gaps_and_poly_ambig/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/"
ORDER = "Arms Test0 Test1 Chains Tables Cuts Forks Prices Field Cycle Weights Boundary Prefix Advice Counting Oracle Projection".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "632c7d93b897075c91ef6cd90a3f6888b1b5c1325629a0e92f1a977082e279d0",
    PAPER + "probe_seam26b.py": "57b38a9c986e90b08c2156b887420ce681024a1b734fa9746090468054b45ca8",
}
PINS = {
    LIB + "Track120.lean": "db48c91c87f730d215f0c3a4dadc01e12b57649881c3fe5ca2c58281a6dc247c",
    LIB + "Track120Advice.lean": "777a125afe947c6d457c4723f21707e1d5f0bf1f10dd5dd56471708c12395852",
    LIB + "Track120Arms.lean": "808bfd233b72faec0fd4237cdf5a856e62198b9d1e12304476af77b0af1928cb",
    LIB + "Track120Boundary.lean": "b7716093e27b13f5948d962727534d61c0613d13dcb98a4a6899029b7ac2dc3f",
    LIB + "Track120Chains.lean": "3c260f4108450dd0d06a806b4b6b06b15be4bfb0bb48a6fbc3727726c6c670fe",
    LIB + "Track120Counting.lean": "ec88dfd4b055866f658ece5d22054a97c30424bb7cc26ccc688f349b3ed86162",
    LIB + "Track120Cuts.lean": "d2ab064df1576c94ca11e3cd7b66f378958b8708939f166daad4932fc46742ac",
    LIB + "Track120Cycle.lean": "12fc6f0e1d06cdfc154df843d496957926baa9304da1769316f150d213c89dca",
    LIB + "Track120Field.lean": "433c92ace5bf2600a17bcec799664a2aac3ded2d29c909b4fcf1efed765ad670",
    LIB + "Track120Forks.lean": "f8111215f9468e52fe356feaa432928267ff0b0b9470b27682b0659f762a65dc",
    LIB + "Track120Oracle.lean": "75b152ac1319eababa970ddac37819e9c323f183c0a7d7865cf3e1705e4f7aeb",
    LIB + "Track120Prefix.lean": "c00bd7f725f846339291509c12d0b10e54642c5dce0d56554ea801b690b3c946",
    LIB + "Track120Prices.lean": "3827d364c2470f1254c82bbfdd9a5448301f57b75e3e391668ff3fdd86b6b9f8",
    LIB + "Track120Projection.lean": "b9ae5cc4cb6f33097c56e5746a8d1e55796f3f1290819c80524ea494900b1598",
    LIB + "Track120Tables.lean": "c1738e1ab66668a3ee931c9910d94fe4bd88f05f48159822c12c88f2e96b8a13",
    LIB + "Track120Test0.lean": "ff47fca83c011b45b7d753992435f3e44736ed1ba55435242f56b40fe7c0c131",
    LIB + "Track120Test1.lean": "8d010fb3f4e3092a8b7918831326ca25831abf73feeb495cc2ab0efd5fe613cb",
    LIB + "Track120Weights.lean": "d2ae6b587089b9b63c6b6c7f84fdaa074a15262b162817c4a26875272524b77e",
    TRACK + "Audit.lean": "26a1253376ce387b794c4ab0bf4e9c5abeab48643b364cc5b1f4870da45bbfd4",
    TRACK + "TRACK120_BRIEF.md": "dc77c67a00e3debe6f87f2077367c8d709978ab0b2443ee2c77f9facc5c6d653",
    TRACK + "TRACK120_LEAN_STATUS.md": "cc9d069ea6358724785db77901db6b9442b0c840020032208e1fffc4453b9960",
    TRACK + "TRACK120_PROOF_DRAFT.md": "8e423f790952dd2435b8eae478640ddb3227ea0bb3c26f18905e02aa287059cd",
}
SELF = "1c0d5d91e51c58dd874c7cecc1d3e04f292a77a503976c4a90ca329eb21ddcc0"
VERIFIER = TRACK + "verify_track120.py"
MASTER = LIB + "Track120.lean"
AUDIT = TRACK + "Audit.lean"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
TRANSCRIPT = b"""PASS 18 modules, 586 declarations (333 private)
PASS 111 ordered signatures, kernel types, body hashes and direct proofs
Closure 27951 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 27902 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""


def digest(data):
    return sha256(data).hexdigest()


def clean_lean(data):
    source = data.decode().lower()
    checked = [word for word in FORBIDDEN if word not in source]
    return len(checked) == 10 and tuple(checked) == FORBIDDEN and b"#exit" not in data


def sealed_source(data):
    return digest(data) == PINS[AUDIT] and clean_lean(data)


def audit_pass(data, proc):
    return (sealed_source(data) and proc.returncode == 0 and proc.stdout == TRANSCRIPT
            and proc.stderr == b"")


def process(cmd, **kwargs):
    return subprocess.run(cmd, cwd=BASE, capture_output=True, timeout=900, **kwargs)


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
    build = process(["lake", "build", "RhoFloor.Frontier.Track120"])
    assert build.args == ["lake", "build", "RhoFloor.Frontier.Track120"]
    assert build.returncode == 0 and b"warning:" not in build.stdout + build.stderr, build
    checked = []
    for stem in [*ORDER, ""]:
        p = process([*LEAN, LIB + "Track120" + stem + ".lean"])
        assert p.returncode == 0 and not p.stderr and not p.stdout, p
        assert audit_mode(p, LIB + "Track120" + stem + ".lean") == EXPECTED_MODES[0]
        checked.append(stem)
    assert checked == "Arms Test0 Test1 Chains Tables Cuts Forks Prices Field Cycle Weights Boundary Prefix Advice Counting Oracle Projection".split() + [""] and len(checked) == 18
    audits = []
    for cmd in MODES:
        result = process([*cmd, AUDIT])
        assert audit_pass((BASE / AUDIT).read_bytes(), result), result
        audits.append(audit_mode(result, AUDIT))
    check_modes(audits)
    print(f"Lean | targeted build, {len(checked)} strict modules, {len(audits)} sealed audits")
    print(result.stdout.decode(), end="")


# Independent pins for the bytes Lean must see, in execution order.
AUDIT_PAYLOADS = {
    "pre-guard": "f3e4b0e959a6c80eabf6d596dadf00b4ae1c4669e9278cc5f7d122f106c38826",
    "pre-guard-main": "2a299f575e60318960bf7c1b62b34a81856e7a6eb48870e934f138f37a4478b4",
    "before-main": "60235c4b767b46d2d2ed4cd92d12b040fc55445f43c7f51c2467ec64356b341d",
    "before-guard": "df3de27c10bca36e378b93ad9bcfd20bde6a4502f70a09ab7dcce6279063485b",
    "interposed": "0789d9e87d44c3901ffae241e3aecddba6d9cc4ab706b93656db7087fe772f1b",
    "extra": "8a755a015414084cbb05582324a509bccf8ae69b75694a9ab078841a463162be",
    "tail": "47729ccb65f42dee4f1b5109077d7e1b7dddfe7a98abd4703d3f3745a26d2585",
    "tail-command": "db74c679791f84324fd75d57db7424a3fd0e7f29269329764f50570ec556e3e3",
    "tail-assumption": "fbc73738546716f6b31de50a6590ce1164c77f91c442c9462f41e3a56b50d8e5",
    "outside": "c956f5c6048f560a520456742b1f410493655857a5c6f6f70d1d3bb0d555ebf0",
    "public-import": "e5d447fbc5145b234974e2d07742753c2492d33eaaec5490f6f4498fd52bf0f5",
    "private-import": "50832db1332d6b0288655733a77a0c45ddb7869c50796dfd98d638424b51f206",
    "missing": "f78d551e676ada98d4ea8fb5a5e8b60706b155035f018b44c30dbff36d4a45db",
    "signature": "cf730e9342739ec8c88a9b9c71a077cb1ed19ab7ff54b56aea5144b213fa68e5",
    "type": "7c8bdb5cb0a9fb89469a09742b9e3e2cfa367d4a62c771e6bd1ee10ece9f53b2",
    "proof": "7dffe2e101864ac5ece3233d835f484d82c6bcba072a4851a608e53e98ab8d49",
    "master": "d5bf19424ca27d5a383bbe8b0f6f58b540484ae8fd73a27836b51a992eba5042",
    "inventory": "439aba5c4445d34cafebf8f93e2384262068063684af0c42081915b41ef44ea8",
    "seal": "bad33a572b813ec9c14e1c7f686f17a801b576871e6c2737466cac8e8aea6548",
    "local-assumption": "3d26d5497b03802d7be06902bd1396c806bf57877199a24546deb61eca0e1b2d",
    "local-opaque": "d7a81cc089d83410a3eea57e6c8fe2536f09b3569cc51c4f2269f5f87c86e774",
}


def check_payload(path, key):
    raw = path.read_bytes()
    assert digest(raw) == AUDIT_PAYLOADS[key], ("audit payload", key)
    return raw


def audit_controls():
    src = (BASE / AUDIT).read_text()
    row = next(s for s in src.splitlines(True) if s.startswith("  (`RhoFloor.Track120.encode_sites,"))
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
        "outside": (src.replace(main, "def RhoFloor.Track120.extra := 0\n" + main), "Outside inventory"),
        "public-import": ("import Public120\n" + src, "Outside inventory"),
        "private-import": ("import Stray120\n" + src, "Outside inventory"),
        "missing": (src.replace(row, ""), "Signature inventory"),
        "signature": (src.replace(row, row.replace("778570550397201452", "13")), "Signature mismatch"),
        "type": (src.replace(row, row.replace("8230059845465798647", "7")), "Kernel type or proof"),
        "proof": (src.replace(row, row.replace("1894874022", "23")), "Kernel type or proof"),
        "master": (src.replace("2827511402", "5"), "Master changed"),
        "inventory": (src.replace("3362406123436844486", "5"), "Module inventory"),
        "seal": (src.replace(main, "-- insert\n" + main), "Audit preamble changed"),
    }
    with TemporaryDirectory(prefix="controls120-") as temp:
        directory = Path(temp)
        path = directory / "Audit.lean"
        compiled = []
        for module, modifier in (("Public120", ""), ("Stray120", "private ")):
            stranger = directory / (module + ".lean")
            stranger.write_text("namespace RhoFloor.Track120\n" + modifier +
                                "def foreign := 7\nend RhoFloor.Track120\n")
            p = process([*LEAN, "--root=" + temp, "-o", str(stranger.with_suffix(".olean")), str(stranger)])
            assert p.returncode == 0 and not p.stdout and not p.stderr, p
            assert stranger.with_suffix(".olean").is_file()
            compiled.append((stranger.stem, modifier))
        assert compiled == [("Public120", ""), ("Stray120", "private ")]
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
        assert len(AUDIT_PAYLOADS) == len(set(AUDIT_PAYLOADS.values())) == 21
        assert [(key, digest(text.encode())) for key, (text, _) in mutations.items()] == list(AUDIT_PAYLOADS.items())
        # These tails have the same Lean diagnostic. The disk check must distinguish them.
        path.write_bytes(mutations["tail"][0].encode())
        try:
            check_payload(path, "tail-assumption")
        except AssertionError as exc:
            assert exc.args == (("audit payload", "tail-assumption"),)
        else:
            raise AssertionError("accepted duplicate tail")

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
                raw = check_payload(path, key)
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
            assert families == 21
            assert outsiders == [
                ("outside", b"RhoFloor.Track120.extra"),
                ("public-import", b"RhoFloor.Track120.foreign"),
                ("private-import", b"_private.Stray120.0.RhoFloor.Track120.foreign"),
            ], ("outsider coverage", outsiders)
            for edited in corrupt:
                fake_result = subprocess.CompletedProcess(cmd, 0, edited, b"")
                assert not audit_pass(src.encode(), fake_result)
                transcripts.append((audit_mode(fake_result, path), edited))
                edited_rejected += 1
    check_modes(passed)
    assert len(set(corrupt)) == 5
    assert transcripts == list(it.product(EXPECTED_MODES, corrupt))
    assert completed == list(it.product(EXPECTED_MODES, AUDIT_PAYLOADS))
    assert (clean, rejected, edited_rejected) == (3, 63, 15)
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
    return ("module\n" + "".join("public import RhoFloor.Frontier.Track120" + name + "\n"
                                  for name in ORDER) + "\n").encode()


def valid_header(data):
    head, marker, _ = data.partition(b"@[expose] public section\n")
    return bool(marker) and head == expected_header()


def sibling_master(rel):
    other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9][0-9]*)([A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
    if other and not other[1].startswith("120") and int(other[1]) > 105:
        return BASE / LIB / ("Track" + other[1] + ".lean")
    return None


DIRECTORIES = ("", "RhoFloor", LIB, "sketches", "sketches/frontier_tracks", TRACK,
               "sketches/blueprints", PAPER)


def check_ancestors(path):
    checked = []
    for parent in path.parents:
        assert not parent.is_symlink(), parent
        checked.append(parent)
    assert checked and checked == list(path.parents), "ancestor sequence"


def check_paths():
    assert BASE.name == "rhofloor"
    check_ancestors(Path(__file__).absolute())
    directories = []
    for rel in DIRECTORIES:
        d = BASE / rel
        assert d.is_dir() and not d.is_symlink() and d == d.resolve(strict=True), rel
        directories.append(d.relative_to(BASE))
    assert directories == [Path("."), Path("RhoFloor"), Path("RhoFloor/Frontier"), Path("sketches"),
                           Path("sketches/frontier_tracks"), Path(TRACK), Path("sketches/blueprints"), Path(PAPER)]
    this = Path(__file__).absolute()
    assert this == BASE / VERIFIER and this == this.resolve(strict=True) and not this.is_symlink()


def inventory():
    check_paths()
    docs = {TRACK + name for name in ("Audit.lean", "verify_track120.py", "TRACK120_BRIEF.md",
                                      "TRACK120_PROOF_DRAFT.md", "TRACK120_LEAN_STATUS.md")}
    modules = {LIB + "Track120" + s + ".lean" for s in [*ORDER, ""]}
    allowed = docs | modules
    assert len(allowed) == 23 and allowed == set(PINS) | {VERIFIER}
    assert Path(__file__).absolute() == BASE / VERIFIER
    paths = []
    for rel in [*allowed, *FROZEN]:
        path = BASE / rel
        assert path.is_file() and not path.is_symlink() and path == path.resolve(strict=True), rel
        check_ancestors(path)
        paths.append(path.relative_to(BASE).as_posix())
    assert len(paths) == 25 and set(paths) == allowed | set(FROZEN)
    manifest = [p.relative_to(BASE).as_posix() for p in walk(BASE / TRACK)]
    assert len(manifest) == len(docs) and set(manifest) == docs, manifest
    sealed = {Path(rel).name for rel in allowed}
    assert sibling_master(LIB + "Track1200.lean") is None
    prior, found = [], set()
    for item in walk(BASE / LIB):
        rel = item.relative_to(BASE).as_posix()
        if rel in modules:
            assert item.is_file() and rel not in found
            found.add(rel)
            continue
        assert item.name not in sealed and not item.name.startswith("Track120"), rel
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
    assert (additions, inputs) == (23, 2)
    head = (BASE / MASTER).read_bytes()
    assert ORDER == "Arms Test0 Test1 Chains Tables Cuts Forks Prices Field Cycle Weights Boundary Prefix Advice Counting Oracle Projection".split()
    assert valid_header(head)
    assert not valid_header(head.replace(b"Track120Arms", b"Track120Tables", 1))
    assert not valid_header(head.replace(b"module\n", b"module\n-- extra\n", 1))
    print(f"Inventory | {additions} sealed additions, canonical header, {inputs} frozen inputs, CPU 2, 8 GiB, no swap")


def limits():
    os.nice(max(0, 10-os.nice(0)))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


PROBE = "cd878b7078d844167c96a476454c3b2a4ae2c6d89e3c2ee0b6c062cea1704386"
RECORDS = (
    'Signed tree, all 32 cells, 15 cuts and no triple.',
    'Volume 30, exact unit upper.',
    'Dyadic volume 25, every entry including both holes.',
    'Asymmetric promise, 10 signed and 30 unit, both exclusive values at every site.',
    'Rational tree 7 vs unit 12, no unit tree completion.',
    "Real 12 vs rational 17 {'unit-in-many': 408, 'golden': 8}",
    'Counting, power accounting and leg extension controls.',
    'Unique prefixes 11973',
    'switching: 50 formulas x 216 restrictions x 8 assignments, decoded {1: 7191, 2: 2976, 3: 570}',
    'Two successive projections 144 and recursive code worlds 128',
    'Batch tests 15360 correct cases 2292 protected 2114',
    "Pair and theta {'pure': 17, 'theta unit-in-many': 168, 'unit-in-many': 372, 'maybe': 6, 'theta short': 24, 'opposite': 4}",
    "Three-arm stars {'shared': 2, 'cycle': 40, 'multiple': 136}",
    "Asymmetric triples, trials, residuals 80 40 282 {'before': 1838, 'after': 346, 'theta': 40}",
    'Asymmetric stars 1024850 cases, 23148 outside tables, 2 forks, both excluded.',
    'All Seam 26B checks passed.',
)


def check_cpu(data):
    tokens = re.findall(rb"(?im)^\s*cpu(?: time)?\s*[:=]\s*(\S+)", data)
    seen = []
    for token in tokens:
        cpu = float(token)
        assert 0 < cpu < math.inf
        seen.append(token)
    assert seen == tokens
    return seen


def frozen():
    p = process(["python3", "-W", "error", "-B", PAPER + "probe_seam26b.py"], preexec_fn=limits)
    assert p.returncode == 0 and not p.stderr, p
    check_cpu(p.stdout)
    assert p.args == ["python3", "-W", "error", "-B", PAPER + "probe_seam26b.py"]
    assert digest(p.stdout) == PROBE
    assert tuple(p.stdout.decode().splitlines()) == RECORDS
    print(f"Frozen probe | exact stdout SHA-256 and {len(RECORDS)} anchored records")


# A middle bit selects one of two rectangles. Catalog membership is a
# realizability check and precedes every table lookup.
RECTS = ((4353, 32904), (1024, 36873), (512, 36873), (9, 24576), (1542, 2448),
         (16, 24582), (1, 1632), (2457, 8194), (2816, 24672), (2560, 53261), (6, 40960))


def bit(x, i):
    return x >> i & 1


def catalog():
    entries, done = {}, []
    for key in range(256):
        x, y = divmod(key, 16)
        mask = sum(y << (4*j) for j in (0, 1, 2, 3) if bit(x, j))
        cells = []
        for j in range(16):
            assert bit(mask, j) == bit(x, j//4)*bit(y, j%4)
            cells.append(j)
        assert cells == list(range(4*4)), "catalog cells"
        entries[mask] = x, y
        done.append(16*x+y)
    assert done == [16*x+y for x in range(16) for y in range(16)], "catalog sequence"
    assert len(entries) == 226 and 2576 not in entries
    return entries


def require_rectangle(mask, entries):
    assert mask in entries, ("non-rectangle", mask)
    return entries[mask]


def check_rectangles():
    entries = catalog()
    seen = []
    for pair in RECTS:
        masks = []
        for mask in pair:
            x, y = require_rectangle(mask, entries)
            assert x and y
            masks.append(mask)
        assert tuple(masks) == pair, "mask sequence"
        seen.append(tuple(masks))
    assert seen == [(4353, 32904), (1024, 36873), (512, 36873), (9, 24576), (1542, 2448),
                    (16, 24582), (1, 1632), (2457, 8194), (2816, 24672), (2560, 53261),
                    (6, 40960)], "rectangle sequence"
    try:
        require_rectangle(2576, entries)
    except AssertionError as exc:
        assert exc.args == (("non-rectangle", 2576),)
    else:
        raise AssertionError("accepted non-rectangle")
    return entries


def arm(index, x, y, i, j):
    left, right = RECTS[index]
    k = 8*x+4*i+2*y+j
    return bit(left, k)+bit(right, k)


def theta(sym, cell):
    e, x, y, z, w = (bit(cell, j) for j in ((0, 1, 2, 3, 4) if sym else (0, 1, 4, 2, 3)))
    a, b, d = ((5, 6), (2, 4), (6, 9)) if sym else ((4, 6), (3, 9), (8, 1))
    seen, count = [], 0
    for wire in range(64):
        i, l, m, t, u, v = (bit(wire, j) for j in range(6))
        term = (arm(3*sym, x, y, i, l) * arm(3*sym+1, z, w, m, t) *
                bit(a[u], 2*i+m)*bit(b[v], 2*l+t)*bit(d[e], 2*u+v))
        assert term in (0, 1)
        count += term
        seen.append(i+2*l+4*m+8*t+16*u+32*v)
    assert seen == list(range(1 << 6)), "theta wires"
    return (sym, 0, cell), count


def graft(sym, cell, first, core):
    x, y, a, b, c = (bit(cell, j) for j in ((1, 2, 0, 3, 4) if first and not sym else range(5)))
    total, seen = 0, []
    for end in range(4):
        i, j = divmod(end, 2)
        idx = 16*i+8*j+4*a+2*b+c
        term = arm(2+sym, x, y, i, j)*core[idx]
        assert term in (0, 1)
        total += term
        seen.append((i, j, idx))
    assert seen == [(i, j, 16*i+8*j+4*a+2*b+c) for i, j in it.product((0, 1), repeat=2)], "graft ends"
    return (sym, 1 if first else 2, cell), total


def dyadic(w):
    x, y, z, d, e = (bit(w, i) for i in (2, 1, 0, 4, 3))
    total, done = 0, []
    for wire in range(512):
        a, b, c, i, j, k, u, v, t = (bit(wire, p) for p in range(9))
        twice = 1 if 8*i+4*a+x in (1, 4, 8) else 2
        weight = twice*(1+int(k == c == z == 0))
        star = (bit(41, 4*i+2*j+k)*bit((6, 1)[i], 2*a+x)*bit((6, 1)[j], 2*b+y)*
                bit((13, 11)[k], 2*c+z))
        outside = arm(5, b, e, u, v)*arm(6, a, d, u, t)*bit((1, 6)[c], 2*v+t)
        assert 0 <= star*outside <= 4 and weight in (1, 2, 4)
        total += weight*star*outside
        done.append(a+2*b+4*c+8*i+16*j+32*k+64*u+128*v+256*t)
    assert done == list(range(1 << 9)), "dyadic wires"
    return w, Q(total, 2)


def four(w, entries):
    x, y, z, t = (bit(w, p) for p in (1, 0, 3, 2))
    a = b = unit = 0
    done = []
    for path in range(16):
        i, j, u, v = (bit(path, p) for p in range(4))
        left = entries[RECTS[7][u]]
        right = entries[RECTS[8][v]]
        terms = (4*x+2*i+u, 8+4*y+2*j+u, 16+4*z+2*i+v, 24+4*t+2*j+v)
        if (bit(left[0], 2*x+i)*bit(left[1], 2*y+j)*bit(right[0], 2*z+i)*bit(right[1], 2*t+j)):
            power = sum(2 if k == 23 else int(k in (1, 24, 26)) for k in terms)
            assert power in range(5)
            c, d = ((1, 0), (0, 1), (1, -1), (-1, 2), (2, -3))[power]
            a += c
            b += d
        count = arm(2, y, x, i, j)*arm(9, t, z, u, v)*arm(10, i, j, u, v)
        assert count in (0, 1)
        unit += count
        done.append(i+2*j+4*u+8*v)
    assert done == list(range(1 << 4)), "cycle wires"
    assert (a, b) == ((0, 1) if w == 11 else (bit(0xB716, w), 0))
    assert unit in (0, 1) and unit == bit(0xB716, w)
    return w


def contractions():
    entries = check_rectangles()
    seen = []
    for w in range(16):
        got = four(w, entries)
        assert got == w
        seen.append(got)
    assert seen == list(range(1 << 4)), "four cells"
    grids = []
    for sym in (0, 1):
        goal = (0x1EE7788E, 0x177E7EE8)[sym]
        core = []
        stages = []
        for step in range(3):
            assert step == len(stages), "stage order"
            mask = ((0x1500C85C, 0xDE1DDEE2), (0x3D006BC2, 0x7E177EE8), (goal, goal))[step][sym]
            row, done = [], []
            for cell in range(32):
                actual, u = theta(sym, cell) if step == 0 else graft(sym, cell, step == 1, core)
                assert u in (0, 1), ("unit range", sym, step, cell, u)
                assert u == bit(mask, cell)
                assert actual == (sym, step, cell), "cell identity"
                done.append(actual[2])
                row.append(u)
            assert done == list(range(1 << 5)), "five cells"
            core = row
            stages.append((step, mask))
        expected = ((0x1500C85C, 0x3D006BC2, 0x1EE7788E), (0xDE1DDEE2, 0x7E177EE8, 0x177E7EE8))
        assert stages == list(enumerate(expected[sym])), "stages"
        grids.append((sym, goal))
    assert grids == [(0, 0x1EE7788E), (1, 0x177E7EE8)], "grids"
    signed = []
    for n in range(32):
        x, y = divmod(n % 16, 4)
        a, b = ((1, 0), (0, 1), (0, 1), (1, -1))[x]
        c, d = ((1, 0), (0, 1), (0, 1), (-1, 1))[y]
        t = a*(c+d)+b*d if n >= 16 else a*d-b*c
        got, r = dyadic(n)
        assert got == n
        assert t in (-1, 0, 1) and r in (0, 1), ("local range", n, t, r)
        assert t == bit(0x1EE7788E, n)-int(n in (4, 8, 31))
        assert r == bit(0x177E7EE8, n) == int(n.bit_count() in (2, 3))
        signed.append(got)
    assert signed == list(range(1 << 5)), "signed cells"
    print("Tables | 22 rectangle masks, 2576 rejected, 16 field and unit cells, 32 signed, dyadic and both unit cells")


def prefix_case(weights, noise, eps_denom):
    # Scale every comparison by the common denominator. Each nonempty
    # bitmask is a sorted sublist. Clearing the last set bit gives its parent.
    k = len(weights)
    q = [a*(eps_denom//8)+e for a, e in zip(weights, noise, strict=True)]
    order = sorted(range(k), key=lambda i: (-q[i], i))
    vals = [q[i] for i in order]
    positions = []
    for i in range(k):
        assert vals[i] > 0 and vals[i] >= eps_denom >> (8*k+1)
        positions.append(i)
    assert positions == list(range(len(weights))), "prefix positions"
    adjacent = []
    for i, j in zip(order, order[1:]):
        assert (-q[i], i) < (-q[j], j)
        adjacent.append((i, j))
    assert adjacent == list(it.pairwise(order)) and len(adjacent) == k-1, "prefix neighbors"

    # Decode the actual sorted values back to input coordinates. The shift
    # makes errors -1, 0, 1 the three remainders 0, 1, 2.
    scale = eps_denom // 8
    ranked = tuple(zip(order, vals, strict=True))
    decoded = [divmod(value+1, scale) for _, value in sorted(ranked)]
    actual = tuple(part for part, _ in decoded)
    used = tuple(rem-1 for _, rem in decoded)
    assert (actual, used) == (weights, noise), "consumed prefix values"
    totals, passed, stops, done = [0], [False], [], []
    for subset in range(1, 1 << k):
        assert subset == len(totals), "sublist order"
        last = subset.bit_length()-1
        parent = subset ^ (1 << last)
        total = totals[parent]+vals[last]
        ok = 2*(eps_denom-total) <= vals[last]
        if ok and not passed[parent]:
            assert subset == (1 << (last+1))-1
            stops.append(subset)
        totals.append(total)
        passed.append(ok or passed[parent])
        assert 0 < total <= eps_denom+k
        done.append(parent+(1 << last))
    assert done == list(range(1, 2**k)), "sublist sequence"
    assert len(stops) == 1
    return len(done), (actual, used, ranked, stops[0].bit_length())


def expected_prefix(weights, noise, denom):
    # Independent stable ranking and linear scan of just the full prefixes.
    scaled = [w * (denom // 8) + e for w, e in zip(weights, noise, strict=True)]
    ranked = tuple(sorted(enumerate(scaled), key=lambda pair: pair[1], reverse=True))
    remaining = denom
    for length, (_, value) in enumerate(ranked, 1):
        remaining -= value
        if remaining * 2 <= value:
            return weights, noise, ranked, length
    raise AssertionError("missing first passage")


def prefixes():
    counts, parts, sublists = [], [], 0
    for k in range(1, 9):
        cases, comp = 0, []
        for cuts in it.combinations(range(1, 8), k-1):
            ends = (0,)+cuts+(8,)
            weights = tuple(b-a for a, b in zip(ends, ends[1:]))
            assert len(weights) == k and sum(weights) == 8 and min(weights) >= 1
            # A proper prefix has at least 1/8 left, and last weight < 1.
            assert k == 1 or max(weights) < 8
            seeds, cases_used = [], []
            denom = 1 << (8*k+13)
            for seed in range(3**k):
                noise = tuple(seed//3**j % 3 - 1 for j in range(k))
                examined, case = prefix_case(weights, noise, denom)
                actual, used, _, _ = case
                cases_used.append(case)
                assert examined == 2**k-1
                sublists += examined
                seeds.append(sum((e+1)*3**j for j, e in enumerate(used)))
            assert seeds == list(range(pow(3, k))), "noise sequence"
            # Product varies the last coordinate fastest, seed varies the first.
            expected = tuple(expected_prefix(weights, rev[::-1], denom)
                             for rev in it.product((-1, 0, 1), repeat=k))
            assert tuple(cases_used) == expected, ("prefix identities", weights)
            cases += len(seeds)
            comp.append(tuple(it.accumulate(actual))[:-1])
        assert comp == list(it.combinations((1, 2, 3, 4, 5, 6, 7), k-1)), "composition sequence"
        counts.append(cases)
        parts.append(k)
    assert parts == [1, 2, 3, 4, 5, 6, 7, 8], "part sequence"
    assert counts == [3, 63, 567, 2835, 8505, 15309, 15309, 6561] and sum(counts) == 49152
    assert sublists == 4892106
    print("Prefixes | 128 ordered compositions of 8, 1 through 8 parts, 49152 error vectors, 4892106 sublists")


def projected(seed):
    # All assignments of three live flags and three addresses from two choices.
    flags, address = divmod(seed, 8)
    assert 0 <= flags < 8
    seen = []
    for assignment in range(8):
        decoded, rows = 0, []
        for row in range(3):
            live = bit(flags, row)
            coin = bit(assignment, row)
            index = bit(address, row)
            fixed = (1 << index) if not live or coin else 0
            assert bit(fixed, index) == (coin if live else 1) and not bit(fixed, 1-index)
            decoded |= bit(fixed, index) << row
            rows.append((row, live, coin, index))
        assert rows == [(i, bit(flags, i), bit(assignment, i), bit(address, i)) for i in (0, 1, 2)], "row sequence"
        assert decoded == (assignment & flags) | (7 ^ flags)
        seen.append(assignment)
    assert seen == list(range(2**3)), "assignment sequence"
    return 8*flags+address


def projections():
    seen = []
    for seed in range(64):
        actual = projected(seed)
        assert actual == seed, "projection identity"
        seen.append(actual)
    assert seen == list(range(8*8)), "projection sequence"
    sizes = []
    for m in range(1, 9):
        probes = []
        for a in range(m+1):
            worlds = [(coin, i) for coin, i in it.product((0, 1), range(m)) if not coin or i >= a]
            addresses, zeros = [], 0
            for coin, index in worlds:
                zeros += coin == 0
                addresses.append((coin, index))
            expected = [(0, j) for j in range(m)] + [(1, j) for j in range(a, m)]
            assert addresses == expected and len(addresses) == 2*m-a, "posterior addresses"
            p = Q(zeros, len(addresses))
            assert p == 1/(2-Q(a, m)) and (2*a > m or p <= Q(2, 3))
            probes.append(2*m-len(worlds))
        assert probes == list(range(0, m+1)), "probe sequence"
        sizes.append(m)
    assert sizes == [1, 2, 3, 4, 5, 6, 7, 8], "row sizes"
    print("Projections | 64 flag/address seeds, 512 assignments, 44 exact posteriors")


def reseal(text):
    line = 'SELF = "' + SELF + '"'
    assert text.count(line) == 1
    zero = text.replace(line, 'SELF = "' + '0'*64 + '"')
    return text.replace(line, 'SELF = "' + digest(zero.encode()) + '"')


def disk_suite(extra=None):
    # Use a complete isolated tree. Never mutate the live checkout or the paper.
    with TemporaryDirectory(prefix="track120-") as root:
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
        assert symlinks == [
            Path("."), Path("RhoFloor"), Path("RhoFloor/Frontier"), Path("sketches"),
            Path("sketches/frontier_tracks"), Path(TRACK), Path("sketches/blueprints"),
            Path(PAPER), Path(TRACK) / "verify_track120.py",
        ], ("symlink coverage", symlinks)
        guarded = ("Track1200.lean", "Track1200Payload.lean", "Track120Stray.lean", "Track120.bak")
        checked = []
        for name in guarded:
            bad = base / LIB / name
            bad.write_text("def stray := 1\n")
            reject()
            bad.unlink()
            checked.append(bad.name)
        assert checked == [
            "Track1200.lean", "Track1200Payload.lean", "Track120Stray.lean", "Track120.bak",
        ], ("reserved-name coverage", checked)
        siblings = []
        for sibling in (109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 211):
            master = base / LIB / f"Track{sibling}.lean"
            example = base / LIB / f"Track{sibling}Example.lean"
            master.touch()
            example.touch()
            assert master.is_file() and example.is_file()
            clean()
            siblings.append((master.name, example.name))
        assert siblings == [
            (f"Track{n}.lean", f"Track{n}Example.lean") for n in (*range(109, 120), 211)
        ], ("sibling coverage", siblings)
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
        tests = (
            ("contractions", "key", "range(256)"),
            ("contractions", "pair", "RECTS"),
            ("contractions", "mask", "pair"),
            ("contractions", "wire", "range(64)"),
            ("contractions", "end", "range(4)"),
            ("contractions", "wire", "range(512)"),
            ("contractions", "path", "range(16)"),
            ("contractions", "w", "range(16)"),
            ("contractions", "sym", "(0, 1)"),
            ("contractions", "step", "range(3)"),
            ("contractions", "cell", "range(32)"),
            ("contractions", "n", "range(32)"),
            ("prefixes", "subset", "range(1, 1 << k)"),
            ("prefixes", "k", "range(1, 9)"),
            ("prefixes", "cuts", "it.combinations(range(1, 8), k-1)"),
            ("prefixes", "seed", "range(3**k)"),
            ("projections", "assignment", "range(8)"),
            ("projections", "row", "range(3)"),
            ("projections", "seed", "range(64)"),
            ("projections", "m", "range(1, 9)"),
            ("projections", "a", "range(m+1)"),
        )
        changes = ("[]", "items[1:]+items[:1]", "items[:-1]+items[:1]")
        runs, mutated_digests = [], []

        def edited(function, old, new):
            assert original.count(old) == 1, old
            text = original.replace(old, new)
            assert text != original
            script.write_text(reseal(text))
            r = replay(function)
            assert r.returncode and r.stdout.startswith(b"Inventory |"), r
            assert b"AssertionError" in r.stderr, r
            return r.stderr

        for function, var, values in tests:
            old = f"for {var} in {values}:"
            for change in changes:
                expr = change.replace("items", f"list({values})")
                edited(function, old, f"for {var} in {expr}:")
                mutated_digests.append(digest(script.read_bytes()))
                runs.append((function, var, values, change))
        assert len(runs) == len(set(mutated_digests)) == 63, "distinct loop mutations"
        expected = {
            "contractions": (("key", "range(256)"), ("pair", "RECTS"), ("mask", "pair"),
                             ("wire", "range(64)"), ("end", "range(4)"), ("wire", "range(512)"),
                             ("path", "range(16)"), ("w", "range(16)"), ("sym", "(0, 1)"),
                             ("step", "range(3)"), ("cell", "range(32)"), ("n", "range(32)")),
            "prefixes": (("subset", "range(1, 1 << k)"), ("k", "range(1, 9)"),
                         ("cuts", "it.combinations(range(1, 8), k-1)"), ("seed", "range(3**k)")),
            "projections": (("assignment", "range(8)"), ("row", "range(3)"), ("seed", "range(64)"),
                            ("m", "range(1, 9)"), ("a", "range(m+1)")),
        }
        canonical = [(fn, v, expr, edit) for fn, pairs in expected.items()
                     for v, expr in pairs for edit in ("[]", "items[1:]+items[:1]", "items[:-1]+items[:1]")]
        assert runs == canonical, "mutation order"
        bad_rect = edited("contractions", "RECTS = " + "((4353,", "RECTS = ((2576,")
        assert b"('non-rectangle', 2576)" in bad_rect
        assert b"noise sequence" in edited("prefixes", "noise = " + "tuple(seed//",
                                            "noise = tuple((seed % (3**k-1))//")
        assert b"projection identity" in edited("projections", "actual = " + "projected(seed)",
                                                 "actual = projected(seed % 63)")
        assert b"local range" in edited("contractions", "got, r = " + "dyadic(n)", "got, r = " + "dyadic(n) if n != 3 else (3, 2)")
        if extra is not None:
            extra(edited)
        script.write_text(original)
        clean()
    print(f"Disk | {len(symlinks)} symlinks, {len(checked)} reserved names, 12 siblings, orphan rejected")
    print(f"Replay | {len(runs)} distinct loop mutations, 2 seed aliases, mask 2576 and out-of-range weight rejected")


def coverage_controls(edited):
    # Replay disk_suite without this callback so order mutations cannot recurse.
    tests = (
        ("prefixes", "vals = " + "[q[i] for i in order]",
         "vals = [q[weights.index(weights[i])] for i in order]", "consumed prefix values"),
        ("prefixes", "ranked, " + "stops[0].bit_length()", "ranked, 0", "prefix identities"),
        ("projections", "worlds = " + "[(coin, i)", "worlds = [(coin, i if coin else 0)", "posterior addresses"),
        ("contractions", "for j in " + "range(16):", "for j in range(0):", "catalog cells"),
        ("prefixes", "for i in " + "range(k):", "for i in range(0):", "prefix positions"),
        ("prefixes", "zip(order, " + "order[1:])", "zip(order, order[:0])", "prefix neighbors"),
        ("disk_suite", "for rel in " + "(*DIRECTORIES, VERIFIER):",
         "for rel in reversed((*DIRECTORIES, VERIFIER)):", "symlink coverage"),
        ("disk_suite", "for name in " + "guarded:", "for name in reversed(guarded):", "reserved-name coverage"),
        ("disk_suite", "for sibling in " + "(109, 110,", "for sibling in (110, 109,", "sibling coverage"),
        ("disk_suite", "for function, var, values in " + "tests:",
         "for function, var, values in reversed(tests):", "mutation order"),
        ("disk_suite", "for change in " + "changes:", "for change in reversed(changes):", "mutation order"),
    )
    rejected = []
    for function, old, new, reason in tests:
        error = edited(function, old, new)
        assert reason.encode() in error.splitlines()[-1], error
        rejected.append(reason)
    assert rejected == ["consumed prefix values", "prefix identities", "posterior addresses",
                        "catalog cells", "prefix positions", "prefix neighbors", "symlink coverage",
                        "reserved-name coverage", "sibling coverage", "mutation order", "mutation order"]
    print(f"Coverage | {len(rejected)} value, address, inner loop and order mutations rejected")


def disk_controls():
    disk_suite(coverage_controls)


def rule_controls():
    rejected = []
    for token in (b"0", b"-0.25", b"inf", b"-inf", b"nan"):
        try:
            check_cpu(b"CPU time: " + token)
        except AssertionError:
            rejected.append(token)
    assert rejected == [b"0", b"-0.25", b"inf", b"-inf", b"nan"]
    assert check_cpu(b"CPU time: 0.03") == [b"0.03"]
    malformed = (EXPECTED_MODES[:2], EXPECTED_MODES[::-1], EXPECTED_MODES[:1]*3)
    seen = []
    for modes in malformed:
        try:
            check_modes(modes)
        except AssertionError:
            seen.append(tuple(modes))
    assert seen == [EXPECTED_MODES[:2], EXPECTED_MODES[::-1], EXPECTED_MODES[:1]*3]
    print("Rules | 5 invalid CPU reports and 3 noncanonical audit schedules rejected")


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
        completed = []
        for check in (rule_controls, disk_controls, audit_controls):
            check()
            completed.append(check.__name__)
        assert completed == ["rule_controls", "disk_controls", "audit_controls"]
        return
    ran = []
    for check in (frozen, contractions, prefixes, projections, strict):
        check()
        ran.append(check.__name__)
    assert ran == ["frozen", "contractions", "prefixes", "projections", "strict"]
    print("PASS Track 120")


if __name__ == "__main__":
    main()
