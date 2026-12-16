#!/usr/bin/env python3
"""Deterministic independent replays and a closed, byte-pinned source inventory."""
import os
import re
import resource
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[3]
TRACK = "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_23c_escaping_ordered_covers_and_5n_oracles/"
ORDER = (
    "Spectrum", "Paths", "History", "Encoding", "Bias", "Certificates", "Quadratic",
    "Counting", "Degree", "Reverse", "Recursion", "Growth", "Storage", "Schedule",
    "Menus", "Threshold", "Merger", "Mixed", "Tests",
    "Universal", "Witnesses", "Separation",
)
FROZEN = {
    PAPER + "SEAM_REPORT.md": "2dd782b5ed01e1a124f2b8539d670d552952743a58760ff3a94c490aa30a17b8",
    PAPER + "probe_seam23c.py": "355dc8c3e8e54be121e570852b7ec77fb5a83d7e5e2be736a4de0a80604bd347",
}
PINS = {
    "RhoFloor/Frontier/Track111.lean": "5687214346fb4b3df463fd2da027c48fd3709d8de931cbb3e723684dc9a4eecc",
    "RhoFloor/Frontier/Track111Bias.lean": "20834ec8df96c98fc1105e2182116c6ac1a849c3846af7213dc4e602d4ebb4b5",
    "RhoFloor/Frontier/Track111Certificates.lean": "2bbb06fcef981af708d0dc429172c2f8a2e3a6fd12e479858529f3f02d7bf1e1",
    "RhoFloor/Frontier/Track111Counting.lean": "c25f483f5d7a25a5f5e0b534a472ce7530a297ea0f8b250c11aa7e6d89e4cd8d",
    "RhoFloor/Frontier/Track111Degree.lean": "9d762b3e28aac4c91352e0c6ac2c28ecf91b0a03f11b5ffbc75f7813d7ce11bf",
    "RhoFloor/Frontier/Track111Encoding.lean": "61c1135c4bf16fd6a29e71cae15cf1aef4d74a71a937185d0a208e3f11afa52c",
    "RhoFloor/Frontier/Track111Growth.lean": "0db1ecfba4a67c2e90f55d536f21be55768394d000e648b12cf77de09b9d942b",
    "RhoFloor/Frontier/Track111History.lean": "311f5c0ecc88123d74914f61bc8f6c6545b4edac17fa80e295a3d29446314f53",
    "RhoFloor/Frontier/Track111Menus.lean": "e3cc752da53abd8e4f47383c334e7c3dd0922b18905da9a3c62fc23a26e8ad8a",
    "RhoFloor/Frontier/Track111Merger.lean": "492bf0e0e65f7f59d401787ce6934d83fe70ea160d545225762b3eb3ebeebf06",
    "RhoFloor/Frontier/Track111Mixed.lean": "d222385a678b2cf8f472abd56e7ce89ad35b2aeb6b35bd52b80c15a287b5c672",
    "RhoFloor/Frontier/Track111Paths.lean": "752c232b0ae5551b8aba8d19c37e341efba544096fd4526eb38c8bd882144452",
    "RhoFloor/Frontier/Track111Quadratic.lean": "4d3d001f4941852d46f46f1d956b0c6585a052dc7bc1d58aee9c03c426db7c7d",
    "RhoFloor/Frontier/Track111Recursion.lean": "b376851b5f5f7ebf6e15de4fee2de87f241c8c248e438bdf88811121a622c335",
    "RhoFloor/Frontier/Track111Reverse.lean": "d853056a1acd0d7b70cb1f599c42f19b6628beff415f37c5ce04bc7e7956c781",
    "RhoFloor/Frontier/Track111Schedule.lean": "5484e6289966c497e8d330a149d592ad6ad49987c7290c71b1c83a9596eac5ae",
    "RhoFloor/Frontier/Track111Separation.lean": "63eb9ff5bebbd516fb8677ae2dca5bc5558a23b8c5df939f100f42e2433b7dc5",
    "RhoFloor/Frontier/Track111Spectrum.lean": "ab88831486de699c2adedb8b8e52fac9ea5664b373be0f452ded42914d5f706e",
    "RhoFloor/Frontier/Track111Storage.lean": "368cdc5b47ed0a1e2e2315d1ca0e7f4d75d037947244ef2ef2739a7dfb37eb68",
    "RhoFloor/Frontier/Track111Tests.lean": "31887f159d1354a9618d07ab4d8d0d33a730a4bdf91c8a96e10b06520c034990",
    "RhoFloor/Frontier/Track111Threshold.lean": "a5647dfab2c1ed16341cf7a16abf74c867a2a314895dd2f6898fa824c70051dd",
    "RhoFloor/Frontier/Track111Universal.lean": "f23465c9bde39568848a03fcd2ed26c414b3db08cd8b3286af2d2d752f9413f5",
    "RhoFloor/Frontier/Track111Witnesses.lean": "d94b2d2aab78501d79ea21c11f3073077cf79710b5a51c804673ed20cbe01a4a",
    "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/Audit.lean": "8a5632b3efdf92ead1e884e280ee22470300af17a19f0b5a6dbfe07979f19599",
    "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/TRACK111_BRIEF.md": "f2e7fd7d95b36407a75aef79695017ef9967e3d0bdc1d1cd061784bdca4457f4",
    "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/TRACK111_LEAN_STATUS.md": "042eb60af3efe35dfb37981881f07e118183591b005a9d9bd3fe018d0090a1cd",
    "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/TRACK111_PROOF_DRAFT.md": "5811119e108bb7e945c01bc1dba691ba01ac09807aca9d485440084d4a1370aa",
}
SELF = "6bbd446ad0ffc4a4597c718e95134389cef9d211c77887083509c0301d12752d"
VERIFIER = TRACK + "verify_track111.py"
MASTER = LIB + "Track111.lean"
FORBIDDEN_LEAN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
                  "extern", "maxheartbeats", "maxrecdepth", "linter.")
AUDIT_PASS_BLOCK = """PASS 23 modules, 457 declarations (161 private)
PASS 182 ordered signatures, kernel types, body hashes and direct proofs
Closure 27406 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 27375 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""


def digest(data):
    return sha256(data).hexdigest()


def matches(data, pin):
    return digest(data) == pin


def forbidden_lean_token(text):
    lower = text.lower()
    return next((token for token in FORBIDDEN_LEAN if token in lower), None)


def valid_layout(paths, allowed):
    return len(paths) == len(allowed) == 28 and set(paths) == allowed


def inventory():
    allowed = {LIB + "Track111" + stem + ".lean" for stem in (*ORDER, "")}
    allowed.update(TRACK + name for name in (
        "Audit.lean", "TRACK111_BRIEF.md", "TRACK111_PROOF_DRAFT.md",
        "TRACK111_LEAN_STATUS.md", "verify_track111.py",
    ))
    paths = list((BASE / TRACK).rglob("*"))
    prior = []
    for path in (BASE / LIB).rglob("*"):
        rel = path.relative_to(BASE).as_posix()
        if rel in allowed:
            paths.append(path)
            continue
        if path.is_dir() and not path.is_symlink() and rel in {LIB + "Track" + n for n in ("28", "38", "43", "51")}:
            continue
        # Standalone subsequent tracks can coexist after integration.
        other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9]\d*)([A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
        if other and int(other[1]) > 105 and not other[1].startswith("111"):
            assert not path.is_symlink() and path.is_file()
            assert (BASE / (LIB + "Track" + other[1] + ".lean")).is_file()
            continue
        assert path.is_file() and not path.is_symlink(), rel
        prior.append(rel)
    baseline = digest("".join(f"{p}\n" for p in sorted(prior)).encode())
    assert baseline == "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c"
    relative = [p.relative_to(BASE).as_posix() for p in paths]
    assert valid_layout(relative, allowed), set(relative) ^ allowed
    assert allowed == set(PINS) | {VERIFIER}
    assert not any(p.is_symlink() for p in paths)
    for wrong in (LIB + "Audit.lean", TRACK + "Track111.lean", TRACK + "unused.py",
                  LIB + "Track111Unused.lean", TRACK + "nested/Audit.lean", VERIFIER):
        assert not valid_layout(relative + [wrong], allowed)
    assert not valid_layout([q for q in relative if q != MASTER], allowed)
    assert not valid_layout([TRACK + "Track111.lean" if q == MASTER else q for q in relative], allowed)
    assert Path(__file__).resolve() == BASE / VERIFIER
    for name, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():
        raw = (BASE / name).read_bytes()
        if name == VERIFIER:
            line = ('SELF = "' + SELF + '"').encode()
            assert raw.count(line) == 1
            raw = raw.replace(line, b'SELF = "' + b'0' * 64 + b'"')
        assert matches(raw, pin), name
        text = raw.decode()
        assert len(text.splitlines()) < 1500
        assert "file" + "://" not in text and "/ho" + "me/" not in text
        if name.endswith(".lean"):
            token = forbidden_lean_token(text)
            assert token is None, (name, token)
            if name == TRACK + "Audit.lean":
                assert "#exit" not in text, name
    imports = ["public import RhoFloor.Frontier.Track111" + stem for stem in ORDER]
    header = (BASE / MASTER).read_text().split("\n\n", 1)[0].splitlines()
    assert header == ["module", *imports]
    assert header != ["module", imports[1], imports[0], *imports[2:]]
    print("Integrity | 28 additions, 2 frozen inputs, 23 library modules, exact import order")


def byte_controls():
    # No source-level inference of call reachability. Use real Python execution
    # on closed synthetic fixtures, then exercise the same byte comparison as
    # the source inventory on both sides of each edit.
    pairs = (
        ("if 6*7==42: hit()", "if 6*7==41: hit()"),
        ("for x in range(1): hit()", "for x in range(0): hit()"),
        ("r=range(1)\nfor x in r: hit()", "r=range(1,1)\nfor x in r: hit()"),
        ("@identity\ndef f(): hit()\nf()", "@replace\ndef f(): hit()\nf()"),
        ("@write(hit)\ndef f(): g()\nf()", "@write(skip)\ndef f(): g()\nf()"),
        ("0<1<2 and hit()", "0<1<0 and hit()"),
        ("(lambda f:lambda:f())(hit)()", "(lambda f:lambda:f())(skip)()"),
        ("wrap(hit)()", "wrap(skip)()"),
        ("globals()['h'+'it']()", "globals()['s'+'kip']()"),
        ("def f():\n global g\n g=hit\nf()\ng()", "def f():\n global g\n g=skip\nf()\ng()"),
        ("def f():\n g=skip\n def w():\n  nonlocal g\n  g=hit\n w()\n g()\nf()",
         "def f():\n g=hit\n def w():\n  nonlocal g\n  g=skip\n w()\n g()\nf()"),
        ("for f in (hit,): f()", "for f in (skip,): f()"),
        ("[f() for f in [hit]]", "[f() for f in [skip]]"),
    )
    setup = """
calls = []
def hit(): calls.append(1)
def skip(): pass
def identity(f): return f
def replace(f): return skip
def write(f):
    global g
    g = f
    return identity
def wrap(f):
    def call(): return f()
    return call
"""
    for yes, no in pairs:
        for fragment, expected in ((yes, [1]), (no, [])):
            namespace = {}
            exec(setup + fragment, namespace)
            assert namespace["calls"] == expected
    assert len(pairs) == 13 and len(lean_pairs()) == 6
    for live, dead in pairs + lean_pairs():
        for orig, changed in ((live, dead), (dead, live)):
            pinned = digest(orig.encode())
            assert matches(orig.encode(), pinned) and not matches(changed.encode(), pinned)
    print("Controls | 19 paired byte mutations, 38 accepts and 38 rejects, 26 Python executions")


def lean_pairs():
    return (
        ("def probe\n  (x : Fin (key + 1)) := x.val", "def probe\n  (x : Fin 3) := x.val"),
        ("def probe : Nat :=\n  let x := key\n  x", "def probe : Nat :=\n  let x := 0\n  x"),
        ("theorem probe : key = 1 := by\n  have h := fact\n  exact h",
         "theorem probe : key = 1 := by\n  have h : key = 1 := rfl\n  exact h"),
        ("def probe := if true then key else 0", "def probe := if false then key else 0"),
        ("def probe := match true with | true => key | _ => 0",
         "def probe := match false with | true => key | _ => 0"),
        ("theorem probe (x : Fin key) : x = x := rfl", "theorem probe (x : Fin 1) : x = x := rfl"),
    )


def check_fixtures(f):
    # Ask Lean for actual dependency information on these examples,
    # including isolated global uses in the statement before the proof.
    src = ["import Lean", "open Lean Elab Command", "def key : Nat := 1",
           "theorem fact : key = 1 := rfl"]
    for i, pair in enumerate(lean_pairs()):
        for j, code in enumerate(pair):
            name = f"probe{i}_{j}"
            src.append(code.replace("probe", name))
            ref = "fact" if i == 2 else "key"
            # The if/match examples can retain both syntactic branches in
            # the kernel. Check their evaluated results directly.
            if i in (3, 4):
                src.append(f"example : {name} = {1-j} := by rfl")
                continue
            expr = "(ci.value? true).get!" if i in (1, 2) else "ci.type"
            src.append(f"""run_cmd do
  let ci ← getConstInfo {chr(96)}{name}
  unless ({expr}.getUsedConstants.contains {chr(96)}{ref}) == {str(j == 0).lower()} do
    throwError "Unexpected fixture expression"
""")
    f.write_text("\n\n".join(src))
    p = subprocess.run(["lake", "env", "lean", "-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", str(f)],
                       cwd=BASE, capture_output=True, text=True, timeout=120)
    assert p.returncode == 0 and not p.stderr, p.stdout + p.stderr


def accepts_audit(source_text, proc, mode):
    return (matches(source_text.encode(), PINS[TRACK + "Audit.lean"])
            and forbidden_lean_token(source_text) is None and "#exit" not in source_text
            and proc.returncode == 0 and proc.stderr == ""
            and proc.stdout == AUDIT_PASS_BLOCK * (1 + len(mode)))


def run_audit(cmd, path, data):
    # Preserve exact bytes on both sides, including CR and the final newline.
    path.write_bytes(data.encode())
    proc = subprocess.run(cmd, cwd=BASE, capture_output=True, timeout=120)
    proc.stdout = proc.stdout.decode()
    proc.stderr = proc.stderr.decode()
    return proc


def audit_controls():
    # Run only in the explicitly requested controls mode. Each child inherits
    # the parent scope, CPU mask, swap restriction and thread setting.
    text = (BASE / (TRACK + "Audit.lean")).read_bytes().decode()
    row = next(x for x in text.splitlines(True)
               if x.startswith("  (`RhoFloor.Track111.spectral_edges,"))
    main = "def main :"
    before = "run_cmd do\n  let some pos :="
    assert text.count(main) == text.count(before) == text.count(row) == 1
    early = "axiom stray : False\nset_option warningAsError false\n#exit\n"
    mutants = {
        "missing": (text.replace(row, ""), "Signature inventory"),
        "type": (text.replace(row, row.replace("13616457329119103089", "13")), "Kernel type"),
        "proof": (text.replace(row, row.replace("933126331", "1123")), "Kernel type"),
        "extra": (text.replace(before, "theorem extra : True := True.intro\n" + before), "Interposed"),
        "check": (text.replace(before, "#check Nat\n" + before), "Interposed"),
        "assumption": (text.replace(main, "axiom RhoFloor.Track111.stray : False\n" + main),
                       "Outside inventory"),
        "local": (text.replace(main, "axiom stray : False\n" + main), "Unexpected local declaration stray"),
        "exit-main": (text.replace(main, early + main), "Unexpected early exit"),
        "exit-guard": (text.replace(before, early + before), "Unexpected early exit"),
        "tail": (text + "theorem trailing : True := True.intro\n", "Final body"),
        "command": (text + "#check Nat\n", "Final body"),
        "bad": (text + "axiom RhoFloor.Track111.stray : False\n", "Final body"),
    }
    first_guard = text.index("run_cmd do\n")
    early_main = early.replace("set_option", "def main : IO Unit := pure ()\nset_option")
    pre_guard = {
        "exit-before-guard": text[:first_guard] + early + text[first_guard:],
        "exit-before-guard-main": text[:first_guard] + early_main + text[first_guard:],
    }
    with TemporaryDirectory(prefix="audit111-") as tmp:
        f = Path(tmp) / "Audit.lean"
        check_fixtures(f)
        for mode in ([], ["--run"]):
            cmd = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true", *mode, str(f)]
            clean = run_audit(cmd, f, text)
            assert accepts_audit(text, clean, mode), (mode, clean)
            for name, (data, expected) in mutants.items():
                check = run_audit(cmd, f, data)
                assert check.returncode != 0 and expected in check.stdout + check.stderr, (name, check)
                assert not accepts_audit(data, check, mode), name
            for name, data in pre_guard.items():
                check = run_audit(cmd, f, data)
                # Lean 4.36 reports #exit on stdout. No audit output may accompany it.
                line = data[:data.index("#exit")].count("\n") + 1
                warning = f"{f}:{line}:0: warning: using 'exit' to interrupt Lean\n"
                assert check.stdout == "" or check.stdout == warning, (name, check)
                if mode and name == "exit-before-guard":
                    assert check.returncode == 1 and "unknown declaration 'main'" in check.stderr, check
                else:
                    assert check.returncode == 0 and check.stderr == "", check
                assert not matches(data.encode(), PINS[TRACK + "Audit.lean"]), name
                assert forbidden_lean_token(data) == "axiom" and "#exit" in data, name
                assert check.stdout != AUDIT_PASS_BLOCK * (1 + len(mode)), name
                assert not accepts_audit(data, check, mode), name
                # Each half must still reject when paired with the other clean half.
                assert not accepts_audit(data, clean, mode), name
                assert not accepts_audit(text, check, mode), name
    print(f"Audit | 2 live positives and {2 * (len(mutants) + len(pre_guard))} rejected mutations")


def limits():
    os.nice(10)
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


def check_probe_stdout(stdout):
    counts = (
        (rb"^universal map: ([0-9]+) words, hole 0x1 adverse splits ([0-9]+)$", (112, 45298)),
        (rb"^merger accounting: ([0-9]+) random mixed DAGs, ([0-9]+) mergers, four large menu bills$",
         (3900, 2518)),
    )
    for pattern, expected in counts:
        rows = re.findall(pattern, stdout, re.MULTILINE)
        assert len(rows) == 1 and tuple(map(int, rows[0])) == expected, "Probe counts"
    assert matches(stdout, "64563f4c89d4f3572d269536983b8c023979173ab0898c80cc9c2057b2e1a048"), "Probe digest"


def probe_controls(stdout):
    mutants = [
        (b"145298 1112 words 12518\nPASS\n", "Probe counts"),
        (stdout.replace(b"112 words", b"1112 words"), "Probe counts"),
        (stdout.replace(b"45298", b"145298"), "Probe counts"),
        (stdout.replace(b"2518", b"12518"), "Probe counts"),
        (stdout.replace(b"3900", b"13900"), "Probe counts"),
        (stdout.replace(b"\nPASS\n", b"\nextra line\nPASS\n"), "Probe digest"),
    ]
    for data, expected in mutants:
        try:
            check_probe_stdout(data)
        except AssertionError as error:
            assert str(error) == expected, error
        else:
            raise AssertionError("Accepted altered probe output")


def frozen_replay():
    p = subprocess.run([sys.executable, "-W", "error", "-B", str(BASE / (PAPER + "probe_seam23c.py"))],
                       check=True, capture_output=True, preexec_fn=limits, timeout=180)
    assert not p.stderr
    check_probe_stdout(p.stdout)
    probe_controls(p.stdout)
    print("Stage 1 | unmodified probe PASS, pinned CPU, nice >= 10, 1 GiB address limit")


def rank(rows):
    base = {}
    for x in rows:
        while x:
            j = x & -x
            if j not in base:
                base[j] = x
                break
            x ^= base[j]
    return len(base)


def linear(columns):
    values = {0}
    for col in columns:
        values |= {x ^ col for x in values}
    return values


def parity(x):
    return x.bit_count() & 1


def edge(z):
    return sum(parity(z & ((1 << a) | (16 << (a ^ i)))) << (4*a+i)
               for a, i in product(range(4), repeat=2))


def sparse():
    hist = Counter(map(edge, range(256)))
    assert len(hist) == 128 and set(hist.values()) == {2}
    basis = [edge(1 << i) for i in range(8)]
    assert linear(basis) == hist.keys()
    flat = cycles = 0
    for size in range(1, 5):
        for ids in combinations(range(16), size):
            mask = sum(1 << i for i in ids)
            counts = Counter(y & mask for y in hist)
            assert len(set(counts.values())) == 1
            assert len(counts) == 1 << rank(x & mask for x in basis)
            if size <= 3:
                assert len(counts) == 2**size
                flat += 1
            elif len(counts) != 16:
                assert len(counts) == 8
                cycles += 1
    assert (flat, cycles) == (696, 36)
    print("Projections | 128 words, 696 flat marginals, 36 dependent quadruples")
    return set(hist)


def multiply(x, y):
    v = 0
    for i in range(8):
        if x >> i & 1:
            v ^= y << i
    while v.bit_length() > 8:
        v ^= 283 << (v.bit_length() - 9)
    return v


def field_bias():
    labels = Counter()
    for b in range(256):
        powers = [1]
        for _ in range(7):
            powers.append(multiply(b, powers[-1]))
        if b:
            assert len({multiply(b, x) for x in range(256)}) == 256
        for a in range(256):
            labels[sum(parity(a & t) << i for i, t in enumerate(powers))] += 1
    spectrum = [labels[i] for i in range(256)]
    for i in range(8):
        for x in range(256):
            y = x ^ (1 << i)
            if x < y:
                u, v = spectrum[x], spectrum[y]
                spectrum[x], spectrum[y] = u+v, u-v
    assert spectrum[0] == 65536
    assert Fraction(max(map(abs, spectrum[1:])), 65536) == Fraction(7, 256)
    atoms = Counter()
    for z, count in labels.items():
        y = edge(z)
        for i, j in combinations(range(16), 2):
            atoms[i, j, y & ((1 << i) | (1 << j))] += count
    assert Fraction(max(atoms.values()), 65536) == Fraction(137, 512)
    assert 8*2**4 < 2**8 and Fraction(1, 8)*(1+Fraction(1, 4)) < 1
    print("Field | 65536 seeds, maximum bias 7/256, maximum pair atom 137/512")


def graph(n, q, trial, coins, source):
    # Frontier stores distinct boundary-state sequences with path multiplicity
    # only across different sequences. Parallel labels are collapsed.
    reached = {(0, 0): Counter({0: 1})}
    events = []
    for stage in range(n // q):
        latter = defaultdict(Counter)
        for start, prefixes in reached.items():
            successors = defaultdict(set)
            for coin in coins:
                stack = [(start[0], start[1], 0, 0)]
                while stack:
                    mask, last, step, word = stack.pop()
                    if step == q:
                        successors[mask, last].add(word)
                        continue
                    free = [i for i in range(n) if not mask & (1 << i)]
                    pick = (stage+trial+coin+(step+1)*last) % len(free)
                    bit = 1 << free[pick]
                    stack.append((mask | bit, 0, step+1, word))
                    if (trial+2*stage+step+coin+last) % 5:
                        stack.append((mask | bit, 1, step+1, word | bit))
            for end, labels in successors.items():
                diff = end[0] & ~start[0]
                assert diff.bit_count() == q and not start[0] & ~end[0]
                assert all(y & ~diff == 0 for y in labels)
                events.append((diff, labels))
                for x, count in prefixes.items():
                    assert x & ~start[0] == 0
                    for y in labels:
                        latter[end][x | y] += count
        if not stage:
            assert len({k[0] for k in latter}) > 1
        reached = latter
    paths = sum(reached.values(), Counter())
    rare = set()
    for mask, labels in events:
        hit = {y for y in source if y & mask in labels}
        assert (len(hit) << q) == len(source)*len(labels)
        if len(labels)**(n//q) <= len(paths):
            rare.update(hit)
    assert source.intersection(paths) <= rare
    return paths


def adaptive(code):
    even = {i for i in range(4096) if parity(i) == 0}
    hits = []
    for trial in range(10):
        lang = graph(16, 2, trial, (0, 1), code)
        hits.append(len(code.intersection(lang)))
        both = graph(12, 6, trial, (0, 1), even)
        fixed = graph(12, 6, trial, (0,), even)
        assert set(fixed) <= set(both) and set(fixed.values()) == {1}
        if trial == 0:
            assert (both[0], fixed[0]) == (2, 1)
    assert (min(hits), max(hits)) == (79, 118)
    before, after = [(1, 1), (3, 0), (5, 4)], [(8, 8), (24, 0)]
    early = {x for x in range(64) if all(any(x & m == v for m, v in part)
                                        for part in (before, after))}
    completed = set()
    for (m, x), (n, y) in product(before, after):
        assert (m | 7) == 7 and not (n & 7)
        completed.update(x | y | z for z in range(64) if not (m | n) & z)
    assert completed == early and len(early) == 42
    print("Paths | 30 adaptive graphs, all-zero boundary paths 2 vs 1, 42 completed words")


def hash_tests(rng):
    for k in (16, 32, 64, 128):
        for _ in range(25):
            bins = defaultdict(list)
            cells = defaultdict(list)
            for edge_id in range(k*64):
                a, b = rng.randrange(k), rng.randrange(k)
                bins[a].append(edge_id)
                cells[a % 16, b % 16].append((1 << a) | (1 << (b+k)))
            pairs = sum(len(v)//2 for v in bins.values())
            assert pairs*2 >= 63*k
            best = max(cells.values(), key=len)
            assert 256*len(best) >= k*64 and rank(best[:k//4]) <= k//8
    print("Hashes | 100 one- and two-map obstructions, K = 16, 32, 64, 128")


def unrank(n, weight, index):
    out = 0
    for i in reversed(range(n)):
        low = comb(i, weight)
        if index >= low:
            out |= 1 << i
            weight -= 1
            index -= low
    assert weight == index == 0
    return out


def histories(rng):
    # Codes depend only on the current rank and weight. The permutation
    # at emission depends on the entire previously decoded table prefix.
    for i in range(65):
        assert unrank(64, i, comb(64, i)-1).bit_count() == i
    words = [(i % 3, i % 5, rng.getrandbits(64), rng.getrandbits(64)) for i in range(4096)]
    def build(width, threshold, targets):
        hist = defaultdict(Counter)
        for word in targets:
            for i, b in enumerate(word):
                hist[word[:i]][b] += 1
        enc, dec = {}, {}
        for pref, freq in hist.items():
            seen = Counter()
            for b in sorted(freq, key=lambda z: (-freq[z], z)):
                w = b.bit_count()
                idx = seen[w]
                rankword = unrank(width, w, idx)
                seen[w] += 1
                enc[pref, b] = rankword, idx
                dec[pref, rankword] = b
        emitted = set()
        largest = 0
        for word in targets:
            pref = ()
            codes = []
            bad = 0
            for b in word:
                code, idx = enc[pref, b]
                if idx >= (1 << threshold):
                    bad += 1
                    assert hist[pref][b] << threshold <= sum(hist[pref].values())
                assert len(targets) >= (hist[pref][b] << (bad*threshold))
                actual = dec[pref, code]
                positions = lambda x: sorted(range(width), key=lambda i: (x >> i) & 1)
                perm = dict(zip(positions(code), positions(actual), strict=True))
                assert sum(((code >> i) & 1) << perm[i] for i in range(width)) == b
                pref += (actual,)
                codes.append(code)
            assert word == pref
            largest = max(largest, bad)
            emitted.add(tuple(codes))
        assert len(emitted) == len(targets)
        return largest
    assert build(64, 48, words) == 0
    assert build(8, 3, list(product([unrank(8, 4, i) for i in range(16)], repeat=3))) == 3
    # Large ranks via balanced symbolic fibers, without materializing 2^48 entries.
    assert 65*2**48 < 2**55 and 2**48 < comb(64, 32)
    assert unrank(64, 32, 2**48).bit_count() == 32
    for t in range(1, 257):
        e = (32*t)//48
        assert 3*e <= 2*t and 48*(e+1) > 32*t
        assert t + 64*e + 55*(t-e) <= 62*t and 32*(64*t-62*t) == 64*t
    print("History | 8192 reconstructions, rare ranks exercised, savings >= M/32")


def quadratic(rng):
    def form(x):
        return parity(x & (x >> 1) & 0x155555)
    def polar(x, y):
        return form(x ^ y) ^ form(x) ^ form(y)
    assert rank(sum(polar(1 << i, 1 << j) << j for j in range(23)) for i in range(23)) == 22
    # A subspace attaining the lower bound contains the radical and
    # only the first two complete pairs.
    tight = [1 << i for i in [0, 1, 2, 3, *range(4, 23, 2)]]
    assert len(tight) == 14
    for t in range(101):
        basis = tight if not t else []
        while len(basis) < 14:
            x = rng.getrandbits(23)
            if rank([*basis, x]) > len(basis):
                basis.append(x)
        a = rng.getrandbits(23)
        rows = [sum((form(a ^ x ^ y) ^ form(a ^ x) ^ form(a ^ y) ^ form(a)) << j
                    for j, y in enumerate(basis)) for x in basis]
        assert rank(rows) >= 22-2*(23-14) == 4
        if not t:
            assert rank(rows) == 4
    # Direct 11-pair evaluation versus independent low subcircuits. High
    # parities select one of two final binary truth codes.
    low = [sum((x >> (2*i) & 3) == 3 for i in range(7)) & 1 for x in range(16384)]
    for block in range(512):
        invert = sum((block >> (2*i) & 3) == 3 for i in range(4)) & 1
        for x, bit in enumerate(low):
            assert (bit ^ invert) == form((block << 14) | x)
    assert 512*(7+6+8+1)+511 == 11775 < 5*16384 == 81920
    assert params(16384, 81920)[::2] == (17, 23)
    assert 16384 // (512*17) == 1 and 4 < 2**22
    print("Separation | 8388608 bits, polar rank 22, tight block rank 4, 11775 < 81920")


def params(n, s):
    a = (s+n+1).bit_length()
    b = (2*s+1)*a+4*s
    return a, b, (2*b-1).bit_length()


def scales():
    rows = []
    for e in (1020, 1280, 2040):
        n = 2**e
        for s in (5*n, 2**(11*e//10)):
            a, b, d = params(n, s)
            M = 1 << d
            assert 4*a*s < M < 4*b and M <= 16*s*d
            log_h = 48+(d*d-1).bit_length()
            h, v = 1 << log_h, d-log_h
            k = h//4096
            assert h > (v+1)*2**43 and 22*h < k*2**20
            A, B, L = 1 << ((v+1)//2), 1 << (v//2), v//4
            assert A*B*h == M
            J = -(-B//L)
            bill = 2*(A+B)+v+J*L*(1 << L)+k*A*(J+1)
            nonlinear = 2*(A+B)+k*A
            extra = h*(2+v+k)+d+v+3*k+1
            assert 2*(bill+k*A)+extra < s
            assert (v+k)*h+100*d*d < n and 2*(A+1)*(B*k+1) <= M//2
            for sh in (0, 48):
                r = e-sh
                Q, P = 1 << r, M >> r
                w = n // (a << (64 if sh else 0))
                assert max(3*(d-r), 2*(nonlinear+k*A)+extra) <= w
                local = (3*a+10)*s+6*w*(P-1)+(2*a+1)*P
                algebraic = P+M//2+Q*(P//4)
                overhead = n+1+d*d+d
                assert max(local, algebraic)+overhead+1 < M
                ll, j = 1 << (256*r-1).bit_length(), r//64
                masks = sum((i-1)*comb(ll, i) for i in range(2, j+1))
                synth = P*(4*(Q//ll)+2*ll+r+masks)+2*((M//2**18)//j)+3*(P-1)
                assert 2*(synth+1) <= s
                if sh:
                    W = (3*a+4)*w+w.bit_length()+s.bit_length()+2
                    assert M % (2**42*Q) == 0
                    assert 2**42*(2*W+d*d+d+42) < M-local
            assert 6*a*(s//2) > b and 755*(a*(s//2)-1) > 2000*n
            u = s//(4*d)
            assert 4*d*u <= s < 4*d*(u+1) and d*n*(n+3) > s
            assert (u > n) == (s > 5*n)
            rows.append((d, (2*bill+extra)*10000//s))
    assert rows == [(1035, 132), (1135, 150), (1295, 104), (1421, 118), (2056, 129), (2258, 146)]
    print("Scales | 6 gate ledgers, 12 singleton and sparse budgets, 6 strict gaps")


def lookup_tests(rng):
    count = 0
    for v in range(4, 11):
        width = 1 << (v//2)
        L = v//4
        for _ in range(12):
            tables = [[rng.randrange(8) for _ in range(1 << v)] for _ in range(2)]
            shift = [rng.randrange(1 << v) for _ in range(8)]
            H = [rng.randrange(1, 8) for _ in range(8)]
            packed = {}
            for side, data in enumerate(tables):
                for high in range(len(data)//width):
                    for bit in range(3):
                        base = high*width
                        packets = [sum(((data[base+x] >> bit) & 1) << x
                                       for x in range(j, min(j+L, width))) for j in range(0, width, L)]
                        packed[side, high, bit] = sum(packets)
            for u in range(1 << v):
                for i, col in enumerate(H):
                    word = 0
                    for side, row in enumerate((u, u ^ shift[i])):
                        high, low = divmod(row, width)
                        for bit in range(3):
                            if col >> bit & 1:
                                word ^= packed[side, high, bit] >> low & 1
                    assert word == parity(col & (tables[0][u] ^ tables[1][u ^ shift[i]]))
            count += 1
    assert count == 84
    for a in range(1, 20):
        for _ in range(100):
            w, Q = rng.randrange(64), rng.randrange(1, 1024)
            v, r = rng.randrange(w+1), rng.randrange(w+1)
            g = w + 1 + (Q+3*a+9)//(3*a+10)
            assert (3*a+4)*r+v+Q <= (3*a+10)*g+6*v == (3*a+4)*g+6*(v+g)
    print("Lookups | 84 packet and column expansions, 1900 raw payloads")


def gates(op, x, y, rows):
    return sum(((op >> (2*(x >> i & 1)+(y >> i & 1))) & 1) << i for i in range(rows))


def library_tests():
    cols = [sum((i >> j & 1) << i for i in range(16)) for j in range(4)]
    for length in (16, 80, 98, 512):
        z, mask = cols[0], 1
        for i in range(length):
            z ^= cols[1+i % 3]
            mask ^= 2 << (i % 3)
            assert z not in (0, 65535)
            assert z == sum(parity(x & mask) << x for x in range(16))
    trials = 0
    for x, y in product((10, 12), repeat=2):
        for size in (5, 20, 80, 98):
            a = 10
            for _ in range(size):
                a ^= 12
                assert a not in (0, 15)
            for op, raw in product(range(16), product((0, 15, x, y), repeat=3)):
                expected = sum(gates(op, a, b, 4) << (4*i) for i, b in enumerate(raw))
                for row in range(12):
                    i, local = divmod(row, 4)
                    first = parity(local & (1+2*(size % 2)))
                    second = (int(raw[i] == 15) if raw[i] in (0, 15)
                              else raw[i] >> local & 1)
                    assert expected >> row & 1 == op >> (2*first+second) & 1
                trials += 1
    assert trials == 16384
    print("Library | 4 persistent XOR chains, 16384 local replays")


def prefix_mass(rng):
    tests = 0
    for _ in range(24):
        paths = [rng.randrange(4096) for _ in range(100)]
        all_words = paths[:]
        bases = []
        for _ in range(5):
            j = 3*rng.randrange(4)
            cols = [1 << (j+i) for i in range(3)] + [rng.randrange(4096) for _ in range(5)]
            bases.append(cols)
            all_words.extend(linear(cols))
        assert len(all_words) < 4096
        mass, p = len(all_words), 0
        for k in range(12):
            m = (2 << k)-1
            children = {}
            for y in (p, p + (1 << k)):
                c = sum(x & m == y for x in paths)
                for cols in bases:
                    projected = [x & m for x in cols]
                    dim = rank(projected)
                    if rank(projected+[y]) == dim:
                        c += 1 << (rank(cols)-dim)
                children[y] = c
                assert c == sum(x & m == y for x in all_words)
                tests += 1
            assert sum(children.values()) == mass
            p = min(children, key=children.get)
            mass = children[p]
        assert mass == 0 and p not in all_words
    assert tests == 576
    # Simulate arbitrary consistent linear transcripts on eight bits.
    for _ in range(256):
        secret = rng.randrange(256)
        transcript = []
        for j in range(4):
            mask = (rng.randrange(256) + sum(y for _, y in transcript)) % 256
            transcript.append((mask, parity(mask & secret)))
        cols = [sum((m >> i & 1) << j for j, (m, _) in enumerate(transcript)) for i in range(8)]
        target = sum(y << j for j, (_, y) in enumerate(transcript))
        pivots = []
        for col in cols:
            if rank([*pivots, col]) > len(pivots):
                pivots.append(col)
        assert target in linear(pivots) and len(pivots) == rank(cols)
    print("Singleton | 576 prefix counts, 256 adaptive sparse prescriptions")


def anf(truth):
    data = list(truth)
    n = len(data).bit_length()-1
    assert len(data) == 2**n
    for j in range(n):
        for i in range(len(data)):
            if i & (1 << j):
                data[i] ^= data[i ^ (1 << j)]
    return max(i.bit_count() for i, c in enumerate(data) if c), data[-1]


def comparator():
    assert params(6, 1) == (4, 16, 5)
    sources = [0, 2**32-1] + [sum((i >> j & 1) << i for i in range(32)) for j in range(5)]
    hist = Counter()
    for left, right, op in product(range(16), repeat=3):
        if max(left, right) > 6:
            hist[0] += 16
        else:
            gate = gates(op, sources[left], sources[right], 32)
            hist.update([*sources, gate, *([0]*8)])
    assert sum(hist.values()) == 65536 and len(hist) == 112 and hist[0] == 60200
    p = 0
    for k in range(32):
        survivors = Counter()
        for x, count in hist.items():
            if x % (1 << k) == p:
                survivors[x >> k & 1] += count
        p += int(survivors[1] < survivors[0]) << k
    assert p == 1 and not hist[p]
    assert anf(x < 7 for x in range(16)) == (4, 1)
    for a in range(1, 10):
        for m in range(1, 1 << a):
            degree, top = anf(x < m for x in range(1 << a))
            assert top == m % 2 and (degree == a) == bool(top)
    degrees = []
    for a, d, s in ((3, 3, 2), (4, 3, 3), (4, 2, 4), (5, 3, 3)):
        limits = [d+2+i for i in range(s)]
        degrees.append(anf(all(x < m for x, m in zip(xs, limits, strict=True))
                           for xs in product(range(1 << a), repeat=s))[0])
        assert degrees[-1] == sum(anf(x < m for x in range(1 << a))[0] for m in limits)
        assert degrees[-1] >= a*(s//2)
    assert degrees == [5, 11, 13, 14]
    print("Comparator | 65536 codes, 112 words, 60200 zero preimages, hole 1, degrees", degrees)


def scalar_checks():
    splits = 0
    for n in range(1, 300):
        for x in range((n+1)//2, n+1):
            y = n-x
            for error in (Fraction(n, 5), Fraction(1, 4)):
                chosen = x if x-error <= y+error else y
                assert chosen <= Fraction(n, 2)+error
                splits += 1
            for xi in (Fraction(1, 4), Fraction(1, 2), Fraction(2, 3)):
                chosen = x if x*(1-xi) <= y*(1+xi) else y
                assert chosen <= (1+xi)*n/2
    assert splits == 45298
    for b in range(2, 90):
        for M in (2*b, 4*b-1):
            assert 2**b*7**M < 10**M
            assert 2**b * Fraction(3, 4)**(2*b) >= 1
            h = b//2
            k = b-h+1
            eta = Fraction(2**h, 2**(b+2))
            tau = eta*2**b
            r = Fraction(1, 2)
            end = 2**b*r**k+tau*(1-r**k)/(1-r)
            assert end < 2**h and M-k > h
            assert Fraction(2**b * 2**(M-b), 2**M) == 1
            assert Fraction(2**b * 2**(M-b-1), 2**M) < 1
            assert all(abs(0-p) <= eta for p in (eta, eta/2, 0))
    for t in range(130):
        for u in range(2*t+1):
            y, lower = 2287*t-766*u, 755*t
            assert y >= lower
            assert (min(2000*u, y) >= lower) == (2000*u >= lower)
    assert min(0, 2287) < 755
    assert 10000019*524287 < 10000000*524288
    print("Counting | 45298 additive splits, relative/tail and strict chunk checks, triangular correction")


def reductions():
    screens = 0
    for d in range(13):
        for mask in range(1 << d):
            lo, hi, calls = 0, d+1, 0
            while hi-lo > 1:
                mid = (hi+lo)//2
                if mask & ((1 << mid)-1) == (1 << mid)-1:
                    lo = mid
                else:
                    hi = mid
                calls += 1
            assert calls <= d.bit_length()
            assert lo == next((i for i in range(d) if not mask >> i & 1), d)
            screens += 1
    assert screens == 8191
    # Two-bit input, four-bit output. Exhaust two-layer inversions
    # for a systematic family of maps and all 8-bit leaf assignments.
    failures = 0
    for tails in product(range(4), repeat=4):
        G = [(x, tails[x]) for x in range(4)]
        for leaves in product(range(4), repeat=4):
            row = leaves
            calls = 0
            while len(row) > 1:
                parents = []
                for i in range(0, len(row), 2):
                    y = row[i:i+2]
                    calls += 1
                    if y not in G:
                        failures += 1
                        break
                    calls += 2
                    parents.append(G.index(y))
                else:
                    row = tuple(parents)
                    continue
                break
            else:
                x = row[0]
                assert tuple(y for w in G[x] for y in G[w]) == leaves
            assert calls <= 9
    assert failures == 256*(256-4)
    for G in product(range(8), repeat=4):
        expanded = []
        for x in range(4):
            p, a = divmod(G[x], 2)
            q, b = divmod(G[p], 2)
            expanded.append(4*q+2*b+a)
        for z in range(16):
            if z in expanded:
                continue
            if z//2 in G:
                assert 2*G.index(z//2)+(z % 2) not in G
    for n in range(2, 12):
        outputs = [i if pad == 0 else 0 for pad in range(1 << n) for i in range(16)]
        assert 15 in outputs and sum(x & 1 for x in outputs) * (1 << n) <= len(outputs)
        assert 16 not in outputs and all(x in set(range(16)) for x in outputs)
    print("Reverse | 8191 screens, 65536 doubling and 65536 stretch cases, padded generator")


def literal():
    for oracle in range(4096):
        short = oracle & 15
        long = oracle >> 4
        words = [short, long & 15, long >> 4]
        for complement in (False, True):
            tables = words + ([x ^ 15 for x in words] if complement else [])
            out = 0
            for block in range(2):
                patterns = {x >> (2*block) & 3 for x in tables[block::2]}
                assert len(patterns) <= 3
                absent = min(set(range(4))-patterns)
                out |= absent << (2*block)
            assert out not in tables
    for c in (1, 2, 3, 6):
        for n in (64, 256, 1024):
            r, j = (2+c)*n, 1 << ((n.bit_length()-1)//2)
            paid = j*sum(2**((1+c)*i) for i in range(n+1))
            assert paid <= 2*j*2**((1+c)*n)
            assert paid//r+j < 2**(r-n)
            assert (r == 5*n) == (c == 3)
    print("Storage | 4096 oracle pairs with and without complements, 12 endpoint bills")


def force(rng):
    count = 0
    for _ in range(40):
        fixed, values, tests = {}, [], []
        for j in range(4):
            paths = [[(rng.randrange(8), rng.randrange(2)) for _ in range(3)] for _ in range(3)]
            def consistent(t, req):
                return all(t >> x & 1 == b for x, b in req)
            choice = next((path for path in paths for t in range(256)
                           if consistent(t, fixed.items()) and consistent(t, path)), None)
            if choice:
                fixed.update(choice)
            values.append(int(choice is not None))
            tests.append(paths)
        slot = min(set(range(4))-{x//4 for x in fixed})
        fixed.update({4*slot+j: v for j, v in enumerate(values)})
        free = set(range(16))-fixed.keys()
        for filling in product(range(2), repeat=len(free)):
            t = sum(b << x for x, b in (fixed | dict(zip(free, filling, strict=True))).items())
            for j, paths in enumerate(tests):
                assert any(consistent(t, p) for p in paths) == t >> (4*slot+j) & 1
            count += 1
    assert count and all(x != 1-x for x in range(2))
    print("Forcing | 160 adaptive decisions,", count, "completions")


def projections(rng):
    count = 0
    for _ in range(6):
        menu = {0, 65535}
        for j in range(1, 5):
            oracle = rng.getrandbits(1 << j)
            for pins in product(range(10), repeat=j):
                word = 0
                for x in range(16):
                    addr = 0
                    for pin in pins:
                        addr *= 2
                        addr += pin if pin < 2 else ((x >> (pin//2-1) ^ pin) & 1)
                    word |= (oracle >> addr & 1) << x
                menu.update((word, word ^ 65535))
                count += 2
        hole = next(x for x in range(65536) if x not in menu)
        assert (hole ^ 65535) not in menu
    assert count == 133320
    for op in range(16):
        orbit = set()
        for a, b, c in product(range(4), repeat=3):
            left = sum((a >> (i//2) & 1) << i for i in range(4))
            right = sum((b >> (i % 2) & 1) << i for i in range(4))
            val = gates(op, left, right, 4)
            orbit.add([0, val ^ 15, val, 15][c])
        assert op in orbit and not {6, 8} <= orbit
    print("Restriction | 133320 signed programs, 1024 unary compositions over 16 operations")


def account(n, gates):
    # Reverse cone followed by a supply ledger. A side credit is carried
    # on a unique marked wire until that mark stops, never copied.
    occurrences = Counter()
    sink = n+len(gates)-1
    live = {sink}
    for v in range(sink, n-1, -1):
        if v in live:
            pins = gates[v-n][1]
            occurrences.update(pins)
            live.update(p for p in pins if p != -1)
    raw = len([v for v in live if v < n])
    r = occurrences[-1]+sum(max(occurrences[v]-1, 0) for v in live)
    marks, credit, dep = {}, {}, {-1: set()}
    merged, sides, losses, s, g = [], 0, 0, 0, 0
    supply = occurrences[-1]+sum(occurrences[v] for v in live if occurrences[v] >= 2)
    assert supply <= 2*r
    for v in sorted(live):
        fan = occurrences[v]
        if v < n:
            origins, side = [v], 0
            dep[v] = {v}
        else:
            oracle, pins = gates[v-n]
            g += int(oracle)
            s += len(pins) if oracle else 1
            origins = [marks[p] for p in pins if p in marks]
            assert len(set(origins)) == len(origins)
            dep[v] = set().union(*(dep[p] for p in pins))
            other = [p for p in pins if p not in marks]
            assert all(dep[p].isdisjoint(origins) for p in other)
            supply -= len(other)
            assert supply >= 0
            side = len(other)+sum(credit.get(p, 0) for p in pins)
        j = len(origins)
        if j == 1:
            if fan == 1:
                marks[v], credit[v] = origins[0], side
            else:
                losses += 1
        else:
            supply += int(fan == 1)
            if j > 1:
                sides += side
                merged.append((j, side, oracle))
    assert r+g+raw == s+1 and losses <= r+1
    assert losses+sum(j for j, _, _ in merged) == raw
    assert sides <= 2*r+len(merged)
    eligible = all(oracle and 4*j <= b+5 for j, b, oracle in merged)
    if eligible:
        assert len(merged) <= g and 3*s+5 >= 5*raw
    return len(merged), eligible and bool(merged)


def mixed(rng):
    mergers = valid = 0
    for n in range(2, 15):
        for _ in range(300):
            gates = []
            for v in range(n, n+rng.randrange(1, 3*n+1)):
                is_oracle = rng.choice([False, True])
                arity = rng.randrange(1, n+1) if is_oracle else 2
                gates.append((is_oracle, [rng.randrange(-1, v) for _ in range(arity)]))
            m, ok = account(n, gates)
            mergers += m
            valid += ok
    assert account(2, [(True, [0, 1, -1, -1, -1])]) == (1, True)
    assert valid and mergers
    for n in (1024, 4096, 16384, 65536):
        h = (n//8).bit_length()-1
        k = (4*n-1).bit_length()
        assert 5*k <= 2**h
        tests = sum(comb(n, j)*2**((1 << j)+j) for j in range(1, h+1)) + comb(n, k)*2**k
        assert tests < 1 << (n-k)
        assert 4*(2*n+1)*(1 << (2*n))*(1+4*n*k)**(k+1) < 1 << (1 << k)
        for j in range(2, k):
            active, extra = min(h, j), max(0, j-h)
            side = 2**active-1-extra
            assert 2**(side+extra)+2 < 2**(2**active) <= 2**(side+extra+1)+2
            assert 4*j <= side+5
    print("Mixed | 3900 DAGs,", mergers, "mergers,", valid,
          "nonempty qualifying DAGs, 4 menu and allocation checks")


def recursion(rng):
    # Prefix stores the desired 4-bit suffix table verbatim in this oracle.
    lookup = {64+4*t+x: t >> x & 1 for t in range(16) for x in range(4)}
    for _ in range(500):
        table = rng.randrange(1 << 32)
        desc = [table >> (4*i) & 15 for i in range(8)]
        assert table == sum(lookup[64+4*desc[x//4]+x % 4] << x for x in range(32))
    tests = 0
    for C in (1, 2, 5, 11, 100):
        for m in (1000, 10000):
            u = (2*C-1)*m + 2*C + (2*C-1).bit_length() + ((m+2)**4-1).bit_length()
            for rem in range(2*C):
                n = 2*C*m+rem
                assert 4*C*max(u, C*m+1) <= (4*C-1)*n
            tests += 1
        # Fix a finite depth before choosing any particular input length.
        a = Fraction(4*C-1, 4*C)
        assert a**(16*C) < Fraction(1, 16)
        for depth in range(6):
            n, upper = 1 << 60, Fraction(1 << 60)
            for _ in range(depth):
                m = n//(2*C)
                n = max((2*C-1)*m + 2*C + (2*C-1).bit_length() + ((m+2)**4-1).bit_length(), C*m+1)
                upper *= a
            assert n <= upper
    assert tests == 10
    print("Recursion | 500 suffix reconstructions, 10 width checks, 30 fixed-depth checks")


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Use assertions, fatal warnings and disabled bytecode")
    assert os.sched_getaffinity(0) == {1} and os.environ.get("LEAN_NUM_THREADS") == "1"
    inventory()
    if sys.argv[1:] == ["--audit-controls"]:
        audit_controls()
        return
    assert len(sys.argv) == 1
    byte_controls()
    frozen_replay()
    rng = Random(1112303)
    code = sparse()
    field_bias()
    adaptive(code)
    hash_tests(rng)
    histories(rng)
    quadratic(rng)
    scales()
    lookup_tests(rng)
    library_tests()
    prefix_mass(rng)
    comparator()
    scalar_checks()
    reductions()
    literal()
    force(rng)
    projections(rng)
    mixed(rng)
    recursion(rng)
    print("PASS Track 111")


if __name__ == "__main__":
    main()
