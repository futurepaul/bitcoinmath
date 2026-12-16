"""Track 119 custody, finite checks and adversarial controls. Standard library only."""
import ast
import hashlib
import itertools
import math
import os
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
    raise RuntimeError("Use python3 -W error -B with assertions enabled")

SCRIPT = Path(__file__).absolute()
BASE = SCRIPT.parents[3]
TRACK = "sketches/frontier_tracks/track119_seam26a_wide_bypass_deg_kill_paired_mc_and_signed_margins/"
PAPER = "sketches/blueprints/seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/"
LIB = "RhoFloor/Frontier/"
AUDIT = TRACK + "Audit.lean"
MASTER = LIB + "Track119.lean"
VERIFIER = TRACK + "verify_track119.py"
PROBE = PAPER + "probe_seam26a.py"
ORDER = "Collision Credit Density Escape Exchange Filling Filter Grid History Margins Mass Plain Predict Rank Rates Scores Simulation Sparse Wide".split()
FROZEN = {
    PAPER + "SEAM_REPORT.md": "91b02fb35c198c9bbb8b6f8a152f04e24aed20d977affe58ca824f12aa741c81",
    PROBE: "ce43b1aa7ef965e1919a409cdc61858b91fa4acf78d227ec78677b802340b9b7",
}
PINS = {
    LIB + "Track119.lean": "b210658e049b96795f4985602cc4c21b77bdfb8617c1355fd5a293663692801d",
    LIB + "Track119Collision.lean": "ff67dc5be6d5d17ae826849073bcf069def8c13cddb1a85efa252d3967f3cfb0",
    LIB + "Track119Credit.lean": "5fc601043806436bc34a99e88deadb87e004499580db86b9b32c01894b5da7b7",
    LIB + "Track119Density.lean": "f8616da2c37b3397e29a21db6e631ac1c28575c397d1686a895da8bb3f3da05d",
    LIB + "Track119Escape.lean": "e43748b975946106e5113195168eec406fb02f15c8d810de7ac373153a0e388c",
    LIB + "Track119Exchange.lean": "b4f15987b1b42bcd727ae12824bc8472b51f050beef74cd825a071850b1555d5",
    LIB + "Track119Filling.lean": "fa8f04fd2210634478fbb7bf619170271a0027b425e7a574a3895022b3f6b0f2",
    LIB + "Track119Filter.lean": "0298c1a259c914068d46aaf13b85b65fcb39755d51abafc96644f5c893ad2323",
    LIB + "Track119Grid.lean": "cc96ac2fdf70c811fe7af93f5d68f3e82b51f4104839a59a528c92e772a46f55",
    LIB + "Track119History.lean": "dd51b6fdca25455ddfb2a68dda99ead6ed5db39e94669b8f2d54d52781aa0617",
    LIB + "Track119Margins.lean": "d9bedf9941d0d8ffad93ec3943932a4a0fc5e3a8ee6530a0bd72f294c1a57339",
    LIB + "Track119Mass.lean": "68ec0015ce097bc3f6886773a8a5d52f42396379552c5f73f41b9e6b32125c85",
    LIB + "Track119Plain.lean": "c68b65e0c699e17d6102f1cecfad72200d325e065d8878d17c5abec013638aac",
    LIB + "Track119Predict.lean": "1b7cd601451294b64832fea44dacf897cdb66a215e34d03acb62a6b1c20a463b",
    LIB + "Track119Rank.lean": "69e81be74fb1de6e5da4dab4752ff0381a99d80e998733c244d2e25b988c13cc",
    LIB + "Track119Rates.lean": "dc4e1c873cddd79dd4ff878a6496cbf75f66e772bbc1624fc12320adbb63979c",
    LIB + "Track119Scores.lean": "fba053a49391e9a2d16e13efb76a42ba46cf0ab063523453a7ecd9a4d526891a",
    LIB + "Track119Simulation.lean": "3f4652cf2d0543d76605f287481635e77c1a35b89fd2f442b797f6a9a9c3997a",
    LIB + "Track119Sparse.lean": "2a3526f9f40ba311cb4b4667c6629018cfea63c46dc37f673bc991df5ee51e1a",
    LIB + "Track119Wide.lean": "bf5ce0457d97265b8f40dff41e6ac3670ff9d8897d5d4223ccb65f17be48e37d",
    TRACK + "Audit.lean": "23517f03cc89f1702b612e83e8536d910df1dd1743c98173053ce0b6cc3eba96",
    TRACK + "TRACK119_BRIEF.md": "37aade6dbc0e7e30d2664725dddd57140c3c76d2d057172c6e48c45db4308078",
    TRACK + "TRACK119_LEAN_STATUS.md": "e45500fa13c9e9470994fd62e9d3e053886e20a3a3c996837d0377afb0652fc7",
    TRACK + "TRACK119_PROOF_DRAFT.md": "21082ed6ded4481ba75585a0dd1cdeb883bd863764e8d5cce05262d02113a1d7",
}
SELF = "3bb65bd3b5204e97e1cbb4dcb358439bb5d57afd419d6148303712a231ce018c"
CORE = "02cf4b8d71e6a536850690c57430b46421fc54438bcaa98d04461e6d83eeba29"

# Execution contract. Independently pinned even when SELF is renewed.
WRAP = tuple(("systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 "
              "taskset -c 1 env LEAN_NUM_THREADS=1").split())
STRICT = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true")
MODES = (STRICT, ("--run",), STRICT + ("--run",))
CANONICAL = (
    ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"),
    ("--run",),
    ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--run"),
)
PASS = b"""PASS 20 modules, 527 declarations (158 private)
PASS 203 ordered signatures, kernel types, body hashes and direct proofs
Closure 30455 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30370 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.", "#exit")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def clean(data):
    return all(token.encode() not in data.lower() for token in FORBIDDEN)


def regular(p):
    assert stat.S_ISREG(p.lstat().st_mode) and p.resolve(strict=True) == p, p


def directory(p):
    assert stat.S_ISDIR(p.lstat().st_mode) and p.resolve(strict=True) == p, p


def sibling(rel):
    m = re.fullmatch(LIB + r"Track([1-9][0-9]*)(?:[A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
    if m and int(m[1]) > 105 and not m[1].startswith("119"):
        return LIB + "Track" + m[1] + ".lean"
    return None


def header(data):
    start = b"module\n" + b"".join(
        b"public import RhoFloor.Frontier.Track119" + n.encode() + b"\n" for n in ORDER)
    tag = b"theorem track119_master_capstone :\n"
    return data.count(tag) == 1 and data.partition(tag)[0] == (
        start + b"@[expose] public section\nnamespace RhoFloor.Track119\n\n")


def normalized(data):
    line = rb'(?m)^SELF = "[0-9a-f]{64}"$'
    assert len(re.findall(line, data)) == 1
    return re.sub(line, b'SELF = "' + b"0"*64 + b'"', data)


def code_seal(data):
    contract = data.partition(b"ORDER =")[1] + data.partition(b"ORDER =")[2].partition(b'SELF = "')[0]
    assert digest(contract) == "1ef6be6fc3e9407ebfb829dcf206b589b24258c071dd877579c1dd9dd0853ede"
    marker = b"# Execution contract."
    assert data.count(marker) == 2
    assert digest(data.partition(marker)[2]) == CORE


def inventory(script=SCRIPT):
    base = script.parents[3]
    assert base.name == "rhofloor" and script == base / VERIFIER
    regular(script)
    for p in ("", LIB, TRACK, PAPER):
        directory(base / p)
    docs = {TRACK + p for p in ("Audit.lean", "verify_track119.py", "TRACK119_BRIEF.md",
                               "TRACK119_PROOF_DRAFT.md", "TRACK119_LEAN_STATUS.md")}
    modules = {LIB + "Track119" + p + ".lean" for p in ["", *ORDER]}
    assert len(modules) == 20 and len(PINS) == 24 and modules | docs == PINS.keys() | {VERIFIER}
    assert {p.relative_to(base).as_posix() for p in (base / TRACK).iterdir()} == docs
    prior, found = [], set()
    for p in sorted((base / LIB).rglob("*")):
        rel = p.relative_to(base).as_posix()
        if p.is_dir():
            directory(p)
            assert rel in {LIB + "Track" + x for x in ("28", "38", "43", "51")}
            continue
        regular(p)
        if rel in modules:
            found.add(rel)
            continue
        assert not p.name.startswith("Track119") and p.name not in {Path(x).name for x in docs}
        if other := sibling(rel):
            regular(base / other)
        else:
            prior.append(rel)
    assert found == modules
    assert digest("".join(x + "\n" for x in sorted(prior)).encode()) == (
        "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c")
    checked = []
    for rel, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():
        path = base / rel
        regular(path)
        data = path.read_bytes()
        assert data.endswith(b"\n") and len(data.splitlines()) < 1500, rel
        assert b"file" + b"://" not in data and b"/ho" + b"me/" not in data, rel
        if rel == VERIFIER:
            code_seal(data)
            assert data.count(b'SELF = "' + SELF.encode() + b'"') == 1
            data = normalized(data)
        assert digest(data) == pin, rel
        if rel.endswith(".lean"):
            assert clean(data)
        if rel == MASTER:
            assert header(data)
        checked.append(rel)
    assert checked == [*PINS, *FROZEN, VERIFIER] and len(set(checked)) == 27
    return "Inventory | 25 sealed additions, 2 frozen inputs, canonical master, clean paths"


def scoped(cmd, **kwargs):
    return subprocess.run([*WRAP, *cmd], cwd=BASE, capture_output=True, timeout=360, **kwargs)


@cache
def lean_path():
    p = scoped(("lake", "env", "printenv", "LEAN_PATH"))
    assert p.returncode == 0 and p.stdout.strip() and not p.stderr, p
    return p.stdout.decode().strip()


def run_lean(path, mode=STRICT, extra=()):
    env = dict(os.environ, LEAN_PATH=str(path.parent) + os.pathsep + lean_path())
    return scoped(("lean", *mode, *extra, str(path)), env=env)


def accepts(data, p):
    return clean(data) and digest(data) == PINS[AUDIT] and (
        p.returncode, p.stderr, p.stdout) == (0, b"", PASS)


def executed(procs, path):
    want = [(*WRAP, "lean", *flags, str(path)) for flags in CANONICAL]
    assert len(set(procs)) == len(procs) == 3 and procs == want


def strict():
    target = BASE / AUDIT
    data = target.read_bytes()
    ran = []
    for mode in MODES:
        p = run_lean(target, mode)
        assert accepts(data, p), p
        ran.append(tuple(p.args))
    executed(ran, target)
    print(PASS.decode(), end="")
    print("Audit | strict elaboration, plain run, strict run verified independently")


def rejects(action):
    try:
        action()
    except (AssertionError, OSError):
        return
    raise AssertionError("negative control accepted")


def audit_controls(root):
    src = (BASE / AUDIT).read_bytes()
    test = root / "Audit.lean"
    guest = {}
    compiled = []
    for name, visibility in (("Public", "public"), ("Private", "private")):
        module = root / (name + ".lean")
        module.write_text("module\n" + visibility +
                          " theorem RhoFloor.Track119.outside : True := True.intro\n")
        p = run_lean(module, extra=("-R", str(root), "-o", str(module.with_suffix(".olean"))))
        assert (p.returncode, p.stdout, p.stderr) == (0, b"", b""), p
        guest[name] = src.replace(b"import Lean\n", b"import Lean\nimport " + name.encode() + b"\n")
        compiled.append((name, visibility))
    assert compiled == [("Public", "public"), ("Private", "private")]
    row = next(x for x in src.splitlines(True) if b"RhoFloor.Track119.round_payment," in x)
    sig, typ, proof = re.findall(rb"\d+", row.split(b", ", 1)[1])
    main = b"def main : IO Unit := do"
    guard = b"run_cmd do\n  let some pos :="
    first = b"run_cmd do\n  if"
    assert all(src.count(k) == 1 for k in (row, main, guard, first))
    early = b"axiom stray : False\nset_option warningAsError false\n#exit\n"
    body = re.search(rb"hash body == (\d+)", src)[1]
    stamp = re.search(rb"let stamp : UInt64 := (\d+)", src)[1]
    mutants = {
        "public": (guest["Public"], b"Outside inventory RhoFloor.Track119.outside"),
        "private": (guest["Private"], b"Outside inventory _private.Private.0.RhoFloor.Track119.outside"),
        "assumption": (src.replace(main, b"axiom stray : False\n" + main), b"Unexpected local declaration stray"),
        "opaque": (src.replace(main, b"opaque stray : Nat := 0\n" + main), b"Unexpected local declaration stray"),
        "missing": (src.replace(row, b""), b"Signature inventory"),
        "signature": (src.replace(row, row.replace(sig, b"17")), b"Signature mismatch"),
        "type": (src.replace(row, row.replace(typ, b"13")), b"Kernel type"),
        "body": (src.replace(row, row.replace(proof, b"11")), b"Kernel type"),
        "master": (src.replace(b"hash body == " + body, b"hash body == 27"), b"Master changed"),
        "before-main": (src.replace(main, early + main), b"Unexpected early exit"),
        "before-guard": (src.replace(guard, early + guard), b"Unexpected early exit"),
        "interposed": (src.replace(guard, b"#check Nat\n" + guard), b"Interposed command"),
        "trailing": (src + b"#check Nat\n", b"Final body"),
        "seal": (src.replace(stamp, b"1"), b"Audit source seal"),
        "pre-guard": (src.replace(first, early + first), None),
        "dummy-main": (src.replace(first, b"def main : IO Unit := pure ()\n" + early + first), None),
    }
    families = ("public private assumption opaque missing signature type body master before-main "
                "before-guard interposed trailing seal pre-guard dummy-main").split()
    assert list(mutants) == families and len({digest(x) for x, _ in mutants.values()} | {digest(src)}) == 17
    positives, negatives, transcripts = [], [], []
    for mode in MODES:
        test.write_bytes(src)
        good = run_lean(test, mode)
        assert accepts(src, good), good
        positives.append(tuple(good.args))
        for name, (bad, reason) in mutants.items():
            test.write_bytes(bad)
            proc = run_lean(test, mode)
            if reason:
                assert proc.returncode and reason in proc.stdout + proc.stderr, (name, proc)
            else:
                assert b"PASS" not in proc.stdout and b"#exit" in bad
                assert proc.returncode == int("--run" in mode and name == "pre-guard"), (name, proc)
            assert not accepts(bad, proc) and not accepts(bad, good)
            assert not accepts(src, proc) and proc.stdout != PASS
            assert tuple(proc.args) == tuple(good.args)
            negatives.append((mode, name))
        for alt in (PASS[:-1], PASS+b"\n", PASS.replace(b"203", b"143"), PASS*2):
            assert not accepts(src, subprocess.CompletedProcess([], 0, alt, b""))
            transcripts.append((mode, digest(alt)))
    executed(positives, test)
    assert negatives == list(itertools.product(CANONICAL, families))
    assert len(transcripts) == len(set(transcripts)) == 12
    print("Audit controls | 3 positives, 48 Lean mutations, 12 transcript mutations")


PROBE_OUTPUT = "8e5a0073f6520d0b5c4e7a8951a5259434125a580761073078429e8aa2e589a6"
PROBE_RUN = r"""
import os, resource, runpy, sys, time
from pathlib import Path
resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
os.nice(10)
g = runpy.run_path(sys.argv[1], run_name="__main__")
paired = g["paired"]
assert paired(1, [(2, 2), (2, 4), (2, 4)], 5, 16, 16, True) == 0
assert g["S"]["per-history audits"] == 21582
# Recompute the two visibility counts from each actual exposure path.
leaves = []
def visit(tests, dead, processed):
    n = len(processed)
    if n < 3:
        for a, b, c in g["gate_step"](1, [(2, 2), (2, 4), (2, 4)], 5, n, tests, dead):
            visit(a, b, processed+[(c, a, b)])
        return
    def visible(i, row, t, d):
        basis = [r for r, _, fresh in t if fresh] + [1 << j for j in d if j < i]
        return int(row[2] is not None and g["reduce_row"](row[1] >> 2, basis) is not None)
    early = sum(visible(i, row, t, d) for i, (row, t, d) in enumerate(processed))
    late = sum(visible(i, row, tests, dead) for i, (row, _, _) in enumerate(processed))
    assert early <= late and len(tests) == 1
    leaves.append((tests[0][1], early, late))
visit([], [], [])
assert leaves == [(0, 1, 2), (1, 2, 3)]
Path(sys.argv[2]).write_text(str(time.process_time()))
"""


def check_probe(data, cpu):
    assert re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", cpu) and 0 < float(cpu) < math.inf
    assert digest(data) == PROBE_OUTPUT
    lines = data.splitlines(keepends=True)
    assert len(lines) == 15 and lines[-1] == b"26A all checks passed\n"
    assert lines[4] == b"structural restrictions 723\n"
    assert lines[7] == b"grid necessity, sufficiency and projection checks 47 48\n"
    checked = []
    for i, prefix, counts in (
        (1, b"joint masks passed", {"mask trials": 69575, "complete joint guess": 1048, "exchange rank": 297}),
        (2, b"circuits", {"per-history audits": 21581, "empty": 1, "all one": 4096,
                          "all two": 16384, "random": 1100, "both streams": 1740})):
        m = re.fullmatch(prefix + rb" Counter\((\{[^\n]+\})\)\n", lines[i])
        assert m
        record = ast.literal_eval(m[1].decode())
        assert counts.items() <= record.items() and all(type(v) is int for v in record.values())
        checked.append((i, prefix))
    assert checked == [(1, b"joint masks passed"), (2, b"circuits")]


def frozen(root):
    cpu = root / "cpu"
    proc = scoped(("python3", "-W", "error", "-B", "-c", PROBE_RUN, PROBE, str(cpu)))
    assert proc.returncode == 0 and not proc.stderr, proc
    measured = cpu.read_text()
    check_probe(proc.stdout, measured)
    print("Replay | frozen stdout SHA-256 matched, 21581 descriptions, paired witness 0, visibility 1/2 and 2/3")
    return proc.stdout, measured


# Each event stream is pinned independently of the source file checksum. It
# includes completed inner iterations, in order, with arguments and results.
def event(log, *values):
    log.update(repr(values).encode() + b"\n")


def sparse_case(log, normal, rhs):
    # A free last triple permits any fixed first triple. Otherwise a pivot
    # outside the first triple supplies its unique affine correction.
    pivot = (normal & ~7) or normal
    pivot &= -pivot
    free = 0 if normal & ~7 else 3
    assert pivot & normal and not (pivot & (7 << free))
    parity, points = 0, []
    for y in range(8):
        x = y << free
        x ^= pivot * (rhs ^ ((normal & x).bit_count() & 1))
        assert ((normal & x).bit_count() & 1) == rhs and ((x >> free) & 7) == y
        a, b, c, d, e, f = ((x >> i) & 1 for i in range(6))
        z0 = a & b
        z1 = z0 & (z0 ^ 1 ^ c)
        z2 = (z1 ^ d) & (z1 ^ e)
        z3 = z2 & (z2 ^ 1 ^ f)
        assert z1 == a*b*c and z3 == z2*f
        parity ^= z1 if not free else z3
        points.append(x)
        event(log, normal, rhs, y, x, z0, z1, z2, z3)
    assert parity == 1 and len(set(points)) == 8
    event(log, normal, rhs, pivot, free, tuple(points))


def obstruction(log):
    assert 2*10+1+((10+1)*11+20)//(10-8-1) == 162
    assert 121+162-(10-8)*(162-20) == -1
    assert (162-1)*(162-2)//2 == 12880
    seen = []
    for normal, rhs in itertools.product(range(1, 2048), (0, 1)):
        sparse_case(log, normal, rhs)
        seen.append((normal, rhs))
    assert seen == [(i//2+1, i%2) for i in range(4094)]
    for t in range(2, 21):
        m = (t-1)*(t-2)
        half = sum(math.comb(m, k) for k in range(m//2, m+1))
        assert 2*half == (1 << m) + math.comb(m, m//2) > 1 << m
        event(log, t, m, half)


def powers(log):
    eps, mu, nu = Q(48547, 10**6), Q(6193, 10**6), Q(148041, 10**5)
    delta, gamma = Q(1779, 20000), 1-eps*mu
    assert gamma == Q(999699348429, 10**12)
    assert 1/gamma-Q(100030074, 10**8) == Q(99447673127, 49984967421450000000) > 0
    b, z, t = (Q(x, 10**7) for x in (10107046, 9407620, 9961318))
    assert 1-b/2-b*b*(t+z)/4 == Q(963447133456899, 5*10**20) > 0
    assert b*(1+z) < 2
    for exponent, p, d, ceiling in (
        ((1+nu)*mu, 71, 4622, b), (-delta+(delta+eps)*mu, -265, 3008, z),
        (-(1-2*eps)*mu, -25, 4471, t)):
        assert exponent < Q(p, d) and Q(2)**p < ceiling**d
        event(log, exponent, p, d, ceiling)
    y = Q(507543, 10**6)
    assert y**1250*2**1223 > 1 and (1+y)**10000 < 2**5922 and (1+y*y)**10000 < 2**3307
    event(log, y, gamma)


def exchange_case(log, seed):
    rng = random.Random(260426 + seed)
    n, r = rng.randrange(1, 4), rng.randrange(1, 4)
    m = n+2*r
    perm = rng.sample(range(m), m)
    bias = rng.randrange(1 << m)
    y = Q(1, 2)
    actual = first = second = 0
    masks = []
    for mask in range(1 << m):
        x = mask ^ bias
        counts = []
        for group in (perm[:n], perm[n:n+r], perm[n+r:]):
            zeros = sum(not (x >> bit & 1) for bit in group)
            assert zeros == len(group) - (x & sum(1 << bit for bit in group)).bit_count()
            counts.append(zeros)
            event(log, seed, mask, tuple(group), zeros)
        c, i, j = counts
        z = c+i+j
        assert z == m-x.bit_count()
        first += y**(c+2*i)
        second += y**(c+2*j)
        actual += y**z
        for limit in range(m+2):
            a, b = c+2*i < limit, c+2*j < limit
            assert z >= limit or int(a)+int(b and not a) == 1
            event(log, seed, mask, limit, a, b)
        masks.append(mask)
        event(log, seed, mask, x, z)
    assert masks == list(range(2**m))
    assert actual <= first == second == (1+y)**n * (1+y*y)**r * 2**r
    event(log, seed, perm, bias, first, second, actual)


def exchanges(log):
    done = []
    for seed in range(48):
        exchange_case(log, seed)
        done.append(seed)
    assert done == list(range(48))


def intervals(log):
    for m in range(9):
        for a, b in itertools.product(range(m+1), repeat=2):
            lo, hi, radius = abs(a-b), min(a+b, 2*m-a-b), min(a, m-a, b, m-b)
            possible = set()
            for shared in range(max(0, a+b-m), min(a, b)+1):
                cells = m-a-b+shared, b-shared, a-shared, shared
                assert min(cells) >= 0 and sum(cells) == m
                possible.add(cells[1]+cells[2])
                event(log, m, a, b, shared, cells)
            assert possible == set(range(lo, hi+1, 2))
            assert hi-lo == 2*radius == m-max(abs(m-2*a), abs(m-2*b))
            event(log, m, a, b, lo, hi, radius)
        event(log, m)


def grid_rank(log):
    # Column labels (i,i) represent L_i and unordered off-diagonals M_ij.
    pivots = {}
    for i, k in itertools.combinations(range(4), 2):
        for j, l in itertools.combinations(range(4), 2):
            cells = (4*i+j, 4*k+l, 4*i+l, 4*k+j)
            targets = [-1]+[x for x in range(16) if x not in cells]
            assert len(targets) == 13
            for y in targets:
                row = {}
                for x, sign in zip(cells, (1, 1, -1, -1), strict=True):
                    key = (x, x) if y < 0 else (min(x, y), max(x, y))
                    assert key not in row and x != y
                    row[key] = Q(sign)
                    event(log, cells, y, x, key, sign)
                while row:
                    col = min(row)
                    v = row[col]
                    if col not in pivots:
                        pivots[col] = {idx: a/v for idx, a in row.items()}
                        assert pivots[col][col] == 1
                        event(log, cells, y, col, v, "new")
                        break
                    row = {idx: q for idx in row.keys() | pivots[col].keys()
                           if (q := row.get(idx, 0)-v*pivots[col].get(idx, 0))}
                    assert not row or min(row) > col
                    event(log, cells, y, col, v, "reduce")
                event(log, cells, y, len(pivots))
            event(log, cells, targets)
        event(log, i, k)
    assert len(pivots) == 101 == 136-7-28


def escapes(log):
    for n in (7, 8):
        light = sum(1 << w for w in range(1 << n) if w.bit_count() in (1, 2))
        assert light.bit_count() == n*(n+1)//2
        hits = {}
        for u in range(1, 1 << n):
            row = 0
            for w in range(1 << n):
                bit = (u & w).bit_count() & 1
                row |= bit << w
                assert (row >> w) == bit
                event(log, n, u, w, bit)
            assert row.bit_count() == 1 << (n-1)
            hits[u] = row
            event(log, n, u, row)
        assert list(hits) == list(range(1, 2**n))
        for u, v in itertools.combinations(hits, 2):
            both = hits[u] & hits[v]
            assert both.bit_count() == 1 << (n-2)
            assert both & light and both & ~light
            event(log, n, u, v, both)
        event(log, n, light)


SUITES = ("obstruction", "powers", "exchanges", "intervals", "grid_rank", "escapes")
LEDGERS = {'obstruction': 'c9dbc8a005c09aec1348136fb7a4a9de83ff73e0c72a0543a712726147521f86', 'powers': '1758f1b482d2667d7816920e03bcabe803c9386ed122a30b2cde816e8b30b44a', 'exchanges': '4e01a7c4d6dffc6af31c14cf968ca9d5465de872b3d90c8e13b5c95d5b8e98a8', 'intervals': '316b228e76eb76cc935caf4cb5f743245c99166ab2e39878e61c123139882a7f', 'grid_rank': '7405918c98636f425963fc02657bcb08a9adbad8262ba40e43a4314a11beb0b7', 'escapes': '05586e46b53a9f812b0f98f35f2b682f37137927f324a989cdaf25b81a93c35b'}


def finite():
    done = []
    for name in SUITES:
        log = hashlib.sha256()
        globals()[name](log)
        assert log.hexdigest() == LEDGERS[name], name
        done.append(name)
    assert done == ["obstruction", "powers", "exchanges", "intervals", "grid_rank", "escapes"]
    print("Finite | 4094 hyperplanes, 48 exchange seeds, exact powers, bins 0..8, grid rank 101, escapes 7/8")


def reseal(data):
    zero = normalized(data)
    return zero.replace(b'SELF = "' + b"0"*64 + b'"', b'SELF = "' + digest(zero).encode() + b'"')


def loop_controls():
    data = SCRIPT.read_bytes()
    functions = {"sparse_case": "obstruction", "exchange_case": "exchanges"}
    expected = {
        "obstruction": 2, "sparse_case": 1, "powers": 1, "exchanges": 1, "exchange_case": 3,
        "intervals": 3, "grid_rank": 5, "escapes": 4,
    }
    nodes = [f for f in ast.parse(data).body if isinstance(f, ast.FunctionDef) and f.name in expected]
    source = data.decode().splitlines(keepends=True)
    mutated_digests, records = [], []
    for f in nodes:
        cases = sorted((x for x in ast.walk(f) if isinstance(x, (ast.For, ast.While))), key=lambda x: x.lineno)
        for index, loop in enumerate(cases):
            line = source[loop.lineno-1]
            target = loop.iter if isinstance(loop, ast.For) else loop.test
            assert target.lineno == loop.lineno
            edit = line[:target.col_offset] + ("range(0)" if isinstance(loop, ast.For) else "False")
            edit += source[target.end_lineno-1][target.end_col_offset:]
            changed = source.copy()
            changed[loop.lineno-1:target.end_lineno] = [edit]
            mutant = reseal("".join(changed).encode())
            rejects(lambda: code_seal(mutant))
            ns = dict(__name__="control", __file__=str(SCRIPT))
            exec(compile(mutant, "<loop-control>", "exec"), ns)
            key = functions.get(f.name, f.name)
            log = hashlib.sha256()
            try:
                ns[key](log)
            except (AssertionError, ValueError):
                pass
            else:
                assert log.hexdigest() != LEDGERS[key], (f.name, index)
            records.append((f.name, index))
            mutated_digests.append(digest(mutant))
    assert sorted(records) == sorted((f, n) for f, count in expected.items() for n in range(count))
    assert len(mutated_digests) == len(set(mutated_digests)) == sum(expected.values()) == 20
    aliases = []
    for a, b, name in (
        (b"exchange_case(log, seed)\n", b"exchange_case(log, seed % 47)\n", "exchanges"),
        (b"random.Random(260426 + seed)\n", b"random.Random(260426 + seed % 47)\n", "exchanges"),
        (b"        x = mask ^ bias\n", b"        x = (mask % ((1 << m)-1)) ^ bias\n", "exchanges"),
        (b"sparse_case(log, normal, rhs)\n", b"sparse_case(log, normal, 0)\n", "obstruction")):
        assert data.count(a) == 1
        mutant = reseal(data.replace(a, b))
        rejects(lambda: code_seal(mutant))
        ns = dict(__name__="control", __file__=str(SCRIPT))
        exec(compile(mutant, "<identity-control>", "exec"), ns)
        log = hashlib.sha256()
        try:
            ns[name](log)
        except AssertionError:
            pass
        else:
            assert log.hexdigest() != LEDGERS[name]
        aliases.append(digest(mutant))
    assert len(aliases) == 4 and len(set(aliases + mutated_digests)) == 24
    alternate = []
    for a, b in (
        (b'("Private", "private")', b'("Private", "public")'),
        (b"for mode in MODES:", b"for mode in MODES[:1]:"),
        (b"for rel, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():", b"for rel, pin in ():"),
        (b"for name in SUITES:", b"for name in ():" )):
        assert a in data
        mutant = reseal(data.replace(a, b))
        rejects(lambda: code_seal(mutant))
        alternate.append(digest(mutant))
    assert len(set(alternate)) == len(alternate) == 4
    print("Execution controls | 20 distinct empty loops, 4 aliased inputs, 4 altered contracts rejected")


def disk_controls(root):
    host = root / "checkout"
    base = host / "rhofloor"
    script = base / VERIFIER
    shutil.copytree(BASE / LIB, base / LIB)
    shutil.copytree(BASE / TRACK, base / TRACK)
    shutil.copytree(BASE / PAPER, base / PAPER)
    assert inventory(script) == inventory()
    # Exercise paths above and below the package plus every sealed file.
    tests = [host, base, base/"RhoFloor", base/LIB, base/"sketches", base/"sketches/frontier_tracks",
             base/TRACK, base/"sketches/blueprints", base/PAPER]
    tests.extend(base/p for p in (list(PINS)+list(FROZEN)+[VERIFIER]))
    desired = {host, base, base/"RhoFloor", base/"RhoFloor/Frontier", base/"sketches",
               base/"sketches/frontier_tracks", script.parent, base/"sketches/blueprints",
               (base/PROBE).parent, script, base/PROBE, base/PAPER/"SEAM_REPORT.md"}
    desired.update(base/LIB/("Track119"+n+".lean") for n in ["", *ORDER])
    desired.update(script.parent/name for name in ("Audit.lean", "TRACK119_LEAN_STATUS.md",
                                                    "TRACK119_PROOF_DRAFT.md", "TRACK119_BRIEF.md"))
    done = []
    for target in tests:
        stash = root / "original"
        target.rename(stash)
        target.symlink_to(stash)
        try:
            rejects(lambda: inventory(script))
            done.append(target)
        finally:
            target.unlink()
            stash.rename(target)
    assert len(done) == len(set(done)) == 36 and set(done) == desired
    reserved = []
    for name in ("Track1190.lean", "Track1190Payload.lean", "Track119Extra.lean",
                 "Track119.lean.bak", "Track119", "Track1198.lean", "Track1190Helper.lean"):
        item = base / LIB / name
        assert not item.exists()
        item.write_text("module\n")
        assert sibling(LIB + name) is None
        rejects(lambda: inventory(script))
        item.unlink()
        reserved.append(name)
    assert len(reserved) == 7 and set(reserved) == {
        "Track119.lean.bak", "Track119", "Track1198.lean", "Track1190.lean", "Track1190Payload.lean",
        "Track1190Helper.lean", "Track119Extra.lean"}
    siblings = []
    for n in (*range(109, 119), 120, 130, 203):
        main = base / LIB / f"Track{n}.lean"
        helper = base / LIB / f"Track{n}ControlTest.lean"
        if not main.exists():
            main.write_text("module\n")
        assert not helper.exists()
        helper.write_text("module\n")
        assert sibling(helper.relative_to(base).as_posix()) == main.relative_to(base).as_posix()
        inventory(script)
        helper.unlink()
        siblings.append(n)
    assert len(siblings) == 13 and set(siblings) == {109,110,111,112,113,114,115,116,117,118,120,130,203}
    orphan = base / LIB / "Track893864Test.lean"
    orphan.write_text("module\n")
    rejects(lambda: inventory(script))
    orphan.unlink()
    extra = script.parent / "shadow"
    extra.mkdir()
    rejects(lambda: inventory(script))
    extra.rmdir()
    corrupt = []
    for rel in [*PINS, *FROZEN, VERIFIER]:
        p = base / rel
        data = p.read_bytes()
        p.write_bytes(data+b" \n")
        rejects(lambda: inventory(script))
        p.write_bytes(data)
        corrupt.append(rel)
    assert len(set(corrupt)) == len(corrupt) == 27
    master = (base / MASTER).read_bytes()
    assert header(master)
    assert not header(master.replace(b"Track119Wide", b"Track119Credit", 1))
    assert not header(master.replace(b"module\n", b"module\n-- more\n"))
    inventory(script)
    print("Disk controls | 36 symlinks, 7 reserved names, 13 sibling tracks, 27 byte changes, orphan and extra")


def replay_controls(data, cpu):
    done = []
    for bad in ("0", "0.0", "-1", "nan", "inf", "1e500", "9"*400, "0."+"0"*500+"1"):
        rejects(lambda: check_probe(data, bad))
        done.append(bad)
    assert len(done) == len(set(done)) == 8
    edits = []
    for s in (data[:-1], data+b"\n", data.replace(b"21581", b"21580"), data.replace(b"1048", b"1047")):
        rejects(lambda: check_probe(s, cpu))
        edits.append(digest(s))
    assert len(set(edits)) == len(edits) == 4
    path = BASE / AUDIT
    calls = [(*WRAP, "lean", *flags, str(path)) for flags in CANONICAL]
    executed(calls, path)
    failed = []
    for altered in (calls[:1], calls[:2], calls[1:], calls[::-1], [calls[0]]*3, calls+calls[:1]):
        rejects(lambda: executed(altered, path))
        failed.append(tuple(altered))
    assert len(set(failed)) == len(failed) == 6
    print("Replay controls | 8 CPU values, 4 stdout mutations, 6 noncanonical command lists rejected")


def main():
    assert sys.argv[1:] in ([], ["--audit-controls"])
    controls = bool(sys.argv[1:])
    print(inventory())
    finite()
    with tempfile.TemporaryDirectory(prefix="track119-") as folder:
        root = Path(folder)
        data, cpu = frozen(root)
        if controls:
            replay_controls(data, cpu)
            loop_controls()
            disk_controls(root)
            audit_controls(root)
        else:
            strict()
    assert not root.exists()
    print("PASS Track 119" + (" audit controls" if controls else ""))


if __name__ == "__main__":
    main()
