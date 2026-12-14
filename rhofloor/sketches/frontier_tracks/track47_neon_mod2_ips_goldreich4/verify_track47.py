#!/usr/bin/env python3
"""Run from any directory with taskset -c 4 python3 -W error -B verify_track47.py."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
STATUS = FRONT / "TRACK47_LEAN_STATUS.md"
PARTS = ("ExtRoABP", "Mod2SliceRank", "Mod3Ext", "Maj5PC", "")
FILES = [FRONT / f"Track47{p}.lean" for p in PARTS]
BASE = "88c0540e3e2f77179b47e85f8a57aa75214fdee1"
PREFIX = "RhoFloor.Frontier.Track47."
WRAP = ("systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 "
        "taskset -c 4 env LEAN_NUM_THREADS=1").split()
BAN = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
       "extern ", "maxheartbeats", "maxrecdepth", "linter.")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLOSURE = "68db4db302221e13a4be6f3ffe93a084310215864036dfdcface29ff3c68c2ac"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT.parent)


def wrapped(*args, source=None):
    r = subprocess.run(WRAP + list(args), cwd=ROOT, input=source,
                       capture_output=True, text=True)
    if r.returncode or re.search(r"(?i)warning:|error:", r.stdout + r.stderr):
        raise RuntimeError(r.stderr + r.stdout)
    return r.stdout


def inventory():
    rows = []
    members = []
    sizes = []
    for path in FILES:
        text = path.read_text()
        assert text.endswith("\n") and all(t not in text.lower() for t in BAN), path
        lines = text.splitlines()
        assert len(lines) < (300 if path == FILES[-1] else 4500)
        count = len(rows)
        group = None
        for i, line in enumerate(lines, 1):
            decl = re.match(r"^(theorem|lemma|def|abbrev|structure|inductive) ([^\s({:]+)", line)
            if decl:
                kind, name = decl.groups()
                rows.append((path.name, i, kind, name))
                if kind in ("inductive", "structure"):
                    group = (kind, name)
                    if kind == "structure":
                        members.append((path.name, i, "constructor", name + ".mk"))
            elif not line.strip():
                group = None
            elif group and group[0] == "inductive" and line.startswith("  | "):
                members.append((path.name, i, "constructor", group[1] + "." + line.split()[1]))
            elif group and group[0] == "structure" and re.match(r"^  \w+ :", line):
                members.append((path.name, i, "field", group[1] + "." + line.split()[0]))
        sizes.append((path.name, len(lines), len(rows) - count))
    names = [r[3] for r in rows + members]
    assert len(set(names)) == len(names)
    return rows, members, sizes


def report(sizes):
    return "\n".join(f"{f} | {n} lines | {p} public" for f, n, p in sizes)


def anchors(rows):
    return "\n".join(f"| `{kind}` | `{name}` | [L{i}]({path}#L{i}) |"
                     for path, i, kind, name in rows)


def audit(rows):
    code = "import RhoFloor.Frontier.Track47\n"
    code += "".join(f"#print axioms {PREFIX}{name}\n" for _, _, _, name in rows)
    code += ('run_cmd do\n  for n in (← Lean.getEnv).header.moduleNames do\n'
             '    IO.println s!"MODULE {n}"\n')
    out = wrapped("lake", "env", "lean", "-DwarningAsError=true", "--stdin", source=code)
    modules = sorted(line[7:] for line in out.splitlines() if line.startswith("MODULE "))
    transcript = "\n".join(line for line in out.splitlines() if not line.startswith("MODULE "))
    assert sha256(("".join(n + "\n" for n in modules)).encode()).hexdigest() == CLOSURE
    parsed = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                        transcript)
    assert [n for n, _ in parsed] == [PREFIX + r[3] for r in rows], transcript
    for n, ax in parsed:
        assert not ax or {a.strip() for a in ax.split(",")} <= ALLOWED, (n, ax)
    return transcript, modules


def imports(modules):
    counts = Counter(n.split(".")[0] for n in modules)
    return ("\n".join(n for n in modules if n.startswith("RhoFloor.")) + "\n\n" +
            "\n".join(f"{k} {v}" for k, v in sorted(counts.items())) +
            f"\nTotal {len(modules)}\nSHA256 {CLOSURE}")


def rank(rows, p):
    a = [[x % p for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            c = inv * a[i][j] % p
            a[i] = [(u - c*v) % p for u, v in zip(a[i], a[r])]
        r += 1
    return r


def cuts():
    for t in (1, 2, 3):
        def value(a, b, pure):
            z = [(a[2*j]*b[2*j+1] if pure else
                  (a[2*j]+b[2*j])*(a[2*j+1]+b[2*j+1])) for j in range(t)]
            return prod(v+1 for v in z)
        bits = list(product(range(2), repeat=2*t))
        for pure in (True, False):
            assert rank([[value(a, b, pure) for b in bits] for a in bits], 67) == (2 if pure else 4)**t
    assert [i for i in range(16) if i % 31 == 5] == [5]
    # Equality on three two-bit labels is one product of affine F2 forms.
    labels = list(product(range(2), repeat=2))[:3]
    eq = lambda x, y: prod(1 ^ a ^ b for a, b in zip(x, y))
    subsets = [set(c) for k in range(1, 4) for c in combinations(labels, k)]
    assert max(len(A)*len(B) for A in subsets for B in subsets
               if len({eq(x, y) for x in A for y in B}) == 1) == 2
    # Affine-summand counterexample over F3: z = (a0+b0)(a1+b1)+a2+b2, z^2 has rank 10 > (d+1)^2 = 9.
    pts = [t for t in product(range(3), repeat=3) if sum(t) <= 2]
    assert len(pts) == 10
    assert rank([[((a[0]+b[0])*(a[1]+b[1])+a[2]+b[2])**2 for b in pts] for a in pts], 3) == 10
    return "Cuts | sharp ranks 4,16,64 and 2,4,8 | affine fiber 1/16 | rectangle area control 2/9 | F3 summand rank 10>9"


def spaces4():
    # Generate actual subspaces, independent of any echelon basis choice.
    spaces = {frozenset({0})}
    for v in range(1, 16):
        spaces |= {s | {u ^ v for u in s} for s in spaces}
    return [(s, len(s).bit_length()-1) for s in spaces]


def tensors():
    triples = list(product(range(2), repeat=3))
    y = sum((sum(t) % 2) << i for i, t in enumerate(triples))
    # Explicit rank-2 decomposition over Q (upper bound CP_Q <= 2) and nonzero 2x2 slice det (lower bound CP_Q >= 2).
    for i, t in enumerate(triples):
        assert Fraction(1 - prod((-1)**u for u in t), 2) == (y >> i & 1)
    slice0 = [[(a + b) % 2 for b in range(2)] for a in range(2)]
    assert slice0[0][0] * slice0[1][1] - slice0[0][1] * slice0[1][0] == -1
    cp = {sum(prod(a >> k & 1 for a, k in zip(abc, t)) << i for i, t in enumerate(triples))
          for abc in product(range(1, 4), repeat=3)}
    sums = {a ^ b for a in cp for b in cp}
    assert len(cp) == 27 and y not in cp | sums and any(y ^ a in sums for a in cp)
    spaces = spaces4()
    assert len(spaces) == 67
    tests = 0
    for (a, i), (b, j), (c, k) in product(spaces, repeat=3):
        if i+j+k <= 8:
            continue
        assert any((x & y & z).bit_count() % 2 for x in a for y in b for z in c)
        tests += 1
    for d in (4, 6):
        # Nontrivial rational rows with even denominators and independent residues.
        rows = [[Fraction(2*int(j == i) + (j == i+1), 2**(i+1)) for j in range(d)]
                for i in range(d-2)]
        rows = [[int(x * 2**(i+1)) for x in row] for i, row in enumerate(rows)]
        assert rank(rows, 2) == d-2
        for row in rows:
            for shift in (0, 10**30):
                v = sum(row[i]*row[j]*row[k]*(int(i == j == k) + 2*(shift + i*j - k))
                        for i, j, k in product(range(d), repeat=3))
                assert v % 2
    return f"Tensors | CP 2 vs 3 | d=4 diagonal {tests} subspace triples | odd ghost contractions"


def degree(table):
    a = table.copy()
    for i in range((len(a)-1).bit_length()):
        for j in range(len(a)):
            if j & 1 << i:
                a[j] ^= a[j ^ (1 << i)]
    return max((i.bit_count() for i, v in enumerate(a) if v), default=0)


def tseitin():
    edges = list(combinations(range(4), 2))
    flows = [z for z in product(range(3), repeat=6)
             if all(sum(a*((v == i)-(v == j)) for a, (i, j) in zip(z, edges)) % 3 == 0
                    for v in (1, 2, 3))]
    assert len(flows) == 27
    W = [sum((a == b) << (2*i+b-1) for i, a in enumerate(z) for b in (1, 2)) for z in flows]
    def gates(x):
        a = (x & 67).bit_count() % 2
        b = (x & 276).bit_count() % 2
        u = a & b
        v = (u ^ ((x & 8).bit_count() % 2)) & (b ^ ((x & 32).bit_count() % 2))
        return u, v, (v & ((x & 128).bit_count() % 2)) ^ u
    sizes = [len(W)]
    for step, mask in enumerate((67, 276, 8, 32, 128), 1):
        parts = [[x for x in W if (x & mask).bit_count() % 2 == b] for b in (0, 1)]
        W, = [s for s in parts if len(s) % 2]
        sizes.append(len(W))
        if step == 2:
            assert len({gates(x)[0] for x in W}) == 1
        elif step == 4:
            assert len({gates(x)[:2] for x in W}) == 1
    assert sizes == [27, 15, 9, 7, 5, 3]
    assert {gates(x) for x in W} == {(1, 1, 1)}
    for subset in range(8):
        values = [prod(g for i, g in enumerate(gates(x)) if subset >> i & 1) for x in range(512)]
        assert degree(values) <= subset.bit_count()+3
    return "Tseitin | K4 defect fiber 27->15->9->7->5->3 | odd adaptive pinning (1,1,1) | three-gate ANF degree"


def binary_rank(rows):
    basis = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def binary_rank_and_kernel(rows, ncols):
    """Return (rank, nonzero_kernel_vector) over GF(2) for rows of bit-width ncols."""
    pivots = {}
    for v in rows:
        while v:
            bit = v.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    # Back-substitute pivots into RREF so each free column immediately defines a kernel vector.
    for bit in sorted(pivots):
        for high in list(pivots):
            if high > bit and (pivots[high] >> bit) & 1:
                pivots[high] ^= pivots[bit]
    free = next(c for c in range(ncols) if c not in pivots)
    ker = 1 << free
    for bit, row in pivots.items():
        if (row >> free) & 1:
            ker |= 1 << bit
    return len(pivots), ker


def majority_controls():
    def evaluations(k, d):
        mons = [m for m in range(1 << k) if m.bit_count() <= d]
        return [sum((x & m == m) << i for i, m in enumerate(mons)) for x in range(1 << k)]
    q4 = evaluations(4, 2)
    hist = {}
    for half in combinations(q4, 8):
        rk, ker = binary_rank_and_kernel(half, 11)
        assert ker != 0 and all((row & ker).bit_count() % 2 == 0 for row in half)
        hist[rk] = hist.get(rk, 0) + 1
    assert hist == {7: 30, 8: 12840}
    for k, d, fn in [(4, 2, lambda x: (x & 3).bit_count() % 2 ^ int(x & 12 == 12)),
                     (5, 3, lambda x: int(x.bit_count() >= 3))]:
        for target in (0, 1):
            for u in (d-1, d):
                rows = evaluations(k, u)
                vals = [a for x, a in enumerate(rows) if fn(x) == target]
                assert len(vals) == 1 << (k-1)
                assert (binary_rank(vals) < max(rows).bit_length()) == (u == d)
    pins = (31, 481)  # {0,1,2,3,4} and {0,5,6,7,8}
    nbr = (0, *pins, 511)
    assert all(4*w.bit_count() >= 15*u.bit_count() for u, w in enumerate(nbr))
    cube = range(512)
    cl = [min(range(4), key=lambda u: (8*(nbr[u] & ~s).bit_count() - 29*u.bit_count(),
                                      -u.bit_count())) for s in cube]
    order = sorted(cube, key=lambda i: (i.bit_count(), i))
    shifts = 0
    for target in range(4):
        normal = []
        for u in range(4):
            sols = [x for x in cube if all(((x & pin).bit_count() >= 3) == bool(target >> i & 1)
                                           for i, pin in enumerate(pins) if u >> i & 1)]
            basis = {}
            rem = {}
            for mon in order:
                r = sum((x & mon == mon) << j for j, x in enumerate(sols))
                out = 0
                while r:
                    key = r.bit_length()
                    if key not in basis:
                        basis[key] = (r, out ^ (1 << mon))
                        out = 1 << mon
                        break
                    b, w = basis[key]
                    r ^= b
                    out ^= w
                rem[mon] = out
            normal.append(rem)
        R = [normal[cl[m]][m] for m in cube]
        assert R[0] == 1
        for s in cube:
            V = s | nbr[cl[s]]
            for t in cube:
                if not t & ~V:
                    assert not cl[t] & ~cl[s]
                    assert R[t] == normal[cl[s]][t]
            for j in range(9):
                r, v = R[s], 0
                while r:
                    bit = r & -r
                    v ^= R[(bit.bit_length()-1) | (1 << j)]
                    r ^= bit
                assert v == R[s | (1 << j)]
                shifts += 1
            for i, pin in enumerate(pins):
                ans = R[s] if target >> i & 1 else 0
                for t in cube:
                    if not t & ~pin and t.bit_count() in (3, 4):
                        ans ^= R[s | t]
                assert ans == 0
    return (f"Majority | all 12870 balanced four-bit fibers (rank 7:30, 8:12840; explicit kernels) | "
            f"AI 2 and 3 | {shifts} multiplication and 4096 pin checks")


def check():
    assert "error" in sys.warnoptions and sys.dont_write_bytecode and __debug__
    assert os.sched_getaffinity(0) == {4}, "use taskset -c 4"
    assert set(FRONT.glob("Track47*.lean")) == set(FILES)
    for name in ("SKETCH.md", "WISH_PROOFS.md", "probe_track47.py"):
        path = HERE / name
        assert path.read_bytes() == git("show", f"{BASE}:{path.relative_to(ROOT.parent)}")
    outputs = FILES + [STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md", Path(__file__)]
    token = b"file:" + b"//"
    assert all(token not in p.read_bytes().lower() for p in outputs)
    diff = git("diff", "--no-color", BASE, "--", "*.lean", "*.md", "*.py")
    assert not any(token in line.lower() for line in diff.splitlines() if line.startswith(b"+"))
    git("diff", "--check", BASE)
    rows, extra, sizes = inventory()
    cap = re.findall(r"@(\w+)", FILES[-1].read_text().split("exact ⟨", 1)[1])
    brief = (HERE / "BRIEF.md").read_text()
    assert len(cap) == len(set(cap)) == 33
    assert re.findall(r"^\| \d+ \| `(\w+)`", brief, re.M) == cap
    assert set(cap) <= {name for _, _, kind, name in rows if kind == "theorem"}
    doc = STATUS.read_text()
    assert report(sizes) in doc and anchors(rows) in doc and anchors(extra) in doc
    assert len(re.findall(r"\[L\d+\]\(Track47", doc)) == len(rows) + len(extra)
    wrapped("lake", "build", "RhoFloor.Frontier.Track47")
    for path in FILES:
        assert not wrapped("lake", "env", "lean", "-DwarningAsError=true", str(path.relative_to(ROOT)))
    transcript, modules = audit(rows + extra)
    assert f"```text\n{transcript}\n```" in doc
    assert f"```text\n{imports(modules)}\n```" in doc
    results = [
        "Track 47 | core 4 | five strict compilations | unchanged Stage 1 | clean patch",
        report(sizes),
        f"Capstone {len(cap)} conjuncts | {len(rows)} public declarations + {len(extra)} members",
        f"Imports {len(modules)} pinned | exact anchors and live axiom transcript verified",
        cuts(), tensors(), tseitin(), majority_controls(),
        "PASS"
    ]
    return "\n".join(results)


if __name__ == "__main__":
    output = check()
    assert f"```text\n{output}\n```" in STATUS.read_text()
    print(output)
