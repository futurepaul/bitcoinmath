#!/usr/bin/env python3
"""Exact independent checks for Track 52. The standard library suffices."""

import ast
import hashlib
import io
import itertools as it
import re
import subprocess
import sys
from contextlib import redirect_stdout
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT / "RhoFloor" / "Frontier"
PREFIX = "RhoFloor.Frontier.Track52."
MODULES = sorted(SRC.glob("Track52*.lean"))
FILES = {p.name: p.read_text(encoding="utf-8") for p in MODULES}
DECL = re.compile(r"^(?:@\[[^]]+\] )?(abbrev|def|instance|lemma|theorem) ([\w.']+)")


def declarations():
    result = {}
    for name, source in FILES.items():
        nested = ""
        for line_no, line in enumerate(source.splitlines(), 1):
            if line.startswith("namespace ") and not line.startswith("namespace RhoFloor"):
                nested = line.split()[1] + "."
            if line.startswith("end "):
                nested = ""
            if match := DECL.match(line):
                key = nested + match[2]
                assert key not in result, key
                result[key] = (name, line_no, match[1])
    return result


DECLS = declarations()


def audit_input():
    print("import RhoFloor.Frontier.Track52")
    for name in DECLS:
        print(f"#print axioms {PREFIX}{name}")


def mul4(x, y):
    # Low bit is the constant term. Reduce t^2 to t+1.
    a, b, c, d = x & 1, x >> 1, y & 1, y >> 1
    return (a*c ^ b*d) | ((a*d ^ b*c ^ b*d) << 1)


def mul16(x, y):
    # t^2 = t+omega over the four-element field.
    a, b, c, d = x & 3, x >> 2, y & 3, y >> 2
    bd = mul4(b, d)
    return (mul4(a, c) ^ mul4(2, bd)) | ((mul4(a, d) ^ mul4(b, c) ^ bd) << 2)


def psi(x):
    return 1 if x < 2 else -1


def emul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c-b*d


def fields():
    for size, mul in [(4, mul4), (16, mul16)]:
        for a in range(1, size):
            assert {mul(a, x) for x in range(size)} == set(range(size))
        for x, y, z in it.product(range(size), repeat=3):
            assert mul(x, mul(y, z)) == mul(mul(x, y), z)
            assert mul(x, y ^ z) == mul(x, y) ^ mul(x, z)
    for x, y in it.product(range(4), repeat=2):
        assert psi(x ^ y) == psi(x) * psi(y)
        assert mul16(x, y) == mul4(x, y)
        # The two columns of the multiplication matrix are encoded as bit pairs.
        a, b = x & 1, x >> 1
        cols = (x, b | ((a ^ b) << 1))
        assert cols[0] == x == ((cols[1] >> 1) ^ (cols[1] & 1)) + 2*(cols[1] & 1)
        assert (cols[0] if y & 1 else 0) ^ (cols[1] if y & 2 else 0) == mul4(x, y)
        assert int(bool(x)) + int(bool(y)) <= x.bit_count() + y.bit_count()
    omega = (1, 2, 3)
    for x in range(4):
        assert sum(psi(mul4(e, x)) for e in omega) == (3 if x == 0 else -1)
    tr = []
    for x in range(16):
        y, total = x, 0
        for _ in range(4):
            total ^= y
            y = mul16(y, y)
        assert y == x and total in (0, 1)
        tr.append(total)
    assert tr[:4] == [0]*4 and sum(tr) == 8
    assert sum((-1)**tr[x] for x in omega) == 3
    roots = [(1, 0), (0, 1), (-1, -1)]
    coeff = [Q(-1, 3), Q(2, 3), Q(2, 3)]
    for u, v in it.product(range(3), repeat=2):
        assert mul4(omega[u], omega[v]) == omega[(u+v) % 3]
        assert emul(roots[u], roots[v]) == roots[(u+v) % 3]
        a, b = emul((coeff[u], 0), roots[v])
        assert emul((a, b), (a-b, -b)) == (Q(4 if u else 1, 9), 0)
        z = tuple(sum(coeff[i]*roots[i*v % 3][j] for i in range(3)) for j in range(2))
        assert z == (psi(omega[v]), 0)
    print("A1 / N52.A1  F4, both lift columns, exact Eisenstein DFT, weights 1:4:4, F16 trace OK")


def mean(xs):
    return Q(sum(xs), len(xs))


def inequalities():
    xs = [Q(a, 5) for a in range(-8, 9)]
    for q in range(1, 9):
        k = 2*q
        for x, y in it.product(xs, repeat=2):
            assert y**k + k*y**(k-1)*(x-y) <= x**k
        for i in range(1, len(xs)+1):
            assert mean(xs[:i])**k <= mean([x**k for x in xs[:i]])
    # Complete k=1, m=3 frame space, including every phase.
    space = list(it.product(range(3), repeat=3))
    probes = list(it.product(space[1:], range(3)))
    vecs = [tuple(psi((e+sum(a*b for a, b in zip(x, y))) % 3+1)
                  for x in space) for y, e in probes]

    def inner(v, w):
        return Q(sum(a*b for a, b in zip(v, w)), len(v))

    gram = [[inner(v, w) for w in vecs] for v in vecs]
    for (y, _), row in zip(probes, gram):
        line = {y, tuple(-a % 3 for a in y)}
        hits = [z in line for z, _ in probes]
        assert mean(hits) <= Q(1, 3)
        assert all(abs(x) <= Q(4, 9)**(1-hit) for x, hit in zip(row, hits))
        assert mean([x*x for x in row]) < 3*Q(1, 3)
    for s in range(1, 6):
        bound = max(mean([abs(x)**s for x in row]) for row in gram)
        for outputs in (1, 2, 7, 78):
            signal = mean([row[i % outputs] for i, row in enumerate(gram)])
            assert abs(signal)**(2*s) <= outputs*bound
    # Signed samples with replacement at even k. Each list is a row of errors.
    rows = [[0]*6, [0, 1, 0, 0, 2, 0], [3]*6]
    biases = [[psi(mul4(x, u)) for x in row for u in range(1, 4)] for row in rows]
    mu = 1-Q(4, 3)*Q(sum(x != 0 for row in rows for x in row), 18)
    assert mean(list(map(mean, biases))) == mu
    assert mu**2 <= mean([mean([a*b for a, b in it.product(row, repeat=2)]) for row in biases])
    assert 1/(1-Q(16, 27)) < 3
    print("A2-A5  rational tangent and moments, signed sampling, all 78 probes and 6084 overlaps OK")


def thresholds():
    assert Q(10, 9)**4 < 2
    for start, den, err, a, d, b in [(3, 16, 50, 4, 3, 5), (6, 30, 10, 3, 4, 7)]:
        c = 1-Q(4, 3*err)
        assert c >= Q(13, 15) and Q(1, 27) < c/5
        assert 2**a <= (3*c**4)**d and 3**d <= 2**b
        # For m=8*(start+u)+t, certify the entire quadratic in u by its coefficients.
        for t in range(8):
            g0, m0 = 4*start+t, 8*start+t
            c0 = den*(a*g0*2*start-d*g0-b) - 2*d*m0*m0
            c1 = den*(a*(2*g0+8*start)-4*d) - 32*d*m0
            c2 = 8*a*den-128*d
            assert min(c0, c1, c2) >= 0
            for u in (0, 1, 50):
                m, k, g = m0+8*u, 2*(start+u), g0+4*u
                assert g == m-2*k and 4*k <= m
                assert den*(a*g*k-b-d*g)-2*d*m*m == c0+c1*u+c2*u*u
                assert b+2*(m*m//den)*d+g*d <= a*g*k
                v = 3**m
                assert (2*v)**2//(2*err) <= 2*(v*v//err)+1
                assert (6*v-1)**2//900 <= (2*v)**2//100
    print("A6  both thresholds for every residue mod 8, m >= 24 and m >= 48, transfer and padding OK")


def sf_mul(p, q):
    result = {}
    for a, x in p.items():
        for b, y in q.items():
            if not a & b:
                result[a | b] = result.get(a | b, 0) + x*y
    return {e: x for e, x in result.items() if x}


def sf_det(rows, cols, n):
    terms = {}
    for perm in it.permutations(cols):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        key = sum(1 << (n*i+j) for i, j in zip(rows, perm))
        terms[key] = (-1)**inversions
    return terms


def square_free():
    p = {0: 3, 2: -8, 5: 2}
    q = {0: -2, 4: 1, 7: 3}
    r = {1: 2, 2: 1, 3: -1}
    assert sf_mul(p, q) == {0: -6, 2: 16, 4: 3, 5: -4, 6: -8, 7: 9}
    assert sf_mul(p, q) == sf_mul(q, p)
    assert sf_mul(p, sf_mul(q, r)) == sf_mul(sf_mul(p, q), r)
    for x in (1, 2, 4):
        assert not sf_mul({x: 1}, {x: 1})
    # Laplace in row 0 with new column 0. One or two terms survive.
    for n in range(3, 8):
        for size in range(2, n):
            rows = list(range(size))
            cols = list(range(size))
            det = sf_det(rows, cols, n)
            for missing in range(1, n+1):
                s = sum(1 << i for i in range(1, n) if i != missing)
                lhs = sf_mul({s: 1}, det)
                rhs = {}
                for j in cols:
                    if j in (0, missing):
                        rhs.update(sf_mul({s | (1 << j): (-1)**j},
                                          sf_det(rows[1:], [v for v in cols if v != j], n)))
                assert lhs == rhs
    # Unit propagation on signed integer equations for (4,4,2), degree 9.
    # Each surviving coefficient is a unit in every commutative ring.
    subs = list(it.combinations(range(4), 3))
    minors = [sf_det(a, b, 4) for a, b in it.product(subs, repeat=2)]
    known, pending = set(), []
    for edges in it.combinations(range(16), 6):
        mult = {sum(1 << e for e in edges): 1}
        for minor in minors:
            eqn = sf_mul(mult, minor)
            assert all(abs(x) == 1 for x in eqn.values())
            if len(eqn) == 1:
                known.update(eqn)
            elif eqn:
                pending.append(set(eqn))
    while pending:
        old = len(known)
        rest = []
        for eqn in pending:
            eqn -= known
            if len(eqn) <= 1:
                known.update(eqn)
            else:
                rest.append(eqn)
        assert not rest or len(known) > old
        pending = rest
    assert known == {x for x in range(1 << 16) if x.bit_count() == 9}
    print("B1-B5  SFPoly, RowMinorReduction, TwoTermSwap and 11440 degree-nine monomials over Z OK")


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def matrix_rows(x, m, n):
    return [(x >> (i*n)) & ((1 << n)-1) for i in range(m)]


def affine():
    for r in range(1, 8):
        for n in (r+1, r+3):
            for w in range(1 << n):
                rows = [(1 << i) | (w & ((1 << r)-(2 << i))) |
                        ((((w >> r) ^ (w >> i)) & 1) << r) for i in range(r)]
                assert rank(rows + [w]) == r + bool(w)
    for m, n in [(2, 2), (2, 4), (3, 3), (3, 4), (4, 4)]:
        for w in range(1 << ((m-1)*n)):
            bot = matrix_rows(w, m-1, n)
            top = 1 + sum((((x >> (i+1)) ^ x) & 1) << (i+1) for i, x in enumerate(bot))
            assert (rank([top]+bot) == 1) == (w == 0)
    # The top-block directions use the original least-significant-column convention.
    directions = {
        (4, 4): [(14, 0), (2, 8), (14, 4), (10, 4), (4, 12), (2, 4), (4, 4), (0, 8)],
        (4, 5): [(24, 4), (28, 12), (18, 12), (22, 24), (14, 16),
                 (16, 8), (14, 16), (12, 8), (14, 4), (24, 4)],
        (5, 5): [(24, 12, 8), (14, 20, 8), (0, 24, 8), (2, 20, 24), (22, 0, 16),
                 (8, 4, 16), (24, 4, 8), (28, 28, 24), (28, 16, 24), (28, 16, 0)],
    }
    for (m, n), ds in directions.items():
        r = m-2
        # Compare each coefficient in Lean to the bit masks before enumerating the affine image.
        code = FILES["Track52Witnesses.lean"].split(f"def ut{m}{n} (", 1)[1]
        rows = code.split("!![", 1)[1].split("]", 1)[0].split(";")
        assert len(rows) == r and len(ds) == 2*n
        for i, row in enumerate(rows):
            assert len(row.split(",")) == n
            for j, cell in enumerate(row.split(",")):
                terms = cell.strip().split(" + ")
                expected = [f"W {b//n} {b%n}" for b, v in enumerate(ds) if v[i] >> j & 1]
                assert terms == (expected or [str(int(i == j))])
        points = set()
        for w in range(1 << (2*n)):
            top = [1 << i for i in range(r)]
            for b, v in enumerate(ds):
                if w >> b & 1:
                    top = [x ^ y for x, y in zip(top, v)]
            rows = top + matrix_rows(w, 2, n)
            assert all(row % (2 << i) == 1 << i for i, row in enumerate(top))
            assert (rank(rows) <= r) == (w == 0)
            points.add(tuple(rows))
        assert len(points) == 1 << (2*n)
    print("B6  square and rectangular D_m, rank-one M(z,X), all 256 + 1024 + 1024 UT points OK")


def span_gap():
    matrices = [matrix_rows(x, 3, 3) for x in range(512)]
    gl = {i for i, rows in enumerate(matrices) if rank(rows) == 3}
    assert len(gl) == 168
    monomials = [e for e in range(512) if e.bit_count() <= 3]
    evaluations = [sum(int(x & e == e) << i for i, e in enumerate(monomials)) for x in gl]
    assert len(monomials) == 130 and rank(evaluations) == 116
    cols = [[sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(3)]
            for rows in matrices]
    inds = [sum(1 << i for i, rows in enumerate(arr)
                if all((x & v).bit_count() % 2 == 0 for x in rows))
            for arr in (matrices, cols) for v in range(1, 8)]
    assert rank(inds) == 13
    code = FILES["Track52Deficit.lean"].split("private def triples", 1)[1]
    triples = ast.literal_eval(code.split(":=", 1)[1].split("private def bit", 1)[0].strip())
    assert len(triples) == 39
    masks = [sum(1 << i for i in set(t)) for t in triples]
    h = sum((sum(x & mask == mask for mask in masks) % 2) << x for x in range(512))
    assert rank(inds + [h]) == 14 and all(not (h >> x & 1) for x in gl)
    assert ((h >> 160) ^ (h >> 176)) & 1
    # Replay the independent fourth-difference certificate in the Lean source.
    src = FILES["Track52CubicDimension.lean"]
    samples = ast.literal_eval(src.split("![", 1)[1].split("]", 1)[0])
    seen = gl | set(samples)
    assert len(seen) == 182
    assert sum(1 << i for i in seen) == int(re.search(r"0x[0-9a-f]+", src)[0], 16)
    blocks = re.findall(r"private def block\d+ : List Flat := (\[[^]]+\])", src)
    for block in blocks:
        for x, *directions in ast.literal_eval(block):
            vertices = [x]
            for d in directions:
                vertices += [y ^ d for y in vertices]
            assert len(set(vertices)) == 16 and x not in seen and set(vertices[1:]) <= seen
            seen.add(x)
    assert seen == set(range(512))
    print("N52.B1  rank 13, cubic nullity 130 - 116 = 14, extra cubic and all 330 flats OK")


def anchor(key):
    name, line, _ = DECLS[key]
    return f"[`{key}` · {name}:{line}](../../../RhoFloor/Frontier/{name}#L{line})"


def inventory():
    rows = ["| Module | Lines | Public | SHA-256 |", "| --- | ---: | ---: | --- |"]
    for name, source in FILES.items():
        count = sum(src == name for src, _, _ in DECLS.values())
        digest = hashlib.sha256(source.encode()).hexdigest()
        rows.append(f"| {name} | {len(source.splitlines())} | {count} | `{digest}` |")
    rows.extend(["", "### Public declarations in source order", ""])
    for key, (name, _, kind) in DECLS.items():
        rows.append(f"- {kind} {anchor(key)}")
    return "\n".join(rows)


def check_audit(log):
    assert "warning:" not in log and "error:" not in log
    entries = re.split(r"\n'(?=RhoFloor\.Frontier\.Track52\.)", log.rstrip())[1:]
    assert len(entries) == len(DECLS)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen = set()
    for key, entry in zip(DECLS, entries, strict=True):
        name, msg = entry.split("' ", 1)
        assert name == PREFIX+key
        if msg == "does not depend on any axioms":
            deps = set()
        else:
            match = re.fullmatch(r"depends on axioms: \[([^]]+)\]", msg)
            assert match, key
            deps = {x.strip() for x in match[1].split(",")}
        assert deps <= allowed, (key, deps)
        if key == "track52_master_capstone":
            assert deps == allowed
        seen |= deps
    assert seen == allowed


def hygiene():
    forbidden = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
                 "extern ", "maxheartbeats", "maxrecdepth", "linter.")
    total = 0
    front_a = ("Averages", "Characters", "Fourier", "Tail", "Signal", "SuperLogF2Rigidity")
    for name, source in FILES.items():
        assert source.endswith("\n") and not re.search(r"[ \t]+$", source, re.M)
        assert not any(t in source.lower() for t in forbidden), name
        size = len(source.splitlines())
        assert 0 < size < 4000
        total += size
        if name in {f"Track52{x}.lean" for x in front_a}:
            assert not any(t in source for t in ("Real", "Complex", "Analysis", "Track50")), name
    for path in list(HERE.rglob("*")) + MODULES:
        if path.is_file():
            assert b"file:" + b"/"*2 not in path.read_bytes().lower(), path
    for name in ("SKETCH.md", "WISH_PROOFS.md", "probe_track52.py"):
        path = HERE / name
        repo_path = path.relative_to(ROOT.parent).as_posix()
        original = subprocess.check_output(["git", "show", f"29107c2:{repo_path}"], cwd=ROOT)
        assert path.read_bytes() == original, name
    master = FILES["Track52.lean"]
    labels = re.findall(r"^    -- (\w+)$", master, re.M)
    assert len(set(labels)) == len(labels) == 45
    assert labels == re.findall(r"@(\w+)", master.split(" :=\n  ⟨", 1)[1])
    assert all(label in DECLS for label in labels)
    print(f"Sources  {len(FILES)} modules, {total} lines, {len(DECLS)} public declarations, 45 conjuncts OK")
    print("Hygiene  zero forbidden tokens or local URLs, rational direct imports, three Stage 1 blobs OK")
    status = (HERE / "TRACK52_LEAN_STATUS.md").read_text(encoding="utf-8")
    assert inventory() in status
    build = status.split("## Build transcript\n", 1)[1].split("## Dependency transcript", 1)[0]
    assert "Build completed successfully" in build and "warning:" not in build and "error:" not in build
    audit = status.split("## Dependency transcript\n", 1)[1].split("```text\n", 1)[1].split("```", 1)[0]
    check_audit(audit)
    for doc in ["BRIEF.md", "PROOF_DRAFT.md", "TRACK52_LEAN_STATUS.md"]:
        body = (HERE / doc).read_text(encoding="utf-8")
        matches = re.findall(r"\[`([\w.']+)` · Track52\w*\.lean:\d+\]\([^)]+\)", body)
        assert len(matches) >= 8 and len(matches) == body.count("#L"), doc
        assert len(matches) == len(re.findall(r"Track52\w*\.lean:\d+", body))
        for key in set(matches):
            assert body.count(anchor(key)) == matches.count(key), (doc, key)
    print("Documentation  line anchors, source digests, inventory and dependency whitelist OK")


def main():
    if sys.argv[1:] == ["--audit-input"]:
        audit_input()
        return
    if not __debug__ or sys.argv[1:]:
        raise SystemExit("Run without optimization, optionally with --audit-input.")
    out = io.StringIO()
    with redirect_stdout(out):
        fields()
        inequalities()
        thresholds()
        square_free()
        affine()
        span_gap()
        hygiene()
    report = out.getvalue()
    status = (HERE / "TRACK52_LEAN_STATUS.md").read_text(encoding="utf-8")
    assert status.endswith("```text\n" + report + "```\n")
    print(report, end="")


if __name__ == "__main__":
    main()
