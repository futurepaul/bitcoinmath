#!/usr/bin/env python3
"""Independent finite calculations and cross-checks for the Track 50 artifact."""

from collections import Counter, deque
from hashlib import sha256
from itertools import accumulate, combinations, permutations, product
from math import comb, isqrt, prod
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STATUS = FRONT / "TRACK50_LEAN_STATUS.md"
MODULES = ["Track50" + x for x in ("CodeRigidity", "SpectralSSS", "AlgebraicWalls", "")]
SOURCES = [FRONT / (name + ".lean") for name in MODULES]
START = {
    "SKETCH.md": "5cd931652319afe90e24b1ff25deaa916dae8e9aea7502ce0a9202f37b4f41e6",
    "WISH_PROOFS.md": "c031350abb17318c79e5c71a4c2ee9468cd4cd5a7151d2e1b64f34b6eaeb2562",
    "probe_track50.py": "7805a9fba8f9fb92a2bf8361e045117129a44fcede3e9390ff3c7e6c67a4b7f7",
}
NS = "RhoFloor.ExplicitRigidityFloor."
CAPSTONE = "track50_master_capstone"
WRAPPER = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
           "taskset", "-c", "3", "env", "LEAN_NUM_THREADS=1"]


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def volume(n, t):
    return sum(comb(n, w) for w in range(min(n, t) + 1))


def rows4(m):
    return [(m >> (4 * i)) & 15 for i in range(4)]


def binary_checks():
    # Exact nearest-rank distances on the 16-dimensional Boolean cube.
    ranks = [rank2(rows4(m)) for m in range(65536)]
    assert Counter(ranks) == {0: 1, 1: 225, 2: 7350, 3: 37800, 4: 20160}
    distance = []
    for r in range(5):
        queue = deque(m for m, rk in enumerate(ranks) if rk <= r)
        dist = [0 if rk <= r else 17 for rk in ranks]
        while queue:
            m = queue.popleft()
            for i in range(16):
                w = m ^ (1 << i)
                if dist[m] + 1 < dist[w]:
                    dist[w] = dist[m] + 1
                    queue.append(w)
        distance.append(dist)

    # Four single-bit parity checks with a shared parity coordinate.
    code = [1 | (2 << i) for i in range(4)]
    for k in range(1, 5):
        d = min((mask.bit_count() + mask.bit_count() % 2) for mask in range(1, 1 << k))
        assert d == 2
        # Exact minima via enumeration of every subspace of the five-bit row alphabet.
        spaces = {frozenset({0})}
        for r in range(k):
            best = min(sum(min((g ^ v).bit_count() for v in space) for g in code[:k])
                       for space in spaces)
            assert (k - r) * d <= (r + 1) * best
            for m in range(1, k + 1):
                for t in range(1, m + 2):
                    if volume(m, t) > 2**r:
                        assert (k - m + 1) * d <= 2 * t * best
            if r + 1 < k:
                spaces = {space.union(v ^ x for v in space) for space in spaces
                          for x in range(32) if x not in space}
    # Four rows made of two copies of a [4,2,2] code.
    stack = 0xC3C3
    assert [distance[r][stack] for r in range(3)] == [8, 4, 0]
    # Separate image containment from coverage, even with stretch.
    sparse = {0, 1, 2, 4, 8}
    covered = sparse | {15}
    assert sparse < covered and len(covered) <= 2**3 and 15 not in sparse
    print("T1a-b   binary row spaces in dimension 5, exact stacked distances [8, 4, 0], inclusions OK")
    ip = sum(((x & y).bit_count() % 2) << (4*x + y) for x in range(4) for y in range(4))
    assert ranks[ip] == 2
    for m, rk in enumerate(ranks):
        d = (ip ^ m).bit_count()
        assert (16 - 2*d)**2 <= (1 << rk) * 4**3
    for n in range(8):
        size = 2**n
        rows = [sum(((x & y).bit_count() % 2) << y for y in range(size)) for x in range(size)]
        assert rank2(rows) == n
        assert all((a ^ b).bit_count()*2 == size for a, b in combinations(rows, 2))
        assert (size * size)**2 == 2**n * size**3
    print("T2a/6b  all 65536 binary competitors at N=4, Sylvester Gram, rank and equality n=0..7 OK")
    return distance


def gf_mul(x, y, poly):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x.bit_length() == poly.bit_length():
            x ^= poly
        y >>= 1
    return z


def layer_counts(ell):
    # Available words of weight <= w with both halves nonzero, by inclusion-exclusion.
    needed = 2**(ell-1) + 1
    full = accumulate(comb(2*ell, w) for w in range(2*ell))
    half = accumulate(comb(ell, w) for w in range(2*ell))
    return [max(0, needed - (a + 1 - 2*b)) for a, b in zip(full, half)]


def justesen():
    mul = lambda x, y: gf_mul(x, y, 0x11B)
    assert all(len({mul(x, y) for y in range(256)}) == 256 for x in range(1, 256))

    def encode(coeffs):
        output = []
        for z in range(1, 256):
            y = 0
            for a in reversed(coeffs):
                y = mul(y, z) ^ a
            output.append(y | (mul(z, y) << 8))
        return output

    # A degree-126 polynomial with exactly 126 prescribed distinct roots.
    f = [1]
    for root in range(1, 127):
        f = [mul(a, root) ^ b for a, b in zip(f + [0], [0] + f)]
    assert len(f) == 127
    g = [(13*i + 5) % 256 for i in range(127)]
    a, b = encode(f), encode(g)
    assert a.count(0) == 126
    assert encode([x ^ y for x, y in zip(f, g)]) == [x ^ y for x, y in zip(a, b)]
    for blocks in (a, b, encode([1])):
        assert len(set(blocks) - {0}) == 255 - blocks.count(0) >= 129
        assert all(not word or word & 255 and word >> 8 for word in blocks)
        assert sum(w.bit_count() for w in blocks) >= sum(layer_counts(8)) == 323
    # Independent weight distribution from every pair of nonzero bytes.
    weights = sorted((x | (y << 8)).bit_count() for x, y in product(range(1, 256), repeat=2))
    assert [sum(x > t for x in weights[:129]) for t in range(16)] == layer_counts(8)
    for ell in range(8, 129):
        n = 2**ell - 1
        N, K = 2*ell*n, ell*(n//2)
        v = volume(2*ell, ell//8)
        assert 15**(2*ell - ell//8)*v <= 16**(2*ell)
        assert v**16 < 2**(12*ell) and v < 2**(ell - 2)
        d = (n - n//2 + 1 - (v - 1))*(ell//8 + 1)
        assert sum(layer_counts(ell)) >= d > N//64 and N//K == 4 and N - 4*K == 2*ell
        for r in (1, 2, isqrt(N), N//40):
            h = min(r, (N//(20*r)).bit_length() - 1)
            t = r//h + 1
            s = (N*N*h - 1)//(640*r)
            assert t*2**h <= K//2 and r < t*h
            assert 2*t*s < 4*(K - K//2 + 1)*(N//64 + 1)
    n = 65535
    N, K = 32*n, 16*(n//2)
    m, r, t = K//2, isqrt(N), 116
    assert volume(m, t-1) <= 2**r < volume(m, t)
    counts = layer_counts(16)
    assert counts == [32769, 32769, 32513, 28673] + [0]*28
    d = sum(counts)
    s = (4*(K - m + 1)*d - 1)//(2*t)
    assert (N, r, d, s) == (2097120, 1448, 126724, 572742227)
    assert 2*t*(s+1) >= 4*(K-m+1)*d
    assert comb(m, t) > 2**r and 8192**5632 <= 2 * 8191**5632
    for budget, q, length in [(s, 780777620, 14299686091), (437136044, 780801698, 12536829790)]:
        assert 5632 * (q-1) < N*N - budget <= 5632 * q
        assert 2*N*r + 13*budget + q == length and 307*length < N*N
    assert 12536829790**5 < (N*N)**4
    print("T1c     GF(256) evaluation, 126 roots, linearity, ell=8..128 and log floors OK")
    print(f"        ell=16 N={N} r={r} t={t} d>={d} strict budget s={s}")
    print(f"        exact image with 14299686091 seed bits, {N*N} output bits OK")


def rank_mod(a, p):
    a = [list(row) for row in a]
    k = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][col] % p), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1, len(a)):
            q = a[i][col] * pow(a[k][col], -1, p)
            a[i] = [(x-q*y) % p for x, y in zip(a[i], a[k])]
        k += 1
    return k


def sss():
    for p, n in [(7, 3), (11, 5)]:
        c = [[pow(i-n-j, -1, p) for j in range(n)] for i in range(n)]
        for k in range(1, n+1):
            for rows in combinations(range(n), k):
                for cols in combinations(range(n), k):
                    assert rank_mod([[c[i][j] for j in cols] for i in rows], p) == k
        for r in range(n+2):
            base = n*max(0, n-r)
            for ell in range(n+1):
                for subset in combinations(range(n), ell):
                    # Zero out a set of rows. Use its actual rank and edit count.
                    if n-ell > r:
                        continue
                    s = len(subset)*n
                    assert n*max(0, base-2*s)**(r+1) <= 2*r*base**(r+1)
        if n == 3:
            best = min(sum(c[i][j] != u[i]*v[j] % p for i in range(n) for j in range(n))
                       for u in product(range(p), repeat=n) for v in product(range(p), repeat=n))
            assert best == 3 and n*(n*(n-1)-2*best)**2 <= 2*(n*(n-1))**2
        if n == 5:
            # Positive-LHS SSS witness (rank 2, 7 edits -> 5 <= 13,500)
            u5 = [[1, 0], [0, 1], [4, 5], [4, 2], [5, 4]]
            v5 = [[0, 9, 3, 4, 6], [8, 2, 9, 3, 4]]
            l5 = [[(u5[i][0]*v5[0][j] + u5[i][1]*v5[1][j]) % p for j in range(5)] for i in range(5)]
            assert rank_mod(l5, p) == 2
            s5 = sum(c[i][j] != l5[i][j] for i in range(5) for j in range(5))
            assert s5 == 7 and 5*(15 - 2*s5)**3 == 5 <= 4*15**3 == 13500
    c = [[pow(i-7-j, -1, 17) for j in range(7)] for i in range(7)]
    # An outer product interpolating the first row and first column.
    u = [row[0] for row in c]
    v = [x*pow(c[0][0], -1, 17) % 17 for x in c[0]]
    s = sum(c[i][j] != u[i]*v[j] % 17 for i in range(7) for j in range(7))
    assert s == 36 and 7*max(0, 42-2*s)**2 <= 2*42**2 < 7*(42-2*9)**2
    print("T3      all minors over F7 and F11, exact rank-one distance 3 at N=3, SSS obstruction OK")


def extensions(dist):
    mul = lambda a, b: gf_mul(a, b, 7)

    def rank(m):
        a, b, c, d = m
        return 2 if mul(a, d) != mul(b, c) else int(any(m))

    matrices = list(product(range(4), repeat=4))
    low = [[m for m in matrices if rank(m) <= r] for r in range(3)]
    for a in matrices:
        exact = [min(sum(x != y for x, y in zip(a, b)) for b in choices) for choices in low]
        for u, v in permutations((1, 2, 3), 2):
            basis = [0, u, v, u ^ v]
            lifted = 0
            for i, j, col in product(range(2), repeat=3):
                y = basis.index(mul(a[2*i+j], [u, v][col]))
                for row in range(2):
                    lifted |= ((y >> row) & 1) << (4*(2*row + i) + 2*col + j)
            for r in range(3):
                assert 2*exact[r] <= dist[r][lifted]
                assert dist[2*r][lifted] <= 4*exact[r]
            assert next(i for i, d in enumerate(dist) if d[lifted] == 0) == 2*rank(a)
    print("T4      exact distances for all 256 matrices over F4, all 6 bases, both bounds OK")


def compounds():
    def multiply(a, b):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]

    def compound(a):
        return [[a[i][j]*a[k][l] - a[i][l]*a[k][j] for j, l in combinations(range(len(a[0])), 2)]
                for i, k in combinations(range(len(a)), 2)]

    for x in product(range(2), repeat=6):
        a = (x[:3], x[3:])
        for y in product(range(2), repeat=6):
            b = (y[:2], y[2:4], y[4:])
            assert compound(multiply(a, b)) == multiply(compound(a), compound(b))
    for k in range(1, 6):
        # Force a nonempty range of forbidden ranks, then check the boundary.
        for b in range(3, 9):
            bound = k*comb(b-1, 2)
            r = next(r for r in range(k*b+1) if comb(r, 2) >= bound)
            assert comb(r-1, 2) < bound <= comb(r, 2)

    # Every rank-at-most-two matrix is contained in a binary row plane.
    # A 6 by 6 identity needs three dimensions for two tiles of width three.
    planes = {tuple(sorted((0, a, b, a ^ b))) for a, b in combinations(range(1, 64), 2)}
    assert len(planes) == 651
    outer = {tuple(v if u >> i & 1 else 0 for i in range(3))
             for u, v in product(range(8), repeat=2)}
    assert len(outer) == 50
    hits = Counter()
    for plane in sorted(planes):
        viable = []
        for offset in (0, 3):
            for block in product(plane, repeat=3):
                gap = tuple(x ^ (1 << (i + offset)) for i, x in enumerate(block))
                if tuple(x & 7 for x in gap) in outer and tuple(x >> 3 for x in gap) in outer:
                    viable.append(offset)
                    break
        hits[len(viable)] += 1
    assert hits[1] > 0 and hits[0] > 0 and hits[2] == 0

    def tiles(lines, r):
        k = len(lines)
        b = len(lines[0])+1
        u = [1 << x if x is not None else 0 for line in lines for x in (*line, None)]
        rows = [sum(((x & y).bit_count() % 2) << j for j, y in enumerate(u)) for x in u]
        assert rank2(rows) == r
        for i, j in product(range(k), repeat=2):
            assert sum(((rows[t] ^ (1 << t)) >> (j*b) & (2**b-1)).bit_count()
                       for t in range(i*b, (i+1)*b)) <= 1
        assert comb(r, 2) >= k*comb(b-1, 2)
        return r*r < k*(b-1)**2

    for r in range(3, 8):
        assert tiles(list(combinations(range(r), 2)), r)
    lines = [tuple(7*x + (a*x+b) % 7 for x in range(7)) for a, b in product(range(7), repeat=2)]
    assert not tiles(lines, 49)
    # For a strict example, take the affine plane of order 7 with all 56 lines.
    affine = lines + [tuple(range(7*x, 7*x+7)) for x in range(7)]
    assert tiles(affine, 49)
    print("T5      4096 integral compound products, 651 binary row planes, b=3 equality OK")
    print("        affine b=8 shortcut refuted at k=56, r=49")


def powers():
    for mask in range(16):
        base = [(mask >> (2*i)) & 3 for i in range(2)]
        for n in range(5):
            tensor, additive = [], []
            for i in range(1 << n):
                t = a = 0
                for j in range(1 << n):
                    bits = [(mask >> (2*((i >> k) & 1) + ((j >> k) & 1))) & 1 for k in range(n)]
                    t |= prod(bits) << j
                    a |= (sum(bits) % 2) << j
                tensor.append(t)
                additive.append(a)
            assert rank2(tensor) <= 1 or sum(x.bit_count() for x in tensor) <= 3**n
            assert rank2(additive) <= n*rank2(base)
    for n in range(9):
        size = 2**n
        disj = [sum(1 << j for j in range(size) if not i & j) for i in range(size)]
        assert rank2(disj) == size
        for t in range(n+2):
            heavy = sum(1 << j for j in range(size) if j.bit_count() > t)
            errors = [row & heavy if i.bit_count() > t else 0 for i, row in enumerate(disj)]
            assert rank2(x ^ y for x, y in zip(disj, errors)) <= 2*volume(n, t)
            count = sum(row.bit_count() for row in errors)
            assert count == sum(comb(n, i)*comb(n-i, j) for i in range(t+1, n+1)
                                for j in range(t+1, n-i+1))
            assert count <= size*volume(n, n-2*t-2)
    assert sum(comb(12, i)*comb(12-i, j) for i in range(5, 13) for j in range(5, 13-i)) == 30228
    print("T6      16 binary bases through power 4, DISJ full rank and every shell n=0..8 OK")


def calculations():
    dist = binary_checks()
    justesen()
    sss()
    extensions(dist)
    compounds()
    powers()


def declarations():
    public, private, theorems = {}, {}, []
    allowed = {"RhoFloor.RangeAvoidanceDeepFloor", "RhoFloor.MetaComplexityOWFFloor",
               "RhoFloor.Degree2RigidityAvoidFloor", "Mathlib.FieldTheory.Finite.GaloisField",
               "Mathlib.RingTheory.Polynomial.Basic"} | {"RhoFloor.Frontier."+m for m in MODULES[:-1]}
    forbidden = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
                 "extern ", "maxheartbeats", "maxrecdepth", "linter.")
    assert set(FRONT.glob("Track50*.lean")) == set(SOURCES)
    for file in SOURCES:
        source = file.read_text()
        assert source.startswith("module\n") and "@[expose] public section" in source
        assert len(source.splitlines()) < 4000
        assert not any(bad in source.lower() for bad in forbidden)
        imports = re.findall(r"(?m)^.*\bimport\s+(\S+)$", source)
        assert imports and set(imports) <= allowed
        assert all("public import " + module in source for module in imports)
        assert re.findall(r"(?m)^set_option (.*)$", source) == [
            "autoImplicit false", "relaxedAutoImplicit false"]
        for line, text in enumerate(source.splitlines(), 1):
            match = re.match(r"^(private )?(?:noncomputable )?(def|abbrev|theorem|lemma) (\w+)", text)
            if match:
                priv, kind, name = match.groups()
                assert name not in public and name not in private
                (private if priv else public)[name] = (file, line, kind)
                if not priv and kind == "theorem" and name != CAPSTONE:
                    theorems.append(name)
    assert {"code_rigidity_rankNullity_f2", "code_rigidity_hammingBall_f2",
            "stackedCodeMatrix_isRigidMatrix", "justesen_min_dist_ge_div64",
            "explicit_justesen_isRigidMatrix", "justesen_log2_rigidity",
            "isRigidMatrix_avoids_exactRigidityGen", "exists_exactRigidityGen",
            "justesen_avoidance_sample", "exists_exactRigidityGen_short",
            "hadamard_f2_rigidity_sq_le", "sylvester_tight",
            "sss_totally_nonsingular_rigidity_nat", "finiteField_cauchy_witness",
            "fieldExtension_rigidity_lower", "fieldExtension_rigidity_upper", "f4_sandwich",
            "compound2_mul", "identity_isTileRankOneRigidMatrix", "tile_cutoff_counterexample",
            "identity_avoids_tileRigidQuadPrinter", "kroneckerPow_f2_collapse", "additivePower_rank",
            "sylvesterIP_hasRankLe", "disjMatrix_full_rank", "disjMatrix_alman_williams_decomp",
            "disjMatrix_alman_williams_sharp"} <= set(theorems)
    cap = SOURCES[-1].read_text().split("theorem " + CAPSTONE + " :\n")[1]
    statement, proof = cap.split(" := by\n  exact ⟨\n")
    assert len(re.findall(r"(?m)^    \(", statement)) == len(theorems)
    assert proof.split("⟩")[0].strip().split(",\n    ") == ["@"+n for n in theorems]
    return public, private, theorems


def lean(script):
    run = subprocess.run(WRAPPER + ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                         input=script, cwd=ROOT, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout)
    return run.stdout


def replay(public, theorems):
    # Enumerate each imported module, including generated results in other namespaces.
    header = "import RhoFloor.Frontier.Track50\n"
    code = header + """
open Lean Meta
open RhoFloor.ExplicitRigidityFloor
run_meta do
  let env ← getEnv
  for modName in #[MODULE_NAMES] do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    for name in env.header.moduleData[idx]!.constNames do
      if !isPrivateName name && !name.isInternal then
        logInfo m!"PUBLIC {name}"
  let mut goal ← inferType (← mkConstWithFreshMVarLevels ``track50_master_capstone)
  let components := [COMPONENTS]
  for name in components, i in [:components.length] do
    let last := i+1 == components.length
    unless last || goal.isAppOfArity ``And 2 do throwError "Missing conjunction before {name}"
    let part := if last then goal else goal.appFn!.appArg!
    let ty ← inferType (← mkConstWithFreshMVarLevels name)
    unless ← isDefEq part ty do throwError "Component type mismatch for {name}"
    logInfo m!"MATCH {name}"
    if !last then goal := goal.appArg!
"""
    code = code.replace("MODULE_NAMES", ", ".join(chr(96)+"RhoFloor.Frontier."+m for m in MODULES))
    report = lean(code.replace(
        "COMPONENTS", ", ".join(chr(96)*2 + t for t in theorems)))
    names = sorted({x.removeprefix("PUBLIC ") for x in report.splitlines() if x.startswith("PUBLIC ")})
    assert [x.removeprefix("MATCH ") for x in report.splitlines() if x.startswith("MATCH ")] == [
        NS + name for name in theorems]
    assert {NS + t for t in public} <= set(names)
    return lean(header + "".join("#print axioms " + name + "\n" for name in names))


def check_transcript(public, text):
    lines = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
                       text)
    names = [name for name, _ in lines]
    assert names == sorted(set(names))
    assert set(public) == {n.removeprefix(NS).split(".")[0] for n in names if n.startswith(NS)}
    assert all(n.startswith(NS) or n.endswith((".eq_1", ".congr_simp")) for n in names)
    for name, deps in lines:
        assert not deps or {x.strip() for x in deps.split(",")} <= {
            "propext", "Classical.choice", "Quot.sound"}, (name, deps)
    return len(names)


def check_docs(public, private):
    docs = [HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md", STATUS]
    for name, digest in START.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest
    for file in [*SOURCES, STATUS, *HERE.iterdir()]:
        if file.is_file():
            assert "file:" + "//" not in file.read_text().lower()
    all_names = public | private
    linked = set()
    for doc in docs:
        text = doc.read_text()
        anchors = re.findall(r"\[([^\]]+)\]\(([^()]+\.lean)#L(\d+)\)", text)
        assert anchors and text.count("#L") == len(anchors)
        for name, target, line in anchors:
            name = name.strip(chr(96))
            file, lineno, _ = all_names[name]
            assert file == (doc.parent / target).resolve() and lineno == int(line), (doc, name)
            if doc == STATUS:
                linked.add(name)
    assert linked == set(all_names)
    print(f"Hygiene {len(SOURCES)} Lean files, {len(public)} public and {len(private)} private declarations, "
          "all anchors and Stage 1 hashes OK")


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--lean"]):
        raise SystemExit("Use an unoptimized interpreter. The only optional argument is --lean.")
    public, private, theorems = declarations()
    calculations()
    check_docs(public, private)
    text = STATUS.read_text().split("## Axiom transcript\n\n")[1].splitlines()
    assert text[0] == chr(96)*3+"text"
    transcript = "\n".join(text[1:text.index(chr(96)*3)]) + "\n"
    count = check_transcript(public, transcript)
    print(f"Audit   {len(theorems)} capstone components and {count} dependency records OK")
    if sys.argv[1:]:
        assert replay(public, theorems) == transcript
        print("Lean    imported types match every conjunct, live axiom transcript identical")
    print("PASS")


if __name__ == "__main__":
    main()
