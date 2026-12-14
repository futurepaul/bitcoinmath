"""Independent arithmetic, incidence, linear algebra and source checks for Track 53."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "RhoFloor" / "Frontier"
PROVENANCE = {
    "SKETCH.md": "9a4dc21f3c5461c1afcc947a2475fc0ee767fff2c594a90cf685285f77d8fd47",
    "WISH_PROOFS.md": "1bd9e6ab73b8a95566d086acb347a32323e1bb927a50bbbed5a8c4b14b0a675a",
    "probe_track53.py": "445692e10c8a1a3c3a017cd1a0886cd9780c078be36b9f894b602609c9167bf4",
}
RESULTS = []


def passed(message):
    RESULTS.append("PASS " + message)


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            bit = v.bit_length()
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    return len(pivots)


def anf(values):
    a = list(values)
    h = 1
    while h < len(a):
        for i in range(len(a)):
            if i & h:
                a[i] ^= a[i ^ h]
        h <<= 1
    return {i for i, x in enumerate(a) if x}


def degree(values):
    return max(map(int.bit_count, anf(values)), default=0)


def boolean_checks():
    # Square polynomial sums before Boolean reduction, retaining formal exponents.
    exps = list(product(range(3), repeat=2))
    for mask in range(1 << len(exps)):
        p = {e for i, e in enumerate(exps) if mask >> i & 1}
        sq = {e for e, c in Counter((a+c, b+d) for a, b in p for c, d in p).items() if c % 2}
        assert all(a % 2 == b % 2 == 0 for a, b in sq)
        for x, y in product(range(2), repeat=2):
            assert sum(x**a * y**b for a, b in p ^ sq) % 2 == 0
    # The unsquared variable represents the same function with a nonzero derivative.
    assert [x for x in range(2)] == [x*x for x in range(2)]
    assert [power % 2 for power in (1, 2)] == [1, 0]
    outputs = []
    bad = valid = 0
    for a, b, c, d in product(range(2), repeat=4):
        p, q, r = (a ^ b) & (c ^ d), a & c, b & d
        x, y = a ^ c ^ p ^ q, b ^ d ^ p ^ r
        outputs.append((x, y))
        if not (a*b or c*d):
            valid += 1
            target = (a + 2*b + c + 2*d) % 3
            assert not x*y and x + 2*y == target
            bad += ((x ^ q) + 2*y != target)
    assert valid == 9 and bad and list(map(degree, zip(*outputs))) == [2, 2]
    passed("A1/A2d 512 formal squares, 9 valid sums, two quadratic outputs, missing product rejected")


def algebra():
    # In each residue field the rows (1,0), (a,X^j) collide. Subtract
    # a times the first and divide by X repeatedly. Track all coefficients.
    for p in (2, 3, 5):
        for a, j in product(range(p), range(1, 6)):
            row = [(a, 0)] + [(0, 0)]*(j-1) + [(0, 1)]
            assert row[0][1] == 0
            row[0] = ((row[0][0]-a) % p, 0)
            for _ in range(j):
                assert row.pop(0) == (0, 0)
            assert row == [(0, 1)]
    # In the raw span every polynomial multiple of X has zero constant term.
    raw = [(0,) + coefficients for coefficients in product(range(5), repeat=3)]
    assert {v[0] for v in raw} == {0} and {v[1] for v in raw} == set(range(5))
    for z in product((-1, 0, 1), repeat=4):
        for ghost in product((-1, 0, 1), repeat=4):
            a, b, c, d = (v+2*g for v, g in zip(z, ghost))
            qrank = int(any((a, b, c, d))) + int(a*d != b*c)
            assert rank([2*(z[0] % 2)+z[1] % 2, 2*(z[2] % 2)+z[3] % 2]) <= qrank
    passed("A3 50 pivot descents, raw span counterexample, 6561 signed two-mode lifts")

    def wedge(i, j):
        return (i == 0 and j == 1) - (j == 0 and i == 1)

    def eye(i, j):
        return int(i == j and i >= 2)

    def factor(i, j, k):
        return (i == 1)*eye(j, k) - (j == 1)*eye(i, k) + (k == 1)*eye(i, j)

    for i, j, k, l in product(range(9), repeat=4):
        terms = [(1, i, j, k, l), (-1, i, k, j, l), (1, i, l, j, k)]
        t = sum(s*(wedge(a,b)*eye(c,d) + eye(a,b)*wedge(c,d)) for s,a,b,c,d in terms)
        e = sum(s*eye(a,b)*eye(c,d) for s,a,b,c,d in terms)
        z = t + 2*e
        assert z % 2 == t % 2
        assert t == ((i == 0)*factor(j,k,l) - (j == 0)*factor(i,k,l)
                     + (k == 0)*factor(i,j,l) - (l == 0)*factor(i,j,k))
        for x in (-1, 0, 1, 2):
            pf = sum(s*(wedge(a,b)+x*eye(a,b))*(wedge(c,d)+x*eye(c,d))
                     for s,a,b,c,d in terms)
            assert pf == x*t + x*x*e
            if x == 2:
                assert pf == 2*z
    profiles = [t for t in product(range(4), repeat=7) if sum(t) <= 3]
    survivors = []
    for a, b, c, d, p, q, r in profiles:
        if ((p or min(a+b, c+d) >= 2) and (q or min(a+c, b+d) >= 2)
                and (r or min(a+d, b+c) >= 2)):
            survivors.append((a, b, c, d, p, q, r))
    assert len(profiles) == 120 and survivors == [(0, 0, 0, 0, 1, 1, 1)]
    # Rank obstruction for the last profile, including the sharp small-size control.
    for m in (4, 7):
        ident = [1 << i for i in range(m)]
        # Two outer products can kill at most two pivots of the identity.
        for a, b in combinations(range(1 << m), 2):
            reduced = [v ^ (a if i == 0 else b if i == 1 else 0) for i, v in enumerate(ident)]
            assert rank(reduced) >= m-2
        assert (rank([0, 0] + ident[2:]) > 2) == (m == 7)
    passed("A4 all 6561 entries at m=7, 120 profiles, unique pair profile, rank-four control")


def boundary_of(chain):
    boundary = set()
    for face in chain:
        for i, b in enumerate(face):
            if b == -1:
                for bit in (0, 1):
                    boundary ^= {face[:i] + (bit,) + face[i+1:]}
    return boundary


def cubes():
    # Direct product formula, with no recursion or cubical-boundary routine from Lean.
    for d in range(4):
        vertices = range(2**d)
        cells = list(product((-1, 0, 1), repeat=d))
        prev = {}
        for k in range(d+1):
            faces = [s for s in cells if s.count(-1) == k]
            usage = Counter()
            fill = {}
            for v in product(vertices, repeat=k+1):
                support = set()
                for axes in combinations(range(d), k):
                    if all((v[j] ^ v[j+1]) >> i & 1 for j, i in enumerate(axes)):
                        support.add(tuple(-1 if i in axes else
                                          (v[sum(t < i for t in axes)] >> i) & 1
                                          for i in range(d)))
                if not k:
                    assert support == {tuple(v[0] >> i & 1 for i in range(d))}
                else:
                    alt = set()
                    for i in range(k+1):
                        alt ^= prev[v[:i] + v[i+1:]]
                    assert boundary_of(support) == alt
                usage.update(support)
                fill[v] = support
            assert set(usage) == set(faces) and set(usage.values()) == {(2**d)**k}
            costs = {s: 1 + i for i, s in enumerate(faces)}
            star = min(sum(sum(costs[s] for s in fill[x, *v]) for x in vertices)
                       for v in product(vertices, repeat=k))
            assert star <= sum(costs.values())
            if k:
                assert not fill[(0,)*(k+1)]
                # Dropping an occupied face changes the load and leaves a boundary defect.
                sample = next(v for v in fill if faces[0] in fill[v])
                broken = Counter(s for v, ss in fill.items() for s in ss
                                 if v != sample or s != faces[0])
                assert broken != usage
                assert boundary_of(fill[sample] - {faces[0]}) != boundary_of(fill[sample])
            prev = fill
    passed("B1 all tuples, deletions, weighted stars and cell loads through Q3 including vertices")


def blocks():
    for k in (1, 2, 4):
        m = 16 // k
        ladder, cube = Counter(), Counter()
        for a, b in product(range(0, 16, k), repeat=2):
            dist = (b-a) % 16
            x = a
            if 5 <= dist <= 11:
                ladder[16 + a % 8] += 1
                x ^= 8
            step = 1 if (b-x) % 16 <= 4 else -1
            for _ in range((step*(b-x)) % 16):
                ladder[(x + min(step, 0)) % 16] += 1
                x = (x+step) % 16
            assert x == b
            for shift in range(k):
                x = a+shift
                for j in range(4):
                    bit = 1 << j
                    if (a ^ b) & bit:
                        cube[x & ~bit, j] += 1
                        x ^= bit
                assert x == b+shift
        assert k*m == 16 and k*max(ladder.values()) == k*ladder[0] == 2*m
        assert len(cube) == 8*(m.bit_length()-1) and set(cube.values()) == {m}
        if k > 1:
            assert sum(cube.values()) < 32*max(cube.values())  # mean differs from maximum
    passed("B2 Mobius-16 and shifted Q4 coefficients 2 and 1 for block sizes 1, 2, 4")


def walk(word, base=(0, 0, 0), wrong=False):
    x, y, z = base
    value = 0
    for letter in word:
        sign = 1 if letter.isupper() else -1
        if letter.upper() == "X":
            value += sign*(z - (0 if wrong else (x - (sign < 0))*y))
            x += sign
        elif letter.upper() == "Y":
            z += sign*x
            y += sign
        else:
            assert letter.upper() == "Z"
            z += sign
    return (x, y, z), value


def gersten():
    for base in product(range(-3, 4), repeat=3):
        for rel, target in zip(("XYxyz", "XZxz", "YZyz"), (-1, -1, 0)):
            assert walk(rel, base) == (base, target)
    assert walk("XYxyz", (2, 3, 0), wrong=True)[1] != -1
    for r in range(33):
        loop = "".join(c*r for c in "XYxyXYXyxx")
        assert len(loop) == 10*r and walk(loop) == ((0, 0, 0), r**3)
    for x, y, z in product(range(-8, 9), repeat=3):
        assert abs(-x-y) <= abs(x)+abs(y)+abs(z)
    passed("B3 1029 translated faces, loops r=0..32, signed area and incorrect cochain control")


def parity(x):
    return x.bit_count() % 2


def flats():
    # Each codimension-two subspace has three nonzero annihilating normals.
    for a, b in combinations(range(1, 128), 2):
        if b < a ^ b:
            points = [0]
            for v in range(1, 128):
                if not parity(a & v) and not parity(b & v) and v not in points:
                    points += [x ^ v for x in points]
            assert len(points) == 32
            yield points


def cubics():
    spaces = list(flats())
    assert len(spaces) == 2667

    def low(table):
        return any(degree(table[x] for x in w) <= 2 for w in spaces)

    mono = {t: [int(x & t == t) for x in range(128)]
            for t in range(128) if t.bit_count() == 3}
    tau = [sum(x & t == t for t in (67, 76, 112, 21, 42)) % 2 for x in range(128)]
    assert degree(tau) == 3 and not low(tau) and sum(tau) > 32
    assert degree(tau[x] for x in range(128) if not x & 67) <= 2
    for u, v in combinations(mono.values(), 2):
        f = [a ^ b for a, b in zip(u, v)]
        assert sum(f) <= 32 and low(f)
    for u in (tau, mono[7]):
        for mask in range(1, 128):
            v = [parity(x & mask) for x in range(128)]
            if degree(a*b for a, b in zip(u, v)) <= 3:
                count = Counter(zip(u, v))
                i, j = min(product(range(2), repeat=2), key=lambda ij: count[ij])
                h = [int((a,b) == (i,j)) for a,b in zip(u,v)]
                assert sum(h) <= 32 and low(h)
                combo = [(a*b) ^ ((1-j)*a) ^ ((1-i)*b) for a,b in zip(u,v)]
                assert anf(h) ^ anf(combo) <= {0}
    u = mono[7]
    v = [a ^ b for a, b in zip(u, mono[11])]
    uv = [a*b for a, b in zip(u, v)]
    assert degree(uv) == 4  # the degree assumption on the product matters
    v = [a ^ (x >> 3 & 1) for x, a in enumerate(u)]
    u = [a ^ int(x & 3 == 3) for x, a in enumerate(v)]
    uv = [a*b for a, b in zip(u, v)]
    assert degree(u) == degree(v) == degree(uv) == 3 and low(uv)
    # Non-vacuous product-coset regression: uv == tau has slice rank 3 (not low),
    # while its minimum-weight fiber (weight 16 <= 32) is a nonempty cubic with slice rank <= 2.
    u = [t ^ int((x & 67) == 0) for x, t in enumerate(tau)]
    v = [t ^ int((x & 36) == 0 and parity(x & 3)) for x, t in enumerate(tau)]
    uv = [a*b for a, b in zip(u, v)]
    assert uv == tau and degree(u) == degree(v) == degree(uv) == 3 and not low(uv)
    count = Counter(zip(u, v))
    assert [count[ij] for ij in product(range(2), repeat=2)] == [52, 16, 16, 44]
    i, j = min(product(range(2), repeat=2), key=lambda ij: count[ij])
    h = [int((a, b) == (i, j)) for a, b in zip(u, v)]
    assert h == [(a*b) ^ b for a, b in zip(u, v)]
    assert sum(h) == 16 and degree(h) == 3 and low(h)
    combo = [(a*b) ^ ((1-j)*a) ^ ((1-i)*b) for a, b in zip(u, v)]
    assert anf(h) ^ anf(combo) <= {0}
    passed("C1a 595 pairs of cubic monomials, 2667 codimension-two flats, non-vacuous tau product-coset witness")


def prefix_det():
    # Exhaust output masks even when there are fewer gates than outputs.
    tests = 0
    for m in range(5):
        for r in range(1, 4):
            p = max(0, m+1-r)
            for rows in product(range(1 << m), repeat=r):
                cols = [sum((row >> i & 1) << t for t, row in enumerate(rows))
                        for i in range(m)]
                weights = [sum(parity(mask & c) << j for j, mask in enumerate(cols))
                           for c in range(1, 1 << r)]
                assert any(w >> p == 0 for w in weights)
                if rank(rows) == r:
                    s = min(w.bit_count() for w in weights)
                    assert r + (s+1)//2 - 1 <= r + s - 1 <= m
                tests += 1

    # GF(4) uses u^2 = 1+u. Test contractions against every nonzero binary functional.
    def mul(a, b):
        z = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return z ^ (7 if z & 4 else 0)

    def det(x, y, z):
        result = 0
        for i, j, k in permutations(range(3)):
            result ^= mul(x[i], mul(y[j], z[k]))
        return result

    contractions = 0
    for m in (1, 2):
        b = [tuple((1 << i) >> (m*j) & ((1 << m)-1) for j in range(3)) for i in range(3*m)]
        for row in product(range(1 << m), repeat=3):
            for c in range(1, 1 << m):
                f = [sum(parity(c & det(row, y, z)) << i for i, z in enumerate(b)) for y in b]
                assert rank(f) == (2*m if any(row) else 0)
                contractions += 1
        assert (5*m+1)//2 - 1 <= 4*m - 1
    passed(f"C1b {tests} output masks, {contractions} determinant contractions over GF(2) and GF(4)")


def evaluation(n):
    # Row x has a set bit at each squarefree monomial contained in x.
    rows = [1]
    for i in range(n):
        rows += [r | (r << (1 << i)) for r in rows]
    return rows


def full(rows, n, d):
    mask = sum(1 << x for x in range(1 << n) if x.bit_count() <= d)
    return rank(row & mask for row in rows) == mask.bit_count()


def immunity():
    predicates = (lambda x: (x >> 2) ^ int(x & 3 == 3),
                  lambda x: parity(x & 3) ^ int(x & 12 == 12),
                  lambda x: int(x.bit_count() >= 3))
    for k, predicate, expected in zip((3, 4, 5), predicates, (2, 2, 3)):
        fibers = [[row for x, row in enumerate(evaluation(k)) if predicate(x) == bit]
                  for bit in (0, 1)]
        assert all(len(fiber) == 1 << (k-1) for fiber in fibers)
        assert min(d for d in range(k+1) if not all(full(f, k, d) for f in fibers)) == expected
    for k, t in product(range(9), repeat=2):
        assert (k - Fraction(t, 2) < k-1) == (t >= 3)
    passed("C2 both fibers have the required evaluation ranks, AI 2/2/3, threshold fails at 2")


def avoid():
    cases = 0
    for n in (2, 3):
        dim = n*n
        rows = evaluation(dim)
        ranks = [rank((x >> (n*i)) & ((1 << n)-1) for i in range(n))
                 for x in range(1 << dim)]
        for r in range(n):
            image = {x for x, rk in enumerate(ranks) if rk <= r}
            for s in range(dim+1):
                if len(image) == 1 << dim:
                    break
                cases += 1
                assert all(x in image for x in range(1 << dim) if x.bit_count() <= r+s)
                d = next(i for i in range(dim+1) if not full([rows[x] for x in image], dim, i))
                assert d >= r+s+1
                if s == 0:
                    assert d == r+1
                image |= {x ^ (1 << j) for x in image for j in range(dim)}
    assert cases == 18
    for k in range(9):
        n = 1 << k
        rows = [sum(parity(i & j) << j for j in range(n)) for i in range(n)]
        assert rank(rows) == k
        assert all((a ^ b).bit_count()*2 == n for a, b in combinations(rows, 2))
        assert n//4 < n and n*n//16 + n//4 + 1 <= n*n
    passed("C3 all 18 proper images at N=2,3, sharp s=0, Sylvester rank and orthogonality k=0..8")

def source_checks():
    for name, digest in PROVENANCE.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest, name
    sources = sorted(LEAN.glob("Track53*.lean"))
    assert len(sources) == 4
    for p in sources + [p for p in HERE.iterdir() if p.is_file()]:
        assert "file:" + "/"*2 not in p.read_text().lower(), p
    forbidden = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
                 "extern ", "maxheartbeats", "maxrecdepth", "linter.")
    status = (HERE / "TRACK53_LEAN_STATUS.md").read_text()
    decl = re.compile(r"^(private )?(theorem|lemma|def|abbrev) ([\w.]+)")
    loc = {}
    public, thms = [], set()
    for p in sources:
        src = p.read_text()
        assert all(word not in src.lower() for word in forbidden), p
        lines = src.splitlines()
        assert len(lines) < 1500 and src.endswith("\n")
        local = [decl.match(s) for s in lines if decl.match(s)]
        count = sum(not m[1] for m in local)
        digest = sha256(p.read_bytes()).hexdigest()
        assert f"| {p.name} | {len(lines)} | {count} | {len(local)-count} | {digest} |" in status
        for i, line in enumerate(lines, 1):
            m = decl.match(line)
            if m:
                assert m[3] not in loc
                loc[m[3]] = p.name, i
                if not m[1]:
                    public.append(m[3])
                    if m[2] == "theorem":
                        thms.add(m[3])
    capstone = (LEAN / "Track53.lean").read_text()
    assert set(re.findall(r"@(\w+)", capstone)) == thms - {"track53_master_capstone"}
    assert len(thms) == 36 and len(public) == 100
    passed("sources 3 unchanged Stage 1 digests, 4 Lean files, zero forbidden tokens or local URLs")
    anchor = re.compile(r"\[\x60([^\x60]+)\x60\]\(\.\./\.\./\.\./RhoFloor/Frontier/(Track53\w*\.lean)#L(\d+)\)")
    total = 0
    for doc in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK53_LEAN_STATUS.md"):
        src = (HERE / doc).read_text()
        links = anchor.findall(src)
        assert src.count("#L") == len(links)
        names = set()
        for name, file, line in links:
            assert loc.get(name) == (file, int(line)), (doc, name, file, line)
            names.add(name)
        if doc.startswith("TRACK"):
            assert names == set(loc) and len(links) == len(loc)
        else:
            assert thms <= names, (doc, thms - names)
            assert all(f"WL53-{label}" in src for label in "ABC")
        total += len(links)
    passed(f"inventory {len(public)} public, {len(loc)-len(public)} private, 35 capstone conjuncts, {total} exact links")
    audit = status.split("## Standalone audit output\n\n~~~text\n")[1].split("~~~")[0]
    result = re.findall(r"'RhoFloor\.Frontier\.Track53\.(\w+)' (?:does not depend on any axioms"
                        r"|depends on axioms: \[([^\]]+)\])", audit)
    assert [name for name, _ in result] == public
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, raw in result:
        deps = {s.strip() for s in raw.split(",") if s}
        assert deps <= allowed, (name, deps)
        if name in thms:
            assert deps == allowed
    build = status.split("## Build output\n\n~~~text\n")[1].split("~~~")[0]
    assert "Build completed successfully" in build
    assert all("Built RhoFloor.Frontier." + p.stem + " (" in build for p in sources)
    assert not re.search("warning|error", audit+build, re.I)
    passed("build and audit transcripts cover all modules and public declarations, 36 theorems use only the approved three")
    return status


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so all checks execute")
    for check in (boolean_checks, algebra, cubes, blocks, gersten, cubics, prefix_det, immunity, avoid):
        check()
    report = source_checks()
    output = "\n".join(RESULTS) + "\n"
    assert "## Verifier output\n\n~~~text\n" + output + "~~~" in report
    print(output, end="")
