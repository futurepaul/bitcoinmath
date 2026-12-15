"""Independent finite checks for Track 80. Python standard library only."""

import ast
import hashlib
import re
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
BLUE = ROOT / "sketches" / "blueprints" / "alien_hunter_5b"
DIGESTS = {
    "ALIEN_HUNT_5B.md": "5c7e213c87fed7e88b15af640de647dc6335204c25fa7c0d6dfb7576c627f69a",
    "HIGHER_PROOFS_5B.md": "44afd038352c156b41c9e536c6dfa75b8b12c43792cf49e8ca4abaa66d9d9667",
    "probe_alien5b.py": "bb5b4e2723768bfb388126bddc7df7e34551f3bb9ac4f8485f3db63ce0997927",
}
REJECTED = []


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def reject(test, label):
    try:
        test()
    except AssertionError as err:
        check(str(err) == label, f"unexpected failure {err}")
        REJECTED.append(label)
        return
    raise AssertionError(f"mutation survived {label}")


def component_theorems(src):
    code = re.sub(r'/-[\s\S]*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', ' ', src)
    # Components may switch between fully qualified Track 80 namespaces.
    blocks = re.split(r"(?m)^[ \t]*namespace\s+(RhoFloor\.Track80(?:\.\w+)*)\s+", code)
    decl = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*"
        r"((?:(?:private|protected|public|noncomputable)\s+)*)"
        r"(?:theorem|lemma)\s+([\w.']+)")
    names = []
    matched = 0
    for namespace, block in zip(blocks[1::2], blocks[2::2], strict=True):
        ns = namespace.removeprefix("RhoFloor.Track80")
        for mods, name in decl.findall(block):
            matched += 1
            if "private" not in mods.split():
                names.append((ns + "." + name).lstrip("."))
    check(matched == len(re.findall(r"\b(?:theorem|lemma)\b", code)), "unmatched theorem")
    return names


def check_rosters(names, listed, proofs, audit):
    check(len(names) == len(set(names)) and names == listed == proofs, "coverage")
    check(audit == names + ["track80_master_capstone"], "audit roster")


def inventory():
    sample = """namespace RhoFloor.Track80.Test
        @[simp] theorem first
        @[simp]
        protected theorem second
        @[simp] private theorem hidden
        private
        theorem hiddenToo
        /-- theorem and lemma in documentation -/
        theorem third
        @[simp] protected lemma scannerMutation
        lemma plainMutation
        private lemma hiddenLemma"""
    check(
        component_theorems(sample)
        == ["Test.first", "Test.second", "Test.third", "Test.scannerMutation", "Test.plainMutation"],
        "scanner",
    )
    reject(lambda: component_theorems(sample + "\nunknown theorem fourth"), "unmatched theorem")
    reject(lambda: component_theorems(sample + "\nunknown lemma fifth"), "unmatched theorem")
    for name, digest in DIGESTS.items():
        check(hashlib.sha256((BLUE / name).read_bytes()).hexdigest() == digest, name)
    paths = sorted(FRONT.glob("Track80*.lean"))
    bad = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|"
                     r"maxHeartbeats|maxRecDepth|linter\.", re.I)
    names = []
    for path in paths + [HERE / "Audit.lean"]:
        src = path.read_text()
        check(len(src.splitlines()) < 1500 and not bad.search(src), path.name)
        if path.stem in ("Track80", "Audit"):
            continue
        names.extend(component_theorems(src))
    cap = (FRONT / "Track80.lean").read_text()
    listed = re.findall(r"\(type_of% @([^)]+)\)", cap)
    proofs = re.findall(r"@([\w.]+)", cap.split(" :=\n", 1)[1])
    audit = re.findall(r"`RhoFloor\.Track80\.([\w.]+)", (HERE / "Audit.lean").read_text())
    check_rosters(names, listed, proofs, audit)
    counting_src = (FRONT / "Track80Counting.lean").read_text()
    counting_orig = component_theorems(counting_src)
    mutated_attr = component_theorems(
        counting_src.replace(
            "end RhoFloor.Track80.Counting",
            "@[simp] protected lemma scannerMutation (a : Nat) : a + 0 = a := Nat.add_zero a\n"
            "end RhoFloor.Track80.Counting",
        )
    )
    check(mutated_attr == counting_orig + ["Counting.scannerMutation"], "scanner attr lemma")
    reject(
        lambda: check_rosters(
            [n for n in names if n not in counting_orig] + mutated_attr, listed, proofs, audit
        ),
        "coverage",
    )
    mutated_plain = component_theorems(
        counting_src.replace(
            "end RhoFloor.Track80.Counting",
            "lemma plainMutation (a : Nat) : a + 0 = a := Nat.add_zero a\n"
            "end RhoFloor.Track80.Counting",
        )
    )
    check(mutated_plain == counting_orig + ["Counting.plainMutation"], "scanner plain lemma")
    reject(
        lambda: check_rosters(
            [n for n in names if n not in counting_orig] + mutated_plain, listed, proofs, audit
        ),
        "coverage",
    )
    for path in [*paths, *HERE.iterdir()]:
        if path.is_file():
            check("file:" + "//" not in path.read_text(), path.name)
    tree = ast.parse(Path(__file__).read_text())
    defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    uses = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    check(not defs - uses, str(defs - uses))
    print(f"source {len(paths)} modules, {len(names)} conjuncts, 3 hashes, {len(defs)} functions, 0 unused")


def table(n, f):
    return sum(f(x) << x for x in range(1 << n))


def linear(n, a):
    return table(n, lambda x: (a & x).bit_count() % 2)


def rm(n, degree=2):
    return [table(n, lambda x: int(x & m == m))
            for m in range(1 << n) if m.bit_count() <= degree]


def degree(n, f):
    bits = [(f >> i) & 1 for i in range(1 << n)]
    for j in range(n):
        for i in range(1 << n):
            if i & (1 << j):
                bits[i] ^= bits[i ^ (1 << j)]
    return max((i.bit_count() for i, b in enumerate(bits) if b), default=0)


def row_basis(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return pivots


def fits(f, cols, mask):
    pivots = row_basis(c & mask for c in cols)
    x = f & mask
    while x:
        p = pivots.get(x.bit_length())
        if p is None:
            return False
        x ^= p
    return True


def flat(f, cols, tests):
    cells = [cols[0]]
    for q in tests:
        cells = [m for c in cells for m in (c & q, c & ~q) if m]
    return all(fits(f, cols, m) for m in cells)


def rref(n, k):
    for lead in combinations(range(n), k):
        slots = [(i, j) for i, p in enumerate(lead) for j in range(p + 1, n) if j not in lead]
        for mask in range(1 << len(slots)):
            rows = [1 << j for j in lead]
            for l, (i, j) in enumerate(slots):
                rows[i] |= ((mask >> l) & 1) << j
            yield rows


def linear_width(n, f, expected):
    # A shorter successful list could be extended to rank expected - 1.
    cols = rm(n)
    forms = [linear(n, i) for i in range(1 << n)]
    count = 0
    if expected:
        for rows in rref(n, expected - 1):
            check(not flat(f, cols, [forms[i] for i in rows]), "linear lower")
            count += 1
    for rows in rref(n, expected):
        if flat(f, cols, [forms[i] for i in rows]):
            return count, rows
    raise AssertionError("linear upper")


def small_fanout(x):
    a, b, c, d, e, h = [(x >> i) & 1 for i in range(6)]
    p = (1 ^ a ^ c ^ d ^ h) & (1 ^ a ^ b ^ e)
    q = (a ^ b) & d
    r = (1 ^ a ^ c ^ h) & (e ^ h ^ p ^ q)
    return (d ^ h ^ p ^ q) & (c ^ e ^ h ^ q ^ r)


def large_fanout(x):
    a, b, c, d, e, h, i = [(x >> j) & 1 for j in range(7)]
    p = (b ^ d ^ h) & (d ^ h ^ i ^ 1)
    q = (a ^ b ^ c ^ d ^ e ^ p) & (b ^ c ^ d ^ p ^ 1)
    r = (a ^ c ^ i ^ p ^ q) & (d ^ h ^ p ^ q ^ 1)
    s = (a ^ c ^ d ^ h ^ i ^ p ^ r) & (a ^ p ^ q ^ r)
    t = (a ^ d ^ h ^ p ^ q ^ s) & (b ^ c ^ e ^ i ^ p ^ q ^ 1)
    return t ^ p ^ q ^ r ^ s


def check_waists():
    maj = table(6, lambda x: int(x.bit_count() >= 4))
    killer = table(6, small_fanout)
    five = table(7, large_fanout)
    check([degree(6, maj), degree(6, killer), degree(7, five)] == [4, 4, 6], "degrees")
    for n, f, width, count in [(6, maj, 3, 651), (6, killer, 2, 63), (7, five, 5, 11811)]:
        tested, rows = linear_width(n, f, width)
        check(tested == count, "projection count")
        print(f"linear n={n} waist={width}, excluded {tested}, witness {rows}")
    reject(lambda: linear_width(6, killer, 3), "linear lower")
    reject(lambda: linear_width(6, maj, 2), "linear upper")
    seven = [linear(7, a) for a in range(128)]
    triple = [(50, 119, 29), (121, 80, 7), (50, 31, 22)]
    tests = [(seven[i] & seven[j]) ^ seven[l] for i, j, l in triple]
    check(flat(five, rm(7), tests) and degree(7, five) > 4, "five SR bounds")
    print("five-gate SR1 bounds 2..3")
    cols = rm(6)
    forms = [linear(6, a) for a in range(64)]
    # One representative per 2-plane suffices. Basis changes add a linear form.
    rank_one = {(forms[i] & forms[j]) ^ l for i, j in rref(6, 2) for l in forms}
    check(len(rank_one) == 41664, "SR count")
    for q in rank_one | set(forms):
        check(not flat(maj, cols, [q]) and not flat(killer, cols, [q]), "SR lower")
    a, b, c, d = [forms[1 << i] for i in range(4)]
    u, v = (a ^ c ^ d) & (b ^ c ^ d), (c & d) ^ c ^ d
    check(flat(maj, cols, [u, v]) and flat(maj, cols, [u ^ v]), "majority fibers")
    check(flat(killer, cols, [forms[46], forms[53]]), "killer fibers")
    q = table(6, lambda x: (sum(x & m == m for m in (3, 5, 6, 10, 12, 24, 33, 34, 40))
                            + (x & 5).bit_count()) % 2)
    check(flat(killer, cols, [q]), "killer quadratic")
    reject(lambda: check(flat(killer, cols, [q ^ a]), "perturbed quadratic"), "perturbed quadratic")
    for n in range(2, 8):
        f = 1 << ((1 << n) - 1)
        check(degree(n, f) == n, "AND degree")
        linear_width(n, f, n - 2)
        tests = [linear(n, 1 << i) & linear(n, 2 << i) for i in range(0, n - 2, 2)]
        check(len(tests) == (degree(n, f) - 1) // 2 and flat(f, rm(n), tests), "AND pairs")
    print("SR1=2 and Q=1 for MAJ6 and KILLER6, 41728 one-test cases each, AND n=2..7")


def exterior_product(left, right, modulus):
    # A basis element is a pair of bit masks for the monomial and exterior indices.
    out = Counter()
    for (a, i), u in left.items():
        for (b, j), v in right.items():
            m = a | b
            if a & b or (m & (m << 1)) or i & j:
                continue
            inv = sum((j & ((1 << t) - 1)).bit_count() for t in range(4) if i >> t & 1)
            out[m, i | j] += u * v * (-1) ** inv
    return reduce_chain(out, modulus)


def reduce_chain(out, modulus):
    return {k: t for k, v in out.items() if (t := (v % modulus if modulus else F(v)))}


def boundary(chain, modulus):
    out = Counter()
    for (m, e), value in chain.items():
        for j in range(4):
            b = 1 << j
            if e & b:
                term = exterior_product({(m, e ^ b): value}, {(b, 0): 1}, modulus)
                for key, val in term.items():
                    out[key] += val * (-1) ** ((e & (b - 1)).bit_count())
    return reduce_chain(out, modulus)


def nullspace(columns, modulus):
    # Track the change of basis to recover every relation among sparse columns.
    pivots, kernel = {}, []
    for i, col in enumerate(columns):
        x, y = col.copy(), {i: F(1)}
        while x:
            p = max(x)
            if p not in pivots:
                pivots[p] = x, y
                break
            a, b = pivots[p]
            scale = F(x[p]) / a[p]
            for target, source in ((x, a), (y, b)):
                for key, value in source.items():
                    target[key] = target.get(key, 0) - scale * value
            x, y = reduce_chain(x, modulus), reduce_chain(y, modulus)
        if not x:
            kernel.append(y)
    return kernel


def massey(modulus, flipped=False):
    a, b, c = {(1, 1): 1}, {(4, 2): 1}, {(8, 8): 1}
    u = {(1, 7): -1 if flipped else 1}
    check(all(not boundary(t, modulus) for t in (a, b, c)), "cycles")
    check(boundary(u, modulus) == exterior_product(a, b, modulus), "primitive sign")
    check(not exterior_product(b, c, modulus), "second product")
    z = exterior_product(u, c, modulus)
    check(z == {(9, 15): 1} and not boundary(z, modulus), "Massey value")
    # (homological, internal) = (exterior degree, exterior + monomial degree).
    # Multiply cycles in (3, 4) by a or c in (1, 2). There are no chains in homological degree five.
    basis = list(product((1, 2, 4, 8), (7, 11, 13, 14)))
    ker = nullspace([boundary({t: 1}, modulus) for t in basis], modulus)
    products = []
    for vec in ker:
        chain = {basis[i]: value for i, value in vec.items()}
        check(not boundary(chain, modulus), "kernel vectors")
        products.extend((exterior_product(a, chain, modulus), exterior_product(chain, c, modulus)))
    rank = len(products) - len(nullspace(products, modulus))
    check(rank == 2 and set().union(*products) == {(5, 15), (10, 15)}, "indeterminacy")
    check(len(products) + 1 - len(nullspace(products + [z], modulus)) == 3, "Massey quotient")
    print(f"P4 {'F2' if modulus else 'Q'} cycles(3,4)={len(ker)}, indeterminacy(4,6)={rank}, augmented=3")


def chordless(cycle):
    n = len(cycle)
    check(len(set(cycle)) == n, "distinct vertices")
    for i, j in combinations(range(n), 2):
        check(((cycle[i] ^ cycle[j]).bit_count() == 1) == (j - i in (1, n - 1)), "chord")


def geometry():
    cols = rm(3)
    tables = {0}
    for col in cols:
        tables |= {t ^ col for t in tables}
    def link_check(family):
        check(all(t.bit_count() % 2 == 0 for t in family), "link parity")

    check(len(tables) == 128, "quadratic count")
    link_check(tables)
    reject(lambda: link_check(tables | {1 << 7}), "link parity")
    cycle = [0, 1, 3, 7, 6, 4]
    for n in range(3, 12, 2):
        chordless(cycle)
        length = len(cycle)
        check(max(cycle) < 1 << n and length == 6 << ((n - 3) // 2), "coil size")
        half, q = length // 2, length // 4
        distances = []
        for a in (0, q, half, half + q):
            row = {a: 0}
            queue = [a]
            for u in queue:
                for v, x in enumerate(cycle):
                    if v not in row and (x ^ cycle[u]).bit_count() == 1:
                        row[v] = row[u] + 1
                        queue.append(v)
            distances.append([row[j] for j in (0, q, half, half + q)])
        a, b, c, _ = distances
        defect = a[2] + b[3] - max(a[1] + c[3], a[3] + b[2])
        check(defect == 2 * q, "intrinsic metric")
        path = cycle[:-1]
        cycle = path + [path[-1] | 1 << n] + [x | 3 << n for x in reversed(path)] + [path[0] | 2 << n]
    reject(lambda: chordless([0, 1, 3, 2, 6, 4]), "chord")
    print("zero-link 128 tables, induced Q3..Q11 odd lengths 6,12,24,48,96")


def autopsies():
    def parity(size, f, masks):
        check(all((size - 2 * (f ^ m).bit_count()) % 4 == 2 for m in masks), "Walsh")

    def check_image(f, aff, covered, image):
        lifts = any((f ^ l) & covered == 0 for l in aff)
        check(image == int(not lifts), "cover image")

    for n in (2, 3, 4):
        size = 1 << n
        masks = [linear(n, i) for i in range(size)]
        aff = set(masks) | {m ^ ((1 << size) - 1) for m in masks}
        planes = {sum(1 << v for v in (x, x ^ a, x ^ b, x ^ a ^ b))
                  for a, b in combinations(range(1, size), 2) for x in range(size)}
        point_cosets = {min((1 << x) ^ l for l in aff) for x in range(size)}
        discrepancies = set()
        # Every coset has a unique representative vanishing on 0 and the coordinate vectors.
        free = [i for i in range(size) if i.bit_count() >= 2]
        total = 1 << len(free)
        for t in range(total):
            f = sum(1 << j for i, j in enumerate(free) if t >> i & 1)
            rows = [p for p in planes if (p & f).bit_count() % 2 == 0]
            rank = len(row_basis(rows))
            dim = size - rank - n - 1
            check(dim == int(f not in aff), "whole-cube parity")
            # Compute the quotient again using only covered vertices. Independently
            # test for one affine representative that works on all planes at once.
            covered = 0
            for plane in rows:
                covered |= plane
            affine_rank = len(row_basis(l & covered for l in aff))
            image = covered.bit_count() - rank - affine_rank
            check_image(f, aff, covered, image)
            if n == 3 and (f ^ 1) in aff:
                # Mutate the origin-indicator cover by restoring its omitted point.
                check(covered == (1 << size) - 2, "origin cover")
                reject(lambda: check_image(f, aff, covered | 1, image), "cover image")
            if dim != image:
                discrepancies.add(min(f ^ l for l in aff))
                if n >= 3:
                    check(size - covered.bit_count() == 1, "missing point")
                if n == 3:
                    check(len(rows) == 7, "flat plane count")
        check(discrepancies == point_cosets, "point-mass cosets")
        check((len(discrepancies), total) == {2: (1, 2), 3: (8, 16), 4: (16, 2048)}[n],
              "discrepancy count")
        print(f"flat cover n={n} discrepancies={len(discrepancies)}/{total}, all point-mass cosets")
        for f in range(1 << size):
            if f.bit_count() & 1:
                parity(size, f, masks)
    reject(lambda: parity(2, 2, [linear(1, a) for a in range(2)]), "Walsh")
    print("Walsh all odd tables and whole-cube parity all affine cosets n=2,3,4")


def laplace(w, g):
    return [sum(p * (g[x ^ a] - gx) for a, p in enumerate(w)) for x, gx in enumerate(g)]


def gamma(w, g, h):
    return [sum(p * (g[x ^ a] - gx) * (h[x ^ a] - h[x]) for a, p in enumerate(w)) / 2
            for x, gx in enumerate(g)]


def curvature(w, g):
    l = laplace(w, g)
    energy = gamma(w, g, g)
    value = laplace(w, energy)[0] / 2 - gamma(w, g, l)[0]
    rhs = sum(p * q * (g[a ^ b] - g[a] - g[b]) ** 2
              for a, p in enumerate(w) for b, q in enumerate(w)) / 4
    check(value == rhs, "Cayley identity")
    return l[0], energy[0], value


def chains():
    for r in (1, 2, 3, 4):
        m = 1 << r
        probe = [((i * 5) % 7) - (i % 4) for i in range(m)]
        curvature([F(2 * i + 1, m * m) for i in range(m)], probe)
        for zero in (0, 1):
            w = [F(zero, m)] + [F(1, m - 1 + zero)] * (m - 1)
            k, n = F(m + 2, 2 * (m - 1 + zero)), F(4 * (m - 1), m + 2)
            check(n < 4 and sum(w) == 1, "normalization")
            for g in (probe, [0] + [1] * (m - 1)):
                l, e, h = curvature(w, g)
                check(h >= k * e and l * l <= n * h, "CD bounds")
            check(h == k * e and l * l == n * h, "sharpness")
            if zero == 0 and r == 2:
                reject(lambda: check(h == (F(1, 2) + F(1, m)) * e, "wrong walk"), "wrong walk")
    print("Cayley exact weights and both sharp uniform normalizations r=1..4")


def main():
    inventory()
    check_waists()
    massey(0)
    massey(2)
    reject(lambda: massey(0, True), "primitive sign")
    geometry()
    autopsies()
    chains()
    check(len(REJECTED) == 13, "negative control count")
    print(f"PASS {len(REJECTED)} mutations rejected, 0 failures")


if __name__ == "__main__":
    main()
