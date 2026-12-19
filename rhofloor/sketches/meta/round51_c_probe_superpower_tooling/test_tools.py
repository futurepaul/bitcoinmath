"""Standard library only. Every failure remains active under python -O."""
import ast
from fractions import Fraction as Q
from itertools import combinations, product
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from tempfile import TemporaryDirectory

from echelon import basis, chebyshev, intersection, poly_mul, rank, solve, walsh
from mutate import Candidates, sample
from peak import BudgetExceeded, Proof, Unbounded, peak, seek, slacks, sweep, verify, verify_table


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def fails(error, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except error:
        return
    raise AssertionError(("expected", error, fn))


def det(A):
    # Cofactor expansion, independent of elimination. Tiny systems only.
    if not A:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in A[1:]])
               for j, x in enumerate(A[0]))


def linear(A, b, p=None):
    answer = solve(A, b, p)
    rows, cols, x, kernel, conflict = answer
    n = len(A[0]) if A else 0

    def red(t):
        return t % p if p else t

    def dot(a, v):
        return red(sum(u*w for u, w in zip(a, v, strict=True)))

    minor = [[A[i][j] for j in cols] for i in rows]
    check(len(rows) == len(cols) == rank(A, p) and red(det(minor)), "lower rank")
    free = [k for k in range(n) if k not in cols]
    check(len(free) == len(kernel), "upper rank")
    for j, v in zip(free, kernel, strict=True):
        check(all(dot(a, v) == 0 for a in A), "kernel")
        check(all(v[k] == (k == j) for k in free), "independence")
    check((x is None) != (conflict is None), "exclusive alternatives")
    if x is None:
        check(dot(b, conflict) == 1, "normalized contradiction")
        check(not any(dot(col, conflict) for col in zip(*A, strict=True)), "left kernel")
    else:
        check(all(dot(a, x) == red(t) for a, t in zip(A, b, strict=True)), "residual")
        check(all(x[k] == 0 for k in free), "particular")
    return answer


def matrices():
    total = 0
    for p, alphabet in [(2, range(2)), (3, range(3)), (None, (-1, 0, 1))]:
        for z in product(alphabet, repeat=8):
            linear((z[:3], z[3:6]), z[6:], p)
            total += 1
    for p in (None, 2, 5, 17):
        linear([], [], p)
        linear([[], []], [0, 1], p)
        linear([[0, 0], [0, 1], [1, 2]], [1, 2, 3], p)  # bad before pivots
        linear([[0, 3, 1], [1, 0, -4], [6, -2, 8]], [-7, 1, 0], p)
    linear([[Q(1, 3), -2], [1, -6]], [Q(1, 7), Q(3, 7)])
    linear([[Q(1, 3), -2], [1, -6]], [Q(1, 7), 1])
    linear([[Q(2), 4], [Q(4), 8]], [1, Q(2)])
    check(rank([[2**128, 2**128+1], [2**128+1, 2**128+2]]) == 2, "near singular")
    for bad in (1, 4, 15, 341, 2**31, 2.0, True):
        fails(ValueError, rank, [[1]], bad)
    for bad in (True, 1.0, "1"):
        fails(TypeError, solve, [[bad]], [0])
        fails(TypeError, solve, [[0]], [bad])
    fails(TypeError, solve, [[Q(1, 2)]], [0], 3)
    fails(ValueError, solve, [[0], [1, 2]], [1, 2])
    fails(ValueError, solve, [[0]], [])
    fails(ValueError, solve, [], [0])
    for p in (None, 2, 3):
        fails(ValueError, rank, [[1], [0,1]], p)
        fails(TypeError, rank, [[1.0]], p)
    print(f"linear PASS {total} exhaustive 2x3 systems plus edge cases")


def corners(rows):
    # A bounded nonempty polygon, segment or point has a vertex.
    values = []
    for (a, b, c), (u, v, w) in combinations(rows, 2):
        d = a*v-b*u
        if d:
            x, y = Q(c*v-w*b, d), Q(a*w-u*c, d)
            if all(i*x+j*y <= k for i, j, k in rows):
                values.append(x)
    return max(values, default=None)


def polygons():
    box = [(1,0,2), (-1,0,2), (0,1,2), (0,-1,2)]
    total = empty = 0
    for r, s in combinations(product(range(-1, 2), range(-1, 2), range(-2, 3)), 2):
        rows = [*box, r, s]
        proof = peak(rows)
        check(verify(rows, proof), ("certificate", rows, proof))
        expected = corners(rows)
        check((None if proof.point is None else proof.point[0]) == expected, "vertices")
        total += 1
        empty += expected is None
    check(0 < empty < total, "polygon coverage")
    for a, b in product(range(-3, 4), repeat=2):
        for strict in [(), (0,), (1,), (0, 1)]:
            rows = [(-1,-a), (1,b)]
            ans = seek(rows, strict=strict)
            check((ans.point is not None) == (a < b if strict else a <= b), "open endpoint")
            check(verify(rows, ans, strict=strict), "endpoint replay")
    for rows in [[(0,1,-2)], [(0,0,0)], [(0,0,-1)], [(1,1,1), (-1,-1,-1)]]:
        ans = seek(rows, strict=range(len(rows)))
        check(verify(rows, ans, strict=range(len(rows))), "degeneracy")
    rows = [(1,1,1), (1,-1,0), (2,2,3)]
    result = peak(rows)
    check(result == Proof((Q(1,2), Q(1,2)), (Q(1,2), Q(1,2), 0)), "tight duplicate")
    for broken in [Proof((1,0), result.weights), Proof((0,0), result.weights),
                   Proof(result.point, (1,0,0)), Proof(result.point, (-1,0,2)),
                   Proof(None, (0,0,0)), Proof(result.point, (0.5,0.5,0))]:
        check(not verify(rows, broken), "forged proof accepted")
    check(not verify([(1,0), (-1,0)], Proof(None, (1,1)), strict=()), "strictness lost")
    check(not verify([(1,0)], Proof((0,), ()), strict=(0,)), "boundary accepted")
    fails(Unbounded, peak, [(-1, 0)])
    fails(BudgetExceeded, peak, rows, limit=0)
    fails(BudgetExceeded, peak, [(1, 1 << 4096)])
    for rows in ([], [(1,)], [(1,1), (2,3,4)], [(1,0)]*65):
        fails(ValueError, peak, rows)
    for x in [1.0, True, "1"]:
        fails(TypeError, peak, [(1,x)])
    fails(ValueError, seek, [(1,2)], strict=(1,))
    fails(ValueError, seek, [(1,2)], strict=(0,False))
    fails(ValueError, seek, [(1,2)]*64)
    fails(ValueError, seek, [(1,)*17])
    fails(ValueError, peak, [(1,0)], limit=-1)
    check(not verify([(1,0)], Proof((), (1,))), "short point")
    check(not verify([(1,0)], Proof((0,), ())), "missing price")
    print(f"LP PASS {total} polygons ({empty} empty), 196 intervals, tampering and limits")


def spaces():
    def span(rows, p):
        return {tuple(sum(k*r[j] for k, r in zip(coeffs, rows, strict=True)) % p
                      for j in range(2)) for coeffs in product(range(p), repeat=len(rows))}

    total = 0
    for p in (2, 3):
        vectors = list(product(range(p), repeat=2))
        families = [(), *combinations(vectors, 1), *combinations(vectors, 2)]
        for A in families:
            U = basis(iter(A), p)
            check(span(A, p) == span(U, p) and len(U) == rank(A, p), "basis")
            for B in families:
                common = intersection(A, B, p)
                check(span(common, p) == span(A, p) & span(B, p), "intersection")
                check(rank(common, p) == len(common), "dependent intersection")
                total += 1
    A = [(Q(1, 2), 1, 0), (1, 2, 0), (0, 1, 1)]
    B = [(1, 2, 1), (0, 0, -1)]
    common = intersection(A, B)
    check(len(common) == 1 and rank([*common, (1, 2, 0)]) == 1, "rational span")
    check(basis([(6,-1),(1,4)], 5) == ((1,4),), "normalized field entries")
    fails(ValueError, intersection, [[0]], [[0,0]])
    fails(ValueError, intersection, [], [[0],[1,1]])
    fails(TypeError, intersection, [[0]], [[False]])
    fails(ValueError, basis, [], 4)
    print(f"spaces PASS {total} finite intersections against enumerated spans")


def transforms():
    for d in range(7):
        v = [Q(i*i-2, i+1) for i in range(1 << d)]
        slow = tuple(sum((-1)**(i & j).bit_count()*x for i, x in enumerate(v))
                     for j in range(len(v)))
        check(walsh(iter(v)) == slow and walsh(slow, inverse=True) == tuple(v), "Walsh")
    check(walsh((1,0), inverse=True) == (Q(1,2),)*2, "Walsh normalization")
    for v in ((), (1,2,3)):
        fails(ValueError, walsh, v)
    for v in ([True], [0.0]):
        fails(TypeError, walsh, v)
    check(poly_mul([Q(1,2),1], [2,-1]) == (1,Q(3,2),-1), "rational convolution")
    check(poly_mul((1,2), (3,4), 5) == (3,0,3), "modular convolution")
    check(poly_mul([], [1,2]) == () and poly_mul([0], [1,0]) == (0,0), "zero factors")
    fails(TypeError, poly_mul, [Q(1,2)], [1], 5)
    fails(TypeError, poly_mul, [1], [True])
    fails(ValueError, poly_mul, [1], [1], 6)
    # Real part of (x + i y)^n, where x^2 + y^2 = 1.
    for x, y in ((Q(3,5), Q(4,5)), (Q(-5,13), Q(12,13)), (1,0), (0,1)):
        a, b = 1, 0
        for n in range(35):
            coefficients = chebyshev(n)
            check(len(coefficients) == n+1 and all(type(t) is int for t in coefficients),
                  "Chebyshev shape")
            check(sum(t*x**j for j,t in enumerate(coefficients)) == a, "Chebyshev value")
            a, b = a*x-b*y, a*y+b*x
    for n in (True, 1.0, -1):
        fails(ValueError, chebyshev, n)
    print("transforms PASS Walsh direct sums and inverse, convolution, 140 Chebyshev evaluations")


def grids():
    # 52F's budget LP, then 56S's depth family. Verify closed forms independently.
    def rows(a, c):
        return ((1,-1,0,0), (0,1,-1,-a), (0,0,1,1-c*a))

    axes = [(Q(1,4), Q(1,3), Q(2,5), Q(1,2)), (1,2)]
    results = list(sweep(axes, rows))
    check([key for key, _ in results] == list(product(*axes)), "complete LP grid")
    for (a, c), proof in results:
        check(proof.point[0] == 1-(c+1)*a and proof.weights == (1,1,1), "52F")
        check(slacks(rows(a,c), proof.point) == (0,0,0), "tight")
    depths = (*range(1,41),64,100)
    def model(m):
        g, z = 2**m-1, 2**(m-1)-1
        return ((1+2*g,-1,2+2*g), (g,6,g+1), (z-g,5,z-g), (z-g,2,z-g), (0,-1,0))
    family = list(sweep([depths], model))
    check(len(family) == 42, "56S grid size")
    for (m,), proof in family:
        check(proof.point[0] == 1+Q(5,5+9*(2**m-1)+2**(m-1)-1), "56S")
    ends = list(sweep([range(-1,2)], lambda b: [(1,b),(-1,0)], strict=iter([0])))
    check([r.point is None for _,r in ends] == [True, True, False], "strict LP grid")
    check(slacks([(2,1),(-1,0)], [Q(3,4)]) == (Q(-1,2), Q(3,4)), "signed slack")
    fails(ValueError, slacks, [(1,2)], [])
    fails(TypeError, slacks, [(1,2)], [1.0])
    fails(Unbounded, list, sweep([[1]], lambda a: [(-a,0)]))
    fails(BudgetExceeded, list, sweep([[1]], lambda a: [(a,1,0),(a,-1,0)], limit=0))

    def bills(a, c):
        return [(a*c,1), (a*c,1), (a+c,2), (a,c)]
    data = verify_table(map(iter,axes), bills, strict=[1])
    check(data.cases == 8 and data.margins == (0,0,Q(-1,2),Q(1,2)), "column margins")
    check(data.witnesses == ((Q(1,2),2),)*3+((Q(1,2),1),), "tightest cases")
    check(not data and data.violations == (1,2), "strict equality and negative margin")
    check(verify_table([[1,2]], lambda n: [(n, 3)], strict=[0]), "valid")
    for bad in ([], [()], [[1],[]]):
        fails(ValueError, verify_table, bad, bills)
    for bad in [True, 1.0, "3"]:
        fails(TypeError, verify_table, [[bad]], lambda n: [(0,1)])
        fails(TypeError, verify_table, [[0]], lambda n: [(0,bad)])
    fails(ValueError, verify_table, [[1]], lambda n: [])
    fails(ValueError, verify_table, [[1,2]], lambda n: [(0,1)]*n)
    fails(ValueError, verify_table, [[1]], lambda n: [(1,1)], strict=[1])
    print("grids PASS 8 + 42 LPs, open endpoints, margins, invalid tables and limits")


def survivor_witnesses():
    # 56F L959. Compose not-all-equal on three disjoint triples, then
    # compute the degree and a packing independently of the three-bit panel.
    def nae(values):
        return int(len(set(values)) > 1)

    table = [nae(nae(bits[i:i+3]) for i in (0,3,6))
             for bits in product(range(2), repeat=9)]
    degree = max(i.bit_count() for i, c in enumerate(walsh(table)) if c)
    singles = sum(table[0] != table[1 << i] for i in range(9))
    check((degree, singles) == (4,9) and 2*degree < singles <= 2*degree**2, "56F")

    # 56S L1208. Projecting onto the last two bits hides the wrong mass.
    words = list(product(range(2), repeat=4))
    both = [z for z in words if not z[0] and not z[1]]
    either = [z for z in words if not z[0] or not z[1]]
    size = 2**(4-rank([(1,0,0,0),(0,1,0,0)], 2))
    check(len(both) == size and len(either) == 3*size, "56S")
    check({z[2:] for z in both} == {z[2:] for z in either}, "56S projection")

    # 56W L242. Every input is a tie for the complete four-bit bank.
    scores = [sum((a ^ x).bit_count() <= 2 for a in range(16)) for x in range(16)]
    check(scores == [11]*16 and sum(s >= 11 for s in scores) == 16
          and not any(s > 11 for s in scores), "56W")
    print("witnesses PASS 56F packing, 56S fiber cardinality, 56W exact ties")


def edits():
    raw = b'''"""42 + 11"""
def reject():
    return 99 + 123
def f(x, y, fault=None):
    if fault == "drop":
        return 999
    print(f"{x:10}", 1+2)
    label = "%03d" % (x+2)
    if x < y <= 3 and not y:
        return x + y - x * y // 2
    return x >= y or x > -3 or x == y or x != y
'''
    candidates = Candidates(raw, None)
    candidates.visit(ast.parse(raw))
    pool = candidates.edits
    check({e.line for e in pool} == {9,10,11}, "exclude display and controls")
    check({e.kind for e in pool} >= {"guard","return","comparison","integer",
                                   "arithmetic","boolean","not"}, "mutation classes")
    check(sum(e.kind == "comparison" for e in pool) == 6, "chained comparisons")
    check(sum(e.kind == "arithmetic" for e in pool) == 4, "arithmetic flips")
    check(any(e.before == "-3" and e.after == "-4" for e in pool), "negative constant")
    for e in pool:
        compile(e.apply(raw), "mutant", "exec")
    raw = b"if mutation == 'outside' and x < 5:\r\n    x = 666\r\ny = 2\r\n"
    visitor = Candidates(raw, None)
    visitor.visit(ast.parse(raw))
    check(len(visitor.edits) == 2 and visitor.edits[0].apply(raw) ==
          raw.replace(b"y = 2", b"y = (1)"), "compound fault guard and CRLF")
    check(sample(pool, 51, 5) == sample(pool, 51, 12)[:5], "stable prefix")
    check(len(set(sample(pool, 57, 999))) == len(pool), "sampling without replacement")
    print("edits PASS mutation families, controls and deterministic sampling")


def mutation_cli():
    script = Path(__file__).with_name("mutate.py")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        probe = folder / "probe_seam_test.py"

        def run(source, *options, code=0, warning=False):
            probe.write_bytes(source.encode())
            before = probe.stat().st_mtime_ns
            cmd = [sys.executable, "-B", *(["-O"] if sys.flags.optimize else []),
                   str(script), str(probe), "--json", *options]
            if hasattr(os, "sched_getaffinity"):
                cmd += ["--core", str(min(os.sched_getaffinity(0)))]
            result = subprocess.run(cmd, capture_output=True, timeout=15)
            check(result.returncode == code, (result.stdout, result.stderr))
            check((b"WARNING assert" in result.stderr) == warning, "assert warning")
            check(probe.read_bytes() == source.encode() and probe.stat().st_mtime_ns == before
                  and list(folder.iterdir()) == [probe], "source and directory untouched")
            return json.loads(result.stdout)

        options = ("--lines","2-2","--seed","57","--check-opt")
        weak = 'x = 4\ny = x < x\nprint("ok")\n'
        strong = weak + 'if y:\n    raise RuntimeError("tie")\n'
        first = run(weak, *options)
        check(first == run(weak, *options), "repeatable JSON")
        check(first["counts"] == {"SURVIVED":1} and first["mutants"][0]["parity"], "weak")
        check(run(strong, *options)["counts"] == {"KILLED_EXC":1}, "strong")
        changed = run('π = 3\ny = π + π\nprint(y)', *options)
        check(changed["counts"] == {"KILLED_STDOUT":1}
              and changed["mutants"][0]["after"] == "π - π", "Unicode source locations")
        trap = run(weak + 'assert not y\n', *options, warning=True)
        m = trap["mutants"][0]
        check(trap["optimized_counts"] == {"SURVIVED":1}, "optimized summary")
        check(trap["assert_lines"] == [4] and m["status"] == "KILLED_EXC" and
              m["optimized"]["status"] == "SURVIVED" and not m["parity"], "assert trap")
        dead = run("if False:\n    assert False\ndef f():\n    return\n    assert 1\n")
        check(not dead["assert_lines"] and not dead["mutants"], "dead assertions")
        for bad in ('print(__debug__)', 'import sys\nprint("warn",file=sys.stderr)',
                    'raise ValueError("bad")'):
            data = run(bad, code=2)
            check("error" in data and len(data["baseline"]) == 2 and not data["mutants"],
                  "reject invalid baseline")
        wait = run('x = 0\nwhile x != x:\n    pass', "--lines","2-2","--timeout","0.25")
        check(wait["counts"] == {"TIMEOUT":2}, "mutant timeout")
        run('while True: pass', "--timeout","0.25", code=2)
        isolated = run('from pathlib import Path\nPath("new").touch(exist_ok=False)\n'
                       'Path(__file__).write_text("overwritten")\n' + weak, "--limit","1")
        check(len(isolated["mutants"]) == 1, "fresh directory for every process")
    print("mutate PASS weak/strong probes, -O, JSON, timeouts, isolation and source integrity")


def load_tests(loader, tests, pattern):
    """Include the original standalone checks in unittest discovery."""
    for group in (matrices, polygons, spaces, transforms, grids, survivor_witnesses,
                  edits, mutation_cli):
        tests.addTest(unittest.FunctionTestCase(group))
    return tests


if __name__ == "__main__":
    matrices()
    polygons()
    spaces()
    transforms()
    grids()
    survivor_witnesses()
    edits()
    mutation_cli()
