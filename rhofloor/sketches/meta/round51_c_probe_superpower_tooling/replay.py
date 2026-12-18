"""Run archived workloads from local Git objects. --bench adds variable timing output."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
from statistics import median
from subprocess import check_output
import sys
from time import perf_counter_ns

from echelon import rank, solve
from peak import BudgetExceeded, peak, seek, verify
from test_tools import check, fails


# Log exponents only. The first coordinate is the proposed gain.
# 49S powers() uses f, k, j.
R49 = [(3,-1,0,0), (3,1,-1,0), (3,1,1,1)]
# 50S section 2 uses f, y (high cover), c (cuts), z, u (threshold k0),
# v (threshold k1), t (all terminals). Each final entry is the RHS.
R50 = [
    (2,-1,-1, 0, 0, 0, 0, 0),  # 2f-y <= c
    (1, 1,-1, 0, 0, 0, 0, 0),  # f+y <= c
    (1, 0, 1,-1,-1, 0, 0, 0),  # c+f-u <= z
    (1, 0, 0, 1, 0,-1, 0, 0),  # z+f-v <= 0
    (0, 0, 1, 0, 0, 0,-1, 0),  # c <= t
    (0, 0, 0, 1, 0, 0,-1, 0),  # z <= t
    (1, 1, 0, 0, 1, 0, 1, 1),  # t+y+f+u <= 1
    (2, 1, 0, 0, 0, 1, 1, 1),  # t+y+2f+v <= 1
]


def source(tag):
    pins = {"48i": "c2a3c936", "48s": "8ec0163f", "49s": "39ee6380", "50w": "5170e278",
            "46s": "d723ecb4", "47s": "a1bbd8cc", "49i": "c1e1db0b"}
    rev = pins[tag]
    root = Path(__file__).resolve().parents[4]
    paths = check_output(["git", "ls-tree", "-r", "--name-only", rev,
                          "rhofloor/sketches/blueprints"], cwd=root, text=True)
    path, = (s for s in paths.splitlines() if s.endswith(f"/probe_seam{tag}.py"))
    return check_output(["git", "show", f"{rev}:{path}"], cwd=root, text=True)


def probe(tag, change=None):
    # Only the reviewed, pinned snapshots above. Never rewrite a sibling checkout.
    text = source(tag)
    if change:
        old, new = change
        check(text.count(old) == 1, ("nonunique mutation", old))
        text = text.replace(old, new)
    env = {"__name__": "archived"}
    exec(compile(text, f"probe_seam{tag}.py", "exec"), env)
    return env


def output(fn):
    with redirect_stdout(StringIO()) as buf:
        fn()
    return buf.getvalue()


def bench(name, before, after, repeats=5, loops=1):
    if "--bench" not in sys.argv:
        return
    times = [[], []]
    for rep in range(repeats):
        for i in ((0,1) if rep % 2 == 0 else (1,0)):
            fn = (before, after)[i]
            start = perf_counter_ns()
            for _ in range(loops):
                fn()
            times[i].append((perf_counter_ns()-start)/loops/10**6)
    old, new = map(median, times)
    print(f"{name} median {repeats}x{loops} {old:.3f} -> {new:.3f} ms ({old/new:.2f}x)")


def ranks():
    for tag, test, helper, count in [("48i","projection_tests","eliminate",12308),
                                     ("49s","common_remainder","rank",19256)]:
        env = probe(tag)
        old = env[helper]
        cases = []

        def record(a, p):
            expected = old(a, p)
            cases.append((a, p, expected))
            return expected

        env[helper] = record
        baseline = output(env[test])
        check(len(cases) == count, tag)
        env[helper] = rank
        check(output(env[test]) == baseline, "probe output")
        check(all(rank(a,p) == r for a,p,r in cases), "rank disagreement")
        print(tag, len(cases), "rank calls PASS")
        bench(tag, lambda: [old(a,p) for a,p,_ in cases], lambda: [rank(a,p) for a,p,_ in cases])

    # Stress reuse outside the original domains. These are not claims of bad theorems.
    check(probe("46s")["ternary_rank"]([[3]]) == 1 and rank([[3]], 3) == 0, "reduction")
    a = [[2,1], [1,2]]
    check(probe("47s")["field_rank"](5,a) == 1 and rank(a,5) == 2, "inverse")
    check(probe("49i")["rank"]([[1],[0,1]], 3) == 1, "truncation")
    fails(ValueError, rank, [[1],[0,1]], 3)
    print("3 out-of-domain reuse traps reproduced")


def adapter(matrix, n, p=None):
    check(all(len(r) == n+1 for r in matrix), "augmented width")
    a = solve([r[:-1] for r in matrix], [r[-1] for r in matrix], p)
    return (None if a.x is None else list(a.x)), a.rank


def tomography():
    w = probe("50w")
    old = w["solve"]
    baseline = output(w["tomography"])
    decoded = output(w["decoder_checks"])
    w["solve"] = adapter
    check(output(w["tomography"]) == baseline and output(w["decoder_checks"]) == decoded,
          "50W output")
    print(baseline.strip(), decoded.strip())
    primes = (2,3,5,7,11,13)
    for size, ps, expected in [(8, primes[:4], 62), (14, primes, 196)]:
        box = list(product(range(8) if size == 8 else range(-7,7), repeat=2))
        hist = {x: 1 if size == 8 else (17*x[0]+11*x[1]+3*x[0]*x[1]) % 13 for x in box}
        data = w["bins"](hist, ps)
        A = [[int((i%p, j%p) == y) for i,j in box] for p,y in data]
        b = list(data.values())
        aug = [r+[v] for r,v in zip(A,b,strict=True)]
        answer = solve(A,b)
        check(answer.rank == expected and answer.x is not None, "rank")
        # A nonzero minor modulo 101 is nonzero over Q. Independent dense path.
        minor = [[A[i][j] for j in answer.cols] for i in answer.rows]
        check(rank(minor, 101) == expected, "lower bound")
        free = [j for j in range(len(box)) if j not in answer.cols]
        check(len(free) == len(answer.kernel) == len(box)-expected, "nullity")
        for k, v in zip(free, answer.kernel, strict=True):
            check(all(v[j] == (j == k) for j in free), "kernel independence")
            check(all(x in (-1,0,1) for x in v) and sum(map(abs,v)) == 8, "trade")
            shifted = {x: 1+int(t) for x,t in zip(box,v,strict=True)}
            check(shifted != hist and w["bins"](shifted, ps) == data, "distinct histograms")
        if size == 14:
            check(answer.x == tuple(hist.values()), "exact reconstruction")
            bad = [b[0]+1, *b[1:]]
            y = solve(A,bad).conflict
            check(y is not None and sum(x*t for x,t in zip(y,bad,strict=True)) == 1, "bad RHS")
            check(all(sum(y[i] for i,x in enumerate(col) if x) == 0
                      for col in zip(*A, strict=True)), "left witness")
        check(adapter(aug,len(box)) == old(aug,len(box)), "particular solution")
        bench(f"50W {len(A)}x{len(box)}", lambda: old(aug,len(box)), lambda: adapter(aug,len(box)), 3)

    # Seed guard deletions separately, using the original 50W solver throughout.
    w["solve"] = old
    signed = dict.fromkeys(box, 1)
    signed[box[0]] = -1
    negative = w["bins"](signed, primes)
    small = [(x,) for x in (0,16,21,25)]
    fractional = {k: int(v) for k,v in w["bins"](dict.fromkeys(small,Q(1,2)), (2,3,5)).items()}
    check(min(negative.values()) == 1 and sum(fractional.values()) == 6, "positive bins")
    for change, points, bins, wrong in [
        (("x < 0 or ", ""), box, negative, signed),
        (("int(x) != x", "False"), small, fractional, dict.fromkeys(small,0)),
    ]:
        mutant = probe("50w", change)
        check(output(mutant["tomography"]) == baseline, "unexpected mutant kill")
        check(w["recover"](points,bins) is None and mutant["recover"](points,bins) == wrong,
              "guard not distinguished")
    print("50W rank bounds, two 8-cell trades, left witness, two guard mutants PASS")


def exponents():
    for rows, value, cost in [(R49,Q(1,12),2), (R50,Q(4,21),9)]:
        result = peak(rows, limit=cost)
        check(verify(rows, result) and result.point[0] == value, "optimality")
        fails(BudgetExceeded, peak, rows, limit=cost-1)
        beyond = [*rows, (-1,)+(0,)*(len(rows[0])-2)+(-value,)]
        cert = seek(beyond, strict=[len(rows)])
        check(cert.point is None and verify(beyond, cert, strict=[len(rows)]), "no strict gain")
        print("gain", value, "point", *result.point, "weights", *result.weights)

    # 48S mixed branch h=2, mu=1/2, delta=1/8.
    mixed = [(2,Q(1,6)), (1,Q(1,6)-Q(1,8))]
    opt = peak(mixed)
    check(opt.point == (Q(1,24),) and verify(mixed,opt), "mixed")
    # 49N directions(), lines 182–191. Find the Farkas weights from the leaf.
    leaf = [(-1,-1,0,-1), (0,0,-1,-1), (1,0,1,1), (0,1,0,0)]
    cert = seek(leaf)
    check(cert.point is None and verify(leaf,cert,strict=()), "infeasible leaf")
    for i in range(len(leaf)):
        rest = leaf[:i]+leaf[i+1:]
        model = seek(rest)
        check(model.point is not None and verify(rest,model,strict=()), "essential row")
    print("49N leaf weights", *cert.weights, "all four deletions feasible")

    # A 25-sample sweep of just the 49S cost rows, using the original fixed k,j.
    def sweep():
        k, j = Q(1,4), Q(1,2)
        for i in range(25):
            f = Q(i,288)
            cuts = 2*f
            edges = cuts+f+k
            costs = (cuts+f-k, edges-j, edges+j-1)
            check(max(costs) <= 0 and len(set(costs)) == 1, "replay")
            check((max(costs) == 0) == (f == Q(1,12)), "boundary")
    sweep()
    bench("49S sweep vs solve+verify", sweep, lambda: verify(R49,peak(R49)), loops=100)

    for tag, change, rows, rejected in [
        # h=8, delta=0, x=(1-mu)/24. Seek x below the strengthened claim.
        ("48s", ("z > 0 and max(h*z, delta+", "z >= Q(1,576) and max(h*z, delta+"),
         [(-1,0), (1,1), (-1,24*Q(1,576)-1)], lambda mu: (1-mu)/24 < Q(1,576)),
        # alpha=1/2, rho=5/2, s=(1-epsilon)/4.
        ("50w", ("s > 0 and d/2+4*a", "s >= F(19,80) and d/2+4*a"),
         [(-1,0), (1,Q(1,10)), (-1,4*Q(19,80)-1)], lambda eps: (1-eps)/4 < Q(19,80)),
    ]:
        baseline = output(probe(tag)["exponents"])
        check(output(probe(tag,change)["exponents"]) == baseline, "unexpected grid kill")
        cert = seek(rows, strict=(1,2))
        check(verify(rows,cert,strict=(1,2)) and rejected(*cert.point), "outside grid")
        print(tag, "survived original grid, killed at", *cert.point)


if __name__ == "__main__":
    ranks()
    exponents()
    tomography()
