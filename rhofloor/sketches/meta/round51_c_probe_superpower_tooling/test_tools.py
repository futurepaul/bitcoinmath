"""Standard library only. Every failure remains active under python -O."""
from fractions import Fraction as Q
from itertools import combinations, product

from echelon import rank, solve
from peak import BudgetExceeded, Proof, Unbounded, peak, seek, verify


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


if __name__ == "__main__":
    matrices()
    polygons()
