"""Exact linear systems, row spaces and transforms. Coefficients are ints, or also Fractions over Q."""
from fractions import Fraction
from math import gcd, isqrt, lcm
from typing import NamedTuple


class Solution(NamedTuple):
    rows: tuple       # rows and cols index an invertible minor
    cols: tuple
    x: tuple | None   # particular solution, free coordinates zero
    kernel: tuple     # basis, one vector per free coordinate
    conflict: tuple | None  # y A = 0, y b = 1 iff inconsistent

    @property
    def rank(self):
        return len(self.cols)


def _field(p):
    if type(p) is int and p in (2, 3):
        return
    if p is not None and (type(p) is not int or not 2 <= p < 2**31 or
                          any(p % d == 0 for d in range(2, isqrt(p)+1))):
        raise ValueError("expected a prime below 2^31 or None for Q")


def _reduce(A, b, p):
    _field(p)
    n = None
    basis = {}
    bad = None
    for i, (a, rhs) in enumerate(zip(A, b, strict=True)):
        if n is None:
            n = len(a)
        if len(a) != n:
            raise ValueError("ragged matrix")
        row = {}
        den = 1
        for j, x in enumerate((*a, rhs)):
            if type(x) is not int:
                if p or type(x) is not Fraction:
                    raise TypeError("int required, Fraction also allowed over Q")
                if x.denominator == 1:
                    x = x.numerator
                else:
                    den = lcm(den, x.denominator)
            if p:
                x %= p
            if x:
                row[j] = x
        if den != 1:
            row = {j: int(x*den) for j, x in row.items()}

        # Each pivot is its row's leftmost nonzero. Arrival order is irrelevant.
        while row:
            k = min(row)
            if k == n:
                bad = i
                break
            if k not in basis:
                basis[k] = (i, row)
                break
            prev = basis[k][1]
            a0, a1 = prev[k], row[k]
            if p:
                factor = a1 * pow(a0, -1, p) % p
            else:
                g = gcd(a0, a1)
                scale, factor = a0 // g, a1 // g
                if scale != 1:
                    row = {j: v*scale for j, v in row.items()}
            for j, v in prev.items():
                w = row.get(j, 0) - factor*v
                if p:
                    w %= p
                if w:
                    row[j] = w
                else:
                    row.pop(j, None)
            if not p and abs(a0) > 1 and (g := gcd(*row.values())) > 1:
                row = {j: v//g for j, v in row.items()}
    return n or 0, basis, bad


def rank(A, p=None):
    """Rank only. Avoid constructing a potentially large nullspace."""
    if p is None:
        rows = tuple(A)
        return len(_reduce(rows, (0,)*len(rows), p)[1])
    _field(p)
    # Rank-only probes often make thousands of calls on tiny dense matrices.
    pivots = {}
    n = None
    for row in A:
        if n is None:
            n = len(row)
        if len(row) != n:
            raise ValueError("ragged matrix")
        if p == 2:
            mask = 0
            for v in row:
                if type(v) is not int:
                    raise TypeError("prime fields require ints")
                mask = (mask << 1) | (v & 1)
            while mask:
                k = mask.bit_length()
                if k not in pivots:
                    pivots[k] = mask
                    break
                mask ^= pivots[k]
            continue
        r = []
        for v in row:
            if type(v) is not int:
                raise TypeError("prime fields require ints")
            r.append(v % p)
        for k in range(n):
            if c := r[k]:
                if k not in pivots:
                    inv = pow(c, -1, p)
                    pivots[k] = r if inv == 1 else [x*inv % p for x in r]
                    break
                r = [(x-c*y) % p for x, y in zip(r, pivots[k], strict=True)]
    return len(pivots)


def solve(A, b, p=None):
    """Solve A x = b. An empty row list denotes a 0 by 0 system."""
    A, b = tuple(map(tuple, A)), tuple(b)
    n, basis, bad = _reduce(A, b, p)
    cols = tuple(sorted(basis))
    rows = tuple(basis[k][0] for k in cols)

    def back(free=None):
        x = [0]*n + [-1 if free is None else 0]
        if free is not None:
            x[free] = 1
        for k in reversed(cols):
            row = basis[k][1]
            t = -sum(v*x[j] for j, v in row.items() if x[j])
            x[k] = t*pow(row[k], -1, p) % p if p else Fraction(t) / row[k]
        return tuple(x[:-1])

    kernel = tuple(back(j) for j in range(n) if j not in basis)
    if bad is None:
        return Solution(rows, cols, back(), kernel, None)

    # Only on contradiction, express the offending row in the final row basis.
    # The chosen pivot columns suffice. The minor is square and nonsingular.
    minor_t = [[A[i][j] for i in rows] for j in cols]
    weights = solve(minor_t, [A[bad][j] for j in cols], p).x
    y = [0]*len(b)
    y[bad] = 1
    for i, w in zip(rows, weights, strict=True):
        y[i] = -w
    gap = sum(u*v for u, v in zip(y, b, strict=True))
    factor = pow(gap, -1, p) if p else 1 / Fraction(gap)
    conflict = tuple(u*factor % p if p else u*factor for u in y)
    return Solution(rows, cols, None, kernel, conflict)


def basis(rows, p=None):
    """Independent original rows in pivot order, reduced modulo p if supplied."""
    rows = tuple(map(tuple, rows))
    _, pivots, _ = _reduce(rows, (0,)*len(rows), p)
    chosen = (rows[pivots[k][0]] for k in sorted(pivots))
    return tuple(tuple(x % p for x in row) if p else row for row in chosen)


def intersection(A, B, p=None):
    """Basis of the common row span over Q or F_p. Empty families span zero."""
    A, B = tuple(map(tuple, A)), tuple(map(tuple, B))
    if A and B and len(A[0]) != len(B[0]):
        raise ValueError("different ambient dimensions")
    U, V = basis(A, p), basis(B, p)
    if not U or not V:
        return ()
    # A relation u U + v V = 0 maps bijectively to u U since both
    # coefficient maps on the independent families are injective.
    columns = tuple(zip(*U, *V, strict=True))
    relations = solve(columns, (0,)*len(columns), p).kernel

    def project(row, col):
        value = sum(row[i]*col[i] for i in range(len(U)))
        return value % p if p else value

    return tuple(tuple(project(r, c) for c in columns) for r in relations)


def walsh(values, *, inverse=False):
    """Unnormalized Walsh–Hadamard transform in binary mask order. Inverse divides by n."""
    a = list(values)
    n = len(a)
    if not n or n & (n-1):
        raise ValueError("expected a positive power of two")
    if any(type(x) not in (int, Fraction) for x in a):
        raise TypeError("use int or Fraction")
    step = 1
    while step < n:
        for start in range(0, n, 2*step):
            for i in range(start, start+step):
                x, y = a[i], a[i+step]
                a[i], a[i+step] = x+y, x-y
        step *= 2
    return tuple(Fraction(x, n) for x in a) if inverse else tuple(a)


def poly_mul(a, b, p=None):
    """Dense product, constant first, length m+n-1. Empty input gives ()."""
    _field(p)
    a, b = tuple(a), tuple(b)
    allowed = (int,) if p else (int, Fraction)
    if any(type(x) not in allowed for x in (*a, *b)):
        raise TypeError("int required, Fraction also allowed over Q")
    if not a or not b:
        return ()
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return tuple(v % p for v in c) if p else tuple(c)


def chebyshev(n):
    """Integer coefficients of T_n, constant first, including intervening zeros."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer degree")
    prev, cur = (1,), (0, 1)
    for _ in range(1, n):
        # T_(k+1) = 2x T_k - T_(k-1)
        new = [0] + [2*c for c in cur]
        for i, c in enumerate(prev):
            new[i] -= c
        prev, cur = cur, tuple(new)
    return cur if n else prev
