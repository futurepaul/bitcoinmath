"""Tiny exact LPs by Fourier–Motzkin projection. Rows encode a.x <= b as (*a,b)."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
from typing import NamedTuple


class Proof(NamedTuple):
    point: tuple | None   # None means infeasible
    weights: tuple        # nonnegative multipliers in input order


class BudgetExceeded(RuntimeError):
    """Search stopped. No mathematical conclusion."""


class Unbounded(ValueError):
    """No finite maximum. Use seek for feasibility alone."""


def _rows(rows):
    rows = tuple(map(tuple, rows))
    if not rows or not 2 <= len(rows[0]) <= 17 or len(rows) > 64:
        raise ValueError("expected 1..64 rows in 1..16 variables")
    for row in rows:
        if len(row) != len(rows[0]):
            raise ValueError("ragged constraints")
        if any(type(x) not in (int, Q) for x in row):
            raise TypeError("use int or Fraction")
    return rows


def _indices(strict, n):
    ids = tuple(strict)
    if any(type(i) is not int or not 0 <= i < n for i in ids):
        raise ValueError("bad strict row index")
    return set(ids)


def peak(rows, *, limit=4096):
    """Maximize the FIRST coordinate, all variables free. Closed constraints."""
    rows = _rows(rows)
    if type(limit) is not int or limit < 0:
        raise ValueError("limit must be a nonnegative integer")
    m, n = len(rows), len(rows[0])-1
    # Each row carries its RHS at index n, followed by its provenance.
    live = []
    for i, raw in enumerate(rows):
        d = lcm(*(x.denominator for x in raw))
        live.append(tuple(int(x*d) for x in raw) + (0,)*i + (d,) + (0,)*(m-i-1))

    def combine(a, b, k):
        # a[k] > 0 > b[k]. Only positive scales preserve the inequality.
        u, v = -b[k], a[k]
        row = tuple(u*x+v*y for x, y in zip(a, b, strict=True))
        g = gcd(*row)
        return tuple(x//g for x in row) if g > 1 else row

    def prices(r, divisor):
        return tuple(Q(x, divisor) for x in r[n+1:])

    history = []
    axes = list(range(1, n))
    while True:
        strongest = {}
        for r in live:
            if any(x.bit_length() > 4096 for x in r):
                raise BudgetExceeded("coefficient exceeds 4096 bits")
            g = gcd(*r[:n])
            if not g:
                if r[n] < 0:
                    return Proof(None, prices(r, -r[n]))
                continue
            direction = tuple(x//g for x in r[:n])
            old = strongest.get(direction)
            if old is None or r[n]*old[1] < old[0][n]*g:
                strongest[direction] = (r, g)
        live = [r for r, _ in strongest.values()]
        if not axes:
            break

        def cost(k):
            return sum(r[k] > 0 for r in live)*sum(r[k] < 0 for r in live)

        k = min(axes, key=cost)
        axes.remove(k)
        pos = [r for r in live if r[k] > 0]
        neg = [r for r in live if r[k] < 0]
        limit -= len(pos)*len(neg)
        if limit < 0:
            raise BudgetExceeded("projection pair limit")
        history.append((k, pos+neg))
        live = [r for r in live if not r[k]]
        live.extend(combine(a, b, k) for a in pos for b in neg)

    hi = next((r for r in live if r[0] > 0), None)
    lo = next((r for r in live if r[0] < 0), None)
    if hi is None:
        raise Unbounded("first coordinate unbounded above")
    point = [Q(hi[n], hi[0])] + [0]*(n-1)
    if lo and lo[0]*point[0] > lo[n]:
        r = combine(hi, lo, 0)
        return Proof(None, prices(r, -r[n]))
    for k, removed in reversed(history):
        # All other nonzero coordinates are fixed. Clip zero to the interval.
        for r in removed:
            rhs = r[n] - sum(r[j]*point[j] for j in range(n) if j != k and r[j])
            if r[k]*point[k] > rhs:
                point[k] = Q(rhs) / r[k]
    return Proof(tuple(point), prices(hi, hi[0]))


def seek(rows, *, strict=(), limit=4096):
    """Find a point or contradiction (up to 63 rows, 15 variables). strict indexes < rows."""
    rows = _rows(rows)
    ids = _indices(strict, len(rows))
    # A finite set of strict inequalities admits a common positive slack.
    lifted = [(int(i in ids), *r) for i, r in enumerate(rows)]
    lifted.append((1,) + (0,)*(len(rows[0])-1) + (1,))
    point, weights = peak(lifted, limit=limit)
    if point is None or point[0] <= 0:
        return Proof(None, weights[:-1])
    return Proof(point[1:], ())


def verify(rows, proof, *, strict=None):
    """Independent dot-product replay. For seek, pass strict (even if empty)."""
    rows = _rows(rows)
    ids = _indices(() if strict is None else strict, len(rows))
    x, w = proof
    if (x is not None and type(x) is not tuple) or type(w) is not tuple:
        return False
    if any(type(z) not in (int, Q) for z in (x or ()) + w):
        return False
    n = len(rows[0])-1

    def dot(a, b):
        return sum(u*v for u, v in zip(a, b, strict=True))

    if x is not None:
        if len(x) != n:
            return False
        for i, r in enumerate(rows):
            gap = r[-1] - dot(r[:-1], x)
            if gap < 0 or (gap == 0 and i in ids):
                return False
        if strict is not None:
            return not w
    if len(w) != len(rows) or min(w) < 0:
        return False
    total = tuple(dot(w, col) for col in zip(*rows, strict=True))
    if x is None:
        strict_zero = total[-1] == 0 and any(w[i] for i in ids)
        return not any(total[:-1]) and (total[-1] < 0 or strict_zero)
    return total == (1,) + (0,)*(n-1) + (x[0],)


def slacks(rows, point):
    """Return b - a.x in row order. Negative violates <= and zero binds."""
    rows, point = _rows(rows), tuple(point)
    if any(type(x) not in (int, Q) for x in point):
        raise TypeError("use int or Fraction")
    return tuple(r[-1] - sum(a*x for a, x in zip(r[:-1], point, strict=True))
                 for r in rows)


def _grid(axes):
    axes = tuple(map(tuple, axes))
    if not axes or not all(axes):
        raise ValueError("expected nonempty finite parameter axes")
    if any(type(x) not in (int, Q) for axis in axes for x in axis):
        raise TypeError("use int or Fraction")
    return product(*axes)


def sweep(axes, model, *, strict=None, limit=4096):
    """Yield (parameters, verified Proof) for every model(*parameters).

    Default maximizes coordinate zero. Supply strict (even ()) to use seek.
    Each LP has its own pair budget. Exceptions propagate, never skip cases.
    """
    if strict is not None:
        strict = tuple(strict)
    for params in _grid(axes):
        rows = _rows(model(*params))
        proof = (peak(rows, limit=limit) if strict is None else
                 seek(rows, strict=strict, limit=limit))
        if not verify(rows, proof, strict=strict):
            raise ArithmeticError(("certificate failed replay", params))
        yield params, proof


class Table(NamedTuple):
    cases: int
    margins: tuple     # minimum cap - cost in each column
    witnesses: tuple   # first parameter tuple attaining each minimum
    violations: tuple  # indices of failed columns, including strict ties

    def __bool__(self):
        return not self.violations


def verify_table(axes, table, *, strict=()):
    """Exhaust a finite grid of rational exponent inequalities.

    table(*params) yields a fixed nonempty sequence of (cost, cap) pairs.
    Check cost <= cap, or < for columns in strict. A failing table is falsey. Inspect its violations.
    """
    margins, witnesses = [], []
    for count, params in enumerate(_grid(axes), 1):
        pairs = tuple(table(*params))
        if count == 1:
            if not pairs:
                raise ValueError("empty exponent table")
            ids = _indices(strict, len(pairs))
        elif len(pairs) != len(margins):
            raise ValueError("ragged exponent table")
        for j, (cost, cap) in enumerate(pairs):
            if type(cost) not in (int, Q) or type(cap) not in (int, Q):
                raise TypeError("use int or Fraction")
            gap = cap - cost
            if count == 1:
                margins.append(gap)
                witnesses.append(params)
            elif gap < margins[j]:
                margins[j], witnesses[j] = gap, params
    violations = tuple(j for j, gap in enumerate(margins)
                       if gap < 0 or (j in ids and gap == 0))
    return Table(count, tuple(margins), tuple(witnesses), violations)
