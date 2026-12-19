"""Tiny exact LPs by Fourier–Motzkin projection. Rows encode a.x <= b as (*a,b)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, gcd, isqrt, lcm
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


def _rational(x):
    if type(x) not in (int, Q):
        raise TypeError("use int or Fraction")
    return Q(x)


@dataclass(frozen=True)
class Interval:
    """Closed rational enclosure. A single argument denotes a point."""
    lo: Q
    hi: Q

    def __init__(self, lo, hi=None):
        lo = _rational(lo)
        hi = lo if hi is None else _rational(hi)
        if lo > hi:
            raise ValueError("reversed interval")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    def __contains__(self, x):
        return self.lo <= _rational(x) <= self.hi

    def __add__(self, other):
        other = _interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -_interval(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = _interval(other)
        corners = (self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi)
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = _interval(other)
        if 0 in other:
            raise ZeroDivisionError("divisor contains zero")
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return _interval(other) / self


def _interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def _precision(bits):
    if type(bits) is not int or bits < 0:
        raise ValueError("expected nonnegative integer precision")
    return 1 << bits


def sqrt_interval(x, bits=64):
    """Enclose sqrt(x) to within 2**-bits at each endpoint."""
    x, scale = _interval(x), _precision(bits)
    if x.lo < 0:
        raise ValueError("negative radicand")

    def bound(t, upper):
        a, b = t.numerator, t.denominator
        u, v = isqrt(a), isqrt(b)
        if u*u == a and v*v == b:
            return Q(u, v)
        k = isqrt(a * scale**2 // b)
        return Q(k + upper, scale)

    return Interval(bound(x.lo, 0), bound(x.hi, 1))


def _ln_unit(x, bits):
    # For 1 <= x <= 2, z <= 1/3. Bound the omitted positive tail of
    # 2 * atanh(z) by replacing every denominator with the first omitted.
    z = (x - 1) / (x + 1)
    power, total = z, Q(0)
    # Each term reduces the power by at least three bits (z*z <= 1/9).
    terms = (bits + 9) // 3
    for i in range(terms):
        total += 2 * power / (2*i + 1)
        power *= z*z
    return Interval(total, total + 2 * power / ((2*terms + 1) * (1 - z*z)))


def log2_interval(x, bits=64):
    """Monotone endpoint bounds via range reduction and rational log series."""
    x, scale = _interval(x), 4 * _precision(bits)
    if x.lo <= 0:
        raise ValueError("logarithm requires positive endpoints")
    ln2 = _ln_unit(Q(2), bits)

    def bound(t, upper):
        k = t.numerator.bit_length() - t.denominator.bit_length()
        unit = t / Q(2)**k
        if unit < 1:
            k -= 1
            unit *= 2
        if unit == 1:
            return Q(k)
        enclosure = _ln_unit(unit, bits) / ln2
        ticks = ceil(enclosure.hi * scale) if upper else floor(enclosure.lo * scale)
        return k + Q(ticks, scale)

    return Interval(bound(x.lo, False), bound(x.hi, True))


class Witness(NamedTuple):
    case: str
    breakpoint: Q
    sign: int  # -1 left limit, 0 exact tie, +1 right limit
    slack: Q   # cap - cost


class Scan(NamedTuple):
    sites: int
    minima: dict
    worst: Witness


def _breakpoints(values):
    points = sorted(set(map(_rational, values)))
    if not points:
        raise ValueError("empty breakpoint domain")
    return points


def scan_breakpoints(breakpoints, point, checker):
    """Check every tie and both inward limits on a closed interval.

    checker(point, d, sign) returns {case: exact slack}. Use symbolic signs
    at d, never a numerical offset. The caller supplies all breakpoints and
    must justify why the endpoint checks suffice between consecutive points.
    """
    points = _breakpoints(breakpoints)
    point = tuple(map(_rational, point))
    minima = {}
    sites = 0
    for d in points:
        for sign in (-1, 0, 1):
            if (sign < 0 and d == points[0]) or (sign > 0 and d == points[-1]):
                continue
            gaps = checker(point, d, sign)
            if not gaps or (sites and gaps.keys() != minima.keys()):
                raise ValueError("empty or inconsistent breakpoint cases")
            for case, gap in gaps.items():
                if type(case) is not str or not case:
                    raise ValueError("expected a named case")
                gap = _rational(gap)
                if case not in minima or gap < minima[case].slack:
                    minima[case] = Witness(case, d, sign, gap)
            sites += 1
    return Scan(sites, minima, min(minima.values(), key=lambda w: w.slack))


class Separation(NamedTuple):
    active: tuple
    proof: Proof
    scan: Scan | None  # None iff the active subset proved infeasible
    violations: tuple  # in cut order, including the last infeasibility witness


def cegis_rational_lp(rows, breakpoints, checker, separate, *, limit=4096):
    """Maximize coordinate zero, starting with a bounded relaxation.

    checker follows scan_breakpoints. separate(witness) must reconstruct a
    valid linear row (*a, b) for that case and side, with slack b - a.x.
    The checker must evaluate affine slacks also at zero and the unit
    vectors so each cut can be checked coefficient by coefficient. Only
    violated rows enter the LP. verify(active, proof) replays its upper
    bound or contradiction.
    LP limits propagate as unknown, never as an infeasibility certificate.
    """
    active = _rows(rows)
    points = _breakpoints(breakpoints)
    violations = []
    while True:
        proof = peak(active, limit=limit)
        if not verify(active, proof):
            raise ArithmeticError("active LP failed independent replay")
        if proof.point is None:
            return Separation(active, proof, None, tuple(violations))
        scan = scan_breakpoints(points, proof.point, checker)
        witness = scan.worst
        if witness.slack >= 0:
            return Separation(active, proof, scan, tuple(violations))
        row = tuple(separate(witness))
        if slacks([row], proof.point) != (witness.slack,):
            raise ArithmeticError(("cut disagrees with checker", witness))
        # Agreement just at the rejected point cannot validate a cut. For
        # affine slacks the origin and n coordinate vectors determine it.
        n = len(proof.point)
        for j in range(-1, n):
            probe = tuple(Q(int(i == j)) for i in range(n))
            gap = checker(probe, witness.breakpoint, witness.sign)[witness.case]
            if slacks([row], probe) != (_rational(gap),):
                raise ArithmeticError(("incorrect cut coefficient", j, witness))
        if len(active) == 64:
            raise BudgetExceeded("active row limit")
        active += (row,)
        violations.append(witness)
