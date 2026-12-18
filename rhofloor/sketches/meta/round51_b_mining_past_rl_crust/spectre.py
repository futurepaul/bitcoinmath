"""Exact Boolean Fourier, punctured phase and endpoint interpolation witnesses."""
from fractions import Fraction
from functools import cache
import json
from math import comb, prod


def _rational(x):
    if type(x) not in (int, str, Fraction):
        raise ValueError("use integers or fraction strings")
    return Fraction(x)


def _bits(table):
    if not 1 <= len(table) <= 65536 or len(table) & (len(table)-1):
        raise ValueError("truth table length must be 2^n with 0 <= n <= 16")
    if isinstance(table, str) and not set(table)-set("01"):
        return list(map(int, table))
    if not isinstance(table, (list, tuple)) or any(
            type(v) not in (bool, int) or v not in (0, 1) for v in table):
        raise ValueError("expected a bit string or array of bits")
    return table


def walsh(table):
    """Unnormalized Walsh coefficients of (-1)^f, mask order, low bit first."""
    a = [1-2*v for v in _bits(table)]
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for i in range(start, start+step):
                a[i], a[i+step] = a[i]+a[i+step], a[i]-a[i+step]
        step *= 2
    return a


def _packing(bits, x):
    """Minimal changing masks suffice. Pack them exactly, branching on one free bit."""
    changed = [bits[x ^ mask] != bits[x] for mask in range(len(bits))]
    blocks = []
    for mask in range(1, len(bits)):
        # Smaller masks already record whether ANY submask changes the value.
        if any(changed[mask ^ (1 << j)] for j in range(mask.bit_length()) if mask >> j & 1):
            changed[mask] = True
        elif changed[mask]:
            blocks.append(mask)

    @cache
    def pack(free):
        if not free:
            return ()
        first = free & -free
        best = pack(free ^ first)
        for b in blocks:
            if b & first and b & free == b:
                option = (b,) + pack(free ^ b)
                if len(option) > len(best):
                    best = option
        return best

    return pack(len(bits)-1)


def spectrum(table, rho=None, coefficients=False):
    bits = _bits(table)
    size = len(bits)
    n = size.bit_length()-1
    if type(coefficients) is not bool:
        raise ValueError("coefficients must be boolean")
    a = walsh(bits)
    weight = [0]*(n+1)
    for mask, c in enumerate(a):
        weight[mask.bit_count()] += c*c
    if sum(weight) != size*size:
        raise ArithmeticError("Parseval mismatch")
    degree = max(i for i, w in enumerate(weight) if w)
    levels = [Fraction(w, size*size) for w in weight]
    tails = [sum(levels[i:]) for i in range(n+1)]
    sensitivity = [sum(v != bits[x ^ (1 << j)] for j in range(n)) for x, v in enumerate(bits)]
    influence = Fraction(sum(sensitivity), size)
    if influence != sum(i*w for i, w in enumerate(levels)):
        raise ArithmeticError("edge/Fourier mismatch")
    out = dict(n=n, degree=degree, levels=list(map(str, levels)), tails=list(map(str, tails)),
               sensitivity=max(sensitivity), sensitive_at=sensitivity.index(max(sensitivity)),
               influence=str(influence), block_sensitivity=None)
    if n <= 8:
        x, packing = max(((x, _packing(bits, x)) for x in range(size)), key=lambda p: len(p[1]))
        if not out["sensitivity"] <= len(packing) <= degree**2:
            raise ArithmeticError("block sensitivity inconsistent with degree")
        out.update(block_sensitivity=len(packing), blocks_at=x, blocks=packing)
    if coefficients:
        out.update(walsh=a, denominator=size)
    if rho is not None:
        p = _rational(rho)
        if not 0 <= p <= 1:
            raise ValueError("live probability rho must be in [0,1]")
        out["restricted_levels"] = [
            str(sum(levels[j]*comb(j, i)*p**i*(1-p)**(j-i) for j in range(i, n+1)))
            for i in range(n+1)]
    return out


def puncture(mod, widths, values):
    """Residue histograms of (delta_0 - uniform_nonzero) at one site at a time.

    Other sites are independently uniform on their nonzero words. The integer
    histogram retains the phase information without evaluating complex roots.
    """
    if (type(mod) is not int or not 2 <= mod <= 256 or not widths
            or any(type(w) is not int or w <= 0 for w in widths)
            or sum(widths) > 18 or len(values) != 1 << sum(widths)
            or any(type(x) is not int for x in values)):
        raise ValueError("need mod 2..256, positive widths totaling <=18, full integer table")
    sizes = [(1 << w)-1 for w in widths]
    hist = [[0]*mod for _ in sizes]
    ordinary = [0]*mod
    for x, v in enumerate(values):
        y, zeros = x, []
        for i, w in enumerate(widths):
            if not y & sizes[i]:
                zeros.append(i)
            y >>= w
        if not zeros:
            ordinary[v % mod] += 1
        elif len(zeros) == 1:
            i, = zeros
            hist[i][v % mod] += sizes[i]
    gaps = [[x-y for x, y in zip(row, ordinary)] for row in hist]
    if sum(ordinary) != prod(sizes) or any(map(sum, gaps)):
        raise ArithmeticError("puncture mass mismatch")
    return dict(denominator=prod(sizes), baseline=ordinary, gaps=gaps)


def lagrange(nodes, at=1, derivative=True, values=None):
    """Exact evaluation/derivative functional, including its norm on bounded node data."""
    if not 1 <= len(nodes) <= 65 or type(derivative) is not bool:
        raise ValueError("use 1..65 nodes and a boolean derivative")
    xs, t = list(map(_rational, nodes)), _rational(at)
    if len(set(xs)) != len(xs):
        raise ValueError("nodes must be distinct")
    weights = []
    for i, x in enumerate(xs):
        value, slope = Fraction(1), Fraction(0)
        for j, y in enumerate(xs):
            if j != i:
                slope = (slope*(t-y)+value)/(x-y)
                value *= (t-y)/(x-y)
        weights.append(slope if derivative else value)
    norm = sum(map(abs, weights))
    out = dict(weights=list(map(str, weights)), norm=str(norm),
               extremizer=[1 if w >= 0 else -1 for w in weights])
    if values is not None:
        ys = list(map(_rational, values))
        if len(ys) != len(xs) or any(abs(y) > 1 for y in ys):
            raise ValueError("need one value in [-1,1] per node")
        result = sum(w*y for w, y in zip(weights, ys))
        out.update(result=str(result), attains=abs(result) == norm)
    return out


def chebyshev(degree):
    """T_d coefficients in ascending order and the endpoint derivative norm."""
    if type(degree) is not int or not 0 <= degree <= 64:
        raise ValueError("degree must be in 0..64")
    a, b = [1], [0, 1]
    for _ in range(degree):
        c = [0] + [2*v for v in b]
        for j, v in enumerate(a):
            c[j] -= v
        a, b = b, c
    slope = sum(i*v for i, v in enumerate(a))
    # At interior extrema x_i (roots of T'_d) the endpoint Lagrange
    # derivatives have magnitude 2/(1-x_i). Sum via the log derivative
    # of T'_d. Endpoints contribute (2d^2+1)/6 and 1/2 for d>0.
    norm = Fraction(0)
    if degree:
        second = sum(i*(i-1)*v for i, v in enumerate(a))
        norm = Fraction(2*degree**2+1, 6) + Fraction(1, 2) + Fraction(2*second, slope)
    if sum(a) != 1 or slope != degree**2 or norm != slope:
        raise ArithmeticError("endpoint identity failed")
    out = dict(coefficients=a, derivative=slope, norm=str(norm))
    if degree <= 3:
        nodes = [[1], [1, -1], [1, 0, -1], [1, "1/2", "-1/2", -1]][degree]
        check = lagrange(nodes, values=[(-1)**i for i in range(degree+1)])
        if check["result"] != str(slope) or not check["attains"]:
            raise ArithmeticError("interpolation mismatch")
        out.update(nodes=nodes, weights=check["weights"])
    return out


def card(data):
    if not isinstance(data, dict):
        raise ValueError("expected an object")
    engines = dict(spectrum=spectrum, puncture=puncture, chebyshev=chebyshev, lagrange=lagrange)
    mode = data.get("mode", "spectrum")
    if mode not in engines:
        raise ValueError("unknown mode, see --help")
    result = engines[mode](**{k: v for k, v in data.items() if k != "mode"})
    return json.dumps(result, separators=(",", ":"))


if __name__ == "__main__":
    from discovery_cli import main
    main("spectre", """Read one JSON object on stdin. Exact fractions are strings. Output is JSON.
spectrum (default)  table of 2^n bits in integer order (n<=16), optional rho
    for independent live bits. Levels and >= tails for (-1)^f. coefficients=true
    adds integer Walsh sums. Exact block packing through n=8 (null above).
    Points and flip masks use bit 0 for the first coordinate.
puncture    mod, widths (low block first), values -> one signed residue gap per
    site, point zero minus uniform nonzero, other sites nonzero.
chebyshev   degree -> coefficients low first, endpoint slope and Markov norm.
lagrange    rational nodes, optional at (1), derivative (true), values in [-1,1].
    The norm concerns node data only. See --examples for runnable commands.""", [
        {"table": "0110", "rho": "1/2", "coefficients": True},
        {"mode": "puncture", "mod": 3, "widths": [1, 1], "values": [0, 1, 2, 0]},
        {"mode": "chebyshev", "degree": 3},
        {"mode": "lagrange", "nodes": [0, 2, 8, 18], "derivative": False},
    ], card, "spectral")
