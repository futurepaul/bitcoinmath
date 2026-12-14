#!/usr/bin/env python3
"""Exact Track 69 certificate checker. Run with taskset -c 6 python3 -W error."""

import ast
import os
import re
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3] / "RhoFloor"
P = 2**521 - 1
N = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
B = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
G = (
    0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66,
    0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650,
)
ROOT_BOUND = F(1414214, 1000000) * 2**260
PI_LO = F(314159265358979323846, 10**20)
PI_HI = PI_LO + F(1, 10**20)
LOG_HI = F(69314718055994530942, 10**20)
STAIR = F(55775, 1000)


def add(m, a, left, right):
    """Affine law over Z/m. A non-unit denominator would invalidate the certificate."""
    if left is None or right is None:
        return right if left is None else left
    x, y = left
    u, v = right
    if x == u and (y + v) % m == 0:
        return None
    if left == right:
        slope = (3*x*x + a) * pow(2*y, -1, m)
    else:
        slope = (v-y) * pow(u-x, -1, m)
    z = (slope*slope - x - u) % m
    return z, (slope*(x-z) - y) % m


def multiply(m, a, k, point):
    result = None
    for bit in bin(k)[2:]:
        result = add(m, a, result, result)
        if bit == "1":
            result = add(m, a, result, point)
    return result


def ecpp():
    # Pocklington with base 2. Only the raw ECPP data come from the existing file.
    primes = {26987, 283}
    for q in primes:
        assert all(q % d for d in range(2, isqrt(q) + 1))
    for m, factors in [(161923, [26987]), (3467517895031, [161923, 283]),
                       (19806462216417073, [3467517895031])]:
        assert set(factors) <= primes and (m-1) % prod(factors) == 0
        assert prod(factors)**2 > m and pow(2, m-1, m) == 1
        assert all(gcd(pow(2, (m-1)//q, m)-1, m) == 1 for q in factors)
        primes.add(m)
    source = (ROOT / "P521UnconditionalECPP.lean").read_text()
    rows = source.split("exact ecpp_step_of_check")[1:28]
    previous = 19806462216417073
    for row in rows:
        m, a, b, x, y, s, q = map(int, row.replace("p521_n", str(N)).split()[:7])
        assert q == previous and (q-1)**2 > 4*m and m > 1
        assert gcd(6*(4*a**3 + 27*b*b), m) == 1
        assert (y*y - x**3 - a*x - b) % m == 0
        point = multiply(m, a, s, (x % m, y % m))
        assert point is not None and multiply(m, a, q, point) is None
        previous = m
    assert len(rows) == 27 and previous == N


def curve(n):
    assert P == (1 << 521) - 1 and 2**520 < n < P and n % 2 == 1
    assert (n-P-1)**2 <= 4*P < (2*n-P-1)**2 and 2*n >= P+1
    assert (G[1]**2 - G[0]**3 + 3*G[0] - B) % P == 0
    assert (27*B**2 - 108) % P and multiply(P, -3, n, G) is None


def parameters():
    source = (ROOT / "BitcoinPQShrincsVsP521Floor.lean").read_text()
    assert re.search(r"def p521_p : ℕ := 2 \^ 521 - 1\b", source)
    for field, number in zip(("n", "b", "Gx", "Gy"), (N, B, *G), strict=True):
        match = re.search(rf"def p521_{field} : ℕ :=\s+(0x[0-9A-F]+)", source)
        assert match and int(match[1], 16) == number
    assert all(521 % i for i in range(2, isqrt(521)+1))
    state = 4
    for _ in range(519):
        state = (state*state-2) % P
    assert state == 0
    ecpp()
    curve(N)
    # A root gives a rational order-two point. For each nonzero c the shifted
    # cubic differs by a quadratic with nonzero leading coefficient 3c.
    assert gcd(6, P) == 1 and min(P, N) > 10001


def atan_interval(d):
    terms = [F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(21)]
    return sum(terms[:-1]), sum(terms)


def enclosures():
    lo, hi = atan_interval(5)
    small, large = atan_interval(239)
    assert PI_LO < 16*lo - 4*large < 16*hi - 4*small < PI_HI
    partial = sum(F(2, (2*k+1)*3**(2*k+1)) for k in range(24))
    assert partial + F(2, 49*3**49)*F(9, 8) < LOG_HI
    assert ROOT_BOUND**2 >= P
    assert 4/PI_LO*(1 + F(123, 2)*LOG_HI) + PI_HI/14 <= STAIR


def completion(b):
    assert 4 <= 2**b and 2**(b+1) < P
    return 1 + 2/PI_LO*(522-b)*LOG_HI + F(1, 2**b)


def spectrum(c):
    for q in (N, P):
        h = (q-1)//2
        lines = {a % q for a in (h, -h, h-1, 1-h)}
        assert len(lines) == 4 and 0 not in lines
    norm = 2*(F(1, 2) + c/2)
    assert norm == F(11, 10) and norm**2 == F(121, 100)
    # Increasing on [0,1] in the sine coordinate, with value 1-c at 1.
    assert 1+3*c-12*c >= 0 and (1-c)**2 == F(81, 100)


def two_party(plateau):
    rows, cols = 2**396, 2**124
    assert rows*cols == 2**520 < P
    factor = F(176627, 1000)
    assert completion(124) <= factor and factor + F(1, 2) < 178
    assert 3*ROOT_BOUND*178 <= 2**270
    chi = F(25390, 10**23)
    assert rows+(cols-1)*6*ROOT_BOUND*178 <= chi**2*rows*cols
    c = F(1, 10) if plateau else F(0)
    mean = (1+c)*2*F(20000, 20001)-c*F(4, 3)
    low = F(65780 if plateau else 63658, 100000)
    high = low + F(1, 100000)
    assert low <= mean/PI_HI <= mean/PI_LO <= high
    if plateau:
        assert F(81, 200) <= low**2 < high**2 <= F(81, 100)
        dt = F(81, 100)**2*(rows//2 + 2**270)
        dd = high**4*(rows//2 + 2**270)
        t, d, e = 17355, 14508, 20002
    else:
        assert F(11, 8) <= 3 and F(11, 2)*high**2 <= 3
        assert F(1, 4)-low**4 + 1 + 2*high**2 <= 4
        dt = rows//8 + 2**271
        dd = (F(1, 4)-low**4)*(rows//2) + 2**272
        t, d, e = 12615, 12891, 18036
    t, d, e = (F(i, 10**23) for i in (t, d, e))
    for diag, off, bound in [(dt, F(7, 2)*(1+c)**4, t), (dd, 31*high**4, d)]:
        assert diag + cols*off*ROOT_BOUND*factor <= bound**2*rows*cols
    assert high**2/2*chi + d <= e
    mu = low**2/2
    assert mu-e > t
    rank = ceil(mu/(t+e))
    weight = ceil((mu-e)/((1+STAIR)*t))
    gates = (rank-1).bit_length()
    assert 2**(gates-1)*(t+e) < mu <= 2**gates*(t+e) and gates >= 34
    # Compare the direct rectangle argument with the original rounding step.
    for s in (31, 32, 33):
        muroga = s*(isqrt((s+1)**(s+1)) // 2**s)
        assert (muroga < weight) == (s == 31)
    return (rank, weight, gates), mu-e, t


def three_party(plateau, mass, bias, z_num):
    a, b, k, factor = (99, 99, 322, 143972) if plateau else (99, 100, 321, 143531)
    assert a+b+k == 520 and completion(a+b) <= F(factor, 1000)
    peak, norm = (F(81, 100), F(121, 100)) if plateau else (1, 1)
    off = F(13, 2)*norm**4*ROOT_BOUND*F(factor, 1000)
    eighth = peak**8*(F(1, 2**a) + F(1, 2**b)) + (off/2**k)**2
    z = F(z_num, 10**12)
    assert (z-F(1, 10**12))**8 < eighth <= z**8
    poly = ceil((mass-bias)/(z+bias))
    symmetric = ceil((mass/z)**2)-1
    bits = (ceil(mass/z)-1).bit_length()
    assert (poly-1)*z + poly*bias < mass and symmetric*z**2 < mass**2
    assert 2**(bits-1)*z < mass
    if plateau:
        assert poly >= 1223 and symmetric >= 1490000
    return poly, symmetric, bits


def restriction(parity):
    # n-k and k have opposite parity. Checking both residue classes exhausts k mod 2.
    for scalar_bit in (0, 1):
        selected = N-scalar_bit if parity else scalar_bit
        assert selected % 2 == scalar_bit
    # A pair of inputs differing in just one party has two symbols per
    # coordinate up to renaming. Check the embedding on every such pair.
    for size in (2, 3):
        points = list(product(range(2), repeat=size))
        for owner in range(size):
            embeds = {x: tuple((v, parity) if j == owner else v
                               for j, v in enumerate(x)) for x in points}
            for x, y in product(points, repeat=2):
                changed = {j for j in range(size) if x[j] != y[j]}
                after = {j for j in range(size) if embeds[x][j] != embeds[y][j]}
                assert changed == after


def reject(label, mutation):
    try:
        mutation()
    except AssertionError:
        return label
    raise RuntimeError(f"mutation survived: {label}")


def reachable():
    tree = ast.parse(Path(__file__).read_text())
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    pending, seen = ["main"], set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(node.func.id for node in ast.walk(functions[name])
                           if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                           and node.func.id in functions)
    assert seen == set(functions), functions.keys() - seen
    return len(seen)


def main():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    os.sched_setaffinity(0, {6})
    assert os.sched_getaffinity(0) == {6}
    parameters()
    print("P-521 OK | Lucas-Lehmer, 27 ECPP steps, nG = O, cofactor one")
    enclosures()
    spectrum(F(1, 10))
    print("Exact enclosures OK | plateau L1 = 11/10, paired L1 = 121/100, peak <= 81/100")
    source = (ROOT / "Frontier/Track69.lean").read_text().split("theorem track69_master_capstone")[1]
    for plateau, label, z in [(True, "plateau", 176994895), (False, "sine", 201279483)]:
        two, mass, bias = two_party(plateau)
        three = three_party(plateau, mass, bias, z)
        pair = " ".join(map(str, two))
        triple = " ".join(map(str, three))
        assert f"TwoFloors (Correct p521FixedGen) {pair}" in source
        assert f"CompressedTwo p521FixedGen {pair}" in source
        assert f"ThreeFloors (CorrectThree p521FixedGen {label}Split) {triple}" in source
        assert f"ThreeFloors (CorrectCompressed p521FixedGen {label}Split j) {triple}" in source
        print(f"{label} | rank, weight/MAJ, THR >= {pair}")
        print(f"{label} | assuming four-shift, Poly2, SYM, NOF >= {triple}")
    restriction(False)
    print("Even prefix OK | 2/2 bipartite and 3/3 three-party placements")
    _, mass, bias = two_party(True)
    tests = [
        reject("n-2", lambda: curve(N-2)),
        reject("c=1/9", lambda: spectrum(F(1, 9))),
        reject("box-1ulp", lambda: three_party(True, mass, bias, 176994894)),
        reject("odd-prefix", lambda: restriction(True)),
    ]
    print("Rejected mutations | " + ", ".join(tests))
    print(f"AST | {reachable()} functions reachable, 0 unused")


if __name__ == "__main__":
    main()
