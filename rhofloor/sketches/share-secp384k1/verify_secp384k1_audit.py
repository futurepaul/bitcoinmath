#!/usr/bin/env python3
"""Standalone, zero-dependency Python 3 verifier for the secp256k1 / secp384k1 security audit.

Independently checks (using only Python's standard library, no external packages):
  1. Primality of p and n (25-round Miller-Rabin) and p = 7 (mod 12).
  2. Exact j = 0 CM norm identity 4*p = t^2 + 3*s^2 where t = p + 1 - n.
  3. All 6 j = 0 twist orders (curve E0, quadratic E3, sextic E1/E5, cubic E2/E4)
     plus concrete elliptic-curve point-order checks n_d * G_d = O on all 36 curves.
  4. Exact divisibility and primality/compositeness of every reported factor of
     n - 1, n + 1, and all 36 twist orders (plus trial-division certification up to 10^6
     on every remaining composite C_L, giving a strict upper bound q_max < C_L / 10^6).
  5. Cheon auxiliary-input / d-SDH bounds on n - 1 and n + 1 (both O(sqrt(n/d) + sqrt(d))
     and O(sqrt(n/d) + d)), exhaustively minimized over all divisors of the certified factors.
  6. MOV / Frey-Ruck embedding degree checks (including exact order when n - 1 is fully factored).
  7. Exact 2D Gauss-Lagrange GLV lattice reduction & Babai split-half bounds.

Usage:
  python3 verify_secp384k1_audit.py
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass


# ---------------------------------------------------------------------------
# Number-theoretic & elliptic-curve primitives (pure stdlib)
# ---------------------------------------------------------------------------

MR_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97,
)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def ec_add(P, Q, p: int):
    """Affine addition on y^2 = x^3 + b (mod p) (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def find_point_on_j0(b: int, p: int) -> tuple[int, int]:
    """Find a deterministic non-trivial point on y^2 = x^3 + b (mod p) for p = 3 (mod 4)."""
    exp = (p + 1) // 4
    for x in range(1, 500):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        y = pow(rhs, exp, p)
        if (y * y) % p == rhs:
            return (x, y)
    raise AssertionError(f"Could not find point on y^2 = x^3 + {b} mod p")


def verify_factor_witness(
    target: int,
    factors: list[tuple[int, int]],
    rem_is_prime: bool,
    small_primes: list[int],
    trial_bound: int,
) -> tuple[int, int]:
    """Verify every witnessed prime power divides `target`, check remainder primality/compositeness,
    and if composite verify no prime factor <= trial_bound. Returns (cofactor_prod, remainder)."""
    rem = target
    cof = 1
    for q, e in factors:
        assert is_probable_prime(q), f"Witness factor {q} is not prime!"
        assert e >= 1
        for _ in range(e):
            assert rem % q == 0, f"Witness factor {q} does not divide target!"
            rem //= q
            cof *= q
    assert cof * rem == target
    if rem == 1:
        assert rem_is_prime
    elif rem_is_prime:
        assert is_probable_prime(rem), f"Claimed prime remainder {rem} is composite!"
    else:
        assert not is_probable_prime(rem), f"Claimed composite remainder is actually prime!"
        for sp in small_primes:
            if sp > trial_bound:
                break
            assert rem % sp != 0, f"Composite remainder still divisible by {sp}!"
    return cof, rem


def all_divisors(factors: list[tuple[int, int]]) -> list[int]:
    divs = [1]
    for q, e in factors:
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= q
        divs = cur
    return divs


def best_cheon_bounds(n: int, factors: list[tuple[int, int]], rem: int, rem_is_prime: bool):
    """Minimize log2(sqrt(n/d) + sqrt(d)) and log2(sqrt(n/d) + d) over all divisors of the
    discovered smooth part (and, if completely factored, the prime remainder too)."""
    all_f = list(factors)
    if rem > 1 and rem_is_prime:
        all_f.append((rem, 1))
    divs = all_divisors(all_f)
    best_sqrt = (1e9, 1)
    best_sdh = (1e9, 1)
    for d in divs:
        # Compute log2(sqrt(n/d) + sqrt(d)) and log2(sqrt(n/d) + d) accurately at 384-bit scale
        a = 0.5 * (math.log2(n) - math.log2(d))
        b_sqrt = 0.5 * math.log2(d)
        b_lin = math.log2(d)
        # log2(2^u + 2^v) = max(u,v) + log2(1 + 2^-|u-v|)
        u1, v1 = max(a, b_sqrt), min(a, b_sqrt)
        val_sqrt = u1 + math.log2(1.0 + 2.0 ** (v1 - u1))
        if val_sqrt < best_sqrt[0]:
            best_sqrt = (val_sqrt, d)
        u2, v2 = max(a, b_lin), min(a, b_lin)
        val_sdh = u2 + math.log2(1.0 + 2.0 ** (v2 - u2))
        if val_sdh < best_sdh[0]:
            best_sdh = (val_sdh, d)
    return best_sqrt, best_sdh


def find_glv_params(p: int, n: int, b: int) -> tuple[int, int]:
    """Find canonical minimal cube root beta of 1 mod p and matching lambda mod n on y^2 = x^3 + b."""
    # Find beta^3 = 1 mod p, beta != 1
    betas = set()
    for g in range(2, 100):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1 and pow(cand, 3, p) == 1:
            betas.add(cand)
            betas.add((cand * cand) % p)
            break
    beta = min(betas)
    assert pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0

    # Find lambda^3 = 1 mod n, lambda != 1
    lams = set()
    for g in range(2, 100):
        cand = pow(g, (n - 1) // 3, n)
        if cand != 1 and pow(cand, 3, n) == 1:
            lams.add(cand)
            lams.add((cand * cand) % n)
            break
    G = find_point_on_j0(b, p)
    phi_G = ((beta * G[0]) % p, G[1])
    for lam in sorted(lams):
        if ec_mul(lam, G, p) == phi_G:
            assert (lam * lam + lam + 1) % n == 0
            return beta, lam
    raise AssertionError("Failed to match GLV eigenvalue lambda!")


def gauss_lagrange_2d(v1: tuple[int, int], v2: tuple[int, int]):
    """Exact 2D Gauss-Lagrange lattice reduction over Z^2."""
    def norm2(v):
        return v[0] * v[0] + v[1] * v[1]

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    while True:
        if norm2(v2) < norm2(v1):
            v1, v2 = v2, v1
        n1 = norm2(v1)
        d = dot(v1, v2)
        # Round d / n1 to nearest integer
        mu = (2 * d + n1) // (2 * n1) if d >= 0 else -((-2 * d + n1) // (2 * n1))
        if mu == 0:
            break
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
    assert norm2(v1) <= norm2(v2)
    assert 2 * abs(dot(v1, v2)) <= norm2(v1)
    return v1, v2


# ---------------------------------------------------------------------------
# Audited Curve Dataset & Certified Factor Witnesses
# ---------------------------------------------------------------------------

@dataclass
class CurveSpec:
    label: str
    bits: int
    p: int
    b: int
    n: int
    nm1_factors: list[tuple[int, int]]
    nm1_rem_prime: bool
    np1_factors: list[tuple[int, int]]
    np1_rem_prime: bool
    # Map twist code -> (concrete_b_hex, factors, rem_is_prime)
    twists: dict[str, tuple[int, list[tuple[int, int]], bool]]


CURVES = [
    CurveSpec(
        label="Bitcoin secp256k1",
        bits=256,
        p=(1 << 256) - (1 << 32) - 977,
        b=7,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
        nm1_factors=[(2, 6), (3, 1), (149, 1), (631, 1)],
        nm1_rem_prime=False,
        np1_factors=[(2, 1), (13, 1), (83, 1), (45751, 1), (509879, 1)],
        np1_rem_prime=True,
        twists={
            "E0": (0x7, [], True),
            "E3": (0xBD, [(3, 2), (13, 2), (3319, 1), (22639, 1)], True),
            "E1": (0x15, [(2, 2), (3, 1), (20412485227, 1)], False),
            "E5": (0x6A5, [(3, 1), (199, 1), (18979, 1)], False),
            "E2": (0x237, [(2, 2), (7, 2), (10903, 1), (5290657, 1), (10833080827, 1)], False),
            "E4": (0x3F, [(109903, 1), (12977017, 1), (383229727, 1)], True),
        },
    ),
    CurveSpec(
        label="callebtc/secp384k1 (b=10)",
        bits=384,
        p=(1 << 384) - 25454517,
        b=10,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE86E734718D057D608E6711619496B4993B7DDDC71B3D1467,
        nm1_factors=[
            (2, 1), (3, 1), (5, 1), (19, 1), (15013, 1),
            (22720843, 1), (13349669693, 1), (26979815348047, 1),
        ],
        nm1_rem_prime=False,
        np1_factors=[
            (2, 3), (37, 1), (59, 1), (8101, 1),
            (138932955727, 1), (2037571159807, 1),
        ],
        np1_rem_prime=False,
        twists={
            "E0": (0xA, [], True),
            "E3": (0xD66, [(3, 1)], True),
            "E1": (
                0x46,
                [(2, 2), (3, 2), (7, 1), (6451, 1), (28447, 1), (871027, 1), (5006527, 1), (308254333, 1)],
                True,
            ),
            "E5": (0x29086, [(3, 1), (7, 1), (13, 1), (985743757, 1), (81630037663, 1)], False),
            "E2": (0x5DCA, [(2, 2), (13, 1)], True),
            "E4": (0x1EA, [(37, 1), (751, 1), (1861, 1), (13212289, 1), (915712982347, 1)], False),
        },
    ),
    CurveSpec(
        label="Roasbeef/secp384k1 (Main, b=7)",
        bits=384,
        p=(1 << 384) - 225114369,
        b=7,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE267AD6B9071C17330362EA374CBD1D5136432C91592E0C71,
        nm1_factors=[(2, 4), (3, 1), (167, 1), (41659816547, 1)],
        nm1_rem_prime=False,
        np1_factors=[(2, 1), (59, 1), (7151, 1), (39779, 1)],
        np1_rem_prime=False,
        twists={
            "E0": (0x7, [], True),
            "E3": (0xBD, [(3, 1)], True),
            "E1": (0x6A5, [(3, 2), (7, 2), (13, 1), (31, 1), (37, 1), (10453, 1), (93215080963, 1)], False),
            "E5": (0x15, [(2, 2), (3, 1), (7, 1), (6763, 1), (22153, 1)], True),
            "E2": (0x3F, [(8485891, 1)], False),
            "E4": (0x237, [(2, 2), (19, 1), (6229957, 1)], False),
        },
    ),
    CurveSpec(
        label="Roasbeef Smallest-c (b=7)",
        bits=384,
        p=(1 << 384) - 464289,
        b=7,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFB9507B9C95E5C43BDCA695014908513BAC3F5F316D7B5103,
        nm1_factors=[(2, 1), (3, 2), (7, 1), (107, 1), (1710953, 1)],
        nm1_rem_prime=False,
        np1_factors=[(2, 2), (5, 1), (13, 2), (29, 1), (4957, 1)],
        np1_rem_prime=False,
        twists={
            "E0": (0x7, [], True),
            "E3": (0xBD, [(3, 2)], True),
            "E1": (0x6A5, [(3, 1), (13, 1), (464281, 1)], True),
            "E5": (0x15, [(2, 2), (3, 1), (7, 2), (19, 1), (181, 1), (2856744494797, 1)], True),
            "E2": (0x3F, [(211, 1), (15074667523, 1)], False),
            "E4": (0x237, [(2, 2), (43, 1), (73, 1), (9403, 1)], False),
        },
    ),
    CurveSpec(
        label="Roasbeef Twist-Optimal (b=11)",
        bits=384,
        p=(1 << 384) - 3474933,
        b=11,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF543C2D2AD7E2C5DBDE01406EB73896C9BE6B508B0374D0D1,
        nm1_factors=[(2, 4), (3, 1), (7, 2)],
        nm1_rem_prime=True,
        np1_factors=[(2, 1), (13, 1), (17, 1), (349, 1)],
        np1_rem_prime=False,
        twists={
            "E0": (0xB, [], True),
            "E3": (0x58, [(3, 1)], True),
            "E1": (0x160, [(3, 2), (7, 2), (13, 1), (109, 1), (331, 1), (35149, 1)], False),
            "E5": (0x16, [(2, 2), (3, 1), (2677, 1)], False),
            "E2": (0x2C, [(19, 1), (751, 1), (3511, 1)], True),
            "E4": (0xB0, [(2, 2), (43, 1), (139, 1), (151, 1), (3571, 1), (457167758745541, 1)], False),
        },
    ),
    CurveSpec(
        label="Roasbeef Lean-Certified (b=7)",
        bits=384,
        p=(1 << 384) - (1 << 192) - 7036553,
        b=7,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD,
        nm1_factors=[(2, 2), (3, 1), (7, 1), (1571, 1), (15937, 1), (1948091, 1)],
        nm1_rem_prime=True,
        np1_factors=[(2, 1), (5, 2), (53, 1)],
        np1_rem_prime=False,
        twists={
            "E0": (0x7, [], True),
            "E3": (0xBD, [(3, 1), (13, 1), (4111, 1)], True),
            "E1": (0x6A5, [(3, 1), (7, 2), (31, 1), (9949, 1), (729070087, 1), (3313092637, 1), (128027221573, 1)], False),
            "E5": (0x15, [(2, 2), (3, 2), (13, 1), (19, 1), (31, 1), (1447, 1), (57489559, 1)], False),
            "E2": (0x3F, [(181063, 1)], False),
            "E4": (0x237, [(2, 2), (79, 1)], False),
        },
    ),
]


def main() -> None:
    t0 = time.perf_counter()
    trial_bound = 1_000_000
    small_primes = sieve_primes(trial_bound)

    print("Independent Zero-Dependency Audit Verifier (secp256k1 vs. secp384k1 candidates)")
    print("=" * 116)
    print(
        f"{'Curve':<31} | {'Rho':>7} | {'GLV6':>7} | {'E3 (Quad)':>9} | {'Worst-6':>12} | {'Cheon n-1':>11} | "
        f"{'Cheon n+1':>11} | {'GLV Skew':>8}"
    )
    print("-" * 116)

    for c in CURVES:
        # 1. Primality, mod 12, Hasse, and exact CM norm 4*p = t^2 + 3*s^2
        assert is_probable_prime(c.p), f"{c.label}: p not prime"
        assert is_probable_prime(c.n), f"{c.label}: n not prime"
        assert c.p % 12 == 7, f"{c.label}: p != 7 (mod 12)"
        assert c.p != c.n, f"{c.label}: anomalous!"

        t = c.p + 1 - c.n
        assert abs(t) < 2 * math.isqrt(c.p) + 2, f"{c.label}: Hasse bound violated"
        num = 4 * c.p - t * t
        assert num % 3 == 0
        s2 = num // 3
        s = math.isqrt(s2)
        assert s * s == s2, f"{c.label}: 4p != t^2 + 3s^2"
        assert (t + 3 * s) % 2 == 0 and (t - 3 * s) % 2 == 0

        # 2. All 6 j = 0 twist orders + concrete EC checks
        twist_orders = {
            "E0": c.p + 1 - t,
            "E3": c.p + 1 + t,
            "E1": c.p + 1 - (t + 3 * s) // 2,
            "E5": c.p + 1 - (t - 3 * s) // 2,
            "E2": c.p + 1 + (t + 3 * s) // 2,
            "E4": c.p + 1 + (t - 3 * s) // 2,
        }
        e3_sec = 0.0
        worst_twist = (1e9, "", "")
        for code, order in twist_orders.items():
            conc_b, facs, rem_prime = c.twists[code]
            # Concrete EC verification on y^2 = x^3 + conc_b (mod p)
            G = find_point_on_j0(conc_b, c.p)
            assert ec_mul(order, G, c.p) is None, f"{c.label} {code}: order * G != O"
            _, rem = verify_factor_witness(order, facs, rem_prime, small_primes, trial_bound)
            if rem_prime:
                top_bits = math.log2(rem)
                sec_bits = 0.5 * top_bits
                tag = "="
            else:
                # Proven composite with no prime factor <= 10^6 => q_max < rem / 10^6
                top_bits = math.log2(rem) - math.log2(trial_bound)
                sec_bits = 0.5 * top_bits
                tag = "<"
            if code == "E3":
                e3_sec = sec_bits
            if sec_bits < worst_twist[0]:
                worst_twist = (sec_bits, code, tag)

        # 3. Cheon n - 1 and n + 1 verification
        _, nm1_rem = verify_factor_witness(c.n - 1, c.nm1_factors, c.nm1_rem_prime, small_primes, trial_bound)
        _, np1_rem = verify_factor_witness(c.n + 1, c.np1_factors, c.np1_rem_prime, small_primes, trial_bound)
        (nm1_sec, nm1_d), (nm1_sdh, _) = best_cheon_bounds(c.n, c.nm1_factors, nm1_rem, c.nm1_rem_prime)
        (np1_sec, np1_d), _ = best_cheon_bounds(c.n, c.np1_factors, np1_rem, c.np1_rem_prime)

        # 4. MOV embedding degree > 10^6 check (and exact order when n - 1 is fully factored)
        assert pow(c.p, c.n - 1, c.n) == 1
        smooth_nm1 = (c.n - 1) // nm1_rem
        assert pow(c.p, smooth_nm1, c.n) != 1, f"{c.label}: MOV order divides smooth part!"
        if c.nm1_rem_prime:
            ord_p = c.n - 1
            for q, _ in c.nm1_factors + [(nm1_rem, 1)]:
                while ord_p % q == 0 and pow(c.p, ord_p // q, c.n) == 1:
                    ord_p //= q
            assert ord_p == (c.n - 1) // 2

        # 5. GLV endomorphism + exact 2D Gauss-Lagrange reduction
        _, lam = find_glv_params(c.p, c.n, c.b)
        v1, v2 = gauss_lagrange_2d((c.n, 0), (-lam, 1))
        assert abs(v1[0] * v2[1] - v1[1] * v2[0]) == c.n
        assert (v1[0] + v1[1] * lam) % c.n == 0 and (v2[0] + v2[1] * lam) % c.n == 0
        norm1 = math.sqrt(v1[0] * v1[0] + v1[1] * v1[1])
        norm2 = math.sqrt(v2[0] * v2[0] + v2[1] * v2[1])
        skew = norm2 / norm1
        babai = (max(abs(v1[0]), abs(v1[1])) + max(abs(v2[0]), abs(v2[1]))) // 2
        assert babai < (1 << (c.bits // 2)), f"{c.label}: Babai bound >= 2^(b/2)!"

        raw_rho = 0.5 * math.log2(c.n)
        glv6_rho = 0.5 * math.log2(c.n / 6.0)
        print(
            f"{c.label:<31} | {raw_rho:>5.2f} b | {glv6_rho:>5.2f} b | {e3_sec:>7.2f} b | "
            f"{worst_twist[1]} {worst_twist[2]}{worst_twist[0]:>6.2f} b | "
            f"{nm1_sec:>8.2f} b{'*' if not c.nm1_rem_prime else ' '} | "
            f"{np1_sec:>8.2f} b{'*' if not c.np1_rem_prime else ' '} | {skew:>8.4f}"
        )

    print("-" * 116)
    print(f"ALL ASSERTIONS PASSED (6 curves, 36 concrete j=0 twists, CM, Cheon, MOV, GLV) in {time.perf_counter() - t0:.2f}s.")
    print("Note: '*' indicates partial factorization (remaining composite has no prime factor <= 10^6;")
    print("      any further factor found in C_L can only lower the Cheon security further).")


if __name__ == "__main__":
    main()
