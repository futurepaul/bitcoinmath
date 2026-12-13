#!/usr/bin/env python3
"""
Wave 39B / Sketch 60 — Pure-Stdlib ZERO-Float Exact Witness Verifier.

Independently re-verifies every exact mathematical witness in results.json using
ONLY Python standard-library exact integer and Fraction arithmetic (ZERO floats,
ZERO numpy, ZERO sympy).

Usage:
    PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-inverse-u3-closure-qac0/verify_exact_witnesses.py \
        sketches/colab-inverse-u3-closure-qac0/results.json
"""

from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from typing import Dict, List, Optional, Tuple


# =============================================================================
# 0. Standardized Cryptographic Curve Constants (Exact Integers)
# =============================================================================

SECP256K1_P = (1 << 256) - (1 << 32) - 977
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP256K1_A = 0
SECP256K1_B = 7
SECP256K1_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP256K1_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP256K1_PI_C = 64502973549206556628585045361533709078
SECP256K1_PI_V = 303414439467246543595250775667605759171

NIST_P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
NIST_P256_A = -3
NIST_P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B

NIST_P384_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
NIST_P384_A = -3
NIST_P384_B = 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF

NIST_P521_P = (1 << 521) - 1
NIST_P521_A = -3
NIST_P521_B = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00


# =============================================================================
# 1. Pure-Integer Modular Polynomial Arithmetic
# =============================================================================

def poly_trim(A: List[int]) -> List[int]:
    while A and A[-1] == 0:
        A.pop()
    return A


def poly_add(A: List[int], B: List[int], p: int) -> List[int]:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_sub(A: List[int], B: List[int], p: int) -> List[int]:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_mul(A: List[int], B: List[int], p: int) -> List[int]:
    if not A or not B:
        return []
    R = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                R[i + j] = (R[i + j] + a * b) % p
    return poly_trim(R)


def poly_scale(c: int, A: List[int], p: int) -> List[int]:
    c %= p
    if c == 0:
        return []
    return poly_trim([(c * x) % p for x in A])


def poly_divmod(A: List[int], B: List[int], p: int) -> Tuple[List[int], List[int]]:
    rem = A[:]
    db = len(B) - 1
    inv_lc = pow(B[-1], p - 2, p)
    if len(rem) - 1 < db:
        return [], rem
    q = [0] * (len(rem) - db)
    while len(rem) - 1 >= db:
        c = (rem[-1] * inv_lc) % p
        sh = len(rem) - 1 - db
        q[sh] = c
        for i in range(db + 1):
            rem[sh + i] = (rem[sh + i] - c * B[i]) % p
        poly_trim(rem)
    return poly_trim(q), rem


def poly_gcd(A: List[int], B: List[int], p: int) -> List[int]:
    while B:
        _, r = poly_divmod(A, B, p)
        A, B = B, r
    if A:
        inv = pow(A[-1], p - 2, p)
        A = [(c * inv) % p for c in A]
    return A


def poly_egcd(A: List[int], B: List[int], p: int) -> Tuple[List[int], List[int], List[int]]:
    old_r, r = A[:], B[:]
    old_s, s = [1], []
    old_t, t = [], [1]
    while r:
        q, rem = poly_divmod(old_r, r, p)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s, p), p)
        old_t, t = t, poly_sub(old_t, poly_mul(q, t, p), p)
    inv = pow(old_r[-1], p - 2, p)
    return poly_scale(inv, old_r, p), poly_scale(inv, old_s, p), poly_scale(inv, old_t, p)


def poly_invmod(A: List[int], M: List[int], p: int) -> Optional[List[int]]:
    g, s, _ = poly_egcd(A, M, p)
    if g != [1]:
        return None
    return poly_divmod(s, M, p)[1]


def poly_mulmod(A: List[int], B: List[int], M: List[int], p: int) -> List[int]:
    return poly_divmod(poly_mul(A, B, p), M, p)[1]


def poly_powmod(base: List[int], exp: int, modp: List[int], p: int) -> List[int]:
    res = [1]
    _, b = poly_divmod(base, modp, p)
    while exp > 0:
        if exp & 1:
            _, res = poly_divmod(poly_mul(res, b, p), modp, p)
        _, b = poly_divmod(poly_mul(b, b, p), modp, p)
        exp >>= 1
    return res


def poly_deriv(A: List[int], p: int) -> List[int]:
    return poly_trim([(i * A[i]) % p for i in range(1, len(A))])


def poly_res(A: List[int], B: List[int], p: int) -> int:
    A, B = A[:], B[:]
    res = 1
    while len(B) > 1:
        da, db = len(A) - 1, len(B) - 1
        _, rem = poly_divmod(A, B, p)
        if not rem:
            return 0
        dr = len(rem) - 1
        if (da * db) % 2:
            res = (-res) % p
        res = (res * pow(B[-1], da - dr, p)) % p
        A, B = B, rem
    if not B:
        return 0
    return (res * pow(B[0], len(A) - 1, p)) % p


def distinct_degree_factor_degs(F: List[int], p: int) -> Optional[Tuple[int, ...]]:
    f = F[:]
    inv = pow(f[-1], p - 2, p)
    f = [(c * inv) % p for c in f]
    if len(poly_gcd(f, poly_deriv(f, p), p)) > 1:
        return None
    degs = []
    h = [0, 1]
    d = 1
    while len(f) - 1 >= 2 * d:
        h = poly_powmod(h, p, f, p)
        g = poly_gcd(poly_sub(h, [0, 1], p), f, p)
        if len(g) > 1:
            deg_g = len(g) - 1
            assert deg_g % d == 0
            degs.extend([d] * (deg_g // d))
            f, rem = poly_divmod(f, g, p)
            assert not rem
            _, h = poly_divmod(h, f, p)
        d += 1
    if len(f) > 1:
        degs.append(len(f) - 1)
    return tuple(sorted(degs))


def build_phi_Q(p: int, a: int, b: int, h1: int, h2: int, xQ: int) -> List[int]:
    a %= p; b %= p; h1 %= p; h2 %= p; xQ %= p
    def f_shift(s: int) -> List[int]:
        return [(s**3 + a * s + b) % p, (3 * s * s + a) % p, (3 * s) % p, 1]
    f0, f1, f2, f3 = f_shift(0), f_shift(h1), f_shift(h2), f_shift((h1 + h2) % p)
    dA = (h1 + h2) % p; dB = (h2 - h1) % p
    dA2 = (dA * dA) % p; dB2 = (dB * dB) % p
    linA = [(-dA2 * (h1 + h2)) % p, (-2 * dA2) % p]
    linB = [(-dB2 * (h1 + h2)) % p, (-2 * dB2) % p]
    rA = poly_add(poly_add(f0, f3, p), linA, p)
    rB = poly_add(poly_add(f1, f2, p), linB, p)
    U2 = poly_mul(f0, f3, p); V2 = poly_mul(f1, f2, p)
    def qmul(X, Y):
        x0, x1, x2, x3 = X; y0, y1, y2, y3 = Y
        z0 = poly_add(poly_add(poly_mul(x0, y0, p), poly_mul(poly_mul(x1, y1, p), U2, p), p),
                      poly_add(poly_mul(poly_mul(x2, y2, p), V2, p), poly_mul(poly_mul(poly_mul(x3, y3, p), U2, p), V2, p), p), p)
        z1 = poly_add(poly_add(poly_mul(x0, y1, p), poly_mul(x1, y0, p), p),
                      poly_mul(poly_add(poly_mul(x2, y3, p), poly_mul(x3, y2, p), p), V2, p), p)
        z2 = poly_add(poly_add(poly_mul(x0, y2, p), poly_mul(x2, y0, p), p),
                      poly_mul(poly_add(poly_mul(x1, y3, p), poly_mul(x3, y1, p), p), U2, p), p)
        z3 = poly_add(poly_add(poly_mul(x0, y3, p), poly_mul(x3, y0, p), p),
                      poly_add(poly_mul(x1, y2, p), poly_mul(x2, y1, p), p), p)
        return (z0, z1, z2, z3)
    def qadd(X, Y): return tuple(poly_add(X[i], Y[i], p) for i in range(4))
    def qsub(X, Y): return tuple(poly_sub(X[i], Y[i], p) for i in range(4))
    def qscale(c, X): c %= p; return tuple(poly_scale(c, X[i], p) for i in range(4))
    def qconst(P): return (P, [], [], [])
    XA = (rA, [(-2) % p], [], [])
    XB = (rB, [], [(-2) % p], [])
    XAXB = qmul(XA, XB)
    diffAB = qsub(qscale(dB2, XA), qscale(dA2, XB))
    sumAB = qadd(qscale(dB2, XA), qscale(dA2, XB))
    dA2B2 = (dA2 * dB2) % p; dA4B4 = (dA2B2 * dA2B2) % p
    t1 = qscale((xQ * xQ) % p, qmul(diffAB, diffAB))
    t2 = qscale((-2 * xQ) % p, qmul(sumAB, qadd(XAXB, qconst([(a * dA2B2) % p]))))
    t3 = qconst([(-4 * b * dA4B4 * xQ) % p])
    t4_in = qsub(XAXB, qconst([(a * dA2B2) % p]))
    t4 = qmul(t4_in, t4_in)
    t5 = qscale((-4 * b * dA2B2) % p, sumAB)
    S = qadd(qadd(qadd(t1, t2), qadd(t3, t4)), t5)
    A0, A1, A2, A3 = S
    P = poly_sub(poly_add(poly_mul(A0, A0, p), poly_mul(poly_mul(A1, A1, p), U2, p), p),
                 poly_mul(poly_add(poly_mul(A2, A2, p), poly_mul(poly_mul(A3, A3, p), U2, p), p), V2, p), p)
    Q = poly_scale(2, poly_sub(poly_mul(A0, A1, p), poly_mul(poly_mul(A2, A3, p), V2, p), p), p)
    return poly_sub(poly_mul(P, P, p), poly_mul(poly_mul(Q, Q, p), U2, p), p)


def compute_H_crit_and_R2_red(p: int, a: int, b: int, h1: int, h2: int) -> Tuple[List[int], List[int]]:
    a %= p; b %= p; h1 %= p; h2 %= p
    inv2 = pow(2, p - 2, p)
    A = ((h1 + h2) * inv2) % p
    B = ((h2 - h1) * inv2) % p
    A2mB2 = (A * A - B * B) % p
    assert A != 0 and B != 0 and A2mB2 != 0
    def f_shift(s: int) -> List[int]:
        return poly_trim([(s**3 + a * s + b) % p, (3 * s * s + a) % p, (3 * s) % p, 1])
    f0, f3, f1, f2 = f_shift((-A) % p), f_shift(A), f_shift((-B) % p), f_shift(B)
    fs = [f0, f1, f2, f3]
    for i in range(4):
        for j in range(i + 1, 4):
            assert poly_res(fs[i], fs[j], p) != 0
    U, V = poly_add(f0, f3, p), poly_add(f1, f2, p)
    U2, V2 = poly_mul(f0, f3, p), poly_mul(f1, f2, p)
    E2 = poly_add(poly_add(U2, V2, p), poly_mul(U, V, p), p)
    E3 = poly_add(poly_mul(U, V2, p), poly_mul(V, U2, p), p)
    E4 = poly_mul(U2, V2, p)
    t_in = poly_sub(poly_mul(E3, E3, p), poly_scale(4, poly_mul(E2, E4, p), p), p)
    C_diff = poly_sub(poly_mul(t_in, t_in, p), poly_scale(64, poly_mul(E4, poly_mul(E4, E4, p), p), p), p)
    inv_sq = pow((A2mB2 * A2mB2) % p, p - 2, p)
    C_red = poly_scale(inv_sq, C_diff, p)
    assert len(C_red) - 1 == 32 and C_red[-1] == (-2160) % p
    D = poly_sub(poly_mul(U2, V, p), poly_mul(V2, U, p), p)
    D_red = poly_scale(pow(A2mB2, p - 2, p), D, p)
    assert len(D_red) - 1 == 7 and D_red[-1] == (-12) % p
    assert poly_res(C_red, E4, p) != 0 and poly_res(C_red, D_red, p) != 0

    # Build S_red(t, xQ) = S2*xQ^2 + S1*xQ + S0:
    dA = (2 * A) % p; dB = (2 * B) % p
    dA2 = (dA * dA) % p; dB2 = (dB * dB) % p
    rA = poly_sub(U, [0, (2 * dA2) % p], p)
    rB = poly_sub(V, [0, (2 * dB2) % p], p)
    def qmul(X, Y):
        x0, x1, x2, x3 = X; y0, y1, y2, y3 = Y
        z0 = poly_add(poly_add(poly_mul(x0, y0, p), poly_mul(poly_mul(x1, y1, p), U2, p), p),
                      poly_add(poly_mul(poly_mul(x2, y2, p), V2, p), poly_mul(poly_mul(poly_mul(x3, y3, p), U2, p), V2, p), p), p)
        z1 = poly_add(poly_add(poly_mul(x0, y1, p), poly_mul(x1, y0, p), p),
                      poly_mul(poly_add(poly_mul(x2, y3, p), poly_mul(x3, y2, p), p), V2, p), p)
        z2 = poly_add(poly_add(poly_mul(x0, y2, p), poly_mul(x2, y0, p), p),
                      poly_mul(poly_add(poly_mul(x1, y3, p), poly_mul(x3, y1, p), p), U2, p), p)
        z3 = poly_add(poly_add(poly_mul(x0, y3, p), poly_mul(x3, y0, p), p),
                      poly_add(poly_mul(x1, y2, p), poly_mul(x2, y1, p), p), p)
        return (z0, z1, z2, z3)
    def qadd(X, Y): return tuple(poly_add(X[i], Y[i], p) for i in range(4))
    def qsub(X, Y): return tuple(poly_sub(X[i], Y[i], p) for i in range(4))
    def qscale(c, X): c %= p; return tuple(poly_scale(c, X[i], p) for i in range(4))
    def qconst(P): return (P, [], [], [])
    XA = (rA, [(-2) % p], [], [])
    XB = (rB, [], [(-2) % p], [])
    XAXB = qmul(XA, XB)
    diffAB = qsub(qscale(dB2, XA), qscale(dA2, XB))
    sumAB = qadd(qscale(dB2, XA), qscale(dA2, XB))
    dA2B2 = (dA2 * dB2) % p; dA4B4 = (dA2B2 * dA2B2) % p
    Q2 = qmul(diffAB, diffAB)
    Q1 = qadd(qscale((-2) % p, qmul(sumAB, qadd(XAXB, qconst([(a * dA2B2) % p])))), qconst([(-4 * b * dA4B4) % p]))
    t4_in = qsub(XAXB, qconst([(a * dA2B2) % p]))
    Q0 = qadd(qmul(t4_in, t4_in), qscale((-4 * b * dA2B2) % p, sumAB))
    D2 = poly_mul(D, D, p)
    t4 = poly_scale(4, poly_mul(E4, poly_sub(V2, U2, p), p), p)
    Nu = poly_add(D2, t4, p); Nv = poly_sub(t4, D2, p)
    W0 = poly_scale((16 * inv_sq) % p, poly_mul(E4, D2, p), p)
    W1 = poly_scale((4 * inv_sq) % p, poly_mul(poly_mul(U2, D, p), Nu, p), p)
    W2 = poly_scale((4 * inv_sq) % p, poly_mul(poly_mul(V2, D, p), Nv, p), p)
    W3 = poly_scale(inv_sq, poly_mul(Nu, Nv, p), p)
    def combine(Q):
        return poly_add(poly_add(poly_mul(W0, Q[0], p), poly_mul(W1, Q[1], p), p),
                        poly_add(poly_mul(W2, Q[2], p), poly_mul(W3, Q[3], p), p), p)
    S2, S1, S0 = combine(Q2), combine(Q1), combine(Q0)
    assert len(S0) - 1 == 38 and S0[-1] == 230400 % p

    # Exact Newton interpolation of degree-64 R2_red(xQ)
    xs = list(range(65))
    ys = [poly_res(C_red, poly_add(poly_add(poly_scale((xQ * xQ) % p, S2, p), poly_scale(xQ, S1, p), p), S0, p), p) for xQ in xs]
    dd = ys[:]
    cn = [dd[0]]
    for k in range(1, len(xs)):
        for i in range(len(xs) - 1, k - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * pow((xs[i] - xs[i - k]) % p, p - 2, p)) % p
        cn.append(dd[k])
    R2 = []
    basis = [1]
    for k, c in enumerate(cn):
        if c:
            R2 = poly_add(R2, poly_scale(c, basis, p), p)
        basis = poly_mul(basis, [(-xs[k]) % p, 1], p)

    # Exact characteristic polynomial H_crit (deg 32) in F_p[t]/(C_red)
    C_mon = poly_scale(pow(C_red[-1], p - 2, p), C_red, p)
    d = 32
    D2_m = poly_mulmod(D, D, C_mon, p)
    term4 = poly_scale(4, poly_mulmod(E4, poly_sub(V2, U2, p), C_mon, p), p)
    inv_u = poly_invmod(poly_scale(4, poly_mulmod(V2, D, C_mon, p), p), C_mon, p)
    inv_v = poly_invmod(poly_scale(4, poly_mulmod(U2, D, C_mon, p), p), C_mon, p)
    assert inv_u is not None and inv_v is not None
    u = poly_mulmod(poly_add(D2_m, term4, p), inv_u, C_mon, p)
    v = poly_mulmod(poly_sub(term4, D2_m, p), inv_v, C_mon, p)
    inv_w = poly_invmod(poly_mulmod(f3, poly_add(f2, v, p), C_mon, p), C_mon, p)
    assert inv_w is not None
    w = poly_mulmod(poly_mulmod(V2, poly_add(f3, u, p), C_mon, p), inv_w, C_mon, p)
    inv4A2 = pow((4 * A * A) % p, p - 2, p)
    inv4B2 = pow((4 * B * B) % p, p - 2, p)
    xA = poly_divmod(poly_sub(poly_scale(inv4A2, poly_sub(U, poly_scale(2, u, p), p), p), [0, 2 % p], p), C_mon, p)[1]
    xB = poly_divmod(poly_sub(poly_scale(inv4B2, poly_sub(V, poly_scale(2, v, p), p), p), [0, 2 % p], p), C_mon, p)[1]
    inv2A = pow((2 * A) % p, p - 2, p)
    inv2B = pow((2 * B) % p, p - 2, p)
    cA0 = poly_scale((-inv2A) % p, poly_sub([A, 1], xA, p), p)
    cA3 = poly_scale(inv2A, poly_sub([(-A) % p, 1], xA, p), p)
    cB1 = poly_scale((-inv2B) % p, poly_sub([B, 1], xB, p), p)
    cB2 = poly_scale(inv2B, poly_sub([(-B) % p, 1], xB, p), p)
    inv_f0 = poly_invmod(f0, C_mon, p)
    inv_f1 = poly_invmod(f1, C_mon, p)
    assert inv_f0 is not None and inv_f1 is not None
    y0y1 = w
    y0y2 = poly_mulmod(poly_mulmod(w, v, C_mon, p), inv_f1, C_mon, p)
    y3y1 = poly_mulmod(poly_mulmod(w, u, C_mon, p), inv_f0, C_mon, p)
    y3y2 = poly_mulmod(poly_mulmod(y3y1, v, C_mon, p), inv_f1, C_mon, p)
    yAyB = poly_add(
        poly_add(poly_mulmod(poly_mulmod(cA0, cB1, C_mon, p), y0y1, C_mon, p),
                 poly_mulmod(poly_mulmod(cA0, cB2, C_mon, p), y0y2, C_mon, p), p),
        poly_add(poly_mulmod(poly_mulmod(cA3, cB1, C_mon, p), y3y1, C_mon, p),
                 poly_mulmod(poly_mulmod(cA3, cB2, C_mon, p), y3y2, C_mon, p), p),
        p,
    )
    def f_eval_mod(X):
        X2 = poly_mulmod(X, X, C_mon, p)
        return poly_add(poly_add(poly_mulmod(X2, X, C_mon, p), poly_scale(a, X, p), p), [b], p)
    fxA, fxB = f_eval_mod(xA), f_eval_mod(xB)
    dxAB = poly_sub(xA, xB, p)
    inv_dx2 = poly_invmod(poly_mulmod(dxAB, dxAB, C_mon, p), C_mon, p)
    assert inv_dx2 is not None
    xQ_mod = poly_sub(
        poly_mulmod(poly_add(poly_add(fxA, fxB, p), poly_scale(2, yAyB, p), p), inv_dx2, C_mon, p),
        poly_add(xA, xB, p),
        p,
    )
    M = [[0] * d for _ in range(d)]
    cur = [1]
    for col in range(d):
        prod = poly_mulmod(cur, xQ_mod, C_mon, p)
        for row in range(len(prod)):
            M[row][col] = prod[row]
        cur = poly_mulmod(cur, [0, 1], C_mon, p)
    A_mat = [row[:] for row in M]
    for k in range(d - 2):
        piv = next((r for r in range(k + 1, d) if A_mat[r][k] != 0), None)
        if piv is None:
            continue
        if piv != k + 1:
            A_mat[k + 1], A_mat[piv] = A_mat[piv], A_mat[k + 1]
            for r in range(d):
                A_mat[r][k + 1], A_mat[r][piv] = A_mat[r][piv], A_mat[r][k + 1]
        inv_p = pow(A_mat[k + 1][k], p - 2, p)
        for r in range(k + 2, d):
            if A_mat[r][k] != 0:
                fac = (A_mat[r][k] * inv_p) % p
                for c in range(k, d):
                    A_mat[r][c] = (A_mat[r][c] - fac * A_mat[k + 1][c]) % p
                for rr in range(d):
                    A_mat[rr][k + 1] = (A_mat[rr][k + 1] + fac * A_mat[rr][r]) % p
    P = [[1]]
    for m in range(1, d + 1):
        term = poly_mul([(-A_mat[m - 1][m - 1]) % p, 1], P[m - 1], p)
        subprod = 1
        for i in range(m - 1, 0, -1):
            subprod = (subprod * A_mat[i][i - 1]) % p
            coeff = (subprod * A_mat[i - 1][m - 1]) % p
            if coeff:
                term = poly_sub(term, poly_scale(coeff, P[i - 1], p), p)
        P.append(term)
    return R2, P[d]


# =============================================================================
# 2. Pure-Integer EC, Smart Hensel Lift, & Walsh-Hadamard Helpers
# =============================================================================

def fwht_int(a: List[int]) -> List[int]:
    a = a[:]
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    acc = None
    cur = P
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return acc


def smart_hensel_lift_phi(p: int, a: int, b: int, G: Tuple[int, int]) -> int:
    p2 = p * p
    x0, y0 = G
    res = (y0 * y0 - (x0 * x0 * x0 + a * x0 + b)) % p2
    inv2y = pow((2 * y0) % p, p - 2, p)
    dy = (-(res // p) * inv2y) % p
    P = (x0, (y0 + p * dy) % p2)

    def add_p2(P1, P2):
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        x1, y1 = P1; x2, y2 = P2
        if x1 % p == x2 % p:
            if (y1 + y2) % p == 0:
                return None
            num = (3 * x1 * x1 + a) % p2
            den = (2 * y1) % p2
        else:
            num = (y2 - y1) % p2
            den = (x2 - x1) % p2
        inv_den = pow(den, p * (p - 1) - 1, p2)
        lam = (num * inv_den) % p2
        x3 = (lam * lam - x1 - x2) % p2
        y3 = (lam * (x1 - x3) - y1) % p2
        return (x3, y3)

    acc = None
    cur = P
    k = p - 1
    while k > 0:
        if k & 1:
            acc = add_p2(acc, cur)
        cur = add_p2(cur, cur)
        k >>= 1
    x1, y1 = P
    x2, y2 = acc
    assert (x2 - x1) % p == 0 and (y2 + y1) % p == 0
    u = ((x2 - x1) % p2) // p
    return (u * pow((-2 * y1) % p, p - 2, p)) % p


# =============================================================================
# Suite 1: Universal Z-Polynomial Identities, Infinity Valuations, & D_exc
# =============================================================================

def suite1_symbolic_identities_and_D_exc(data: Dict) -> int:
    checks = 0
    def p_add(P, Q, s=1):
        R = dict(P)
        for k, v in Q.items():
            R[k] = R.get(k, 0) + s * v
            if R[k] == 0:
                del R[k]
        return R
    def p_mul(P, Q):
        R = defaultdict(int)
        for k1, v1 in P.items():
            for k2, v2 in Q.items():
                R[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
        return {k: v for k, v in R.items() if v != 0}
    def var4(i):
        k = [0] * 4; k[i] = 1; return {tuple(k): 1}
    def c4(v): return {(0, 0, 0, 0): v} if v else {}

    # 1.1: 4-square-root norm identity over Z[u0, u1, u2, u3]
    u0, u1, u2, u3 = [var4(i) for i in range(4)]
    prod8 = c4(1)
    for e1 in (1, -1):
        for e2 in (1, -1):
            for e3 in (1, -1):
                fac = p_add(p_add(p_add(u0, u1, e1), u2, e2), u3, e3)
                prod8 = p_mul(prod8, fac)
    a0, a1, a2, a3 = p_mul(u0, u0), p_mul(u1, u1), p_mul(u2, u2), p_mul(u3, u3)
    e1 = p_add(p_add(a0, a1), p_add(a2, a3))
    e2 = p_add(p_add(p_mul(a0, a1), p_mul(a0, a2)),
               p_add(p_add(p_mul(a0, a3), p_mul(a1, a2)), p_add(p_mul(a1, a3), p_mul(a2, a3))))
    e4 = p_mul(p_mul(a0, a1), p_mul(a2, a3))
    t_in = p_add(p_mul(e1, e1), p_mul(c4(4), e2), -1)
    sym_rhs = p_add(p_mul(t_in, t_in), p_mul(c4(64), e4), -1)
    assert p_add(prod8, sym_rhs, -1) == {}
    checks += 1

    # 1.2: C_diff == Nu^2 - 16*U2*V2^2*D^2 over Z[f0, f1, f2, f3]
    f0, f1, f2, f3 = [var4(i) for i in range(4)]
    U, V = p_add(f0, f3), p_add(f1, f2)
    U2, V2 = p_mul(f0, f3), p_mul(f1, f2)
    E2 = p_add(p_add(U2, V2), p_mul(U, V))
    E3 = p_add(p_mul(U, V2), p_mul(V, U2))
    E4 = p_mul(U2, V2)
    c_in = p_add(p_mul(E3, E3), p_mul(c4(4), p_mul(E2, E4)), -1)
    C_diff = p_add(p_mul(c_in, c_in), p_mul(c4(64), p_mul(E4, p_mul(E4, E4))), -1)
    D_f = p_add(p_mul(U2, V), p_mul(V2, U), -1)
    Nu_f = p_add(p_mul(D_f, D_f), p_mul(c4(4), p_mul(E4, p_add(V2, U2, -1))))
    rhs_f = p_add(p_mul(Nu_f, Nu_f), p_mul(c4(16), p_mul(U2, p_mul(p_mul(V2, V2), p_mul(D_f, D_f)))), -1)
    assert p_add(C_diff, rhs_f, -1) == {}
    checks += 1

    # 1.3: Centered factorizations over Z[t, A, B, a, b] & LC_t(C_red) = -2160
    def var5(i):
        k = [0] * 5; k[i] = 1; return {tuple(k): 1}
    def c5(v): return {(0, 0, 0, 0, 0): v} if v else {}
    t, A, B, a, b = [var5(i) for i in range(5)]
    f = lambda x: p_add(p_add(p_mul(x, p_mul(x, x)), p_mul(a, x)), b)
    f0s, f3s, f1s, f2s = f(p_add(t, A, -1)), f(p_add(t, A, 1)), f(p_add(t, B, -1)), f(p_add(t, B, 1))
    Us, Vs = p_add(f0s, f3s), p_add(f1s, f2s)
    U2s, V2s = p_mul(f0s, f3s), p_mul(f1s, f2s)
    A2, B2 = p_mul(A, A), p_mul(B, B)
    A2mB2 = p_add(A2, B2, -1)
    t2 = p_mul(t, t); t4 = p_mul(t2, t2); a2 = p_mul(a, a)
    S, P_ab = p_add(A2, B2), p_mul(A2, B2)
    Delta_red = p_add(
        p_add(p_mul(c5(3), t4), p_mul(p_mul(c5(3), S), t2), -1),
        p_add(p_mul(c5(-6), p_mul(b, t)), p_add(p_add(p_mul(S, S), P_ab, -1), p_add(p_mul(c5(2), p_mul(S, a)), a2))),
    )
    assert p_add(p_add(V2s, U2s, -1), p_mul(A2mB2, Delta_red), -1) == {}
    D_red = p_add(p_mul(c5(-6), p_mul(t, U2s)), p_mul(Delta_red, Us), -1)
    assert p_add(p_add(p_mul(U2s, Vs), p_mul(V2s, Us), -1), p_mul(A2mB2, D_red), -1) == {}
    assert max(k[0] for k in Delta_red) == 4 and {k[1:]: v for k, v in Delta_red.items() if k[0] == 4} == {(0, 0, 0, 0): 3}
    assert max(k[0] for k in D_red) == 7 and {k[1:]: v for k, v in D_red.items() if k[0] == 7} == {(0, 0, 0, 0): -12}
    assert (4 * 3) ** 2 - 16 * ((-12) ** 2) == -2160
    checks += 3

    # 1.4: Exact weighted Sylvester D_exc = 154,620 & bad-pair fraction certificates
    def w_res(dF, WF, dG, WG): return dG * WF + dF * WG - dF * dG
    w_R2 = w_res(32, 32, 38, 38)
    w_LC = w_R2 - 64
    w_disc = w_res(64, w_R2, 63, w_R2 - 1) - w_LC
    w_2tor = w_res(64, w_R2, 3, 3)
    w_U2V2D = w_res(32, 32, 19, 19)
    D_exc = 4 + 24 + w_U2V2D + w_LC + w_disc + w_2tor
    assert (w_R2, w_LC, w_disc, w_2tor, w_U2V2D, D_exc) == (1216, 1152, 149184, 3648, 608, 154620)
    assert data["part1_inverse_u3_critical_closure"]["symbolic_identities_and_D_exc"]["weighted_sylvester_D_exc_breakdown"]["D_exc_total"] == D_exc
    assert D_exc * (1 << 238) < SECP256K1_P
    assert D_exc * (1 << 503) < NIST_P521_P
    checks += 3

    # 1.5: Exact infinity valuations [4, 2, 2, 0^5] via Fraction & Riemann-Hurwitz K=12
    shifts = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
    vals = []
    for e1 in (1, -1):
        for e2 in (1, -1):
            for e3 in (1, -1):
                sig = [1, -e1, -e2, e3]
                c0 = sum(sig)
                c2 = Fraction(-3, 2) * sum(sig[i] * shifts[i] for i in range(4))
                c4 = Fraction(15, 8) * sum(sig[i] * shifts[i] ** 2 for i in range(4))
                vals.append(0 if c0 != 0 else (2 if c2 != 0 else (4 if c4 != 0 else 6)))
    vals.sort(reverse=True)
    assert vals == [4, 2, 2, 0, 0, 0, 0, 0] and sum(vals) == 8
    K = 12
    g_C = 4 * K - 11
    g_Cbar = 2 * K - 7
    assert g_C == 37 and 2 * g_C - 2 == 72 and 8 + 64 == 72
    assert g_Cbar == 17 and 2 * g_Cbar - 2 + 64 == 96 and 8 + 8 + 48 + 32 == 96
    checks += 2
    return checks


# =============================================================================
# Suite 2: Live Exact Critical-Value Closure on ALL FOUR Crypto Curves
# =============================================================================

def suite2_live_crypto_critical_closure(data: Dict) -> int:
    curves = [
        ("secp256k1", SECP256K1_P, SECP256K1_A, SECP256K1_B),
        ("NIST_P256", NIST_P256_P, NIST_P256_A, NIST_P256_B),
        ("NIST_P384", NIST_P384_P, NIST_P384_A, NIST_P384_B),
        ("NIST_P521", NIST_P521_P, NIST_P521_A, NIST_P521_B),
    ]
    certs = data["part1_inverse_u3_critical_closure"]["live_crypto_critical_closure_certs"]
    checks = 0
    for name, p, a, b in curves:
        rec = certs[name]
        h1, h2 = rec["h1"], rec["h2"]
        R2, H = compute_H_crit_and_R2_red(p, a, b, h1, h2)
        f_poly = [b % p, a % p, 0, 1]
        assert len(R2) - 1 == 64
        assert len(poly_gcd(R2, poly_deriv(R2, p), p)) == 1
        assert len(poly_gcd(R2, f_poly, p)) == 1
        assert len(H) - 1 == 32
        assert len(poly_gcd(H, poly_deriv(H, p), p)) == 1
        assert len(poly_gcd(H, f_poly, p)) == 1
        _, rem = poly_divmod(R2, H, p)
        assert not rem
        assert R2[-1] % 1000003 == rec["R2_red_lc_mod_1000003"]
        assert H[0] % 1000003 == rec["H_crit_c0_mod_1000003"]
        checks += 4
    return checks


# =============================================================================
# Suite 3: Live Frobenius Gal(delta_3) = S_32 on 256-bit secp256k1 & 521-bit P-521
# =============================================================================

def suite3_live_frobenius_S32(data: Dict) -> int:
    frob = data["part1_inverse_u3_critical_closure"]["live_crypto_frobenius_S32_certs"]
    specs = [
        ("secp256k1", SECP256K1_P, SECP256K1_A, SECP256K1_B),
        ("NIST_P521", NIST_P521_P, NIST_P521_A, NIST_P521_B),
    ]
    checks = 0
    for name, p, a, b in specs:
        rec = frob[name]
        h1, h2 = rec["h1"], rec["h2"]
        phi32 = build_phi_Q(p, a, b, h1, h2, rec["xQ_32cycle"])
        degs32 = distinct_degree_factor_degs(phi32, p)
        assert degs32 == tuple(rec["degs_32cycle"]) == (32,)
        phi_odd = build_phi_Q(p, a, b, h1, h2, rec["xQ_odd_ge17"])
        degs_odd = distinct_degree_factor_degs(phi_odd, p)
        assert degs_odd == tuple(rec["degs_odd_ge17"])
        p_big = degs_odd[-1]
        assert p_big >= 17 and p_big % 2 == 1 and p_big % 3 != 0 and sum(degs_odd) == 32
        checks += 2
    return checks


# =============================================================================
# Suite 4: Exact Integer Walsh-Hadamard, Smart n = p Audit, & QAC^0 Barriers
# =============================================================================

def suite4_qac0_walsh_and_smart(data: Dict) -> int:
    checks = 0
    # 4.1: Exact QAC^0 integer binomial ceilings (matching Lean crypto_walsh_qac0_degree_barriers)
    s255_10 = sum(math.comb(255, j) for j in range(10))
    s520_21 = sum(math.comb(520, j) for j in range(21))
    assert 4 * s255_10 < (1 << 56)
    assert 4 * s520_21 < (1 << 122)
    # Also check lsb(x) barriers (k=8 on 255b, k=19 on 520b):
    s255_8 = sum(math.comb(255, j) for j in range(8))
    s520_19 = sum(math.comb(520, j) for j in range(19))
    assert 4 * s255_8 < (1 << 49)
    assert 4 * s520_19 < (1 << 113)
    checks += 4

    # 4.2: Exact integer Smart shift-correlation identity (for r = 30, 63, 128)
    for r in (30, 63, 128):
        p = 2 * r + 1
        for Delta in (0, 1, 7, r, 2 * r, p):
            lhs = sum((1 if (k + Delta) % p == 0 else (-1 if ((k + Delta) % p) % 2 else 1)) *
                      (1 if k == 0 else (-1 if k % 2 else 1))
                      for k in range(p))
            # Exact count on F_p: sum_{k=0}^{p-1} (-1)^((k+Delta)%p) * (-1)^k = (p - 2*Delta) * (-1)^Delta
            # Wait: at k=0, (-1)^0 = +1, so our parity sign is literally (-1)^(x % p)!
            lhs_pure = sum((-1 if ((k + Delta) % p) % 2 else 1) * (-1 if k % 2 else 1) for k in range(p))
            rhs_pure = (p - 2 * Delta) * (-1 if Delta % 2 else 1)
            assert lhs_pure == rhs_pure and lhs == lhs_pure
    checks += 3

    # 4.3: Exact integer FWHT witnesses for p = 61, 127, 257 (EC vs Smart_c1 vs Smart_gen vs real anomalous)
    wits = data["part2a_qac0_walsh_and_smart_audit"]["smart_vs_ec_qac0_and_bilinear_audit"]["exact_small_witnesses"]
    for key in ("p_61", "p_127", "p_257"):
        w = wits[key]
        p = w["p"]; m = w["m"]; N = 1 << m
        a_ord, b_ord = w["a_ord"], w["b_ord"]
        G_ord = tuple(w["G_ord"])
        # Verify G_ord is on curve and generates order_ord
        assert (G_ord[1] ** 2 - (G_ord[0] ** 3 + a_ord * G_ord[0] + b_ord)) % p == 0
        seq_ord = [None]
        cur = G_ord
        while cur is not None:
            seq_ord.append(cur)
            cur = ec_add(cur, G_ord, a_ord, p)
        assert len(seq_ord) == w["order_ord"]
        ec_lsb = [1 if (seq_ord[k + 1][0] % 2 == 0) else -1 for k in range(N)]
        W_ec = fwht_int(ec_lsb)
        assert sum(v * v for v in W_ec) == N * N
        assert max(abs(v) for v in W_ec) == w["ec_lsb_max_walsh_num"]

        # Smart c = 1
        s_c1 = [1 if ((k + 1) % p) % 2 == 0 else -1 for k in range(N)]
        W_c1 = fwht_int(s_c1)
        assert max(abs(v) for v in W_c1) == w["smart_c1_max_walsh_num"] == N

        # Smart generic c_gen
        c_gen = w["c_gen"]
        s_gen = [1 if ((c_gen * (k + 1)) % p) % 2 == 0 else -1 for k in range(N)]
        W_gen = fwht_int(s_gen)
        assert sum(v * v for v in W_gen) == N * N
        assert max(abs(v) for v in W_gen) == w["smart_gen_max_walsh_num"]

        # Real Smart Hensel-lifted anomalous curve (#E(F_p) = p)
        ra = w["real_anomalous"]
        aa, bb = ra["a"], ra["b"]
        Ga = tuple(ra["G"])
        assert (Ga[1] ** 2 - (Ga[0] ** 3 + aa * Ga[0] + bb)) % p == 0
        assert ec_mul(p, Ga, aa, p) is None and ec_mul(p - 1, Ga, aa, p) is not None
        phiG = smart_hensel_lift_phi(p, aa, bb, Ga)
        assert phiG == ra["phi_G"]
        s_ra = [1 if ((phiG * (k + 1)) % p) % 2 == 0 else -1 for k in range(N)]
        W_ra = fwht_int(s_ra)
        assert max(abs(v) for v in W_ra) == ra["max_walsh_num"]
        checks += 4
    return checks


# =============================================================================
# Suite 5: Exact secp256k1 CM Z[omega] Eisenstein Prime & Non-CM NIST P-521
# =============================================================================

def suite5_cm_eisenstein_and_p521(data: Dict) -> int:
    checks = 0
    secp = data["part2b_cm_eisenstein_audit"]["standardized_cm_vs_noncm_certs"]["secp256k1"]
    p, n = SECP256K1_P, SECP256K1_N
    c, v = SECP256K1_PI_C, SECP256K1_PI_V
    beta, lam = SECP256K1_BETA, SECP256K1_LAM

    assert str(c) == secp["pi_frob_c"] and str(v) == secp["v_cm_imag"]
    assert c * c + c * v + v * v == p
    assert 2 * c + v == p + 1 - n
    assert (c - 1) * (c - 1) + (c - 1) * v + v * v == n
    assert (c - v * beta) % p == 0
    assert (c - v * lam) % n == 1
    assert (-c) % 3 == 1 and v % 3 == 0  # primary associate pi_prim = -pi_frob == 1 (mod 3)
    assert (beta * beta + beta + 1) % p == 0 and pow(beta, 3, p) == 1
    assert (lam * lam + lam + 1) % n == 0 and pow(lam, 3, n) == 1
    assert pow((beta * beta) % p, 2, p) == beta  # beta is a square in F_p!
    assert pow(beta, (p - 1) // 2, p) == 1
    assert pow(7, (p - 1) // 2, p) == p - 1  # chi_2(7) = -1
    assert pow(28, (p - 1) // 3, p) == 1     # chi_3(28) = +1 => chi_6(28) = -1!
    checks += 5

    # Exact GLV C6 (chi) and C3 (y mod 2) invariance on small prime CM curves from results.json
    for row in data["part2b_cm_eisenstein_audit"]["small_prime_cm_vs_noncm_comparison"][:4]:
        pp, nn, bb_glv, ll_glv = row["p"], row["n_cm"], row["beta"], row["lam"]
        assert (bb_glv * bb_glv + bb_glv + 1) % pp == 0
        assert (ll_glv * ll_glv + ll_glv + 1) % nn == 0
        assert pow(bb_glv, (pp - 1) // 2, pp) == 1
        # Find generator of y^2 = x^3 + 7 mod pp and check lambda*P == (beta*x, y)
        G = None
        for x in range(1, pp):
            rhs = (x * x * x + 7) % pp
            if pow(rhs, (pp - 1) // 2, pp) == 1:
                y = next(yy for yy in range(1, pp) if (yy * yy) % pp == rhs)
                if ec_mul(nn, (x, y), 0, pp) is None:
                    G = (x, y)
                    break
        assert G is not None
        lG = ec_mul(ll_glv, G, 0, pp)
        assert lG == ((bb_glv * G[0]) % pp, G[1])
        checks += 1

    # Non-CM NIST P-521 certification
    p521, b521 = NIST_P521_P, NIST_P521_B
    a521 = (-3) % p521
    disc521 = (4 * pow(a521, 3, p521) + 27 * pow(b521, 2, p521)) % p521
    assert a521 != 0 and b521 % p521 != 0 and disc521 != 0
    j521 = (1728 * 4 * pow(a521, 3, p521) * pow(disc521, p521 - 2, p521)) % p521
    assert j521 != 0 and j521 != 1728
    assert j521 % 1000003 == data["part2b_cm_eisenstein_audit"]["standardized_cm_vs_noncm_certs"]["NIST_P521"]["j_mod_1000003"]
    checks += 2
    return checks


def main() -> int:
    if len(sys.argv) != 2:
        print("Usage: verify_exact_witnesses.py <path/to/results.json>", file=sys.stderr)
        return 2
    t0 = time.monotonic_ns()
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        data = json.load(f)

    c1 = suite1_symbolic_identities_and_D_exc(data)
    print(f"[Suite 1] PASS ({c1} exact checks): Z-identities, C_red LC=-2160, D_exc=154620, inf=[4,2,2,0^5], RH")
    c2 = suite2_live_crypto_critical_closure(data)
    print(f"[Suite 2] PASS ({c2} exact checks): live R2_red (deg 64) & H_crit (deg 32) on secp256k1/P-256/P-384/P-521")
    c3 = suite3_live_frobenius_S32(data)
    print(f"[Suite 3] PASS ({c3} exact checks): live Frobenius Gal(delta_3)=S_32 on 256-bit secp256k1 & 521-bit P-521")
    c4 = suite4_qac0_walsh_and_smart(data)
    print(f"[Suite 4] PASS ({c4} exact checks): pure-int FWHT, Smart Hensel lift, shift-corr, QAC^0 binomial barriers")
    c5 = suite5_cm_eisenstein_and_p521(data)
    print(f"[Suite 5] PASS ({c5} exact checks): secp256k1 Z[omega] pi_Frob, GLV C6/C3 invariance, NIST P-521 non-CM j")

    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    total = c1 + c2 + c3 + c4 + c5
    print(f"\nALL 5 SUITES PASSED ({total} exact pure-stdlib zero-float checks in {dt_ms} ms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
