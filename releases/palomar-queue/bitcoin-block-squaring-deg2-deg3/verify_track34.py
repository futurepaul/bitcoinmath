#!/usr/bin/env python3
"""
Track 34 Independent Verification Suite:
Block-Squaring Degree-2, Degree-3, & Constant-Degree-d Boolean Polynomial
Non-Correlation on Literal Bitcoin secp256k1 & NIST P-521, Helper AND Gates
(With Unlimited Free Terminal ANDs), & NIST P-521 Shift-Resultant Nonvanishing
(via Irreducibility of Its Two Cubic Factors)
================================================================================

Run strictly with:
    taskset -c 3 python3 -W error -B verify_track34.py
"""

from __future__ import annotations

import math
import random
from fractions import Fraction
import numpy as np

# Exact Bitcoin secp256k1 & NIST P-521 parameters (matching BlockSquaring/CurvePrimes.lean)
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
P521_P = (1 << 521) - 1
P521_B = (
    0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
)

assert SECP_P == (1 << 256) - (1 << 32) - 977


# ---------------------------------------------------------------------------
# Suite 1: Exact Trapezoidal Reproducing Kernel & 1-Term / 2-Term Lyapunov
# ---------------------------------------------------------------------------

def fejer_kernel(R: int, phi: np.ndarray) -> np.ndarray:
    s = np.sin(math.pi * phi)
    out = np.empty_like(phi, dtype=np.float64)
    small = np.abs(s) < 1e-12
    out[small] = float(R)
    out[~small] = (np.sin(math.pi * R * phi[~small]) / s[~small]) ** 2 / float(R)
    return out


def trap_kernel(A: int, B: int, c_shift: int, phi: np.ndarray) -> np.ndarray:
    real_part = (A * fejer_kernel(A, phi) - B * fejer_kernel(B, phi)) / float(A - B)
    return np.exp(2j * math.pi * c_shift * phi) * real_part


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_sub_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]


def verify_suite1_kernel_and_lyapunov() -> None:
    print("[Suite 1] Trapezoidal Reproducing Kernel (Zero-Aliasing Sub-Prime) & 1-/2-Term Lyapunov...")

    # 1a. Verify exact zero-aliasing reproduction & sharp (A+B)/(A-B) prime L1 bound when A <= p
    rng = np.random.default_rng(202634)
    for p, m, r in [(251, 7, 2), (251, 7, 3), (509, 8, 2), (509, 8, 4), (1021, 9, 3)]:
        k = m - r
        N = 1 << k
        B = N // 2
        A = 1 << m  # A = 2^r * N < p, so ZERO nonzero multiples of p in (-A, A)!
        M = 2 * A   # M = 2^{r+1} * N = q' * 2^k, A + N/2 <= M
        assert B < A <= p and A + N // 2 <= M
        a_bits = rng.integers(0, 2, size=k)
        v = np.arange(N)
        signs = np.ones(N, dtype=np.float64)
        for j in range(k):
            if a_bits[j]:
                signs *= np.where((v >> j) & 1, -1.0, 1.0)
        xi = np.arange(p)
        t = np.arange(M)
        exact_F = np.exp(-2j * math.pi * np.outer(xi / p, v)) @ signs
        grid_F = np.exp(-2j * math.pi * np.outer(t / M, v)) @ signs
        # Note: e(-v * xi/p) = conj(e(v * xi/p)); use -xi/p in kernel
        Vmat = trap_kernel(A, B, N // 2, -xi[:, None] / p + t[None, :] / M)
        recon_F = (Vmat @ grid_F) / M
        max_err = float(np.max(np.abs(exact_F - recon_F)))
        emp_K = float(np.max(np.mean(np.abs(Vmat), axis=0)))
        theo_K = (A + B) / (A - B)
        assert max_err < 1e-9, f"Reproduction error {max_err}"
        assert emp_K <= theo_K + 1e-12
        assert abs(theo_K - (2 ** (r + 1) + 1) / (2 ** (r + 1) - 1)) < 1e-12
        print(f"  p={p:4d}, m={m}, r={r} (k={k}): err={max_err:.2e}, emp_K={emp_K:.6f} <= (2^{r+1}+1)/(2^{r+1}-1)={theo_K:.6f}")

    # 1b. Exact 1-term Lyapunov certificate: w1(t) = 1 + (2/7) sin(pi*t), lam1 = 53/40
    c1_one = Fraction(2, 7)
    lam1 = Fraction(53, 40)
    A1 = lam1 - c1_one
    B1 = lam1 * c1_one
    p1_1term = [A1 * A1 - 1, 2 * A1 * B1 - 1, B1 * B1]
    assert [x * 78400 for x in p1_1term] == [6281, -16708, 11236]
    disc1 = 16708 ** 2 - 4 * 11236 * 6281
    assert disc1 == -3136000 < 0
    print(f"  1-term Lyapunov (c=2/7, lam=53/40): disc = {disc1} < 0 (exact sum-of-squares on R)")

    # 1c. Exact 2-term Lyapunov certificate: w2(t) = 1 + (7/20) s - (7/200) s^2, lam2 = 1323/1000
    c1 = Fraction(7, 20)
    c2 = Fraction(-7, 200)
    lam2 = Fraction(1323, 1000)

    # P1(s) = (lam2*(1 + c1*s + c2*s^2) - c1)^2 - (1 + s)*(1 + c2 - c2*s/2)^2
    lhs1 = [lam2 - c1, lam2 * c1, lam2 * c2]
    rhs1 = [1 + c2, -c2 / 2]
    P1 = poly_sub_q(poly_mul_q(lhs1, lhs1), poly_mul_q([Fraction(1), Fraction(1)], poly_mul_q(rhs1, rhs1)))
    r1, r2 = Fraction(11, 10), Fraction(447, 25)
    q2 = Fraction(85766121, 40000000000)
    alpha = Fraction(101766779, 175032900)
    delta = Fraction(84783873100643, 14288400000000000000)
    R0 = Fraction(28289781727533, 25000000000000000)
    R1_at_1 = Fraction(1681176367189, 12500000000000000)
    assert q2 > 0 and delta > 0 and R0 > 0 and R1_at_1 > 0
    D = [r1 * r2, -(r1 + r2), Fraction(1)]
    Q_fac = [q2 * alpha * alpha + delta, -2 * q2 * alpha, q2]
    R_poly = [R0, R1_at_1 - R0, Fraction(0), Fraction(0), Fraction(0)]
    recon1 = [x + y for x, y in zip(poly_mul_q(D, Q_fac), R_poly)]
    assert recon1 == P1, "2-term P1 Putinar identity mismatch!"

    # P0(s) = (lam2*(1 + c1*s + c2*s^2) - c1*s)^2 - (1 + s)*(1 + c2*s/2)^2
    lhs0 = [lam2, lam2 * c1 - c1, lam2 * c2]
    rhs0 = [Fraction(1), c2 / 2]
    P0 = poly_sub_q(poly_mul_q(lhs0, lhs0), poly_mul_q([Fraction(1), Fraction(1)], poly_mul_q(rhs0, rhs0)))
    b0 = [
        Fraction(750329, 1000000),
        Fraction(23354463, 40000000),
        Fraction(971726369, 2400000000),
        Fraction(1685666269, 8000000000),
        Fraction(31146601, 40000000000),
    ]
    assert all(x > 0 for x in b0)
    # Reconstruct P0 from Bernstein basis sum_k b0[k] * C(4,k) * s^k * (1-s)^{4-k}
    recon0 = [Fraction(0)] * 5
    for k in range(5):
        # C(4,k) * s^k * (1-s)^{4-k}
        term = [Fraction(0)] * k + [Fraction(math.comb(4, k))]
        for _ in range(4 - k):
            term = poly_mul_q(term, [Fraction(1), Fraction(-1)])
        for i, c in enumerate(term):
            recon0[i] += b0[k] * c
    assert recon0 == P0, "2-term P0 Bernstein identity mismatch!"
    print("  2-term Lyapunov (c1=7/20, c2=-7/200, lam=1323/1000): EXACT Putinar (P1) & Bernstein (P0) certificates verified!")


# ---------------------------------------------------------------------------
# Suite 2: Universal Bezout, secp256k1 & NIST P-521 Shift-Resultant Irreducibility
# ---------------------------------------------------------------------------

def cubic_mul_mod(lin: int, const: int, u: tuple[int, int, int], v: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    a0, a1, a2 = u
    b0, b1, b2 = v
    d0 = a0 * b0
    d1 = a0 * b1 + a1 * b0
    d2 = a0 * b2 + a1 * b1 + a2 * b0
    d3 = a1 * b2 + a2 * b1
    d4 = a2 * b2
    return (
        (d0 + const * d3) % p,
        (d1 + lin * d3 + const * d4) % p,
        (d2 + lin * d4) % p,
    )


def verify_suite2_algebra_and_irreducibility() -> None:
    print("\n[Suite 2] Universal Shift/Discriminant Bezout & secp256k1 / NIST P-521 Shift-Resultant Nonvanishing...")

    # 2a. Universal Bezout identities
    rng = random.Random(34)
    for _ in range(100):
        x, c, a, b = [rng.randint(-50, 50) for _ in range(4)]
        H1 = x ** 3 + a * x + b
        H2 = (x + c) ** 3 + a * (x + c) + b
        H1p = 3 * x ** 2 + a
        Q = 3 * (2 * (c ** 2 + a) * x + c ** 3 + a * c - 3 * b)
        assert c * ((c ** 3 + 3 * a * c) ** 2 + 4 * a ** 3 + 27 * b ** 2) == (
            (4 * (c ** 2 + a) ** 2 + (x - c) * Q) * (H2 - H1) - 3 * c * Q * H1
        )
        assert 4 * a ** 3 + 27 * b ** 2 == (
            (4 * a ** 2 + x * (6 * a * x - 9 * b)) * H1p - 3 * (6 * a * x - 9 * b) * H1
        )
    print("  Universal shift & discriminant Bezout polynomial identities verified exact!")

    # 2b. secp256k1: -1323 and -7 are cubic non-residues mod SECP_P
    assert (SECP_P - 1) % 3 == 0
    assert pow((-1323) % SECP_P, (SECP_P - 1) // 3, SECP_P) != 1
    assert pow((-7) % SECP_P, (SECP_P - 1) // 3, SECP_P) != 1
    print("  secp256k1: (-1323)^((p-1)/3) != 1 & (-7)^((p-1)/3) != 1 (globally shift-smooth & 0 2-torsion)!")

    # 2c. NIST P-521: exact Frobenius 521-squaring witnesses for shift resultant & curve cubic
    p521_s0 = 0x1fc9e242970cc0c3bab22fe245289fefd83cfb331d983fbbb4af32493149b304f40a72533dc060fd72a838508f43ffb35de912baedc781780107781305564ebdab8
    assert (p521_s0 * p521_s0 + 27 * P521_B * P521_B) % P521_P == 108

    u_res = (
        0x118d3b6e4531916a9ad94aed60e99785b969becc18c538bf6245886302e10f0623e6f10694458a1913489d07c48c8e22355eda273b5401e3178a34aadc858e11078,
        0x9afcc8c40a383c02892bdb79acc00cd9dead03e4b6381bd7e11dd59dff9743fd16ec7065190ff2fd444fc221b77ec6adeb7f16792ac2d01832168f77d03c1c3855,
        0x1608495fc88976364655e2d204fd7d2c77238c801dc00a8b8c5204a92ad2b3caca426a23168304a16d370290203d27a33a3f99d158c278b446ec00226f2c7e362e5,
    )
    v = (0, 1, 0)
    for _ in range(521):
        v = cubic_mul_mod(9, p521_s0, v, v, P521_P)
    q_res = (v[0], v[1], (v[2] - 1) % P521_P)
    assert cubic_mul_mod(9, p521_s0, u_res, q_res, P521_P) == (1, 0, 0)

    p521_neg_b = P521_P - P521_B
    u_cur = (
        0x41da558fb650db4d18dc5d7412f86bd3bd6d91cf6a7cae118841242f4c982da3b78ee3aac9d445a26bcc7da1cb434b5506aeb08884db7244a32010381712268a87,
        0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92,
        0xd52bfd00dadf71d35ee334e212072c89bb604be53c3e688717380577fe155e89013641d00ade50078c5997628acabb4fb7fdae4c404e342b94baf480beea9ca7f4,
    )
    v2 = (0, 1, 0)
    for _ in range(521):
        v2 = cubic_mul_mod(3, p521_neg_b, v2, v2, P521_P)
    q_cur = (v2[0], v2[1], (v2[2] - 1) % P521_P)
    assert cubic_mul_mod(3, p521_neg_b, u_cur, q_cur, P521_P) == (1, 0, 0)
    print("  NIST P-521: 521-squaring Frobenius witnesses verified for BOTH c^3 - 9c - s0 AND x^3 - 3x + b!")


# ---------------------------------------------------------------------------
# Suite 3: Concrete Small-Prime Block-Squaring (Deg-2 & Deg-3) & Helper-AND Collapse
# ---------------------------------------------------------------------------

def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_affine_truth_table(vals: np.ndarray) -> bool:
    """Exact check that vals[0..2^k-1] in {0,1} is GF(2)-affine (all 2nd derivatives vanish)."""
    n = len(vals)
    k = n.bit_length() - 1
    assert (1 << k) == n
    c0 = int(vals[0])
    a_bits = [int(vals[1 << j]) ^ c0 for j in range(k)]
    xs = np.arange(n, dtype=np.int64)
    recon = np.full(n, c0, dtype=np.int8)
    for j in range(k):
        if a_bits[j]:
            recon ^= ((xs >> j) & 1).astype(np.int8)
    return bool(np.array_equal(vals, recon))


def is_deg_le_2_truth_table(vals: np.ndarray) -> bool:
    """Exact check that vals[0..2^m-1] in {0,1} has GF(2) degree <= 2 (all 3rd derivatives vanish)."""
    n = len(vals)
    m = n.bit_length() - 1
    assert (1 << m) == n
    for i in range(m):
        d1 = vals ^ vals[np.arange(n) ^ (1 << i)]
        if not is_affine_truth_table(d1):
            return False
    return True


def eval_mc_affine(mask: int, const: int, wires: np.ndarray) -> np.ndarray:
    out = np.full(wires.shape[0], const & 1, dtype=np.int8)
    w_idx = 0
    tmp = mask
    while tmp:
        if tmp & 1:
            out ^= wires[:, w_idx]
        tmp >>= 1
        w_idx += 1
    return out


def verify_suite3_block_squaring_and_helper_collapse() -> None:
    print("\n[Suite 3] Non-Vacuous Deg-2/3/4 Block-Squaring & Multi-Circuit Helper-AND Collapse...")

    rng = np.random.default_rng(3434)

    # 3a. Non-vacuous Degree-2 block-squaring across 5 random quadratic polynomials (p=2053, m=11, r=3)
    p2, m2, r_d2 = 2053, 11, 3
    N2 = 1 << m2
    assert N2 < p2
    f2 = np.array([legendre(x ** 3 + 7, p2) for x in range(N2)], dtype=np.float64)
    bits2 = np.array([[(x >> j) & 1 for j in range(m2)] for x in range(N2)], dtype=np.int8)
    U2_d2, V2_d2 = 1 << r_d2, 1 << (m2 - r_d2)
    f2_mat = f2.reshape(V2_d2, U2_d2)
    max_rhs_d2 = 0.0
    for trial in range(5):
        q2 = np.zeros(N2, dtype=np.int8)
        for i in range(m2):
            if rng.integers(0, 2):
                q2 ^= bits2[:, i]
            for j in range(i + 1, m2):
                if rng.integers(0, 2):
                    q2 ^= bits2[:, i] & bits2[:, j]
        E2 = abs(float(np.mean(f2 * np.where(q2, -1.0, 1.0))))
        q2_mat = q2.reshape(V2_d2, U2_d2)
        max_off = 0.0
        for u in range(U2_d2):
            for up in range(U2_d2):
                if u == up:
                    continue
                dq = q2_mat[:, u] ^ q2_mat[:, up]
                assert is_affine_truth_table(dq)
                val = abs(float(np.mean(f2_mat[:, u] * f2_mat[:, up] * np.where(dq, -1.0, 1.0))))
                if val > max_off:
                    max_off = val
        rhs = 1.0 / U2_d2 + max_off
        assert rhs < 1.0, f"Deg-2 CS bound unexpectedly vacuous: {rhs}"
        assert E2 ** 2 <= rhs + 1e-12
        max_rhs_d2 = max(max_rhs_d2, rhs)
    print(f"  Deg-2 (p={p2}, m={m2}, r={r_d2}, 5 random polys): ALL affine-collapsed & NON-VACUOUS (max CS RHS = {max_rhs_d2:.4f} < 1)!")

    # 3b. Non-vacuous Degree-3 two-level block-squaring across 3 random cubic polynomials (p=16411, m=14, r1=3, r2=4)
    p3, m3, r1, r2 = 16411, 14, 3, 4
    N3 = 1 << m3
    assert N3 < p3
    f3 = np.array([legendre(x ** 3 + 7, p3) for x in range(N3)], dtype=np.float64)
    xs3 = np.arange(N3, dtype=np.int64)
    bits3 = np.stack([(xs3 >> j) & 1 for j in range(m3)], axis=1).astype(np.int8)
    U1, U2, V2 = 1 << r1, 1 << r2, 1 << (m3 - r1 - r2)
    f3_3d = f3.reshape(V2, U2, U1)
    # Verify 4-shift disjointness across ALL off-diagonal pairs (u1 != u1p, u2 != u2p)
    for u1 in range(U1):
        for u1p in range(U1):
            if u1 == u1p:
                continue
            for u2 in range(U2):
                for u2p in range(U2):
                    if u2 == u2p:
                        continue
                    shifts = {
                        u1 + (u2 << r1),
                        u1p + (u2 << r1),
                        u1 + (u2p << r1),
                        u1p + (u2p << r1),
                    }
                    assert len(shifts) == 4 and max(shifts) < (1 << (r1 + r2)) < p3
    max_rhs_d3 = 0.0
    for trial in range(3):
        q3 = np.zeros(N3, dtype=np.int8)
        for i in range(m3):
            for j in range(i + 1, m3):
                for k in range(j + 1, m3):
                    if rng.integers(0, 2):
                        q3 ^= bits3[:, i] & bits3[:, j] & bits3[:, k]
                if rng.integers(0, 2):
                    q3 ^= bits3[:, i] & bits3[:, j]
        E3 = abs(float(np.mean(f3 * np.where(q3, -1.0, 1.0))))
        q3_3d = q3.reshape(V2, U2, U1)
        max_off1 = 0.0
        for u1 in range(U1):
            for u1p in range(u1 + 1, U1):
                F1 = f3_3d[:, :, u1] * f3_3d[:, :, u1p]  # shape (V2, U2)
                Q1 = q3_3d[:, :, u1] ^ q3_3d[:, :, u1p]  # shape (V2, U2)
                # Vectorized over all u2 < u2p pairs
                max_off2 = 0.0
                for u2 in range(U2):
                    # Broadcast u2 against all u2p > u2
                    if u2 + 1 >= U2:
                        continue
                    F2_prod = F1[:, u2 : u2 + 1] * F1[:, u2 + 1 :]  # (V2, U2 - u2 - 1)
                    Q2_diff = Q1[:, u2 : u2 + 1] ^ Q1[:, u2 + 1 :]  # (V2, U2 - u2 - 1)
                    if u1 == 0 and u1p == 1 and u2 == 0:
                        for col in range(Q2_diff.shape[1]):
                            assert is_affine_truth_table(Q2_diff[:, col])
                    vals = np.abs(np.mean(F2_prod * np.where(Q2_diff, -1.0, 1.0), axis=0))
                    mval = float(np.max(vals))
                    if mval > max_off2:
                        max_off2 = mval
                E1_sq = float(np.mean(F1 * np.where(Q1, -1.0, 1.0))) ** 2
                inner_rhs = 1.0 / U2 + max_off2
                assert E1_sq <= inner_rhs + 1e-12
                off1 = math.sqrt(inner_rhs)
                if off1 > max_off1:
                    max_off1 = off1
        rhs3 = 1.0 / U1 + max_off1
        assert rhs3 < 1.0, f"Deg-3 CS bound unexpectedly vacuous: {rhs3}"
        assert E3 ** 2 <= rhs3 + 1e-12
        max_rhs_d3 = max(max_rhs_d3, rhs3)
    print(f"  Deg-3 (p={p3}, m={m3}, r1={r1}, r2={r2}, 3 random polys): 4-shift disjoint, affine-collapsed, & NON-VACUOUS (max CS RHS = {max_rhs_d3:.4f} < 1)!")

    # 3c. General d=4 three-level iterated block-squaring sanity (p=4099, m=12, rs=[2,2,2], k=6)
    p4, m4, rs4 = 4099, 12, (2, 2, 2)
    N4 = 1 << m4
    assert N4 < p4
    f4 = np.array([legendre(x ** 3 + 7, p4) for x in range(N4)], dtype=np.float64)
    xs4 = np.arange(N4, dtype=np.int64)
    bits4 = np.stack([(xs4 >> j) & 1 for j in range(m4)], axis=1).astype(np.int8)
    q4 = np.zeros(N4, dtype=np.int8)
    for i in range(m4):
        for j in range(i + 1, m4):
            for k in range(j + 1, m4):
                for l in range(k + 1, m4):
                    if rng.integers(0, 2):
                        q4 ^= bits4[:, i] & bits4[:, j] & bits4[:, k] & bits4[:, l]
    r4_1, r4_2, r4_3 = rs4
    U4_1, U4_2, U4_3, V4 = 1 << r4_1, 1 << r4_2, 1 << r4_3, 1 << (m4 - sum(rs4))
    q4_4d = q4.reshape(V4, U4_3, U4_2, U4_1)
    # Check 8-shift disjointness and exact 3-step degree drop to affine on sampled off-diagonal triples
    for _ in range(30):
        u1, u1p = rng.choice(U4_1, size=2, replace=False)
        u2, u2p = rng.choice(U4_2, size=2, replace=False)
        u3, u3p = rng.choice(U4_3, size=2, replace=False)
        shifts8 = {
            int(a + (b << r4_1) + (c << (r4_1 + r4_2)))
            for a in (u1, u1p)
            for b in (u2, u2p)
            for c in (u3, u3p)
        }
        assert len(shifts8) == 8 and max(shifts8) < (1 << sum(rs4)) < p4
        dq3 = (
            q4_4d[:, u3, u2, u1] ^ q4_4d[:, u3, u2, u1p]
            ^ q4_4d[:, u3, u2p, u1] ^ q4_4d[:, u3, u2p, u1p]
            ^ q4_4d[:, u3p, u2, u1] ^ q4_4d[:, u3p, u2, u1p]
            ^ q4_4d[:, u3p, u2p, u1] ^ q4_4d[:, u3p, u2p, u1p]
        )
        assert is_affine_truth_table(dq3)
    print(f"  Deg-4 (p={p4}, m={m4}, rs={list(rs4)}): 8-shift disjointness & 3-step affine collapse verified!")

    # 3d. Multi-circuit Helper-AND structural collapse (h in {0, 1, 2, 3} helpers + 4..12 free terminal ANDs)
    m_h = 7
    Nh = 1 << m_h
    xs_h = np.arange(Nh, dtype=np.int64)
    X_h = np.stack([(xs_h >> j) & 1 for j in range(m_h)], axis=1).astype(np.int8)
    configs = [(0, 4), (0, 8), (1, 6), (1, 10), (2, 6), (2, 12), (3, 6), (3, 12)]
    for h_target, t_term in configs:
        # Build straight-line MCProgram: first h_target helper gates (each forced to be read by a later gate),
        # followed by t_term terminal gates reading primary inputs + helper wires (never read by any later gate).
        gates: list[tuple[tuple[int, int], tuple[int, int]]] = []
        for g in range(h_target):
            l_mask = int(rng.integers(1, 1 << (m_h + g)))
            r_mask = int(rng.integers(1, 1 << (m_h + g)))
            l_c, r_c = int(rng.integers(0, 2)), int(rng.integers(0, 2))
            gates.append(((l_mask, l_c), (r_mask, r_c)))
        for t in range(t_term):
            l_mask = int(rng.integers(0, 1 << (m_h + h_target)))
            r_mask = int(rng.integers(0, 1 << (m_h + h_target)))
            # Ensure every helper wire is actually read by at least one terminal gate
            if h_target > 0:
                l_mask |= 1 << (m_h + (t % h_target))
            l_c, r_c = int(rng.integers(0, 2)), int(rng.integers(0, 2))
            gates.append(((l_mask, l_c), (r_mask, r_c)))
        g_tot = len(gates)
        # Compute mcCircuitHelperCount exactly matching BlockSquaring.mcWireReadByGate
        wire_read = [False] * (m_h + g_tot)
        for k_idx, ((lm, _), (rm, _)) in enumerate(gates):
            for w in range(m_h + k_idx):
                if ((lm >> w) & 1) or ((rm >> w) & 1):
                    wire_read[w] = True
        helper_flags = [wire_read[m_h + j] for j in range(g_tot)]
        h_count = sum(helper_flags)
        assert h_count == h_target, f"Expected {h_target} helpers, got {h_count}"

        # Evaluate full circuit wires
        wires = np.zeros((Nh, m_h + g_tot), dtype=np.int8)
        wires[:, :m_h] = X_h
        for k_idx, ((lm, lc), (rm, rc)) in enumerate(gates):
            L = eval_mc_affine(lm, lc, wires[:, : m_h + k_idx])
            R = eval_mc_affine(rm, rc, wires[:, : m_h + k_idx])
            wires[:, m_h + k_idx] = L & R
        out_mask = int(rng.integers(1, 1 << (m_h + g_tot)))
        out_const = int(rng.integers(0, 2))
        out_vals = eval_mc_affine(out_mask, out_const, wires)

        # Run exact BlockSquaring.Proofs.mcProgram_helper_collapse algorithm!
        eqs: list[tuple[int, int]] = []  # (a_mask on m_h bits, b_const)
        V_mask = np.ones(Nh, dtype=bool)
        # Affine representations (a_mask, b_const) for primary & helper wires; deg-2 truth tables for all wires
        aff_rep: list[tuple[int, int] | None] = [(1 << i, 0) for i in range(m_h)]
        deg2_rep: list[np.ndarray] = [X_h[:, i].copy() for i in range(m_h)]
        for k_idx, ((lm, lc), (rm, rc)) in enumerate(gates):
            # Combine affine representations of inputs read by left & right
            aL, bL = 0, lc
            aR, bR = 0, rc
            for w in range(m_h + k_idx):
                if (lm >> w) & 1:
                    rep = aff_rep[w]
                    assert rep is not None
                    aL ^= rep[0]
                    bL ^= rep[1]
                if (rm >> w) & 1:
                    rep = aff_rep[w]
                    assert rep is not None
                    aR ^= rep[0]
                    bR ^= rep[1]
            fL = eval_mc_affine(aL, bL, X_h)
            fR = eval_mc_affine(aR, bR, X_h)
            if helper_flags[k_idx]:
                vals_on_V = np.unique(fL[V_mask])
                if len(vals_on_V) > 1:
                    eqs.append((aL, bL))
                    V_mask &= (fL == 0)
                    aff_rep.append((0, 0))
                    deg2_rep.append(np.zeros(Nh, dtype=np.int8))
                else:
                    c_val = int(vals_on_V[0])
                    if c_val == 0:
                        aff_rep.append((0, 0))
                        deg2_rep.append(np.zeros(Nh, dtype=np.int8))
                    else:
                        aff_rep.append((aR, bR))
                        deg2_rep.append(fR)
            else:
                aff_rep.append(None)
                deg2_rep.append(fL & fR)

        assert len(eqs) <= h_count
        assert int(np.sum(V_mask)) * (1 << len(eqs)) == Nh
        # Reconstruct collapsed degree-<=2 output polynomial q on ALL of {0,1}^m_h
        q_out = np.full(Nh, out_const, dtype=np.int8)
        for w in range(m_h + g_tot):
            if (out_mask >> w) & 1:
                q_out ^= deg2_rep[w]
        assert np.array_equal(out_vals[V_mask], q_out[V_mask])
        assert is_deg_le_2_truth_table(q_out)
        # Verify exact Fourier indicator expansion 2^|eqs| * 1_V(x) = sum_c (-1)^{L_c(x)}
        ind_recon = np.zeros(Nh, dtype=np.int64)
        for c_bits in range(1 << len(eqs)):
            acc = np.zeros(Nh, dtype=np.int8)
            for idx_e, (ae, be) in enumerate(eqs):
                if (c_bits >> idx_e) & 1:
                    acc ^= eval_mc_affine(ae, be, X_h)
            ind_recon += np.where(acc, -1, 1)
        assert np.array_equal(ind_recon, np.where(V_mask, 1 << len(eqs), 0))
    print(f"  Helper-AND collapse: verified across {len(configs)} arbitrary circuits (h in 0..3, 4..12 free terminal ANDs, exact codim & Fourier indicator)!")


# ---------------------------------------------------------------------------
# Suite 4: Exact Flagship Numerical Floors (Matching BlockSquaring/CircuitFloors.lean Constants!)
# ---------------------------------------------------------------------------

def verify_suite4_exact_lean_arithmetic() -> None:
    print("\n[Suite 4] Exact Rational Inequalities & Certified Flagship Floors (secp256k1 & NIST P-521)...")

    # Core small-power inequalities used in BlockSquaring/CircuitFloors.lean (NO giant 256/521-bit expansions!)
    b1 = Fraction(53, 80)
    b2 = Fraction(1323, 2000)
    assert b1 ** 32 <= Fraction(1, 1 << 19)
    assert b2 ** 52 <= Fraction(1, 1 << 31)
    assert 2 * (1000 ** 2) < 1415 ** 2  # sqrt(p521_p) < (1415/1000) * 2^260

    # Helper to compute exact rational upper bound on (lam/2)^k using (lam/2)^e <= 2^{-b}
    def pow_ub(base: Fraction, e: int, b: int, k: int) -> Fraction:
        q, rem = divmod(k, e)
        return Fraction(1, 1 << (b * q)) * (base ** rem)

    # Exact flagship configurations to prove in BlockSquaring/CircuitFloors.lean:
    # 1-term (lam=53/40, Cw=9/7, e=32, b=19)
    # 2-term (lam=1323/1000, Cw=263/200, e=52, b=31)
    # Note: for secp256k1: m_cap = 255 (2^255 < p), sqrt(p) < 2^128
    #       for P-521:     m_cap = 520 (2^520 < p), sqrt(p) < (1415/1000) * 2^260
    deg2_specs = [
        # (name, base, Cw, e, b, m, m_cap, sqrt_c, sqrt_pow2, r, target_maj, target_h)
        ("secp256k1 m=255 [1-term]", b1, Fraction(9, 7), 32, 19, 255, 255, Fraction(1), 128, 13, 62, 6),
        ("secp256k1 m=255 [2-term]", b2, Fraction(263, 200), 52, 31, 255, 255, Fraction(1), 128, 14, 69, 7),
        ("secp256k1 m=256 [2-term]", b2, Fraction(263, 200), 52, 31, 256, 255, Fraction(1), 128, 14, 79, 7),
        ("NIST P-521 m=520 [1-term]", b1, Fraction(9, 7), 32, 19, 520, 520, Fraction(1415, 1000), 260, 29, 13643, 14),
        ("NIST P-521 m=520 [2-term]", b2, Fraction(263, 200), 52, 31, 520, 520, Fraction(1415, 1000), 260, 30, 17330, 15),
        ("NIST P-521 m=521 [2-term]", b2, Fraction(263, 200), 52, 31, 521, 520, Fraction(1415, 1000), 260, 30, 19929, 15),
    ]
    print("  --- Degree-2 & Helper-AND Floors ---")
    for name, base, Cw, e, b, m, m_cap, sc, sp2, r, tmaj, th in deg2_specs:
        k = m - r
        K = Fraction((1 << (m_cap - k + 1)) + 1, (1 << (m_cap - k + 1)) - 1)
        off = 6 * K * Cw * sc * (1 << sp2) * pow_ub(base, e, b, k)
        tot_sq = Fraction(1, 1 << r) + off
        # Strict check: |E| < 1 / (tmaj - 1) and |E| < 1 / 2^{th - 1}
        # Also account for strict tail on full width m=256 (<= 2^{-222}) and m=521 (<= 2^{-520})
        tail = Fraction(0)
        if m == 256:
            tail = Fraction(1, 1 << 222)
        elif m == 521:
            tail = Fraction(1, 1 << 520)
        # Check (sqrt(tot_sq) + tail) < 1 / (tmaj - 1) <=> tot_sq < (1/(tmaj-1) - tail)^2
        lim_maj = Fraction(1, tmaj - 1) - tail
        lim_h = Fraction(1, 1 << (th - 1)) - tail
        assert lim_maj > 0 and tot_sq < lim_maj * lim_maj, f"Failed MAJ bound for {name}"
        assert lim_h > 0 and tot_sq < lim_h * lim_h, f"Failed helper-AND bound for {name}"
        print(f"  {name:26s} (r={r:2d}): |E| <= 2^-{(-0.5*math.log2(float(tot_sq))):.4f} < 1/{tmaj-1} => MAJ>= {tmaj:5d}, h>= {th:2d}")

    deg3_specs = [
        # (name, base, Cw, e, b, m, m_cap, sqrt_c, sqrt_pow2, r1, r2, target_maj)
        ("secp256k1 m=255 [1-term]", b1, Fraction(9, 7), 32, 19, 255, 255, Fraction(1), 128, 7, 10, 5),
        ("secp256k1 m=255 [2-term]", b2, Fraction(263, 200), 52, 31, 255, 255, Fraction(1), 128, 7, 10, 5),
        ("secp256k1 m=256 [2-term]", b2, Fraction(263, 200), 52, 31, 256, 255, Fraction(1), 128, 7, 11, 5),
        ("NIST P-521 m=520 [1-term]", b1, Fraction(9, 7), 32, 19, 520, 520, Fraction(1415, 1000), 260, 14, 23, 41),
        ("NIST P-521 m=520 [2-term]", b2, Fraction(263, 200), 52, 31, 520, 520, Fraction(1415, 1000), 260, 14, 24, 45),
        ("NIST P-521 m=521 [2-term]", b2, Fraction(263, 200), 52, 31, 521, 520, Fraction(1415, 1000), 260, 14, 24, 48),
    ]
    print("  --- Degree-3 Floors ---")
    for name, base, Cw, e, b, m, m_cap, sc, sp2, r1, r2, tmaj in deg3_specs:
        k = m - r1 - r2
        K = Fraction((1 << (m_cap - k + 1)) + 1, (1 << (m_cap - k + 1)) - 1)
        off = 12 * K * Cw * sc * (1 << sp2) * pow_ub(base, e, b, k)
        inner = Fraction(1, 1 << r2) + off
        tail = Fraction(1, 1 << 222) if m == 256 else (Fraction(1, 1 << 520) if m == 521 else Fraction(0))
        # Check: (2^{-r1} + sqrt(inner)) < (1/(tmaj-1) - tail)^2
        # <=> inner < ((1/(tmaj-1) - tail)^2 - 2^{-r1})^2
        lim = Fraction(1, tmaj - 1) - tail
        diff = lim * lim - Fraction(1, 1 << r1)
        assert diff > 0 and inner < diff * diff, f"Failed deg-3 MAJ bound for {name}"
        tot_sq = float(Fraction(1, 1 << r1)) + math.sqrt(float(inner))
        print(f"  {name:26s} (r1={r1:2d},r2={r2:2d}): |E| <= 2^-{(-0.5*math.log2(tot_sq)):.4f} < 1/{tmaj-1} => MAJ>= {tmaj:2d}")


def verify_suite5_package_hygiene_and_cross_check() -> None:
    print("\n[Suite 5] Standalone Package Hygiene, Comparator/Audit/YAML Sync, & Exact Small-Exponent Cross-Check...")
    import json
    import pathlib
    import re
    import yaml

    pkg_root = pathlib.Path(__file__).resolve().parent
    new_modules = [
        pkg_root / "BlockSquaring.lean",
        pkg_root / "BlockSquaring" / "Defs.lean",
        pkg_root / "BlockSquaring" / "KernelAndLyapunov.lean",
        pkg_root / "BlockSquaring" / "ShiftSmoothness.lean",
        pkg_root / "BlockSquaring" / "BlockSquaringEngine.lean",
        pkg_root / "BlockSquaring" / "CircuitFloors.lean",
        pkg_root / "Solution.lean",
    ]
    embedded_modules = [
        pkg_root / "BlockSquaring" / "CurvePrimes.lean",
        pkg_root / "BlockSquaring" / "WeilCharSumEngine.lean",
    ]
    all_lean = new_modules + embedded_modules + [
        pkg_root / "Challenge.lean",
        pkg_root / "Audit.lean",
    ]

    forbidden_re = re.compile(
        r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth",
        flags=re.IGNORECASE,
    )
    rho_re = re.compile(r"RhoFloor", flags=re.IGNORECASE)

    # 5a. New Track 34 modules & Solution.lean: 0 forbidden tokens, < 4,500 lines, 0 explicit MeasureTheory imports
    total_new_lines = 0
    for p in new_modules:
        src = p.read_text(encoding="utf-8")
        nlines = len(src.splitlines())
        total_new_lines += nlines
        assert nlines < 4500, f"{p.name} exceeds 4,500 lines: {nlines}"
        forb = forbidden_re.findall(src)
        assert not forb, f"Forbidden tokens found in {p}: {forb}"
        direct_imports = [
            m.group(1)
            for line in src.splitlines()
            if (m := re.match(r"^(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)", line.strip()))
        ]
        assert not any("MeasureTheory" in imp for imp in direct_imports), f"Explicit MeasureTheory import in {p}"

    # 5b. ALL Lean files in package: < 6,000 lines, 0 RhoFloor refs, 0 maxHeartbeats, 0 native_decide/admit/unsafe
    for p in all_lean:
        src = p.read_text(encoding="utf-8")
        nlines = len(src.splitlines())
        assert nlines < 6000, f"{p.name} exceeds 6,000 lines: {nlines}"
        assert not rho_re.findall(src), f"RhoFloor reference found in {p}"
        assert not re.findall(r"maxHeartbeats|native_decide|admit|unsafe|implemented_by|extern", src, flags=re.IGNORECASE), (
            f"Disallowed token found in {p}"
        )

    # 5c. Zero local file:// URIs anywhere in package docs/metadata/code
    local_uri = "file:" + "//"
    for ext in ("*.md", "*.yaml", "*.json", "*.toml", "*.lean"):
        for fp in list(pkg_root.glob(ext)) + list((pkg_root / "BlockSquaring").glob(ext)):
            assert local_uri not in fp.read_text(encoding="utf-8"), f"Local URI link found in {fp}"

    # 5d. Exact 1-to-1 sync across comparator.json, Audit.lean, and formalization.yaml
    comp = json.loads((pkg_root / "comparator.json").read_text(encoding="utf-8"))
    assert comp["challenge_module"] == "Challenge"
    assert comp["solution_module"] == "Solution"
    assert comp["enable_nanoda"] is True
    assert set(comp["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}

    audit_src = (pkg_root / "Audit.lean").read_text(encoding="utf-8")
    thm_block = re.search(r"let theoremNames : List Name := \[(.*?)\]", audit_src, flags=re.DOTALL)
    def_block = re.search(r"let definitionNames : List Name := \[(.*?)\]", audit_src, flags=re.DOTALL)
    assert thm_block and def_block
    audit_thms = re.findall(r"`([A-Za-z0-9_.]+)", thm_block.group(1))
    audit_defs = re.findall(r"`([A-Za-z0-9_.]+)", def_block.group(1))
    assert audit_thms == comp["theorem_names"], "Audit.lean theoremNames != comparator.json theorem_names"
    assert audit_defs == comp["definition_names"], "Audit.lean definitionNames != comparator.json definition_names"

    fmeta = yaml.safe_load((pkg_root / "formalization.yaml").read_text(encoding="utf-8"))
    assert fmeta["version"] == "v0.4"
    yaml_main = [entry["declaration"] for entry in fmeta["status"]["main_results"]]
    yaml_align = [entry["lean"] for entry in fmeta["alignment"]["statements"]]
    assert yaml_main == comp["theorem_names"], "formalization.yaml main_results != comparator.json theorem_names"
    assert yaml_align == comp["theorem_names"], "formalization.yaml alignment != comparator.json theorem_names"

    # 5e. Verify exact 10th-power rational certificates used in BlockSquaring/CircuitFloors.lean
    b1 = Fraction(53, 80)
    b2 = Fraction(1323, 2000)
    p1_10 = Fraction(1628889, 100000000)
    p2_10 = Fraction(1604348, 100000000)
    assert b1 ** 10 <= p1_10
    assert b2 ** 10 <= p2_10
    assert (1 << 256) - SECP_P <= (1 << 33)
    assert (1 << 521) - P521_P == 1

    def ub1(k: int) -> Fraction:
        q, rem = divmod(k, 32)
        q10, r10 = divmod(rem, 10)
        return Fraction(1, 1 << (19 * q)) * (p1_10 ** q10) * (b1 ** r10)

    def ub2(k: int) -> Fraction:
        q, rem = divmod(k, 52)
        q10, r10 = divmod(rem, 10)
        return Fraction(1, 1 << (31 * q)) * (p2_10 ** q10) * (b2 ** r10)

    t40 = Fraction(1, 1 << 40)
    for r, k, s, cw, ubf, sc, sp2, N, tail in [
        (13, 242, 14, Fraction(9, 7), ub1, Fraction(1), 128, 61, Fraction(0)),
        (14, 241, 15, Fraction(263, 200), ub2, Fraction(1), 128, 68, Fraction(0)),
        (14, 242, 14, Fraction(263, 200), ub2, Fraction(1), 128, 78, t40),
        (29, 491, 30, Fraction(9, 7), ub1, Fraction(1415, 1000), 260, 13642, Fraction(0)),
        (30, 490, 31, Fraction(263, 200), ub2, Fraction(1415, 1000), 260, 17329, Fraction(0)),
        (30, 491, 30, Fraction(263, 200), ub2, Fraction(1415, 1000), 260, 19928, t40),
    ]:
        K = Fraction((1 << s) + 1, (1 << s) - 1)
        tot = Fraction(1, 1 << r) + 6 * K * cw * sc * (1 << sp2) * ubf(k)
        lim = Fraction(1, N) - tail
        assert tot < lim * lim

    for r1, r2, k, s, cw, ubf, sc, sp2, N, tail in [
        (7, 10, 238, 18, Fraction(263, 200), ub2, Fraction(1), 128, 4, Fraction(0)),
        (7, 11, 238, 18, Fraction(263, 200), ub2, Fraction(1), 128, 4, t40),
        (14, 23, 483, 38, Fraction(9, 7), ub1, Fraction(1415, 1000), 260, 40, Fraction(0)),
        (14, 24, 482, 39, Fraction(263, 200), ub2, Fraction(1415, 1000), 260, 44, Fraction(0)),
        (14, 24, 483, 38, Fraction(263, 200), ub2, Fraction(1415, 1000), 260, 47, t40),
    ]:
        K = Fraction((1 << s) + 1, (1 << s) - 1)
        inner = Fraction(1, 1 << r2) + 12 * K * cw * sc * (1 << sp2) * ubf(k)
        lim = Fraction(1, N) - tail
        diff = lim * lim - Fraction(1, 1 << r1)
        assert diff > 0 and inner < diff * diff

    print(
        f"  Package hygiene OK ({len(new_modules)} new modules, {total_new_lines} lines): "
        f"0 forbidden tokens, 0 RhoFloor refs, 0 local URIs, "
        f"{len(audit_defs)} defs & {len(audit_thms)} theorems synced 1-to-1 across comparator.json/Audit.lean/formalization.yaml, "
        f"all 11 Lean certificates cross-checked!"
    )


def main() -> None:
    print("=" * 78)
    print("TRACK 34 INDEPENDENT VERIFICATION SUITE (bitcoin-block-squaring-deg2-deg3)")
    print("=" * 78)
    verify_suite1_kernel_and_lyapunov()
    verify_suite2_algebra_and_irreducibility()
    verify_suite3_block_squaring_and_helper_collapse()
    verify_suite4_exact_lean_arithmetic()
    verify_suite5_package_hygiene_and_cross_check()
    print("\nALL TRACK 34 VERIFICATION SUITES PASSED (EXIT 0, ZERO WARNINGS)!")


if __name__ == "__main__":
    main()
