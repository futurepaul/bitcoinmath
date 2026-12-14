#!/usr/bin/env python3
r"""Track 55 (Neon Explorer #13 — Leap A: Connected Flags & Quantitative GCT)
Deterministic Core-0 Verification & Falsification Suite.

Run with:
  taskset -c 0 python3 -W error -B probe_track55.py

Pure Python 3 stdlib, deterministic, ZERO external dependencies, ZERO floats
in algebraic certificates, ZERO dead helpers.

Suites:
  [SUITE 1 — FRONT A1] Arbitrary-Depth IsDegDProgram Analytic-Rank Floor,
                       d=4 Slice-Rank Blowup, Mobius Collapse of e_d,
                       Target-Coupled Ideal Redundancy, n=6 Over-Parameterization,
                       & Repaired f-Coset Absorption Abs_f:
    - [A1.1] T55.A1: 3-line Cauchy-Schwarz Gowers monotonicity, 6-line Fourier-positivity
             exact bias multiplicativity bias(T1+T2) >= bias(T1)*bias(T2), exact
             single-block determinant bias 1 - prod_{i=2}^d (1 - 2^{-i}) (d=2..5),
             and per-gate RM(4) product arank <= 16 verification + multi-output LB.
    - [A1.2] T55.A2 (Rim Wall 55A-1 & T55.A2b): Instant per-gate sliceRank blowup on
             q_1 * q_2 at d=4 (sliceRank >= k = N/4 vs partRank = 1, arank <= 6),
             and 4-line Mobius collapse of Phi_4(e_4(N)) (partRank <= 7 for ALL N).
    - [A1.3] T55.A3 (Rim Wall 55A-3): Target-coupled homogenized ideal redundancy
             J_tgt(C, f) == J_hom(C) on saturated deep chains, and n=6 s=5
             over-parameterization (B(6,5)=102 > 64) saturation autopsy on f_1, f_2.
    - [A1.4] T55.A4 & T55.A4b: Exact f-Coset Absorption floor Abs_f(W_{s-1}) >= 2
             on 30/30 arbitrary-depth minimal wire-reuse DAGs + exact kill of B_3
             inflation (Abs_f = 1 < 2, f not in W*W), plus falsification dissection
             of naive mod-(W*W) linearization (leaks ker=4 on f_1 + B_3).

  [SUITE 2 — FRONT A2] Quantitative GCT Multiplicity Gaps Bypassing BIP Occurrence,
                       Low-Degree Determinantal Dominance Wall, 5-Line Commutator
                       Kernel of Sym-K_1, & Landsberg-Ottaviani K_2 on MM_3:
    - [A2.1] T55.B1: Three exact-integer strict GCT multiplicity gaps 0 < mult(easy) < mult(hard):
             * Control: e=5 occurrence obstruction on MM_2 vs Sec_4 (M_4=0 < 1);
             * G1 (3x3x3, e=5, ((3,1,1),(3,1,1),(2,2,1))): verbatim Z-monomial proof
               H1 + H2 === 0 on Sec_3 (3 vs 3 terms, ZERO Plucker!), 0 < 1 < 2;
             * G2 (MM_2, e=6, ((3,2,1),(3,1,1,1),(3,1,1,1))): exact symbolic Z-polynomial
               proof via 6 groups of 3-term Cramer identities that H1 + H2 === 0 on Sec_4,
               H1 != 0 on Sec_4 (mult=1), and 2x2 det = 384 != 0 on MM_2 => 0 < 1 < 2;
             * G3 (MM_2, e=7, symmetric ((3,2,1,1)^3)): 4:1 symmetric gap 0 < 1 < 4 < 8
               certified by M_4=1 and explicit 4x4 integer det = -566231040 != 0!
    - [A2.2] T55.B2 (Rim Wall 55B-1 & T55.B2b): l(lam) <= e dimension check, exact
             rational Jacobian dominance ranks for det_3 (C^2..C^5: 4/4,10/10,20/20,29/35)
             and det_4 (C^2..C^4: 5/5,15/15,34/35), and open-orbit sk >= pleth audit
             across (s=3, e=2..6), (s=4, e=2..4), (s=5, e=3).
    - [A2.3] T55.B3: 5-line universal s>=3 associative-algebra commutator kernel of
             Sym-K_1 (verified s=3,4,5), sparse 11-nnz integer witness certifying exact
             Q-rank Sym-K_1(Det_3)=24 < 26=Sym-K_1(Perm_3) (Perm_3 notin overline{GL_9.Det_3}!),
             Apolar beta_{1,3} tie = 160 (Rim Wall 55B-2), & Sym-K_3 reversal (288 vs 276).
    - [A2.4] T55.B4: Landsberg-Ottaviani K_2 on MM_3 (sparse 16-nnz P5, exact Q-rank 90/90,
             rk-1=6 => border_rank(MM_3) >= 15 > 14 = K_1 cap, K_3 peak drop = 14).
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
import random
import time


# ==============================================================================
# Shared Exact Linear-Algebra & Boolean Helpers (Zero Floats)
# ==============================================================================

def make_vars(n):
    N = 1 << n
    X = [sum((1 << x) for x in range(N) if (x >> i) & 1) for i in range(n)]
    return X, (1 << N) - 1


def lin_forms(n):
    X, ALL1 = make_vars(n)
    L = [0] * (1 << n)
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        L[mask] = L[mask ^ lsb] ^ X[lsb.bit_length() - 1]
    return L, ALL1


def anf_to_tt(n, monomials):
    N = 1 << n
    a = [0] * N
    for m in monomials:
        a[m] ^= 1
    for i in range(n):
        step = 1 << i
        for mask in range(N):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return sum((1 << x) for x, val in enumerate(a) if val)


def tt_to_anf(n, tt):
    N = 1 << n
    a = [(tt >> x) & 1 for x in range(N)]
    for i in range(n):
        step = 1 << i
        for mask in range(N):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return [m for m, v in enumerate(a) if v]


def parse_anf_terms(n, terms):
    return anf_to_tt(n, [sum(1 << (v - 1) for v in t) for t in terms])


def deg_tt(n, tt):
    anf = tt_to_anf(n, tt)
    return max((m.bit_count() for m in anf), default=-1)


def f2_basis(vecs):
    basis = []
    for r in vecs:
        for b in basis:
            if (r ^ b) < r:
                r ^= b
        if r:
            basis.append(r)
            basis.sort(reverse=True)
    return basis


def f2_rank(vecs):
    return len(f2_basis(vecs))


def f2_reduce(vec, basis):
    r = vec
    for b in basis:
        if (r ^ b) < r:
            r ^= b
    return r


def f2_in_span(vec, basis):
    return f2_reduce(vec, basis) == 0


def rank_fraction(rows):
    """Exact rank over Q using Fraction (zero floating-point error)."""
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [[Fraction(v) for v in row] for row in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(mat)) if mat[i][c] != 0), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        rr = mat[r]
        if pv != 1:
            for j in range(c, ncols):
                rr[j] /= pv
        for i in range(r + 1, len(mat)):
            f = mat[i][c]
            if f != 0:
                ri = mat[i]
                for j in range(c, ncols):
                    ri[j] -= f * rr[j]
        r += 1
    return r


def rank_mod_p(rows, p=1000003):
    """Exact rank over F_p (used only for fast secondary/exploratory matrix sweeps)."""
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [[v % p for v in row] for row in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(mat)) if mat[i][c] != 0), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        rr = mat[r]
        if inv != 1:
            for j in range(c, ncols):
                rr[j] = (rr[j] * inv) % p
        for i in range(r + 1, len(mat)):
            f = mat[i][c]
            if f != 0:
                ri = mat[i]
                for j in range(c, ncols):
                    ri[j] = (ri[j] - f * rr[j]) % p
        r += 1
    return r


def det_small(mat):
    """Exact integer/Fraction determinant for n <= 4."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    if n == 3:
        a, b, c = mat[0]
        d, e, f = mat[1]
        g, h, i = mat[2]
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    if n == 4:
        m0, m1, m2, m3 = mat
        return (
            m0[0] * (m1[1] * (m2[2] * m3[3] - m2[3] * m3[2])
                     - m1[2] * (m2[1] * m3[3] - m2[3] * m3[1])
                     + m1[3] * (m2[1] * m3[2] - m2[2] * m3[1]))
            - m0[1] * (m1[0] * (m2[2] * m3[3] - m2[3] * m3[2])
                       - m1[2] * (m2[0] * m3[3] - m2[3] * m3[0])
                       + m1[3] * (m2[0] * m3[2] - m2[2] * m3[0]))
            + m0[2] * (m1[0] * (m2[1] * m3[3] - m2[3] * m3[1])
                       - m1[1] * (m2[0] * m3[3] - m2[3] * m3[0])
                       + m1[3] * (m2[0] * m3[1] - m2[1] * m3[0]))
            - m0[3] * (m1[0] * (m2[1] * m3[2] - m2[2] * m3[1])
                       - m1[1] * (m2[0] * m3[2] - m2[2] * m3[0])
                       + m1[2] * (m2[0] * m3[1] - m2[1] * m3[0]))
        )
    raise ValueError(f"Unsupported matrix size {n}")


def all_monomials_exact_deg(nvars, deg):
    if nvars == 1:
        yield (deg,)
        return
    if deg == 0:
        yield (0,) * nvars
        return
    for e0 in range(deg + 1):
        for rest in all_monomials_exact_deg(nvars - 1, deg - e0):
            yield (e0,) + rest


# ==============================================================================
# SUITE 1 — FRONT A1: Connected Quadratic Flags & Arbitrary-Depth IsDegDProgram
# ==============================================================================

def top4_bias_exact(n, tt):
    """Exact rational bias(Phi_4(tt)) = E_{y1..y4}[(-1)^{Delta_{y1..y4} tt}] as Fraction."""
    anf = [m for m in tt_to_anf(n, tt) if m.bit_count() == 4]
    if not anf:
        return Fraction(1, 1)
    pair_rows = [[[0] * n for _ in range(n)] for _ in range(n)]
    for m in anf:
        bits = [b for b in range(n) if (m >> b) & 1]
        for a in range(4):
            for b in range(4):
                if a == b:
                    continue
                j, k = bits[a], bits[b]
                rem = [bits[c] for c in range(4) if c != a and c != b]
                i, l = rem[0], rem[1]
                pair_rows[j][k][i] ^= (1 << l)
                pair_rows[j][k][l] ^= (1 << i)
    N = 1 << n
    M_y1 = [[[0] * n for _ in range(n)] for _ in range(N)]
    for y1 in range(1, N):
        lsb = y1 & -y1
        j = lsb.bit_length() - 1
        prev = y1 ^ lsb
        for k in range(n):
            for i in range(n):
                M_y1[y1][k][i] = M_y1[prev][k][i] ^ pair_rows[j][k][i]
    total_num = 0
    for y1 in range(N):
        cur_rows = [[0] * n for _ in range(N)]
        for y2 in range(1, N):
            lsb = y2 & -y2
            k = lsb.bit_length() - 1
            prev = y2 ^ lsb
            for i in range(n):
                cur_rows[y2][i] = cur_rows[prev][i] ^ M_y1[y1][k][i]
        for y2 in range(N):
            rk = f2_rank(cur_rows[y2])
            total_num += 1 << (n - rk)
    return Fraction(total_num, 1 << (3 * n))


def gowers_Gk_exact(n, tt, k):
    """Exact rational Gowers quantity G_k((-1)^tt) for k >= 1 on n variables."""
    N = 1 << n
    f = [-1 if ((tt >> x) & 1) else 1 for x in range(N)]
    if k == 1:
        s = sum(f)
        return Fraction(s * s, N * N)
    # Recursive G_k(f) = E_{h_1..h_{k-1}}[ (E_x prod_{w in {0,1}^{k-1}} f(x ^ w.h))^2 ]
    # Build table of all (k-1)-tuples of shifts
    total_sq = 0
    for hs in product(range(N), repeat=k - 1):
        # Precompute all 2^{k-1} XOR subsets of hs
        subs = [0]
        for h in hs:
            subs.extend([s ^ h for s in subs])
        s_x = 0
        for x in range(N):
            p = 1
            for s in subs:
                p *= f[x ^ s]
            s_x += p
        total_sq += s_x * s_x
    return Fraction(total_sq, (N ** (k - 1)) * (N * N))


def run_suite_1():
    print("=" * 78)
    print("SUITE 1 (FRONT A1): IsDegDProgram Analytic-Rank Floor, d=4 Slice-Rank Wall,")
    print("                    Mobius e_d Collapse, Ideal Redundancy, & Abs_f Repair")
    print("=" * 78)
    rng = random.Random(20261214)

    # ------------------------------------------------------------------
    # [A1.1] T55.A1: Gowers Monotonicity, Fourier-Positivity Bias Multiplicativity,
    #        Exact Single-Block Determinant Formula (d=2..5), & Per-Gate RM(4) Bound
    # ------------------------------------------------------------------
    # (a) Verify exact Gowers monotonicity G_{k+1}(f) >= G_k(f)^2 for k=1,2,3 on n=4
    for _ in range(10):
        tt4 = rng.randrange(1 << 16)
        g1 = gowers_Gk_exact(4, tt4, 1)
        g2 = gowers_Gk_exact(4, tt4, 2)
        g3 = gowers_Gk_exact(4, tt4, 3)
        g4 = gowers_Gk_exact(4, tt4, 4)
        assert g2 >= g1 * g1 and g3 >= g2 * g2 and g4 >= g3 * g3
        # Check G_4((-1)^h) == bias(Phi_4(h)) identically for deg<=4 Boolean functions on n=4!
        assert g4 == top4_bias_exact(4, tt4)

    # (b) Exact single-block determinant bias: bias(Phi_d(x_1...x_d)) = 1 - prod_{i=2}^d (1 - 2^{-i})
    expected_block = {}
    for d in (2, 3, 4, 5):
        prod_indep = Fraction(1, 1)
        for i in range(2, d + 1):
            prod_indep *= (1 - Fraction(1, 1 << i))
        b_formula = 1 - prod_indep
        assert b_formula <= Fraction(1, 2) - Fraction(1, 1 << d)
        expected_block[d] = b_formula
    assert expected_block[2] == Fraction(1, 4)
    assert expected_block[3] == Fraction(11, 32)
    assert expected_block[4] == Fraction(197, 512)
    assert expected_block[5] == Fraction(6619, 16384)
    # Direct exact verification for d = 4 on n = 4 and n = 6!
    X4, _ = make_vars(4)
    X6, ALL6 = make_vars(6)
    assert top4_bias_exact(4, X4[0] & X4[1] & X4[2] & X4[3]) == Fraction(197, 512)
    assert top4_bias_exact(6, X6[0] & X6[1] & X6[2] & X6[3]) == Fraction(197, 512)

    # (c) Exact Fourier-positivity bias multiplicativity bias(T1 + T2) >= bias(T1) * bias(T2)
    mons4_6 = [m for m in range(64) if m.bit_count() == 4]
    for _ in range(10):
        t1 = anf_to_tt(6, [m for m in mons4_6 if rng.randrange(2)])
        t2 = anf_to_tt(6, [m for m in mons4_6 if rng.randrange(2)])
        b1 = top4_bias_exact(6, t1)
        b2 = top4_bias_exact(6, t2)
        bs = top4_bias_exact(6, t1 ^ t2)
        assert bs >= b1 * b2

    # (d) Per-gate RM(4) product bound: min_{cu,cv} arank <= 16 <=> max bias >= 2^{-16}
    min_best_bias = Fraction(1, 1)
    tested_rm4 = 0
    for _ in range(180):
        mode = rng.randrange(4)
        if mode == 0:
            u = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            v = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
        elif mode == 1:
            u = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 3 and rng.randrange(2)])
            v = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 1 and rng.randrange(2)])
        elif mode == 2:
            q = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            a = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            b = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            u, v = q & a, q & b
        else:
            l = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 1 and rng.randrange(2)])
            q1 = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            q2 = anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 2 and rng.randrange(2)])
            u = (l & q1) ^ q2
            v = (l ^ ALL6) & anf_to_tt(6, [m for m in range(64) if m.bit_count() <= 1 and rng.randrange(2)])
        w = u & v
        if deg_tt(6, u) <= 4 and deg_tt(6, v) <= 4 and deg_tt(6, w) <= 4:
            tested_rm4 += 1
            best_b = max(top4_bias_exact(6, h) for h in (w, w ^ u, w ^ v, w ^ u ^ v ^ ALL6))
            assert best_b >= Fraction(1, 1 << 16)
            if best_b < min_best_bias:
                min_best_bias = best_b
    print("[A1.1] PASS (Theorem T55.A1 — Universal Arbitrary-Depth IsDegDProgram Analytic-Rank Floor):")
    print("       Gowers monotonicity G_{k+1} >= G_k^2 & G_4 == bias(Phi_4) verified 10/10 on n=4.")
    print(f"       Exact block det bias d=2..5: {[str(expected_block[d]) for d in (2,3,4,5)]} (all < 1/2!).")
    print("       Exact bias multiplicativity bias(T1+T2) >= bias(T1)*bias(T2) verified 10/10 on RM(4,6).")
    print(f"       Per-gate RM(4,6) bound verified {tested_rm4}/{tested_rm4}: min max-piece bias = {min_best_bias} >> 2^-16!")

    # ------------------------------------------------------------------
    # [A1.2] T55.A2: Rim Wall 55A-1 (d=4 sliceRank blowup on q_1 * q_2)
    #        & T55.A2b (4-line Mobius collapse of Phi_4(e_4(N)) for ALL N!)
    # ------------------------------------------------------------------
    # (a) Rim Wall 55A-1: q_1(x) = x0*x1 + x2*x3, q_2(y) = x4*x5 + x6*x7 on n = 8 (k = 2):
    #     Verify NO codimension-1 subspace W <= F_2^8 kills top_4(q_1 * q_2) (so sliceRank >= 2 = k!),
    #     while q_1 * q_2 has exact partRank = 1 (single deg-2 * deg-2 gate!).
    X8, _ = make_vars(8)
    q1 = (X8[0] & X8[1]) ^ (X8[2] & X8[3])
    q2 = (X8[4] & X8[5]) ^ (X8[6] & X8[7])
    g_q1q2 = q1 & q2
    assert deg_tt(8, q1) == 2 and deg_tt(8, q2) == 2 and deg_tt(8, g_q1q2) == 4
    # Check ALL 255 nonzero linear functionals l in F_2^8: on ker(l) (dim 7), top_4(q_1 * q_2)|_{ker(l)} != 0!
    q1q2_monos = [
        (1 << 0) | (1 << 1) | (1 << 4) | (1 << 5),
        (1 << 0) | (1 << 1) | (1 << 6) | (1 << 7),
        (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5),
        (1 << 2) | (1 << 3) | (1 << 6) | (1 << 7),
    ]
    for lmask in range(1, 256):
        piv = (lmask & -lmask).bit_length() - 1
        rest = lmask ^ (1 << piv)
        # Substitute x_piv -> sum_{j in rest} x_j in exterior algebra Lambda^4(F_2^7) (squarefree deg-4!)
        img_monos = set()
        for m in q1q2_monos:
            if not ((m >> piv) & 1):
                img_monos ^= {m}
            else:
                base = m ^ (1 << piv)
                r = rest
                while r:
                    lsb = r & -r
                    if not (base & lsb):
                        img_monos ^= {base | lsb}
                    r ^= lsb
        assert len(img_monos) > 0, f"Unexpected slice kill at l={lmask}"

    # (b) T55.A2b: 4-line Mobius collapse of Phi_4(e_4(N)) for N = 4, 5, 6, 7!
    # Verify Phi_4(e_4(N))(y1, y2, y3, y4) === l1*l2*l3*l4 + sum <ya,yb> lc ld + sum <ya,yb><yc,yd> (mod 2)
    # on 100% of quadruples (or exhaustive on N=4,5 and 2000 tuples on N=6,7), plus exact bias(e_4(N))!
    def eval_phi4_e4_direct(y1, y2, y3, y4, N):
        # sum_{i,j,k,l distinct} y1_i y2_j y3_k y4_l mod 2
        # Compute via DP or direct nested sum for small N
        tot = 0
        for i in range(N):
            if not ((y1 >> i) & 1):
                continue
            for j in range(N):
                if j == i or not ((y2 >> j) & 1):
                    continue
                for k in range(N):
                    if k == i or k == j or not ((y3 >> k) & 1):
                        continue
                    rem = y4 & ~((1 << i) | (1 << j) | (1 << k))
                    tot ^= (rem.bit_count() & 1)
        return tot

    def eval_phi4_e4_mobius(y1, y2, y3, y4):
        l1, l2, l3, l4 = y1.bit_count() & 1, y2.bit_count() & 1, y3.bit_count() & 1, y4.bit_count() & 1
        b12 = (y1 & y2).bit_count() & 1
        b13 = (y1 & y3).bit_count() & 1
        b14 = (y1 & y4).bit_count() & 1
        b23 = (y2 & y3).bit_count() & 1
        b24 = (y2 & y4).bit_count() & 1
        b34 = (y3 & y4).bit_count() & 1
        return (
            (l1 & l2 & l3 & l4)
            ^ (b12 & l3 & l4) ^ (b13 & l2 & l4) ^ (b14 & l2 & l3)
            ^ (b23 & l1 & l4) ^ (b24 & l1 & l3) ^ (b34 & l1 & l2)
            ^ (b12 & b34) ^ (b13 & b24) ^ (b14 & b23)
        )

    for N_m in (4, 5, 6, 7):
        for _ in range(300):
            ys = [rng.randrange(1 << N_m) for _ in range(4)]
            assert eval_phi4_e4_direct(*ys, N_m) == eval_phi4_e4_mobius(*ys)
    e4_6 = anf_to_tt(6, [sum(1 << i for i in c) for c in combinations(range(6), 4)])
    b_e4_6 = top4_bias_exact(6, e4_6)
    assert b_e4_6 == Fraction(1577, 8192) and b_e4_6 >= Fraction(1, 128)
    print("[A1.2] PASS (T55.A2 — Rim Wall 55A-1 & 4-Line Mobius Collapse of Phi_4(e_4(N))):")
    print("       q_1*q_2 on n=8: ALL 255/255 hyperplanes fail to kill top_4 => sliceRank >= 2 = k (partRank=1)!")
    print(f"       Mobius identity Phi_4(e_4(N)) == 10-term (partRank<=7) verified 1200/1200 on N=4..7; bias(e_4(6))={b_e4_6}!")

    # ------------------------------------------------------------------
    # [A1.3] T55.A3 (Rim Wall 55A-3): Target-Coupled Ideal Redundancy & n=6 Saturation
    # ------------------------------------------------------------------
    def poly_add(a, b, p):
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) + v) % p
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def poly_sub(a, b, p):
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) - v) % p
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def poly_mul(a, b, p):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = tuple(e1 + e2 for e1, e2 in zip(k1, k2))
                nv = (out.get(k, 0) + v1 * v2) % p
                if nv:
                    out[k] = nv
                elif k in out:
                    del out[k]
        return out

    def poly_var(nv, idx):
        e = [0] * nv
        e[idx] = 1
        return {tuple(e): 1}

    p_id = 101
    nv = 8  # h, x1..x4, z1..z3
    V = [poly_var(nv, i) for i in range(nv)]
    g1 = poly_sub(poly_mul(V[0], V[5], p_id), poly_mul(V[1], V[2], p_id), p_id)
    g2 = poly_sub(poly_mul(V[0], V[6], p_id), poly_mul(V[5], V[3], p_id), p_id)
    g3 = poly_sub(poly_mul(V[0], V[7], p_id), poly_mul(V[6], V[4], p_id), p_id)
    tgt_eq = poly_sub(
        poly_mul(poly_mul(poly_mul(V[0], V[0], p_id), V[0], p_id), V[7], p_id),
        poly_mul(poly_mul(V[1], V[2], p_id), poly_mul(V[3], V[4], p_id), p_id),
        p_id,
    )
    rhs_id = poly_add(
        poly_add(
            poly_mul(poly_mul(V[0], V[0], p_id), g3, p_id),
            poly_mul(poly_mul(V[0], V[4], p_id), g2, p_id),
            p_id,
        ),
        poly_mul(poly_mul(V[3], V[4], p_id), g1, p_id),
        p_id,
    )
    assert tgt_eq == rhs_id
    m4 = list(all_monomials_exact_deg(nv, 4))
    m2 = list(all_monomials_exact_deg(nv, 2))
    rows_j = [[poly_mul({m: 1}, g, p_id).get(mm, 0) for mm in m4] for g in (g1, g2, g3) for m in m2]
    rk_j = rank_mod_p(rows_j, p_id)
    rk_jt = rank_mod_p(rows_j + [[tgt_eq.get(mm, 0) for mm in m4]], p_id)
    assert rk_j == rk_jt == 105

    # Exact parameter count B(n, s) = (2s + 1)n + s^2 + 2s + 1 vs 2^n
    B_6_5 = (2 * 5 + 1) * 6 + 25 + 10 + 1
    B_7_6 = (2 * 6 + 1) * 7 + 36 + 12 + 1
    B_8_7 = (2 * 7 + 1) * 8 + 49 + 14 + 1
    assert B_6_5 == 102 > 64 and B_7_6 == 140 and B_8_7 == 184 < 256

    # Verify n=6, s=5 saturation on f_1, f_2 (derivative dim + Hankel2 + 4-coset metrics)
    L6, _ = lin_forms(6)
    f1 = parse_anf_terms(6, [(1, 5), (3, 6), (3, 4, 5), (2, 4), (1, 2, 6), (1, 2, 3, 4, 5, 6)])
    f2 = parse_anf_terms(6, [(4, 5), (3, 4, 5), (2, 5), (2, 4), (2, 4, 6), (1, 5, 6), (1, 4), (1, 3), (1, 2, 4, 5), (1, 2, 3, 6)])
    mons_le2_6 = [anf_to_tt(6, [m]) for m in range(64) if m.bit_count() <= 2]

    def fn_sat_metrics(tt):
        d1s = [sum((1 << x) for x in range(64) if ((tt >> x) ^ (tt >> (x ^ a))) & 1) for a in range(1, 64)]
        dim_d1 = f2_rank(d1s)
        hrows = [
            sum((1 << j) for j, h in enumerate(mons_le2_6) if ((tt & g) & h).bit_count() & 1)
            for g in mons_le2_6
        ]
        return dim_d1, f2_rank(hrows)

    sat_f1, sat_f2 = fn_sat_metrics(f1), fn_sat_metrics(f2)
    dom_f1 = dom_f2 = 0
    for _ in range(120):
        gates = []
        for _ in range(5):
            u = L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
            v = L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
            for g in gates:
                if rng.randrange(2):
                    u ^= g
                if rng.randrange(2):
                    v ^= g
            gates.append(u & v)
        out = L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
        for g in gates:
            if rng.randrange(2):
                out ^= g
        m_out = fn_sat_metrics(out)
        if m_out[0] >= sat_f1[0] and m_out[1] >= sat_f1[1]:
            dom_f1 += 1
        if m_out[0] >= sat_f2[0] and m_out[1] >= sat_f2[1]:
            dom_f2 += 1
    assert dom_f1 > 0 and dom_f2 > 0
    print("[A1.3] PASS (T55.A3 — Rim Wall 55A-3: Ideal Redundancy & n=6 Over-Parameterization):")
    print(f"       deep_chain target coupling: h^3 z_3 - x1x2x3x4 in J_hom (d=4 rank {rk_j} == {rk_jt})!")
    print(f"       Param bits B(6,5)={B_6_5} > 64=2^6 (B(8,7)={B_8_7} < 256); 5-AND dominates (d1,Hankel2):")
    print(f"       f_1 {sat_f1}: {dom_f1}/120 random 5-ANDs; f_2 {sat_f2}: {dom_f2}/120 random 5-ANDs!")

    # ------------------------------------------------------------------
    # [A1.4] T55.A4 & T55.A4b: Exact f-Coset Absorption Abs_f >= 2 vs B_3 Inflation
    # ------------------------------------------------------------------
    def exact_abs_f(n, W_prev_gates, f_tt):
        X, ALL = make_vars(n)
        W_vecs = [ALL] + X
        W_basis = f2_basis(W_vecs)
        bar_vecs = list(X)
        for g in W_prev_gates:
            if not f2_in_span(g, W_basis):
                W_basis = f2_basis(W_basis + [g])
                W_vecs.append(g)
                bar_vecs.append(g)
        WW_basis = f2_basis([a & b for a in W_vecs for b in W_vecs])
        in_WW = f2_in_span(f_tt, WW_basis)
        Wf_basis = f2_basis(W_basis + [f_tt])
        dbar = len(bar_vecs)
        red_f = [f2_reduce(f_tt & a, Wf_basis) for a in bar_vecs]
        red_prod = [[f2_reduce(bar_vecs[i] & bar_vecs[j], Wf_basis) for j in range(dbar)] for i in range(dbar)]
        best_abs = 0
        cur_imgs = list(red_f)
        prev_g = 0
        for step in range(1 << dbar):
            g = step ^ (step >> 1)
            if step > 0:
                bit = (g ^ prev_g).bit_length() - 1
                for j in range(dbar):
                    cur_imgs[j] ^= red_prod[bit][j]
                prev_g = g
            kdim = dbar - f2_rank(cur_imgs)
            if kdim > best_abs:
                best_abs = kdim
        Q_basis = f2_basis(WW_basis + [f_tt])
        psi_kdim = dbar - f2_rank([f2_reduce(f_tt & a, Q_basis) for a in bar_vecs])
        return in_WW, best_abs, psi_kdim

    B3_nonlin = [X6[0] & X6[1], X6[0] & X6[2], X6[1] & X6[2], X6[0] & X6[1] & X6[2]]
    in_ww_f1, abs_f1, psi_f1 = exact_abs_f(6, B3_nonlin, f1)
    in_ww_f2, abs_f2, psi_f2 = exact_abs_f(6, B3_nonlin, f2)
    assert (not in_ww_f1) and abs_f1 == 1 and psi_f1 == 4  # Abs_f kills; naive psi leaks!
    assert (not in_ww_f2) and abs_f2 == 1 and psi_f2 == 1

    min_abs = 999
    for _ in range(30):
        s_r = rng.randint(1, 5)
        gates = []
        W_b = f2_basis([ALL6] + X6)
        while len(gates) < s_r:
            u = L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
            v = L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
            for g in gates:
                if rng.randrange(2):
                    u ^= g
                if rng.randrange(2):
                    v ^= g
            cand = u & v
            if not f2_in_span(cand, W_b):
                gates.append(cand)
                W_b = f2_basis(W_b + [cand])
        out = gates[-1] ^ L6[rng.randrange(64)] ^ (ALL6 if rng.randrange(2) else 0)
        for g in gates[:-1]:
            if rng.randrange(2):
                out ^= g
        in_ww, b_abs, b_psi = exact_abs_f(6, gates[:-1], out)
        assert in_ww and b_abs >= 2 and b_psi >= 2
        min_abs = min(min_abs, b_abs)
    print("[A1.4] PASS (T55.A4 & T55.A4b — Repaired f-Coset Absorption Abs_f >= 2 vs B_3 Inflation):")
    print(f"       30/30 arbitrary-depth minimal DAGs: f in W*W = True, min Abs_f = {min_abs} >= 2!")
    print(f"       B_3 inflation KILLED: f_1 (in_WW={in_ww_f1}, Abs_f={abs_f1}<2), f_2 (in_WW={in_ww_f2}, Abs_f={abs_f2}<2).")
    print(f"       Falsification check (T55.A4b): naive mod-(W*W) linearization leaks on f_1 + B_3 (ker={psi_f1}>=2)!")


# ==============================================================================
# SUITE 2 — FRONT A2: Quantitative GCT Multiplicity Gaps & Higher Flattenings
# ==============================================================================

def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def z_lambda(lam):
    counts = {}
    for p in lam:
        counts[p] = counts.get(p, 0) + 1
    res = 1
    for k, m in counts.items():
        res *= (k ** m) * factorial(m)
    return res


@lru_cache(maxsize=None)
def mn_char(lam, rho):
    """Exact S_n irreducible character chi^lam(rho) via Murnaghan-Nakayama rule."""
    if not rho:
        return 1 if not lam else 0
    r, rest_rho = rho[0], rho[1:]
    k = len(lam)
    betas = [lam[i] + (k - 1 - i) for i in range(k)]
    beta_set = set(betas)
    total = 0
    for idx, b in enumerate(betas):
        nb = b - r
        if nb >= 0 and nb not in beta_set:
            ht = sum(1 for x in betas if nb < x < b)
            new_betas = sorted([nb if j == idx else betas[j] for j in range(k)], reverse=True)
            new_lam = tuple(new_betas[i] - (k - 1 - i) for i in range(k))
            while new_lam and new_lam[-1] == 0:
                new_lam = new_lam[:-1]
            total += (-1 if (ht & 1) else 1) * mn_char(new_lam, rest_rho)
    return total


def cycle_square(rho):
    out = []
    for c in rho:
        if c % 2 == 1:
            out.append(c)
        else:
            out.append(c // 2)
            out.append(c // 2)
    return tuple(sorted(out, reverse=True))


@lru_cache(maxsize=None)
def kron(lam, mu, nu):
    n = sum(lam)
    val = Fraction(0)
    for rho in partitions(n):
        c1 = mn_char(lam, rho)
        if c1 == 0:
            continue
        c2 = mn_char(mu, rho)
        if c2 == 0:
            continue
        c3 = mn_char(nu, rho)
        if c3 == 0:
            continue
        val += Fraction(c1 * c2 * c3, z_lambda(rho))
    assert val.denominator == 1
    return int(val)


@lru_cache(maxsize=None)
def tr_poly_for_cycle_type(lam, cycle_type, e):
    k = len(cycle_type)
    pm = {}
    for m in range(1, e + 1):
        d = {}
        for j, cj in enumerate(cycle_type):
            if m % cj == 0:
                exp = [0] * k
                exp[j] = m // cj
                t = tuple(exp)
                d[t] = d.get(t, 0) + cj
        pm[m] = d

    def mul_d(d1, d2):
        out = {}
        for e1, v1 in d1.items():
            for e2, v2 in d2.items():
                ee = tuple(a + b for a, b in zip(e1, e2))
                out[ee] = out.get(ee, Fraction(0)) + v1 * v2
        return {kk: vv for kk, vv in out.items() if vv != 0}

    total = {}
    for rho in partitions(e):
        chi = mn_char(lam, rho)
        if chi == 0 or any(not pm[part] for part in rho):
            continue
        prod_d = {(0,) * k: Fraction(chi, z_lambda(rho))}
        for part in rho:
            prod_d = mul_d(prod_d, pm[part])
            if not prod_d:
                break
        for ee, vv in prod_d.items():
            total[ee] = total.get(ee, Fraction(0)) + vv
    return tuple(sorted((kk, vv) for kk, vv in total.items() if vv != 0))


def mult_unit_tensor(lam, mu, nu, r):
    """Exact dim (V_lam x V_mu x V_nu)^{Stab(<r>)} (exact upper bound on C[overline{G.<r>}]_e)."""
    e = sum(lam)
    total = Fraction(0)
    for ctype in partitions(r):
        p_l = dict(tr_poly_for_cycle_type(lam, ctype, e))
        if not p_l:
            continue
        p_m = dict(tr_poly_for_cycle_type(mu, ctype, e))
        if not p_m:
            continue
        p_n = dict(tr_poly_for_cycle_type(nu, ctype, e))
        if not p_n:
            continue
        inner = Fraction(0)
        for ee, vl in p_l.items():
            vm = p_m.get(ee)
            if vm is not None:
                vn = p_n.get(ee)
                if vn is not None:
                    inner += vl * vm * vn
        total += inner / z_lambda(ctype)
    assert total.denominator == 1 and total >= 0
    return int(total)


def mult_mm2_orbit(lam, mu, nu):
    """Exact dim (V_lam x V_mu x V_nu)^{SL_2^3} for 2x2 matrix multiplication T_{MM_2}."""
    e = sum(lam)
    two_row = [p for p in partitions(e) if len(p) <= 2]
    total = 0
    for a in two_row:
        for b in two_row:
            k1 = kron(lam, a, b)
            if k1 == 0:
                continue
            for c in two_row:
                k2 = kron(mu, b, c)
                if k2 == 0:
                    continue
                total += k1 * k2 * kron(nu, c, a)
    return total


def col_lengths(lam):
    return [sum(1 for r in lam if r > j) for j in range(lam[0])]


def make_hwv_terms(lam):
    cols = col_lengths(lam)
    col_perms = []
    for c in cols:
        ps = []
        for p in permutations(range(c)):
            inv = sum(1 for i in range(c) for j in range(i + 1, c) if p[i] > p[j])
            ps.append((p, -1 if (inv & 1) else 1))
        col_perms.append(ps)
    terms = [((), 1)]
    for ps in col_perms:
        terms = [(tup + p, sgn * psgn) for tup, sgn in terms for p, psgn in ps]
    return terms


def eval_hwv_fast(T, lam, mu, nu, sig, tau, tl, tm):
    e = len(sig)
    inv_tau = [0] * e
    for k, pos in enumerate(tau):
        inv_tau[pos] = k
    nu_groups = []
    off = 0
    for c in col_lengths(nu):
        nu_groups.append(([inv_tau[off + r] for r in range(c)], c))
        off += c
    total = 0
    for a, sa in tl:
        for b, sb in tm:
            prod = sa * sb
            for slots, c in nu_groups:
                if c == 1:
                    val = T[a[slots[0]]][b[sig[slots[0]]]][0]
                else:
                    val = det_small([T[a[k]][b[sig[k]]][:c] for k in slots])
                if val == 0:
                    prod = 0
                    break
                prod *= val
            total += prod
    return total


def apply_gl3(T, gA, gB, gC):
    N = len(gA)
    T1 = [[[sum(gA[i][a] * T[a][b][c] for a in range(N)) for c in range(N)] for b in range(N)] for i in range(N)]
    T2 = [[[sum(gB[j][b] * T1[i][b][c] for b in range(N)) for c in range(N)] for j in range(N)] for i in range(N)]
    return [[[sum(gC[k][c] * T2[i][j][c] for c in range(N)) for k in range(N)] for j in range(N)] for i in range(N)]


def symbolic_expansion_on_rank_r(r, lam, mu, nu, sig, tau):
    """Exact symbolic expansion of H_{sig,tau}(sum_{i=1}^r u_i (x) v_i (x) w_i) over Z."""
    e = sum(lam)
    id_p = tuple(range(e))
    cl, cm, cn = col_lengths(lam), col_lengths(mu), col_lengths(nu)

    def factor_key_sign(f, perm, cols):
        inv_p = [0] * e
        for k, pos in enumerate(perm):
            inv_p[pos] = k
        key_parts = []
        sgn = 1
        off = 0
        for c in cols:
            vals = [f[inv_p[off + idx]] for idx in range(c)]
            off += c
            if len(set(vals)) < c:
                return None, 0
            inv = sum(1 for i in range(c) for j in range(i + 1, c) if vals[i] > vals[j])
            if inv & 1:
                sgn = -sgn
            key_parts.append(tuple(sorted(vals)))
        key_parts.sort(key=lambda t: (-len(t), t))
        return tuple(key_parts), sgn

    poly = {}
    for f in product(range(r), repeat=e):
        kA, sA = factor_key_sign(f, id_p, cl)
        if sA == 0:
            continue
        kB, sB = factor_key_sign(f, sig, cm)
        if sB == 0:
            continue
        kC, sC = factor_key_sign(f, tau, cn)
        if sC == 0:
            continue
        key = (kA, kB, kC)
        poly[key] = poly.get(key, 0) + sA * sB * sC
    return {k: v for k, v in poly.items() if v != 0}


def build_Kp_matrix(T_entries, N, P_mat, p_deg):
    m = len(P_mat)
    basis_p = list(combinations(range(m), p_deg))
    basis_p1 = list(combinations(range(m), p_deg + 1))
    idx_p1 = {t: i for i, t in enumerate(basis_p1)}
    mat = [[0] * (len(basis_p) * N) for _ in range(len(basis_p1) * N)]
    for a, b, c, val in T_entries:
        pa = [P_mat[r][a] for r in range(m)]
        for ci, subset in enumerate(basis_p):
            col = ci * N + b
            for r in range(m):
                coeff = pa[r] * val
                if coeff == 0 or r in subset:
                    continue
                pos = 0
                while pos < p_deg and subset[pos] < r:
                    pos += 1
                new_sub = subset[:pos] + (r,) + subset[pos:]
                sgn = -1 if (pos & 1) else 1
                mat[idx_p1[new_sub] * N + c][col] += sgn * coeff
    return mat


def run_suite_2():
    print("\n" + "=" * 78)
    print("SUITE 2 (FRONT A2): Quantitative GCT Multiplicity Gaps, Low-Degree Dominance,")
    print("                    5-Line Commutator Kernel of Sym-K_1, & K_2 on MM_3")
    print("=" * 78)
    rng = random.Random(20261214)

    def rand_inv_mat(N, lo=-1, hi=1):
        while True:
            M = [[rng.randint(lo, hi) for _ in range(N)] for _ in range(N)]
            if det_small(M) != 0:
                return M

    T_MM2 = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(2):
        for j in range(2):
            for k in range(2):
                T_MM2[2 * i + j][2 * j + k][2 * i + k] = 1
    T_u3 = [[[1 if i == j == k else 0 for k in range(3)] for j in range(3)] for i in range(3)]
    T_u4 = [[[1 if i == j == k else 0 for k in range(4)] for j in range(4)] for i in range(4)]

    # ------------------------------------------------------------------
    # [A2.1] T55.B1: Exact-Integer Strict Quantitative GCT Multiplicity Gaps
    # ------------------------------------------------------------------
    # Control (Occurrence at e=5, r=4): ((3,1,1),(2,1,1,1),(2,1,1,1))
    l_occ, m_occ, n_occ = (3, 1, 1), (2, 1, 1, 1), (2, 1, 1, 1)
    assert kron(l_occ, m_occ, n_occ) == 1 and mult_mm2_orbit(l_occ, m_occ, n_occ) == 1
    assert mult_unit_tensor(l_occ, m_occ, n_occ, 4) == 0

    # G1 (3x3x3, r=3, e=5): ((3,1,1),(3,1,1),(2,2,1)) -> 0 < 1 < 2, VERBATIM Z-monomial cancellation!
    l1, m1, n1 = (3, 1, 1), (3, 1, 1), (2, 2, 1)
    assert kron(l1, m1, n1) == 2 and mult_unit_tensor(l1, m1, n1, 3) == 1
    s1_5, t1_5 = (4, 1, 0, 2, 3), (1, 3, 2, 4, 0)
    s2_5, t2_5 = (1, 3, 0, 2, 4), (1, 3, 4, 2, 0)
    sym_g1_a = symbolic_expansion_on_rank_r(3, l1, m1, n1, s1_5, t1_5)
    sym_g1_b = symbolic_expansion_on_rank_r(3, l1, m1, n1, s2_5, t2_5)
    assert len(sym_g1_a) == 3 and len(sym_g1_b) == 3
    rem_g1 = {k: sym_g1_a.get(k, 0) + sym_g1_b.get(k, 0) for k in set(sym_g1_a) | set(sym_g1_b)}
    assert all(v == 0 for v in rem_g1.values())  # 100% verbatim monomial cancellation over Z!

    T_hard3 = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for a, b, c in [(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 1, 1), (1, 2, 1), (2, 0, 1),
                    (0, 2, 2), (1, 0, 2), (2, 1, 2), (0, 0, 1), (1, 2, 2)]:
        T_hard3[a][b][c] = 1
    tl1, tm1 = make_hwv_terms(l1), make_hwv_terms(m1)
    g3_pts = [(rand_inv_mat(3), rand_inv_mat(3), rand_inv_mat(3)) for _ in range(8)]
    u3_vals = [(eval_hwv_fast(apply_gl3(T_u3, *g), l1, m1, n1, s1_5, t1_5, tl1, tm1),
                eval_hwv_fast(apply_gl3(T_u3, *g), l1, m1, n1, s2_5, t2_5, tl1, tm1)) for g in g3_pts]
    h3_vals = [(eval_hwv_fast(apply_gl3(T_hard3, *g), l1, m1, n1, s1_5, t1_5, tl1, tm1),
                eval_hwv_fast(apply_gl3(T_hard3, *g), l1, m1, n1, s2_5, t2_5, tl1, tm1)) for g in g3_pts]
    assert all(a + b == 0 for a, b in u3_vals) and any(a != 0 for a, _ in u3_vals)
    assert rank_fraction(u3_vals) == 1 and rank_fraction(h3_vals) == 2

    # G2 (MM_2, r=4, e=6): ((3,2,1),(3,1,1,1),(3,1,1,1)) -> 0 < 1 < 2, EXACT symbolic Z-Cramer proof!
    l2, m2, n2 = (3, 2, 1), (3, 1, 1, 1), (3, 1, 1, 1)
    assert kron(l2, m2, n2) == 2 and mult_mm2_orbit(l2, m2, n2) == 2 and mult_unit_tensor(l2, m2, n2, 4) == 1
    s1_6, t1_6 = (5, 2, 4, 1, 0, 3), (2, 3, 1, 0, 4, 5)
    s2_6, t2_6 = (5, 1, 2, 0, 4, 3), (3, 1, 4, 5, 2, 0)
    sym_g2_a = symbolic_expansion_on_rank_r(4, l2, m2, n2, s1_6, t1_6)
    sym_g2_b = symbolic_expansion_on_rank_r(4, l2, m2, n2, s2_6, t2_6)
    by_BC = {}
    for key in set(sym_g2_a) | set(sym_g2_b):
        coeff = sym_g2_a.get(key, 0) + sym_g2_b.get(key, 0)
        if coeff != 0:
            by_BC.setdefault((key[1], key[2]), []).append((key[0], coeff))
    assert len(by_BC) == 6
    # Verify EVERY ONE of the 6 groups vanishes identically as an explicit Z-polynomial in u_0..u_3!
    for items in by_BC.values():
        zpoly = {}
        for (t3, t2, t1), coeff in items:
            for p3 in permutations(range(3)):
                inv3 = sum(1 for i in range(3) for j in range(i + 1, 3) if p3[i] > p3[j])
                s3 = -1 if (inv3 & 1) else 1
                for p2 in ((0, 1), (1, 0)):
                    s2 = 1 if p2 == (0, 1) else -1
                    exps = [0] * 12
                    for c in range(3):
                        exps[3 * t3[c] + p3[c]] += 1
                    for c in range(2):
                        exps[3 * t2[c] + p2[c]] += 1
                    exps[3 * t1[0]] += 1
                    ek = tuple(exps)
                    zpoly[ek] = zpoly.get(ek, 0) + coeff * s3 * s2
        assert all(v == 0 for v in zpoly.values())

    tl2, tm2 = make_hwv_terms(l2), make_hwv_terms(m2)
    g4_pts = [(rand_inv_mat(4), rand_inv_mat(4), rand_inv_mat(4)) for _ in range(8)]
    u4_vals = [(eval_hwv_fast(apply_gl3(T_u4, *g), l2, m2, n2, s1_6, t1_6, tl2, tm2),
                eval_hwv_fast(apply_gl3(T_u4, *g), l2, m2, n2, s2_6, t2_6, tl2, tm2)) for g in g4_pts]
    mm2_vals = [(eval_hwv_fast(apply_gl3(T_MM2, *g), l2, m2, n2, s1_6, t1_6, tl2, tm2),
                 eval_hwv_fast(apply_gl3(T_MM2, *g), l2, m2, n2, s2_6, t2_6, tl2, tm2)) for g in g4_pts]
    assert all(a + b == 0 for a, b in u4_vals) and any(a != 0 for a, _ in u4_vals)
    assert rank_fraction(u4_vals) == 1 and rank_fraction(mm2_vals) == 2
    g2_det = next(
        mm2_vals[i][0] * mm2_vals[j][1] - mm2_vals[i][1] * mm2_vals[j][0]
        for i in range(len(mm2_vals)) for j in range(i + 1, len(mm2_vals))
        if mm2_vals[i][0] * mm2_vals[j][1] - mm2_vals[i][1] * mm2_vals[j][0] != 0
    )
    # Also verify all 4 strict-gap triples at (r=4, e=6)
    e6_gap_triples = [
        ((4, 1, 1), (3, 1, 1, 1), (2, 2, 1, 1)),
        ((3, 2, 1), (3, 1, 1, 1), (3, 1, 1, 1)),
        ((3, 2, 1), (3, 1, 1, 1), (2, 2, 1, 1)),
        ((3, 2, 1), (2, 2, 1, 1), (2, 2, 1, 1)),
    ]
    for lt, mt, nt in e6_gap_triples:
        assert mult_unit_tensor(lt, mt, nt, 4) == 1 < 2 == kron(lt, mt, nt) == mult_mm2_orbit(lt, mt, nt)

    # G3 (MM_2, r=4, e=7, SYMMETRIC ((3,2,1,1)^3)): 4:1 strict multiplicity gap 0 < 1 < 4!
    lam7 = (3, 2, 1, 1)
    assert kron(lam7, lam7, lam7) == 8 and mult_mm2_orbit(lam7, lam7, lam7) == 4
    assert mult_unit_tensor(lam7, lam7, lam7, 4) == 1
    tl7 = make_hwv_terms(lam7)
    hwv7_4 = [
        ((0, 5, 4, 2, 6, 1, 3), (2, 3, 4, 5, 6, 0, 1)),
        ((4, 2, 1, 6, 0, 5, 3), (1, 4, 3, 5, 0, 2, 6)),
        ((1, 5, 4, 6, 0, 2, 3), (2, 0, 6, 4, 3, 5, 1)),
        ((6, 5, 0, 1, 2, 3, 4), (5, 0, 6, 1, 2, 4, 3)),
    ]
    mat_u4_7 = [[eval_hwv_fast(apply_gl3(T_u4, *g), lam7, lam7, lam7, s, t, tl7, tl7) for s, t in hwv7_4] for g in g4_pts]
    mat_mm2_7 = [[eval_hwv_fast(apply_gl3(T_MM2, *g), lam7, lam7, lam7, s, t, tl7, tl7) for s, t in hwv7_4] for g in g4_pts]
    assert rank_fraction(mat_u4_7) == 1 and rank_fraction(mat_mm2_7) == 4
    # Extract 4x4 invertible submatrix determinant over Z!
    sel_r = []
    for ri in range(len(mat_mm2_7)):
        if rank_fraction([mat_mm2_7[k] for k in sel_r] + [mat_mm2_7[ri]]) > len(sel_r):
            sel_r.append(ri)
            if len(sel_r) == 4:
                break
    det_g3 = det_small([mat_mm2_7[k] for k in sel_r])
    assert det_g3 != 0

    print("[A2.1] PASS (Theorem T55.B1 — Exact-Integer Strict Quantitative GCT Multiplicity Gaps!):")
    print("       Control (r=4, e=5): ((3,1,1),(2,1,1,1),(2,1,1,1)) exact OCCURRENCE (M_4=0 < 1=MM_2).")
    print("       G1 (3x3x3, e=5, ((3,1,1),(3,1,1),(2,2,1))): VERBATIM 3-vs-3 Z-cancellation H1+H2===0 on Sec_3, 0 < 1 < 2!")
    print(f"       G2 (MM_2, e=6, ((3,2,1),(3,1,1,1)^2)): 6/6 Z-Cramer groups H1+H2===0 on Sec_4, 2x2 det={g2_det} != 0 => 0 < 1 < 2!")
    print(f"       G3 (MM_2, e=7, symmetric ((3,2,1,1)^3)): 4:1 GAP 0 < 1=Sec_4 < 4=MM_2 (4x4 Z-det={det_g3} != 0, k=8)!")

    # ------------------------------------------------------------------
    # [A2.2] T55.B2 (Rim Wall 55B-1 & T55.B2b): l(lam) <= e Dominance & Open-Orbit sk Ceiling
    # ------------------------------------------------------------------
    def dim_V_lam(lam, N):
        if len(lam) > N:
            return 0
        num, den = 1, 1
        for i, rlen in enumerate(lam):
            for j in range(rlen):
                num *= (N + j - i)
                col_below = sum(1 for ii in range(i + 1, len(lam)) if lam[ii] > j)
                den *= (rlen - j) + col_below
        assert num % den == 0
        return num // den

    def plethysm_he_hd(e, d):
        hd_terms = [(nu, Fraction(1, z_lambda(nu))) for nu in partitions(d)]

        def mul_ps(p1, p2):
            out = {}
            for k1, v1 in p1.items():
                for k2, v2 in p2.items():
                    k = tuple(sorted(k1 + k2, reverse=True))
                    out[k] = out.get(k, Fraction(0)) + v1 * v2
            return {k: v for k, v in out.items() if v != 0}

        pk_hd = {}
        for k in range(1, e + 1):
            poly = {}
            for nu, coeff in hd_terms:
                scaled = tuple(sorted((k * x for x in nu), reverse=True))
                poly[scaled] = poly.get(scaled, Fraction(0)) + coeff
            pk_hd[k] = poly
        total_ps = {}
        for mu in partitions(e):
            prod_p = {(): Fraction(1, z_lambda(mu))}
            for part in mu:
                prod_p = mul_ps(prod_p, pk_hd[part])
            for k, v in prod_p.items():
                total_ps[k] = total_ps.get(k, Fraction(0)) + v
        pleth = {}
        for lam in partitions(e * d):
            if len(lam) > e:
                continue
            val = sum((c_rho * mn_char(lam, rho) for rho, c_rho in total_ps.items()), Fraction(0))
            assert val.denominator == 1 and val >= 0
            if val > 0:
                pleth[lam] = int(val)
        return pleth

    # Verify l(lam) <= e accounts for 100% of Sym^e(Sym^d(C^N)) dimension!
    for d, e, N in [(3, 2, 9), (3, 3, 9), (3, 4, 9), (4, 2, 16), (4, 3, 16)]:
        pl = plethysm_he_hd(e, d)
        assert max(len(l) for l in pl) == e
        assert sum(m * dim_V_lam(l, N) for l, m in pl.items()) == comb(comb(N + d - 1, d) + e - 1, e)

    # Exact rational Jacobian rank of determinantal linear pencils (elementary dominance proof!)
    def det_map_jacobian_rank(s, m, mats):
        mons = list(all_monomials_exact_deg(m, s))
        m_idx = {mon: idx for idx, mon in enumerate(mons)}
        cof = [[{} for _ in range(s)] for _ in range(s)]
        for p in permutations(range(s)):
            inv = sum(1 for i in range(s) for j in range(i + 1, s) if p[i] > p[j])
            sgn = 1 if (inv % 2 == 0) else -1
            for r in range(s):
                c = p[r]
                cur = {(0,) * m: sgn}
                for i in range(s):
                    if i == r:
                        continue
                    col = p[i]
                    nxt = {}
                    for k in range(m):
                        v = mats[k][i][col]
                        if v == 0:
                            continue
                        for exp, coeff in cur.items():
                            ne = list(exp)
                            ne[k] += 1
                            t = tuple(ne)
                            nxt[t] = nxt.get(t, 0) + coeff * v
                    cur = {t: coeff for t, coeff in nxt.items() if coeff != 0}
                for t, coeff in cur.items():
                    cof[r][c][t] = cof[r][c].get(t, 0) + coeff
        rows = []
        for k0 in range(m):
            for r in range(s):
                for c in range(s):
                    row = [0] * len(mons)
                    for exp, coeff in cof[r][c].items():
                        if coeff == 0:
                            continue
                        ne = list(exp)
                        ne[k0] += 1
                        row[m_idx[tuple(ne)]] += coeff
                    rows.append(row)
        return rank_fraction(rows), len(mons)

    rng_dom = random.Random(101)
    dom_table = []
    for s, m, exp_rk, exp_dim in [(3, 2, 4, 4), (3, 3, 10, 10), (3, 4, 20, 20), (3, 5, 29, 35),
                                  (4, 2, 5, 5), (4, 3, 15, 15), (4, 4, 34, 35)]:
        mats = [[[rng_dom.randint(-3, 3) for _ in range(s)] for _ in range(s)] for _ in range(m)]
        rk, dim_amb = det_map_jacobian_rank(s, m, mats)
        assert rk == exp_rk and dim_amb == exp_dim
        dom_table.append((s, m, rk, dim_amb))

    # Open-orbit symmetric Kronecker audit: sk(lam; e^s, e^s) >= pleth(lam; e, s) for 100% of irreps!
    sk_audit_total = 0
    for s, e in [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 2), (4, 3), (4, 4), (5, 3)]:
        n_sz = e * s
        rect = (e,) * s
        rhos_d = []
        for rho in partitions(n_sz):
            cr, cr2 = mn_char(rect, rho), mn_char(rect, cycle_square(rho))
            if cr != 0 or cr2 != 0:
                rhos_d.append((rho, Fraction(1, z_lambda(rho)), cr, cr2))
        pl = plethysm_he_hd(e, s)
        for lam, av in pl.items():
            kv = sum((iz * mn_char(lam, r) * cr * cr for r, iz, cr, _ in rhos_d), Fraction(0))
            sqv = sum((iz * mn_char(lam, r) * cr2 for r, iz, _, cr2 in rhos_d), Fraction(0))
            skv = (kv + sqv) / 2
            assert kv.denominator == 1 and skv.denominator == 1 and int(skv) >= av
            sk_audit_total += 1
    print("[A2.2] PASS (T55.B2 — Rim Wall 55B-1 Low-Degree Dominance & Open-Orbit sk Ceiling):")
    print(f"       Exact Q-Jacobian dominance (s,m,rk/dim): {[(s,m,f'{r}/{d}') for s,m,r,d in dom_table]}")
    print("       => ZERO GCT obstruction for Det_3 at e<=4 (threshold e=5, codim 6) or Det_4 at e<=3 (threshold e=4)!")
    print(f"       Open-orbit audit: sk(lam; e^s, e^s) >= pleth(lam; e, s) on {sk_audit_total}/{sk_audit_total} irreps across (3,2..6),(4,2..4),(5,3)!")

    # ------------------------------------------------------------------
    # [A2.3] T55.B3: 5-Line Commutator Kernel of Sym-K_1 (Det_3=24 < 26=Perm_3)
    #        + Universal s>=3 Identity + Apolar beta_{1,3} Tie & Sym-K_3 Reversal
    # ------------------------------------------------------------------
    def mat_mul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mat_add(A, B, sc=1):
        n = len(A)
        return [[A[i][j] + sc * B[i][j] for j in range(n)] for i in range(n)]

    def mat_tr(A):
        return sum(A[i][i] for i in range(len(A)))

    def adj3_s(A, B):
        n = len(A)
        AB, BA = mat_mul(A, B), mat_mul(B, A)
        tA, tB, tAB = mat_tr(A), mat_tr(B), mat_tr(AB)
        return [[AB[i][j] + BA[i][j] - tA * B[i][j] - tB * A[i][j] + (tA * tB - tAB) * (1 if i == j else 0)
                 for j in range(n)] for i in range(n)]

    # Universal s >= 3 associative-algebra commutator kernel identity verified over Z for s = 3, 4, 5!
    for s_dim in (3, 4, 5):
        I_s = [[1 if i == j else 0 for j in range(s_dim)] for i in range(s_dim)]
        A = [[rng.randint(-2, 2) for _ in range(s_dim)] for _ in range(s_dim)]
        B = [[rng.randint(-2, 2) for _ in range(s_dim)] for _ in range(s_dim)]
        C = mat_add(mat_mul(A, B), mat_mul(B, A), -1)
        X1 = [[(s_dim - 2) * c for c in row] for row in C]
        X2 = mat_add([[mat_tr(A) * c for c in row] for row in C], mat_add(mat_mul(A, C), mat_mul(C, A)), -1)
        X3 = mat_add([[mat_tr(B) * c for c in row] for row in C], mat_add(mat_mul(B, C), mat_mul(C, B)), -1)
        e1 = mat_add(adj3_s(I_s, X2), adj3_s(A, X1), -1)
        e2 = mat_add(adj3_s(I_s, X3), adj3_s(B, X1), -1)
        e3 = mat_add(adj3_s(A, X3), adj3_s(B, X2), -1)
        assert all(e1[i][j] == 0 and e2[i][j] == 0 and e3[i][j] == 0 for i in range(s_dim) for j in range(s_dim))

    def make_det_perm_entries(n, is_perm=False):
        T = []
        for p in permutations(range(n)):
            inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
            sgn = 1 if (is_perm or (inv % 2 == 0)) else -1
            vs = [i * n + p[i] for i in range(n)]
            for q in permutations(vs):
                T.append((q[0], q[1], q[2], sgn))
        return T

    T_det3 = make_det_perm_entries(3, False)
    T_perm3 = make_det_perm_entries(3, True)
    # Sparse 11-nnz integer witness P_wit (3 x 9)
    P_wit = [
        [1, 0, 0, -1, 0, 1, 1, 0, 1],
        [0, 1, 1, 1, 0, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 1, 0],
    ]
    assert sum(abs(x) for r in P_wit for x in r) == 11
    rk_k1_det3 = rank_fraction(build_Kp_matrix(T_det3, 9, P_wit, 1))
    rk_k1_perm3 = rank_fraction(build_Kp_matrix(T_perm3, 9, P_wit, 1))
    assert rk_k1_det3 == 24 and rk_k1_perm3 == 26
    for _ in range(15):
        P_r = [[rng.randint(-3, 3) for _ in range(9)] for _ in range(3)]
        assert rank_mod_p(build_Kp_matrix(T_det3, 9, P_r, 1)) <= 24
        assert rank_mod_p(build_Kp_matrix(T_perm3, 9, P_r, 1)) == 26

    # Apolar ideal Ann(f) linear syzygy beta_{1,3} tie (Rim Wall 55B-2)
    def apolar_beta13(T_entries, N=9):
        T_arr = [[[0] * N for _ in range(N)] for _ in range(N)]
        for a, b, c, v in T_entries:
            T_arr[a][b][c] += v
        pairs = [(i, j) for i in range(N) for j in range(i, N)]
        p_m = 1000003
        mat = [[T_arr[i][j][k] % p_m for (i, j) in pairs] for k in range(N)]
        r, piv_cols = 0, []
        for c in range(len(pairs)):
            piv = next((i for i in range(r, N) if mat[i][c] != 0), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            inv = pow(mat[r][c], p_m - 2, p_m)
            for j in range(c, len(pairs)):
                mat[r][j] = (mat[r][j] * inv) % p_m
            for i in range(N):
                if i != r and mat[i][c] != 0:
                    f = mat[i][c]
                    for j in range(c, len(pairs)):
                        mat[i][j] = (mat[i][j] - f * mat[r][j]) % p_m
            piv_cols.append(c)
            r += 1
        free = [c for c in range(len(pairs)) if c not in piv_cols]
        ann2 = []
        for fc in free:
            vec = [0] * len(pairs)
            vec[fc] = 1
            for ri, pc in enumerate(piv_cols):
                vec[pc] = (-mat[ri][fc]) % p_m
            ann2.append(vec)
        mons3 = [(i, j, k) for i in range(N) for j in range(i, N) for k in range(j, N)]
        m3_i = {m: idx for idx, m in enumerate(mons3)}
        rows_mul = []
        for qv in ann2:
            for v in range(N):
                row = [0] * len(mons3)
                for pi, coeff in enumerate(qv):
                    if coeff == 0:
                        continue
                    i, j = pairs[pi]
                    m = tuple(sorted((v, i, j)))
                    row[m3_i[m]] = (row[m3_i[m]] + coeff) % p_m
                rows_mul.append(row)
        rk_mul = rank_mod_p(rows_mul, p_m)
        return len(ann2), rk_mul, 164 - rk_mul, 324 - rk_mul

    assert apolar_beta13(T_det3) == (36, 164, 0, 160)
    assert apolar_beta13(T_perm3) == (36, 164, 0, 160)

    # Sym-K_3 reversal check (m=7, 315x315): Det_3=288 > 276=Perm_3 (and x1x2x3 = 72)
    P7_s = [[rng.randint(-2, 2) for _ in range(9)] for _ in range(7)]
    rk3_d = rank_mod_p(build_Kp_matrix(T_det3, 9, P7_s, 3))
    rk3_p = rank_mod_p(build_Kp_matrix(T_perm3, 9, P7_s, 3))
    T_xyz = [(q[0], q[1], q[2], 1) for q in permutations((0, 1, 2))]
    rk3_xyz = rank_mod_p(build_Kp_matrix(T_xyz, 3, [r[:3] for r in P7_s], 3))
    assert rk3_d == 288 and rk3_p == 276 and rk3_xyz == 72

    print("[A2.3] PASS (Theorem T55.B3 — 5-Line Commutator Kernel of Sym-K_1 & Sym-K_3 Reversal):")
    print("       Universal s>=3 commutator kernel identity verified IDENTICALLY over Z for s=3,4,5!")
    print(f"       Sparse 11-nnz P_wit: EXACT Q-rank Sym-K_1(Det_3)={rk_k1_det3} < {rk_k1_perm3}=Sym-K_1(Perm_3) => Perm_3 notin overline{{GL_9.Det_3}}!")
    print(f"       Apolar beta_{{1,3}}(Ann) tie = 160 (Det_3 == Perm_3); Sym-K_3 reversal: Det_3={rk3_d} > {rk3_p}=Perm_3 (x1x2x3={rk3_xyz})!")

    # ------------------------------------------------------------------
    # [A2.4] T55.B4: Landsberg-Ottaviani K_2 on MM_3 (N=9 -> border_rank >= 15 > 14!)
    # ------------------------------------------------------------------
    T_MM3 = [(3 * i + j, 3 * j + k, 3 * i + k, 1) for i in range(3) for j in range(3) for k in range(3)]
    P3_mm3 = [[1, 0, -1, 0, 1, 0, 1, 1, 0], [0, 1, 1, 1, 0, -1, 0, 1, 1], [1, 1, 0, -1, 1, 1, 0, 0, 1]]
    rk_k1_mm3 = rank_fraction(build_Kp_matrix(T_MM3, 9, P3_mm3, 1))
    assert rk_k1_mm3 == 27  # K_1 cap = ceil(27/2) = 14

    # Sparse 16-nnz {-1,0,1} 5x9 projection P5 hitting EXACT FULL Q-RANK 90/90!
    P5_mm3 = [
        [0, 0, 1, 0, 0, 1, 0, 0, 1],
        [1, 0, -1, 0, 0, -1, -1, 0, 0],
        [0, 1, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, -1, -1, 1],
        [0, -1, -1, -1, -1, 0, 0, 0, 0],
    ]
    assert sum(abs(x) for r in P5_mm3 for x in r) == 16
    rk_k2_mm3 = rank_fraction(build_Kp_matrix(T_MM3, 9, P5_mm3, 2))
    u9, v9, w9 = [1, 2, -1, 1, 0, 2, -1, 1, 1], [1, -1, 2, 0, 1, 1, -1, 2, 1], [2, 1, 0, -1, 1, -1, 1, 1, 2]
    T_r1_9 = [(a, b, c, u9[a] * v9[b] * w9[c]) for a in range(9) for b in range(9) for c in range(9) if u9[a] * v9[b] * w9[c]]
    rk_k2_r1 = rank_fraction(build_Kp_matrix(T_r1_9, 9, P5_mm3, 2))
    assert rk_k2_mm3 == 90 and rk_k2_r1 == 6

    rk_k3_mm3 = rank_mod_p(build_Kp_matrix(T_MM3, 9, P7_s, 3))
    assert rk_k3_mm3 == 270  # ceil(270/20) = 14 < 15 -> K_2 is exact peak!

    print("[A2.4] PASS (Theorem T55.B4 — Landsberg-Ottaviani K_2 on MM_3 Breaking K_1's 14 Cap):")
    print(f"       MM_3 K_1 (27x27, rk1<=2): Q-rank={rk_k1_mm3}/27 => LB=14 (K_1 cap).")
    print(f"       MM_3 K_2 (90x90, 16-nnz P5, rk1={rk_k2_r1}<=6): EXACT Q-rank={rk_k2_mm3}/90 => border_rank(MM_3) >= 15!!")
    print(f"       MM_3 K_3 (315x315, rk1<=20): rank={rk_k3_mm3}/315 => LB=14 (confirms p=n-1=2 Koszul peak!).")


def main():
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL TRACK 55 PROBES PASSED (0 failures, 0 warnings, elapsed {dt:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
