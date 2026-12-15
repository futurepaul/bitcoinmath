#!/usr/bin/env python3
"""
Alien Hunter #11B — Door 2 Raid Deterministic Verification Suite (Zero External Dependencies)
Pinned to CPU Core 3: taskset -c 3 python3 -W error -B probe_alien11b.py

Verifies with exact rational / finite-field arithmetic (zero floating-point trust):
  1A. Complete 222-orbit (65,536-predicate) NC^0_4 census & full 29-orbit (6,592-predicate)
      anatomy: ANF, algebraic degree, resiliency, exact AI = 2 (and AI = 1 subset of UAC U PTF_2),
      exact AL16 rational degree e in {2, 3}, exact 3-parity 3-plane correction (0x1683, 0x16ad),
      4-way equivalence for {0x1681, 0x168b, 0x19e1}, asymmetric (Q0, Q1) Farkas obstruction,
      zero 1-shared-var pair-gate linear annihilators, and PTF-3 optimal L1 / cubic L3 norms.
  1B. Exact 18-vs-11 Linear-Offset Quadratic Dichotomy:
      - 18 one-wise-uniform orbits (4,064 funcs): exact 1-wise-uniform Farkas duals
        (Markov Tree-Gluing Multi-Gate Degree-2 Barrier);
      - 11 non-1-wise-uniform orbits (2,528 funcs): exact rational (Q, L) certificates
        (7 single-pin orbits = 1,504 funcs -> 92.24% polarity-balanced linear AVOID;
         4 multi-pin orbits = 1,024 funcs -> 93.80% global-LP near-linear AVOID);
      - Live exhaustive (0/1024 hits + exact Q-LDL^T) tests on 0x06f9, 0x0369, 0x1689, 0x168b, 0x16e9.
  2A. Exact Power-Barrier Phi_{D,p} Averaging Inequality stress verification + exact pure-Q
      closed-form schedule verification for 100% of NC^0_4 (worst-case O(m^{3/2} (log m)^{3/2})
      and bounded-co-degree O(m^{3/2} log m)).
  2B. Live Pure-Q Kikuchi AVOID:
      - 100% ZERO-FLOAT end-to-end Fraction run on 0x1be4 (m=8, N=60 < m^2=64, 0/256 hits);
      - Exact Q-LDL^T + exhaustive 0/2^m checks at m=8, 12 across 0x1be4, 0x1ee1, 0x169a, 0x1681;
      - Sub-m^2 Exact Q-Congruence-Gershgorin (U_q R_q U_q^T) certifications at m=16, 20.
  2C. Exact 2-Cycle Bent-Quadratic Separation between 0x1ee1 (PTF_2 L=7 -> zero-log O(m^{3/2}))
      and 0x1be4 (C_2 has deg_+- = 3!), plus live 2-cycle AVOID on Goldreich P4 (m=10, 0/1024 hits).
  3.  Complete Siegenthaler (deg, resiliency) census across all 65,536 predicates, exact 4 nonlinear
      1-resilient orbits (2 in PTF_2, 2 in hard core), and exact rational de Casteljau Bernstein
      positivity proofs (<= 7 leaves) breaking all 27*16 = 432 unsigned non-1-resilient variants
      (6,448 / 6,592 survivors) as demi-bit generators at linear stretch N = O(m).
"""

import ast
from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import math
from pathlib import Path
import random
import time

MASK = 0xFFFF
POINTS = tuple(range(16))


# ==============================================================================
# Shared Exact Boolean, Rational Simplex, Polynomial, and Matrix Utilities
# ==============================================================================

def anf4(tt):
    a = [(tt >> i) & 1 for i in range(16)]
    for b in range(4):
        step = 1 << b
        for i in range(16):
            if i & step:
                a[i] ^= a[i ^ step]
    return a


def anf_str(tt):
    a = anf4(tt)
    terms = []
    for m in range(16):
        if a[m]:
            terms.append("1" if m == 0 else "".join(f"x{i}" for i in range(4) if (m >> i) & 1))
    return " + ".join(terms) if terms else "0"


def alg_deg4(tt):
    a = anf4(tt)
    return max((m.bit_count() for m in range(16) if a[m]), default=0)


def walsh4(tt):
    w = [1 - 2 * ((tt >> i) & 1) for i in range(16)]
    for b in range(4):
        step = 1 << b
        for i in range(0, 16, 2 * step):
            for j in range(step):
                u, v = w[i + j], w[i + j + step]
                w[i + j] = u + v
                w[i + j + step] = u - v
    return w


def resiliency4(tt):
    w = walsh4(tt)
    if w[0] != 0:
        return -1
    t = 0
    for k in range(1, 5):
        if all(w[m] == 0 for m in range(16) if m.bit_count() == k):
            t = k
        else:
            break
    return t


def eval_monoms_k(k, max_d):
    monoms = []
    for d in range(max_d + 1):
        monoms.extend(itertools.combinations(range(k), d))
    rows = []
    for x in range(1 << k):
        z = [1 - 2 * ((x >> i) & 1) for i in range(k)]
        rows.append([math.prod(z[i] for i in S) if S else 1 for S in monoms])
    return monoms, rows


def simplex_feasible_eq(A_eq, b_eq):
    """Exact rational Phase-I Simplex: find x >= 0 with A_eq * x = b_eq."""
    m = len(A_eq)
    n = len(A_eq[0])
    tab = []
    for r in range(m):
        sgn = Fraction(1) if b_eq[r] >= 0 else Fraction(-1)
        row = [sgn * A_eq[r][c] for c in range(n)] + [Fraction(0)] * m + [sgn * b_eq[r]]
        row[n + r] = Fraction(1)
        tab.append(row)
    obj = [Fraction(0)] * (n + m + 1)
    for r in range(m):
        for c in range(n + m + 1):
            obj[c] -= tab[r][c]
    for r in range(m):
        obj[n + r] = Fraction(0)
    basis = [n + r for r in range(m)]
    while True:
        enter = next((c for c in range(n + m) if obj[c] < 0), -1)
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            val = tab[r][enter]
            if val > 0:
                ratio = tab[r][n + m] / val
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[r] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = r
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        for r in range(m):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(n + m + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[c] - fac * tab[leave][c] for c in range(n + m + 1)]
        basis[leave] = enter
    if -obj[n + m] == 0:
        x = [Fraction(0)] * n
        for r in range(m):
            if basis[r] < n:
                x[basis[r]] = tab[r][n + m]
        return True, x
    return False, None


def exact_ptf_simplex_k(k, tt_bits, X_mat, minimize_l1=False):
    """Exact rational PTF Simplex on k variables (primal or Farkas dual)."""
    n = 1 << k
    d = len(X_mat[0])
    s = [1 - 2 * b for b in tt_bits]
    if not minimize_l1:
        A_eq = [[Fraction(1)] * n] + [[Fraction(s[x] * X_mat[x][j]) for x in range(n)] for j in range(d)]
        b_eq = [Fraction(1)] + [Fraction(0)] * d
        has_dual, mu = simplex_feasible_eq(A_eq, b_eq)
        if has_dual:
            assert sum(mu) == 1 and all(v >= 0 for v in mu)
            for j in range(d):
                assert sum(mu[x] * s[x] * X_mat[x][j] for x in range(n)) == 0
            return False, mu, None
        return True, None, None

    n_orig = 2 * d + n
    tot_v = n_orig + n
    tab = []
    for x in range(n):
        row = [Fraction(0)] * (tot_v + 1)
        for j in range(d):
            val = Fraction(s[x] * X_mat[x][j])
            row[j] = val
            row[d + j] = -val
        row[2 * d + x] = Fraction(-1)
        row[n_orig + x] = Fraction(1)
        row[tot_v] = Fraction(1)
        tab.append(row)
    basis = [n_orig + x for x in range(n)]

    def solve_phase(cost, n_cols):
        obj = cost[:] + [Fraction(0)]
        for r in range(n):
            cb = cost[basis[r]]
            if cb != 0:
                for c in range(tot_v + 1):
                    obj[c] -= cb * tab[r][c]
        while True:
            enter = next((c for c in range(n_cols) if obj[c] < 0), -1)
            if enter == -1:
                break
            leave = -1
            best_ratio = None
            for r in range(n):
                val = tab[r][enter]
                if val > 0:
                    ratio = tab[r][tot_v] / val
                    if best_ratio is None or ratio < best_ratio or (
                        ratio == best_ratio and basis[r] < basis[leave]
                    ):
                        best_ratio = ratio
                        leave = r
            piv = tab[leave][enter]
            tab[leave] = [v / piv for v in tab[leave]]
            for r in range(n):
                if r != leave and tab[r][enter] != 0:
                    fac = tab[r][enter]
                    tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(tot_v + 1)]
            if obj[enter] != 0:
                fac = obj[enter]
                obj = [obj[c] - fac * tab[leave][c] for c in range(tot_v + 1)]
            basis[leave] = enter
        return -obj[tot_v]

    if solve_phase([Fraction(0)] * n_orig + [Fraction(1)] * n, tot_v) != 0:
        return exact_ptf_simplex_k(k, tt_bits, X_mat, minimize_l1=False)
    for r in range(n):
        if basis[r] >= n_orig:
            for c in range(n_orig):
                if tab[r][c] != 0:
                    piv = tab[r][c]
                    tab[r] = [v / piv for v in tab[r]]
                    for rr in range(n):
                        if rr != r and tab[rr][c] != 0:
                            fac = tab[rr][c]
                            tab[rr] = [tab[rr][j] - fac * tab[r][j] for j in range(tot_v + 1)]
                    basis[r] = c
                    break
    solve_phase([Fraction(1)] * (2 * d) + [Fraction(0)] * (2 * n), n_orig)
    vals = [Fraction(0)] * n_orig
    for r in range(n):
        if basis[r] < n_orig:
            vals[basis[r]] = tab[r][tot_v]
    w = [vals[j] - vals[d + j] for j in range(d)]
    for x in range(n):
        assert s[x] * sum(w[j] * X_mat[x][j] for j in range(d)) >= 1
    return True, w, sum(abs(v) for v in w)


def solve_linear_offset_ql(tt, X_D2):
    """Exact rational Simplex: find deg<=2 Q and linear L(z)=sum beta_k z_k with (-1)^f Q + L >= 1."""
    dQ = 11
    dL = 4
    d = dQ + dL
    n = 16
    s = [1 - 2 * ((tt >> x) & 1) for x in range(n)]
    n_orig = 2 * d + n
    tot_v = n_orig + n
    tab = []
    for x in range(n):
        row = [Fraction(0)] * (tot_v + 1)
        for j in range(dQ):
            val = Fraction(s[x] * X_D2[x][j])
            row[j] = val
            row[d + j] = -val
        for k in range(dL):
            val = Fraction(X_D2[x][1 + k])
            row[dQ + k] = val
            row[d + dQ + k] = -val
        row[2 * d + x] = Fraction(-1)
        row[n_orig + x] = Fraction(1)
        row[tot_v] = Fraction(1)
        tab.append(row)
    basis = [n_orig + x for x in range(n)]

    def solve_phase(cost, n_cols):
        obj = cost[:] + [Fraction(0)]
        for r in range(n):
            cb = cost[basis[r]]
            if cb != 0:
                for c in range(tot_v + 1):
                    obj[c] -= cb * tab[r][c]
        while True:
            enter = next((c for c in range(n_cols) if obj[c] < 0), -1)
            if enter == -1:
                break
            leave = -1
            best_ratio = None
            for r in range(n):
                val = tab[r][enter]
                if val > 0:
                    ratio = tab[r][tot_v] / val
                    if best_ratio is None or ratio < best_ratio or (
                        ratio == best_ratio and basis[r] < basis[leave]
                    ):
                        best_ratio = ratio
                        leave = r
            piv = tab[leave][enter]
            tab[leave] = [v / piv for v in tab[leave]]
            for r in range(n):
                if r != leave and tab[r][enter] != 0:
                    fac = tab[r][enter]
                    tab[r] = [tab[r][c] - fac * tab[leave][c] for c in range(tot_v + 1)]
            if obj[enter] != 0:
                fac = obj[enter]
                obj = [obj[c] - fac * tab[leave][c] for c in range(tot_v + 1)]
            basis[leave] = enter
        return -obj[tot_v]

    if solve_phase([Fraction(0)] * n_orig + [Fraction(1)] * n, tot_v) != 0:
        return False, None, None
    for r in range(n):
        if basis[r] >= n_orig:
            for c in range(n_orig):
                if tab[r][c] != 0:
                    piv = tab[r][c]
                    tab[r] = [v / piv for v in tab[r]]
                    for rr in range(n):
                        if rr != r and tab[rr][c] != 0:
                            fac = tab[rr][c]
                            tab[rr] = [tab[rr][k] - fac * tab[r][k] for k in range(tot_v + 1)]
                    basis[r] = c
                    break
    c2 = [Fraction(0)] * tot_v
    for j in range(dQ):
        c2[j] = Fraction(1)
        c2[d + j] = Fraction(1)
    for k in range(dL):
        c2[dQ + k] = Fraction(100)
        c2[d + dQ + k] = Fraction(100)
    solve_phase(c2, n_orig)
    vals = [Fraction(0)] * n_orig
    for r in range(n):
        if basis[r] < n_orig:
            vals[basis[r]] = tab[r][tot_v]
    q = [vals[j] - vals[d + j] for j in range(dQ)]
    l = [vals[dQ + k] - vals[d + dQ + k] for k in range(dL)]
    for x in range(n):
        assert s[x] * sum(q[j] * X_D2[x][j] for j in range(dQ)) + sum(
            l[k] * X_D2[x][1 + k] for k in range(dL)
        ) >= 1
    return True, q, l


def f2_rank(rows):
    pivs = {}
    for r in rows:
        while r:
            lsb = r & -r
            col = lsb.bit_length() - 1
            if col in pivs:
                r ^= pivs[col]
            else:
                pivs[col] = r
                break
    return len(pivs)


def exact_ai4(tt):
    for d in range(1, 5):
        monoms = [m for m in range(16) if m.bit_count() <= d]
        for bit in (1, 0):
            pts = [x for x in range(16) if ((tt >> x) & 1) == bit]
            rows = [sum((1 << j) for j, m in enumerate(monoms) if (x & m) == m) for x in pts]
            if f2_rank(rows) < len(monoms):
                return d
    return 4


def ann2_dims_f2(tt):
    monoms = [m for m in range(16) if m.bit_count() <= 2]
    res = []
    for bit in (0, 1):
        pts = [x for x in range(16) if ((tt >> x) & 1) == bit]
        rows = [sum((1 << j) for j, m in enumerate(monoms) if (x & m) == m) for x in pts]
        res.append(len(monoms) - f2_rank(rows))
    return res[0], res[1]


def al16_rational_degree(tt):
    for e in range(1, 6):
        monA = [m for m in range(16) if m.bit_count() <= e]
        monB = [m for m in range(16) if m.bit_count() <= e - 1]
        nvars = len(monA) + len(monB)
        rows = []
        for x in range(16):
            r = sum((1 << j) for j, m in enumerate(monA) if (x & m) == m)
            if (tt >> x) & 1:
                r |= sum((1 << (len(monA) + j)) for j, m in enumerate(monB) if (x & m) == m)
            rows.append(r)
        rk = f2_rank(rows)
        if rk < nvars:
            return e, nvars - rk
    return 5, 0


def count_3par_and_aff_3planes(tt):
    par3, aff3 = 0, 0
    for a in range(1, 16):
        for b in (0, 1):
            pts = [x for x in range(16) if ((a & x).bit_count() & 1) == b]
            # Check exact 3-parity orthogonality to all deg<=2 Walsh chars
            is_3p = True
            for m in range(16):
                if m.bit_count() <= 2:
                    if sum(1 - 2 * (((tt >> x) & 1) ^ ((m & x).bit_count() & 1)) for x in pts) != 0:
                        is_3p = False
                        break
            if is_3p:
                par3 += 1
            # Check general affinity on the 3-plane
            p0 = pts[0]
            V = [x ^ p0 for x in pts if x != p0]
            basis = []
            for v in V:
                u = v
                for bv in basis:
                    if (u ^ bv) < u:
                        u ^= bv
                if u:
                    basis.append(v)
                    if len(basis) == 3:
                        break
            f0 = (tt >> p0) & 1
            cs = [((tt >> (p0 ^ bv)) & 1) ^ f0 for bv in basis]
            ok_aff = True
            for mask in range(8):
                pt = p0
                pred = f0
                for k in range(3):
                    if (mask >> k) & 1:
                        pt ^= basis[k]
                        pred ^= cs[k]
                if ((tt >> pt) & 1) != pred:
                    ok_aff = False
                    break
            if ok_aff:
                aff3 += 1
    return par3, aff3


def pair_gate_lin_ann_count(tt):
    cnt = 0
    for s1 in range(4):
        o1 = [k for k in range(4) if k != s1]
        for s2 in range(4):
            o2 = [k for k in range(4) if k != s2]
            for y1 in (0, 1):
                for y2 in (0, 1):
                    pts = []
                    for u in range(128):
                        v = u & 1
                        in1 = (
                            (v << s1)
                            | (((u >> 1) & 1) << o1[0])
                            | (((u >> 2) & 1) << o1[1])
                            | (((u >> 3) & 1) << o1[2])
                        )
                        if ((tt >> in1) & 1) != y1:
                            continue
                        in2 = (
                            (v << s2)
                            | (((u >> 4) & 1) << o2[0])
                            | (((u >> 5) & 1) << o2[1])
                            | (((u >> 6) & 1) << o2[2])
                        )
                        if ((tt >> in2) & 1) != y2:
                            continue
                        pts.append(u)
                    if not pts or f2_rank([p ^ pts[0] for p in pts[1:]]) < 7:
                        cnt += 1
    return cnt


def is_pd_rational_ldlt(M):
    """Exact rational LDL^T positive-definiteness check over Fraction (zero square roots)."""
    n = len(M)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        s = M[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        if s <= 0:
            return False
        D[i] = s
        L[i][i] = Fraction(1)
        for j in range(i + 1, n):
            L[j][i] = (M[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
    return True


def certify_pd_congruence_rational(R_q, scale_bits=24):
    """
    Exact integer Congruence-Gershgorin PD certificate:
    Constructs unit lower-triangular U_q (det = 1) and checks exact integer strict
    diagonal dominance of S_int = U_int * R_int * U_int^T! Zero floating-point trust.
    """
    n = len(R_q)
    Rf = [[float(R_q[i][j]) for j in range(n)] for i in range(n)]
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    for i in range(n):
        s = Rf[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        if s <= 1e-12:
            return False, 0.0
        D[i] = s
        L[i][i] = 1.0
        inv_s = 1.0 / s
        for j in range(i + 1, n):
            L[j][i] = (Rf[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) * inv_s
    U = [[0.0] * n for _ in range(n)]
    for i in range(n):
        U[i][i] = 1.0
        for j in range(i):
            U[i][j] = -sum(L[i][k] * U[k][j] for k in range(j, i))
    common_d = 1
    for i in range(n):
        for j in range(n):
            common_d = math.lcm(common_d, R_q[i][j].denominator)
    R_int = [[int(R_q[i][j] * common_d) for j in range(n)] for i in range(n)]
    B = 1 << scale_bits
    U_int = [
        [B if i == j else (int(round(U[i][j] * B)) if j < i else 0) for j in range(n)]
        for i in range(n)
    ]
    T = [[sum(U_int[i][k] * R_int[k][j] for k in range(i + 1)) for j in range(n)] for i in range(n)]
    min_ratio = None
    for i in range(n):
        diag_i = sum(T[i][k] * U_int[i][k] for k in range(i + 1))
        if diag_i <= 0:
            return False, 0.0
        off_i = sum(abs(sum(T[i][k] * U_int[j][k] for k in range(j + 1))) for j in range(n) if j != i)
        if diag_i <= off_i:
            return False, float(diag_i - off_i) / float(diag_i)
        ratio = float(diag_i - off_i) / float(diag_i)
        if min_ratio is None or ratio < min_ratio:
            min_ratio = ratio
    return True, min_ratio


def mat_inv_f(M):
    n = len(M)
    A = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-13:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv_pv = 1.0 / A[col][col]
        rc = A[col]
        for c in range(col, 2 * n):
            rc[c] *= inv_pv
        for r in range(n):
            if r != col and A[r][col] != 0.0:
                fac = A[r][col]
                rr = A[r]
                for c in range(col, 2 * n):
                    rr[c] -= fac * rc[c]
    return [row[n:] for row in A]


def is_pd_f(M):
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    for i in range(n):
        s = M[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= 1e-11:
            return False
        D[i] = s
        inv_d = 1.0 / s
        for j in range(i + 1, n):
            t = M[j][i]
            for k in range(i):
                t -= L[j][k] * L[i][k] * D[k]
            L[j][i] = t * inv_d
    return True


def phi_d2_fast(R, D_diag):
    if not is_pd_f(R):
        return None
    Rinv = mat_inv_f(R)
    if Rinv is None:
        return None
    n = len(R)
    tot = 0.0
    for i in range(n):
        di = D_diag[i]
        ri = Rinv[i]
        for j in range(n):
            tot += di * D_diag[j] * ri[j] * ri[j]
    return tot


def build_q_entries_frac(q_poly, vs, negs, scale=Fraction(1)):
    sgn = [1 - 2 * ng for ng in negs]
    acc = defaultdict(Fraction)
    if q_poly[0] != 0:
        acc[(0, 0)] += scale * q_poly[0]
    for a in range(4):
        ca = q_poly[1 + a] * sgn[a]
        if ca != 0:
            u = vs[a] + 1
            acc[(0, u)] += scale * ca / 2
            acc[(u, 0)] += scale * ca / 2
    idx = 5
    for a in range(4):
        for b in range(a + 1, 4):
            cab = q_poly[idx] * sgn[a] * sgn[b]
            if cab != 0:
                u, v = vs[a] + 1, vs[b] + 1
                if u == v:
                    acc[(0, 0)] += scale * cab
                else:
                    acc[(u, v)] += scale * cab / 2
                    acc[(v, u)] += scale * cab / 2
            idx += 1
    return [(r, c, val) for (r, c), val in acc.items() if val != 0]


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(n)]


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def to_bernstein(coeffs, D):
    b = [Fraction(0)] * (D + 1)
    for j, cj in enumerate(coeffs):
        if cj == 0:
            continue
        denom = math.comb(D, j)
        for k in range(j, D + 1):
            b[k] += cj * Fraction(math.comb(k, j), denom)
    return b


def de_casteljau_split(b):
    D = len(b) - 1
    tri = [b[:]]
    for r in range(1, D + 1):
        prev = tri[-1]
        tri.append([(prev[i] + prev[i + 1]) / 2 for i in range(D + 1 - r)])
    return [tri[r][0] for r in range(D + 1)], [tri[D - r][r] for r in range(D + 1)]


def certify_positive_bernstein(coeffs, D=8, max_depth=12):
    """Exact rational de Casteljau dyadic subdivision proof that poly(a) >= min_lb > 0 on [0, 1]."""
    stack = [(to_bernstein(coeffs, D), 0)]
    min_lb = None
    leaves = 0
    while stack:
        b, depth = stack.pop()
        mb = min(b)
        if mb > 0:
            leaves += 1
            if min_lb is None or mb < min_lb:
                min_lb = mb
        else:
            if depth >= max_depth:
                return False, None, leaves
            left, right = de_casteljau_split(b)
            stack.append((right, depth + 1))
            stack.append((left, depth + 1))
    return True, min_lb, leaves


# ==============================================================================
# PROBE 1: Complete 29-Orbit Anatomy & Linear-Offset Quadratic Escapes (1A & 1B)
# ==============================================================================

def run_probe1():
    print("=" * 78)
    print("PROBE 1: Complete 29-Orbit NC^0_4 Census & Linear-Offset Escapes (1A & 1B)")
    print("=" * 78)

    # Precompute all 30 affine 3-planes and 14 sub-2-planes for UAC
    hp_splits = []
    for a in range(1, 16):
        for b in (0, 1):
            A_mask = sum(1 << x for x in POINTS if ((a & x).bit_count() & 1) == b)
            sub2 = []
            seen = set()
            for c in range(1, 16):
                if c == a:
                    continue
                m0 = sum(1 << x for x in POINTS if ((A_mask >> x) & 1) and ((c & x).bit_count() & 1) == 0)
                m1 = A_mask ^ m0
                if m0 not in seen:
                    seen.add(m0)
                    seen.add(m1)
                    sub2.extend([m0, m1])
            assert len(sub2) == 14
            hp_splits.append((A_mask, tuple(sub2)))
    all_3planes = tuple(m for m, _ in hp_splits)

    def is_uac(tt):
        f1 = tt
        f0 = (~tt) & MASK
        if not any((f1 & ~m) == 0 or (f0 & ~m) == 0 for m in all_3planes):
            return False
        return all(any(((f1 & A) & ~s) == 0 or ((f0 & A) & ~s) == 0 for s in sub2) for A, sub2 in hp_splits)

    perms = list(itertools.permutations(range(4)))
    input_syms = [
        tuple(sum((((x >> p[i]) & 1) ^ ((neg >> i) & 1)) << i for i in range(4)) for x in POINTS)
        for p in perms
        for neg in range(16)
    ]

    def apply_sym(tt, lut):
        return sum((1 << x) for x in POINTS if (tt >> lut[x]) & 1)

    visited = bytearray(65536)
    npn_classes = []
    for tt in range(65536):
        if visited[tt]:
            continue
        orbit = set()
        for lut in input_syms:
            t1 = apply_sym(tt, lut)
            orbit.add(t1)
            orbit.add((~t1) & MASK)
        for t in orbit:
            visited[t] = 1
        npn_classes.append((min(orbit), len(orbit)))
    assert len(npn_classes) == 222 and sum(s for _, s in npn_classes) == 65536

    _, X_D2 = eval_monoms_k(4, 2)
    _, X_D3 = eval_monoms_k(4, 3)

    uac_cnt, uac_sz = 0, 0
    ptf2_cnt, ptf2_sz = 0, 0
    cov_cnt, cov_sz = 0, 0
    ai1_cov, ai1_surv = 0, 0
    surv = []
    ptf3_data = {}

    for rep, sz in npn_classes:
        bits = [(rep >> x) & 1 for x in POINTS]
        u = is_uac(rep)
        p2, mu2, _ = exact_ptf_simplex_k(4, bits, X_D2, minimize_l1=False)
        if u:
            uac_cnt += 1
            uac_sz += sz
        if p2:
            ptf2_cnt += 1
            ptf2_sz += sz
        has_ai1 = any((rep & ~m) == 0 or (((~rep) & MASK) & ~m) == 0 for m in all_3planes)
        if u or p2:
            cov_cnt += 1
            cov_sz += sz
            if has_ai1:
                ai1_cov += 1
        else:
            if has_ai1:
                ai1_surv += 1
            surv.append((rep, sz, mu2))
            ok3, w3, l1_3 = exact_ptf_simplex_k(4, bits, X_D3, minimize_l1=True)
            assert ok3
            ptf3_data[rep] = (w3, l1_3)

    assert (uac_cnt, uac_sz) == (52, 7224)
    assert (ptf2_cnt, ptf2_sz) == (181, 57574)
    assert (cov_cnt, cov_sz) == (193, 58944)
    assert len(surv) == 29 and sum(s for _, s, _ in surv) == 6592
    assert ai1_surv == 0 and ai1_cov > 0
    print(f"[1A] Reproduced exact Track 73 partition: UAC=52/7224, PTF2=181/57574, Union=193/58944 (89.94%), Survivors=29/6592 (10.06%).")
    print(f"     Verified ALL {ai1_cov} AI=1 NPN orbits lie inside UAC U PTF_2 (0 in survivors)!")

    # Verify all 221 non-4-parity NPN classes have PTF-3 (max L1 = 15 at 0x1669, max surv L1 = 7 at 0x0679)
    max_surv_l1 = max(v[1] for v in ptf3_data.values())
    max_surv_l3 = max(sum(abs(v[0][j]) for j in range(11, 15)) for v in ptf3_data.values())
    assert max_surv_l1 == 7 and max_surv_l3 == 3
    for rep, _ in npn_classes:
        if rep == 0x6996:
            ok3, _, _ = exact_ptf_simplex_k(4, [(rep >> x) & 1 for x in POINTS], X_D3, minimize_l1=False)
            assert not ok3
        elif rep not in ptf3_data:
            ok3, _, _ = exact_ptf_simplex_k(4, [(rep >> x) & 1 for x in POINTS], X_D3, minimize_l1=False)
            assert ok3

    # Detailed 29-orbit anatomy, 4-way AL16_e=3 equivalence, asymmetric Farkas dual, and 18-vs-11 split
    e3_orbits = []
    unif_orbits = []
    single_pin = []
    multi_pin = []
    ql_certs = {}

    print(f"     {'#':>2} {'Hex':>6} {'Sz':>4} {'Wt':>2} {'Dg':>2} {'Rs':>2} {'AI':>2} {'eAL':>3} {'3P':>2} {'a2':>5} {'L1':>4} {'L3':>4} {'1W':>3} {'ANF'}")
    for idx, (rep, sz, mu) in enumerate(surv, 1):
        # Asymmetric (Q0, Q1) Farkas dual verification: 2*mu0 and 2*mu1 match all deg<=2 moments!
        m0 = sum(mu[x] for x in POINTS if ((rep >> x) & 1) == 0)
        m1 = sum(mu[x] for x in POINTS if ((rep >> x) & 1) == 1)
        assert m0 == Fraction(1, 2) and m1 == Fraction(1, 2)
        for j in range(11):
            s0 = sum(mu[x] * X_D2[x][j] for x in POINTS if ((rep >> x) & 1) == 0)
            s1 = sum(mu[x] * X_D2[x][j] for x in POINTS if ((rep >> x) & 1) == 1)
            assert s0 == s1

        wt = rep.bit_count()
        dg = alg_deg4(rep)
        rs = resiliency4(rep)
        ai = exact_ai4(rep)
        assert ai == 2
        e_al, _ = al16_rational_degree(rep)
        par3, aff3 = count_3par_and_aff_3planes(rep)
        a20, a21 = ann2_dims_f2(rep)
        assert pair_gate_lin_ann_count(rep) == 0
        # Verify exact 4-way equivalence!
        assert (par3 == 0) == (aff3 == 0) == (e_al == 3) == (rep in (0x1681, 0x168b, 0x19e1))
        if e_al == 3:
            e3_orbits.append((rep, sz))

        # Check 1-wise-uniform Farkas dual vs (Q, L) certificate
        s_vec = [1 - 2 * ((rep >> x) & 1) for x in POINTS]
        A_u = [[Fraction(1)] * 16]
        A_u += [[Fraction(s_vec[x] * X_D2[x][j]) for x in POINTS] for j in range(11)]
        A_u += [[Fraction(X_D2[x][k]) for x in POINTS] for k in range(1, 5)]
        ok_u, mu_u = simplex_feasible_eq(A_u, [Fraction(1)] + [Fraction(0)] * 15)
        if ok_u:
            # Verify exact 1-wise uniformity of nu0=2*mu0 and nu1=2*mu1!
            for k in range(1, 5):
                assert sum(mu_u[x] * X_D2[x][k] for x in POINTS if ((rep >> x) & 1) == 0) == 0
                assert sum(mu_u[x] * X_D2[x][k] for x in POINTS if ((rep >> x) & 1) == 1) == 0
            unif_orbits.append((rep, sz))
            tag_1w = "YES"
        else:
            ok_ql, q_p, l_p = solve_linear_offset_ql(rep, X_D2)
            assert ok_ql
            ql_certs[rep] = (q_p, l_p)
            pins = sum(1 for v in l_p if v != 0)
            if pins == 1:
                single_pin.append((rep, sz))
                tag_1w = "1P"
            else:
                multi_pin.append((rep, sz))
                tag_1w = f"{pins}P"

        w3, l1_3 = ptf3_data[rep]
        l3 = sum(abs(w3[j]) for j in range(11, 15))
        print(
            f"     {idx:2d} 0x{rep:04x} {sz:4d} {wt:2d} {dg:2d} {rs:2d} {ai:2d} {e_al:3d} {par3:2d} {a20}/{a21:<2d} {str(l1_3):>4} {str(l3):>4} {tag_1w:>3} {anf_str(rep)}"
        )

    assert len(e3_orbits) == 3 and sum(s for _, s in e3_orbits) == 512
    assert len(unif_orbits) == 18 and sum(s for _, s in unif_orbits) == 4064
    assert len(single_pin) == 7 and sum(s for _, s in single_pin) == 1504
    assert len(multi_pin) == 4 and sum(s for _, s in multi_pin) == 1024
    print(f"[1A] Correction verified: 26/29 orbits (6,080 funcs, incl. 0x1683 & 0x16ad!) have 3-parity 3-planes & e_AL16=2;")
    print(f"     ONLY 3/29 orbits (512 funcs: 0x1681, 0x168b, 0x19e1, all 7_deg4_bent & unbalanced) have e_AL16=3 & 4D duals!")
    print(f"[1B] 18-vs-11 Split: 18 one-wise-uniform (4,064 funcs, Tree-Gluing Deg-2 Barrier) vs 11 Linear-Offset (2,528 funcs):")
    print(f"     Subfamily 11a (7 single-pin, 1,504 funcs) -> 60,448/65,536 = 92.24% polarity-balanced linear AVOID!")
    print(f"     Subfamily 11b (4 multi-pin,  1,024 funcs) -> 61,472/65,536 = 93.80% global-LP near-linear AVOID!")

    # Live Subfamily 11a & 11b verification (m=10, exhaustive 0/1024 hits + exact Q-LDL^T!)
    def verify_11a(rep, m, n_pairs, seed):
        q_poly, l_poly = ql_certs[rep]
        pin_slot = next(k for k in range(4) if l_poly[k] != 0)
        rng = random.Random(seed)
        pairs, super_entries = [], []
        for pi in range(n_pairs):
            v = pi % m
            vs1 = list(rng.sample([u for u in range(m) if u != v], 3))
            vs1.insert(pin_slot, v)
            vs2 = list(rng.sample([u for u in range(m) if u != v], 3))
            vs2.insert(pin_slot, v)
            n1 = [rng.randint(0, 1) for _ in range(4)]
            n2 = [rng.randint(0, 1) for _ in range(4)]
            n1[pin_slot], n2[pin_slot] = 0, 1
            pairs.append(((vs1, n1), (vs2, n2)))
            acc = defaultdict(Fraction)
            for r, c, val in build_q_entries_frac(q_poly, vs1, n1, Fraction(1, 2)):
                acc[(r, c)] += val
            for r, c, val in build_q_entries_frac(q_poly, vs2, n2, Fraction(1, 2)):
                acc[(r, c)] += val
            super_entries.append([(r, c, val) for (r, c), val in acc.items() if val != 0])
        d = m + 1
        D_diag = [Fraction(1)] * d
        for ent in super_entries:
            for r, _, val in ent:
                D_diag[r] += abs(val)
        u_frac = Fraction(19, 20) * n_pairs / sum(D_diag)
        Df = [float(v) for v in D_diag]
        R = [[float(u_frac) * Df[i] if i == j else 0.0 for j in range(d)] for i in range(d)]
        sigmas = []
        for ent in super_entries:
            ef = [(r, c, float(v)) for r, c, v in ent]
            bs, bp = None, None
            for sig in (1, -1):
                Rt = [row[:] for row in R]
                for r, c, v in ef:
                    Rt[r][c] -= sig * v
                ph = phi_d2_fast(Rt, Df)
                if ph is not None and (bp is None or ph < bp):
                    bp, bs = ph, sig
            assert bs is not None
            sigmas.append(bs)
            for r, c, v in ef:
                R[r][c] -= bs * v
        R_q = [[u_frac * D_diag[i] if i == j else Fraction(0) for j in range(d)] for i in range(d)]
        for sig, ent in zip(sigmas, super_entries):
            for r, c, val in ent:
                R_q[r][c] -= sig * val
        assert is_pd_rational_ldlt(R_q) and u_frac * sum(D_diag) < n_pairs
        hits = 0
        for x in range(1 << m):
            ok_h = True
            for sig, ((vs1, n1), (vs2, n2)) in zip(sigmas, pairs):
                yb = 0 if sig == 1 else 1
                in1 = sum(((((x >> vs1[k]) & 1) ^ n1[k]) << k) for k in range(4))
                in2 = sum(((((x >> vs2[k]) & 1) ^ n2[k]) << k) for k in range(4))
                if ((rep >> in1) & 1) != yb or ((rep >> in2) & 1) != yb:
                    ok_h = False
                    break
            if ok_h:
                hits += 1
        assert hits == 0
        return float(u_frac)

    def verify_11b(rep, m, n_blocks, seed):
        q_poly, l_poly = ql_certs[rep]
        pin_slots = [k for k in range(4) if l_poly[k] != 0]
        other_slots = [k for k in range(4) if l_poly[k] == 0]
        rng = random.Random(seed)
        gates = []
        for _ in range(n_blocks):
            for sign_flip in (0, 1):
                perm_slots = [list(range(m)) for _ in pin_slots]
                for ps in perm_slots:
                    rng.shuffle(ps)
                for idx_v in range(m):
                    vs = [0] * 4
                    used_v = set()
                    for si, slot in enumerate(pin_slots):
                        vv = perm_slots[si][idx_v]
                        vs[slot] = vv
                        used_v.add(vv)
                    picks = rng.sample([u for u in range(m) if u not in used_v], len(other_slots))
                    for slot, vv in zip(other_slots, picks):
                        vs[slot] = vv
                    negs = [rng.randint(0, 1) for _ in range(4)]
                    for slot in pin_slots:
                        negs[slot] = sign_flip
                    gates.append((vs, negs))
        l_sum = [Fraction(0)] * m
        for vs, negs in gates:
            for slot in pin_slots:
                l_sum[vs[slot]] += l_poly[slot] * (1 - 2 * negs[slot])
        assert all(v == 0 for v in l_sum)
        N = len(gates)
        entries_list = [build_q_entries_frac(q_poly, vs, negs) for vs, negs in gates]
        d = m + 1
        D_diag = [Fraction(1)] * d
        for ent in entries_list:
            for r, _, val in ent:
                D_diag[r] += abs(val)
        u_frac = Fraction(19, 20) * N / sum(D_diag)
        Df = [float(v) for v in D_diag]
        R = [[float(u_frac) * Df[i] if i == j else 0.0 for j in range(d)] for i in range(d)]
        sigmas = []
        for ent in entries_list:
            ef = [(r, c, float(v)) for r, c, v in ent]
            bs, bp = None, None
            for sig in (1, -1):
                Rt = [row[:] for row in R]
                for r, c, v in ef:
                    Rt[r][c] -= sig * v
                ph = phi_d2_fast(Rt, Df)
                if ph is not None and (bp is None or ph < bp):
                    bp, bs = ph, sig
            assert bs is not None
            sigmas.append(bs)
            for r, c, v in ef:
                R[r][c] -= bs * v
        R_q = [[u_frac * D_diag[i] if i == j else Fraction(0) for j in range(d)] for i in range(d)]
        for sig, ent in zip(sigmas, entries_list):
            for r, c, val in ent:
                R_q[r][c] -= sig * val
        assert is_pd_rational_ldlt(R_q) and u_frac * sum(D_diag) < N
        hits = 0
        for x in range(1 << m):
            ok_h = True
            for sig, (vs, negs) in zip(sigmas, gates):
                yb = 0 if sig == 1 else 1
                inp = sum(((((x >> vs[k]) & 1) ^ negs[k]) << k) for k in range(4))
                if ((rep >> inp) & 1) != yb:
                    ok_h = False
                    break
            if ok_h:
                hits += 1
        assert hits == 0
        return N, float(u_frac)

    for rep, npairs in [(0x06f9, 30), (0x0369, 80), (0x1689, 180)]:
        uf = verify_11a(rep, 10, npairs, 1100 + rep)
        print(f"     LIVE 11a [0x{rep:04x}] m=10, N={2*npairs:3d} ({npairs} pairs): EXACT Q-LDL^T PASS (u={uf:.4f}), HITS=0/1024!")
    for rep, nblk in [(0x168b, 16), (0x16e9, 6)]:
        N_tot, uf = verify_11b(rep, 10, nblk, 1200 + rep)
        print(f"     LIVE 11b [0x{rep:04x}] m=10, N={N_tot:3d} (global sum L_i=0): EXACT Q-LDL^T PASS (u={uf:.4f}), HITS=0/1024!")

    return npn_classes, surv, ptf3_data


# ==============================================================================
# PROBE 2: Pure-Q Phi_{D,p} Kikuchi AVOID & 2-Cycle Bent-Quad Separation
# ==============================================================================

def run_probe2(ptf3_data):
    print("\n" + "=" * 78)
    print("PROBE 2: Pure-Q Phi_{D,p} Kikuchi AVOID (100% NC^0_4) & 2-Cycle Separation")
    print("=" * 78)

    # 2A-0. Stress-verify Lemma 11B-2L (Non-Commutative Power-Barrier Averaging Inequality)
    def mmul_f(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mpow_f(A, p):
        n = len(A)
        res = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        base = A
        while p:
            if p & 1:
                res = mmul_f(res, base)
            p >>= 1
            if p:
                base = mmul_f(base, base)
        return res

    rng_l = random.Random(2026112)
    worst_lemma_ratio = 0.0
    for p_test in (2, 4, 6):
        for tr_idx in range(15):
            n_t = 4
            eigs = [10.0 ** rng_l.uniform(-1.5, 1.5) for _ in range(n_t)]
            R = [[eigs[i] if i == j else 0.0 for j in range(n_t)] for i in range(n_t)]
            R_half = [[math.sqrt(eigs[i]) if i == j else 0.0 for j in range(n_t)] for i in range(n_t)]
            if tr_idx < 5:
                X = [[0.0] * n_t for _ in range(n_t)]
                i0 = min(range(n_t), key=lambda i: eigs[i])
                i1 = max(range(n_t), key=lambda i: eigs[i])
                X[i0][i1] = X[i1][i0] = 1.0
                sn = 1.0
            else:
                G = [[rng_l.gauss(0.0, 1.0) for _ in range(n_t)] for _ in range(n_t)]
                X = [[0.5 * (G[i][j] + G[j][i]) for j in range(n_t)] for i in range(n_t)]
                xv = [1.0 / math.sqrt(n_t)] * n_t
                sn = 1.0
                for _ in range(25):
                    yv = [sum(X[i][j] * xv[j] for j in range(n_t)) for i in range(n_t)]
                    sn = math.sqrt(sum(v * v for v in yv))
                    xv = [v / sn for v in yv]
            eta = 1.0 / (2.0 * (p_test + 1))
            X = [[X[i][j] * eta / sn for j in range(n_t)] for i in range(n_t)]
            Delta = mmul_f(mmul_f(R_half, X), R_half)
            Rp = [[R[i][j] + Delta[i][j] for j in range(n_t)] for i in range(n_t)]
            Rm = [[R[i][j] - Delta[i][j] for j in range(n_t)] for i in range(n_t)]
            Rinv = mat_inv_f(R)
            lhs = 0.5 * (
                sum(mpow_f(mat_inv_f(Rm), p_test)[i][i] for i in range(n_t))
                + sum(mpow_f(mat_inv_f(Rp), p_test)[i][i] for i in range(n_t))
            ) - sum(mpow_f(Rinv, p_test)[i][i] for i in range(n_t))
            rhs = p_test * (p_test + 1) * sum(
                mmul_f(mmul_f(mpow_f(Rinv, p_test + 1), Delta), mmul_f(Rinv, Delta))[i][i] for i in range(n_t)
            )
            assert lhs <= rhs + 1e-12
            if rhs > 0:
                worst_lemma_ratio = max(worst_lemma_ratio, lhs / rhs)
    print(f"[2A] Lemma 11B-2L Power-Barrier Averaging check (p=2,4,6; ill-cond non-comm): max LHS/RHS = {worst_lemma_ratio:.4f} <= 1.0 [PASS]")

    # 2A. Exact closed-form rational schedule verification for Theorem 11B-2A (zero square roots!)
    def rat_sqrt_ub(x_frac):
        B = 10 ** 6
        target = x_frac * (B * B)
        a = math.isqrt(target.numerator // target.denominator)
        while Fraction(a * a) < target:
            a += 1
        s = Fraction(a, B)
        assert s * s >= x_frac
        return s

    L, L3 = 7, 3
    print("[2A] Theorem 11B-2A Exact Pure-Q Schedule (100% Worst-Case NC^0_4, L=7, L_3=3):")
    for m in [16, 64, 256, 1024, 4096]:
        dk = math.comb(m, 2)
        d_max_ub = m + 1 + dk
        p = 1
        while 3 ** p < 2 * d_max_ub:
            p += 1
        tau = 1152 * (p + 1) * L * ((1 + L) ** 2)
        u2 = Fraction(1, 2 * (1 + L))
        gamma_K = Fraction(48 * tau * (L3 ** 4), m)
        inv_gK = Fraction(1, 1) / gamma_K
        s = rat_sqrt_ub(inv_gK)
        uK = Fraction(12 * (p + 1)) * s
        lamK = Fraction(6 * (p + 1)) / (uK * gamma_K)
        assert lamK <= uK / 2
        assert (Fraction(6 * (p + 1)) / uK) ** 2 * inv_gK <= Fraction(1, 4)
        N_deg2 = 96 * (p + 1) * L * ((1 + L) ** 2) * (m + 1)
        tr_DK_ub = Fraction(48 * tau * (L3 ** 4) * m)
        N_kik = math.ceil(8 * ((1 + 2 * tau) * (L3 ** 2) * m + uK * tr_DK_ub)) + 1
        N_req = max(N_deg2, N_kik)
        d2_ub = min(d_max_ub, m + 1 + (12 * N_req) // tau)
        gamma_2 = Fraction(N_req, d2_ub)
        assert Fraction(12 * (p + 1) * L) / gamma_2 <= u2 * u2
        assert u2 * ((1 + L) * N_req) == Fraction(N_req, 2)
        assert 2 * N_req * ((1 + 2 * tau) * (L3 ** 2) * m + uK * tr_DK_ub) < Fraction(N_req * N_req, 4)
        print(
            f"     m={m:4d}: p={p:2d} (3^p>={2*d_max_ub}), tau={tau:7d}, N_req/(m^1.5 (ln m)^1.5) = {N_req / ((m**1.5)*(math.log(m)**1.5)):10.1f} [ALL Q-INEQS PASS]"
        )

    # Also check bounded-co-degree schedule (tau=2, L=2, L3=1 for 0x1be4 -> O(m^{3/2} log m)!)
    print("     Bounded-co-degree (tau=2, 0x1be4: L=2, L_3=1 -> O(m^1.5 log m)):")
    for m in [64, 256, 1024]:
        dk = math.comb(m, 2)
        p = 1
        while 3 ** p < 2 * dk:
            p += 1
        tau_b, Lb, L3b = 2, 2, 1
        gamma_K = Fraction(48 * tau_b * (L3b ** 4), m)
        s = rat_sqrt_ub(Fraction(1, 1) / gamma_K)
        uK = Fraction(12 * (p + 1)) * s
        tr_DK = Fraction(48 * tau_b * (L3b ** 4) * m)
        N_b = max(
            48 * (p + 1) * Lb * ((1 + Lb) ** 2) * (m + 1),
            math.ceil(8 * ((1 + 2 * tau_b) * (L3b ** 2) * m + uK * tr_DK)) + 1,
        )
        assert 2 * N_b * ((1 + 2 * tau_b) * (L3b ** 2) * m + uK * tr_DK) < Fraction(N_b * N_b, 4)
        print(f"     m={m:4d}: p={p:2d}, N_b={N_b:9d} | N_b/(m^1.5 ln m) = {N_b / ((m**1.5)*math.log(m)):6.1f} [PASS]")

    # Verify exact closed-form degree-3 Fourier identity for 0x1be4 (zero degree-4 term!)
    for x in POINTS:
        z = [1 - 2 * ((x >> i) & 1) for i in range(4)]
        val = Fraction(z[1] * z[3] + z[2] * z[3] + z[0] * z[1] * z[3] - z[0] * z[2] * z[3], 2)
        assert val == (1 - 2 * ((0x1be4 >> x) & 1))

    # 2B. Live Pure-Q Kikuchi AVOID: (i) 100% ZERO-FLOAT Fraction run at m=8 (0x1be4, N=60 < 64)
    print("\n[2B] Live Pure-Q Kikuchi AVOID Runs (Exact Q-LDL^T & Exact Q-Congruence-Gershgorin):")

    def run_kikuchi_live(tt_rep, m, N, seed, pure_fraction=False, exact_ldlt=True, exhaust=True):
        w_ptf3, _ = ptf3_data[tt_rep]
        rng = random.Random(seed)
        gates = [tuple(rng.sample(range(m), 4)) for _ in range(N)]
        d2 = m + 1
        pair_list = list(itertools.combinations(range(m), 2))
        pair_idx = {e: idx + 1 for idx, e in enumerate(pair_list)}
        dk = 1 + len(pair_list)

        def pair_id(u, v):
            return 0 if u == v else pair_idx[(u, v) if u < v else (v, u)]

        E2_list = []
        B2_diag = [Fraction(0)] * d2
        gate_cubs = []
        bucket_gates = defaultdict(list)
        for gi, vs in enumerate(gates):
            acc = defaultdict(Fraction)
            if w_ptf3[0] != 0:
                acc[(0, 0)] += w_ptf3[0]
            for a in range(4):
                if w_ptf3[1 + a] != 0:
                    u = vs[a] + 1
                    acc[(0, u)] += w_ptf3[1 + a] / 2
                    acc[(u, 0)] += w_ptf3[1 + a] / 2
            idx = 5
            for a in range(4):
                for b in range(a + 1, 4):
                    if w_ptf3[idx] != 0:
                        u, v = vs[a] + 1, vs[b] + 1
                        acc[(u, v)] += w_ptf3[idx] / 2
                        acc[(v, u)] += w_ptf3[idx] / 2
                    idx += 1
            E2_list.append(list(acc.items()))
            for (r, _), val in acc.items():
                B2_diag[r] += abs(val)
            cub_by_v = defaultdict(list)
            for j, triple in enumerate(itertools.combinations(range(4), 3)):
                coeff = w_ptf3[11 + j]
                if coeff != 0:
                    tri = sorted(vs[k] for k in triple)
                    pick = (gi + j) % 3
                    v = tri[pick]
                    rem = [u for iu, u in enumerate(tri) if iu != pick]
                    cub_by_v[v].append((rem[0], rem[1], coeff))
            gate_cubs.append(cub_by_v)
            for v in cub_by_v:
                bucket_gates[v].append(gi)

        kv = {v: len(gs) for v, gs in bucket_gates.items()}
        sum_kv = sum(kv.values())
        diag_const = Fraction(0)
        K_fixed = defaultdict(Fraction)
        for v, gs in bucket_gates.items():
            inv_kv = Fraction(1, kv[v])
            for g1 in gs:
                terms = gate_cubs[g1][v]
                for _, _, w1 in terms:
                    diag_const += w1 * w1 * inv_kv
                for i1 in range(len(terms)):
                    a1, b1, w1 = terms[i1]
                    for i2 in range(i1 + 1, len(terms)):
                        a2, b2, w2 = terms[i2]
                        p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                        val = w1 * w2 * inv_kv
                        if p1 == p2:
                            K_fixed[(p1, p1)] += 2 * val
                        else:
                            K_fixed[(p1, p2)] += val
                            K_fixed[(p2, p1)] += val

        K_row_l1 = [Fraction(0)] * dk
        for (p1, _), val in K_fixed.items():
            K_row_l1[p1] += abs(val)
        for v, gs in bucket_gates.items():
            inv_kv = Fraction(1, kv[v])
            for i1 in range(len(gs)):
                for i2 in range(i1 + 1, len(gs)):
                    for a1, b1, w1 in gate_cubs[gs[i1]][v]:
                        for a2, b2, w2 in gate_cubs[gs[i2]][v]:
                            p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                            wt = abs(w1 * w2) * inv_kv
                            if p1 == p2:
                                K_row_l1[p1] += 2 * wt
                            else:
                                K_row_l1[p1] += wt
                                K_row_l1[p2] += wt

        D2_diag = [Fraction(1) + B2_diag[i] for i in range(d2)]
        tr_D2 = sum(D2_diag)
        gamma_k = max(Fraction(1, m), sum(K_row_l1) / dk)
        DK_diag = [gamma_k + K_row_l1[i] for i in range(dk)]
        tr_DK = sum(DK_diag)
        l2_norm = sum(abs(w_ptf3[j]) for j in range(11))
        l3_norm = sum(abs(w_ptf3[j]) for j in range(11, 15))
        alpha = max(Fraction(1, 5), min(Fraction(4, 5), Fraction(l2_norm, l2_norm + 2 * l3_norm)))
        beta = Fraction(19, 20) - alpha
        u2_frac = alpha * N / tr_D2
        uK_frac = ((beta * N) ** 2 / sum_kv - diag_const) / tr_DK
        assert uK_frac > 0

        sigmas = [0] * N
        prev_in_bucket = defaultdict(list)
        if pure_fraction:
            inv_D2 = [Fraction(1) / v for v in D2_diag]
            inv_DK = [Fraction(1) / v for v in DK_diag]
            E2_cur = [[Fraction(0)] * d2 for _ in range(d2)]
            K_cur = [[Fraction(0)] * dk for _ in range(dk)]
            for (p1, p2), val in K_fixed.items():
                K_cur[p1][p2] = val
            w2_sc = Fraction(1) / (u2_frac * u2_frac)
            wK_sc = Fraction(1) / (uK_frac * uK_frac)
            for t in range(N):
                delta_k = defaultdict(Fraction)
                for v, terms_t in gate_cubs[t].items():
                    inv_kv = Fraction(1, kv[v])
                    for prev_g in prev_in_bucket[v]:
                        sp = sigmas[prev_g]
                        for a1, b1, w1 in gate_cubs[prev_g][v]:
                            for a2, b2, w2 in terms_t:
                                p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                                val = sp * w1 * w2 * inv_kv
                                if p1 == p2:
                                    delta_k[(p1, p1)] += 2 * val
                                else:
                                    delta_k[(p1, p2)] += val
                                    delta_k[(p2, p1)] += val
                in2 = sum(inv_D2[r] * inv_D2[c] * E2_cur[r][c] * val for (r, c), val in E2_list[t])
                inK = sum(inv_DK[r] * inv_DK[c] * K_cur[r][c] * val for (r, c), val in delta_k.items())
                sig = -1 if (w2_sc * in2 + wK_sc * inK) > 0 else 1
                sigmas[t] = sig
                for (r, c), val in E2_list[t]:
                    E2_cur[r][c] += sig * val
                for (r, c), val in delta_k.items():
                    K_cur[r][c] += sig * val
                for v in gate_cubs[t]:
                    prev_in_bucket[v].append(t)
        elif dk <= 70:
            D2_f = [float(v) for v in D2_diag]
            DK_f = [float(v) for v in DK_diag]
            R2 = [[float(u2_frac) * D2_f[i] if i == j else 0.0 for j in range(d2)] for i in range(d2)]
            RK = [[float(uK_frac) * DK_f[i] if i == j else 0.0 for j in range(dk)] for i in range(dk)]
            for (p1, p2), val in K_fixed.items():
                RK[p1][p2] -= float(val)
            P2_0 = phi_d2_fast(R2, D2_f)
            PK_0 = phi_d2_fast(RK, DK_f)
            for t in range(N):
                delta_k = defaultdict(float)
                for v, terms_t in gate_cubs[t].items():
                    inv_kv = 1.0 / kv[v]
                    for prev_g in prev_in_bucket[v]:
                        sp = sigmas[prev_g]
                        for a1, b1, w1 in gate_cubs[prev_g][v]:
                            for a2, b2, w2 in terms_t:
                                p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                                val = sp * float(w1 * w2) * inv_kv
                                if p1 == p2:
                                    delta_k[(p1, p1)] += 2.0 * val
                                else:
                                    delta_k[(p1, p2)] += val
                                    delta_k[(p2, p1)] += val
                e2_t = [(r, c, float(val)) for (r, c), val in E2_list[t]]
                dk_t = list(delta_k.items())
                bs, bv = None, None
                for sig in (1, -1):
                    R2t = [row[:] for row in R2]
                    for r, c, v in e2_t:
                        R2t[r][c] -= sig * v
                    p2v = phi_d2_fast(R2t, D2_f)
                    if p2v is None:
                        continue
                    RKt = [row[:] for row in RK]
                    for (r, c), v in dk_t:
                        RKt[r][c] -= sig * v
                    pkv = phi_d2_fast(RKt, DK_f)
                    if pkv is None:
                        continue
                    tot = p2v / P2_0 + pkv / PK_0
                    if bv is None or tot < bv:
                        bv, bs = tot, sig
                assert bs is not None
                sigmas[t] = bs
                for r, c, v in e2_t:
                    R2[r][c] -= bs * v
                for (r, c), v in dk_t:
                    RK[r][c] -= bs * v
                for v in gate_cubs[t]:
                    prev_in_bucket[v].append(t)
        else:
            inv_D2 = [1.0 / float(v) for v in D2_diag]
            inv_DK = [1.0 / float(v) for v in DK_diag]
            E2_cur = [[0.0] * d2 for _ in range(d2)]
            K_cur = [[0.0] * dk for _ in range(dk)]
            for (p1, p2), val in K_fixed.items():
                K_cur[p1][p2] = float(val)
            w2_sc = 1.0 / (float(u2_frac) ** 2)
            wK_sc = 1.0 / (float(uK_frac) ** 2)
            for t in range(N):
                delta_k = defaultdict(float)
                for v, terms_t in gate_cubs[t].items():
                    inv_kv = 1.0 / kv[v]
                    for prev_g in prev_in_bucket[v]:
                        sp = sigmas[prev_g]
                        for a1, b1, w1 in gate_cubs[prev_g][v]:
                            for a2, b2, w2 in terms_t:
                                p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                                val = sp * float(w1 * w2) * inv_kv
                                if p1 == p2:
                                    delta_k[(p1, p1)] += 2.0 * val
                                else:
                                    delta_k[(p1, p2)] += val
                                    delta_k[(p2, p1)] += val
                in2 = sum(inv_D2[r] * inv_D2[c] * E2_cur[r][c] * float(val) for (r, c), val in E2_list[t])
                inK = sum(inv_DK[r] * inv_DK[c] * K_cur[r][c] * val for (r, c), val in delta_k.items())
                sig = -1 if (w2_sc * in2 + wK_sc * inK) > 0 else 1
                sigmas[t] = sig
                for (r, c), val in E2_list[t]:
                    E2_cur[r][c] += sig * float(val)
                for (r, c), val in delta_k.items():
                    K_cur[r][c] += sig * val
                for v in gate_cubs[t]:
                    prev_in_bucket[v].append(t)

        # Build EXACT rational final matrices R2_q and RK_q and certify over Q / Z!
        R2_q = [[u2_frac * D2_diag[i] if i == j else Fraction(0) for j in range(d2)] for i in range(d2)]
        for t in range(N):
            for (r, c), val in E2_list[t]:
                R2_q[r][c] -= sigmas[t] * val
        RK_q = [[uK_frac * DK_diag[i] if i == j else Fraction(0) for j in range(dk)] for i in range(dk)]
        for (p1, p2), val in K_fixed.items():
            RK_q[p1][p2] -= val
        for v, gs in bucket_gates.items():
            inv_kv = Fraction(1, kv[v])
            for i1 in range(len(gs)):
                g1 = gs[i1]
                for i2 in range(i1 + 1, len(gs)):
                    g2 = gs[i2]
                    sp = sigmas[g1] * sigmas[g2]
                    for a1, b1, w1 in gate_cubs[g1][v]:
                        for a2, b2, w2 in gate_cubs[g2][v]:
                            p1, p2 = pair_id(a1, a2), pair_id(b1, b2)
                            val = sp * w1 * w2 * inv_kv
                            if p1 == p2:
                                RK_q[p1][p1] -= 2 * val
                            else:
                                RK_q[p1][p2] -= val
                                RK_q[p2][p1] -= val

        assert u2_frac * tr_D2 == alpha * N
        assert sum_kv * (diag_const + uK_frac * tr_DK) == (beta * N) ** 2
        assert alpha + beta < 1

        if exact_ldlt:
            assert is_pd_rational_ldlt(R2_q) and is_pd_rational_ldlt(RK_q)
            cert_tag = "EXACT Q-LDL^T"
        else:
            ok2, m2 = certify_pd_congruence_rational(R2_q)
            okK, mK = certify_pd_congruence_rational(RK_q)
            assert ok2 and okK
            cert_tag = f"EXACT Q-CONG-GERSH(m2={m2:.3f},mK={mK:.3f})"

        hits_str = "certified"
        if exhaust:
            y = [0 if s == 1 else 1 for s in sigmas]
            hits = 0
            for x in range(1 << m):
                ok_h = True
                for gi, vs in enumerate(gates):
                    inp = (
                        ((x >> vs[0]) & 1)
                        | (((x >> vs[1]) & 1) << 1)
                        | (((x >> vs[2]) & 1) << 2)
                        | (((x >> vs[3]) & 1) << 3)
                    )
                    if ((tt_rep >> inp) & 1) != y[gi]:
                        ok_h = False
                        break
                if ok_h:
                    hits += 1
            assert hits == 0
            hits_str = f"HITS=0/{1 << m}"
        return cert_tag, hits_str

    for lbl, rep, m, N, sd, pf, ld, ex in [
        ("ZERO-FLOAT 0x1be4",   0x1be4,  8,  60, 20261108, True,  True,  True),
        ("Goldreich P4 0x1ee1", 0x1ee1,  8, 120, 202611 + 8, False, True,  True),
        ("Deg-4 Surv 0x169a",   0x169a,  8, 100, 202611 + 8, False, True,  True),
        ("Sym |u|{1,4} 0x1681", 0x1681,  8, 160, 202611 + 8, False, True,  True),
        ("Twisted MUX 0x1be4",  0x1be4, 12, 110, 202611 + 12, False, True,  True),
        ("Goldreich P4 0x1ee1", 0x1ee1, 12, 220, 202611 + 12, False, False, True),
        ("Twisted MUX 0x1be4",  0x1be4, 16, 175, 202611 + 16, False, False, False),
        ("Deg-4 Surv 0x169a",   0x169a, 16, 250, 202611 + 16, False, False, False),
        ("Twisted MUX 0x1be4",  0x1be4, 20, 260, 202611 + 20, False, False, False),
    ]:
        ctag, hstr = run_kikuchi_live(rep, m, N, sd, pure_fraction=pf, exact_ldlt=ld, exhaust=ex)
        sub_tag = "< m^2!" if N < m * m else ">=m^2"
        print(f"     [{lbl:19s}] m={m:2d}, N={N:3d} ({sub_tag:6s}, {N/(m**1.5):.2f}*m^1.5): {ctag} | {hstr}")

    # 2C. Exact 2-Cycle Bent-Quadratic Separation (0x1ee1 vs 0x1be4) + Live Zero-Log AVOID on 0x1ee1
    print("\n[2C] Exact 2-Cycle Bent-Quadratic Separation (0x1ee1 vs 0x1be4) & Live 2-Cycle AVOID:")
    _, X4_2 = eval_monoms_k(4, 2)
    _, X5_2 = eval_monoms_k(5, 2)
    _, X6_2 = eval_monoms_k(6, 2)
    b2_bits = [((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) for x in range(16)]
    ok_b2, w_b2, l1_b2 = exact_ptf_simplex_k(4, b2_bits, X4_2, minimize_l1=True)
    assert ok_b2 and l1_b2 == 7
    c2_bits = [
        (((x >> 1) & 1) & ((x & 1) ^ ((x >> 2) & 1))) ^ (((x >> 3) & 1) & ((x & 1) ^ ((x >> 4) & 1)))
        for x in range(32)
    ]
    ok_c2, _, _ = exact_ptf_simplex_k(5, c2_bits, X5_2, minimize_l1=False)
    assert not ok_c2
    b3_bits = [
        ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1))
        for x in range(64)
    ]
    ok_b3, _, _ = exact_ptf_simplex_k(6, b3_bits, X6_2, minimize_l1=False)
    assert not ok_b3
    print(f"     B_2 (0x1ee1 2-cycle XOR): PTF_2=True, exact min L1={l1_b2} (zero-log O(m^1.5) via Gershgorin-BSS!)")
    print(f"     C_2 (0x1be4 2-cycle XOR): PTF_2=False (deg_+-=3 — resists 2-cycle bent collapse!)")
    print(f"     B_3 (0x1ee1 3-cycle XOR): PTF_2=False (deg_+-=3 — L-cycle vs deg_+-=L cancels to exact m^1.5!)")

    rng_c = random.Random(20261111)
    m_c, N_c = 10, 280
    gates_c = [tuple(rng_c.sample(range(m_c), 4)) for _ in range(N_c)]
    by_lin = defaultdict(list)
    for gi, g in enumerate(gates_c):
        by_lin[tuple(sorted((g[0], g[1])))].append(gi)
    cycles = []
    for gis in by_lin.values():
        for k in range(0, len(gis) - 1, 2):
            cycles.append((gis[k], gis[k + 1]))
    entries_c = [
        build_q_entries_frac(w_b2, [gates_c[i][2], gates_c[i][3], gates_c[j][2], gates_c[j][3]], [0, 0, 0, 0])
        for i, j in cycles
    ]
    d_c = m_c + 1
    D_c = [Fraction(1)] * d_c
    for ent in entries_c:
        for r, _, val in ent:
            D_c[r] += abs(val)
    u_c = Fraction(19, 20) * len(cycles) / sum(D_c)
    Df_c = [float(v) for v in D_c]
    R_c = [[float(u_c) * Df_c[i] if i == j else 0.0 for j in range(d_c)] for i in range(d_c)]
    sigs_c = []
    for ent in entries_c:
        ef = [(r, c, float(v)) for r, c, v in ent]
        bs, bp = None, None
        for sig in (1, -1):
            Rt = [row[:] for row in R_c]
            for r, c, v in ef:
                Rt[r][c] -= sig * v
            ph = phi_d2_fast(Rt, Df_c)
            if ph is not None and (bp is None or ph < bp):
                bp, bs = ph, sig
        assert bs is not None
        sigs_c.append(bs)
        for r, c, v in ef:
            R_c[r][c] -= bs * v
    R_cq = [[u_c * D_c[i] if i == j else Fraction(0) for j in range(d_c)] for i in range(d_c)]
    for sig, ent in zip(sigs_c, entries_c):
        for r, c, val in ent:
            R_cq[r][c] -= sig * val
    assert is_pd_rational_ldlt(R_cq)
    y_c = [0] * N_c
    for sig, (i, j) in zip(sigs_c, cycles):
        y_c[i] = 0
        y_c[j] = 0 if sig == 1 else 1
    hits_c = 0
    for x in range(1 << m_c):
        ok_h = True
        for i, j in cycles:
            gi, gj = gates_c[i], gates_c[j]
            vi = ((x >> gi[0]) & 1) ^ ((x >> gi[1]) & 1) ^ (((x >> gi[2]) & 1) & ((x >> gi[3]) & 1))
            vj = ((x >> gj[0]) & 1) ^ ((x >> gj[1]) & 1) ^ (((x >> gj[2]) & 1) & ((x >> gj[3]) & 1))
            if vi != y_c[i] or vj != y_c[j]:
                ok_h = False
                break
        if ok_h:
            hits_c += 1
    assert hits_c == 0
    print(f"     LIVE 2-Cycle Bent-Quad [0x1ee1] m={m_c}, N={N_c}, {len(cycles)} disjoint cycles: EXACT Q-LDL^T PASS, HITS=0/1024!")


# ==============================================================================
# PROBE 3: Siegenthaler Census & Exact Rational Bernstein Demi-Bit Destruction
# ==============================================================================

def run_probe3(npn_classes, surv):
    print("\n" + "=" * 78)
    print("PROBE 3: Siegenthaler Census & Exact Rational Bernstein Demi-Bit Wall")
    print("=" * 78)

    grid_orbits = Counter()
    grid_funcs = Counter()
    nonlin_res1 = []
    for rep, sz in npn_classes:
        d = alg_deg4(rep)
        t = resiliency4(rep)
        # Siegenthaler check: balanced non-affine => d + t <= 3!
        if d >= 2 and t >= 0:
            assert d + t <= 3
        grid_orbits[(d, t)] += 1
        grid_funcs[(d, t)] += sz
        if d >= 2 and t >= 1:
            nonlin_res1.append((rep, sz, d, t))

    assert len(nonlin_res1) == 4 and sum(s for _, s, _, _ in nonlin_res1) == 200
    assert {r for r, _, _, _ in nonlin_res1} == {0x17E8, 0x1BD8, 0x1BE4, 0x1EE1}
    print("[3A] Complete Siegenthaler (deg, resiliency) table across all 222 NPN orbits (65,536 funcs):")
    for (d, t) in sorted(grid_orbits):
        print(f"     deg={d}, res={t:2d}: {grid_orbits[(d, t)]:3d} orbits, {grid_funcs[(d, t)]:5d} funcs")
    print("     EXACT 4 nonlinear 1-resilient orbits (200 funcs): 0x1bd8 (24, PTF2 L=2), 0x17e8 (32, PTF2 L=3),")
    print("       0x1ee1 (48, Goldreich P4 hard core), 0x1be4 (96, Twisted MUX-XOR hard core); ZERO 2-resilient nonlinear!")

    # Verify exact signed & unsigned linear-stretch demi-bit destruction of all 27 non-1-resilient surviving orbits!
    surv_nonres = [(rep, sz) for rep, sz, _ in surv if rep not in (0x1BE4, 0x1EE1)]
    assert len(surv_nonres) == 27 and sum(s for _, s in surv_nonres) == 6448
    unbal = [(rep, sz) for rep, sz in surv_nonres if resiliency4(rep) == -1]
    bal0 = [(rep, sz) for rep, sz in surv_nonres if resiliency4(rep) == 0]
    assert len(unbal) == 15 and sum(s for _, s in unbal) == 4672
    assert len(bal0) == 12 and sum(s for _, s in bal0) == 1776

    min_signed_gap = Fraction(1, 1)
    for rep, _ in surv_nonres:
        w = walsh4(rep)
        gap = Fraction(max(abs(w[m]) for m in range(16) if m.bit_count() <= 1), 16)
        assert gap >= Fraction(1, 8)
        min_signed_gap = min(min_signed_gap, gap)

    z_pows = [poly_pow([Fraction(1), Fraction(-2)], d) for d in range(5)]
    max_leaves = 0
    worst_cert = None
    for rep, _ in surv_nonres:
        for neg in range(16):
            tt = sum((1 << x) for x in POINTS if (rep >> (x ^ neg)) & 1)
            wsh = walsh4(tt)
            P5 = [Fraction(0)]
            for channel in range(5):
                vc = [Fraction(0)]
                for m in range(16):
                    if wsh[m] == 0:
                        continue
                    deg = m.bit_count() if channel == 0 else (m ^ (1 << (channel - 1))).bit_count()
                    vc = poly_add(vc, [Fraction(wsh[m], 16) * c for c in z_pows[deg]])
                P5 = poly_add(P5, poly_mul(vc, vc))
            ok, lb, lvs = certify_positive_bernstein(P5, D=8, max_depth=12)
            assert ok and lb > 0
            max_leaves = max(max_leaves, lvs)
            if worst_cert is None or lb < worst_cert[0]:
                worst_cert = (lb, lvs, rep, neg)

    print(f"[3B] Exact Linear-Stretch 1-Sided Demi-Bit Destruction of ALL 27/29 non-1-resilient orbits (6,448/6,592 funcs):")
    print(f"     Signed Goldreich model:   15 unbalanced (4,672, |W0|/16>=1/8) + 12 0-resilient (1,776, max|W1|/16>=1/4), min_gap={min_signed_gap}!")
    print(f"     Unsigned Goldreich model: 432/432 input-negation variants (6,448 funcs) EXACT Q-Bernstein certified (max_leaves={max_leaves})!")
    print(f"       worst exact Q lower bound on sum v_j^2 = {float(worst_cert[0]):.8f} (M_P >= {math.sqrt(float(worst_cert[0])/5):.6f}) at 0x{worst_cert[2]:04x} neg={worst_cert[3]}")
    print(f"     IRREDUCIBLE NC^0_4 DEMI-BIT CORE: EXACTLY 2/222 orbits (144/65,536 = 0.2197%): 0x1ee1 (48) & 0x1be4 (96)!")


def main():
    t0 = time.time()
    npn_classes, surv, ptf3_data = run_probe1()
    run_probe2(ptf3_data)
    run_probe3(npn_classes, surv)
    # Self-hygiene check: 0 unused top-level defs
    tree = ast.parse(Path(__file__).read_text())
    defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    calls = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused = defs - calls - {"main"}
    assert not unused, f"Unused top-level defs: {unused}"
    print("\n" + "=" * 78)
    print(f"ALL ALIEN HUNTER #11B ASSERTIONS PASSED in {time.time() - t0:.2f}s (0/{len(defs)} unused defs, zero warnings!)")
    print("=" * 78)


if __name__ == "__main__":
    main()
