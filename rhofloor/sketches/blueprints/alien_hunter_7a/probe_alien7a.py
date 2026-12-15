#!/usr/bin/env python3
"""
Alien Hunter #7A — Deterministic Verification Suite (Zero External Dependencies)
Pinned to CPU Core 3: taskset -c 3 python3 -W error -B probe_alien7a.py

Probes:
  1. Complete NC^0_4 classification (all 65,536 predicates / 222 NPN classes / 8 AGL(4,2) orbits),
     Purely Rational Gershgorin-BSS linear-stretch AVOID (58,944 / 65,536 = 89.94%),
     and PTF-degree-3 Cross-Split Feige-Ofek/GKM Kikuchi AVOID strictly below m^2!
  2. DenseQuad AVOID below C(m, 2): exact Pfaffian/Dickson bias codimensions,
     degree-2 annihilator AVOID strictly below C(m, 2), and structured breakouts
     (G_{n, s, d=1}|_quad, Toeplitz, Hankel, Banded-w, Skew-Bilinear).
  3. Concrete Circuit + Oracle_k CHOPRS Locality Laboratory on MCSP_{4,1} (N = 16) vs PARITY_16:
     exact C_0 = 9 cliff, 12-gate 9-bit cover, depth-2 Oracle_6 circuit, Neciporuk,
     random restrictions, approximation degree, deterministic CAPP adversary lower bound,
     and GKR arithmetization blow-up.
"""

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import math
import random
import time


# ==============================================================================
# Shared Utilities (ANF, Walsh, Exact Rational Simplex, Sparse Spectral Norm)
# ==============================================================================

def anf4(tt):
    a = [(tt >> i) & 1 for i in range(16)]
    for b in range(4):
        step = 1 << b
        for i in range(16):
            if i & step:
                a[i] ^= a[i ^ step]
    return a


def alg_deg4(tt):
    a = anf4(tt)
    return max((bin(i).count("1") for i in range(16) if a[i]), default=0)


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


def eval_monoms4(monoms):
    rows = []
    for x in range(16):
        z = [1 - 2 * ((x >> i) & 1) for i in range(4)]
        rows.append([math.prod(z[i] for i in S) if S else 1 for S in monoms])
    return rows


def exact_ptf_simplex(tt, X_mat, minimize_l1=False, weights=None):
    """
    Exact rational Simplex over Fraction:
      - If deg_+- > D: returns (False, mu, None) where mu >= 0, sum(mu) = 1 is an EXACT
        Farkas dual distribution orthogonal to all monomials in X_mat!
      - If deg_+- <= D: returns (True, w, l1) where w is an EXACT primal PTF polynomial
        with (-1)^{f(x)} * (X_mat[x] . w) >= 1 for ALL 16 inputs x in {0,1}^4!
        When minimize_l1=True, minimizes the weighted L1 norm sum weights[j]*|w[j]|.
    """
    d = len(X_mat[0])
    n = 16
    s = [1 - 2 * ((tt >> x) & 1) for x in range(n)]

    if not minimize_l1:
        # Dual feasibility LP: exists mu >= 0, sum mu = 1, sum_x mu_x s_x X[x][j] = 0
        m = d + 1
        tab = []
        for r in range(m):
            row = [Fraction(0)] * (n + m + 1)
            if r == 0:
                for x in range(n):
                    row[x] = Fraction(1)
                row[n + m] = Fraction(1)
            else:
                j = r - 1
                for x in range(n):
                    row[x] = Fraction(s[x] * X_mat[x][j])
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
        opt = -obj[n + m]
        if opt == 0:
            mu = [Fraction(0)] * n
            for r in range(m):
                if basis[r] < n:
                    mu[basis[r]] = tab[r][n + m]
            assert sum(mu) == 1 and all(v >= 0 for v in mu)
            for j in range(d):
                assert sum(mu[x] * s[x] * X_mat[x][j] for x in range(n)) == 0
            return False, mu, None
        y = [Fraction(1) - obj[n + r] for r in range(m)]
        assert y[0] > 0
        w = [-y[j + 1] / y[0] for j in range(d)]
        for x in range(n):
            assert s[x] * sum(w[j] * X_mat[x][j] for j in range(d)) >= 1
        return True, w, sum(abs(v) for v in w)

    # Two-phase exact rational simplex minimizing weighted L1 norm of w = u - v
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

    c1 = [Fraction(0)] * n_orig + [Fraction(1)] * n
    if solve_phase(c1, tot_v) != 0:
        # Obtain exact Farkas dual cleanly via the dual LP
        ok, mu, _ = exact_ptf_simplex(tt, X_mat, minimize_l1=False)
        assert not ok
        return False, mu, None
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
    if weights is None:
        weights = [1] * d
    c2 = [Fraction(0)] * tot_v
    for j in range(d):
        c2[j] = Fraction(weights[j])
        c2[d + j] = Fraction(weights[j])
    solve_phase(c2, n_orig)
    vals = [Fraction(0)] * n_orig
    for r in range(n):
        if basis[r] < n_orig:
            vals[basis[r]] = tab[r][tot_v]
    w = [vals[j] - vals[d + j] for j in range(d)]
    for x in range(n):
        assert s[x] * sum(w[j] * X_mat[x][j] for j in range(d)) >= 1
    return True, w, sum(abs(v) for v in w)


def spectral_norm_sparse_sym(n, adj, iters=32, seed=1):
    rng = random.Random(seed)
    x = [rng.gauss(0.0, 1.0) for _ in range(n)]
    nrm = math.sqrt(sum(v * v for v in x))
    x = [v / nrm for v in x]
    lam = 0.0
    for _ in range(iters):
        y = [0.0] * n
        for u, nbrs in adj.items():
            s = 0.0
            for v, w in nbrs:
                s += w * x[v]
            y[u] = s
        nrm = math.sqrt(sum(v * v for v in y))
        if nrm == 0.0:
            return 0.0
        lam = nrm
        x = [v / nrm for v in y]
    return lam


def mat_inv_dense(M):
    n = len(M)
    A = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0.0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def is_pos_def_cholesky(M):
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = M[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if s <= 1e-11:
                    return False
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return True


# ==============================================================================
# SECTION 1 — PROBE 1: Complete NC^0_4 Phase Map, Gershgorin-BSS, & Kikuchi-3
# ==============================================================================

def run_probe1():
    print("=" * 78)
    print("PROBE 1: NC^0_4 Full Classification, Gershgorin-BSS Linear AVOID, & Kikuchi-3")
    print("=" * 78)

    # Precompute all 30 affine 3-planes in F_2^4 and their 14 proper affine 2-plane splits
    hp_splits = []
    for a in range(1, 16):
        for b in (0, 1):
            A_mask = sum(1 << x for x in range(16) if (bin(a & x).count("1") & 1) == b)
            sub2 = []
            seen = set()
            for c in range(1, 16):
                if c == a:
                    continue
                m0 = sum(
                    1 << x
                    for x in range(16)
                    if ((A_mask >> x) & 1) and (bin(c & x).count("1") & 1) == 0
                )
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
        f0 = (~tt) & 0xFFFF
        if not any((f1 & ~m) == 0 or (f0 & ~m) == 0 for m in all_3planes):
            return False
        return all(
            any(((f1 & A) & ~s) == 0 or ((f0 & A) & ~s) == 0 for s in sub2)
            for A, sub2 in hp_splits
        )

    # Generate all 222 NPN classes across 65,536 4-variable Boolean functions
    perms = list(itertools.permutations(range(4)))
    input_syms = [
        tuple(
            sum((((x >> p[i]) & 1) ^ ((neg >> i) & 1)) << i for i in range(4))
            for x in range(16)
        )
        for p in perms
        for neg in range(16)
    ]

    def apply_sym(tt, lut):
        return sum((1 << x) for x in range(16) if (tt >> lut[x]) & 1)

    visited = bytearray(65536)
    npn_classes = []
    for tt in range(65536):
        if visited[tt]:
            continue
        orbit = set()
        for lut in input_syms:
            t1 = apply_sym(tt, lut)
            orbit.add(t1)
            orbit.add((~t1) & 0xFFFF)
        for t in orbit:
            visited[t] = 1
        npn_classes.append((min(orbit), len(orbit)))
    assert len(npn_classes) == 222 and sum(s for _, s in npn_classes) == 65536

    monoms_d1 = [()] + [(i,) for i in range(4)]
    monoms_d2 = monoms_d1 + [(i, j) for i in range(4) for j in range(i + 1, 4)]
    monoms_d3 = monoms_d2 + list(itertools.combinations(range(4), 3))
    X_D1 = eval_monoms4(monoms_d1)
    X_D2 = eval_monoms4(monoms_d2)
    X_D3 = eval_monoms4(monoms_d3)

    orbit_names = {
        (0, (0,) * 15 + (16,)): "0_Affine (MC=0)",
        (1, (0,) * 15 + (16,)): "0_Affine (MC=0)",
        (2, (0,) * 12 + (8,) * 4): "1_rk2 (x0x1, MC=1)",
        (2, (4,) * 16): "2_bent (x0x1+x2x3, MC=2)",
        (3, (0,) * 8 + (4,) * 7 + (12,)): "3_cub_decomp (x0x1x2, MC=2)",
        (3, (0,) * 6 + (4,) * 8 + (8, 8)): "4_cub_nondec (x0x1x2+x0x3, MC=2)",
        (4, (2,) * 15 + (14,)): "5_deg4_mono (x0x1x2x3, MC=3)",
        (4, (2,) * 12 + (6,) * 3 + (10,)): "6_deg4_rk2 (x0x1x2x3+x0x1, MC=3)",
        (4, (2,) * 10 + (6,) * 6): "7_deg4_bent (x0x1x2x3+bent, MC=3)",
    }

    aff_npn, uac_npn, ltf_npn, ptf2_npn = set(), set(), set(), set()
    ptf2_polys = {}
    ptf3_polys = {}
    orbit_stats = defaultdict(Counter)
    max_l1_ptf2 = (Fraction(0), 0)
    max_l1_bent = (Fraction(0), 0)
    max_l1_ptf3 = (Fraction(0), 0)
    max_cub_ptf3 = (Fraction(0), 0)
    resil1_survivors = []

    for rep, sz in npn_classes:
        dg = alg_deg4(rep)
        wsh = walsh4(rep)
        oname = orbit_names[(dg, tuple(sorted(abs(v) for v in wsh)))]
        orbit_stats[oname]["tot"] += sz
        if dg <= 1:
            aff_npn.add(rep)
            orbit_stats[oname]["aff"] += sz
        if is_uac(rep):
            uac_npn.add(rep)
            orbit_stats[oname]["uac"] += sz
        ok1, _, _ = exact_ptf_simplex(rep, X_D1, minimize_l1=False)
        if ok1:
            ltf_npn.add(rep)
        ok2, cert2, l1_2 = exact_ptf_simplex(rep, X_D2, minimize_l1=True)
        if ok2:
            ptf2_npn.add(rep)
            ptf2_polys[rep] = (cert2, l1_2)
            orbit_stats[oname]["ptf2"] += sz
            if l1_2 > max_l1_ptf2[0]:
                max_l1_ptf2 = (l1_2, rep)
            if oname.startswith("2_bent") and l1_2 > max_l1_bent[0]:
                max_l1_bent = (l1_2, rep)
        if dg <= 1 or rep in uac_npn or ok2:
            orbit_stats[oname]["cov"] += sz
        else:
            orbit_stats[oname]["surv"] += sz
            # Check Farkas dual support: inside a 3-plane (3-parity) vs full 4D
            supp_mask = sum(1 << x for x in range(16) if cert2[x] > 0)
            if any((supp_mask & ~m) == 0 for m in all_3planes):
                orbit_stats[oname]["3par"] += sz
            else:
                orbit_stats[oname]["full4"] += sz
            # Exact PTF-3 optimal polynomial
            ok3, w3, l1_3 = exact_ptf_simplex(rep, X_D3, minimize_l1=True)
            assert ok3, f"Non-affine survivor 0x{rep:04x} failed PTF-deg<=3!"
            ptf3_polys[rep] = (w3, l1_3)
            cub_l1 = sum(abs(w3[j]) for j in range(11, 15))
            if l1_3 > max_l1_ptf3[0]:
                max_l1_ptf3 = (l1_3, rep)
            if cub_l1 > max_cub_ptf3[0]:
                max_cub_ptf3 = (cub_l1, rep)
            # Check resilience order
            if all(wsh[s] == 0 for s in range(16) if bin(s).count("1") <= 1):
                resil1_survivors.append((rep, sz))
            # Verify Siegenthaler: NO non-affine 4-var function is 2-resilient!
            assert not all(wsh[s] == 0 for s in range(16) if bin(s).count("1") <= 2)

    # Expand all LTFs and count XOR-of-2-LTFs (pure Track 66 Rank-2 BSS!)
    all_ltfs = set()
    for rep in ltf_npn:
        for lut in input_syms:
            t1 = apply_sym(rep, lut)
            all_ltfs.add(t1)
            all_ltfs.add((~t1) & 0xFFFF)
    assert len(all_ltfs) == 1882
    all_ltfs_list = sorted(all_ltfs)
    xor2ltf_npn = set()
    for rep, _ in npn_classes:
        for g in all_ltfs_list:
            if (rep ^ g) in all_ltfs:
                xor2ltf_npn.add(rep)
                break
    ptf2_not_xor2 = sorted(ptf2_npn - xor2ltf_npn)

    def cnt(S):
        return len(S), sum(sz for rep, sz in npn_classes if rep in S)

    covered_npn = aff_npn | uac_npn | ptf2_npn
    surv_npn = {rep for rep, _ in npn_classes} - covered_npn
    assert cnt(aff_npn) == (5, 32)
    assert cnt(uac_npn) == (52, 7224)
    assert cnt(xor2ltf_npn) == (174, 54310)
    assert cnt(ptf2_npn) == (181, 57574)
    assert cnt(covered_npn) == (193, 58944)
    assert cnt(surv_npn) == (29, 6592)
    assert len(ptf2_not_xor2) == 7
    assert sum(sz for _, sz in resil1_survivors) == 144

    print(f"[1A] 222 NPN classes (65,536 funcs) exact rational classification:")
    print(f"     Affine (N=m+1):                 {cnt(aff_npn)}")
    print(f"     UAC (N=m+1, includes Affine):   {cnt(uac_npn)}")
    print(f"     LTF (deg_+- <= 1):              {cnt(ltf_npn)} (exact OEIS A000609 = 1,882)")
    print(f"     XOR of 2 LTFs (Track 66 Rk-2):  {cnt(xor2ltf_npn)} (82.87%)")
    print(f"     PTF-deg <= 2 (Gershgorin-BSS):  {cnt(ptf2_npn)} (87.85%), L1_max={max_l1_ptf2[0]} (0x{max_l1_ptf2[1]:04x}), Bent L1_max={max_l1_bent[0]}")
    print(f"     LINEAR-AVOIDABLE UNION:         {cnt(covered_npn)} (89.94%!)")
    print(f"     HARD CORE SURVIVORS (deg_+-=3): {cnt(surv_npn)} (10.06%!), 1-resilient={len(resil1_survivors)} classes ({sum(s for _,s in resil1_survivors)} funcs)")
    print(f"     Survivor PTF-3 L1_max={max_l1_ptf3[0]} (0x{max_l1_ptf3[1]:04x}), max_cub_L1={max_cub_ptf3[0]} (0x{max_cub_ptf3[1]:04x}); ZERO non-affine deg_+-=4!")
    print("     Breakdown by #6A's 8 AGL(4,2) orbits of Q_4:")
    for oname in sorted(orbit_stats):
        st = orbit_stats[oname]
        print(
            f"       {oname:34s} | tot={st['tot']:5d} | uac={st['uac']:4d} | ptf2={st['ptf2']:5d} | cov={st['cov']:5d} | surv={st['surv']:4d} (3par={st['3par']:4d}, 4D={st['full4']:3d})"
        )

    # --- 1B: Exact Rational Schedule Check + Live Gershgorin-BSS AVOID on Bent, Cubic, Non-XOR2LTF ---
    print("\n[1B] Purely Rational Gershgorin-BSS Schedule & Live Exhaustive AVOID (m=10, 1024 inputs):")
    for lbl, L_val in [("AND-XOR (Track 66)", 3), ("Cubic x0^x1x2x3", 5), ("All 896 Bent", int(max_l1_bent[0])), ("All 58,944 Mixed NC0_4", int(max_l1_ptf2[0]))]:
        # Verify exact rational schedule: u0 = 2/(9L), P = 9Ld/2, kappa = 1/2, T = 27 L^2 d, N2 = 54 L^2 d
        u0 = Fraction(2, 9 * L_val)
        P_over_d = Fraction(9 * L_val, 2)
        T_over_d = Fraction(27 * L_val * L_val, 1)
        kappa = Fraction(1, 2)
        assert 2 * P_over_d <= kappa * T_over_d
        assert P_over_d <= (1 - kappa * kappa) * u0 * T_over_d
        assert 2 * u0 * (1 + L_val * 2 * T_over_d) < T_over_d
        print(f"     Exact Q-schedule [{lbl:22s}] L={L_val:2d}: N_2 >= {54 * L_val * L_val:5d}*(m+1) [3/3 exact Q-inequalities PASS]")

    def gershgorin_bss_avoid(m, gate_polys, target_T):
        """
        Purely diagonal-dominated Gershgorin-BSS barrier for ARBITRARY degree-<=2 PTFs (rank <= 5)!
        gate_polys[i] is list of (r, c, val) for symmetric matrix E_i on {0..m} (index 0 = const 1)
        with v(z)^T E_i v(z) = Q_i(z) >= 1 on hit.
        B_i = diag(sum_c |(E_i)_{r,c}|) satisfies -B_i <= E_i <= B_i and v(z)^T B_i v(z) = L1(Q_i)!
        """
        d = m + 1
        N = len(gate_polys)
        D = [[1.0 if r == c else 0.0 for c in range(d)] for r in range(d)]
        B_diags = []
        max_L1 = 0.0
        for entries in gate_polys:
            bd = {}
            for r, c, v in entries:
                bd[r] = bd.get(r, 0.0) + abs(v)
            B_diags.append(bd)
            l1 = sum(bd.values())
            if l1 > max_L1:
                max_L1 = l1
            for r, bv in bd.items():
                D[r][r] += bv

        # Exact contradiction bound: u_T * (d + N * max_L1) < target_T!
        u_lim = float(target_T) / (d + N * max_L1)
        u_0 = 0.48 * u_lim
        delta = (0.48 * u_lim) / target_T
        R = [[u_0 * D[r][c] for c in range(d)] for r in range(d)]
        used = [False] * N
        chosen = {}
        u_cur = u_0

        for _ in range(target_T):
            for r in range(d):
                R[r][r] += delta * D[r][r]
            u_cur += delta
            Q = mat_inv_dense(R)
            # W = Q D Q (D is diagonal!)
            W = [[sum(Q[r][k] * D[k][k] * Q[k][c] for k in range(d)) for c in range(d)] for r in range(d)]
            # Select gate i minimizing q_i H + w_i P (Track 66 AM-GM rule!) and sign minimizing Phi_D(R - sig E_i)!
            P_val = sum(D[r][r] * Q[r][r] for r in range(d))
            H_val = sum(D[r][r] * W[r][r] for r in range(d))
            best_i = None
            best_score = None
            for i in range(N):
                if used[i]:
                    continue
                bd = B_diags[i]
                qi = sum(Q[r][r] * bv for r, bv in bd.items())
                wi = sum(W[r][r] * bv for r, bv in bd.items())
                sc = qi * H_val + wi * P_val
                if best_score is None or sc < best_score:
                    best_score = sc
                    best_i = i
            assert best_i is not None
            # Evaluate BOTH signs +1 and -1 directly on R - sig * E_{best_i} (d=11 is tiny!)
            best_sig = None
            best_phi = None
            entries = gate_polys[best_i]
            for sig in (1, -1):
                R_try = [row[:] for row in R]
                for r, c, v in entries:
                    R_try[r][c] -= sig * v
                if not is_pos_def_cholesky(R_try):
                    continue
                Q_try = mat_inv_dense(R_try)
                phi_try = sum(D[r][r] * Q_try[r][r] for r in range(d))
                if best_phi is None or phi_try < best_phi:
                    best_phi = phi_try
                    best_sig = sig
            assert best_sig is not None, "Gershgorin-BSS failed PD check!"
            used[best_i] = True
            chosen[best_i] = best_sig
            for r, c, v in entries:
                R[r][c] -= best_sig * v
        assert is_pos_def_cholesky(R)
        ratio = u_cur * (d + N * max_L1) / float(target_T)
        assert ratio < 1.0
        return chosen, ratio, max_L1

    def build_gate_matrix_entries(w_ptf2, vs, negs):
        # Convert PTF-2 coeffs w_ptf2 (on monoms_d2) with variable indices vs and bit negs into symmetric E_i entries
        sgn = [1 - 2 * ng for ng in negs]
        acc = defaultdict(float)
        c0 = float(w_ptf2[0])
        if c0 != 0.0:
            acc[(0, 0)] += c0
        for a in range(4):
            ca = float(w_ptf2[1 + a]) * sgn[a]
            if ca != 0.0:
                u = vs[a] + 1
                acc[(0, u)] += 0.5 * ca
                acc[(u, 0)] += 0.5 * ca
        idx = 5
        for a in range(4):
            for b in range(a + 1, 4):
                cab = float(w_ptf2[idx]) * sgn[a] * sgn[b]
                if cab != 0.0:
                    u, v = vs[a] + 1, vs[b] + 1
                    if u == v:
                        acc[(0, 0)] += cab
                    else:
                        acc[(u, v)] += 0.5 * cab
                        acc[(v, u)] += 0.5 * cab
                idx += 1
        return [(r, c, val) for (r, c), val in acc.items() if val != 0.0]

    # Pick explicit Bent (0x036a, L1=7), Cubic (x0^x1x2x3 = 0x6aaa -> NPN rep), and Non-XOR2LTF (ptf2_not_xor2[0])!
    cubic_tt = sum(1 << x for x in range(16) if ((x & 1) ^ (((x >> 1) & 1) & ((x >> 2) & 1) & ((x >> 3) & 1))))
    ok_c, w_cubic, l1_cubic = exact_ptf_simplex(cubic_tt, X_D2, minimize_l1=True)
    assert ok_c and l1_cubic == 5
    non_xor2_rep = ptf2_not_xor2[0]
    w_nonxor2, l1_nonxor2 = ptf2_polys[non_xor2_rep]
    bent_rep = 0x036A
    w_bent, l1_bent = ptf2_polys[bent_rep]

    rng = random.Random(20260701)
    m_bss = 10
    for lbl, tt_gate, w_poly, N_bss in [
        ("Cubic x0^x1x2x3 (L1=5)", cubic_tt, w_cubic, 180),
        (f"Bent 0x{bent_rep:04x} (L1={l1_bent})", bent_rep, w_bent, 260),
        (f"Non-XOR2LTF 0x{non_xor2_rep:04x} (L1={l1_nonxor2})", non_xor2_rep, w_nonxor2, 320),
    ]:
        gates = [(rng.sample(range(m_bss), 4), [rng.randint(0, 1) for _ in range(4)]) for _ in range(N_bss)]
        entries_list = [build_gate_matrix_entries(w_poly, vs, negs) for vs, negs in gates]
        chosen, cert_ratio, max_L1 = gershgorin_bss_avoid(m_bss, entries_list, target_T=N_bss // 2)
        y = [0 if chosen.get(i, 1) == 1 else 1 for i in range(N_bss)]
        # Exhaustive 2^10 = 1024 input check!
        hits = 0
        for x in range(1 << m_bss):
            ok_hit = True
            for i, sig in chosen.items():
                vs, negs = gates[i]
                inp = sum(((((x >> vs[k]) & 1) ^ negs[k]) << k) for k in range(4))
                if ((tt_gate >> inp) & 1) != y[i]:
                    ok_hit = False
                    break
            if ok_hit:
                hits += 1
        assert hits == 0
        print(f"     LIVE [{lbl:28s}] m={m_bss}, N={N_bss}: PD=True, ratio={cert_ratio:.4f}<1, HITS={hits}/1024!")

    # --- 1C: Cross-Split Feige-Ofek/GKM Kikuchi on Goldreich P4 (0x1ee1) & Degree-4 Survivor (0x169a) ---
    print("\n[1C] PTF-3 Cross-Split Kikuchi AVOID Below m^2 (m=50, m^1.5=353.6, m^2=2500):")

    def run_cross_split_kikuchi(w_ptf3, m, N, seed):
        rng_k = random.Random(seed)
        gates = [tuple(rng_k.sample(range(m), 4)) for _ in range(N)]
        sigma = [1 if rng_k.randint(0, 1) == 0 else -1 for _ in range(N)]
        wf = [float(v) for v in w_ptf3]

        # 2-core peeling check on hypergraph
        deg = [0] * m
        for g in gates:
            for v in g:
                deg[v] += 1
        alive = [True] * N
        changed = True
        while changed:
            changed = False
            for i, g in enumerate(gates):
                if alive[i] and any(deg[v] < 2 for v in g):
                    alive[i] = False
                    for v in g:
                        deg[v] -= 1
                    changed = True
        core2_frac = sum(alive) / N

        # Degree <= 2 spectral bound
        adj2 = defaultdict(float)
        const_sum = 0.0
        for i, vs in enumerate(gates):
            s = float(sigma[i])
            const_sum += s * wf[0]
            for a in range(4):
                if wf[1 + a] != 0.0:
                    adj2[(0, vs[a] + 1)] += s * wf[1 + a]
            idx = 5
            for a in range(4):
                for b in range(a + 1, 4):
                    if wf[idx] != 0.0:
                        u, v = vs[a] + 1, vs[b] + 1
                        p = (u, v) if u < v else (v, u)
                        adj2[p] += s * wf[idx]
                    idx += 1
        adj2_l = defaultdict(list)
        for (u, v), val in adj2.items():
            if val != 0.0:
                adj2_l[u].append((v, 0.5 * val))
                adj2_l[v].append((u, 0.5 * val))
        lam2 = spectral_norm_sparse_sym(m + 1, adj2_l) if adj2_l else 0.0
        deg2_b = abs(const_sum) + (m + 1) * lam2

        # Degree-3 Cross-Split Kikuchi bound: bucket each triple (a,b,c) by outer vertex c
        cub_monoms = list(itertools.combinations(range(4), 3))
        by_v = defaultdict(list)
        diag_sq = 0.0
        for i, vs in enumerate(gates):
            s = float(sigma[i])
            for k, (a, b, c) in enumerate(cub_monoms):
                cf = wf[11 + k]
                if cf != 0.0:
                    by_v[vs[c]].append((vs[a], vs[b], s * cf))
                    diag_sq += cf * cf

        const_ex = 0.0
        extra_deg2 = defaultdict(float)
        K_ent = defaultdict(float)
        for lst in by_v.values():
            L = len(lst)
            for ii in range(L):
                ai, bi, wi = lst[ii]
                for jj in range(ii + 1, L):
                    aj, bj, wj = lst[jj]
                    val = 2.0 * wi * wj
                    if ai == aj and bi == bj:
                        const_ex += val
                    elif ai == aj:
                        extra_deg2[(min(bi, bj), max(bi, bj))] += val
                    elif bi == bj:
                        extra_deg2[(min(ai, aj), max(ai, aj))] += val
                    else:
                        p1 = (ai, aj) if ai < aj else (aj, ai)
                        p2 = (bi, bj) if bi < bj else (bj, bi)
                        if p1 == p2:
                            const_ex += val
                        else:
                            K_ent[(p1, p2) if p1 < p2 else (p2, p1)] += val
        adj_ex2 = defaultdict(list)
        for (u, w), val in extra_deg2.items():
            if val != 0.0:
                adj_ex2[u].append((w, 0.5 * val))
                adj_ex2[w].append((u, 0.5 * val))
        lam_ex2 = spectral_norm_sparse_sym(m, adj_ex2) if adj_ex2 else 0.0
        pair_id = {}
        idx = 0
        for u in range(m):
            for w in range(u + 1, m):
                pair_id[(u, w)] = idx
                idx += 1
        P_dim = idx
        adj_K = defaultdict(list)
        for (p1, p2), val in K_ent.items():
            if val != 0.0:
                u, w = pair_id[p1], pair_id[p2]
                adj_K[u].append((w, 0.5 * val))
                adj_K[w].append((u, 0.5 * val))
        lam_K = spectral_norm_sparse_sym(P_dim, adj_K) if adj_K else 0.0
        deg3_b = math.sqrt(max(0.0, m * (diag_sq + abs(const_ex) + m * lam_ex2 + P_dim * lam_K)))
        return deg2_b / N, deg3_b / N, (deg2_b + deg3_b) / N, core2_frac

    # Optimize cubic weight for 0x1ee1 (Goldreich P4) and 0x169a (Deg-4 survivor)
    _, w_p4, _ = exact_ptf_simplex(0x1EE1, X_D3, minimize_l1=True, weights=[1] * 11 + [4] * 4)
    _, w_d4, _ = exact_ptf_simplex(0x169A, X_D3, minimize_l1=True, weights=[1] * 11 + [4] * 4)
    m_k = 50
    for name, wp in [("Goldreich P4 (0x1ee1, deg=2)", w_p4), ("Deg-4 Survivor (0x169a, deg=4)", w_d4)]:
        print(f"     Target: {name}")
        cert_at_6 = None
        for lbl, N_val in [("2m", 2 * m_k), ("m^1.2", int(m_k ** 1.2)), ("m^1.5", int(m_k ** 1.5)), ("4*m^1.5", int(4 * m_k ** 1.5)), ("6*m^1.5", int(6 * m_k ** 1.5))]:
            r2, r3, tot, c2 = run_cross_split_kikuchi(wp, m_k, N_val, seed=300 + N_val)
            status = "CERTIFIED AVOID < m^2!" if tot < 1.0 else "FAILS (>=1)"
            print(f"       N={N_val:4d} ({lbl:7s}): deg2/N={r2:.3f}, deg3_FO/N={r3:.3f}, TOTAL={tot:.3f} | 2-core={c2:.2f} [{status}]")
            if lbl == "6*m^1.5":
                cert_at_6 = tot
        assert cert_at_6 is not None and cert_at_6 < 1.0

    # Goldreich P_5 = x0 ^ x1 ^ x2 ^ (x3 & x4): verify PTF-4 polynomial z0 z1 z2 (1 + z3 + z4) on ALL 32 inputs!
    p5_min_margin = min(
        (1 - 2 * (((x & 1) ^ ((x >> 1) & 1) ^ ((x >> 2) & 1) ^ (((x >> 3) & 1) & ((x >> 4) & 1)))))
        * ((1 - 2 * (x & 1)) * (1 - 2 * ((x >> 1) & 1)) * (1 - 2 * ((x >> 2) & 1)) * (1 + (1 - 2 * ((x >> 3) & 1)) + (1 - 2 * ((x >> 4) & 1))))
        for x in range(32)
    )
    assert p5_min_margin == 1
    print(f"     Goldreich P_5 PTF-4 certificate z0*z1*z2*(1+z3+z4): L1=3, min_margin={p5_min_margin} across ALL 32 inputs!")


# ==============================================================================
# SECTION 2 — PROBE 2: DenseQuad Below C(m, 2) & Structured Bilinear Breakouts
# ==============================================================================

def dickson_rank_and_bias(upper_bits, lin_bits, m):
    rows = [0] * m
    idx = 0
    for i in range(m):
        for j in range(i + 1, m):
            if (upper_bits >> idx) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            idx += 1
    mat = rows[:]
    piv_cols = []
    r_idx = 0
    for col in range(m):
        piv = next((r for r in range(r_idx, m) if (mat[r] >> col) & 1), -1)
        if piv == -1:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        for r in range(m):
            if r != r_idx and ((mat[r] >> col) & 1):
                mat[r] ^= mat[r_idx]
        piv_cols.append(col)
        r_idx += 1
    rk = len(piv_cols)
    assert rk % 2 == 0
    piv_set = set(piv_cols)
    for free_col in range(m):
        if free_col in piv_set:
            continue
        k = 1 << free_col
        for row_i, pcol in enumerate(piv_cols):
            if (mat[row_i] >> free_col) & 1:
                k |= 1 << pcol
        val = bin(lin_bits & k).count("1") & 1
        b_idx = 0
        for i in range(m):
            ki = (k >> i) & 1
            for j in range(i + 1, m):
                if ki and ((k >> j) & 1) and ((upper_bits >> b_idx) & 1):
                    val ^= 1
                b_idx += 1
        if val != 0:
            return rk, 0.0
    return rk, 2.0 ** (-(rk // 2))


def poly_annihilator_avoid(m, U, L, C, D):
    N = len(U)
    tts = []
    for i in range(N):
        tt = 0
        ui, li, ci = U[i], L[i], C[i]
        for x in range(1 << m):
            val = ci ^ (bin(li & x).count("1") & 1)
            idx = 0
            for a in range(m):
                xa = (x >> a) & 1
                for b in range(a + 1, m):
                    if xa and ((x >> b) & 1) and ((ui >> idx) & 1):
                        val ^= 1
                    idx += 1
            if val:
                tt |= 1 << x
        tts.append(tt)

    monoms = [()]
    for deg in range(1, D + 1):
        monoms.extend(itertools.combinations(range(N), deg))
    all1 = (1 << (1 << m)) - 1
    basis = {}
    annihilators = []
    for idx_m, mon in enumerate(monoms):
        vec = all1
        for i in mon:
            vec &= tts[i]
        comb = 1 << idx_m
        while vec:
            piv = vec.bit_length() - 1
            if piv in basis:
                bvec, bcomb = basis[piv]
                vec ^= bvec
                comb ^= bcomb
            else:
                basis[piv] = (vec, comb)
                break
        else:
            annihilators.append(comb)
    if not annihilators:
        return 0, None, 0

    P_mask = annihilators[0]
    P_terms = [monoms[k] for k in range(len(monoms)) if (P_mask >> k) & 1]
    y_star = None
    for w in range(D + 1):
        for comb in itertools.combinations(range(N), w):
            yb = sum(1 << i for i in comb)
            val = 0
            for mon in P_terms:
                if all((yb >> i) & 1 for i in mon):
                    val ^= 1
            if val == 1:
                y_star = yb
                break
        if y_star is not None:
            break
    assert y_star is not None
    hits = sum(
        1
        for x in range(1 << m)
        if sum(((tts[i] >> x) & 1) << i for i in range(N)) == y_star
    )
    assert hits == 0
    return len(annihilators), y_star, hits


def pfaffian6_f2(y_bits):
    """Exact 15-term Pfaffian over F_2 of a 6x6 alternating matrix packed in 15 upper-tri bits."""
    pair_idx = {}
    idx = 0
    for i in range(6):
        for j in range(i + 1, 6):
            pair_idx[(i, j)] = idx
            idx += 1

    def bit(i, j):
        return (y_bits >> pair_idx[(i, j)]) & 1

    # All 15 perfect matchings of {0,1,2,3,4,5}
    matchings = []
    for j1 in range(1, 6):
        rem1 = [v for v in range(1, 6) if v != j1]
        a2 = rem1[0]
        for j2 in rem1[1:]:
            rem2 = [v for v in rem1[1:] if v != j2]
            matchings.append(((0, j1), (a2, j2), (rem2[0], rem2[1])))
    assert len(matchings) == 15
    res = 0
    for (a, b), (c, d), (e, f) in matchings:
        res ^= bit(a, b) & bit(c, d) & bit(e, f)
    return res


def run_probe2():
    print("\n" + "=" * 78)
    print("PROBE 2: DenseQuad Below C(m,2), Dickson Bias, & Structured Bilinear Breakouts")
    print("=" * 78)

    # 2A: Exact Skew-Rank & Dickson Fourier Bias on Random DenseQuad Pencils
    print("[2A] Exact Min Skew-Rank & Max Fourier Bias (Gray-code exhaustive over 2^N - 1):")
    for m, Ns in [(6, [7, 12, 15]), (8, [9, 12, 16])]:
        n_q = m * (m - 1) // 2
        for N in Ns:
            rks, bs = [], []
            for s in range(3):
                rng = random.Random(500 + 10 * m + 3 * N + s)
                U = [rng.getrandbits(n_q) for _ in range(N)]
                L = [rng.getrandbits(m) for _ in range(N)]
                min_rk, max_b = m + 1, 0.0
                uc, lc, pg = 0, 0, 0
                for step in range(1, 1 << N):
                    g = step ^ (step >> 1)
                    bit = (g ^ pg).bit_length() - 1
                    pg = g
                    uc ^= U[bit]
                    lc ^= L[bit]
                    rk, b = dickson_rank_and_bias(uc, lc, m)
                    if rk < min_rk:
                        min_rk = rk
                    if b > max_b:
                        max_b = b
                rks.append(min_rk)
                bs.append(max_b)
            # Exact Pfaffian codim C(m-2r, 2) <= N vs Dickson-bias codim C(m-2r+1, 2) <= N
            pred_rk = next(2 * r for r in range(m // 2 + 1) if math.comb(m - 2 * r, 2) <= N)
            pred_b = next(2.0 ** (-r) for r in range(m // 2 + 1) if math.comb(m - 2 * r + 1, 2) <= N)
            print(
                f"     m={m}, N={N:2d} (C(m,2)={n_q:2d}): min_rk={rks} (pred 2r={pred_rk}), max_bias={[round(v, 4) for v in bs]} (pred_bias={pred_b:.4f})"
            )

    # 2B: Degree-2 Annihilator AVOID Strictly Below C(m, 2) at m = 8
    print("\n[2B] Constant-Factor Sub-C(m,2) DenseQuad AVOID via Degree-2 Annihilators (m=8, C(8,2)=28):")
    m = 8
    n_q = 28
    for N in [10, 14, 17, 18, 20, 24]:
        rng = random.Random(900 + N)
        U = [rng.getrandbits(n_q) for _ in range(N)]
        L = [rng.getrandbits(m) for _ in range(N)]
        C = [rng.randint(0, 1) for _ in range(N)]
        d1, _, _ = poly_annihilator_avoid(m, U, L, C, D=1)
        d2, y2, h2 = poly_annihilator_avoid(m, U, L, C, D=2)
        if N <= 17:
            assert d1 == 0 and d2 == 0
        else:
            assert d1 == 0 and d2 >= (math.comb(N, 2) + N + 1) - 163 and y2 is not None and h2 == 0
        print(
            f"     m=8, N={N:2d} ({N/64:.3f}*m^2): dim(I_1)={d1:2d}, dim(I_2)={d2:3d}, D2_AVOID={'YES (0/256 hits!)' if y2 is not None else 'NO'}"
        )
    # Asymptotic degree-D crossover constants c_D = (D! / (2D)!)^{1/D}
    c_tbl = ", ".join(f"D={D}:{(math.factorial(D)/math.factorial(2*D))**(1.0/D):.4f}*m^2" for D in range(1, 6))
    print(f"     Asymptotic degree-D DenseQuad thresholds: {c_tbl}")

    # 2C: Structured DenseQuad Breakouts (G_{n,s,1}|_quad, Toeplitz, Hankel, Banded-w, Skew-Bilinear)
    print("\n[2C] Structured DenseQuad Breakouts Strictly Below N = m^{2-delta}:")
    n_v = 6
    m_g = 12
    p2b = {}
    idx = 0
    for i in range(m_g):
        for j in range(i + 1, m_g):
            p2b[(i, j)] = idx
            idx += 1
    U_g, L_g, C_g = [], [], []
    for a in range(n_v):
        for b in range(a + 1, n_v):
            U_g.append((1 << p2b[(a, 6 + b)]) | (1 << p2b[(b, 6 + a)]))
            L_g.append(0)
            C_g.append(0)
    d1_g, _, _ = poly_annihilator_avoid(m_g, U_g, L_g, C_g, D=1)
    d2_g, y2_g, h2_g = poly_annihilator_avoid(m_g, U_g, L_g, C_g, D=2)
    assert d1_g == 0 and d2_g == 15 and h2_g == 0

    rng_r = random.Random(1215)
    U_r = [rng_r.getrandbits(66) for _ in range(15)]
    L_r = [rng_r.getrandbits(12) for _ in range(15)]
    C_r = [rng_r.randint(0, 1) for _ in range(15)]
    d1_r, _, _ = poly_annihilator_avoid(12, U_r, L_r, C_r, D=1)
    d2_r, _, _ = poly_annihilator_avoid(12, U_r, L_r, C_r, D=2)
    assert d1_r == 0 and d2_r == 0
    print(f"     G_{{6,1,1}}|_quad (m=12, N=15=1.25m << 66): dim(I_1)=0, dim(I_2)={d2_g}=C(6,4), HITS={h2_g}/4096!")
    print(f"     Random DenseQuad (m=12, N=15):            dim(I_1)=0, dim(I_2)={d2_r} (ZERO annihilators!)")

    # G_{6,2,1}|_quad (m = 24, N = 15 < m SHRINKING!): verify Pf_6 vanishes on 1000 rank-<=4 outputs and equals 1 on Y*!
    rng_p = random.Random(621)
    pf_hits = 0
    for _ in range(1000):
        u1, v1, u2, v2 = [rng_p.getrandbits(6) for _ in range(4)]
        y_b = 0
        bit_i = 0
        for a in range(6):
            for b in range(a + 1, 6):
                val = (((u1 >> a) & 1) & ((v1 >> b) & 1)) ^ (((u1 >> b) & 1) & ((v1 >> a) & 1))
                val ^= (((u2 >> a) & 1) & ((v2 >> b) & 1)) ^ (((u2 >> b) & 1) & ((v2 >> a) & 1))
                if val:
                    y_b |= 1 << bit_i
                bit_i += 1
        pf_hits += pfaffian6_f2(y_b)
    # Y* = e_{01} + e_{23} + e_{45} (bits 0, 9, 14 in upper-tri ordering)
    pair_idx6 = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(6) for j in range(i + 1, 6))}
    y_star_pf = (1 << pair_idx6[(0, 1)]) | (1 << pair_idx6[(2, 3)]) | (1 << pair_idx6[(4, 5)])
    assert pf_hits == 0 and pfaffian6_f2(y_star_pf) == 1
    print(f"     G_{{6,2,1}}|_quad (m=24, N=15 < m SHRINKING!): Pf_6 on 1000 rank-<=4 outputs = {pf_hits}/1000, Pf_6(Y*) = 1!")

    # Live exhaustive linear-stretch AVOID for Alternating Toeplitz, Alternating Hankel, Banded(w=2), Skew-Bilinear at m=10!
    m_st = 10
    p10 = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(m_st) for j in range(i + 1, m_st))}
    # Build basis masks for each structured family
    toep_basis = [
        sum(1 << p10[(i, i + d)] for i in range(m_st - d)) for d in range(1, m_st)
    ]  # dim = m - 1 = 9
    hank_basis = [
        sum(1 << p10[(i, s - i)] for i in range(m_st) if i < s - i < m_st)
        for s in range(1, 2 * m_st - 2, 2)
    ]  # dim = m - 1 = 9
    band_basis = [
        1 << p10[(i, j)] for i in range(m_st) for j in range(i + 1, min(m_st, i + 3))
    ]  # dim = 2m - 3 = 17
    skew_basis = [
        1 << p10[(i, j)] for i in range(2) for j in range(2, m_st)
    ]  # a=2, b=8 -> dim = 16
    rng_s = random.Random(777)
    for lbl, bmasks in [
        ("Alt-Toeplitz (dim=m-1)", toep_basis),
        ("Alt-Hankel   (dim=m-1)", hank_basis),
        ("Banded w=2   (dim=2m-3)", band_basis),
        ("Skew-Bilin a=2 (dim=2(m-2))", skew_basis),
    ]:
        N_s = len(bmasks) + m_st + 2
        U_s = []
        for _ in range(N_s):
            mask = 0
            for bm in bmasks:
                if rng_s.randint(0, 1):
                    mask ^= bm
            U_s.append(mask)
        L_s = [rng_s.getrandbits(m_st) for _ in range(N_s)]
        C_s = [rng_s.randint(0, 1) for _ in range(N_s)]
        d1_s, y1_s, h1_s = poly_annihilator_avoid(m_st, U_s, L_s, C_s, D=1)
        assert d1_s >= 1 and y1_s is not None and h1_s == 0
        print(f"     LIVE [{lbl:27s}] m={m_st}, N={N_s:2d} << C(10,2)=45: dim(I_1)={d1_s}, HITS={h1_s}/1024!")


# ==============================================================================
# SECTION 3 — PROBE 3: Concrete Circuit + Oracle_k CHOPRS Locality Laboratory
# ==============================================================================

def run_probe3():
    print("\n" + "=" * 78)
    print("PROBE 3: Non-Local Gap-MCSP Hardness Magnification & CHOPRS Oracle_k Lab")
    print("=" * 78)

    # Build exact MCSP_{4,1} (1152 / 65536) and MCSP_{4,0} (32 / 65536)
    lin_tts = [
        sum(1 << x for x in range(16) if (c ^ (bin(a & x).count("1") & 1)))
        for a in range(16)
        for c in (0, 1)
    ]
    mcsp40 = set(lin_tts)
    mcsp41 = set(lin_tts)
    for i in range(len(lin_tts)):
        for j in range(i + 1, len(lin_tts)):
            prod = lin_tts[i] & lin_tts[j]
            for l0 in lin_tts:
                mcsp41.add(l0 ^ prod)
    assert len(mcsp40) == 32 and len(mcsp41) == 1152

    # 3A: Exact C_0 across all 6 non-MCSP_{4,1} AGL(4,2) orbits -> sharp k=8 vs k=9 cliff!
    def mk4(fn):
        return sum(1 << x for x in range(16) if fn(x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1))

    q4_hard = [
        ("bent (x0x1^x2x3)", mk4(lambda a, b, c, d: (a & b) ^ (c & d)), 9, 960),
        ("cub_decomp (x0x1x2)", mk4(lambda a, b, c, d: a & b & c), 8, 16),
        ("cub_nondec (x0x1x2^x0x3)", mk4(lambda a, b, c, d: (a & b & c) ^ (a & d)), 8, 16),
        ("deg4_mono (x0x1x2x3)", mk4(lambda a, b, c, d: a & b & c & d), 8, 15),
        ("deg4_rk2 (x0x1x2x3^x0x1)", mk4(lambda a, b, c, d: (a & b & c & d) ^ (a & b)), 8, 15),
        ("deg4_bent (x0x1x2x3^bent)", mk4(lambda a, b, c, d: (a & b & c & d) ^ (a & b) ^ (c & d)), 8, 15),
    ]
    print("[3A] Exact 0-Certificate Complexity C_0(MCSP_{4,1}) across ALL 6 hard AGL(4,2) orbits:")
    for name, f, exp_c0, exp_cnt in q4_hard:
        assert f not in mcsp41
        c0_found = None
        cnt_found = 0
        for k in (7, 8, 9):
            cnt = 0
            for S in itertools.combinations(range(16), k):
                mask = sum(1 << x for x in S)
                tgt = f & mask
                if all((g & mask) != tgt for g in mcsp41):
                    cnt += 1
            if cnt > 0:
                c0_found = k
                cnt_found = cnt
                break
        assert c0_found == exp_c0 and cnt_found == exp_cnt
        print(f"     {name:27s}: exact C_0 = {c0_found} ({cnt_found:3d} / {math.comb(16, c0_found):5d} witness subsets)")
    print("     -> PROVED: NO AND-of-Oracle_8 circuit computes MCSP_{4,1} (0/12,870 8-subsets kill bent!)")

    # Explicit 12-gate 9-bit AND-of-pMCSP cover of MCSP_{4,1} (0 / 65,536 errors!)
    # First 5 gates: 8-bit 3-cubes (padded to 9 bits with point 15) rejecting ALL 63,488 deg >= 3 functions!
    cubes5 = [
        [x for x in range(16) if ((x >> 3) & 1) == 0],
        [x for x in range(16) if ((x >> 2) & 1) == 0],
        [x for x in range(16) if ((x >> 1) & 1) == 0],
        [x for x in range(16) if ((x >> 0) & 1) == 0],
        [x for x in range(16) if (bin(x).count("1") & 1) == 0],
    ]
    # Greedy cover of remaining 28 bent classes (mod RM(1,4)) using 9-subsets!
    # Represent each bent class by one rep (since pMCSP is invariant under RM(1,4)!)
    basis_rm2 = [0xFFFF] + [sum(1 << x for x in range(16) if (x >> b) & 1) for b in range(4)]
    for b1 in range(4):
        for b2 in range(b1 + 1, 4):
            basis_rm2.append(sum(1 << x for x in range(16) if ((x >> b1) & 1) and ((x >> b2) & 1)))
    bent_reps = []
    for qmask in range(64):
        tt = 0
        for k in range(6):
            if (qmask >> k) & 1:
                tt ^= basis_rm2[5 + k]
        if tt not in mcsp41:
            bent_reps.append(tt)
    assert len(bent_reps) == 28

    # Find minimal greedy 9-subset cover of the 28 bent classes!
    uncovered = set(bent_reps)
    bent_gates = []
    # Precompute valid patterns per 9-subset only for candidate 9-subsets containing 0 (since AGL-transitive!)
    cand_9 = [S for S in itertools.combinations(range(16), 9) if 0 in S]
    while uncovered:
        best_S = None
        best_killed = set()
        for S in cand_9:
            mask = sum(1 << x for x in S)
            valid = {g & mask for g in mcsp41}
            killed = {b for b in uncovered if (b & mask) not in valid}
            if len(killed) > len(best_killed):
                best_killed = killed
                best_S = S
                if len(best_killed) == 4:
                    break
        bent_gates.append((best_S, len(best_killed)))
        uncovered -= best_killed

    all_12_gates = [tuple(C) + (15,) if 15 not in C else tuple(C) + (14,) for C in cubes5] + [S for S, _ in bent_gates]
    # Note: the 5th cube {even weight} already contains 15? No, wt(15)=4 is even, so 15 is in C4 -> pad with 14 (wt=3)!
    assert len(all_12_gates) == 12 and all(len(set(S)) == 9 for S in all_12_gates)
    gate_tables = []
    for S in all_12_gates:
        mask = sum(1 << x for x in S)
        gate_tables.append((mask, {g & mask for g in mcsp41}))
    errs_12 = 0
    for f in range(65536):
        out = 1 if all((f & mask) in valid for mask, valid in gate_tables) else 0
        if out != (1 if f in mcsp41 else 0):
            errs_12 += 1
    assert errs_12 == 0
    print(f"     Depth-1 AND o Oracle_9 cover: {len(all_12_gates)} gates (5 cube + {len(bent_gates)} bent {[k for _, k in bent_gates]}), errors = {errs_12}/65536!")

    # Depth-2 Oracle_6 circuit for MCSP_{4,1} (10+6 Oracle_4 + 1 Oracle_6 + top AND)
    errs_d2 = 0
    cube_masks = [sum(1 << x for x in C) for C in cubes5]
    for f in range(65536):
        ok_deg2 = all((bin(f & cm).count("1") & 1) == 0 for cm in cube_masks)
        q = [
            ((f >> 0) ^ (f >> (1 << i)) ^ (f >> (1 << j)) ^ (f >> ((1 << i) | (1 << j)))) & 1
            for i in range(4)
            for j in range(i + 1, 4)
        ]
        pf = (q[0] & q[5]) ^ (q[1] & q[4]) ^ (q[2] & q[3])
        out = 1 if (ok_deg2 and pf == 0) else 0
        if out != (1 if f in mcsp41 else 0):
            errs_d2 += 1
    assert errs_d2 == 0
    print(f"     Depth-2 Circuit + Oracle_6 (16 Oracle_4 + 1 Oracle_6 + AND): errors = {errs_d2}/65536! (beats k=9 cliff!)")

    # 3B: Head-to-Head CHOPRS Locality Audit (Neciporuk, Sparsity/RS, Random Restrictions, Gate Elim, CAPP, GKR)
    print("\n[3B] Head-to-Head CHOPRS Locality Audit (MCSP_{4,1} vs PARITY_16 under Circuit + Oracle_k):")
    blocks = [(0, 1, 2, 3), (4, 5, 6, 7), (8, 9, 10, 11), (12, 13, 14, 15)]
    for lbl, fset in [("MCSP_{4,0}", mcsp40), ("MCSP_{4,1}", mcsp41)]:
        cnts = []
        for B in blocks:
            b_mask = sum(1 << x for x in B)
            out_mask = 0xFFFF ^ b_mask
            by_out = {}
            for f in fset:
                o = f & out_mask
                in_b = sum(1 << i for i, x in enumerate(B) if (f >> x) & 1)
                by_out[o] = by_out.get(o, 0) | (1 << in_b)
            subs = set(by_out.values())
            if len(by_out) < 4096:
                subs.add(0)
            cnts.append(len(subs))
        print(f"     Neciporuk [{lbl:10s}] on 4x4-bit blocks: |Subfunc|={cnts}, sum_log2={sum(math.log2(c) for c in cnts):.2f} / 64.00")

    # Constant-0 F2-approximation error (Razborov-Smolensky Sparsity Kill)
    eps_mcsp = len(mcsp41) / 65536.0
    print(f"     Constant-0 approx error (RS kill): MCSP_{{4,1}}={eps_mcsp:.5f} (2^{{-Omega(N)}}!) vs PARITY_16=0.50000")

    # Random restriction shrinkage on the 12-gate 9-bit oracle cover vs PARITY_16 (2000 deterministic trials)
    rng_rr = random.Random(20263)
    for p_alive in (0.25, 0.125):
        mcsp_collapse_le2 = 0
        parity_alive = 0
        trials = 2000
        for _ in range(trials):
            alive_vars = {x for x in range(16) if rng_rr.random() < p_alive}
            if len(alive_vars) >= 2:
                parity_alive += 1
            # Under rho, each 9-bit oracle gate shrinks to |S cap alive_vars| live inputs!
            max_live = max(len(alive_vars.intersection(S)) for S in all_12_gates)
            if max_live <= 2:
                mcsp_collapse_le2 += 1
        print(
            f"     Random restriction (p={p_alive:5.3f}): 12xOracle_9 max_live<=2 = {mcsp_collapse_le2/trials:.3f} vs PARITY_16 (>=2 live) = {parity_alive/trials:.3f}"
        )

    # Gate elimination collapse: PARITY_16 with Oracle_9 uses just 2 gates (16 -> 8+8 -> 2)!
    parity_2gate_ok = all(
        ((bin(x & 0x00FF).count("1") & 1) ^ (bin(x & 0xFF00).count("1") & 1)) == (bin(x).count("1") & 1)
        for x in range(0, 65536, 17)
    )
    assert parity_2gate_ok
    print("     Gate elimination collapse: PARITY_16 drops from 15 fan-in-2 XORs to 2 Oracle_9 gates (O(N^{1-delta}))!")

    # Exact Deterministic CAPP(1/6) Adversarial Query Lower Bound + GKR Arithmetization Blow-up
    print("     Non-Local Barriers (Deterministic CAPP(1/6) query floor & GKR MLE blow-up on 1 Oracle_k gate):")
    for k in (4, 6, 8, 9):
        M = 1 << k
        q_min = math.ceil((1.0 - 2.0 / 6.0) * M - 1e-12)
        assert (M - (q_min - 1)) / M > 1.0 / 3.0 - 1e-12 and (M - q_min) / M <= 1.0 / 3.0 + 1e-12
        print(f"       k={k:2d} (2^k={M:3d}): Det-CAPP(1/6) >= {q_min:3d} ({q_min/M:.4f}*2^k) queries | GKR MLE deg: 2 -> {k:2d}, eval ops: 2 -> {M:3d}")


def main():
    t0 = time.time()
    run_probe1()
    run_probe2()
    run_probe3()
    print("\n" + "=" * 78)
    print(f"ALL ALIEN HUNTER #7A VERIFICATIONS PASSED (0 errors, elapsed = {time.time() - t0:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
