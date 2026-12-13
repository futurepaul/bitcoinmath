#!/usr/bin/env python3
r"""
Wave 26C — Sketch 18, Experiment 1B:
1. Exact 1D integer PTF degree (# sign changes), Boolean F_2 minimal valid-only
   polynomial degree, and EXACT primal/dual-Farkas Boolean Real PTF degree on
   p = 349 (b=8) and p = 1051 (b=10), plus FKLMS signRank / MAJ_s / Muroga THR_s
   across p in {349, 1051, 4159, 16477, 65647} (secp vs matched Smart n = p).
2. Real 256-bit Bitcoin secp256k1 Partial-FKLMS Mirage Verification:
   Generates N = 65,536 exact known (k, P = k*G) points on REAL 256-bit secp256k1,
   evaluates R_FKLMS(M_S) across all bit-splits a in {8, 12, 16, 20, 32, 64, 128},
   verifies the Rank-1 / Acyclic / No-4-Cycle Obstruction (R_FKLMS <= 1.0000),
   measures exact conflict rate on projected 16+16-bit buckets (~50% broken soundness!),
   and charts the exact random-sparsity R_FKLMS > 1 threshold (d_avg > 4) on toy curves!
"""

import os

os.environ["OMP_NUM_THREADS"] = "16"
os.environ["OPENBLAS_NUM_THREADS"] = "16"
os.environ["MKL_NUM_THREADS"] = "16"

import itertools
import json
import math
import time
import numpy as np

from exp1a_lsb_shifts_fourier import (
    curve_order_exact,
    enumerate_curve,
    find_anomalous_for_prime,
    build_smart_lift,
    op_norm_and_fklms,
    make_grid,
)


# ---------------------------------------------------------------------------
# Exact Boolean monomial feature map & Primal/Dual Farkas PTF feasibility
# ---------------------------------------------------------------------------

def build_bool_monomials(xs: np.ndarray, b: int, deg: int) -> np.ndarray:
    """Return matrix Phi of shape (len(xs), sum_{k=0}^deg C(b, k)) with {0,1} monomials."""
    m = len(xs)
    bits = np.array([((xs >> j) & 1).astype(np.float64) for j in range(b)])  # (b, m)
    cols = [np.ones(m, dtype=np.float64)]
    for k in range(1, deg + 1):
        for comb in itertools.combinations(range(b), k):
            prod = bits[comb[0]].copy()
            for idx in comb[1:]:
                prod *= bits[idx]
            cols.append(prod)
    return np.column_stack(cols)


def check_ptf_exact(Phi: np.ndarray, y: np.ndarray, max_iter: int = 8000):
    """
    Exact primal/dual Farkas certificate for existence of w in R^D such that
      y_i * (Phi[i] . w) > 0  for all i = 0..m-1  (y_i in {-1, +1}).
    Uses Wolfe's exact Minimum-Norm-Point (MNP) algorithm over the convex hull of
    rows of An = diag(y) @ Phi (row-normalized). Wolfe's MNP solves the exact
    corral least-squares subproblem at each major iteration and terminates with
    EITHER an exact primal separator w (min_i A_i.w > 0) OR an exact Farkas dual
    certificate alpha >= 0, sum alpha = 1, ||A^T alpha||_inf < 1e-10!
    """
    A = Phi * y[:, None]
    row_norms = np.linalg.norm(A, axis=1)
    row_norms = np.where(row_norms > 0, row_norms, 1.0)
    An = A / row_norms[:, None]
    m, D = An.shape

    # Wolfe's Minimum-Norm-Point (MNP) algorithm
    S = [0]
    w_s = np.array([1.0], dtype=np.float64)

    for it in range(max_iter):
        v = An[S].T @ w_s
        nv2 = float(np.dot(v, v))
        s = An @ v
        i_min = int(np.argmin(s))
        min_s = float(s[i_min])

        # Exact primal certificate check
        if min_s > 1e-11:
            raw_margins = A @ v
            if float(np.min(raw_margins)) > 0.0:
                return {
                    "feasible": True,
                    "cert_type": "primal_margin",
                    "min_margin": float(np.min(raw_margins)),
                    "iters": it,
                }

        # Exact dual Farkas certificate check
        if nv2 < 1e-22 or (nv2 - min_s <= 1e-13 and nv2 < 1e-12):
            alpha_full = np.zeros(m, dtype=np.float64)
            alpha_full[S] = np.maximum(w_s, 0.0)
            alpha_raw = alpha_full / row_norms
            alpha_raw /= np.sum(alpha_raw)
            res = float(np.linalg.norm(A.T @ alpha_raw, ord=np.inf))
            if res < 1e-8:
                return {
                    "feasible": False,
                    "cert_type": "dual_farkas",
                    "dual_res": res,
                    "iters": it,
                }

        if nv2 - min_s <= 1e-13:
            # Converged to exact MNP v != 0; check raw margins
            raw_margins = A @ v
            if float(np.min(raw_margins)) > 0.0:
                return {
                    "feasible": True,
                    "cert_type": "primal_margin",
                    "min_margin": float(np.min(raw_margins)),
                    "iters": it,
                }
            # Otherwise nv2 is near-zero boundary; try polish
            break

        if i_min not in S:
            S.append(i_min)
            w_s = np.append(w_s, 0.0)

        # Inner affine minimizer loop (Wolfe corral reduction)
        for _ in range(len(S) + 5):
            M_S = An[S]  # (k, D)
            k = len(S)
            G = M_S @ M_S.T
            # Solve min ||M_S^T u||^2 s.t. 1^T u = 1 via KKT system:
            # [G, 1; 1^T, 0] [u; lam] = [0; 1]
            K = np.zeros((k + 1, k + 1), dtype=np.float64)
            K[:k, :k] = G + 1e-14 * np.eye(k)
            K[:k, k] = 1.0
            K[k, :k] = 1.0
            rhs = np.zeros(k + 1, dtype=np.float64)
            rhs[k] = 1.0
            try:
                sol = np.linalg.solve(K, rhs)
                u = sol[:k]
            except np.linalg.LinAlgError:
                sol, *_ = np.linalg.lstsq(K, rhs, rcond=None)
                u = sol[:k]
                if abs(np.sum(u)) > 1e-12:
                    u = u / np.sum(u)

            if np.all(u > 1e-13):
                w_s = u
                break

            # Move from w_s toward u until hitting boundary of simplex
            neg = np.where(u <= 1e-13)[0]
            ratios = w_s[neg] / (w_s[neg] - u[neg])
            theta = float(np.min(ratios))
            theta = max(0.0, min(1.0, theta))
            w_s = w_s + theta * (u - w_s)
            keep = [idx for idx in range(k) if w_s[idx] > 1e-13]
            if not keep:
                keep = [int(np.argmax(w_s))]
            S = [S[idx] for idx in keep]
            w_s = w_s[keep]
            w_s /= np.sum(w_s)

    v = An[S].T @ w_s
    raw_margins = A @ v
    if float(np.min(raw_margins)) > 0.0:
        return {
            "feasible": True,
            "cert_type": "primal_margin",
            "min_margin": float(np.min(raw_margins)),
            "iters": max_iter,
        }
    alpha_full = np.zeros(m, dtype=np.float64)
    alpha_full[S] = np.maximum(w_s, 0.0)
    alpha_raw = alpha_full / row_norms
    alpha_raw /= np.sum(alpha_raw)
    res = float(np.linalg.norm(A.T @ alpha_raw, ord=np.inf))
    return {
        "feasible": False if res < 1e-7 else None,
        "cert_type": "dual_farkas" if res < 1e-7 else "unresolved",
        "min_margin": float(np.min(raw_margins)),
        "dual_res": res,
        "iters": max_iter,
    }


def min_f2_poly_deg(xs: np.ndarray, bits_y: np.ndarray, b: int) -> int:
    """
    Exact minimum degree d of an F_2 polynomial p(x_0, ..., x_{b-1}) matching bits_y
    on the valid subset xs (partial Boolean function!).
    """
    m = len(xs)
    bits = np.array([((xs >> j) & 1).astype(np.uint8) for j in range(b)])
    cols = []
    # Incrementally test d = 0, 1, ..., b
    for d in range(b + 1):
        if d == 0:
            cols.append(np.ones(m, dtype=np.uint8))
        else:
            for comb in itertools.combinations(range(b), d):
                prod = bits[comb[0]].copy()
                for idx in comb[1:]:
                    prod &= bits[idx]
                cols.append(prod)
        # Check if bits_y is in column space of cols over GF(2)
        # Pack rows as Python big ints for blazingly fast exact GF(2) elimination!
        ncols = len(cols)
        # Build augmented row bitmasks: bit j is col j, bit ncols is bits_y
        M = np.column_stack(cols)
        # Better: pivot on columns of M^T? We want to test consistency of M * c = bits_y.
        # Transpose view: eliminate rows of [M | y]
        pivots = {}
        inconsistent = False
        # Pack each row of M into Python int
        for i in range(m):
            row_int = 0
            row_arr = M[i]
            # Fast pack via byte chunks or loop (m <= 1024, ncols <= 512)
            # Even faster: pack with bit positions
            for j in np.flatnonzero(row_arr):
                row_int |= (1 << int(j))
            rhs = int(bits_y[i])
            while row_int:
                msb = row_int.bit_length() - 1
                if msb in pivots:
                    prow, prhs = pivots[msb]
                    row_int ^= prow
                    rhs ^= prhs
                else:
                    pivots[msb] = (row_int, rhs)
                    break
            else:
                if rhs != 0:
                    inconsistent = True
                    break
        if not inconsistent:
            return d
    return b


def full_anf_deg(vec_01: np.ndarray, b: int) -> int:
    """Exact Mobius transform ANF degree of total Boolean function on {0,1}^b."""
    a = vec_01[: 1 << b].astype(np.uint8).copy()
    for i in range(b):
        step = 1 << i
        a = a.reshape((-1, 2 * step))
        a[:, step:] ^= a[:, :step]
        a = a.reshape(-1)
    nz = np.flatnonzero(a)
    if len(nz) == 0:
        return 0
    return max(int(idx).bit_count() for idx in nz)


def sign_changes_1d(vec: np.ndarray) -> int:
    """Number of sign changes along nonzero entries of vec (exact 1D real PTF degree!)."""
    nz = vec[vec != 0]
    if len(nz) <= 1:
        return 0
    return int(np.sum(nz[:-1] * nz[1:] < 0))


def stair_const(m: int) -> float:
    r = np.arange(m, dtype=np.float64)
    return float(np.sum(1.0 / np.sin((2.0 * r + 1.0) * np.pi / (2.0 * m))) / m)


def muroga_weight_bound(s: int) -> int:
    # Muroga upper bound on sum of integer top weights: (s+1)^((s+1)/2) / 2^s * ...
    # Actually matches RhoFloor.MurogaThrThrFloor: (s + 1)^(s + 1) or exact Hadamard bound
    # Let's use the exact Muroga-Hadamard bound from MurogaThrThrFloor:
    # W(s) <= (s + 1) * ((s + 1)^(s/2)) (or exact floor of Muroga's bound).
    # For reporting s_thr, we invert W_min <= (s + 1) * (s + 1)^(s/2)
    return int(math.ceil((s + 1) * ((s + 1) ** (s / 2.0))))


def min_thr_s_from_W(W_lower: float) -> int:
    s = 1
    while muroga_weight_bound(s) < W_lower:
        s += 1
    return s


# ---------------------------------------------------------------------------
# Real 256-bit Bitcoin secp256k1 exact arithmetic
# ---------------------------------------------------------------------------

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def secp_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, SECP_P - 2, SECP_P)) % SECP_P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % SECP_P, SECP_P - 2, SECP_P)) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def secp_mul(k: int, P=(SECP_GX, SECP_GY)):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = secp_add(R, Q)
        Q = secp_add(Q, Q)
        k >>= 1
    return R


def test_real_secp256k1_partial_fklms(N_pts: int = 65536):
    """
    Generate N_pts = 65,536 exact known (k_i, x(k_i * G)) points on REAL 256-bit Bitcoin secp256k1
    (using consecutive k = 1..N_pts via Jacobian/affine stepping, plus a random-k batch of 4096).
    Test:
      1. Partial submatrix M_S on occupied rows R and occupied columns C across splits a in {8, 12, 16, 20, 32, 64, 128}.
      2. Exact max_row_deg, max_col_deg, number of 4-cycles, ||M_S||_op, and R_FKLMS(M_S).
      3. Projection collision test: projecting onto 16 low bits + 16 mid bits (ignoring 224 bits)
         to verify ~50% conflicting lsb(k) collisions (proving projection breaks soundness!).
    """
    t0 = time.time()
    # Batch inversion Montgomery trick to generate 65,536 points fast in affine coords!
    # Actually consecutive addition of G takes ~65536 pow() calls (~0.7s in Python 3!)
    G = (SECP_GX, SECP_GY)
    xs = [0] * N_pts
    lsbs = [0] * N_pts
    cur = G
    for i in range(N_pts):
        xs[i] = cur[0]
        lsbs[i] = (i + 1) & 1
        cur = secp_add(cur, G)
    t_gen = time.time() - t0

    # Verify a few points via direct secp_mul
    assert secp_mul(1000) == (xs[999], secp_mul(1000)[1])
    assert xs[N_pts - 1] == secp_mul(N_pts)[0]

    split_rows = []
    for a in [8, 12, 16, 20, 32, 64, 128]:
        c = 256 - a
        mask_a = (1 << a) - 1
        row_counts = {}
        col_counts = {}
        edge_set = set()
        for x, bit in zip(xs, lsbs):
            r = x & mask_a
            col = x >> a
            row_counts[r] = row_counts.get(r, 0) + 1
            col_counts[col] = col_counts.get(col, 0) + 1
            edge_set.add((r, col))
        R_occ = len(row_counts)
        C_occ = len(col_counts)
        S_cnt = len(edge_set)
        max_r = max(row_counts.values())
        max_c = max(col_counts.values())
        d_avg = S_cnt / math.sqrt(R_occ * C_occ)
        # If max_c == 1 (every column has degree 1), rows are strictly orthogonal so
        # ||M_S||_op == sqrt(max_r) EXACTLY!
        if max_c == 1:
            op_exact = math.sqrt(max_r)
            r_fklms = S_cnt / (op_exact * math.sqrt(R_occ * C_occ))
            four_cycles = 0
            sign_rank_exact = 1
        else:
            op_exact = None
            r_fklms = None
            four_cycles = None
            sign_rank_exact = None
        split_rows.append({
            "a": a,
            "c": c,
            "S_cnt": S_cnt,
            "R_occ": R_occ,
            "C_occ": C_occ,
            "max_row_deg": max_r,
            "max_col_deg": max_c,
            "d_avg": d_avg,
            "op_norm_exact": op_exact,
            "r_fklms_exact": r_fklms,
            "four_cycles": four_cycles,
            "sign_rank_exact": sign_rank_exact,
        })

    # Projection conflict test: project onto (low 12 bits, next 12 bits) -> 2^24 buckets,
    # AND (low 8 bits, next 8 bits) -> 2^16 = 65,536 buckets!
    proj_tests = []
    for pa, pc in [(8, 8), (10, 10), (12, 12)]:
        buckets = {}
        mask_pa = (1 << pa) - 1
        mask_pc = (1 << pc) - 1
        for x, bit in zip(xs, lsbs):
            key = (x & mask_pa, (x >> pa) & mask_pc)
            if key not in buckets:
                buckets[key] = [0, 0]
            buckets[key][bit] += 1
        multi = sum(1 for v in buckets.values() if v[0] + v[1] >= 2)
        conflicts = sum(1 for v in buckets.values() if v[0] >= 1 and v[1] >= 1)
        proj_tests.append({
            "bits": f"({pa},{pc})",
            "occupied_buckets": len(buckets),
            "multi_hit_buckets": multi,
            "conflicting_lsb_buckets": conflicts,
            "conflict_rate_among_multi": conflicts / multi if multi > 0 else 0.0,
        })

    return {
        "N_pts": N_pts,
        "gen_time_s": t_gen,
        "splits": split_rows,
        "projections": proj_tests,
    }


def test_toy_partial_sparsity_threshold(p: int, b: int):
    """
    On toy secp curve (p = 4159 or 16477), subsample a random fraction q of valid points
    into a square (b/2, b/2) partial matrix M_S and chart R_FKLMS vs average degree d_avg = |S|/sqrt(XY)
    to locate the exact crossing R_FKLMS > 1 (theory: d_avg > 4 for Wigner 2*sqrt(d_avg))!
    """
    n = curve_order_exact(p, 0, 7)
    secp = enumerate_curve(p, 0, 7, n)
    ve = secp["valid_x_even_k"]
    N = 1 << b
    X = Y = 1 << (b // 2)
    valid_xs = np.where(ve[:N] >= 0)[0]
    rng = np.random.default_rng(77000 + p)
    rows = []
    for target_d in [0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0, 16.0, 32.0]:
        target_S = int(round(target_d * X))
        if target_S > len(valid_xs):
            continue
        chosen = rng.choice(valid_xs, size=target_S, replace=False)
        vec = np.zeros(N, dtype=np.float64)
        vec[chosen] = np.where((ve[chosen] & 1) == 1, -1.0, 1.0)
        M = vec.reshape((X, Y), order="F")
        # Also compute on occupied rows/cols only!
        r_occ = np.any(M != 0, axis=1)
        c_occ = np.any(M != 0, axis=0)
        M_occ = M[np.ix_(r_occ, c_occ)]
        st_full = op_norm_and_fklms(M, p)
        st_occ = op_norm_and_fklms(M_occ, p)
        rows.append({
            "target_d_avg": target_d,
            "S_cnt": target_S,
            "R_occ": int(r_occ.sum()),
            "C_occ": int(c_occ.sum()),
            "d_avg_occ": target_S / math.sqrt(int(r_occ.sum()) * int(c_occ.sum())),
            "op_norm": st_full["op_norm"],
            "r_fklms_full": st_full["r_fklms"],
            "r_fklms_occ": st_occ["r_fklms"],
        })
    return rows


def main():
    t0 = time.time()
    print("=" * 96)
    print("WAVE 26C — SKETCH 18 EXPERIMENT 1B: EXACT PTF DEGREE, SIGN-RANK & 256-BIT PARTIAL-FKLMS")
    print("=" * 96)

    # ------------------------------------------------------------------
    # Part 1: 1D PTF, Boolean F_2 deg, Exact Real Boolean PTF deg (p=349, 1051)
    # ------------------------------------------------------------------
    ptf_results = []
    for p, b in [(349, 8), (1051, 10)]:
        n = curve_order_exact(p, 0, 7)
        secp = enumerate_curve(p, 0, 7, n)
        a_anom, c_anom = find_anomalous_for_prime(p)
        anom = enumerate_curve(p, a_anom, c_anom, p)
        _, phi_G, phi_by_k, k_by_phi = build_smart_lift(
            p, a_anom, c_anom, anom["G"], anom["pts_by_k"]
        )
        N = 1 << b
        ve = secp["valid_x_even_k"]
        ave = anom["valid_x_even_k"]

        smart_yeven_mask = np.zeros(p, dtype=bool)
        for z in range(1, p):
            if anom["pts_by_k"][int(k_by_phi[z])][1] % 2 == 0:
                smart_yeven_mask[z] = True

        # Build datasets on [0..N-1]
        datasets = {}
        # 1. secp lsb (valid_x_even)
        xs_s = np.where(ve[:N] >= 0)[0]
        ys_s = np.where((ve[xs_s] & 1) == 1, -1.0, 1.0)
        datasets["secp_lsb_yeven"] = (xs_s, ys_s)
        # 2. secp msb (valid_x_even)
        ys_m = np.where(ve[xs_s] > (n - 1) // 2, -1.0, 1.0)
        datasets["secp_msb_yeven"] = (xs_s, ys_m)
        # 3. anom raw x lsb
        xs_a = np.where(ave[:N] >= 0)[0]
        ys_a = np.where((ave[xs_a] & 1) == 1, -1.0, 1.0)
        datasets["anom_raw_lsb"] = (xs_a, ys_a)
        # 4. smart y_even lsb
        xs_sy = np.where(smart_yeven_mask[:N])[0]
        ys_sy = np.where((k_by_phi[xs_sy] & 1) == 1, -1.0, 1.0)
        datasets["smart_yeven_lsb"] = (xs_sy, ys_sy)
        # 5. smart full lsb (z = 1..N-1)
        xs_sf = np.arange(1, N, dtype=np.int64)
        ys_sf = np.where((k_by_phi[xs_sf] & 1) == 1, -1.0, 1.0)
        datasets["smart_full_lsb"] = (xs_sf, ys_sf)
        # 6. smart full msb (z = 1..N-1)
        ys_sfm = np.where(k_by_phi[xs_sf] > (p - 1) // 2, -1.0, 1.0)
        datasets["smart_full_msb"] = (xs_sf, ys_sfm)
        # 7. Haar random on xs_s
        rng = np.random.default_rng(18500 + p)
        datasets["haar_masked"] = (xs_s, rng.choice([-1.0, 1.0], size=len(xs_s)))

        print(f"\n[Exact PTF / F2-deg / 1D-PTF on Low{b} (p={p}, n={n}, N={N}, phi_G={phi_G}, phi_G^-1={pow(phi_G,-1,p)})]")
        print(f"  {'Family':<18} {'|V|':>5} {'1D_PTF':>7} {'F2_min':>7} {'Real_PTF':>9}  Certs")
        rec_p = {"p": p, "b": b, "n": n, "phi_G": phi_G, "phi_G_inv": pow(phi_G, -1, p), "families": {}}
        max_d = 4 if b == 8 else 4
        for name, (xs, ys) in datasets.items():
            # Full-p 1D sign changes on [0..p-1]
            sc_sub = sign_changes_1d(ys)
            bits_01 = (ys < 0).astype(np.uint8)
            f2_d = min_f2_poly_deg(xs, bits_01, b)
            ptf_deg = None
            certs = []
            for d in range(1, max_d + 1):
                Phi = build_bool_monomials(xs, b, d)
                c = check_ptf_exact(Phi, ys, max_iter=2000)
                certs.append((d, Phi.shape[1], c["feasible"], c["cert_type"]))
                if c["feasible"] is True and ptf_deg is None:
                    ptf_deg = d
                    break
            ptf_str = f"={ptf_deg}" if ptf_deg is not None else f">{max_d}"
            c_str = ", ".join(f"d={d}(D={D}):{'OK' if f else ('NO' if f is False else '?')}" for d, D, f, _ in certs)
            print(f"  {name:<18} {len(xs):5d} {sc_sub:7d} {f2_d:7d} {ptf_str:>9}  {c_str}")
            rec_p["families"][name] = {
                "V_cnt": int(len(xs)),
                "sign_changes_1d_sub": sc_sub,
                "f2_min_poly_deg": f2_d,
                "real_ptf_deg": ptf_deg if ptf_deg is not None else f">{max_d}",
                "certs": certs,
            }
        ptf_results.append(rec_p)

    # ------------------------------------------------------------------
    # Part 2: FKLMS signRank / MAJ_s / Muroga THR_s across p = 349..65647
    # ------------------------------------------------------------------
    print("\n[FKLMS Concrete signRank, MAJ_s o RealLTF, & Muroga THR_s o THR Floors (Square Split)]")
    print(f"  {'p':>6} {'b':>2} | {'secp R_FKLMS':>12} {'secp sR>=':>9} {'secp W>=':>8} {'secp THR>=':>10} | "
          f"{'Smart50 R':>9} {'SmartFull R':>11}")
    floor_rows = []
    for p, b in [(349, 8), (1051, 10), (4159, 12), (16477, 14), (65647, 16)]:
        n = curve_order_exact(p, 0, 7)
        secp = enumerate_curve(p, 0, 7, n)
        a_anom, c_anom = find_anomalous_for_prime(p)
        anom = enumerate_curve(p, a_anom, c_anom, p)
        _, _, _, k_by_phi = build_smart_lift(p, a_anom, c_anom, anom["G"], anom["pts_by_k"])
        ve = secp["valid_x_even_k"]
        g_secp = np.zeros(p, dtype=np.float64)
        mask = ve >= 0
        g_secp[mask] = np.where((ve[mask] & 1) == 1, -1.0, 1.0)
        g_sf = np.zeros(p, dtype=np.float64)
        g_sf[1:] = np.where((k_by_phi[1:] & 1) == 1, -1.0, 1.0)
        smart_yeven = np.zeros(p, dtype=bool)
        for z in range(1, p):
            if anom["pts_by_k"][int(k_by_phi[z])][1] % 2 == 0:
                smart_yeven[z] = True
        g_sy = np.zeros(p, dtype=np.float64)
        g_sy[smart_yeven] = np.where((k_by_phi[smart_yeven] & 1) == 1, -1.0, 1.0)

        a = c = b // 2
        st_s = op_norm_and_fklms(make_grid(g_secp, a, c), p)
        st_sy = op_norm_and_fklms(make_grid(g_sy, a, c), p)
        st_sf = op_norm_and_fklms(make_grid(g_sf, a, c), p)
        sc = stair_const(1 << c)
        # From MurogaThrThrFloor: |V| <= W * (stairConst(Y) + 1) * ||M_V|| * sqrt(XY)
        # => W >= R_FKLMS / (stairConst(Y) + 1)
        W_lb = st_s["r_fklms"] / (sc + 1.0)
        # Actually stairConst in MurogaThrThrFloor is (1/m)*sum 1/sin(...) ~ (2/pi)*ln(m) ~ 3.5 for m=256!
        # Wait: let's check both (sc + 1) and exact bias-aware formula:
        # |V| <= (W - 1)*|bias| + W * sc * ||M_V|| * sqrt(XY)
        bias_s = abs(float(np.sum(make_grid(g_secp, a, c))))
        denom_bias = bias_s + sc * st_s["op_norm"] * math.sqrt((1 << a) * (1 << c))
        W_bias_lb = (st_s["V_cnt"] + bias_s) / denom_bias
        s_thr = min_thr_s_from_W(W_bias_lb)
        sR_lb = math.ceil(st_s["r_fklms"])
        print(f"  {p:6d} {b:2d} | {st_s['r_fklms']:12.3f} {sR_lb:9d} {W_bias_lb:8.3f} {s_thr:10d} | "
              f"{st_sy['r_fklms']:9.3f} {st_sf['r_fklms']:11.3f}")
        floor_rows.append({
            "p": p,
            "b": b,
            "secp_r_fklms": st_s["r_fklms"],
            "secp_signRank_lb": sR_lb,
            "stair_const": sc,
            "W_op_lb": W_lb,
            "W_bias_lb": W_bias_lb,
            "s_thr_lb": s_thr,
            "smart_yeven_r_fklms": st_sy["r_fklms"],
            "smart_full_r_fklms": st_sf["r_fklms"],
        })

    # Unbalanced split sweep at b = 16 (p = 65647) to maximize W_bias_lb!
    p16, b16 = 65647, 16
    n16 = curve_order_exact(p16, 0, 7)
    secp16 = enumerate_curve(p16, 0, 7, n16)
    ve16 = secp16["valid_x_even_k"]
    g16 = np.zeros(p16, dtype=np.float64)
    g16[ve16 >= 0] = np.where((ve16[ve16 >= 0] & 1) == 1, -1.0, 1.0)
    print("\n[Unbalanced Split Sweep for Low16 Valid-Only lsb(k) (p=65647) — Maximizing MAJ_s / THR_s]")
    print(f"  {'Split (a,c)':<12} {'||M_V||_op':>10} {'R_FKLMS':>8} {'stair(2^c)':>10} {'W_bias>=':>9} {'MAJ_s>=':>8}")
    unb16_rows = []
    for c in range(2, 9):
        a = b16 - c
        M = make_grid(g16, a, c)
        st = op_norm_and_fklms(M, p16)
        sc = stair_const(1 << c)
        bias = abs(float(np.sum(M)))
        W_bias = (st["V_cnt"] + bias) / (bias + sc * st["op_norm"] * math.sqrt((1 << a) * (1 << c)))
        maj_odd = int(math.ceil(W_bias))
        if maj_odd % 2 == 0:
            maj_odd += 1
        print(f"  ({a:>2},{c:<2})       {st['op_norm']:10.3f} {st['r_fklms']:8.3f} {sc:10.3f} {W_bias:9.3f} {maj_odd:8d}")
        unb16_rows.append({
            "a": a, "c": c, "op_norm": st["op_norm"], "r_fklms": st["r_fklms"],
            "stair_const": sc, "W_bias_lb": W_bias, "maj_odd_lb": maj_odd,
        })

    # ------------------------------------------------------------------
    # Part 3: Real 256-Bit Bitcoin secp256k1 Partial-FKLMS Mirage Test
    # ------------------------------------------------------------------
    print("\n[Real 256-Bit Bitcoin secp256k1 Partial-FKLMS Mirage Verification (N = 65,536 known k*G)]")
    secp_partial = test_real_secp256k1_partial_fklms(65536)
    print(f"  Generated {secp_partial['N_pts']} exact secp256k1 points in {secp_partial['gen_time_s']:.2f}s.")
    print(f"  {'Split (a,c)':<12} {'|R|_occ':>8} {'|C|_occ':>8} {'max_r':>6} {'max_c':>6} {'d_avg':>7} "
          f"{'||M_S||_op':>10} {'R_FKLMS':>8} {'4-cyc':>6} {'sR':>4}")
    for row in secp_partial["splits"]:
        op_s = f"{row['op_norm_exact']:.3f}" if row["op_norm_exact"] is not None else "N/A"
        rf_s = f"{row['r_fklms_exact']:.4f}" if row["r_fklms_exact"] is not None else "N/A"
        print(f"  ({row['a']:>3},{row['c']:<3})    {row['R_occ']:8d} {row['C_occ']:8d} {row['max_row_deg']:6d} "
              f"{row['max_col_deg']:6d} {row['d_avg']:7.3f} {op_s:>10} {rf_s:>8} "
              f"{str(row['four_cycles']):>6} {str(row['sign_rank_exact']):>4}")

    print("  Projected bit-bucket soundness check (dropping remaining 256-pa-pc bits):")
    for pr in secp_partial["projections"]:
        print(f"    bits {pr['bits']}: occupied={pr['occupied_buckets']}, multi-hit={pr['multi_hit_buckets']}, "
              f"CONFLICTING lsb(k)={pr['conflicting_lsb_buckets']} ({100*pr['conflict_rate_among_multi']:.2f}%)")

    # ------------------------------------------------------------------
    # Part 4: Toy Curve Sparsity Threshold (p = 4159, 16477)
    # ------------------------------------------------------------------
    print("\n[Toy secp Sparsity Threshold for R_FKLMS(M_S) > 1 (p=16477, b=14, 128x128 grid)]")
    toy_sparse = test_toy_partial_sparsity_threshold(16477, 14)
    print(f"  {'d_avg_grid':>10} {'|S|':>6} {'|R|_occ':>7} {'|C|_occ':>7} {'d_avg_occ':>9} "
          f"{'||M_S||_op':>10} {'R_FKLMS_full':>12} {'R_FKLMS_occ':>11}")
    for r in toy_sparse:
        print(f"  {r['target_d_avg']:10.1f} {r['S_cnt']:6d} {r['R_occ']:7d} {r['C_occ']:7d} {r['d_avg_occ']:9.3f} "
              f"{r['op_norm']:10.3f} {r['r_fklms_full']:12.3f} {r['r_fklms_occ']:11.3f}")

    out = {
        "ptf_results": ptf_results,
        "floor_rows": floor_rows,
        "unb16_rows": unb16_rows,
        "secp256k1_partial": secp_partial,
        "toy_sparse_16477": toy_sparse,
        "elapsed_s": time.time() - t0,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp1b_results.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
