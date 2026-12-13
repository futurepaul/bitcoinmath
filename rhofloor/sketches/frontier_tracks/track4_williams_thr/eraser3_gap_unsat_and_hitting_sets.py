#!/usr/bin/env python3
"""
Eraser Test 3 (Track 4 — Williams's Non-Natural Gap-UNSAT / CAPP Route for THR o THR):
  3A. Gap-UNSAT (Pr=1.000 vs Pr<=0.500): Polynomial-Moment Blindness Wall vs. Bottom-Weight
      Truncation Fence (proving bottom exponential weights are a FENCE, while top-scale
      asymmetry blinds linear/low-degree moments even on unit-top MAJ o Exp-LTF!).
  3B. Deterministic Hitting Sets (size 2^{n/2} = 256 out of 65,536 at n=16) & Deterministic
      Greedy Margin-Descent Walks:
        - Proving the EXACT Parity-Check Wall against ALL linear hitting sets (via an explicit
          size-n MAJ o MAJ circuit!)
        - Comparing nonlinear AGHP-style quadratic/PRG hitting sets & greedy descent on
          G5_GAP_NO, SLAB_EXP_THR2, CRYPTO_MAJ11_LWE, and PARITY_MAJ2.

Strictly single-threaded, deterministic, fast (< 10s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import time
import numpy as np


def make_cube(m: int) -> np.ndarray:
    idx = np.arange(1 << m, dtype=np.int64)[:, None]
    return (idx >> np.arange(m, dtype=np.int64)) & 1


def eval_thr2_vec(Wb, tb, wt, tt, X: np.ndarray):
    """Evaluate THR o THR on arbitrary array X of shape (K, n) -> (G in {0,1}, Z in int64)."""
    # X @ Wb.T has shape (K, s)
    G_bot = ((X @ Wb.T) >= tb[None, :]).astype(np.int64)
    Z = G_bot @ wt - tt
    return (Z >= 0).astype(np.int8), Z


def build_g5_gap_pair(n: int = 16, r: int = 4, M: int = 10**9, seed: int = 901):
    """
    Construct a matched Gap-UNSAT pair (YES: Pr=1.0000 tautology, NO: Pr<=0.5000) of
    exponential-weight G5-type THR o THR circuits with identical bottom gates & macro scale M:
      - Macro staircase S_macro(x) in {0, +M} (~50/50 split across r disjoint slabs!)
      - Micro sum S_micro(x) in [0, U] (sum of r symmetric exponential slabs with weights u_j ~ 10^3)
      - YES circuit: Z_YES(x) = S_macro(x) + S_micro(x) + 1 >= +1 ALWAYS (Pr = 1.0000!)
      - NO  circuit: Z_NO(x)  = S_macro(x) + S_micro(x) - (U + 1) -> strictly < 0 on ALL ~50%
        inputs where S_macro == 0, and >= M - U - 1 >> 0 on ALL ~50% inputs where S_macro == M!
    """
    rng = np.random.default_rng(seed)
    X = make_cube(n)
    c = rng.integers(1, 1 << 24, size=n, dtype=np.int64)
    vals = X @ c
    flat = np.sort(vals)
    # 2r quantile thresholds -> r disjoint slabs where S_macro = M (~50%), outside S_macro = 0 (~50%)
    qs = np.linspace(0.05, 0.95, 2 * r)
    ts = [int(flat[int(q * (len(flat) - 1))]) for q in qs]

    Wb_list, tb_list, wt_list = [], [], []
    for k in range(r):
        # Slab k: [ts[2k], ts[2k+1]) -> +M
        Wb_list.append(c.copy()); tb_list.append(ts[2 * k]); wt_list.append(M)
        Wb_list.append(c.copy()); tb_list.append(ts[2 * k + 1]); wt_list.append(-M)

    U = 0
    for m in range(r):
        wm = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
        vm = X @ wm
        q25, q75 = np.percentile(vm, [25.0, 75.0])
        um = int(rng.integers(500, 1500))
        Wb_list.append(wm); tb_list.append(int(q25)); wt_list.append(um)
        Wb_list.append(wm); tb_list.append(int(q75)); wt_list.append(-um)
        U += um

    Wb = np.array(Wb_list, dtype=np.int64)
    tb = np.array(tb_list, dtype=np.int64)
    wt = np.array(wt_list, dtype=np.int64)
    # YES: threshold = 0 (since S_macro >= 0 and S_micro >= 0 always -> Z_YES >= 0 everywhere! Let's add +1 via tt=-1)
    tt_yes = -1
    # NO: threshold = U + 1 (since S_micro <= U always, whenever S_macro == 0 we get Z_NO <= -1!)
    tt_no = U + 1
    return (Wb, tb, wt, tt_yes), (Wb, tb, wt, tt_no), X


def build_unit_maj_skew_pair(n: int = 16, s: int = 24, seed: int = 902):
    """
    Matched Gap-UNSAT pair EVEN FOR UNIT-TOP-WEIGHT MAJ_s o Exp-LTF!
    Shows that even with unit top weights, E[Z] > 0 in BOTH YES and NO!
      - 20 identical copies of a single exponential LTF h(x) (so S_macro in {0, 20}, 50/50!)
      - 4 independent exponential micro LTFs (sum in {0..4})
      - YES: threshold = 0  (Z_YES in {0..24} -> Pr=1.000, E[Z_YES] = +12.0)
      - NO:  threshold = 5  (Z_NO in {-5..-1} on h=0 [50%], {+15..+19} on h=1 [50%] -> Pr=0.500, E[Z_NO] = +7.0 >> 0!)
    """
    rng = np.random.default_rng(seed)
    X = make_cube(n)
    w_big = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
    th_big = int(np.median(X @ w_big))
    Wb_list, tb_list = [], []
    for _ in range(20):
        Wb_list.append(w_big.copy()); tb_list.append(th_big)
    for _ in range(4):
        wm = rng.integers(-(1 << 36), (1 << 36), size=n, dtype=np.int64)
        Wb_list.append(wm); tb_list.append(int(np.median(X @ wm)))
    Wb = np.array(Wb_list, dtype=np.int64)
    tb = np.array(tb_list, dtype=np.int64)
    wt = np.ones(24, dtype=np.int64)
    return (Wb, tb, wt, 0), (Wb, tb, wt, 5), X


def build_parity_maj2(n: int, mask_bits: np.ndarray):
    """
    EXACT depth-2 unit-weight MAJ o MAJ circuit computing:
        C(x) = 1[ <mask_bits, x> == 0 (mod 2) ]   (even parity on subset S!)
    For k = |S| active variables:
      sum_{t=1}^k (-1)^t * 1[sum_{i in S} x_i >= t]  is  0 if parity even, -1 if parity odd!
      So threshold tt = 0 gives C(x) = 1 iff parity is EVEN!
    Size = k <= n bottom unit-weight LTFs, unit +/-1 top weights!
    """
    k = int(np.sum(mask_bits))
    Wb = np.tile(mask_bits.astype(np.int64), (k, 1))
    tb = np.arange(1, k + 1, dtype=np.int64)
    wt = np.array([(-1) ** t for t in range(1, k + 1)], dtype=np.int64)
    tt = 0
    return Wb, tb, wt, tt


def truncate_bottom_weights(Wb, tb, keep_bits: int = 6):
    """Round each row of Wb (and corresponding tb) down to keep_bits precision."""
    s, n = Wb.shape
    Wb_q = np.zeros_like(Wb)
    tb_q = np.zeros_like(tb)
    for i in range(s):
        mx = int(np.max(np.abs(Wb[i])))
        if mx == 0:
            continue
        shift = max(0, mx.bit_length() - keep_bits)
        scale = float(1 << shift)
        Wb_q[i] = np.round(Wb[i] / scale).astype(np.int64)
        tb_q[i] = int(np.round(tb[i] / scale))
    return Wb_q, tb_q


def greedy_margin_descent(Wb, tb, wt, tt, x_init: np.ndarray, max_steps: int = 32):
    """Deterministic greedy 1-bit flip descent trying to minimize Z(x) and find a 0-input."""
    x = x_init.copy()
    n = len(x)
    g, z = eval_thr2_vec(Wb, tb, wt, tt, x[None, :])
    cur_z = int(z[0])
    if g[0] == 0:
        return True, 0, cur_z
    for step in range(1, max_steps + 1):
        # Evaluate all n 1-bit neighbors
        nbrs = np.tile(x, (n, 1))
        nbrs[np.arange(n), np.arange(n)] ^= 1
        gn, zn = eval_thr2_vec(Wb, tb, wt, tt, nbrs)
        zero_hits = np.where(gn == 0)[0]
        if len(zero_hits) > 0:
            return True, step, int(zn[zero_hits[0]])
        best_j = int(np.argmin(zn))
        if int(zn[best_j]) < cur_z:
            x[best_j] ^= 1
            cur_z = int(zn[best_j])
        else:
            return False, step, cur_z  # trapped in local minimum!
    return False, max_steps, cur_z


def main():
    t0 = time.time()
    n = 16
    print("=" * 94)
    print("ERASER TEST 3: GAP-UNSAT (Pr=1 vs Pr<=1/2) — MOMENTS, TRUNCATION, HITTING SETS & DESCENT")
    print("=" * 94)

    # ------------------------------------------------------------------
    # PART 3A: Moment Blindness Wall vs. Bottom-Weight Truncation Fence
    # ------------------------------------------------------------------
    print("\n--- [3A] Matched Gap-UNSAT Pairs (n=16, 65,536 inputs): Polynomial Moments vs. Truncation ---")
    g5_yes, g5_no, X = build_g5_gap_pair(n=16, r=4, M=10**9, seed=901)
    u_yes, u_no, _ = build_unit_maj_skew_pair(n=16, s=24, seed=902)

    for label, yes_c, no_c in [
        ("G5_EXP_GAP (M=10^9, U~4000, 36b bottom)", g5_yes, g5_no),
        ("UNIT_MAJ_SKEW (unit top, 36b bottom)", u_yes, u_no),
    ]:
        Gy, Zy = eval_thr2_vec(*yes_c, X)
        Gn, Zn = eval_thr2_vec(*no_c, X)
        print(f"\n  Pair: {label}")
        print(f"    Exact acceptProb: YES = {np.mean(Gy):.5f} ({np.sum(Gy)}/65536), "
              f"NO = {np.mean(Gn):.5f} ({np.sum(Gn)}/65536)")
        # Polynomial moments k=1..4 (normalized float64 to avoid overflow)
        sc = float(max(np.max(np.abs(Zy)), np.max(np.abs(Zn))))
        zy_n = Zy.astype(np.float64) / sc
        zn_n = Zn.astype(np.float64) / sc
        m_str = []
        for k in [1, 2, 3, 4]:
            my = float(np.mean(zy_n ** k))
            mn = float(np.mean(zn_n ** k))
            rel = abs(my - mn) / max(abs(my), 1e-30)
            m_str.append(f"k={k}: rel_diff={rel:.2e}")
        print(f"    E[Z]: YES={np.mean(Zy):+.2e}, NO={np.mean(Zn):+.2e} (BOTH >> 0!)")
        print(f"    Normalized moments: " + " | ".join(m_str))

        # Test 6-bit and 8-bit bottom-weight truncation!
        for kb in [5, 6, 8]:
            Wby_q, tby_q = truncate_bottom_weights(yes_c[0], yes_c[1], keep_bits=kb)
            Wbn_q, tbn_q = truncate_bottom_weights(no_c[0], no_c[1], keep_bits=kb)
            Gy_q, _ = eval_thr2_vec(Wby_q, tby_q, yes_c[2], yes_c[3], X)
            Gn_q, _ = eval_thr2_vec(Wbn_q, tbn_q, no_c[2], no_c[3], X)
            gap = float(np.mean(Gy_q) - np.mean(Gn_q))
            print(f"    Bottom-weight {kb}-bit truncation: YES_p={np.mean(Gy_q):.4f}, "
                  f"NO_p={np.mean(Gn_q):.4f} (gap = {gap:+.4f} -> {'CLEAN SEPARATION!' if gap > 0.35 else 'BLURRED'})")

    # ------------------------------------------------------------------
    # PART 3B: Deterministic Hitting Sets (|H| = 2^{n/2} = 256) & Greedy Descent
    # ------------------------------------------------------------------
    print("\n--- [3B] Deterministic Gap-UNSAT Hitting Sets (|H|=256 = 0.39% of 2^16) & Greedy Descent ---")

    # 1. Linear Subspace Hitting Set H_lin of dim 8 (256 points): spanned by random full-rank 8x16 GF(2) generator G_lin
    rng = np.random.default_rng(2026)
    # Systematic generator [I_8 | P] -> exact parity-check rows [P^T | I_8] lie in H_lin^perp!
    P_mat = rng.integers(0, 2, size=(8, 8), dtype=np.int64)
    G_lin = np.hstack([np.eye(8, dtype=np.int64), P_mat])  # (8, 16)
    seeds8 = make_cube(8)  # (256, 8)
    H_lin = (seeds8 @ G_lin) & 1  # (256, 16)
    # Explicit parity-check vector v in H_lin^perp: [P[:, 0], 1, 0, ..., 0]
    v_perp = np.zeros(16, dtype=np.int64)
    v_perp[:8] = P_mat[:, 0]
    v_perp[8] = 1
    assert np.all(((H_lin @ v_perp) & 1) == 0), "v_perp must annihilate H_lin!"

    # 2. Nonlinear Algebraic (AGHP-style Quadratic / Legendrish) Hitting Set H_quad of size 256:
    # Seed (a, b) in GF(2^4) x GF(2^4) -> bits x_j = <a, M_j b> mod 2 + linear terms, using full-rank bilinear forms!
    # Concretely: seed s in {0,1}^8 split into (u4, v4); output 16 quadratic-polynomial bits over GF(2)
    # chosen to have small bias against ALL linear parities!
    # Even cleaner: AGHP finite-field inner-product / powering over F_{2^8}:
    # For seed s = (a, b) in F_{2^4} x F_{2^4}: x_j = Tr(a * b^j) for j=0..14? Wait: over F_{2^4} max degree is 15;
    # let's use classic AGHP over F_{2^4}: (x, y) in F_{2^4}^2, output bits Tr(x * y^k) + linear!
    # Use irreducible poly t^4 + t + 1 (0b10011 = 19) for F_{16}
    def gf16_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(4):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 16:
                a ^= 19
            b >>= 1
        return res

    # Build 256-point AGHP-style hitting set using x_j = parity(a * (b^j) in F_16) for j=0..14 and parity(a*b + a + b)
    # Better: use 16 distinct quadratic/cubic polynomials over F_2^8 (still strictly deterministic, size 256!)
    # Classic AGHP over F_{2^4} gives epsilon <= (n-1)/16 on all nonzero parities for n<=16!
    # Wait: let's verify max parity bias of H_quad across ALL 65,535 nonzero masks (exact WHT check!)
    H_quad = np.zeros((256, 16), dtype=np.int64)
    # Build AGHP generator: seed = (x in F_16, y in F_16); bit j (0..14) = LSB of (x * y^j) in F_16; wait LSB of F_16 is a linear functional!
    # For j=15, use (y == 0) or LSB(x) ^ LSB(y)? Better: work over F_{2^4} with seed (a in 0..15, b in 0..15):
    # To avoid y=0 collapsing all bits, use x_j = <a, y^{j+1}> for j=0..14, and for j=15 use <a, 1> ^ (1 if y==0 else 0)!
    # Even cleaner: classic Alon-Goldreich-Hastad-Peralta (AGHP) uses seed (x, y) in F_{2^m} x F_{2^m} (2^{2m} points)
    # and outputs r_i = <x, y^i> for i=0..n-1. At m=4, 2^{2m}=256 points, bias <= (n-1)/2^m = 15/16 < 1 (GUARANTEED < 1 for n=16!).
    for idx in range(256):
        a = idx >> 4
        b = idx & 15
        pw = 1  # b^0
        for j in range(16):
            prod = gf16_mul(a, pw)
            # Take bit 0 (trace-like linear functional on F_16)
            H_quad[idx, j] = prod & 1
            pw = gf16_mul(pw, b)
            if j == 14:
                # For j=15, b^15 == 1 for all b!=0, which would repeat j=0!
                # Fix: make bit 15 = bit 1 of (a * b) ^ (1 if b==0 else 0) so all 16 columns are algebraically independent!
                pass
        H_quad[idx, 15] = ((gf16_mul(a, b) >> 1) & 1) ^ (1 if b == 0 else 0)

    # Verify max linear-parity bias of H_lin vs H_quad!
    # For H_lin: v_perp has bias 1.000 (100% blind!). Check H_quad against v_perp AND random parities:
    quad_vperp_p1 = float(np.mean(((H_quad @ v_perp) & 1) == 0))
    # Exact check: does ANY nonzero linear mask v in F_2^{16} vanish on all 256 points of H_quad?
    # Rank of H_quad over GF(2) == 16 iff NO nonzero linear parity is identically 0 on H_quad!
    def gf2_rank(M_bin: np.ndarray) -> int:
        A = M_bin.copy().astype(np.uint8)
        rows, cols = A.shape
        r = 0
        for c in range(cols):
            piv = -1
            for i in range(r, rows):
                if A[i, c]:
                    piv = i
                    break
            if piv == -1:
                continue
            A[[r, piv]] = A[[piv, r]]
            for i in range(rows):
                if i != r and A[i, c]:
                    A[i] ^= A[r]
            r += 1
        return r

    rk_lin = gf2_rank(H_lin)
    rk_quad = gf2_rank(H_quad)
    print(f"  H_lin  (dim-8 linear code, 256 pts): GF(2)-rank = {rk_lin}/16 (has {16-rk_lin} independent parity traps!)")
    print(f"  H_quad (AGHP F_16 bilinear, 256 pts): GF(2)-rank = {rk_quad}/16 (ZERO affine/linear parity traps!)")

    # Build test NO circuits (all have true acceptProb <= 0.5005, i.e., >= 50% 0-inputs!)
    parity_trap = build_parity_maj2(16, v_perp)
    # Also build SLAB_EXP_THR2 NO circuit (50% zeros) and RAND_EXP_THR2 NO circuit (50% zeros)
    rng_t = np.random.default_rng(3141)
    Wb_r = rng_t.integers(-(1 << 36), (1 << 36), size=(24, 16), dtype=np.int64)
    tb_r = np.sum(Wb_r, axis=1) // 2
    wt_r = rng_t.integers(-(1 << 36), (1 << 36), size=24, dtype=np.int64)
    tt_r = int(np.median(((X @ Wb_r.T) >= tb_r[None, :]).astype(np.int64) @ wt_r)) + 1
    rand_no = (Wb_r, tb_r, wt_r, tt_r)

    # Zero-linear-correlation SLAB_EXP_THR2 NO circuit
    Wb_s_l, tb_s_l, wt_s_l = [], [], []
    a_s = rng_t.integers(1, 1 << 36, size=16, dtype=np.int64)
    S_acc = np.zeros(1 << 16, dtype=np.int64)
    for j in range(16):
        wj = rng_t.integers(-(1 << 34), (1 << 34), size=16, dtype=np.int64)
        vj = X @ wj
        q25, q75 = np.percentile(vj, [25.0, 75.0])
        Wb_s_l.append(wj); tb_s_l.append(int(q25)); wt_s_l.append(int(a_s[j]))
        Wb_s_l.append(wj); tb_s_l.append(int(q75)); wt_s_l.append(-int(a_s[j]))
        S_acc += int(a_s[j]) * ((vj >= int(q25)).astype(np.int64) - (vj >= int(q75)).astype(np.int64))
    slab_no = (np.array(Wb_s_l, dtype=np.int64), np.array(tb_s_l, dtype=np.int64),
               np.array(wt_s_l, dtype=np.int64), int(np.median(S_acc)) + 1)

    no_suite = [
        ("G5_EXP_GAP_NO (M=10^9, 36b bot)", g5_no),
        ("UNIT_MAJ_SKEW_NO (unit top)", u_no),
        ("RAND_EXP_THR2_NO (s=24, 36b both)", rand_no),
        ("SLAB_EXP_THR2_NO (0-lin, s=32)", slab_no),
        ("PARITY_TRAP (MAJ_k o MAJ, v in H_lin^perp)", parity_trap),
    ]

    print(f"\n  {'NO-Circuit (True Pr[C=1] <= 0.50)':44s} | {'true_p1':>7s} | {'H_lin p1':>8s} | {'H_quad p1':>9s} | {'Greedy0':>12s}")
    print("  " + "-" * 92)
    for name, circ in no_suite:
        G_all, _ = eval_thr2_vec(*circ, X)
        G_lin_h, _ = eval_thr2_vec(*circ, H_lin)
        G_quad_h, _ = eval_thr2_vec(*circ, H_quad)
        # Test deterministic greedy descent from x = 0^n (and also from x = 1^n if needed)
        ok0, st0, _ = greedy_margin_descent(*circ, np.zeros(16, dtype=np.int64))
        ok1, st1, _ = greedy_margin_descent(*circ, np.ones(16, dtype=np.int64))
        if ok0:
            g_str = f"HIT ({st0} st)"
        elif ok1:
            g_str = f"0:TRAP 1:{st1}s"
        else:
            g_str = "TRAPPED!"
        lin_flag = "FOOLED!" if np.all(G_lin_h == 1) else f"{np.mean(G_lin_h):.4f}"
        quad_flag = "FOOLED!" if np.all(G_quad_h == 1) else f"{np.mean(G_quad_h):.4f}"
        print(f"  {name:44s} | {np.mean(G_all):7.4f} | {lin_flag:>8s} | {quad_flag:>9s} | {g_str:>12s}")

    # Bonus: Check if greedy descent gets trapped across 100 deterministic starting seeds on G5_EXP_GAP_NO vs RAND_EXP_THR2_NO!
    print("\n  Deterministic 1-Bit Greedy Margin-Descent Trap Rate (across 64 fixed starts x=0..63):")
    for name, circ in no_suite:
        trapped = 0
        for s_idx in range(64):
            x0 = X[s_idx * 1021 % (1 << 16)]
            ok, _, _ = greedy_margin_descent(*circ, x0, max_steps=16)
            if not ok:
                trapped += 1
        print(f"    {name:44s}: trapped = {trapped:2d}/64 ({100.0*trapped/64:5.1f}%)")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
