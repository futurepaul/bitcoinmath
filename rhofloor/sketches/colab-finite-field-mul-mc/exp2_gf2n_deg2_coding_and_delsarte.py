#!/usr/bin/env python3
"""
Wave 44B (Sketch 74) — Experiment 2:
Arbitrary-Depth Non-Bilinear deg<=2 Coding Floors for GF(2^n) Multiplication:
Plotkin, Griesmer (3n - 2 - popcount(n-1)), Elias-Bassalygo (3.28565 n / 82/25 = 3.280 n),
MRRW1 = MRRW2 (3.52763 n / 1761/500 = 3.522 n, matching Bshouty-Kaminski 3.52 n!),
Exact Integer Radial Inner-Product Delsarte Witnesses for AES (>= 20), GF(2^16) (>= 45),
GCM (>= 425), NIST B-233 (>= 790), NIST B-283 (>= 964), and the Sharp [20, 8, 8]
Shortened Extended Binary Golay Code!
"""

import json
import math
import os
from fractions import Fraction
import numpy as np

def H2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)

def griesmer_exact(k: int, d: int) -> int:
    return sum((d + (1 << i) - 1) // (1 << i) for i in range(k))

def compute_asymptotic_thresholds():
    # Elias-Bassalygo: delta = 1 - H2((1 - sqrt(1 - 2*delta))/2)
    lo, hi = 0.01, 0.4999
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        J = 0.5 * (1.0 - math.sqrt(1.0 - 2.0 * mid))
        if mid < 1.0 - H2(J):
            lo = mid
        else:
            hi = mid
    d_eb = 0.5 * (lo + hi)

    # MRRW1: delta = H2(0.5 - sqrt(delta*(1 - delta)))
    lo, hi = 0.01, 0.4999
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        tau = 0.5 - math.sqrt(mid * (1.0 - mid))
        if mid < H2(tau):
            lo = mid
        else:
            hi = mid
    d_mrrw1 = 0.5 * (lo + hi)

    # GV existence ceiling for [m, n, n] linear codes: delta = 1 - H2(delta)
    lo, hi = 0.01, 0.4999
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid < 1.0 - H2(mid):
            lo = mid
        else:
            hi = mid
    d_gv = 0.5 * (lo + hi)

    # Verify Lean 4 integer power certificates
    assert (3**3 * 13**13)**41 <= 2**(48 * 41 + 200)
    assert 39 * 82 < 128 * 25
    assert 61**427 <= (2**121) * (3**21) * (58**406)
    assert 121 * 1761 < 427 * 500

    return {
        "plotkin_ratio": 2.0,
        "griesmer_ratio": 3.0,
        "elias_bassalygo_delta": round(d_eb, 8),
        "elias_bassalygo_ratio": round(1.0 / d_eb, 8),
        "lean_eb_certified_ratio": "82/25 = 3.2800",
        "mrrw1_delta": round(d_mrrw1, 8),
        "mrrw1_ratio": round(1.0 / d_mrrw1, 8),
        "lean_mrrw1_certified_ratio": "1761/500 = 3.5220",
        "gv_existence_delta": round(d_gv, 8),
        "gv_existence_ratio": round(1.0 / d_gv, 8),
    }

def finite_eb_floor(n: int) -> int:
    for m in range(max(n, 2 * n - 1), int(3.5 * n) + 30):
        ok = True
        for w in range(1, m // 2 + 1):
            if 2 * w * (m - w) < m * n:
                if (1 << n) * math.comb(m, w) > m * n * (1 << m):
                    ok = False
                    break
        if ok:
            return m
    return -1

def build_exact_cd_integer_witness(n: int, m: int, d: int, use_parity_ext: bool):
    """
    Construct an exact pure-integer radial vector r[0..t] satisfying:
      1. r[k] >= 0 for all k, at least one r[k] > 0;
      2. For all k = 0..t: (m - 2*d) * r[k] <= k * r[k-1] + (m - k) * r[k+1]
         (with r[-1] = r[t+1] = 0);
      3. Defining g[k] = k*r[k-1] + (m-k)*r[k+1] - (m-2*d)*r[k] >= 0:
         2^n * sum_{k=0}^t C(m, k) * g[k] * r[k] > 2 * d * (sum_{k=0}^t C(m, k) * r[k])^2.
    Notice:
      - If use_parity_ext is False: m is the ruled-out circuit size (d = n), proving MC_{deg<=2} >= m + 1.
      - If use_parity_ext is True (for odd n): m = m_orig + 1, d = n + 1 (parity-extended code),
        ruling out [m_orig, n, n], hence proving MC_{deg<=2} >= m_orig + 1 = m!
    """
    # Small special exact witnesses first (tiny 2-element [4, 1] for n=7, 8!)
    if (n, m, d) in [(8, 19, 8), (7, 18, 8)]:
        r = [4, 1]
        return verify_and_pack_witness(n, m, d, r, use_parity_ext)

    # Search optimal Christoffel-Darboux radial vector r_k = K_k(a) / C(m, k)
    best = None
    t_lo = max(1, int(0.03 * m))
    t_hi = min(m // 2, int(0.18 * m) + 5)
    for t in range(t_lo, t_hi + 1):
        k_arr = np.arange(t, dtype=np.float64)
        lam_t = np.linalg.eigvalsh(
            np.diag(np.sqrt((k_arr + 1) * (m - k_arr)), 1)
            + np.diag(np.sqrt((k_arr + 1) * (m - k_arr)), -1)
        )[-1]
        a_lo = (m - lam_t) / 2.0
        if t >= 2:
            k2 = np.arange(t - 1, dtype=np.float64)
            lam_tm1 = np.linalg.eigvalsh(
                np.diag(np.sqrt((k2 + 1) * (m - k2)), 1)
                + np.diag(np.sqrt((k2 + 1) * (m - k2)), -1)
            )[-1]
            a_hi = (m - lam_tm1) / 2.0
        else:
            a_hi = m / 2.0
        if a_lo >= d:
            continue
        hi_scan = min(float(d), a_hi)
        for frac in np.linspace(0.05, 0.95, 37):
            a = a_lo + frac * (hi_scan - a_lo)
            # Compute r_float[k] = K_k(a) / C(m, k)
            rf = [1.0, 1.0 - 2.0 * a / m]
            for j in range(1, t + 1):
                rf.append(((m - 2.0 * a) * rf[j] - j * rf[j - 1]) / (m - j))
            if min(rf[:t + 1]) <= 0.0 or rf[t + 1] >= 0.0:
                continue
            # Try compact integer scaling!
            # Remember: we ONLY need (m - 2*d)*r[k] <= k*r[k-1] + (m-k)*r[k+1], which holds
            # AUTOMATICALLY with huge room if we evaluate r_exact using a rational a_rat = p / q!
            # Wait: scaling rf so rf[t] ~ 10000 and rounding gives exact integer r!
            # Even better: use exact rational a_rat = Fraction(round(a * 100), 100), compute exact K_k(a_rat)/C(m,k),
            # then round upwards/downwards or clear small common scale!
            for scale in [50, 200, 1000, 10000]:
                # Normalize rf so min(rf[:t+1]) == scale
                mn = min(rf[:t + 1])
                r_int = [max(1, int(round(x * scale / mn))) for x in rf[:t + 1]]
                # Check pointwise g[k] >= 0
                ok = True
                g = []
                for j in range(t + 1):
                    adj = (j * r_int[j - 1] if j > 0 else 0) + ((m - j) * r_int[j + 1] if j < t else 0)
                    gj = adj - (m - 2 * d) * r_int[j]
                    if gj < 0:
                        ok = False
                        break
                    g.append(gj)
                if not ok:
                    continue
                S1 = sum(math.comb(m, j) * r_int[j] for j in range(t + 1))
                den = sum(math.comb(m, j) * g[j] * r_int[j] for j in range(t + 1))
                lhs = (1 << n) * den
                rhs = 2 * d * S1 * S1
                if lhs > rhs:
                    # Prefer smaller bit-length of r[0] (easier for Lean kernel!), breaking ties by ratio
                    bits = max(x.bit_length() for x in r_int)
                    ratio = float(Fraction(lhs, rhs))
                    score = (bits, -ratio)
                    if best is None or score < best[0]:
                        best = (score, r_int, ratio)
                    break  # smallest scale that works for this (t, a)
    if best is None:
        return None
    _, r_int, _ = best
    return verify_and_pack_witness(n, m, d, r_int, use_parity_ext)

def verify_and_pack_witness(n: int, m: int, d: int, r: list, use_parity_ext: bool):
    t = len(r) - 1
    assert all(isinstance(x, int) and x >= 0 for x in r) and any(x > 0 for x in r)
    g = []
    for k in range(t + 1):
        adj = (k * r[k - 1] if k > 0 else 0) + ((m - k) * r[k + 1] if k < t else 0)
        gk = adj - (m - 2 * d) * r[k]
        assert gk >= 0, f"Negative g[{k}]={gk}"
        g.append(gk)
    S1 = sum(math.comb(m, k) * r[k] for k in range(t + 1))
    den = sum(math.comb(m, k) * g[k] * r[k] for k in range(t + 1))
    lhs = (1 << n) * den
    rhs = 2 * d * S1 * S1
    assert lhs > rhs, f"Inequality failed: lhs={lhs} <= rhs={rhs}"
    mc_lower_bound = m if use_parity_ext else (m + 1)
    return {
        "n": n,
        "code_m": m,
        "code_d": d,
        "use_parity_ext": use_parity_ext,
        "mc_deg2_lower_bound": mc_lower_bound,
        "t": t,
        "r": r,
        "max_r_bits": max(x.bit_length() for x in r),
        "lhs_over_rhs_approx": round(float(Fraction(lhs, rhs)), 6),
    }

def build_shortened_golay_20_8_8():
    """
    Construct the standard [24, 12, 8] extended binary Golay code G_24 = [I_12 | B],
    shorten on the last 4 information coordinates (equivalently take rows 0..7 of G_24
    restricted to columns 0..7 and 12..23 = 20 columns!), yielding an explicit [20, 8, 8]
    binary linear code!
    """
    # Standard 12x12 matrix B for extended Golay [24, 12, 8]:
    # First row: [0, 1,1,1,1,1,1,1,1,1,1,1], remaining 11x11: cyclic shifts of quadratic residues mod 11!
    # QR mod 11: {1, 3, 4, 5, 9}; first column of 11x11 is all 1s, complement of QR + 0?
    # Let's construct via classic icosahedral / Paley adjacency matrix + all-1 border!
    # Actually: P_11 has P[i, j] = 1 iff (j - i) mod 11 in {0, 2, 6, 7, 8, 10} (non-residues + 0: weight 6 per row)
    # Wait: let's verify all 2^12 - 1 nonzero codewords have weight >= 8!
    qr = {1, 3, 4, 5, 9}
    nqr0 = {0, 2, 6, 7, 8, 10}
    # B is 12x12: row 0 = [0, 1,1,...,1] (weight 11); row i (1..11) = [1, (j-i) mod 11 in nqr0] (weight 7)
    B = []
    B.append([0] + [1] * 11)
    for i in range(11):
        row = [1] + [1 if ((j - i) % 11) in nqr0 else 0 for j in range(11)]
        B.append(row)
    # Full [24, 12, 8] generator rows (as 24-bit ints)
    G24 = []
    for i in range(12):
        val = 1 << i
        for j in range(12):
            if B[i][j]:
                val |= 1 << (12 + j)
        G24.append(val)
    # Verify G24 has min weight 8 across all 4095 nonzero codewords!
    min_w24 = 24
    for mask in range(1, 1 << 12):
        cw = 0
        for i in range(12):
            if (mask >> i) & 1:
                cw ^= G24[i]
        w = cw.bit_count()
        if w < min_w24:
            min_w24 = w
    assert min_w24 == 8, f"Golay G24 min weight {min_w24} != 8"

    # Shorten at coordinates 8, 9, 10, 11 (take first 8 rows, delete cols 8..11 -> 20 cols):
    G20 = []
    for i in range(8):
        val = 1 << i
        for j in range(12):
            if B[i][j]:
                val |= 1 << (8 + j)
        G20.append(val)
    # Verify ALL 255 nonzero codewords of G20 have weight >= 8!
    wt_dist = {}
    for mask in range(1, 256):
        cw = 0
        for i in range(8):
            if (mask >> i) & 1:
                cw ^= G20[i]
        w = cw.bit_count()
        wt_dist[str(w)] = wt_dist.get(str(w), 0) + 1
    assert min(int(k) for k in wt_dist) == 8
    return {
        "params": [20, 8, 8],
        "generator_rows_int": G20,
        "weight_distribution_nonzero": wt_dist,
        "min_distance": 8,
    }

def main():
    asymp = compute_asymptotic_thresholds()

    # Exact radial inner-product witnesses for key crypto & benchmark field sizes!
    witness_specs = [
        ("GF(2^7)", 7, 18, 8, True),
        ("AES_GF(2^8)", 8, 19, 8, False),
        ("GF(2^16)", 16, 44, 16, False),
        ("GCM_GF(2^128)", 128, 424, 128, False),
        ("NIST_B233", 233, 790, 234, True),
        ("NIST_B283", 283, 964, 284, True),
    ]
    witnesses = {}
    for name, n, m, d, use_ext in witness_specs:
        w = build_exact_cd_integer_witness(n, m, d, use_ext)
        assert w is not None, f"Failed to build witness for {name}"
        witnesses[name] = w
        print(f"  Witness {name}: code=[{w['code_m']},{n},{w['code_d']}] (ext={use_ext}) => MC_deg2 >= {w['mc_deg2_lower_bound']} (t={w['t']}, max_bits={w['max_r_bits']}, ratio={w['lhs_over_rhs_approx']})")

    # Build comprehensive table across n = 1..16, 32, 64, 128, 233, 283
    table = []
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 32, 64, 128, 233, 283]:
        g = griesmer_exact(n, n)
        assert g == 3 * n - 2 - (n - 1).bit_count()
        unr = 2 * n if 3 <= n <= 9 else (2 * n - 1)
        eb = finite_eb_floor(n) if n <= 283 else -1
        # Best certified deg<=2 bound
        deg2_best = g
        for w in witnesses.values():
            if w["n"] == n and w["mc_deg2_lower_bound"] > deg2_best:
                deg2_best = w["mc_deg2_lower_bound"]
        if eb > deg2_best:
            deg2_best = eb
        table.append({
            "n": n,
            "unrestricted_2n_sub_1": 2 * n - 1,
            "unrestricted_best": unr,
            "griesmer_deg2": g,
            "finite_eb_deg2": eb,
            "certified_deg2_floor": deg2_best,
            "certified_deg2_ratio": round(deg2_best / n, 4),
        })

    golay20 = build_shortened_golay_20_8_8()
    print(f"  Shortened Golay [20, 8, 8] VERIFIED! Weight dist: {golay20['weight_distribution_nonzero']}")

    out = {
        "asymptotic_thresholds": asymp,
        "exact_radial_delsarte_witnesses": witnesses,
        "shortened_golay_20_8_8": golay20,
        "master_coding_table": table,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp2_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("EXP2 COMPLETE!")

if __name__ == "__main__":
    main()
