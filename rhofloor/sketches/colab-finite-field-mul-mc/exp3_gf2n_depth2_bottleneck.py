#!/usr/bin/env python3
"""
Wave 44B (Sketch 74) — Experiment 3:
Multiplicative-Depth-2 (d_nl <= 2) Exact n +/- eps*n Layer-Bottleneck & 2.5n Jump Analysis,
combining Layer-1 Griesmer (m < ceil(5n/2) - 2 => m_2 >= n - 1), Layer-2 Griesmer
(m_1 >= 3n - m - 2 - popcount(n - m_1 - 1)), and asymptotic Hamming/MRRW1 tightening,
plus honest verification of the sharp (m_1, m_2) = (n, n) boundary!
"""

import json
import math
import os

def griesmer_exact(k: int, d: int) -> int:
    if k <= 0:
        return 0
    if d <= 0:
        return k
    return sum((d + (1 << i) - 1) // (1 << i) for i in range(k))

def H2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)

def feasible_depth2_window(n: int, m: int):
    """
    Exact finite-n feasible set of (m1, m2) with m1 + m2 = m satisfying BOTH:
      1. Layer-1 Griesmer: if m2 < n, then m1 >= griesmer(n - m2, n)
      2. Layer-2 Griesmer: if m1 < n, then m2 >= griesmer(n, n - m1)
    """
    feas = []
    for m1 in range(m + 1):
        m2 = m - m1
        ok1 = True if m2 >= n else (m1 >= griesmer_exact(n - m2, n))
        ok2 = True if m1 >= n else (m2 >= griesmer_exact(n, n - m1))
        if ok1 and ok2:
            feas.append((m1, m2))
    return feas

def main():
    # 1. Exact finite-n feasible (m1, m2) windows for key field sizes at near-2n budgets!
    finite_windows = []
    specs = [
        ("GF(2^3)", 3, [5, 6, 7]),
        ("GF(2^4)", 4, [7, 8, 9, 10]),
        ("AES GF(2^8)", 8, [16, 17, 18, 19, 20, 24]),
        ("GCM GF(2^128)", 128, [255, 256, 260, 280, 317, 318, 350, 375]),
        ("NIST B-233", 233, [465, 466, 480, 580, 581, 693]),
        ("NIST B-283", 283, [565, 566, 600, 705, 706, 843]),
    ]
    for label, n, m_list in specs:
        jump_threshold = (5 * n + 1) // 2 - 2  # ceil(5n/2) - 2
        for m in m_list:
            feas = feasible_depth2_window(n, m)
            if feas:
                m1_min, m1_max = min(x[0] for x in feas), max(x[0] for x in feas)
                m2_min, m2_max = min(x[1] for x in feas), max(x[1] for x in feas)
            else:
                m1_min = m1_max = m2_min = m2_max = None
            # Verify our closed-form Lean theorems hold on EVERY feasible (m1, m2):
            clog_n = (n - 1).bit_length()  # Nat.clog 2 n
            for m1, m2 in feas:
                assert 3 * n <= m + m1 + clog_n + 2, f"Layer-2 Griesmer failed at n={n}, m={m}, m1={m1}"
                if 2 * m + 4 < 5 * n:
                    assert m2 >= n - 1, f"2.5n jump failed at n={n}, m={m}, m2={m2}"
            finite_windows.append({
                "field": label,
                "n": n,
                "m": m,
                "m_over_n": round(m / n, 4),
                "jump_threshold_ceil_5n_2_sub_2": jump_threshold,
                "below_jump_threshold": (2 * m + 4 < 5 * n),
                "m1_range": [m1_min, m1_max],
                "m2_range": [m2_min, m2_max],
                "feasible_count": len(feas),
            })

    # 2. Asymptotic curve for m = (2 + eps) n (eps in [0, 1.5]):
    #    Compare Layer-2 Griesmer (m1/n >= 1 - eps) vs Layer-2 Hamming sphere-packing
    #    (m2/n >= 1 + (m2/n)*H2((1 - m1/n)/(2*m2/n))!)
    asymp_curve = []
    for eps in [0.0, 0.01, 0.05, 0.1, 0.2, 0.3, 0.49, 0.50, 0.75, 1.0, 1.5]:
        tot = 2.0 + eps
        # Layer-1 Griesmer asymptotic upper bound on m1/n:
        # If m2/n < 1 (i.e. m1/n > 1 + eps), we have k1/n = 1 - m2/n > 0, and
        # Griesmer gives m1/n >= 2 + (1 - m2/n) = 3 - m2/n => m/n >= 3.0!
        # Even for finite k1 >= 2, m/n >= 2.5!
        # Wait: for m/n < 2.5, m2/n >= 1 (exact!) => m1/n <= 1 + eps.
        # For m/n >= 2.5, m2 = n - 2 gives m1 >= 1.5n (m1/n = 1.5), and for m/n >= 3.0, m2 = 0 (deg<=2) becomes Griesmer-feasible!
        m1_ub_griesmer = (1.0 + eps) if tot < 2.5 else (1.5 if tot < 3.0 else tot)
        # Layer-2 Griesmer lower bound on m1/n: m1 + (1 + 2*(1 - m1)) <= tot => 3 - m1 <= tot => m1 >= 3 - tot = 1 - eps
        m1_lb_griesmer = max(0.0, 1.0 - eps)
        # Layer-2 Hamming (sphere-packing) lower bound on m1/n:
        # For a = 1 - m1/n > 0, m2/n = tot - (1 - a) = 1 + eps + a.
        # Sphere packing: 1 / (m2/n) <= 1 - H2(a / (2 * (m2/n)))  <=>  H2(a / (2*(1+eps+a))) <= (eps + a)/(1 + eps + a)
        lo, hi = 0.0, 1.0
        for _ in range(80):
            a = 0.5 * (lo + hi)
            m2_r = 1.0 + eps + a
            if H2(a / (2.0 * m2_r)) <= (eps + a) / m2_r:
                lo = a
            else:
                hi = a
        a_max_hamming = 0.5 * (lo + hi)
        m1_lb_hamming = max(0.0, 1.0 - a_max_hamming)
        # Verify sharp boundary at eps = 0:
        if eps == 0.0:
            assert abs(m1_lb_griesmer - 1.0) < 1e-9
            assert abs(m1_lb_hamming - 1.0) < 1e-9
            assert abs(m1_ub_griesmer - 1.0) < 1e-9
        asymp_curve.append({
            "eps": eps,
            "m_over_n": round(tot, 4),
            "m1_lb_griesmer": round(m1_lb_griesmer, 5),
            "m1_lb_hamming": round(m1_lb_hamming, 5),
            "m1_ub_griesmer": round(m1_ub_griesmer, 5),
            "sharp_2n_boundary_at_n_n": (eps == 0.0),
        })

    out = {
        "finite_depth2_windows": finite_windows,
        "asymptotic_depth2_curve": asymp_curve,
    }
    out_path = os.path.join(os.path.dirname(__file__), "exp3_out.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print("EXP3 COMPLETE!")
    for row in finite_windows:
        if row["field"] in ("AES GF(2^8)", "GCM GF(2^128)", "NIST B-233") and row["m"] in (16, 17, 18, 256, 317, 318, 466):
            print(f"  {row['field']} m={row['m']}: m1 in {row['m1_range']}, m2 in {row['m2_range']} (below_jump={row['below_jump_threshold']})")

if __name__ == "__main__":
    main()
