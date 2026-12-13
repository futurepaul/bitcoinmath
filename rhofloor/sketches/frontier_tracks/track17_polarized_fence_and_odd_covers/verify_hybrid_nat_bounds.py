#!/usr/bin/env python3
"""
Exact pure-N arithmetic verification for Track 17 Section 1 (Polarized Hybrid Extraction
beyond h = n^2 / 2 up to h < (12 - 8*sqrt(2)) * n^2).

Mirrors `Track17.lean:hybrid_param_solver_beyond_half_nsq` (L2763) and
`row_filtration_backsub_proj` (L1981) EXACTLY:
  - g_num = min(num^2 + 16*den^2 - 24*num*den, 2*den^2)
  - g_den = 64 * den^2
  - Requires Lean's exact size threshold: 64 * g_den <= g_num * n
  - Checks ALL 5 Lean proof obligations directly:
      (1) hB == 0 or hB <= (a1 + a2) * (b + 1)
      (2) q + (a1 + b) <= n
      (3) 1 <= m and k + 1 <= m
      (4) hA + n * (a2 + b) + n * (m - 1) + 2 * p * n <= n * n   [exact row-budget!]
      (5) p >= c, k >= c, q >= c where c = (g_num * n) // (8 * g_den)
"""

def verify_general_rational_formula(num, den, n_vals):
    """Test Lean's exact pure-N parameter formulas for h <= (num * n^2) // den, where
    num^2 + 16*den^2 > 24*num*den and num < den, on sampled dense + boundary splits."""
    assert 0 < den and num < den
    gap_poly = num * num + 16 * den * den - 24 * num * den
    assert gap_poly > 0, "num/den must be < 12 - 8*sqrt(2)"
    g_num = min(gap_poly, 2 * den * den)
    g_den = 64 * den * den
    n_min = (64 * g_den + g_num - 1) // g_num
    print(
        f"Testing alpha = {num}/{den} = {num/den:.5f}, "
        f"g_num/g_den = {g_num}/{g_den} = {g_num/g_den:.6f}, Lean n_min = {n_min}"
    )

    for n in n_vals:
        assert 64 * g_den <= g_num * n, f"n={n} below Lean threshold n_min={n_min}"
        c = (g_num * n) // (8 * g_den)
        h_max = (num * n * n) // den
        # Sample dense + boundary splits hB <= hA with hA + hB = h_max
        test_hBs = sorted(
            set(
                [0, 1, 2, h_max // 2, h_max // 2 - 1]
                + [
                    int(h_max * f)
                    for f in [
                        0.0, 0.001, 0.01, 0.05, 0.1, 0.2, 0.25, 0.3,
                        0.32, 0.33, 0.34, 0.4, 0.45, 0.49, 0.499, 0.5,
                    ]
                ]
            )
        )
        test_hBs = [hb for hb in test_hBs if 0 <= hb <= h_max // 2]
        min_pkq = (n, n, n)
        for hB in test_hBs:
            hA = h_max - hB
            gamma_n = (g_num * n) // g_den + 1
            hA_ceil = (hA + n - 1) // n
            X_n = n - hA_ceil - gamma_n
            assert X_n >= 0, f"X_n < 0 at n={n}, hA={hA}"
            if 3 * X_n >= n:
                b = (n + X_n) // 4
                a2 = X_n - b
                a1 = n - b - gamma_n
            else:
                a2 = 0
                b = X_n
                a1 = n - b - gamma_n
            q = gamma_n
            k = gamma_n // 4
            m = k + 1
            p = gamma_n // 8
            assert a1 >= 0 and a2 >= 0 and b >= 0
            # Verify ALL 5 exact Lean obligations (Track17.lean:2774-2778 & 1989)
            assert (hB == 0) or (hB <= (a1 + a2) * (b + 1)), (
                f"FAIL hB bound at n={n}, hB={hB}, hA={hA}"
            )
            assert q + (a1 + b) <= n, f"FAIL q budget at n={n}"
            assert 1 <= m and k + 1 <= m, f"FAIL m/k at n={n}"
            assert hA + n * (a2 + b) + n * (m - 1) + 2 * p * n <= n * n, (
                f"FAIL Lean row-budget at n={n}, hA={hA}, hB={hB}: "
                f"{hA + n*(a2+b) + n*(m-1) + 2*p*n} > {n*n}"
            )
            assert p >= c and k >= c and q >= c and c >= 1, f"FAIL c={c} at n={n}"
            min_pkq = (min(min_pkq[0], p), min(min_pkq[1], k), min(min_pkq[2], q))
        print(
            f"  n={n:7d}: {len(test_hBs)} sampled/boundary splits PASS exact Lean obligations! "
            f"c={c}, min (p, k, q) = {min_pkq}"
        )


if __name__ == "__main__":
    verify_general_rational_formula(2, 3, [9216, 20000])
    verify_general_rational_formula(68, 100, [50000, 100000])
    verify_general_rational_formula(686, 1000, [1400000, 2000000])
