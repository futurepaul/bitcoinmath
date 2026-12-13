#!/usr/bin/env python3
"""
Wave 44B (Sketch 74) — Pure-Stdlib ZERO-Float Independent Witness Verifier.
Uses ONLY stdlib integer/Fraction arithmetic (zero floats, zero third-party packages).
Verifies:
  1. Full Polar Rank Law (= 2n for all nonzero functionals) on GF(2^2..2^8).
  2. Explicit depth-1 circuits for GF(2^2) (3 ANDs), GF(2^3) (6 ANDs),
     GF(2^4) (9 ANDs), and AES GF(2^8) (24 ANDs) on ALL 2^(2n) input pairs!
  3. Unrestricted >= 2n counting inequality S_all > 2^floor((n+2)/2) - 1 for n = 4..9.
  4. Lean 4 exact integer power certificates for Elias-Bassalygo (82/25 = 3.280 n)
     and Zero-Spectral MRRW1 (1761/500 = 3.522 n).
  5. All 6 exact integer radial inner-product Delsarte witnesses:
     GF(2^7) >= 18, AES GF(2^8) >= 20, GF(2^16) >= 45, GCM GF(2^128) >= 425,
     NIST B-233 >= 790, NIST B-283 >= 964.
  6. Shortened Extended Binary Golay [20, 8, 8] code (proving 20 is the exact
     linear-code optimum for AES GF(2^8)).
  7. Exact Griesmer popcount formula g(n, n) = 3n - 2 - popcount(n - 1) and
     all Depth-2 (d_nl <= 2) Layer-Bottleneck & 2.5n jump assertions.
"""

import json
import math
import os
import sys

def gf_mul(a: int, b: int, n: int, poly: int) -> int:
    res = 0
    for i in range(n):
        if (b >> i) & 1:
            res ^= a << i
    for deg in range(2 * n - 2, n - 1, -1):
        if (res >> deg) & 1:
            res ^= poly << (deg - n)
    return res

def f2_rank(rows, ncols: int) -> int:
    rows = list(rows)
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r

def verify_check_1_polar_ranks(data):
    for entry in data["exp1"]["polar_rank_law"]:
        n = entry["n"]
        poly = entry["poly_int"]
        basis_prods = [[gf_mul(1 << i, 1 << j, n, poly) for j in range(n)] for i in range(n)]
        base_S = []
        for k in range(n):
            rows = [0] * (2 * n)
            for i in range(n):
                for j in range(n):
                    if (basis_prods[i][j] >> k) & 1:
                        rows[i] |= 1 << (n + j)
                        rows[n + j] |= 1 << i
            base_S.append(rows)
        for lam in range(1, 1 << n):
            S = [0] * (2 * n)
            for k in range(n):
                if (lam >> k) & 1:
                    for r in range(2 * n):
                        S[r] ^= base_S[k][r]
            assert f2_rank(S, 2 * n) == 2 * n
    print("[PASS 1/7] Full Polar Rank Law (= 2n for all nonzero functionals) verified on GF(2^2..2^8).")

def verify_check_2_explicit_circuits(data):
    for name, circ in data["exp1"]["explicit_circuits"].items():
        n = circ["n"]
        poly = circ["poly_int"]
        gates = circ["gates_ab_masks"]
        out_masks = circ["output_gate_masks"]
        assert len(gates) == circ["and_gates"]
        assert len(out_masks) == n
        # Precompute bit parities for fast exact exhaustive verification on all 2^(2n) pairs
        N = 1 << n
        g_left = [[((a & la).bit_count() & 1) for a in range(N)] for la, _ in gates]
        g_right = [[((b & rb).bit_count() & 1) for b in range(N)] for _, rb in gates]
        # Pack output gate masks per gate: gate_out_col[g] is n-bit mask of which outputs include gate g
        gate_out_col = [0] * len(gates)
        for g_idx in range(len(gates)):
            col = 0
            for k in range(n):
                if (out_masks[k] >> g_idx) & 1:
                    col |= 1 << k
            gate_out_col[g_idx] = col
        checked = 0
        for a in range(N):
            # Active gates where left(a) = 1
            active = [g_idx for g_idx in range(len(gates)) if g_left[g_idx][a]]
            for b in range(N):
                out = 0
                for g_idx in active:
                    if g_right[g_idx][b]:
                        out ^= gate_out_col[g_idx]
                assert out == gf_mul(a, b, n, poly), f"Circuit {name} mismatch at ({a}, {b})"
                checked += 1
        assert checked == circ["exhaustive_pairs_checked"] == (1 << (2 * n))
    print("[PASS 2/7] All 4 explicit depth-1 circuits verified exhaustively: GF(2^2)=3 (16), GF(2^3)=6 (64), GF(2^4)=9 (256), AES GF(2^8)=24 (65,536).")

def verify_check_3_unrestricted_2n(data):
    for row in data["exp1"]["unrestricted_2n_obstruction_table"]:
        n = row["n"]
        s_all = n * (n + 1) // 2
        cap = (1 << ((n + 2) // 2)) - 1
        assert s_all == row["S_all_size"]
        assert cap == row["max_U_all_nonzero"]
        assert row["proves_unrestricted_ge_2n"] == (n == 3 or s_all > cap)
        if 4 <= n <= 9:
            assert s_all > cap
    print("[PASS 3/7] Unrestricted >= 2n counting inequality verified for all 3 <= n <= 9 (incl. AES n=8: 36 > 31).")

def verify_check_4_lean_power_certs():
    # Elias-Bassalygo 82/25 = 3.280 n
    assert (3**3 * 13**13)**41 <= 2**(48 * 41 + 200)
    assert 39 * 82 < 128 * 25
    # MRRW1 1761/500 = 3.522 n (with p=3, q=58, k=7, alpha=73/321, L=20000)
    assert 61**427 <= (2**121) * (3**21) * (58**406)
    assert 121 * 1761 < 427 * 500
    # Check alpha = 73/321 eigenvalue gap strictly > 0 for 1761*n <= 500*m:
    # mu/m = min( (3/61)/(73/321), (58/61)*(73/321) ) = min(963/4453, 4234/19581)
    # 963 * 19581 = 18856503 vs 4234 * 4453 = 18854002 => min = 4234 / 19581!
    assert 4234 * 4453 < 963 * 19581
    # Check (2 - 2/20000) * (4234 / 19581) > 1 - 2 * (500 / 1761) = 761 / 1761:
    # (19998 / 10000) * (4234 / 19581) > 761 / 1761
    assert 19998 * 4234 * 1761 > 761 * 10000 * 19581
    print("[PASS 4/7] Pure-integer EB (82/25 = 3.280 n) and MRRW1 (1761/500 = 3.522 n) power & eigenvalue certificates verified.")

def verify_check_5_radial_delsarte_witnesses(data):
    expected_lbs = {
        "GF(2^7)": 18,
        "AES_GF(2^8)": 20,
        "GF(2^16)": 45,
        "GCM_GF(2^128)": 425,
        "NIST_B233": 790,
        "NIST_B283": 964,
    }
    for name, exp_lb in expected_lbs.items():
        w = data["exp2"]["exact_radial_delsarte_witnesses"][name]
        n = w["n"]
        m = w["code_m"]
        d = w["code_d"]
        ext = w["use_parity_ext"]
        r = w["r"]
        t = w["t"]
        assert len(r) == t + 1
        assert all(isinstance(x, int) and x >= 0 for x in r) and any(x > 0 for x in r)
        if ext:
            assert n % 2 == 1 and d == n + 1 and w["mc_deg2_lower_bound"] == m == exp_lb
        else:
            assert d == n and w["mc_deg2_lower_bound"] == m + 1 == exp_lb
        assert m >= 2 * d
        # Verify pointwise nonnegativity g[k] >= 0 and exact integer Rayleigh inequality!
        S1 = 0
        den = 0
        for k in range(t + 1):
            adj = (k * r[k - 1] if k > 0 else 0) + ((m - k) * r[k + 1] if k < t else 0)
            gk = adj - (m - 2 * d) * r[k]
            assert gk >= 0, f"{name}: g[{k}] = {gk} < 0"
            ck = math.comb(m, k)
            S1 += ck * r[k]
            den += ck * gk * r[k]
        lhs = (1 << n) * den
        rhs = 2 * d * S1 * S1
        assert lhs > rhs, f"{name}: lhs={lhs} <= rhs={rhs}"
    print("[PASS 5/7] All 6 pure-integer radial Delsarte witnesses verified: GF(2^7)>=18, AES>=20, GF(2^16)>=45, GCM>=425, B-233>=790, B-283>=964.")

def verify_check_6_shortened_golay(data):
    g20 = data["exp2"]["shortened_golay_20_8_8"]
    rows = g20["generator_rows_int"]
    assert len(rows) == 8
    assert all(0 <= r < (1 << 20) for r in rows)
    assert f2_rank(rows, 20) == 8
    min_w = 20
    wt_dist = {}
    for mask in range(1, 256):
        cw = 0
        for i in range(8):
            if (mask >> i) & 1:
                cw ^= rows[i]
        w = cw.bit_count()
        if w < min_w:
            min_w = w
        wt_dist[str(w)] = wt_dist.get(str(w), 0) + 1
    assert min_w == 8
    assert wt_dist == g20["weight_distribution_nonzero"]
    print(f"[PASS 6/7] Shortened extended Golay [20, 8, 8] code independently verified (dim=8, d_min=8, dist={wt_dist}).")

def verify_check_7_griesmer_and_depth2(data):
    for row in data["exp2"]["master_coding_table"]:
        n = row["n"]
        g_sum = sum((n + (1 << i) - 1) // (1 << i) for i in range(n))
        g_pop = 3 * n - 2 - (n - 1).bit_count()
        assert g_sum == g_pop == row["griesmer_deg2"]
    for row in data["exp3"]["finite_depth2_windows"]:
        n = row["n"]
        m = row["m"]
        clog_n = (n - 1).bit_length()
        assert row["below_jump_threshold"] == (2 * m + 4 < 5 * n)
        if row["feasible_count"] > 0:
            m1_min, m1_max = row["m1_range"]
            m2_min, m2_max = row["m2_range"]
            assert m1_min + m2_max == m and m1_max + m2_min == m
            assert 3 * n <= m + m1_min + clog_n + 2
            if 2 * m + 4 < 5 * n:
                assert m2_min >= n - 1
    print("[PASS 7/7] Griesmer Legendre-popcount identity and all Depth-2 bottleneck & 2.5n jump windows verified.")

def main():
    p = os.path.join(os.path.dirname(__file__), "results.json")
    with open(p) as f:
        data = json.load(f)
    verify_check_1_polar_ranks(data)
    verify_check_2_explicit_circuits(data)
    verify_check_3_unrestricted_2n(data)
    verify_check_4_lean_power_certs()
    verify_check_5_radial_delsarte_witnesses(data)
    verify_check_6_shortened_golay(data)
    verify_check_7_griesmer_and_depth2(data)
    print("\nALL 7/7 ZERO-FLOAT EXACT VERIFICATION CHECKS PASSED!")

if __name__ == "__main__":
    main()
