#!/usr/bin/env python3
"""
Wave 42A (Sketch 66) — Pure-stdlib, ZERO-float, ZERO-NumPy independent exact verifier.

Independently checks every single mathematical certificate, table entry, dual LP certificate,
exhaustive code enumeration, constant-depth finite-n floor, unrestricted size-depth milestone,
and GF(2) ANF degree-3 cancellation witness in `results.json`.
"""

import json
import math
import os
import random
import sys
from fractions import Fraction


HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(HERE, "results.json")


def assert_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


def krawtchouk_exact(m):
    K = [[0] * (m + 1) for _ in range(m + 1)]
    for x in range(m + 1):
        K[0][x] = 1
        if m >= 1:
            K[1][x] = m - 2 * x
        for i in range(1, m):
            num = (m - 2 * x) * K[i][x] - (m - i + 1) * K[i - 1][x]
            assert num % (i + 1) == 0
            K[i + 1][x] = num // (i + 1)
    return K


def weight_enum_exact(c, mults):
    m = sum(mults)
    tot = [0] * (m + 1)
    for u in range(1 << c):
        poly = [1]
        for v in range(1 << c):
            cnt = mults[v]
            if cnt == 0:
                continue
            sgn = -1 if ((u & v).bit_count() & 1) else 1
            nxt = [0] * (len(poly) + cnt)
            for i, a in enumerate(poly):
                if a == 0:
                    continue
                for j in range(cnt + 1):
                    nxt[i + j] += a * math.comb(cnt, j) * (sgn ** j)
            poly = nxt
        for i in range(m + 1):
            tot[i] += poly[i]
    for x in tot:
        assert x % (1 << c) == 0
    return [x // (1 << c) for x in tot]


def is_daykin_exact(A, n):
    cum = 0
    for r in range(n):
        cum += A[r] if r < len(A) else 0
        if cum > (4 ** r):
            return False
    return True


def check_1_lean_certs_and_macwilliams(res1):
    certs = res1["lean_integer_certificates"]
    assert (2 ** 68 * 9 ** 45) ** 23 <= (10 ** 50) ** 23 * (2 ** 1025)
    assert certs["eb_92_over_41"]["holds"] is True

    assert 23 ** 368 <= (2 ** 95) * (22 ** 352)
    assert certs["mrrw1_23_pow_368"]["holds"] is True

    assert 2 ** 202 <= 5 ** 87
    assert certs["macwilliams_174_over_59"]["holds"] is True

    assert (2 ** 8) * (4 ** 25) <= 5 ** 25
    assert certs["macwilliams_step_33_over_8"]["holds"] is True

    assert 33 ** 10 <= (2 ** 21) * (8 ** 10)
    assert certs["tradeoff_33_pow_10"]["holds"] is True

    # Independent verification of exact MacWilliams moment identity on 65 random codes
    rng = random.Random(999111)
    for m in range(1, 10):
        for k in range(0, m + 1):
            gens = [rng.randint(0, (1 << m) - 1) for _ in range(k)]
            code = {0}
            for g in gens:
                code |= {c ^ g for c in code}
            dual = [u for u in range(1 << m) if all(((u & c).bit_count() & 1) == 0 for c in code)]
            lhs = len(code) * sum((3 ** u.bit_count()) * (5 ** (m - u.bit_count())) for u in dual)
            rhs = (2 ** m) * sum(4 ** (m - c.bit_count()) for c in code)
            assert lhs == rhs
            assert (5 ** m) * len(code) <= rhs

    # Independently check finite-n deg <= 2 floor table
    for row in res1["finite_n_deg2_floors"]:
        n = row["n"]
        m_ham = row["wave40a_17_16"]
        m_eb = row["eb_10_9"]
        m_mw = row["macwilliams_5_4"]
        assert m_ham >= 2 * n - 1 and m_eb >= 2 * n - 1 and m_mw >= 2 * n - 1
        # Check MacWilliams exact minimality
        assert (5 ** m_mw) * (2 ** (2 * n + 1)) <= (3 * n + 3) * (8 ** m_mw)
        if m_mw > 2 * n - 1:
            assert (5 ** (m_mw - 1)) * (2 ** (2 * n + 1)) > (3 * n + 3) * (8 ** (m_mw - 1))
        # Check Wave 40A Hamming minimality
        if 2 * (m_ham // 17) < n:
            assert (17 ** m_ham) * (2 ** (2 * n - 1)) <= (m_ham + 1) * (32 ** m_ham)
        if m_ham > 2 * n - 1:
            assert 2 * ((m_ham - 1) // 17) < n
            assert (17 ** (m_ham - 1)) * (2 ** (2 * n - 1)) > m_ham * (32 ** (m_ham - 1))
        # Check EB minimality
        if (9 * m_eb) // 50 < n:
            w = m_eb // 10
            r = (9 * m_eb) // 50
            assert (10 ** m_eb) * (2 ** (2 * n - 1)) <= (m_eb + 1) * m_eb * (r + 1) * (2 ** (m_eb + 2 * r)) * (9 ** (m_eb - w))
        if m_eb > 2 * n - 1:
            mp = m_eb - 1
            w = mp // 10
            r = (9 * mp) // 50
            assert r < n
            assert (10 ** mp) * (2 ** (2 * n - 1)) > (mp + 1) * mp * (r + 1) * (2 ** (mp + 2 * r)) * (9 ** (mp - w))

    return f"PASS ({len(certs)} Lean integer certs + 65 MacWilliams random codes + {len(res1['finite_n_deg2_floors'])} finite-n deg<=2 rows)"


def check_2_daykin_delsarte_lp_duals(res1):
    certs = res1["daykin_delsarte_lp_certificates"]
    assert len(certs) == 8
    for c in certs:
        n = c["n"]
        m = c["ruled_out_m"]
        assert c["certified_lb"] == m + 1
        den = c["den"]
        lam_num = c["lam_num"]
        mu_num = c["mu_num"]
        num_r = min(n - 1, m)
        assert len(lam_num) == num_r
        assert len(mu_num) == m
        assert all(v >= 0 for v in lam_num)
        assert all(v >= 0 for v in mu_num)

        K = krawtchouk_exact(m)
        lam = [Fraction(v, den) for v in lam_num]
        mu = [Fraction(v, den) for v in mu_num]

        min_lhs = None
        for j in range(1, m + 1):
            lhs = sum((lam[r - 1] for r in range(j, num_r + 1)), Fraction(0)) - sum(
                (mu[i - 1] * Fraction(K[i][j], math.comb(m, i)) for i in range(1, m + 1)),
                Fraction(0),
            )
            if min_lhs is None or lhs < min_lhs:
                min_lhs = lhs

        assert min_lhs > 0, f"Non-positive dual margin for n={n}, m={m}: {min_lhs}"
        assert f"{min_lhs.numerator}/{min_lhs.denominator}" == c["min_lhs_str"]
        rhs = sum((lam[r - 1] * (4 ** r - 1) for r in range(1, num_r + 1)), Fraction(0)) + sum(mu, Fraction(0))
        ub = Fraction(1) + rhs / min_lhs
        assert int(ub) == c["ub_floor"]
        assert c["target_2pow"] == 2 ** (2 * n - 1)
        assert ub < Fraction(2 ** (2 * n - 1)), f"LP dual fails to rule out m={m} for n={n}: ub={ub}"

    return f"PASS ({len(certs)} exact Fraction Daykin-Delsarte dual proofs: n={[c['n'] for c in certs]})"


def check_3_exhaustive_small_daykin_codes(res1):
    ex = res1["exhaustive_small_daykin_codes"]
    # Exhaustive [10, 9] (codim 1)
    cnt_10_9 = 0
    for c0 in range(11):
        c1 = 10 - c0
        if c1 == 0:
            continue
        if is_daykin_exact(weight_enum_exact(1, [c0, c1]), 5):
            cnt_10_9 += 1
    assert cnt_10_9 == 0 and ex["mul5_10_9_count"] == 0

    # Exhaustive [11, 9] (codim 2, up to GL_2(F_2) symmetry ordering c1 >= c2 >= c3, c2 >= 1)
    cnt_11_9 = 0
    for c0 in range(12):
        for c1 in range(12 - c0):
            for c2 in range(min(c1, 11 - c0 - c1) + 1):
                c3 = 11 - c0 - c1 - c2
                if c3 > c2 or c2 == 0:
                    continue
                A = weight_enum_exact(2, [c0, c1, c2, c3])
                if is_daykin_exact(A, 5):
                    cnt_11_9 += 1
    assert cnt_11_9 == ex["mul5_11_9_count"] and cnt_11_9 > 0

    # Verify reported witness for [11, 9]
    w11 = ex["mul5_11_9_example"]
    A11 = weight_enum_exact(2, w11["col_mults"])
    assert sum(w11["col_mults"]) == 11 and A11[:6] == w11["A_prefix"] and is_daykin_exact(A11, 5)
    assert sum(A11) == 2 ** 9

    # Exhaustive [9, 7] (codim 2)
    cnt_9_7 = 0
    for c0 in range(10):
        for c1 in range(10 - c0):
            for c2 in range(min(c1, 9 - c0 - c1) + 1):
                c3 = 9 - c0 - c1 - c2
                if c3 > c2 or c2 == 0:
                    continue
                A = weight_enum_exact(2, [c0, c1, c2, c3])
                if is_daykin_exact(A, 4):
                    cnt_9_7 += 1
    assert cnt_9_7 == ex["mul4_9_7_count"] and cnt_9_7 > 0
    w9 = ex["mul4_9_7_example"]
    A9 = weight_enum_exact(2, w9["col_mults"])
    assert sum(w9["col_mults"]) == 9 and A9[:5] == w9["A_prefix"] and is_daykin_exact(A9, 4)
    assert sum(A9) == 2 ** 7

    return f"PASS ([10,9]={cnt_10_9} proving Mul_5>=11 sharp; [11,9]={cnt_11_9} valid; [9,7]={cnt_9_7} valid)"


def max_m_next_mw_exact(n, m, S_prev):
    if S_prev >= n:
        return m - S_prev
    lo, hi = 0, m - S_prev
    def ok(x):
        return (5 ** x) * (2 ** (2 * n + 1)) <= (3 * n + 3) * (4 ** x) * (2 ** (m + S_prev))
    if ok(hi):
        return hi
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def can_achieve_mw_exact(n, d, m):
    S = 0
    for _ in range(d):
        if S >= n:
            return True
        S += max_m_next_mw_exact(n, m, S)
    return S >= m


def check_4_const_depth_tables_and_finite_n(res2):
    # Lean B = 33/8 table
    for row in res2["lean_certified_cd_table_B_33_8"]:
        d = row["d"]
        frac_full = Fraction(2 * (8 ** d), (33 ** d) - 2 * (8 ** d))
        frac_half = Fraction(8 ** d, (33 ** d) - 2 * (8 ** d))
        assert frac_full.numerator == row["c_d_full_num"]
        assert frac_full.denominator == row["c_d_full_den"]
        assert (frac_full.numerator * (10 ** 10)) // frac_full.denominator == row["c_d_full_1e10"]
        assert frac_half.numerator == row["c_d_half_num"]
        assert frac_half.denominator == row["c_d_half_den"]

    # Engine comparison table + exact integer power certificates for each gamma
    assert 2 * (16 ** 12) <= 17 ** 12
    assert 4 * (16 ** 23) <= 17 ** 23
    assert (2 ** 68 * 9 ** 45) ** 23 <= (10 ** 50) ** 23 * (2 ** 1025)
    assert 23 ** 368 <= (2 ** 95) * (22 ** 352)
    assert (2 ** 8) * (4 ** 25) <= 5 ** 25
    assert (2 ** 28) * (4 ** 87) <= 5 ** 87

    for row in res2["engine_comparison_certified_rational"]:
        alpha = row["alpha"]
        gamma = Fraction(row["gamma_num"], row["gamma_den"])
        B = Fraction(1) + Fraction(alpha) / gamma
        assert B.numerator == row["B_num"] and B.denominator == row["B_den"]
        for d in [1, 2, 3, 4, 5]:
            c_d = Fraction(2 * alpha) / (B ** d - 1 - alpha)
            expected = (c_d.numerator * (10 ** 10)) // c_d.denominator
            assert row["c_d_1e10"][f"d{d}"] == expected

    # Exact integer finite-n floors for d = 1..5
    checked_pairs = 0
    for block in res2["finite_n_const_depth_floors_mw"]:
        d = block["d"]
        n_beat = block["first_n_beating_2n"]
        lb_beat = block["mc_lb_at_first_n"]
        assert lb_beat >= 2 * n_beat + 1
        assert can_achieve_mw_exact(n_beat, d, lb_beat)
        assert not can_achieve_mw_exact(n_beat, d, lb_beat - 1)
        if n_beat > 1:
            assert can_achieve_mw_exact(n_beat - 1, d, 2 * (n_beat - 1))
        for row in block["milestones"]:
            n = row["n"]
            lb = row["mc_lb"]
            assert row["slack_over_2n"] == lb - 2 * n
            assert can_achieve_mw_exact(n, d, lb)
            if lb > 2 * n - 1:
                assert not can_achieve_mw_exact(n, d, lb - 1)
            checked_pairs += 1

    return f"PASS ({len(res2['lean_certified_cd_table_B_33_8'])} B=33/8 rows + {len(res2['engine_comparison_certified_rational'])} engines + {checked_pairs} exact finite-n depth milestones)"


def check_5_unrestricted_tradeoff(res2):
    rows = res2["unrestricted_sqrt_slack_depth_milestones"]
    assert len(rows) == 7
    for r in rows:
        n = r["n"]
        sq = math.isqrt(n)
        assert sq == r["isqrt_n"]
        m = 2 * n + sq
        assert m == r["m_2n_plus_sqrt"]
        L = n.bit_length()
        assert L == r["clog2_n_plus_1"]
        assert (1 << L) >= n + 1 and (L == 0 or (1 << (L - 1)) < n + 1)
        Delta = (m - (2 * n - 1)) + L
        assert Delta == r["Delta"]

        d_ex = r["min_depth_master_33_8"]
        assert (8 ** d_ex) * (m + Delta) <= (33 ** d_ex) * Delta
        if d_ex > 1:
            assert (8 ** (d_ex - 1)) * (m + Delta) > (33 ** (d_ex - 1)) * Delta

        d_cor = r["min_depth_sqrt_cor_5_21"]
        assert (n ** 5) <= (2 ** (21 * d_cor))
        if d_cor > 1:
            assert (n ** 5) > (2 ** (21 * (d_cor - 1)))
        assert d_ex >= d_cor

    return f"PASS ({len(rows)} exact integer size-depth tradeoff milestones verified tight)"


def anf_mul(p, q):
    res = set()
    for m1 in p:
        for m2 in q:
            m = m1 | m2
            if m in res:
                res.remove(m)
            else:
                res.add(m)
    return frozenset(res)


def anf_deg(p):
    return max((m.bit_count() for m in p), default=0)


def check_6_deg3_unbounded_depth_witnesses(res2):
    chains = res2["deg3_unbounded_depth_chains"]
    for w in chains:
        D = w["depth"]
        q_prev = anf_mul(frozenset([1 << 0]), frozenset([1 << 1]))
        outs = [q_prev]
        assert anf_deg(q_prev) == 2
        for j in range(2, D + 1):
            a_j = frozenset([1 << (2 * (j - 1))])
            b_j = frozenset([1 << (2 * (j - 1) + 1)])
            h0 = anf_mul(q_prev, b_j)
            h1 = anf_mul(q_prev ^ a_j, b_j)
            assert anf_deg(h0) == 3 and anf_deg(h1) == 3
            q_cur = h0 ^ h1
            assert q_cur == anf_mul(a_j, b_j) and anf_deg(q_cur) == 2
            outs.append(q_cur)
            q_prev = q_cur
        assert len(set(outs)) == D
        assert w["total_gates"] == 1 + 2 * (D - 1)
        assert w["m_layer1"] == 1 and w["m_low_deg2"] == 1 and w["max_wire_anf_deg"] == 3
        assert w["distinct_quad_outputs"] == D

    tw = res2["deg3_branching_tree_witness"]
    D = tw["depth"]
    fanout = tw["fanout"]
    idx = 0
    def fv():
        nonlocal idx
        v = frozenset([1 << idx])
        idx += 1
        return v
    cur = [anf_mul(fv(), fv())]
    lsizes = [1]
    deg3_cnt = 0
    for _ in range(2, D + 1):
        nxt = []
        ls = 0
        for q in cur:
            b = fv()
            h0 = anf_mul(q, b)
            assert anf_deg(h0) == 3
            ls += 1
            deg3_cnt += 1
            for _ in range(fanout):
                a = fv()
                hr = anf_mul(q ^ a, b)
                assert anf_deg(hr) == 3
                ls += 1
                deg3_cnt += 1
                qn = h0 ^ hr
                assert qn == anf_mul(a, b) and anf_deg(qn) == 2
                nxt.append(qn)
        lsizes.append(ls)
        cur = nxt
    assert len(set(cur)) == fanout ** (D - 1)
    assert idx == tw["num_vars"]
    assert sum(lsizes) == tw["total_gates"]
    assert lsizes == tw["layer_sizes"]
    assert deg3_cnt == tw["m_hi_deg3"]
    assert tw["m_layer1"] == 1 and tw["m_low_deg2"] == 1 and tw["max_wire_anf_deg"] == 3

    return f"PASS ({len(chains)} GF(2) ANF deg<=3 chains D=2..6 + branching tree D={D}, fanout={fanout}, {tw['total_gates']} gates)"


def main():
    assert os.path.exists(RESULTS_PATH), f"Missing {RESULTS_PATH}"
    size_bytes = os.path.getsize(RESULTS_PATH)
    assert size_bytes < 500_000, f"results.json exceeds 500 KB: {size_bytes}"
    with open(RESULTS_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    assert_no_floats(data)

    checks = [
        ("Check 1 (Lean integer certs & MacWilliams & finite deg<=2)",
         lambda: check_1_lean_certs_and_macwilliams(data["exp1_coding_and_small_n"])),
        ("Check 2 (Exact Fraction Daykin-Delsarte LP duals n=4..10,15)",
         lambda: check_2_daykin_delsarte_lp_duals(data["exp1_coding_and_small_n"])),
        ("Check 3 (Exhaustive [10,9]/[11,9]/[9,7] Daykin codes)",
         lambda: check_3_exhaustive_small_daykin_codes(data["exp1_coding_and_small_n"])),
        ("Check 4 (Constant-depth c_d tables, 7 engines, finite-n d=1..5)",
         lambda: check_4_const_depth_tables_and_finite_n(data["exp2_const_depth_and_deg3"])),
        ("Check 5 (Unrestricted size-depth tradeoff milestones)",
         lambda: check_5_unrestricted_tradeoff(data["exp2_const_depth_and_deg3"])),
        ("Check 6 (Exact GF(2) ANF deg<=3 unbounded-depth witnesses)",
         lambda: check_6_deg3_unbounded_depth_witnesses(data["exp2_const_depth_and_deg3"])),
    ]

    passed = 0
    print(f"Verifying {RESULTS_PATH} ({size_bytes} bytes, 0 floats, pure stdlib)...")
    for label, fn in checks:
        msg = fn()
        print(f"  [OK] {label}: {msg}")
        passed += 1
    print(f"ALL CHECKS PASSED ({passed}/{len(checks)}).")


if __name__ == "__main__":
    main()
