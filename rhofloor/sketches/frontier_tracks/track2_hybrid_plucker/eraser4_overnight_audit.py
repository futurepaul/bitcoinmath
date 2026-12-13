#!/usr/bin/env python3
"""
Track 2 — Selected Finite Examples & Numerical Inequalities Check (Eraser Test #4)
==================================================================================
Pure Python 3.9+ stdlib, exact F_p arithmetic, < 2s runtime.
Checks selected finite examples, counterexamples, and concrete secp256k1
numerical inequalities cited in PROOF_DRAFT.md (finite checks do NOT establish
universal theorems):

1. Curve-only K_{3,7} witnesses over y^2 = x^3 + 7 at p = 211 (n = 199) and
   p = 97 (n = 79): 21 distinct lower-half starts, 42 distinct endpoints, exact
   rank 18/20, and (for p = 211) 42 distinct assigned outputs in [1, 198].
2. Exact lower-half nonconstant affine line maxima (3, 5, 4, 5 < 7) for w = x
   on y^2 = x^3 + 7 at p in {43, 79, 97, 211} for the chosen generators.
3. Coordinate exclusions on y^2 = x^3 + 7 mod 43 (n = 31): x not in {0, 1} and
   y not in {1, 42} on all 30 affine rational points, plus pointwise check of
   M(1/(1+y)) = n/2 + y (hitting labels 15 and 16 on one opposite pair).
4. Theorem 2A ambient diagonal cross-ratio rank C(M-2, 2) on sample M = 4..8,
   Proposition 2B's 8-point Mobius witness on (211, 199) (det = 83, ambient
   rank 15/15, evaluated D = 1 rank 2/3 vs. [1..8] control 3/3), and evaluated
   D = 1 feature-space ranks ([3/3, 5/6]) on six tested partitions (four
   non-anomalous, two anomalous).
5. Exact complete-pair affine/Mobius maxima on y^2 = x^3 + 7 at p in {43, 79,
   97, 211} for four polynomial wires (plus pure-even and single-pair regression
   tests) and the 6-point equality witness over F_97 (w = x + 6y, asserting
   pair closure, wire values, and denominator list [11, 7, 41, 79, 55, 43]).
6. Non-anomalous vanishing-orbit counterexample (y^2 = x^3 + x + 54 over F_127,
   n = 113, ord_127(2) = 7 | 28 = ord_113(2), weighted wrap sum = 0 mod 127 on
   all 112 starts) and exact secp256k1 integer checks (gcd(p-1, n-1) = 6,
   2^6 != 1 mod p, 2^(n-1) != 1 mod p, n - 1 > 6 * 2^160 * 2^93, and asserted
   KST integer-bisection cutoffs matching PROOF_DRAFT.md).
"""

import math
import time
from collections import Counter, defaultdict
from itertools import combinations


def is_prime(n):
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n) + 1))


def build_group(p, a=0, b=7, sel=0):
    assert (4 * a**3 + 27 * b * b) % p != 0
    sq = defaultdict(list)
    for y in range(p):
        sq[(y * y) % p].append(y)
    pts = [(x, y) for x in range(p) for y in sq[(x**3 + a * x + b) % p]]
    n = len(pts) + 1
    assert is_prime(n), f"Order {n} is not prime"
    G = pts[sel]
    tab = {1: G}
    gx, gy = G
    for k in range(2, n):
        x, y = tab[k - 1]
        if x == gx:
            s = (3 * x * x + a) * pow(2 * y, -1, p) % p
        else:
            s = (gy - y) * pow(gx - x, -1, p) % p
        t = (s * s - x - gx) % p
        tab[k] = (t, (s * (x - t) - y) % p)
    assert set(tab.values()) == set(pts) and tab[n - 1] == (gx, (-gy) % p)
    return n, G, tab


def rank_mod_p(rows, p):
    basis = {}
    for row in rows:
        r = [v % p for v in row]
        for i in range(len(r)):
            x = r[i]
            if x:
                if i not in basis:
                    inv = pow(x, -1, p)
                    basis[i] = [(v * inv) % p for v in r]
                    break
                piv = basis[i]
                for c in range(i, len(r)):
                    r[c] = (r[c] - x * piv[c]) % p
    return len(basis)


def verify_curve_only_K37_witness(p, L, R, K, check_injective_outputs=False):
    n, G, tab = build_group(p, 0, 7)
    assert len(set(L + R)) == 10
    assert all(slope % p != 0 for _, slope in L + R)
    assert len(K) == 3 and all(len(row) == 7 for row in K)
    assert all(1 <= k < n - k for row in K for k in row)
    # All 42 endpoints {P_{ij}, 2*P_{ij}} strictly pairwise distinct!
    endpoints = {z for row in K for k in row for z in (k, 2 * k)}
    assert len(endpoints) == 42, f"Expected 42 distinct endpoints, got {len(endpoints)}"
    rows = []
    assigned = []
    for i, (c0, c1) in enumerate(L):
        for j, (d0, d1) in enumerate(R):
            k = K[i][j]
            x1 = tab[k][0]
            x2 = tab[2 * k][0]
            v = (c0 + c1 * x1) % p
            assert (d0 + d1 * x2 - 2 * v) % p == 0
            assigned.extend([v, (2 * v) % p])
            row = [0] * 20
            row[2 * i] = (-2) % p
            row[2 * i + 1] = (-2 * x1) % p
            row[6 + 2 * j] = 1
            row[6 + 2 * j + 1] = x2 % p
            rows.append(row)
    rk = rank_mod_p(rows, p)
    assert rk == 18
    if check_injective_outputs:
        assert len(set(assigned)) == 42
        assert all(1 <= v < n for v in assigned)
        assert max(assigned[::2]) * 2 < n
    assert assigned[0] != K[0][0]  # confirms curve-only (not true ECDLP!)
    return n, G, rk, assigned[0]


def mobius_through_3(u, v, z, x, y, t, p):
    x, y, t = x % p, y % p, t % p
    if len({u, v, z}) < 3 or len({x, y, t}) < 3:
        return None
    A = (t - x) * (z - v) % p
    B = (t - y) * (z - u) % p
    coeff = [
        (x * B - y * A) % p,
        (y * A * u - x * B * v) % p,
        (B - A) % p,
        (u * A - v * B) % p,
    ]
    h = pow(next(c for c in coeff if c), -1, p)
    a, b, c, d = [(w * h) % p for w in coeff]
    assert (a * d - b * c) % p != 0
    for wi, yi in ((u, x), (v, y), (z, t)):
        assert (a * wi + b - yi * (c * wi + d)) % p == 0
    return a, b, c, d


def exact_complete_pair_max(p, n, tab, wfn):
    """Exact max points in complete correctly labelled opposite pairs for 1 affine or Mobius map (n < p)."""
    assert n < p
    pairs = [(k, n - k, wfn(x, y) % p, wfn(x, (-y) % p) % p)
             for k, (x, y) in tab.items() if k < n - k]
    aff_hits = defaultdict(set)
    mob_hits = defaultdict(set)
    for k, l, u, v in pairs:
        if u != v and (k - l) % p != 0:
            a = ((k - l) * pow(u - v, -1, p)) % p
            b = (k - a * u) % p
            aff_hits[(a, b)].add(k)
    for (k, l, u, v), (s, t, z, w) in combinations(pairs, 2):
        if len({u, v, z, w}) < 4 or len({k % p, l % p, s % p, t % p}) < 4:
            continue
        m = mobius_through_3(u, v, z, k, l, s, p)
        if m is None:
            continue
        a, b, c, d = m
        # Verify fourth point AND nonzero denominators on all four
        if (a * w + b - t * (c * w + d)) % p == 0 and all((c * val + d) % p != 0 for val in (u, v, z, w)):
            mob_hits[m].update((k, s))
    max_aff = 2 * max((len(s) for s in aff_hits.values()), default=0)
    max_mob = max(max_aff, 2 * max((len(s) for s in mob_hits.values()), default=0))
    return max_aff, max_mob


def ambient_cross_ratio_rows(ks, p):
    """Rows of R_S in symmetric-matrix coordinates z_{rs} (1 <= r <= s <= M-1, indexing u_2..u_M)."""
    M = len(ks)
    idx = {(r, s): pos for pos, (r, s) in enumerate(
        (r, s) for r in range(1, M) for s in range(r, M)
    )}
    ncols = len(idx)
    k1, k2 = ks[0], ks[1]
    rows = []
    for i in range(2, M):
        for j in range(i + 1, M):
            row = [0] * ncols
            A = ((k1 - ks[j]) * (k2 - ks[i])) % p
            C = ((k1 - ks[i]) * (k2 - ks[j])) % p
            row[idx[(i, j)]] = (A - C) % p
            row[idx[(1, i)]] = (-A) % p
            row[idx[(1, j)]] = C % p
            rows.append(row)
    return rows, ncols


def eval_cross_ratio_rank_D1(tab, p, K_list, include_k=False):
    u, v = K_list[:2]
    d = 3 if include_k else 2
    vals = {k: tab[k] + ((k,) if include_k else ()) for k in K_list}
    rows = []
    for i, j in combinations(K_list[2:], 2):
        def bil(r, s):
            du_i = vals[u][r] - vals[i][r]
            dv_j = vals[v][s] - vals[j][s]
            du_j = vals[u][r] - vals[j][r]
            dv_i = vals[v][s] - vals[i][s]
            return ((u - j) * (v - i) * du_i * dv_j - (u - i) * (v - j) * du_j * dv_i) % p
        row = [(bil(r, s) + (bil(s, r) if r != s else 0)) % p
               for r in range(d) for s in range(r, d)]
        rows.append(row)
    return rows


def ord2(mod):
    cur = 2 % mod
    k = 1
    while cur != 1:
        cur = (cur * 2) % mod
        k += 1
    return k


def main():
    t0 = time.time()
    print("=" * 84)
    print("TRACK 2 — SELECTED FINITE EXAMPLES & INEQUALITIES CHECK (ERASER TEST #4)")
    print("=" * 84)

    # 1. Curve-only K_{3,7} witnesses with 42 DISTINCT endpoints
    print("\n--- 1. PROPOSITION 1C: CURVE-ONLY K_{3,7} WITNESSES (42 DISTINCT ENDPOINTS, RANK 18) ---")
    w211 = verify_curve_only_K37_witness(
        211,
        [(30, 82), (128, 132), (165, 27)],
        [(156, 1), (6, 18), (171, 19), (195, 34), (20, 73), (15, 149), (140, 178)],
        [
            [71, 29, 91, 5, 1, 63, 55],
            [97, 27, 25, 41, 19, 21, 45],
            [49, 99, 93, 89, 95, 13, 79],
        ],
        check_injective_outputs=True,
    )
    print(f"  p=211 (n={w211[0]}, G={w211[1]}): 42 distinct endpoints, 42 distinct outputs in [1,198], "
          f"rk={w211[2]}/20, first assigned={w211[3]} != 71 (PASS)")
    w97 = verify_curve_only_K37_witness(
        97,
        [(15, 41), (64, 66), (82, 14)],
        [(59, 1), (62, 2), (26, 15), (1, 16), (37, 24), (19, 36), (4, 38)],
        [
            [29, 3, 5, 21, 37, 36, 15],
            [27, 39, 20, 28, 16, 33, 1],
            [11, 17, 13, 9, 35, 25, 31],
        ],
        check_injective_outputs=False,
    )
    print(f"  p= 97 (n={w97[0]}, G={w97[1]}): 42 distinct endpoints, rk={w97[2]}/20, "
          f"first assigned={w97[3]} != 29 (PASS)")

    # 2. Exact lower-half line maxima (certifying K_{3,7} absence on 4 small instances)
    print("\n--- 2. EXACT LOWER-HALF LINE MAXIMA FOR w = x ON FOUR SMALL PRIME-ORDER CURVES ---")
    for p in (43, 79, 97, 211):
        n, G, tab = build_group(p, 0, 7)
        max_lh = max(
            max(Counter((k - s * x) % p for k, (x, y) in tab.items() if 2 * k < n).values())
            for s in range(1, p)
        )
        assert max_lh == {43: 3, 79: 5, 97: 4, 211: 5}[p]
        print(f"  p={p:3d}, n={n:3d}, G={str(G):<8}: max lower-half points on any non-constant line = {max_lh} < 7 => 0 partition-valid K_{{3,7}}")

    # 3. Rational-wire coordinate exclusions on y^2 = x^3 + 7 mod 43 (n = 31)
    print("\n--- 3. RATIONAL-WIRE COORDINATE EXCLUSIONS ON y^2 = x^3 + 7 MOD 43 (n = 31) ---")
    n43, G43, tab43 = build_group(43, 0, 7)
    assert G43 == (2, 12) and all(x not in (0, 1) and y not in (1, 42) for x, y in tab43.values())
    half_n43 = (n43 * pow(2, -1, 43)) % 43
    hit_1_plus_y = []
    for k, (x, y) in tab43.items():
        w_val = pow((1 + y) % 43, -1, 43)
        m_val = (half_n43 + pow(w_val, -1, 43) - 1) % 43
        assert m_val == (half_n43 + y) % 43
        if m_val == k:
            hit_1_plus_y.append(k)
    assert hit_1_plus_y == [15, 16]
    print(f"  y^2=x^3+7 mod 43 (n={n43}, G={G43}): x not in {{0,1}} and y not in {{1,42}} on all {n43-1} rational pts!")
    print(f"    -> 1/x, 1/(x-1), 1/(1+y) are defined everywhere on E(F_43)\\{{O}}; M(1/(1+y)) = n/2 + y pointwise (hits k={hit_1_plus_y}).")

    # 4. Theorem 2A ambient cross-ratio rank, Proposition 2B 8-point witness, and 6-partition feature-space check
    print("\n--- 4. THEOREM 2A AMBIENT RANK, PROP. 2B 8-POINT WITNESS, & 6-PARTITION FEATURE-SPACE CHECK ---")
    p211, n211, G211, T211 = 211, *build_group(211, 0, 7)
    for M in range(4, 9):
        arows, ncols = ambient_cross_ratio_rows(list(range(1, M + 1)), p211)
        ark = rank_mod_p(arows, p211)
        assert ark == math.comb(M - 2, 2) and ncols - ark == 2 * M - 3
    K8 = [108, 147, 21, 55, 127, 136, 154, 158]
    arows8, ncols8 = ambient_cross_ratio_rows(K8, p211)
    assert rank_mod_p(arows8, p211) == 15 and ncols8 - 15 == 13
    assert (147 - 7 * 190) % p211 == 83
    matched = [k for k, (x, y) in T211.items() if (7 * x + 147) % p211 != 0 and (x + 190 - k * (7 * x + 147)) % p211 == 0]
    assert matched == sorted(K8)
    rk_adv = rank_mod_p(eval_cross_ratio_rank_D1(T211, p211, K8, False), p211)
    rk_ctrl = rank_mod_p(eval_cross_ratio_rank_D1(T211, p211, list(range(1, 9)), False), p211)
    assert rk_adv == 2 and rk_ctrl == 3
    print(f"  Ambient R_S rank C(M-2,2) & nullity 2M-3 checked for M=4..8 and K8 (15/15, ker=13) over F_211 (PASS)")
    print(f"  8-point Mobius witness on (211, 199), M(t)=(t+190)/(7t+147) (det=83): K={sorted(K8)}")
    print(f"    Evaluated D=1 Sym^2 rank = {rk_adv}/3 (drops!) vs. initial-interval control [1..8] rank = {rk_ctrl}/3 (PASS)")

    print("  Evaluated D=1 feature-space check on 6 tested partitions (4 non-anomalous, 2 anomalous):")
    for p, a, b in [(43, 0, 7), (79, 0, 7), (97, 0, 7), (211, 0, 7), (61, 0, 2), (79, 1, 14)]:
        n, _, T = build_group(p, a, b)
        B = next(i for i in range(1, n + 1) if i**20 >= n**11)
        bkts = [[k for k, (x, y) in T.items() if x % B == i] for i in range(B)]
        rks = [rank_mod_p([r for K in bkts if len(K) >= 4 for r in eval_cross_ratio_rank_D1(T, p, K, inc)], p)
               for inc in (False, True)]
        assert rks == [3, 5]
        kind = "ANOM" if n == p else "NON-ANOM"
        print(f"    {kind:<8} ({p:3d},{n:3d}) B={B:2d}: (x,y) rk={rks[0]}/3, (x,y,k) rk={rks[1]}/6")

    # 5. Theorem 3A & Corollary 3B exact complete-pair audit + regressions + 6-point sharpness witness
    print("\n--- 5. THEOREM 3A/3B: COMPLETE-PAIR AUDIT (n < p), REGRESSIONS, & 6-POINT SHARPNESS WITNESS ---")
    # Regression checks for exact_complete_pair_max: pure-even wire -> (0, 0), isolated single pair -> (2, 2)
    assert exact_complete_pair_max(43, n43, tab43, lambda x, y: x) == (0, 0)
    x1_43 = tab43[1][0]
    assert exact_complete_pair_max(43, n43, tab43, lambda x, y, x1=x1_43: y if x == x1 else 0) == (2, 2)
    print("  Enumerator regressions on F_43: w=x -> (0, 0), single opposite pair -> (2, 2) (PASS)")
    wires = [
        ("x+y",     lambda x, y: x + y),
        ("x^2+y",   lambda x, y: x * x + y),
        ("x+x*y",   lambda x, y: x + x * y),
        ("x^2+x*y", lambda x, y: x * x + x * y),
    ]
    expected_pairs = {
        43:  [(2, 4), (2, 4), (2, 4), (2, 4)],
        79:  [(2, 4), (2, 4), (2, 4), (2, 4)],
        97:  [(2, 4), (4, 4), (2, 4), (2, 4)],
        211: [(2, 4), (2, 4), (2, 4), (2, 4)],
    }
    for p in (43, 79, 97, 211):
        n, G, T = build_group(p, 0, 7)
        res = [exact_complete_pair_max(p, n, T, fn) for _, fn in wires]
        assert res == expected_pairs[p]
        print(f"  NON-ANOM ({p:3d},{n:3d}): exact max complete-pair pts (affine, Mobius) = {res}")
    # Genuine 6-point single-bucket equality witness over F_97 (attains 6*D = 6 for D = 1!)
    n97, G97, T97 = build_group(97, 0, 7)
    assert G97 == (1, 28) and (18 - 73 * 67) % 97 == 74
    ks6 = (30, 31, 37, 42, 48, 49)
    assert {n97 - k for k in ks6} == set(ks6)
    ws6 = [(T97[k][0] + 6 * T97[k][1]) % 97 for k in ks6]
    dens6 = [(73 * w + 18) % 97 for w in ws6]
    assert ws6 == [69, 53, 92, 50, 51, 3]
    assert dens6 == [11, 7, 41, 79, 55, 43]
    for k, w, den in zip(ks6, ws6, dens6):
        assert den != 0 and ((w + 67) * pow(den, -1, 97)) % 97 == k
    print(f"  6-POINT SHARPNESS WITNESS: p=97, n=79, G={G97}, w=x+6y (D=1), M(t)=(t+67)/(73t+18) (det=74)")
    print(f"    k={ks6} (pair-closed), w={ws6}, den={dens6} (attains 6*D = 6! PASS)")

    # 6. Section 4 counterexample & exact secp256k1 integer checks
    print("\n--- 6. SECTION 4 COUNTEREXAMPLE (F_127, n=113) & EXACT SECP256K1 INTEGER CUTOFFS ---")
    n127, G127, _ = build_group(127, 1, 54)
    assert n127 == 113 and G127 == (2, 8)
    o_n, o_p = ord2(113), ord2(127)
    assert (o_n, o_p) == (28, 7) and o_n % o_p == 0
    for k0 in range(1, n127):
        cur, wrap_sum = k0, 0
        for _ in range(o_n):
            eps = 1 if 2 * cur >= n127 else 0
            wrap_sum = (2 * wrap_sum + eps) % 127
            cur = 2 * cur - eps * n127
        assert cur == k0 and (n127 * wrap_sum) % 127 == 0
    print(f"  Counterexample E: y^2=x^3+x+54 over F_127: prime n={n127} != 127, G={G127}, "
          f"ord_127(2)={o_p} | {o_n}=ord_113(2) => weighted wrap sum = 0 mod 127 for all 112 starts (PASS)")

    p_secp = 2**256 - 2**32 - 977
    n_secp = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
    assert math.gcd(p_secp - 1, n_secp - 1) == 6 and pow(2, 6, p_secp) == 64 != 1
    assert pow(2, n_secp - 1, p_secp) != 1
    assert n_secp - 1 > 6 * 2**160 * 2**93 == 3 * 2**160 * 2**94
    print("  secp256k1 exact checks: gcd(p-1, n-1) = 6, 2^6 = 64 != 1 mod p, 2^(n-1) != 1 mod p,")
    print("    and n - 1 > 6 * 2^160 * 2^93 = 3 * 2^160 * 2^94 (D > 2^93 Mobius, D > 2^94 affine at B = 2^160).")

    print("\n  Exact secp256k1 KST integer-bisection cutoffs (sufficient-inequality cutoffs, NOT impossibility!):")
    kst_rows = [
        ("K_{3,7} affine w=x (general cap)",           3,  7,  8, True,  150.6830),
        ("K_{3,7} affine w=x (lower-half x-even cap)",  3,  7,  4, True,  151.2830),
        ("K_{4,13} Mobius w=x (general cap)",          4, 13, 10, True,  143.3039),
        ("K_{4,13} Mobius w=x (lower-half x-even)",    4, 13,  5, True,  143.8753),
        ("K_{2,3} x-only odd affine w=y (Prop. 3C)",   2,  3, 12, False, 167.2767),
        ("K_{2,3} x-only odd Mobius w=y (Prop. 3C)",   2,  3, 15, False, 167.0621),
    ]
    for label, r, t, cap, drop_const, expected_log2 in kst_rows:
        def ok(B):
            q = (n_secp - 1) // 2 - ((2 if drop_const else 0) + cap * (r - 1)) * B
            return q >= 0 and q**r >= cap**r * (t - 1) * B ** (2 * r - 1)
        lo, hi = 0, n_secp
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid
        assert ok(lo) and not ok(lo + 1)
        assert round(math.log2(lo), 4) == expected_log2
        print(f"    {label:<44} (mu={cap:2d}, drop2B={str(drop_const):<5}): log2(B_max) = {math.log2(lo):.4f} (PASS)")

    print(f"\nALL CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
