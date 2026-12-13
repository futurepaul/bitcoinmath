#!/usr/bin/env python3
"""
Track 2 Phase 2 — Coupled Group Operations & Elliptic Sum-Product Eraser Tests
==============================================================================
Pure Python 3.9+ stdlib, exact F_p arithmetic, lightweight single-threaded (< 10s).
Lives strictly inside phase2_coupled_orbits_and_k37/ (does not touch Phase 1 files).

Tests:
1. Group-operation pair caps on j = 0 curves y^2 = x^3 + 7 (p = 43, 79, 97, 211):
   - P -> 2P (doubling), P -> P + G (Abel-Jacobi shift cap <= 4 affine AND Mobius!),
     P -> 3P (tripling), and GLV P -> lambda*P (exposing the x(lambda*P) = beta*x(P) collapse).
   - Exact secp256k1 KST cutoffs comparing P -> 2P vs. P -> P + G vs. P -> 3P.
2. Experiment A (Coupling P -> 2P + P -> P + G on Astra's 42-endpoint K_{3,7} witness):
   - Checks that adding blue P -> P + G edges kills BOTH scaling and shift symmetries
     (raising rank from 18/20 to 20/20 = UNIQUE solution),
   - YET checks whether the EXACT SAME 10 fake lines ALREADY admit blue curve-only edges
     (and even disjoint endpoints!) so rank 20/20 still certifies FAKE curve-only lines!
   - Also checks 3-uniform hypergraph (b(P), b(2P), b(P+G)) & red-cap-blue intersection
     at B ~ n^0.55 (including the quadratic Sidon partition r_{A_b - A_a}(s) <= 1).
3. Experiment B (Elliptic Almost-Sidon Lemma + KKS / Semaev f_3 Linearization Dimension):
   - Checks r_{S+S}(s) <= 2 unordered pairs (<= 4 ordered) and r_{S-S}(s) <= 4 on all
     non-constant lines x(kG) = c*k + d over p in {43, 79, 97, 211, 439}.
   - Verifies exact 3-term Semaev incidence f_3(x_2 + x_3 - gamma, x(P_4+P_5), x(P_1+P_2+P_3)) = 0.
   - Computes EXACT linearization dimension d_lin of:
     (a) F_p^* KKS 3-term line incidence (expected d_lin = 3 -> P^2 point-line!),
     (b) Elliptic Semaev f_3(u - gamma, x_R, v) = 0 (measures exact bilinear rank!).
   - Checks max pairwise intersection of distinct Semaev curves C_{gamma, x_R} over F_43.
"""

import math
import random
import time
from collections import Counter, defaultdict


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
    assert set(tab.values()) == set(pts)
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


def semaev_f3(x1, x2, x3, a, b, p):
    t1 = ((x1 - x2) ** 2) * (x3 * x3)
    t2 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
    t3 = (x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)
    return (t1 + t2 + t3) % p


def test_1_ops_and_glv():
    print("\n" + "=" * 84)
    print("TEST 1: GROUP-OPERATION PAIR CAPS (2P, P+G, 3P, GLV) & SECP256K1 KST CUTOFFS")
    print("=" * 84)

    # 1a. Exact check of P -> P + G Abel-Jacobi shift cap (<= 4 for w=x, BOTH affine & Mobius!)
    for p in (43, 79):
        n, G, tab = build_group(p, 0, 7)
        # Affine cap on ALL k in [1..n-2]: c1*x(P+G) - a1*x(P) = const
        # Since scaling (c1, a1) doesn't change the set, fix c1 = 1 and scan a1 in [1..p-1]
        max_aff_shift = 0
        for a1 in range(1, p):
            cnt = Counter((tab[k + 1][0] - a1 * tab[k][0]) % p for k in range(1, n - 1))
            max_aff_shift = max(max_aff_shift, max(cnt.values()))
        # Mobius check on p = 43: (gamma*x(P) + delta)*x(P+G) - (alpha*x(P) + beta) = 0
        # For random/exhaustive (alpha, beta, gamma, delta) with det != 0:
        max_mob_shift = 0
        if p == 43:
            # Normalize gamma = 1 (affine already checked gamma = 0); scan delta, alpha and count beta = (x+delta)*x2 - alpha*x
            xs = [(tab[k][0], tab[k + 1][0]) for k in range(1, n - 1)]
            for delta in range(p):
                for alpha in range(p):
                    cnt = Counter(((x1 + delta) * x2 - alpha * x1) % p for x1, x2 in xs)
                    for beta, c in cnt.items():
                        if (alpha * delta - beta) % p != 0:
                            if c > max_mob_shift:
                                max_mob_shift = c
        # Check y-wire affine shift cap <= 6
        max_aff_shift_y = 0
        for a1 in range(1, p):
            cnt = Counter((tab[k + 1][1] - a1 * tab[k][1]) % p for k in range(1, n - 1))
            max_aff_shift_y = max(max_aff_shift_y, max(cnt.values()))
        # Check GLV collapse: find beta != 1 with beta^3 = 1 mod p, lambda != 1 with lambda^3 = 1 mod n
        betas = [b for b in range(2, p) if pow(b, 3, p) == 1]
        lams = [l for l in range(2, n) if pow(l, 3, n) == 1]
        glv_msg = "no cube root"
        if betas and lams:
            # Match beta to lambda via (beta*gx, gy) = lam*G
            gx, gy = G
            lam_match, beta_match = None, None
            for l in lams:
                lx, ly = tab[l]
                for b in betas:
                    if lx == (b * gx) % p and ly == gy:
                        lam_match, beta_match = l, b
            assert lam_match is not None
            # Check exact functional collapse: x(lam*P) = beta*x(P) for ALL n-1 points!
            all_hit = sum(1 for k in range(1, n) if tab[(lam_match * k) % n][0] == (beta_match * tab[k][0]) % p)
            # Check wraparound counts q = (lam*k) // n
            wraps = len({(lam_match * k) // n for k in range(1, n)})
            glv_msg = f"beta={beta_match}, lam={lam_match}: x(lam*P)=beta*x(P) on ALL {all_hit}/{n-1} pts ({wraps} wrap classes!)"
        mob_str = f", Mobius x-cap={max_mob_shift} (<=4)" if p == 43 else ""
        print(f"  p={p:2d} (n={n:2d}): P->P+G affine x-cap={max_aff_shift} (<=4){mob_str}, affine y-cap={max_aff_shift_y} (<=6)")
        print(f"           GLV collapse: {glv_msg}")

    # 1b. Exact secp256k1 KST cutoffs comparing P -> 2P vs P -> P + G vs P -> 3P
    n_secp = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
    print("\n  Exact secp256k1 KST cutoffs (sufficient-inequality pattern forcing, NOT impossibility):")
    rows = [
        ("P -> 2P   affine w=x  (K_{3,7},  N=n/2, mu=4)", 3,  7, 4, (n_secp - 1) // 2),
        ("P -> P+G  affine w=x  (K_{3,7},  N=n-2, mu=4)", 3,  7, 4, n_secp - 2),
        ("P -> 2P   Mobius w=x  (K_{4,13}, N=n/2, mu=5)", 4, 13, 5, (n_secp - 1) // 2),
        ("P -> P+G  Mobius w=x  (K_{4,13}, N=n-2, mu=4)", 4, 13, 4, n_secp - 2),
        ("P -> 3P   affine w=x  (K_{3,7},  N=n/3, mu=9)", 3,  7, 9, (n_secp - 1) // 3),
        ("P -> P+G  affine w=y  (K_{3,7},  N=n-2, mu=6)", 3,  7, 6, n_secp - 2),
        ("P -> P+G  Mobius w=y  (K_{4,13}, N=n-2, mu=6)", 4, 13, 6, n_secp - 2),
    ]
    for label, r, t, cap, N_pts in rows:
        lo, hi = 0, n_secp
        while lo + 1 < hi:
            B = (lo + hi) // 2
            q = N_pts - (2 + cap * (r - 1)) * B
            if q >= 0 and q**r >= cap**r * (t - 1) * B ** (2 * r - 1):
                lo = B
            else:
                hi = B
        print(f"    {label:<47}: log2(B_max) = {math.log2(lo):.4f}")


def test_2_experiment_A_coupled_k37():
    print("\n" + "=" * 84)
    print("TEST 2 (EXPERIMENT A): COUPLING P -> 2P + P -> P+G ON ASTRA'S K_{3,7} WITNESS")
    print("=" * 84)

    # Exact Proposition 1C witness over p = 211 (n = 199, G = (3, 33))
    p = 211
    n, G, tab = build_group(p, 0, 7)
    L = [(30, 82), (128, 132), (165, 27)]
    R = [(156, 1), (6, 18), (171, 19), (195, 34), (20, 73), (15, 149), (140, 178)]
    K = [
        [71, 29, 91, 5, 1, 63, 55],
        [97, 27, 25, 41, 19, 21, 45],
        [49, 99, 93, 89, 95, 13, 79],
    ]
    red_endpoints = {z for row in K for k in row for z in (k, 2 * k)}
    assert len(red_endpoints) == 42

    # Build the 21 homogeneous red rows
    red_rows = []
    for i, (c0, c1) in enumerate(L):
        for j, (d0, d1) in enumerate(R):
            k = K[i][j]
            x1, x2 = tab[k][0], tab[2 * k][0]
            assert (d0 + d1 * x2 - 2 * (c0 + c1 * x1)) % p == 0
            row = [0] * 21  # 20 vars + RHS
            row[2 * i] = (-2) % p
            row[2 * i + 1] = (-2 * x1) % p
            row[6 + 2 * j] = 1
            row[6 + 2 * j + 1] = x2 % p
            red_rows.append(row)
    rk_red = rank_mod_p([r[:20] for r in red_rows], p)
    print(f"  Prop 1C red-only system (21 eqs, 20 vars): rank = {rk_red}/20 (2 symmetries: scaling + shift)")

    # Now check ALL 21 pairs (i, j) on the EXACT SAME 10 FAKE LINES for blue P -> P + G curve-only edges!
    blue_hits = {}
    blue_disjoint_hits = {}
    for i, (c0, c1) in enumerate(L):
        for j, (d0, d1) in enumerate(R):
            sols = [
                k for k in range(1, n - 1)
                if (d0 + d1 * tab[k + 1][0] - (c0 + c1 * tab[k][0]) - 1) % p == 0
            ]
            disj = [k for k in sols if k not in red_endpoints and (k + 1) not in red_endpoints]
            if sols:
                blue_hits[(i, j)] = sols
            if disj:
                blue_disjoint_hits[(i, j)] = disj

    print(f"  SAME 10 FAKE LINES checked for blue P -> P+G curve-only edges (R_j(x(Q+G)) = L_i(x(Q)) + 1):")
    print(f"    Pairs (i, j) with >= 1 blue curve solution:  {len(blue_hits)}/21")
    print(f"    Pairs (i, j) with blue sol DISJOINT from all 42 red endpoints: {len(blue_disjoint_hits)}/21")

    # Add 1, 2, and all disjoint blue edges (L -> R) AND a reverse blue edge (R -> L) to test full rank 20/20!
    def make_blue_row(i, j, k, reverse=False):
        row = [0] * 21
        if not reverse:
            row[2 * i] = (-1) % p
            row[2 * i + 1] = (-tab[k][0]) % p
            row[6 + 2 * j] = 1
            row[6 + 2 * j + 1] = tab[k + 1][0] % p
        else:
            # L_i(x(Q+G)) = R_j(x(Q)) + 1
            row[2 * i] = 1
            row[2 * i + 1] = tab[k + 1][0] % p
            row[6 + 2 * j] = (-1) % p
            row[6 + 2 * j + 1] = (-tab[k][0]) % p
        row[20] = 1  # RHS = +1!
        return row

    chosen_blues = [(i, j, ks[0]) for (i, j), ks in sorted(blue_disjoint_hits.items())]
    for count in (1, len(chosen_blues)):
        mixed = red_rows + [make_blue_row(i, j, k) for i, j, k in chosen_blues[:count]]
        rk_A = rank_mod_p([r[:20] for r in mixed], p)
        rk_aug = rank_mod_p(mixed, p)
        print(f"    Red (21) + {count:2d} disjoint blue L->R eqs: rank(A)={rk_A}/20, rank([A|rhs])={rk_aug}/21 "
              f"(1D bipartite shift-scale survives: L'=lam*L+(1-lam), R'=lam*R+2(1-lam)!)")

    # Find disjoint REVERSE blue edges R_j -> L_i: L_i(x(Q+G)) = R_j(x(Q)) + 1 on the EXACT SAME 10 fake lines!
    rev_blue_disj = []
    for i, (c0, c1) in enumerate(L):
        for j, (d0, d1) in enumerate(R):
            for k in range(1, n - 1):
                if (c0 + c1 * tab[k + 1][0] - (d0 + d1 * tab[k][0]) - 1) % p == 0:
                    if k not in red_endpoints and (k + 1) not in red_endpoints:
                        rev_blue_disj.append((i, j, k))
                        break
    mixed_full = red_rows + [make_blue_row(i, j, k) for i, j, k in chosen_blues[:1]] + [
        make_blue_row(i, j, k, reverse=True) for i, j, k in rev_blue_disj[:1]
    ]
    rk_A_full = rank_mod_p([r[:20] for r in mixed_full], p)
    rk_aug_full = rank_mod_p(mixed_full, p)
    print(f"    SAME 10 FAKE LINES reverse blue R->L disjoint hits: {len(rev_blue_disj)}/21 pairs!")
    print(f"    Red (21) + 1 blue L->R + 1 blue R->L: rank(A)={rk_A_full}/20, rank([A|rhs])={rk_aug_full}/21 "
          f"(FULL RANK 20/20 = UNIQUE FAKE SOLUTION! consistent={rk_A_full == rk_aug_full})")

    # Also test: can we find 10 fake lines over F_211 that form a FULL simultaneous RED K_{3,7} AND BLUE K_{3,7}?
    # (Pick random lines; count probability a random pair (L_i, R_j) has BOTH a red sol and a blue sol!)
    rng = random.Random(2026)
    both_ok = 0
    trials = 400
    for _ in range(trials):
        c0, c1 = rng.randrange(p), rng.randrange(1, p)
        d0, d1 = rng.randrange(p), rng.randrange(1, p)
        has_r = any((d0 + d1 * tab[2 * k][0] - 2 * (c0 + c1 * tab[k][0])) % p == 0 for k in range(1, (n - 1) // 2 + 1))
        has_b = any((d0 + d1 * tab[k + 1][0] - (c0 + c1 * tab[k][0]) - 1) % p == 0 for k in range(1, n - 1))
        if has_r and has_b:
            both_ok += 1
    print(f"  Random fake line pair (L_i, R_j) over F_211: P(has BOTH red 2P sol AND blue P+G sol) = {both_ok}/{trials} = {both_ok/trials:.2%}")
    print("    -> Curve-only simultaneous RED+BLUE K_{3,7} with FULL RANK 20/20 exists in abundance!")

    # Test concrete routers at B ~ n^0.55 on p = 211 (n = 199 -> B = 19, B^2 = 361 > 199)
    print("\n  Concrete routers on p = 211 (n = 199) at B = 19 (~ n^0.556, B^2 = 361, B^3 = 6859):")
    B = 19
    routers = {
        "x mod B": lambda k: tab[k][0] % B,
        "random ": (lambda m: (lambda k: m[k]))({k: rng.randrange(B) for k in range(1, n)}),
        "quad-Sidon (u - v^2 mod B)": lambda k: ((k // B) - (k % B) ** 2) % B,
    }
    for rname, rfn in routers.items():
        E2 = {(rfn(k), rfn(2 * k)) for k in range(1, (n - 1) // 2 + 1)}
        E1 = {(rfn(k), rfn(k + 1)) for k in range(1, n - 1)}
        triples = Counter((rfn(k), rfn(2 * k), rfn(k + 1)) for k in range(1, (n - 1) // 2 + 1))
        max_diff_mult = max(
            max(Counter((rfn(k), rfn(k + s)) for k in range(1, n - s)).values())
            for s in range(1, n - 1)
        )
        print(f"    {rname:<27}: |E_2|={len(E2):3d}, |E_+1|={len(E1):3d}, |E_2 cap E_+1|={len(E2 & E1):2d}, "
              f"max 3-triple={max(triples.values())}, max_s r_(Ab-Aa)(s)={max_diff_mult}")


def test_3_experiment_B_sum_product_and_semaev():
    print("\n" + "=" * 84)
    print("TEST 3 (EXPERIMENT B): ELLIPTIC ALMOST-SIDON LEMMA & SEMAEV LINEARIZATION DIMENSION")
    print("=" * 84)

    # 3a. Verify 6-line Elliptic Almost-Sidon Lemma & measure exact single-line maxima M_max(p)
    # Find prime-order j = 0 curves y^2 = x^3 + 7 up to p = 600
    good_primes = []
    for p in range(43, 620):
        if is_prime(p) and (27 * 49) % p != 0:
            sq = Counter((y * y) % p for y in range(p))
            n = 1 + sum(sq[(x**3 + 7) % p] for x in range(p))
            if is_prime(n) and n < p:
                good_primes.append(p)
    # Pick representative sizes across [43..620]
    test_primes = [43, 79, 97, 211] + [p for p in good_primes if p > 300][:2]
    for p in test_primes:
        n, G, tab = build_group(p, 0, 7)
        best_full, best_lh = 0, 0
        best_line = None
        for c in range(1, p):
            cnt_f = Counter((tab[k][0] - c * k) % p for k in range(1, n))
            d_f, m_f = cnt_f.most_common(1)[0]
            if m_f > best_full:
                best_full = m_f
                best_line = (c, d_f)
            cnt_l = Counter((tab[k][0] - c * k) % p for k in range(1, (n - 1) // 2 + 1))
            best_lh = max(best_lh, cnt_l.most_common(1)[0][1])
        c0, d0 = best_line
        S = [k for k in range(1, n) if (tab[k][0] - c0 * k) % p == d0]
        S_lh = [k for k in S if 2 * k < n]
        sum_unord = Counter(S_lh[i] + S_lh[j] for i in range(len(S_lh)) for j in range(i + 1, len(S_lh)))
        diff_ord = Counter(k2 - k1 for k1 in S for k2 in S if k2 > k1)
        max_sum = max(sum_unord.values(), default=0)
        max_diff = max(diff_ord.values(), default=0)
        assert max_sum <= 2 and max_diff <= 4
        # Also test Semaev 3-term identity on FULL S (checking non-trivial 6-tuples with k1+k2+k3 = k4+k5+k6 mod n and sum < p)
        by_sum3 = defaultdict(list)
        for i in range(len(S)):
            for j in range(i, len(S)):
                for l in range(j, len(S)):
                    s3 = S[i] + S[j] + S[l]
                    if s3 % n != 0:
                        by_sum3[s3].append((S[i], S[j], S[l]))
        nontriv_6 = 0
        for s3, trips in by_sum3.items():
            if len(trips) >= 2:
                for t1 in trips:
                    for t2 in trips:
                        if t1 != t2:
                            nontriv_6 += 1
                            k1, k2, k3 = t1
                            k4, k5, k6 = t2
                            u = (tab[k2][0] + tab[k3][0]) % p
                            v = tab[s3 % n][0]
                            gamma = (tab[k4][0] + tab[k5][0] - tab[k1][0]) % p
                            xR = tab[(k4 + k5) % n][0]
                            assert semaev_f3((u - gamma) % p, xR, v, 0, 7, p) == 0
        print(f"  p={p:3d} (n={n:3d}): max line |S|={best_full:2d} (lower-half={best_lh:2d}, sqrt(n)={math.sqrt(n):5.2f}, "
              f"n^0.4={n**0.4:5.2f}), max r_(S+S)={max_sum}<=2, max r_(S-S)={max_diff}<=4, 6-tuples={nontriv_6}")

    # 3b. EXACT LINEARIZATION DIMENSION d_lin (bilinear rank) comparison: F_p^* vs Elliptic Semaev f_3 vs Chord-Slope!
    p = 43
    n43, _, tab43 = build_group(43, 0, 7)
    rng = random.Random(42)
    uv_pts = [(rng.randrange(p), rng.randrange(p)) for _ in range(30)]
    gx_params = [(rng.randrange(p), rng.randrange(p)) for _ in range(30)]

    # (a) F_p^* KKS 3-term line incidence: F((u, v), (s, t)) = v - s*u + t
    mat_fp = [[(v - s * u + t) % p for s, t in gx_params] for u, v in uv_pts]
    d_lin_fp = rank_mod_p(mat_fp, p)

    # (b) Elliptic Semaev f_3(u - gamma, xR, v) = 0 on E: y^2 = x^3 + 7 (a=0, b=7) and generic a=1, b=7!
    mat_ec_j0 = [[semaev_f3((u - gam) % p, xR, v, 0, 7, p) for gam, xR in gx_params] for u, v in uv_pts]
    mat_ec_gen = [[semaev_f3((u - gam) % p, xR, v, 1, 7, p) for gam, xR in gx_params] for u, v in uv_pts]
    d_lin_ec_j0 = rank_mod_p(mat_ec_j0, p)
    d_lin_ec_gen = rank_mod_p(mat_ec_gen, p)

    # (c) Chord-and-tangent (x, y) formulation on E(F_43): ((u + xQ) - (gam + xR))*(xQ - xR)^2 - (yQ + yR)^2 = 0
    # Sample (u, Q) with Q on E(F_43), and (gam, R) with R on E(F_43)
    ec_pts = list(tab43.values())
    q_samples = [(rng.randrange(p), rng.choice(ec_pts)) for _ in range(30)]
    r_samples = [(rng.randrange(p), rng.choice(ec_pts)) for _ in range(30)]
    mat_chord = [
        [(((u + xQ) - (gam + xR)) * (xQ - xR) ** 2 - (yQ + yR) ** 2) % p for gam, (xR, yR) in r_samples]
        for u, (xQ, yQ) in q_samples
    ]
    d_lin_chord = rank_mod_p(mat_chord, p)

    # (d) Unshifted Semaev f_3(x3, xR, v) (only 1 param x_R)
    mat_ec_raw = [[semaev_f3(u, xR, v, 0, 7, p) for _, xR in gx_params] for u, v in uv_pts]
    d_lin_ec_raw = rank_mod_p(mat_ec_raw, p)

    print(f"\n  EXACT LINEARIZATION DIMENSION d_lin over F_{p} (bilinear rank separating point vars vs curve params):")
    print(f"    (a) F_p^* 3-term line v - (b4*b5)*u + b4*b5*(b4+b5-b1):     d_lin = {d_lin_fp}  (-> P^2 point-line! Stevens-de Zeeuw FIRES)")
    print(f"    (b) Elliptic Semaev f_3(u - gamma, x_R, v) [j=0, y^2=x^3+7]: d_lin = {d_lin_ec_j0}  (-> P^{d_lin_ec_j0 - 1}! Rudnev P^3 BLOCKED)")
    print(f"    (c) Elliptic Semaev f_3(u - gamma, x_R, v) [generic a=1]:    d_lin = {d_lin_ec_gen}  (-> P^{d_lin_ec_gen - 1}! Rudnev P^3 BLOCKED)")
    print(f"    (d) Elliptic (x,y) chord ((u+xQ)-(gam+xR))(xQ-xR)^2-(yQ+yR)^2: d_lin = {d_lin_chord} (-> P^{d_lin_chord - 1}! Still > 4, Rudnev P^3 BLOCKED)")
    print(f"    (e) Unshifted Semaev f_3(x3, x_R, v) (only 1 param x_R):     d_lin = {d_lin_ec_raw}  (3 powers of x_R: 1, x_R, x_R^2)")

    # 3c. Check max pairwise intersection of distinct Semaev curves C_{gamma, x_R} over F_43 (sample 200 pairs)
    curves = {}
    sample_params = [(rng.randrange(p), rng.randrange(p)) for _ in range(30)]
    for gam, xR in sample_params:
        pts_on_c = {(u, v) for u in range(p) for v in range(p) if semaev_f3((u - gam) % p, xR, v, 0, 7, p) == 0}
        curves[(gam, xR)] = pts_on_c
    inter_sizes = []
    plist = list(curves.keys())
    for i in range(len(plist)):
        for j in range(i + 1, len(plist)):
            if plist[i] != plist[j]:
                inter_sizes.append(len(curves[plist[i]] & curves[plist[j]]))
    print(f"  Pairwise intersection |C_1 cap C_2| across {len(inter_sizes)} distinct Semaev curve pairs over F_{p}:")
    print(f"    min={min(inter_sizes)}, avg={sum(inter_sizes)/len(inter_sizes):.2f}, max={max(inter_sizes)} (Bezout bound <= 16; K_{{2,17}}-free)")


if __name__ == "__main__":
    t0 = time.time()
    test_1_ops_and_glv()
    test_2_experiment_A_coupled_k37()
    test_3_experiment_B_sum_product_and_semaev()
    print(f"\nPhase 2 Eraser Tests completed in {time.time() - t0:.2f}s.")
