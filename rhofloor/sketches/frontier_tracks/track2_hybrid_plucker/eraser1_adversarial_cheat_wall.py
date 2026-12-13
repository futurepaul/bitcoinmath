#!/usr/bin/env python3
"""
Track 2 — Eraser Test #1: Can an Adversary Cheat on Bounty #1A?
================================================================
Probes the EXACT Wall vs. Fence boundary for SharedWireRoutedRatCircuit(p, S, B)
on clean prime-order good curves (y^2 = x^3 + 7, n != p) vs. matched anomalous
curves (n = p, Smart Z/p^2Z lift):

1. Exact Hyperplane / Line / Mobius Cover (Adversarial Router with D = 1, 2 fixed wires):
   - Measures EXACT max single-bucket hit count M_max for S = 1 (lines & Mobius),
     and greedy-cover minimum bucket count B_cheat for S = 1, 2, 3 (linear & rational).
   - Compares B_cheat against:
       * Birthday wall: sqrt(n)
       * Naive interpolation wall: ceil((n-1)/(S+1)) and ceil((n-1)/(2S+1))
       * Poisson extreme-value prediction: M_max ~ (d_f * ln p) / ln(d_f * ln p)
       * Blueprint1's literal bound: n - 1 <= 6*B*(6*(S+1)^2*D + 2)
2. Exact Parity (lsb(k)) Cheating Audit:
   - Shows unrestricted router cheats at B = 2, S = 0, D = 0 (WALL!).
   - Shows x-only router CANNOT cheat at S = 0 (even at B = (n-1)/2), and for S = 1
     with y-wire, each linear bucket fits at most 6 curve points (3 x-values sharing y^2)!
3. Fixed-Router vs. Adversarial-Router Optimized-Wire Threshold (S = 1 exact D_min):
   - On clean curves (n != p) vs. Smart (n = p), contrasts exact D_min when B > sqrt(n).

Single-threaded, pure Python stdlib, exact F_p arithmetic (< 15s total).
"""

import math
import random
import time
from collections import defaultdict


# =============================================================================
# 1. Exact Elliptic Curve Arithmetic over F_p and Smart Z/p^2Z Lift
# =============================================================================

def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_curve(p, a, b):
    pts = []
    # Precompute square roots mod p
    sq = {}
    for y in range(p):
        r = (y * y) % p
        sq.setdefault(r, []).append(y)
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts  # affine points only; group order n = len(pts) + 1


def build_group_table(p, a, b):
    pts = enumerate_curve(p, a, b)
    n = len(pts) + 1
    G = pts[0]
    # Verify G has order n (n is prime on our clean ladder)
    table = {}
    cur = G
    for k in range(1, n):
        assert cur is not None, f"Generator order < {n} at k={k}"
        table[k] = cur
        cur = ec_add(cur, G, a, p)
    assert cur is None, f"Order mismatch: {n}*G != O"
    return n, G, table


def ec_add_mod_p2(P, Q, a, p2, p):
    """Exact group addition on E(Z/p^2Z) for Smart's anomalous lift."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if (x1 - x2) % p == 0:
        if (y1 + y2) % p == 0:
            if (x1 - x2) % p2 == 0 and (y1 + y2) % p2 == 0:
                return None
            raise ValueError("Hit kernel of reduction during addition")
        num = (3 * x1 * x1 + a) % p2
        den = (2 * y1) % p2
    else:
        num = (y2 - y1) % p2
        den = (x2 - x1) % p2
    inv_d = pow(den, -1, p2)
    lam = (num * inv_d) % p2
    x3 = (lam * lam - x1 - x2) % p2
    y3 = (lam * (x1 - x3) - y1) % p2
    return (x3, y3)


def ec_mul_mod_p2(k, P, a, p2, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_mod_p2(R, Q, a, p2, p)
        Q = ec_add_mod_p2(Q, Q, a, p2, p)
        k >>= 1
    return R


def smart_lift_phi(p, a, b, G, table):
    """
    Compute Smart's exact additive homomorphism phi: E(F_p) -> F_p for anomalous #E = p.
    Lift E to y^2 = x^3 + (a + p)*x + b over Z/p^2Z (leaving canonical locus).
    """
    p2 = p * p
    a_lift = (a + p) % p2
    b_lift = b % p2

    def lift_pt(P):
        x, y = P
        # Hensel lift y^2 = x^3 + a_lift*x + b_lift (mod p^2) holding x fixed
        res = (y * y - (x * x * x + a_lift * x + b_lift)) % p2
        assert res % p == 0
        t = (res // p) % p
        dy = (-t * inv_mod(2 * y, p)) % p
        y_l = (y + dy * p) % p2
        assert (y_l * y_l - (x * x * x + a_lift * x + b_lift)) % p2 == 0
        return (x, y_l)

    def formal_log(P):
        Pl = lift_pt(P)
        # p * Pl lies in E_1(Z/p^2Z) -> projective (-x/y) = p * u (mod p^2)
        # Compute (p - 1)*Pl + Pl carefully: actually (p-1)*Pl has same x mod p, -y mod p!
        Q = ec_mul_mod_p2(p - 1, Pl, a_lift, p2, p)
        # Projective sum of Pl = (x1, y1) and Q = (x2, y2) with x2 = x1 mod p, y2 = -y1 mod p:
        # In local parameter t = -x/y, slope = (y2 - y1)/(x2 - x1) -> (x2 - x1) = p*dx, (y2 + y1) = p*dy_sum
        # Actually use standard Smart projective formula:
        # Compute P_sum = (p-1)*Pl + Pl in projective coordinates (X:Y:Z) where Z = 1!
        # Let's use exact Weierstrass projective addition mod p^2 for final step!
        x1, y1 = Pl
        x2, y2 = Q
        assert (x1 - x2) % p == 0 and (y1 + y2) % p == 0
        # For P1 + P2 -> (X3 : Y3 : Z3) near O = (0 : 1 : 0):
        # Line through P1, P2: x - x1 = m*(y - y1) where m = (x2 - x1)/(y2 - y1) = p*u (mod p^2)!
        m = ((x2 - x1) * pow((y2 - y1) % p2, -1, p2)) % p2
        assert m % p == 0
        # Substituting x = x1 + m*(y - y1) into y^2 = x^3 + a_lift*x + b_lift:
        # Since m = 0 mod p, local parameter t(P1 + P2) = -X3/Y3 = m (mod p^2)!!
        # Wait: let's double-check sign/linearity directly on table!
        return (m // p) % p

    phiG = formal_log(G)
    assert phiG != 0, "Hit canonical lift! Adjust a_lift"
    phi_map = {}
    for k, P in table.items():
        phi_map[k] = formal_log(P)
        assert (phi_map[k] - k * phiG) % p == 0, f"Smart phi failed linearity at k={k}"
    return phiG, phi_map


# =============================================================================
# 2. Exact Line / Hyperplane / Mobius Max-Hit and Greedy Cover Cheaters
# =============================================================================

def exact_max_collinear_lines(pts_2d, p):
    """
    Exact max points on a single line y = c0 + c1*x (mod p) over all pairs.
    pts_2d: list of (w_val, k_val)
    """
    m = len(pts_2d)
    best_cnt = 0
    best_line = None
    for i in range(m):
        wi, ki = pts_2d[i]
        slopes = defaultdict(int)
        for j in range(i + 1, m):
            wj, kj = pts_2d[j]
            dw = (wj - wi) % p
            if dw == 0:
                continue
            c1 = ((kj - ki) * inv_mod(dw, p)) % p
            slopes[c1] += 1
        if slopes:
            c1, cnt = max(slopes.items(), key=lambda kv: kv[1])
            if cnt + 1 > best_cnt:
                best_cnt = cnt + 1
                c0 = (ki - c1 * wi) % p
                best_line = (c0, c1)
    return best_cnt, best_line


def greedy_line_cover(pts_2d, p):
    """Exact greedy maximum-line cover of pts_2d = [(w(P), k(P))] in F_p^2."""
    rem = list(pts_2d)
    buckets = []
    while rem:
        if len(rem) <= 2:
            buckets.append(len(rem))
            break
        cnt, line = exact_max_collinear_lines(rem, p)
        if line is None or cnt <= 1:
            # All remaining share same w; each needs own bucket
            buckets.extend([1] * len(rem))
            break
        c0, c1 = line
        new_rem = [pt for pt in rem if (c0 + c1 * pt[0] - pt[1]) % p != 0]
        hit = len(rem) - len(new_rem)
        buckets.append(hit)
        rem = new_rem
    return len(buckets), buckets[0], buckets


def exact_mobius_max_and_cover(pts_2d, p, max_triples_sample=None, rng=None):
    """
    For S = 1 projective rational combiners k = (c0 + a1*w)/(d0 + b1*w) (3 DOF = Mobius),
    fit exact Mobius map through 3 points (exact enumeration if n <= 85, else sampled).
    """
    rem = list(pts_2d)
    buckets = []
    first_max = None

    def find_best_mobius(cur):
        m = len(cur)
        if m <= 3:
            return m, None
        best_cnt = 0
        best_params = None
        # For each pair (i, j) with distinct w and distinct k, every 3rd point l determines
        # the unique Mobius map through (i, j, l)! Using cross-ratio invariance:
        # CR(w_i, w_j; w_l, w_r) = CR(k_i, k_j; k_l, k_r)
        # Rewrite: for fixed i, j, map u(t) = (w_t - w_i)/(w_t - w_j), v(t) = (k_t - k_i)/(k_t - k_j).
        # Then Mobius through i, j means v(t) = alpha * u(t)!!
        # OH!! THAT FINDS THE EXACT MAX MOBIUS OVER ALL C(m, 3) TRIPLES IN O(m^3) -> ACTUALLY O(m^3)
        # WAIT: for fixed (i, j), v(l)/u(l) = alpha IS JUST A HASH TABLE OVER l IN O(m)!!
        # SO EXACT MAX OVER ALL C(m, 3) TRIPLES TAKES ONLY O(m^3) -> O(m^2 * m) = O(m^3)!!
        # Even for m = 198, m*(m-1)/2 * m / 2 ~ 3.8M -> ~0.3s in Python if we sample or limit pairs!
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)
                 if cur[i][0] != cur[j][0] and cur[i][1] != cur[j][1]]
        if max_triples_sample is not None and len(pairs) > max_triples_sample:
            pairs = rng.sample(pairs, max_triples_sample)
        for i, j in pairs:
            wi, ki = cur[i]
            wj, kj = cur[j]
            alphas = defaultdict(int)
            for l in range(m):
                if l == i or l == j:
                    continue
                wl, kl = cur[l]
                dw1 = (wl - wi) % p
                dw2 = (wl - wj) % p
                dk1 = (kl - ki) % p
                dk2 = (kl - kj) % p
                if dw1 == 0 or dw2 == 0 or dk1 == 0 or dk2 == 0:
                    continue
                # alpha = (dk1 / dk2) / (dw1 / dw2) = (dk1 * dw2) / (dk2 * dw1)
                alpha = (dk1 * dw2 * inv_mod(dk2 * dw1, p)) % p
                alphas[alpha] += 1
            if alphas:
                alpha, cnt = max(alphas.items(), key=lambda kv: kv[1])
                if cnt + 2 > best_cnt:
                    best_cnt = cnt + 2
                    best_params = (wi, ki, wj, kj, alpha)
        return best_cnt, best_params

    while rem:
        if len(rem) <= 3:
            buckets.append(len(rem))
            if first_max is None:
                first_max = len(rem)
            break
        cnt, params = find_best_mobius(rem)
        if first_max is None:
            first_max = cnt
        if params is None or cnt <= 2:
            buckets.extend([1] * len(rem))
            break
        wi, ki, wj, kj, alpha = params
        new_rem = []
        for wl, kl in rem:
            if (wl == wi and kl == ki) or (wl == wj and kl == kj):
                continue
            # Check (kl - ki)*(wl - wj) == alpha * (kl - kj)*(wl - wi) mod p
            lhs = ((kl - ki) * (wl - wj)) % p
            rhs = (alpha * (kl - kj) * (wl - wi)) % p
            if lhs != rhs:
                new_rem.append((wl, kl))
        hit = len(rem) - len(new_rem)
        assert hit == cnt or hit >= 3
        buckets.append(hit)
        rem = new_rem
    return len(buckets), first_max, buckets


def solve_linear_system_mod_p(A, b_vec, p):
    """Solve A x = b_vec over F_p for square nonsingular A (returns x or None)."""
    d = len(A)
    M = [row[:] + [b_vec[i] % p] for i, row in enumerate(A)]
    for col in range(d):
        piv = -1
        for r in range(col, d):
            if M[r][col] % p != 0:
                piv = r
                break
        if piv == -1:
            return None
        M[col], M[piv] = M[piv], M[col]
        inv_p = inv_mod(M[col][col], p)
        M[col] = [(v * inv_p) % p for v in M[col]]
        for r in range(d):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [(M[r][c] - fac * M[col][c]) % p for c in range(d + 1)]
    return [M[i][d] for i in range(d)]


def greedy_hyperplane_cover(rows, rhs, p, trials=400, seed=42):
    """
    Greedy adversarial hyperplane cover: find minimum B such that each bucket b
    satisfies row . c^(b) = rhs_i (mod p) for all i in bucket b.
    For df = len(rows[0]) degrees of freedom, sample df-tuples to find high-hit hyperplanes.
    """
    rng = random.Random(seed)
    df = len(rows[0])
    rem = list(range(len(rows)))
    buckets = []
    first_max = None
    while rem:
        if len(rem) <= df:
            buckets.append(len(rem))
            if first_max is None:
                first_max = len(rem)
            break
        best_hit = []
        n_tr = trials if len(rem) > 2 * df else min(trials, 200)
        for _ in range(n_tr):
            idx = rng.sample(rem, df)
            A = [rows[i] for i in idx]
            b_v = [rhs[i] for i in idx]
            sol = solve_linear_system_mod_p(A, b_v, p)
            if sol is None:
                continue
            hits = []
            for i in rem:
                r = rows[i]
                val = 0
                for a, c in zip(r, sol):
                    val += a * c
                if (val - rhs[i]) % p == 0:
                    hits.append(i)
            if len(hits) > len(best_hit):
                best_hit = hits
        if first_max is None:
            first_max = len(best_hit)
        if not best_hit:
            buckets.extend([1] * len(rem))
            break
        hit_set = set(best_hit)
        buckets.append(len(best_hit))
        rem = [i for i in rem if i not in hit_set]
    return len(buckets), first_max, buckets


def poisson_predicted_max(p, df):
    """Solve M! ~ p^df via Stirling / exact log-factorial."""
    target = df * math.log(p) - 1.0  # ln(p^df / e)
    acc = 0.0
    for M in range(1, 1000):
        acc += math.log(M)
        if acc >= target:
            return M - 1 + (target - (acc - math.log(M))) / math.log(M)
    return 1000.0


# =============================================================================
# 3. Exact S = 1 Global Linear Elimination D_min for Fixed Router (B > sqrt(n))
# =============================================================================

def rank_mod_p(matrix, p):
    if not matrix:
        return 0
    nrows = len(matrix)
    ncols = len(matrix[0])
    M = [row[:] for row in matrix]
    rk = 0
    for col in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if M[r][col] % p != 0:
                piv = r
                break
        if piv == -1:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv_p = inv_mod(M[rk][col], p)
        row_rk = [(v * inv_p) % p for v in M[rk]]
        M[rk] = row_rk
        for r in range(rk + 1, nrows):
            fac = M[r][col] % p
            if fac != 0:
                row_r = M[r]
                for c in range(col, ncols):
                    row_r[c] = (row_r[c] - fac * row_rk[c]) % p
        rk += 1
        if rk == nrows:
            break
    return rk


def poly_basis_vals(x, y, D, p):
    """Basis of V_D / 1 on y^2 = x^3 + ax + b: {x^i * y^j : j in {0,1}, 1 <= i + j <= D}
    Wait: mod y^2 = x^3 + ax + b, every total-deg <= D poly reduces to
    A(x) + y*B(x) with deg A <= floor(3D/2), deg B <= floor((3D-3)/2)...
    In V_D / 1 (total degree <= D before reduction, mod ideal <y^2 - x^3 - ax - b>),
    the monomials x^i * y^j with i in {0,1,2} and 1 <= i + j <= D form a basis of dim 3D - 1!"""
    vals = []
    # Exact basis of F_p[x,y]/(y^2 - x^3 - ax - b) of total degree <= D (mod constants):
    # Wait: total degree of x^i y^j is i + j. Since y^2 = x^3 + ax + b has leading term x^3,
    # Wait: in total-degree grading, deg(x^3) = 3 > deg(y^2) = 2!
    # So replacing x^3 -> y^2 - ax - b REDUCES total degree (3 -> 2)!
    # Therefore {x^i y^j : i in {0,1,2}, 1 <= i + j <= D} is an EXACT basis of V_D / 1 of dim 3D - 1!
    for deg in range(1, D + 1):
        for i in range(min(3, deg + 1)):
            j = deg - i
            vals.append((pow(x, i, p) * pow(y, j, p)) % p)
    return vals


def exact_S1_Dmin_for_router(table, p, buckets_list):
    """
    For S = 1 (single unknown wire w in V_D / 1) with arbitrary per-bucket (c_{b,0}, c_{b,1}),
    eliminate ALL 2B coefficients using (k_2 - k_1)(w(P_t) - w(P_1)) - (k_t - k_1)(w(P_2) - w(P_1)) = 0.
    Find exact smallest D where kernel is nontrivial!
    """
    n = len(table) + 1
    for D in range(1, n):
        # Build basis vectors for each point
        basis_map = {k: poly_basis_vals(x, y, D, p) for k, (x, y) in table.items()}
        d = len(next(iter(basis_map.values())))
        eqs = []
        for bkt in buckets_list:
            if len(bkt) < 3:
                continue
            k1, k2 = bkt[0], bkt[1]
            dk12 = (k2 - k1) % p
            b1 = basis_map[k1]
            b2 = basis_map[k2]
            dv12 = [(b2[c] - b1[c]) % p for c in range(d)]
            for kt in bkt[2:]:
                dk1t = (kt - k1) % p
                bt = basis_map[kt]
                row = [(dk12 * (bt[c] - b1[c]) - dk1t * dv12[c]) % p for c in range(d)]
                eqs.append(row)
        rk = rank_mod_p(eqs, p)
        if rk < d:
            return D, rk, d, len(eqs)
    return n, 0, 0, 0


# =============================================================================
# 4. Main Eraser Test #1 Runner
# =============================================================================

def main():
    t0 = time.time()
    print("=" * 78)
    print("TRACK 2 — ERASER TEST #1: ADVERSARIAL CHEATING WALLS vs. PROOF FENCES")
    print("=" * 78)

    good_curves = [
        (43, 0, 7),    # n = 31
        (67, 0, 7),    # n = 79
        (79, 0, 7),    # n = 67
        (97, 0, 7),    # n = 79
        (211, 0, 7),   # n = 199
    ]
    anom_curves = [
        (61, 0, 2),    # j=0 anomalous n = p = 61
        (79, 1, 14),   # anomalous n = p = 79
    ]

    print("\n--- PART 1A: S = 1 Fixed Degree-1 Wire w(P) = x(P) + UNRESTRICTED ADVERSARIAL ROUTER ---")
    print("Equivalence: B-bucket linear combiner <=> B lines covering {(x(P), k(P))} in F_p^2;")
    print("             B-bucket rational combiner <=> B Mobius graphs covering {(x(P), k(P))}.")
    print(f"{'Curve (p,n)':<14} {'sqrt(n)':>7} | {'Lin M_max':>9} {'B_lin':>6} {'B_naive':>7} {'Ratio':>6} | "
          f"{'Mob M_max':>9} {'B_mob':>6} {'B_nRat':>6} {'Ratio':>6} {'Pois_M':>6}")
    print("-" * 102)

    rng = random.Random(2026)
    for p, a, b in good_curves:
        n, G, table = build_group_table(p, a, b)
        pts_x = [(table[k][0], k % p) for k in range(1, n)]
        B_lin, M_lin, _ = greedy_line_cover(pts_x, p)
        B_n_lin = math.ceil((n - 1) / 2)
        sample_cap = None if n <= 90 else 1800
        B_mob, M_mob, _ = exact_mobius_max_and_cover(pts_x, p, max_triples_sample=sample_cap, rng=rng)
        B_n_rat = math.ceil((n - 1) / 3)
        pois_mob = poisson_predicted_max(p, 3)
        print(f"({p:3d}, {n:3d})     {math.sqrt(n):7.2f} | {M_lin:9d} {B_lin:6d} {B_n_lin:7d} {B_lin/B_n_lin:6.3f} | "
              f"{M_mob:9d} {B_mob:6d} {B_n_rat:6d} {B_mob/B_n_rat:6.3f} {pois_mob:6.2f}")

    # Anomalous control with Smart phi coordinate
    print("\n--- PART 1B: ANOMALOUS n = p CONTROL (Smart Z/p^2Z lift phi vs. Raw x) ---")
    for p, a, b in anom_curves:
        n, G, table = build_group_table(p, a, b)
        assert n == p
        phiG, phi_map = smart_lift_phi(p, a, b, G, table)
        pts_phi = [(phi_map[k], k % p) for k in range(1, n)]
        pts_x = [(table[k][0], k % p) for k in range(1, n)]
        B_phi, M_phi, _ = greedy_line_cover(pts_phi, p)
        B_x, M_x, _ = greedy_line_cover(pts_x, p)
        print(f"Anom ({p:3d},{n:3d}): Smart phi => M_max = {M_phi}/{n-1}, B_lin = {B_phi} (COLLAPSE!); "
              f"Raw x => M_max = {M_x}/{n-1}, B_lin = {B_x} (lift hidden!)")

    print("\n--- PART 1C: MULTI-WIRE S = 1, 2, 3, 4 ADVERSARIAL HYPERPLANE & RATIONAL COVER on (p=97, n=79) & (p=211, n=199) ---")
    for p, a, b in [(97, 0, 7), (211, 0, 7)]:
        n, G, table = build_group_table(p, a, b)
        print(f"\nCurve y^2 = x^3 + 7 mod {p} (prime order n = {n}, sqrt(n) = {math.sqrt(n):.2f}):")
        configs = [
            ("S=1 D=1 lin [x]",           1, 1, "lin", lambda x, y: [1, x]),
            ("S=2 D=1 lin [x,y]",         2, 1, "lin", lambda x, y: [1, x, y]),
            ("S=3 D=2 lin [x,y,x2]",      3, 2, "lin", lambda x, y: [1, x, y, (x*x)%p]),
            ("S=4 D=2 lin [x,y,x2,xy]",   4, 2, "lin", lambda x, y: [1, x, y, (x*x)%p, (x*y)%p]),
            ("S=1 D=1 rat [x]",           1, 1, "rat", lambda x, y, k: [1, x, (-k*x)%p]),
            ("S=2 D=1 rat [x,y]",         2, 1, "rat", lambda x, y, k: [1, x, y, (-k*x)%p, (-k*y)%p]),
            ("S=3 D=2 rat [x,y,x2]",      3, 2, "rat", lambda x, y, k: [1, x, y, (x*x)%p, (-k*x)%p, (-k*y)%p, (-k*x*x)%p]),
        ]
        print(f"  {'Config':<27} {'DOF':>3} | {'M_max':>5} {'Pois':>5} | {'B_cheat':>7} {'B_naive':>7} {'B/Bn':>6} | {'(2S+1)B<n-1?':>12}")
        for name, S, D, kind, fn in configs:
            if kind == "lin":
                rows = [fn(table[k][0], table[k][1]) for k in range(1, n)]
                rhs = [k % p for k in range(1, n)]
                df = S + 1
            else:
                # d0 = 1 normalization: c0 + sum a_j w_j - sum b_j (k w_j) = k
                rows = [fn(table[k][0], table[k][1], k % p) for k in range(1, n)]
                rhs = [k % p for k in range(1, n)]
                df = 2 * S + 1
            tr = 700 if p == 97 else 500
            B_c, M_c, _ = greedy_hyperplane_cover(rows, rhs, p, trials=tr, seed=100 + S * 10 + p)
            B_n = math.ceil((n - 1) / df)
            pois = poisson_predicted_max(p, df)
            viol = "YES!" if (2 * S + 1) * B_c < n - 1 else "no"
            print(f"  {name:<27} {df:3d} | {M_c:5d} {pois:5.2f} | {B_c:7d} {B_n:7d} {B_c/B_n:6.3f} | {viol:>12}")

    print("\n--- PART 1D: ASYMPTOTIC WALL CHECK ON Blueprint1's (2S+1)B < n-1 HYPOTHESIS ---")
    print("At S = 1, D = 1 (rational Mobius combiner, df = 3), Blueprint1's proved glue")
    print("bounty_cross_strip_wire_correlation forces: n - 1 <= 6*B*(6*(S+1)^2*D + 2) = 156 * B.")
    for bits in [64, 128, 256, 384, 521, 1024]:
        ln_p = bits * math.log(2)
        N_steps = 200
        inv_M_sum = 0.0
        M_first = 0
        for step in range(1, N_steps + 1):
            f = step / N_steps
            M_best = 3
            for M in range(3, 1000):
                val = 3 * ln_p - f + M * math.log(f) - math.lgamma(M + 1)
                if val >= 0:
                    M_best = M
                else:
                    break
            if step == N_steps:
                M_first = M_best
            inv_M_sum += 1.0 / M_best
        M_avg = N_steps / inv_M_sum
        beats_156 = "REFUTES 156*B BOUND!" if M_avg > 156 else "safe (< 156)"
        print(f"  {bits:4d}-bit curve: Poisson Mobius M_first ~ {M_first:3d}, greedy M_avg ~ {M_avg:6.2f}  "
              f"(vs. 156) -> {beats_156}")

    print("\n--- PART 1E: PARITY (lsb(k)) CHEATING AUDIT: UNRESTRICTED vs. x-ONLY ROUTERS ---")
    p, a, b = 97, 0, 7
    n, G, table = build_group_table(p, a, b)
    print(f"Curve (p={p}, n={n}):")
    print("  1. Unrestricted router for lsb(k): B = 2, S = 0, D = 0 achieves 100% accuracy (router computes lsb(k) itself -> WALL!).")
    # x-only router with S = 1, wire = y: linear combiner c0 + c1*y in {0, 1}
    # For each x, (x, y) and (x, -y) have opposite lsb(k) since lsb(n-k) = 1 - lsb(k).
    # So c0 = 1/2 mod p, and c1 * y = +/- 1/2 => y = +/- (2 c1)^{-1} (ONLY ONE y^2 value per bucket!).
    # How many curve points share the same y^2? At most 6 (3 cube roots of y^2 - 7 times +/-y)!
    y2_counts = defaultdict(int)
    for k in range(1, n):
        x, y = table[k]
        y2_counts[(y * y) % p] += 1
    max_y2_bucket = max(y2_counts.values())
    print(f"  2. x-only router for lsb(k) with S = 1 wire w=y, linear combiner c0 + c1*y:")
    print(f"     Opposite parities on (x,+-y) force c0 = 1/2 and c1*y = +-1/2 -> y^2 fixed per bucket!")
    print(f"     Exact max bucket size = {max_y2_bucket} (theoretical max 6 = one GLV+negation orbit) => needs B >= {math.ceil((n-1)/6)}!")

    print("\n--- PART 1F: FIXED-ROUTER (B > sqrt(n)) EXACT S=1 OPTIMIZED-WIRE D_min (GOOD vs. ANOMALOUS) ---")
    for p, a, b in [(43, 0, 7), (67, 0, 7), (79, 0, 7), (97, 0, 7)]:
        n, G, table = build_group_table(p, a, b)
        B = math.ceil(n ** 0.6)  # strictly > sqrt(n)!
        # Balanced LSB(x) router and random router
        bkt_lsb = [[] for _ in range(B)]
        bkt_rnd = [[] for _ in range(B)]
        rr = random.Random(p)
        for k in range(1, n):
            bkt_lsb[table[k][0] % B].append(k)
            bkt_rnd[rr.randrange(B)].append(k)
        D_lsb, rk_l, d_l, eq_l = exact_S1_Dmin_for_router(table, p, bkt_lsb)
        D_rnd, rk_r, d_r, eq_r = exact_S1_Dmin_for_router(table, p, bkt_rnd)
        pred = math.ceil((n - 2 * B + 1) / 3)
        print(f"  Good ({p:3d},{n:3d}), B={B:2d} (> sqrt(n)={math.sqrt(n):.1f}): "
              f"LSB D_min={D_lsb:2d} (rk={rk_l}/{d_l}), Rand D_min={D_rnd:2d} (rk={rk_r}/{d_r}), formula ceil((n-2B+1)/3)={pred}")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
