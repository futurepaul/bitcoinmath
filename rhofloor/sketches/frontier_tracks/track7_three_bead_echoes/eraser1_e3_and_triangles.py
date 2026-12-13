#!/usr/bin/env python3
"""
Track 7 Eraser 1:
1. Scan prime-order curves E: y^2 = x^3 + 7 over F_p (p in [43, 1500]) for ALL lower-half lines x(kG) = c*k + d.
2. Measure M = |S|, E_3(S), E_3_diag(S), E_3(S)/M^4, E_3_nontriv(S)/M^4, E(S, S+S), sum J_a,
   and the multiplicity spectrum mu(d) of translates d = t - a.
3. Verify Astra's Test 7 witness (p = 433, n = 397, G = (1, 21), L = (331, 427)) in complete detail.
4. Test Paul's Triangle-Flip & Orientation Geometry:
   - Exact 3x3 determinant Delta(P1,P2,P3) = 0 <=> P1+P2+P3 = O
   - Exact 4x4 oriented parabola determinant det(1, x_i, x_i^2, y_i) = 0 <=> P1+P2+P3 = P_H
   - Exact universal curvature identity: Delta(P1,P2,P3) / V(x1,x2,x3) = 1 / (lambda(P1,-P_H) + lambda(P2,P3))
   - Real curve inflection/flip check on y^2 = x^3 + 7 (x = 0 flex)
   - Spurious sign-flipped echoes accepted by x-only Semaev f_4 vs rejected by Paul's (x,y)-orientation
   - Bilinear linearization dimension d_lin for oriented 4x4 det (full, Plucker 2+2, 1-fixed 3x3, and translate chord)
"""

from collections import defaultdict, Counter
from itertools import combinations, product
import math
import time

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def ec_points_y2_x3_7(p):
    # Precompute squares
    sq = {}
    for y in range(p):
        sq.setdefault((y * y) % p, []).append(y)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + 7) % p
        if rhs in sq:
            for y in sq[rhs]:
                pts.append((x, y))
    return pts

def gen_curve_table(p, G, n):
    pts = [None]
    P = None
    for k in range(1, n):
        P = ec_add(P, G, p)
        pts.append(P)
    assert ec_add(P, G, p) is None, f"order mismatch for p={p}, n={n}"
    return pts

def det3(a, b, c, p):
    # det [[1, x1, y1], [1, x2, y2], [1, x3, y3]] mod p
    x1, y1 = a
    x2, y2 = b
    x3, y3 = c
    return ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) % p

def vand3(x1, x2, x3, p):
    return ((x2 - x1) * (x3 - x1) * (x3 - x2)) % p

def det4_parabola(P1, P2, P3, Q4, p):
    # det [[1, x_i, x_i^2, y_i]] for P1, P2, P3, Q4
    M = [[1, P[0] % p, (P[0] * P[0]) % p, P[1] % p] for P in (P1, P2, P3, Q4)]
    # Gaussian elimination mod p
    A = [row[:] for row in M]
    det = 1
    for i in range(4):
        piv = None
        for r in range(i, 4):
            if A[r][i] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % p
        det = (det * A[i][i]) % p
        inv = pow(A[i][i], -1, p)
        for r in range(i + 1, 4):
            f = (A[r][i] * inv) % p
            for c in range(i, 4):
                A[r][c] = (A[r][c] - f * A[i][c]) % p
    return det % p

def slope(P, Q, p):
    return ((Q[1] - P[1]) * pow((Q[0] - P[0]) % p, -1, p)) % p

def part1_verify_algebraic_identities():
    print("=" * 72)
    print("PART 1: Paul's Triangle-Flip & Oriented Parabola Identities (Exact F_p)")
    print("=" * 72)
    p = 211
    pts_all = ec_points_y2_x3_7(p)
    n = len(pts_all)
    G = (3, 33)
    pts = gen_curve_table(p, G, n)

    # Check 3x3 determinant: Delta(P1,P2,P3) = 0 <=> P1+P2+P3 = O (for distinct x)
    checked_3 = 0
    collinear_3 = 0
    for k1 in range(1, 40):
        for k2 in range(k1 + 1, 40):
            for k3 in range(k2 + 1, n):
                P1, P2, P3 = pts[k1], pts[k2], pts[k3]
                if len({P1[0], P2[0], P3[0]}) < 3:
                    continue
                d = det3(P1, P2, P3, p)
                is_zero_sum = ((k1 + k2 + k3) % n == 0)
                assert (d == 0) == is_zero_sum
                checked_3 += 1
                if is_zero_sum:
                    collinear_3 += 1
    print(f"3x3 Triangle Det checked on {checked_3} distinct-x triples over F_{p}: "
          f"100% EXACT (collinear count = {collinear_3}).")

    # Check 4x4 parabola det AND exact curvature identity:
    # Delta(P1,P2,P3)/V(x1,x2,x3) == 1/(lambda(P1,-P_H) + lambda(P2,P3))
    checked_4 = 0
    for k1 in range(1, 25):
        for k2 in range(k1 + 1, 25):
            for k3 in range(k2 + 1, 25):
                H = (k1 + k2 + k3) % n
                if H == 0:
                    continue
                P1, P2, P3, PH = pts[k1], pts[k2], pts[k3], pts[H]
                if len({P1[0], P2[0], P3[0], PH[0]}) < 4:
                    continue
                negPH = ec_neg(PH, p)
                d4 = det4_parabola(P1, P2, P3, negPH, p)
                assert d4 == 0, "4x4 parabola determinant failed!"
                # Also check that flipping PH -> +PH makes det4 NONZERO (since 2*PH != O)
                d4_flip = det4_parabola(P1, P2, P3, PH, p)
                assert d4_flip != 0, "flipped 4x4 det unexpectedly zero!"
                # Check curvature identity
                Delta = det3(P1, P2, P3, p)
                V = vand3(P1[0], P2[0], P3[0], p)
                assert Delta != 0 and V != 0
                alpha = (Delta * pow(V, -1, p)) % p
                inv_alpha = (V * pow(Delta, -1, p)) % p
                lam1 = (slope(P1, negPH, p) + slope(P2, P3, p)) % p
                lam2 = (slope(P2, negPH, p) + slope(P3, P1, p)) % p
                lam3 = (slope(P3, negPH, p) + slope(P1, P2, p)) % p
                assert inv_alpha == lam1 == lam2 == lam3
                # Check 1-fixed 3x3 collinearity in (x, lambda(P1, Q)) plane!
                u2 = (P2[0], slope(P1, P2, p))
                u3 = (P3[0], slope(P1, P3, p))
                uH = (negPH[0], slope(P1, negPH, p))
                assert det3(u2, u3, uH, p) == 0
                checked_4 += 1
    print(f"4x4 Parabola Det + Exact Curvature Identity + 1-Fixed 3x3 Slope-Plane Collinearity "
          f"checked on {checked_4} triples: 100% EXACT!")

def part2_test7_witness_and_sign_flips():
    print("\n" + "=" * 72)
    print("PART 2: Astra's Test 7 Witness (p=433, n=397) + Spurious Sign-Flip Audit")
    print("=" * 72)
    p = 433
    pts_all = ec_points_y2_x3_7(p)
    n = len(pts_all)
    G = pts_all[1]
    assert n == 397 and G == (1, 21), f"got n={n}, G={G}"
    pts = gen_curve_table(p, G, n)
    c, d = 331, 427
    S = [k for k in range(1, (n + 1) // 2) if pts[k][0] == (c * k + d) % p]
    S_full = [k for k in range(1, n) if pts[k][0] == (c * k + d) % p]
    print(f"Curve E: y^2 = x^3 + 7 over F_{p}, n = {n}, G = {G}")
    print(f"Line x = {c}*k + {d}:")
    print(f"  Lower-half S (M={len(S)}): {S}")
    print(f"  Full-curve S_full (|S_full|={len(S_full)}): {S_full}")
    for k in S:
        print(f"    k={k:3d}: P = {pts[k]}, c*k+d = {(c*k+d)%p}")

    # Decompose E_3(S) completely!
    r3 = Counter(sum(t) for t in product(S, repeat=3))
    E3 = sum(v * v for v in r3.values())
    M = len(S)
    E3_diag = 6 * M**3 - 9 * M**2 + 4 * M
    # Break down E3 into: same multiset, 1-shared-element (pair-sum collision), disjoint triples
    cnt_same_ms = 0
    cnt_1shared = 0
    cnt_disjoint = 0
    for t1 in product(S, repeat=3):
        s1 = sum(t1)
        for t2 in product(S, repeat=3):
            if sum(t2) != s1:
                continue
            if Counter(t1) == Counter(t2):
                cnt_same_ms += 1
            elif set(t1).isdisjoint(set(t2)):
                cnt_disjoint += 1
            else:
                cnt_1shared += 1
    assert cnt_same_ms == E3_diag
    assert cnt_same_ms + cnt_1shared + cnt_disjoint == E3
    print(f"  E_3(S) = {E3}  (M^4 = {M**4}, E_3/M^4 = {E3/M**4:.4f})")
    print(f"    Diagonal (same multiset):    {cnt_same_ms}")
    print(f"    1-shared-elem (pair echoes): {cnt_1shared}")
    print(f"    Disjoint triples:            {cnt_disjoint}")

    # Find pair-sum collisions in S!
    pair_sums = defaultdict(list)
    for i, a in enumerate(S):
        for b in S[i:]:
            pair_sums[a + b].append((a, b))
    print("  Pair-sum collisions in S (r_{S+S} >= 2 unordered with diag):")
    for s_val, plist in sorted(pair_sums.items()):
        if len(plist) >= 2:
            print(f"    sum {s_val}: {plist}")

    # Find ALL unordered triple collisions in S (allowing repeats)
    tri_sums = defaultdict(list)
    for t in combinations(S, 3):
        tri_sums[sum(t)].append(t)
    print("  Distinct-entry unordered triple collisions in S:")
    for h_val, tlist in sorted(tri_sums.items()):
        if len(tlist) >= 2:
            print(f"    sum H={h_val}: {tlist}")
            for t in tlist:
                P1, P2, P3 = pts[t[0]], pts[t[1]], pts[t[2]]
                PH = pts[h_val]
                Delta = det3(P1, P2, P3, p)
                V = vand3(P1[0], P2[0], P3[0], p)
                alpha = (Delta * pow(V, -1, p)) % p
                print(f"      triple {t}: Delta={Delta}, V={V}, curvature alpha={alpha}, "
                      f"det4(P1,P2,P3,-PH)={det4_parabola(P1,P2,P3,ec_neg(PH,p),p)}")

    # Check J_a and E(S, S+S)
    T = set(a + b for a, b in product(S, repeat=2))
    E_ST = sum(1 for a, b, s, t in product(S, S, T, T) if a + s == b + t)
    J_total = sum(
        pts[(a + s - t) % n][0] == (c * (a + s - t) + d) % p
        for a, s, t in product(S, T, T)
        if (a + s - t) % n != 0
    )
    J_in_A = E_ST
    print(f"  |T| = {len(T)}, E(S, T) = {E_ST}, sum J_a = {J_total}, 25*E(S,T) = {25*E_ST}, 25*sum J_a = {25*J_total}")

    # Spurious sign-flipped echoes!
    # Compare true 3-sum H = k1+k2+k3 vs ALL 8 sign combinations (+-k1 +-k2 +-k3) mod n
    # For fixed H = 284, how many triples (k1<k2<k3) in S satisfy f_4(x1,x2,x3,x_H) = 0?
    # Recall f_4(x1,x2,x3,x_H) = 0 <=> +-P1 +-P2 +-P3 = +-PH (i.e. +-k1 +-k2 +-k3 = +-H mod n)!
    print("\n  x-only Semaev f_4 vs Paul's (x,y)-oriented 4x4 det on S (p=433, L=(331,427)):")
    true_pairs = 0
    semaev_pairs = 0
    spurious_examples = []
    # Count all unordered pairs of distinct-entry triples {t1, t2} from S with same x(+-k1+-k2+-k3)
    # Specifically, for each target x_H = x(H*G) with H in {sum(t) : t in C(S,3)}:
    target_Hs = sorted(set(sum(t) for t in combinations(S, 3)))
    total_true_hits = 0
    total_semaev_hits = 0
    for H in target_Hs:
        for t in combinations(S, 3):
            k1, k2, k3 = t
            is_true = ((k1 + k2 + k3) % n == H)
            signs_match = []
            for s1, s2, s3 in product((1, -1), repeat=3):
                val = (s1 * k1 + s2 * k2 + s3 * k3) % n
                if val == H or val == (n - H) % n:
                    signs_match.append((s1, s2, s3, '+' if val == H else '-'))
            if is_true:
                total_true_hits += 1
            if signs_match:
                total_semaev_hits += 1
                if not is_true and len(spurious_examples) < 5:
                    spurious_examples.append((H, t, signs_match))
    print(f"    Across {len(target_Hs)} target sums H from C(S,3):")
    print(f"      True oriented hits (k1+k2+k3 = H):        {total_true_hits}")
    print(f"      x-only Semaev f_4=0 hits (+-k1+-k2+-k3=+-H): {total_semaev_hits}")
    print(f"      Spurious sign-flipped hits rejected by (x,y)-orientation: {total_semaev_hits - total_true_hits}")
    for ex in spurious_examples:
        print(f"        Spurious example: H={ex[0]}, triple={ex[1]}, matching signs={ex[2]}")

def part3_large_prime_scaling():
    print("\n" + "=" * 72)
    print("PART 3: Scaling of M, E_3(S), E_3/M^4, E_3_nt/M^4, mu(d), J_a across p in [43, 1500]")
    print("=" * 72)
    t0 = time.time()
    prime_curves = []
    for p in range(43, 1300):
        if not is_prime(p):
            continue
        pts_all = ec_points_y2_x3_7(p)
        n = len(pts_all)
        if n <= p and is_prime(n) and n >= 31:
            prime_curves.append((p, n, pts_all[1]))
    print(f"Found {len(prime_curves)} prime-order curves y^2 = x^3 + 7 with n <= p in [43, 1300] "
          f"(enumeration took {time.time()-t0:.2f}s).")

    # Scan ALL lower-half lines for a strong representative spread up to p ~ 1300
    # Wait: for speed, let's check all of them up to p=1000, or sample evenly if > 25
    print(f"\n{'p':>5} {'n':>5} {'M_max':>5} {'#lines>=5':>9} {'max_E3/M4':>9} {'max_nt/M4':>9} "
          f"{'max_nt/M3':>9} {'disj':>5} {'max_r3':>6} {'max_mu/M':>8} {'J_avg/M3':>8}")
    print("-" * 92)

    all_records = []
    for p, n, G in prime_curves:
        pts = gen_curve_table(p, G, n)
        xs = [None] + [P[0] for P in pts[1:]]
        half = (n + 1) // 2  # range(1, half) is 1 .. (n-1)/2
        # Scan all pairs in lower half using modular inverses precomputed
        inv = [0] * p
        for i in range(1, p):
            inv[i] = pow(i, -1, p)
        lines = defaultdict(set)
        for i in range(1, half):
            xi = xs[i]
            for j in range(i + 1, half):
                c = ((xs[j] - xi) * inv[j - i]) % p
                if c == 0:
                    continue
                d = (xi - c * i) % p
                lines[(c, d)].add(i)
                lines[(c, d)].add(j)

        M_max = max(len(S) for S in lines.values())
        ge5 = [item for item in lines.items() if len(item[1]) >= 5]
        # Analyze lines of size >= max(4, M_max - 1) for detailed J_a and E_3 stats
        top_lines = [item for item in lines.items() if len(item[1]) >= max(4, M_max - 1)]
        best_ratio = 0.0
        best_nt_m4 = 0.0
        best_nt_m3 = 0.0
        best_max_r3 = 0
        disj_count = 0
        best_mu_frac = 0.0
        best_J_m3 = 0.0
        for (c, d), S_set in top_lines:
            S = sorted(S_set)
            M = len(S)
            r3 = Counter(a + b + cc for a in S for b in S for cc in S)
            E3 = sum(v * v for v in r3.values())
            E3_diag = 6 * M**3 - 9 * M**2 + 4 * M
            E3_nt = E3 - E3_diag
            best_ratio = max(best_ratio, E3 / (M**4))
            best_nt_m4 = max(best_nt_m4, E3_nt / (M**4))
            best_nt_m3 = max(best_nt_m3, E3_nt / (M**3))
            c3 = Counter(a + b + cc for a, b, cc in combinations(S, 3))
            if c3:
                best_max_r3 = max(best_max_r3, max(c3.values()))
            # Check disjoint triples
            tri_by_sum = defaultdict(list)
            for tri in combinations(S, 3):
                tri_by_sum[sum(tri)].append(tri)
            for tlist in tri_by_sum.values():
                if len(tlist) >= 2:
                    for t1, t2 in combinations(tlist, 2):
                        if set(t1).isdisjoint(t2):
                            disj_count += 1
            # Only compute J_a and mu(d) on M == M_max lines
            if M == M_max:
                T = set(a + b for a in S for b in S)
                mu = Counter(t - a for a in S for t in T)
                max_mu = max(mu.values())
                best_mu_frac = max(best_mu_frac, max_mu / M)
                J_tot = 0
                for a in S:
                    for s in T:
                        for t in T:
                            k = a + s - t
                            km = k % n
                            if km != 0 and xs[km] == (c * k + d) % p:
                                J_tot += 1
                J_avg = J_tot / M
                best_J_m3 = max(best_J_m3, J_avg / (M**3))
                all_records.append((p, n, M, E3, E3_nt, J_tot, max_mu, len(T)))

        print(f"{p:5d} {n:5d} {M_max:5d} {len(ge5):9d} {best_ratio:9.4f} {best_nt_m4:9.4f} "
              f"{best_nt_m3:9.4f} {disj_count:5d} {best_max_r3:6d} {best_mu_frac:8.3f} {best_J_m3:8.4f}")

    print(f"\nTotal scan time: {time.time() - t0:.2f}s")
    # Summary by M
    by_M = defaultdict(list)
    for rec in all_records:
        by_M[rec[2]].append(rec)
    print("\nSummary grouped by M = |S| (only max-hit lines per curve):")
    print(f"{'M':>3} {'count':>5} {'avg E3/M4':>10} {'max E3/M4':>10} {'max nt/M4':>10} {'avg J_a/M3':>10} {'max mu/M':>9}")
    for M in sorted(by_M):
        recs = by_M[M]
        avg_e = sum(r[3] / M**4 for r in recs) / len(recs)
        max_e = max(r[3] / M**4 for r in recs)
        max_nt = max(r[4] / M**4 for r in recs)
        avg_j = sum((r[5] / M) / M**3 for r in recs) / len(recs)
        max_mu = max(r[6] / M for r in recs)
        print(f"{M:3d} {len(recs):5d} {avg_e:10.4f} {max_e:10.4f} {max_nt:10.4f} {avg_j:10.4f} {max_mu:9.3f}")

def part4_linearization_dimensions():
    print("\n" + "=" * 72)
    print("PART 4: Exact Bilinear Linearization Dimension d_lin of Oriented Equations")
    print("=" * 72)
    p = 43
    pts_all = ec_points_y2_x3_7(p)
    n = len(pts_all)
    G = pts_all[1]
    pts = gen_curve_table(p, G, n)

    def gf_rank(rows, mod):
        A = [r[:] for r in rows]
        if not A:
            return 0
        m, nc = len(A), len(A[0])
        rank = 0
        for c in range(nc):
            piv = None
            for r in range(rank, m):
                if A[r][c] % mod != 0:
                    piv = r
                    break
            if piv is None:
                continue
            A[rank], A[piv] = A[piv], A[rank]
            inv = pow(A[rank][c], -1, mod)
            for r in range(rank + 1, m):
                f = (A[r][c] * inv) % mod
                if f:
                    for j in range(c, nc):
                        A[r][j] = (A[r][j] - f * A[rank][j]) % mod
            rank += 1
        return rank

    # Test 1: Oriented 4x4 parabola det(P1, P2, P3, -PH) split as (P1,P2) vs (P3,-PH) (Plucker Gr(2,4))
    sample_L = [(pts[i], pts[j]) for i in range(1, 14) for j in range(i + 1, 14) if pts[i][0] != pts[j][0]]
    sample_R = [(pts[i], pts[j]) for i in range(15, 28) for j in range(i + 1, 28) if pts[i][0] != pts[j][0]]
    mat_plucker = [[det4_parabola(a, b, c, d, p) for (c, d) in sample_R] for (a, b) in sample_L]
    print(rf"  1) 4x4 Parabola Det split (P1,P2) vs (P3,-PH):       d_lin = {gf_rank(mat_plucker, p)}  (expected 6 = dim /\^2 K^4)")

    # Test 2: 4x4 Parabola Det split (P1,P2,P3) vs (-PH)
    sample_T = [(pts[i], pts[j], pts[k]) for i in range(1, 10) for j in range(i + 1, 10) for k in range(j + 1, 10)
                if len({pts[i][0], pts[j][0], pts[k][0]}) == 3]
    sample_H = [pts[h] for h in range(11, 30)]
    mat_3v1 = [[det4_parabola(a, b, c, h, p) for h in sample_H] for (a, b, c) in sample_T]
    print(f"  2) 4x4 Parabola Det split (P1,P2,P3) vs (-PH):       d_lin = {gf_rank(mat_3v1, p)}  (expected 4 = P^3 point-plane)")

    # Test 3: 1-fixed P1: 3x3 det in (x, lambda(P1, Q)) plane, split (P2, P3) vs (-PH)
    P1 = pts[1]
    sL = [(pts[i], pts[j]) for i in range(2, 14) for j in range(i + 1, 14)
          if len({P1[0], pts[i][0], pts[j][0]}) == 3]
    sR = [pts[h] for h in range(15, 30) if pts[h][0] != P1[0]]
    mat_1fix = [[det3((a[0], slope(P1, a, p)), (b[0], slope(P1, b, p)), (h[0], slope(P1, h, p)), p)
                 for h in sR] for (a, b) in sL]
    print(f"  3) 1-fixed P1 Slope-Plane Det (P2,P3) vs (-PH):      d_lin = {gf_rank(mat_1fix, p)}  (expected 3 = P^2 point-line)")

    # Test 4: Translate incidence a + s - t in C: x(Q - W) = u - gamma
    # Split s = (u, Q) vs d = (gamma, W)
    s_pts = [(u, pts[i]) for u in range(0, 15, 2) for i in range(1, 10)]
    d_pts = [(g, pts[j]) for g in range(1, 16, 2) for j in range(11, 20)]
    mat_chord = []
    for u, Q in s_pts:
        row = []
        for g, W in d_pts:
            # (u + xQ - g + xW)*(xQ - xW)^2 - (yQ + yW)^2
            val = ((u + Q[0] - g + W[0]) * (Q[0] - W[0])**2 - (Q[1] + W[1])**2) % p
            row.append(val)
        mat_chord.append(row)
    print(f"  4) Oriented Translate Chord (u, Q) vs (gamma, W):    d_lin = {gf_rank(mat_chord, p)}  (expected 7)")

    # Test 5: What if Q and W are restricted to the 1D subgroup H_c? Still the SAME ambient formula?
    # Wait: in H_c, u = c*k + 2d, gamma = c*m + d, so u and Q = k*G are coupled!
    # Check rank of the ACTUAL incidence matrix on s=(c*k, kG) vs d=(c*m, mG)!!
    c_val = 5
    s_hc = [((c_val * k) % p, pts[k]) for k in range(1, 15)]
    d_hc = [((c_val * m) % p, pts[m]) for m in range(16, 30)]
    mat_hc = []
    for u, Q in s_hc:
        row = []
        for g, W in d_hc:
            val = ((u + Q[0] - g + W[0]) * (Q[0] - W[0])**2 - (Q[1] + W[1])**2) % p
            row.append(val)
        mat_hc.append(row)
    print(f"  5) Same Chord restricted to 1D H_c (ck, kG) vs (cm, mG): d_lin = {gf_rank(mat_hc, p)}  (still 7!)")

if __name__ == "__main__":
    part1_verify_algebraic_identities()
    part2_test7_witness_and_sign_flips()
    part3_large_prime_scaling()
    part4_linearization_dimensions()
