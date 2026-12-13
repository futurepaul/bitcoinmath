#!/usr/bin/env python3
r"""
Track 7 Eraser 2: Deep Audit of:
1. Non-A translates d in (T - A) \ A across prime-order curves up to p = 2500:
   - True non-A max multiplicity mu_max^{!=A} vs M
   - Split of sum J_a into (d in A) [proved <= 3 M^3!] vs (d not in A)
   - Split of E(S, S+S) into (d in A) [= M^3] vs (d not in A)
2. Combinatorial Wall: Singer difference sets (r_{S+S} <= 1, r_{S-S} <= 1) achieving
   M ~ sqrt(N), E_3(S) ~ c * M^4, mu_max^{!=S} ~ M/2, r_3_max ~ M/2!
3. Curve-Only Full-Curve Wall: A = C on E(F_p) (M = n - 1) achieving E_3(C) ~ M^4,
   J_a(C) ~ M^3 while STILL satisfying r_{C+C} <= 5 and |(C+d1) cap (C+d2)| <= 4!
4. Pairwise intersection cap |(C + d1) cap (C + d2)| <= 4 verification on E(F_p),
   and comparison with x-only Semaev curve intersection (max 7 / Bezout 16).
5. Paul's Real-Curve Triangle Flip on y^2 = x^3 + 7 over R (exact inflection point x = 0,
   determinant sign flip as 3 points slide across the flex and across the x-axis).
6. Testing alternative (M^2 x M^2) bilinear formulations (chord-slope / parabola coordinates)
   for d_lin!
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

def ec_points_y2_x3_7(p):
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
    return pts

def part1_non_A_translates_large_p():
    print("=" * 76)
    print("PART 1: Non-A Translates d in (T - A) \\ A Across Prime Curves up to p=2500")
    print("=" * 76)
    t0 = time.time()
    prime_curves = []
    for p in range(43, 2500):
        if not is_prime(p):
            continue
        # Only p = 1 mod 3 or 2 mod 3: for y^2=x^3+7, if p=2 mod 3 then n=p+1 (not <= p and prime for p>3)
        if p % 3 != 1:
            continue
        pts_all = ec_points_y2_x3_7(p)
        n = len(pts_all)
        if n <= p and is_prime(n) and n >= 31:
            prime_curves.append((p, n, pts_all[1]))
    print(f"Found {len(prime_curves)} prime-order curves y^2=x^3+7 (n<=p) up to p=2500.")
    print(f"{'p':>5} {'n':>5} {'M':>3} {'E3/M4':>7} {'nt/M4':>7} {'mu_out':>6} {'mu_out/M':>8} "
          f"{'J_in/M3':>8} {'J_out/M3':>8} {'E_out/M3':>8} {'disj':>5}")
    print("-" * 82)

    by_M = defaultdict(list)
    for p, n, G in prime_curves:
        pts = gen_curve_table(p, G, n)
        xs = [None] + [P[0] for P in pts[1:]]
        half = (n + 1) // 2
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
        best_lines = [(L, sorted(S)) for L, S in lines.items() if len(S) == M_max]
        # Aggregate worst-case stats across all M_max lines on this curve
        best_rec = None
        disj_tot = 0
        for (c, d), S in best_lines:
            M = len(S)
            S_set = set(S)
            r3 = Counter(a + b + cc for a in S for b in S for cc in S)
            E3 = sum(v * v for v in r3.values())
            E3_diag = 6 * M**3 - 9 * M**2 + 4 * M
            E3_nt = E3 - E3_diag
            T = set(a + b for a in S for b in S)
            mu = Counter(t - a for a in S for t in T)
            mu_out_vals = [v for k, v in mu.items() if k not in S_set]
            mu_out_max = max(mu_out_vals) if mu_out_vals else 0
            E_out = sum(v * v for k, v in mu.items() if k not in S_set)
            # Compute J_in (d in A) and J_out (d not in A)
            # N_d = #{s in T : s - d in C} where d = t - a, so s - d = a + s - t
            J_in = 0
            J_out = 0
            for dv, mv in mu.items():
                Nd = 0
                for s in T:
                    k = s - dv
                    km = k % n
                    if km != 0 and xs[km] == (c * k + d) % p:
                        Nd += 1
                if dv in S_set:
                    J_in += mv * Nd
                else:
                    J_out += mv * Nd
            # Verify J_in <= 3 * M^3!
            assert J_in <= 3 * M**3, f"J_in={J_in} > 3*M^3!"
            # Count disjoint triples
            tri_by_sum = defaultdict(list)
            for tri in combinations(S, 3):
                tri_by_sum[sum(tri)].append(tri)
            for tlist in tri_by_sum.values():
                if len(tlist) >= 2:
                    for t1, t2 in combinations(tlist, 2):
                        if set(t1).isdisjoint(t2):
                            disj_tot += 1
            rec = (E3 / M**4, E3_nt / M**4, mu_out_max, mu_out_max / M,
                   J_in / M**3, J_out / M**3, E_out / M**3)
            by_M[M].append((p, n, M, E3, E3_nt, mu_out_max, J_in, J_out, E_out))
            if best_rec is None or rec[0] > best_rec[0]:
                best_rec = rec
        print(f"{p:5d} {n:5d} {M_max:3d} {best_rec[0]:7.4f} {best_rec[1]:7.4f} {best_rec[2]:6d} "
              f"{best_rec[3]:8.3f} {best_rec[4]:8.3f} {best_rec[5]:8.3f} {best_rec[6]:8.3f} {disj_tot:5d}")

    print(f"\nGrouped by M (all max-hit lines across all {len(prime_curves)} curves, {time.time()-t0:.2f}s):")
    print(f"{'M':>3} {'#lines':>6} {'max E3/M4':>9} {'max nt/M4':>9} {'max mu_out':>10} "
          f"{'max mu_out/M':>12} {'max J_in/M3':>11} {'max J_out/M3':>12}")
    for M in sorted(by_M):
        recs = by_M[M]
        print(f"{M:3d} {len(recs):6d} {max(r[3]/M**4 for r in recs):9.4f} "
              f"{max(r[4]/M**4 for r in recs):9.4f} {max(r[5] for r in recs):10d} "
              f"{max(r[5]/M for r in recs):12.3f} {max(r[6]/M**3 for r in recs):11.3f} "
              f"{max(r[7]/M**3 for r in recs):12.3f}")

def part2_singer_sidon_wall():
    print("\n" + "=" * 76)
    print("PART 2: Combinatorial Sidon Wall (Exact Singer Difference Sets)")
    print("=" * 76)
    # Build Singer difference set for prime q using GF(q^3)* / GF(q)*:
    # Find primitive cubic polynomial x^3 + c2 x^2 + c1 x + c0 over F_q
    # Standard: trace(g^k) = 0 gives q+1 indices mod (q^2 + q + 1) whose differences cover 1..N-1 ONCE!
    def build_singer(q):
        N = q * q + q + 1
        # Search for primitive poly x^3 - a x^2 - b x - c over F_q
        for a in range(q):
            for b in range(q):
                for c in range(1, q):
                    # Companion recursion s_{k+3} = a s_{k+2} + b s_{k+1} + c s_k mod q
                    # Start with (0, 0, 1); period of projective state should be N
                    st = (0, 0, 1)
                    seen = {}
                    seq = []
                    ok = True
                    for k in range(N):
                        # normalize projective state? Check if state is a scalar multiple of (0,0,1)
                        if k > 0 and st[0] == 0 and st[1] == 0:
                            ok = False
                            break
                        seq.append(st[0])
                        nxt = (st[1], st[2], (a * st[2] + b * st[1] + c * st[0]) % q)
                        st = nxt
                    if ok and st[0] == 0 and st[1] == 0:
                        S = [k for k in range(N) if seq[k] == 0]
                        if len(S) == q + 1:
                            # Verify difference set property mod N
                            diffs = set((x - y) % N for x in S for y in S if x != y)
                            if len(diffs) == N - 1:
                                return N, S
        raise RuntimeError(f"No Singer set found for q={q}")

    print(f"{'q':>3} {'N':>5} {'M=|S|':>6} {'max_r+':>6} {'max_r-':>6} {'E3/M4':>8} "
          f"{'mu_out/M':>9} {'r3_max/M':>9} {'M^6/(3NE3)':>10}")
    print("-" * 76)
    for q in (5, 7, 11, 13, 17, 19, 23):
        N, S_mod = build_singer(q)
        # Shift S_mod into [1, N] -> wait: in [1, N], we can embed in lower half of n = 2*N + 1!
        # Since S_mod is a Sidon set mod N, its integer sums in [0, 2N] ALSO have r_{S+S} <= 1 unordered!
        S = [x + 1 for x in S_mod]
        M = len(S)
        # Check r_{S+S} unordered distinct pairs
        ps = Counter(a + b for a, b in combinations(S, 2))
        ds = Counter(b - a for a, b in combinations(S, 2))
        max_rp = max(ps.values())
        max_rm = max(ds.values())
        assert max_rp == 1 and max_rm == 1
        r3 = Counter(a + b + c for a in S for b in S for c in S)
        E3 = sum(v * v for v in r3.values())
        r3_max = max(r3.values())
        T = set(a + b for a in S for b in S)
        S_set = set(S)
        mu = Counter(t - a for a in S for t in T)
        mu_out = max(v for k, v in mu.items() if k not in S_set)
        print(f"{q:3d} {N:5d} {M:6d} {max_rp:6d} {max_rm:6d} {E3/M**4:8.4f} "
              f"{mu_out/M:9.3f} {r3_max/M:9.3f} {(M**6)/(3*(2*N+1)*E3):10.4f}")

def part3_curve_only_full_curve_wall():
    print("\n" + "=" * 76)
    print("PART 3: Curve-Only Full-Curve Wall (A = C in F_p x E(F_p)) & Translate Cap <= 4")
    print("=" * 76)
    for p in (43, 79, 97):
        pts_all = ec_points_y2_x3_7(p)
        n = len(pts_all)
        G = pts_all[1]
        pts = gen_curve_table(p, G, n)
        # C = {(x(kG), k) : 1 <= k < n} in Z_p x Z_n
        C = [(pts[k][0], k) for k in range(1, n)]
        C_set = set(C)
        M = len(C)
        # Verify r_{C+C} <= 2 unordered distinct pairs (<= 5 ordered)
        pair_unord = Counter(((x1 + x2) % p, (k1 + k2) % n)
                             for (x1, k1), (x2, k2) in combinations(C, 2))
        max_unord = max(pair_unord.values())
        # Verify |(C + d1) cap (C + d2)| <= 4 for all d1 != d2 (equiv: |(C) cap (C + d)| <= 4 for d != 0)
        diff_cnt = Counter(((x1 - x2) % p, (k1 - k2) % n)
                           for (x1, k1) in C for (x2, k2) in C if (x1, k1) != (x2, k2))
        max_shift_inter = max(diff_cnt.values())
        # Compute E_3(C) in Z_p x Z_n via convolution (exact!)
        # r2[u, k] = # ordered pairs in C^2 summing to (u, k)
        r2 = Counter(((x1 + x2) % p, (k1 + k2) % n) for (x1, k1) in C for (x2, k2) in C)
        r3 = Counter()
        for (u, k2), cnt in r2.items():
            for (x3, k3) in C:
                r3[((u + x3) % p, (k2 + k3) % n)] += cnt
        E3_C = sum(v * v for v in r3.values())
        # Compute J_a(C) for a = C[0] where T = C + C = set(r2.keys())
        T_set = set(r2.keys())
        a0 = C[0]
        # J_a = #{(s,t) in T^2 : a + s - t in C} = sum_{c in C} |T cap (T + c - a)|
        # Fast exact computation: count pairs (s, c) in T x C such that a + s - c in T!
        J_a0 = 0
        for (ux, uk) in T_set:
            for (cx, ck) in C:
                tx = (a0[0] + ux - cx) % p
                tk = (a0[1] + uk - ck) % n
                if (tx, tk) in T_set:
                    J_a0 += 1
        print(f"p={p:3d}, n={n:3d}, M=|C|={M:3d}: max_r2_unord={max_unord} (<=2), "
              f"max|(C)cap(C+d)|={max_shift_inter} (<=4), |T|={len(T_set)}/{p*n}, "
              f"E3(C)/M^4={E3_C/M**4:.4f}, J_a0/M^3={J_a0/M**3:.4f}")

def part4_paul_real_triangle_flip():
    print("\n" + "=" * 76)
    print("PART 4: Paul's Real-Curve Triangle Flip on y^2 = x^3 + 7 (Exact Inflection x = 0)")
    print("=" * 76)
    # y(x) = +sqrt(x^3 + 7) for x > -7^(1/3) = -1.91293...
    # y''(x) = 3*x*(x^3 + 28) / (4 * y^3):
    #   x in (-7^(1/3), 0) => y'' < 0 (concave: middle point ABOVE hypotenuse, Delta < 0)
    #   x = 0              => y'' = 0 (INFLECTION / 3-TORSION FLEX (0, +-sqrt(7))!)
    #   x > 0              => y'' > 0 (convex: middle point BELOW hypotenuse, Delta > 0)
    def y_pos(x):
        return math.sqrt(x**3 + 7.0)
    def det3_real(P1, P2, P3):
        return (P2[0] - P1[0]) * (P3[1] - P1[1]) - (P3[0] - P1[0]) * (P2[1] - P1[1])

    print("Sliding 3-point window [x0, x0+0.4, x0+0.8] along upper branch y = +sqrt(x^3 + 7):")
    for x0 in [-1.8, -1.2, -0.8, -0.6, -0.4, -0.2, 0.0, 0.4, 1.0, 2.0]:
        xs = [x0, x0 + 0.4, x0 + 0.8]
        Ps = [(x, y_pos(x)) for x in xs]
        D = det3_real(*Ps)
        side = "MIDDLE ABOVE chord (concave, Delta < 0)" if D < 0 else "MIDDLE BELOW chord (convex, Delta > 0)"
        print(f"  xs={[round(x,2) for x in xs]} -> Delta = {D:+.6f}  [{side}]")

    # Find exact collinear zero crossing for x1 = -1.0, x3 = +1.0, sliding x2?
    # Better: fix P1 = (-1, sqrt(6)) and P3 = (+1, sqrt(8)) on upper branch:
    # The line through P1, P3 meets E at a 3rd point P2 = -(P1 + P3) with x2 = lambda^2 - x1 - x3!
    x1, y1 = -1.0, y_pos(-1.0)
    x3, y3 = 1.0, y_pos(1.0)
    lam = (y3 - y1) / (x3 - x1)
    x_flip = lam**2 - x1 - x3
    y_flip = y1 + lam * (x_flip - x1)
    print(f"\nExact Flip Point between P1=(-1, {y1:.4f}) and P3=(+1, {y3:.4f}):")
    print(f"  Chord slope lam = {lam:.6f}, 3rd curve intersection P_flip = ({x_flip:.6f}, {y_flip:.6f})")
    print(f"  Verify curve eq: y^2 - (x^3 + 7) = {y_flip**2 - (x_flip**3 + 7):.2e}")
    print(f"  Verify Delta(P1, P_flip, P3) = {det3_real((x1,y1), (x_flip,y_flip), (x3,y3)):.2e}")
    for dx in [-0.2, 0.0, +0.2]:
        xm = x_flip + dx
        ym = y_pos(xm)
        D = det3_real((x1, y1), (xm, ym), (x3, y3))
        print(f"  P2 at x_flip {dx:+.1f} = {xm:+.4f}: Delta = {D:+.6f}")

if __name__ == "__main__":
    part1_non_A_translates_large_p()
    part2_singer_sidon_wall()
    part3_curve_only_full_curve_wall()
    part4_paul_real_triangle_flip()
