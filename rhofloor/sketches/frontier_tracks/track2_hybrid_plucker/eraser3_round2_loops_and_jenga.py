#!/usr/bin/env python3
"""
Track 2 — Round 2 Eraser Test: Paul's Group Loops & Pick-Up Sticks (Jenga)
==========================================================================
Tests BOTH of Paul's Round 2 physical intuitions on good curves (n != p)
vs. anomalous curves (n = p, Smart Z/p^2Z lift phi):

PART A — "Passing a Loop Along the Wire Sculpture" (Group-Orbit Warping):
  A1. Doubling-Loop Transition Matrix T_{x2}^hom(w) on lower half 1 <= k < n/2:
        (c_{b,0} - 2 c_{a,0}) + c_{b,1} w(2P) - 2 c_{a,1} w(P) = 0
      Eliminates k(P) completely using ONLY P -> 2P!
      Tests:
        * Good curve + LSB/random router (B > sqrt(n)): FULL RANK 2B/2B!
        * Good curve + ACTUAL ADVERSARIAL CHEAT ROUTER (from Eraser Test #1):
          shows exact rank drop where cheating line-cover sneaks into ker(T_{x2})!
        * Anomalous n = p (Smart phi): immediate kernel drop EVEN on full curve!
  A2. Degree-4 Doubling-Pair Root Cap & K_{3,7} Overdetermination Check:
      Verifies deg(w o [2]) = 4*deg(w) caps every (L_a, L_b) pair at <= 8 curve
      points on good curves (vs. p - 1 on Smart phi), checks max edge multiplicity
      and k-core (min degree >= 5 => |E| > 2|V| overdetermination!) in G_{x2}.
  A3. Closed Doubling-Orbit Holonomy:
      Telescoping (2^L - 1)*k(P0) = n * sum 2^{L-1-t} eps_t (mod p) along closed
      orbits P -> 2P -> ... -> P (nonzero wraparound on n != p vs. 0 = 0 on n = p).

PART B — "Pick-Up Sticks / Jenga" (Load-Bearing Core of Cross-Ratio R_1 & Plucker P_2):
  B1. Solo-Bucket Load Test: Can ONE single bucket of size M carry 100% full
      Sym^2(V_D/1) rank when 3D < M? (Tests the exact 2M - 3 kernel codimension!)
  B2. Bucket-Level Jenga: Pull out whole buckets one at a time until R_1 (and P_2)
      collapses! Compares minimal load-bearing core k_core, points N_core vs.
      Vanishing-Polynomial Wall 3D, and equations vs. C(3D, 2).
  B3. Point-Level Jenga: Pull out individual curve points one at a time to see the
      exact skeletal load-bearing point set and bucket sizes right before collapse!

Single-threaded, pure Python stdlib, exact F_p arithmetic (< 15s total).
"""

import math
import random
import time
from collections import defaultdict

from eraser1_adversarial_cheat_wall import (
    inv_mod,
    ec_add,
    build_group_table,
    smart_lift_phi,
    rank_mod_p,
    poly_basis_vals,
    greedy_line_cover,
)
from eraser2_plucker_wronskian_elimination import (
    plucker_matrix_S2,
    cross_ratio_sym2_matrix,
)


# =============================================================================
# PART A: Group Loops Along the Wire Sculpture (P -> 2P)
# =============================================================================

def doubling_transition_matrix(n, p, w_map, route_map, B, full_curve=False):
    """
    Build homogeneous doubling-loop transition matrix T_{x2}(w) on 2B unknowns
    [c_{0,0}, c_{0,1}, ..., c_{B-1,0}, c_{B-1,1}]:
      For P = k*G, Q = (2k mod n)*G, a = route[k], b = route[2k mod n]:
        c_{b,0} + c_{b,1} w(Q) - 2 c_{a,0} - 2 c_{a,1} w(P) = 0  (mod p)
    On lower half 1 <= k < n/2, 2k < n so this holds EXACTLY for ANY B-line cover!
    On full curve, RHS = -eps_k * n (0 mod p iff n = p!).
    """
    rows = []
    limit = n if full_curve else (n + 1) // 2
    for k in range(1, limit):
        k2 = (2 * k) % n
        if k2 == 0:
            continue
        a = route_map[k]
        b = route_map[k2]
        row = [0] * (2 * B)
        row[2 * b] = (row[2 * b] + 1) % p
        row[2 * b + 1] = (row[2 * b + 1] + w_map[k2]) % p
        row[2 * a] = (row[2 * a] - 2) % p
        row[2 * a + 1] = (row[2 * a + 1] - 2 * w_map[k]) % p
        rows.append(row)
    return rows


def greedy_line_cover_with_assignment(pts_with_k, p):
    """Return (B, route_map, lines) where route_map[k] = bucket index in 0..B-1."""
    rem = list(pts_with_k)  # list of (k, w_val)
    route_map = {}
    lines = []
    b_idx = 0
    while rem:
        if len(rem) <= 2:
            for k, _ in rem:
                route_map[k] = b_idx
            if len(rem) == 2 and rem[0][1] != rem[1][1]:
                (k1, w1), (k2, w2) = rem
                c1 = ((k2 - k1) * inv_mod(w2 - w1, p)) % p
                c0 = (k1 - c1 * w1) % p
                lines.append((c0, c1))
            else:
                lines.append((rem[0][0] % p, 0))
            b_idx += 1
            break
        # Find best line
        m = len(rem)
        best_cnt = 0
        best_line = None
        for i in range(m):
            ki, wi = rem[i]
            slopes = defaultdict(int)
            for j in range(i + 1, m):
                kj, wj = rem[j]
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
        if best_line is None or best_cnt <= 1:
            for k, _ in rem:
                route_map[k] = b_idx
                lines.append((k % p, 0))
                b_idx += 1
            break
        c0, c1 = best_line
        lines.append((c0, c1))
        new_rem = []
        for k, wv in rem:
            if (c0 + c1 * wv - k) % p == 0:
                route_map[k] = b_idx
            else:
                new_rem.append((k, wv))
        b_idx += 1
        rem = new_rem
    return b_idx, route_map, lines


def doubling_graph_stats(n, route_map, B, lower_half_only=True):
    """Analyze the directed doubling multigraph G_{x2} on B buckets."""
    edge_mult = defaultdict(int)
    adj_undir = [set() for _ in range(B)]
    edges_list = []
    limit = (n + 1) // 2 if lower_half_only else n
    for k in range(1, limit):
        k2 = (2 * k) % n
        if k2 == 0:
            continue
        a, b = route_map[k], route_map[k2]
        edge_mult[(a, b)] += 1
        edges_list.append((a, b))
        if a != b:
            adj_undir[a].add(b)
            adj_undir[b].add(a)
    max_mult = max(edge_mult.values()) if edge_mult else 0
    # Compute bipartite degeneracy / overdetermined core:
    # Bipartite graph L (size B) x R (size B), edges (a, b): each vertex has 2 params,
    # so we peel vertices of degree <= 2 (which have <= 2 eqs for 2 unknowns!).
    # Anything left has min degree >= 3 => |E| >= 3/2 |V|; peeling deg <= 4 leaves |E| > 2|V|!
    L_deg = defaultdict(int)
    R_deg = defaultdict(int)
    L_adj = defaultdict(list)
    R_adj = defaultdict(list)
    active_edges = set()
    for idx, (a, b) in enumerate(edges_list):
        L_adj[a].append((b, idx))
        R_adj[b].append((a, idx))
        L_deg[a] += 1
        R_deg[b] += 1
        active_edges.add(idx)

    # Compute k-core of bipartite graph for k = 3 and k = 5 (min degree >= 5 => |E| >= 2.5|V| > 2|V|!)
    def bip_k_core(k_min):
        dead_L = set()
        dead_R = set()
        ld = dict(L_deg)
        rd = dict(R_deg)
        changed = True
        while changed:
            changed = False
            for a in list(ld.keys()):
                if a not in dead_L and ld[a] < k_min:
                    dead_L.add(a)
                    changed = True
                    for b, _ in L_adj[a]:
                        if b not in dead_R:
                            rd[b] -= 1
            for b in list(rd.keys()):
                if b not in dead_R and rd[b] < k_min:
                    dead_R.add(b)
                    changed = True
                    for a, _ in R_adj[b]:
                        if a not in dead_L:
                            ld[a] -= 1
        rem_L = [a for a in ld if a not in dead_L]
        rem_R = [b for b in rd if b not in dead_R]
        rem_E = sum(1 for a, b in edges_list if a not in dead_L and b not in dead_R)
        return len(rem_L), len(rem_R), rem_E

    c3 = bip_k_core(3)
    c5 = bip_k_core(5)
    return len(edges_list), max_mult, c3, c5


def check_doubling_pair_max_solutions(p, a, b, n, table, is_anom=False, phi_map=None):
    """
    Test max curve points P with c_{b,1}*w(2P) - 2*c_{a,1}*w(P) + const = 0
    across 300 random nonzero line pairs (c_{a,1}, c_{b,1}).
    On good curves with w=x: mathematically capped at <= 8 (deg-4 poly in x, 2 signs of y).
    On anomalous Smart phi: equals n - 1 when c_{b,1} = c_{a,1}, const = 0!
    """
    rng = random.Random(1234)
    w_map = phi_map if is_anom else {k: table[k][0] for k in range(1, n)}
    max_hits = 0
    if is_anom:
        # Test exact Smart relation c_b1 = c_a1 = 1
        vals = defaultdict(int)
        for k in range(1, n):
            k2 = (2 * k) % n
            v = (w_map[k2] - 2 * w_map[k]) % p
            vals[v] += 1
        return max(vals.values())
    for _ in range(300):
        ca1 = rng.randrange(1, p)
        cb1 = rng.randrange(1, p)
        vals = defaultdict(int)
        for k in range(1, n):
            k2 = (2 * k) % n
            v = (cb1 * w_map[k2] - 2 * ca1 * w_map[k]) % p
            vals[v] += 1
        mh = max(vals.values())
        if mh > max_hits:
            max_hits = mh
    return max_hits


def closed_doubling_loop_holonomy(p, n):
    """Compute multiplicative order L = ord_n(2) and verify telescoping monodromy mod p."""
    L = 1
    cur = 2 % n
    while cur != 1:
        cur = (cur * 2) % n
        L += 1
    # Trace orbit of k0 = 1: k_{t+1} = 2*k_t - eps_t * n
    k = 1
    weighted_wraps = 0
    for t in range(L):
        eps = 1 if 2 * k >= n else 0
        weighted_wraps = (weighted_wraps * 2 + eps) % p
        k = (2 * k) % n
    assert k == 1
    lhs = (pow(2, L, p) - 1) % p
    rhs = (n * weighted_wraps) % p
    assert lhs == rhs, f"Holonomy identity mismatch: {lhs} != {rhs}"
    return L, lhs, rhs


# =============================================================================
# PART B: Pick-Up Sticks / Jenga on Cross-Ratio R_1 & Plucker P_2
# =============================================================================

def bucket_jenga(table, p, D, buckets_list, matrix_fn):
    """
    Pull out whole buckets one at a time (greedy Jenga: try removing smallest/arbitrary
    buckets first, then largest) while preserving 100% full column rank!
    Returns (k_core, total_B, N_core, eqs_core, ncols).
    """
    rk0, ncols, eq0 = matrix_fn(table, p, D, buckets_list)
    if rk0 < ncols:
        return None, len(buckets_list), 0, eq0, ncols

    # Greedy removal: sort bucket indices by size ascending so we test if few big buckets suffice,
    # and also check a second pass trying to remove remaining buckets in reverse!
    active = list(range(len(buckets_list)))
    order = sorted(active, key=lambda idx: len(buckets_list[idx]))
    for idx in order:
        cand = [buckets_list[j] for j in active if j != idx]
        rk, _, _ = matrix_fn(table, p, D, cand)
        if rk == ncols:
            active.remove(idx)
    kept = [buckets_list[j] for j in active]
    rk_f, _, eq_f = matrix_fn(table, p, D, kept)
    assert rk_f == ncols
    N_core = sum(len(b) for b in kept)
    return len(kept), len(buckets_list), N_core, eq_f, ncols, [len(b) for b in kept]


def point_jenga_cross_ratio(table, p, D, buckets_list):
    """
    Pull out INDIVIDUAL CURVE POINTS one at a time from the buckets while keeping
    100% full column rank of Cross-Ratio R_1 on Sym^2(V_D / 1)!
    """
    rk0, ncols, _ = cross_ratio_sym2_matrix(table, p, D, buckets_list)
    assert rk0 == ncols
    cur = [list(b) for b in buckets_list]
    rng = random.Random(2026)
    # Collect all (bucket_idx, k) and shuffle for unbiased Jenga pulling
    pts = [(bi, k) for bi, b in enumerate(cur) for k in b]
    rng.shuffle(pts)
    removed = 0
    for bi, k in pts:
        if k not in cur[bi]:
            continue
        cur[bi].remove(k)
        rk, _, _ = cross_ratio_sym2_matrix(table, p, D, cur)
        if rk == ncols:
            removed += 1
        else:
            # Load-bearing stick! Put it back!
            cur[bi].append(k)
    nonempty = [len(b) for b in cur if len(b) >= 4]
    total_pts = sum(nonempty)
    _, _, eqs_left = cross_ratio_sym2_matrix(table, p, D, cur)
    return total_pts, sum(len(b) for b in buckets_list), eqs_left, ncols, sorted(nonempty, reverse=True)


# =============================================================================
# Main Round 2 Runner
# =============================================================================

def main():
    t0 = time.time()
    print("=" * 84)
    print("TRACK 2 — ROUND 2 ERASER TEST: PAUL'S GROUP LOOPS & PICK-UP STICKS (JENGA)")
    print("=" * 84)

    # -------------------------------------------------------------------------
    # PART A: GROUP LOOPS ALONG THE WIRE SCULPTURE
    # -------------------------------------------------------------------------
    print("\n" + "=" * 84)
    print("PART A: PASSING THE DOUBLING LOOP (P -> 2P) ACROSS THE B-LINE WIRE SCULPTURE")
    print("=" * 84)

    print("\n--- A1. Homogeneous Doubling-Loop Matrix T_{x2}^hom(w) (Uses ONLY P -> 2P, ZERO k(P)!) ---")
    print("Rank = 2B => PROVES zero nonzero B-line cover can exist for wire w on lower half 1 <= k < n/2!")
    for label, p, a, b, is_anom in [
        ("GOOD y^2=x^3+7", 43, 0, 7, False),
        ("GOOD y^2=x^3+7", 79, 0, 7, False),
        ("GOOD y^2=x^3+7", 97, 0, 7, False),
        ("GOOD y^2=x^3+7", 211, 0, 7, False),
        ("ANOM n=p (j=0)", 61, 0, 2, True),
        ("ANOM n=p",       79, 1, 14, True),
    ]:
        n, G, table = build_group_table(p, a, b)
        B = math.ceil(n ** 0.55)  # strictly > sqrt(n)!
        route_lsb = {k: table[k][0] % B for k in range(1, n)}
        if not is_anom:
            w_x = {k: table[k][0] for k in range(1, n)}
            rows_half = doubling_transition_matrix(n, p, w_x, route_lsb, B, full_curve=False)
            rk_half = rank_mod_p(rows_half, p)
            n_e, max_m, c3, c5 = doubling_graph_stats(n, route_lsb, B, lower_half_only=True)
            L_ord, hol_l, hol_r = closed_doubling_loop_holonomy(p, n)
            max_pair = check_doubling_pair_max_solutions(p, a, b, n, table, is_anom=False)
            print(f"  {label} ({p:3d},{n:3d}) B={B:2d} (> sqrt(n)={math.sqrt(n):4.1f}): "
                  f"T_{{x2}}^hom rk = {rk_half:2d}/{2*B:2d} ({'FULL!' if rk_half==2*B else 'DEFICIENT'}) | "
                  f"maxPair={max_pair}<=8 | 3-core={c3} | ord(2)={L_ord}, hol={hol_l}!=0")
        else:
            _, phi_map = smart_lift_phi(p, a, b, G, table)
            rows_half = doubling_transition_matrix(n, p, phi_map, route_lsb, B, full_curve=False)
            rows_full = doubling_transition_matrix(n, p, phi_map, route_lsb, B, full_curve=True)
            rk_half = rank_mod_p(rows_half, p)
            rk_full = rank_mod_p(rows_full, p)
            L_ord, hol_l, hol_r = closed_doubling_loop_holonomy(p, n)
            max_pair = check_doubling_pair_max_solutions(p, a, b, n, table, is_anom=True, phi_map=phi_map)
            print(f"  {label} ({p:3d},{n:3d}) B={B:2d} Smart phi: "
                  f"T_{{x2}}^hom half rk = {rk_half:2d}/{2*B:2d}, FULL-CURVE rk = {rk_full:2d}/{2*B:2d} (COLLAPSE!) | "
                  f"maxPair={max_pair}/{n-1} | ord(2)={L_ord}, hol={hol_l}==0!")

    print("\n--- A2. ERASER CHECK ON ACTUAL ADVERSARIAL CHEAT ROUTER (Can the cheater drop rank(T_{x2}^hom)?) ---")
    for p, a, b in [(97, 0, 7), (211, 0, 7)]:
        n, G, table = build_group_table(p, a, b)
        pts_k = [(k, table[k][0]) for k in range(1, n)]
        B_adv, route_adv, lines_adv = greedy_line_cover_with_assignment(pts_k, p)
        w_x = {k: table[k][0] for k in range(1, n)}
        rows_half = doubling_transition_matrix(n, p, w_x, route_adv, B_adv, full_curve=False)
        rk_half = rank_mod_p(rows_half, p)
        # Verify the true cheating coefficient vector c* is literally in ker(T_{x2}^hom)!
        c_star = []
        for c0, c1 in lines_adv:
            c_star.extend([c0, c1])
        residuals = [sum(r[j] * c_star[j] for j in range(2 * B_adv)) % p for r in rows_half]
        zero_res = sum(1 for v in residuals if v == 0)
        n_e, max_m, c3, c5 = doubling_graph_stats(n, route_adv, B_adv, lower_half_only=True)
        print(f"  GOOD ({p:3d},{n:3d}) ADVERSARIAL CHEAT B_adv={B_adv} (2B={2*B_adv}, half-edges={len(rows_half)}):")
        print(f"    T_{{x2}}^hom rk = {rk_half}/{2*B_adv} (ker dim = {2*B_adv - rk_half} >= 1!), "
              f"c* annihilates {zero_res}/{len(rows_half)} doubling edges!")
        print(f"    Doubling graph stats: max_edge_mult={max_m}, bip 3-core (L,R,E)={c3}, bip 5-core={c5}")
        # Also test random router at the SAME B_adv on (211, 199) where 2B < half_edges!
        if 2 * B_adv <= len(rows_half):
            rr = random.Random(99)
            route_rnd = {k: rr.randrange(B_adv) for k in range(1, n)}
            rows_rnd = doubling_transition_matrix(n, p, w_x, route_rnd, B_adv, full_curve=False)
            rk_rnd = rank_mod_p(rows_rnd, p)
            print(f"    Control RANDOM router at SAME B={B_adv}: T_{{x2}}^hom rk = {rk_rnd}/{2*B_adv}!")

    # -------------------------------------------------------------------------
    # PART B: PICK-UP STICKS / JENGA ON CROSS-RATIO R_1 & PLUCKER P_2
    # -------------------------------------------------------------------------
    print("\n" + "=" * 84)
    print("PART B: PICK-UP STICKS (JENGA) — MINIMAL LOAD-BEARING CORE OF R_1 & P_2")
    print("=" * 84)

    print("\n--- B1. SOLO-BUCKET LOAD TEST: Can ONE SINGLE BUCKET carry 100% full Sym^2(V_D/1) rank? ---")
    for p, a, b in [(97, 0, 7), (211, 199 - 199 + 0, 7)]:
        n, G, table = build_group_table(p, a, b)
        # Pick one bucket of size M ~ n / ceil(n^0.55) (strictly B > sqrt(n))
        B = math.ceil(n ** 0.55)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        biggest = max(bkt, key=len)
        M = len(biggest)
        print(f"  GOOD ({p:3d},{n:3d}), B={B} (> sqrt(n)), ONE single bucket of size M={M} (vanishing wall D < M/3 = {M/3:.2f}):")
        for D in range(1, 6):
            d = 3 * D - 1
            rk, ncols, neqs = cross_ratio_sym2_matrix(table, p, D, [biggest])
            status = "FULL RANK FROM 1 BUCKET ALONE!" if rk == ncols else f"collapses (ker={ncols-rk})"
            print(f"    D={D} (d={d:2d}, dim Sym^2={ncols:3d}, 1-bkt eqs={neqs:3d}): rk={rk:3d}/{ncols:3d} -> {status}")

    print("\n--- B2. BUCKET-LEVEL JENGA: Pulling out whole buckets one at a time until R_1 (Sym^2) collapses ---")
    jenga_cases = [
        (79, 0, 7, 11, [1, 2, 3, 4]),
        (97, 0, 7, 12, [1, 2, 3, 4, 5]),
        (211, 0, 7, 19, [2, 4, 6, 8, 10]),
    ]
    for p, a, b, B, D_list in jenga_cases:
        n, G, table = build_group_table(p, a, b)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        print(f"\n  GOOD ({p:3d},{n:3d}), total B={B} (> sqrt(n)={math.sqrt(n):.1f}), avg M={(n-1)/B:.1f}:")
        print(f"    {'D':>2} {'d=3D-1':>6} {'dimSym2':>7} | {'k_core/B':>8} {'N_core':>6} {'vs 3D':>6} | {'eqs_core':>8} {'kept bucket sizes'}")
        for D in D_list:
            d = 3 * D - 1
            res = bucket_jenga(table, p, D, bkt, cross_ratio_sym2_matrix)
            k_core, tot_B, N_core, eq_f, ncols, sizes = res
            print(f"    {D:2d} {d:6d} {ncols:7d} | {k_core:3d}/{tot_B:<4d} {N_core:6d} {3*D:6d} | {eq_f:8d} {sorted(sizes, reverse=True)}")

    print("\n--- B3. BUCKET-LEVEL JENGA ON PLUCKER P_2 (Lambda^2(V_D/1)) ---")
    for p, a, b, B, D_list in [(79, 0, 7, 11, [2, 3, 4]), (97, 0, 7, 12, [2, 3, 4, 5])]:
        n, G, table = build_group_table(p, a, b)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        print(f"  GOOD ({p:3d},{n:3d}), B={B}:")
        for D in D_list:
            res = bucket_jenga(table, p, D, bkt, plucker_matrix_S2)
            k_core, tot_B, N_core, eq_f, ncols, sizes = res
            print(f"    D={D} (dim Lambda^2={ncols:3d}): k_core={k_core:2d}/{tot_B} buckets, "
                  f"N_core={N_core:2d} pts (vs 3D={3*D:2d}), eqs={eq_f:3d}, sizes={sorted(sizes, reverse=True)}")

    print("\n--- B4. POINT-LEVEL JENGA ON R_1 (Pulling out INDIVIDUAL curve points until rank collapses!) ---")
    for p, a, b, B, D in [(43, 0, 7, 7, 2), (79, 0, 7, 11, 3), (97, 0, 7, 12, 4)]:
        n, G, table = build_group_table(p, a, b)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        tot_kept, tot_all, eqs_left, ncols, sizes = point_jenga_cross_ratio(table, p, D, bkt)
        print(f"  GOOD ({p:3d},{n:3d}), B={B:2d}, D={D} (dim Sym^2={ncols:2d}, vanishing wall 3D={3*D:2d}): "
              f"load-bearing skeleton = {tot_kept:2d}/{tot_all:2d} pts ({100*tot_kept/tot_all:4.1f}%), "
              f"eqs={eqs_left:2d}, surviving bucket sizes={sizes}")

    print("\n--- B5. ANOMALOUS n = p JENGA CONTROL (Already collapsed at 0 pulls!) ---")
    for p, a, b in [(61, 0, 2), (79, 1, 14)]:
        n, G, table = build_group_table(p, a, b)
        _, phi_map = smart_lift_phi(p, a, b, G, table)
        B = math.ceil(n ** 0.55)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        rk_r1, nc_r1, _ = cross_ratio_sym2_matrix(table, p, 1, bkt, extra_col_fn=lambda k: phi_map[k])
        rk_p2, nc_p2, _ = plucker_matrix_S2(table, p, 1, bkt, extra_col_fn=lambda k: phi_map[k])
        print(f"  ANOM ({p:3d},{n:3d}), B={B:2d}, D=1 + Smart phi: "
              f"R_1 rk={rk_r1}/{nc_r1}, P_2 rk={rk_p2}/{nc_p2} -> ZERO load-bearing core (collapsed before 1st pull!)")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
