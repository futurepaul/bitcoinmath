#!/usr/bin/env python3
"""
Track 2 — Eraser Test #2: Per-Bucket-Coefficient-Free Elimination Laws
======================================================================
Tests FOUR distinct elimination laws that vanish INDEPENDENTLY of all per-bucket
coefficients c^(b) on clean prime-order good curves (n != p) vs. matched
anomalous curves (n = p, Smart Z/p^2Z lift phi):

Law A (Local Discrete-Derivative / Casoratian Wronskian along Q -> Q + Delta):
  - S = 1: D_Delta^2 f(Q) = f(Q + 2D) - 2 f(Q + D) + f(Q) = 0
  - S = 2: W_Delta^(2)(f1, f2)(Q) = det([[D^2 f1, D^2 f2], [D^3 f1, D^3 f2]]) = 0
  - S = 3: W_Delta^(3)(f1, f2, f3)(Q) = det([D^{i+1} f_j]) = 0
  Also measures the exact AP hit-rate Fence (~ n / B^{S+1}) for B > sqrt(n).

Law B (NEW! Local Discrete Schwarzian Derivative for S = 1 Projective Rational / Mobius):
  - S_Delta(w)(Q) = 3*(w(Q)-w(Q+2D))*(w(Q+D)-w(Q+3D)) - 4*(w(Q)-w(Q+3D))*(w(Q+D)-w(Q+2D)) = 0
  - Independent of Mobius params (c0, a1, d0, b1), independent of Delta & k(Q)!
  - Vanishes IDENTICALLY on Smart phi AND Mobius-warped Smart (3*phi+5)/(2*phi+7)!

Law C (Global Exterior Plucker / Koszul Linearization P_S * omega = 0 on Lambda^S(V_D/1)):
  - Zero shift-collisions required! Tests full column rank at B > sqrt(n) for S = 1, 2
    on good curves vs. immediate D = 1 kernel drop on Smart n = p.

Law D (NEW! Global Cross-Ratio Sym^2(V_D/1) Linearization R_1 * (w o w) = 0 for S = 1 Mobius):
  - Eliminates ALL 3B projective rational (Mobius) bucket parameters simultaneously with
    ZERO shift-collisions!
  - Tests exact rank of R_1 on Sym^2(V_D/1) vs. dim C(d+1, 2) on good curves (n != p)
    vs. Smart n = p (where phi o phi sits in ker(R_1) at D = 1!), AND tests exact
    per-bucket independent equation count as a function of bucket size M_b!

Single-threaded, pure Python stdlib, exact F_p arithmetic (< 15s total).
"""

import math
import random
import time
from itertools import combinations

# Import exact EC & Smart helpers from eraser1
from eraser1_adversarial_cheat_wall import (
    inv_mod,
    ec_add,
    build_group_table,
    smart_lift_phi,
    rank_mod_p,
    poly_basis_vals,
)


def det_mod_p(mat, p):
    m = len(mat)
    M = [[v % p for v in row] for row in mat]
    det = 1
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % p
        pv = M[col][col]
        det = (det * pv) % p
        inv_pv = inv_mod(pv, p)
        for r in range(col + 1, m):
            if M[r][col] != 0:
                fac = (M[r][col] * inv_pv) % p
                for c in range(col, m):
                    M[r][c] = (M[r][c] - fac * M[col][c]) % p
    return det % p


# =============================================================================
# LAW A & LAW B: Discrete Wronskian (Casoratian) & Discrete Schwarzian
# =============================================================================

def finite_diff(vals, order, p):
    """m-th forward difference sum_{j=0}^m (-1)^{m-j} C(m, j) vals[j] mod p."""
    cur = [v % p for v in vals[: order + 1]]
    for _ in range(order):
        cur = [(cur[i + 1] - cur[i]) % p for i in range(len(cur) - 1)]
    return cur[0]


def test_wronskian_and_schwarzian(p, a, b, is_anom=False):
    n, G, table = build_group_table(p, a, b)
    phi_map = None
    if is_anom:
        assert n == p
        _, phi_map = smart_lift_phi(p, a, b, G, table)

    # Wire evaluators: maps k in {1..n-1} -> value in F_p (or None if pole)
    def eval_wires(kind, k):
        x, y = table[k]
        if kind == "poly_S1_[x]":
            return [x]
        elif kind == "rat_S1_[(x+1)/(y+2)]":
            den = (y + 2) % p
            return None if den == 0 else [((x + 1) * inv_mod(den, p)) % p]
        elif kind == "poly_S2_[x,y]":
            return [x, y]
        elif kind == "rat_S2_[x/(y+1),y/(x+2)]":
            d1, d2 = (y + 1) % p, (x + 2) % p
            if d1 == 0 or d2 == 0:
                return None
            return [(x * inv_mod(d1, p)) % p, (y * inv_mod(d2, p)) % p]
        elif kind == "poly_S3_[x,y,x2]":
            return [x, y, (x * x) % p]
        elif kind == "smart_S1_[phi]":
            return [phi_map[k]]
        elif kind == "smart_S1_mobius[(3phi+5)/(2phi+7)]":
            u = phi_map[k]
            den = (2 * u + 7) % p
            return None if den == 0 else [((3 * u + 5) * inv_mod(den, p)) % p]
        elif kind == "smart_S2_[phi,x]":
            return [phi_map[k], x]
        elif kind == "smart_S3_[phi,x,y]":
            return [phi_map[k], x, y]
        raise ValueError(kind)

    delta = 1  # shift Q -> Q + 1*G (any nonzero delta works identically since n is prime)

    if not is_anom:
        wron_kinds = [
            ("poly_S1_[x]", 1),
            ("rat_S1_[(x+1)/(y+2)]", 1),
            ("poly_S2_[x,y]", 2),
            ("rat_S2_[x/(y+1),y/(x+2)]", 2),
            ("poly_S3_[x,y,x2]", 3),
        ]
        schw_kinds = ["poly_S1_[x]", "rat_S1_[(x+1)/(y+2)]"]
    else:
        wron_kinds = [
            ("smart_S1_[phi]", 1),
            ("smart_S2_[phi,x]", 2),
            ("smart_S3_[phi,x,y]", 3),
            ("poly_S1_[x]", 1),
        ]
        schw_kinds = ["smart_S1_[phi]", "smart_S1_mobius[(3phi+5)/(2phi+7)]", "poly_S1_[x]"]

    wron_res = []
    for kind, S in wron_kinds:
        zeros = 0
        valid = 0
        # Need Q, Q+d, ..., Q+(S+1)d all affine (avoiding O)
        for k in range(1, n):
            ks = [(k + t * delta) % n for t in range(S + 2)]
            if 0 in ks:
                continue
            vecs = [eval_wires(kind, kt) for kt in ks]
            if any(v is None for v in vecs):
                continue
            valid += 1
            # Build S x S Casoratian matrix: M[r][c] = D^{r+2} f_c(Q), r = 0..S-1
            mat = []
            for r in range(S):
                row = []
                for c in range(S):
                    seq = [vecs[t][c] for t in range(S + 2)]
                    row.append(finite_diff(seq, r + 2, p))
                mat.append(row)
            if det_mod_p(mat, p) == 0:
                zeros += 1
        wron_res.append((kind, S, zeros, valid))

    schw_res = []
    for kind in schw_kinds:
        zeros = 0
        valid = 0
        for k in range(1, n):
            ks = [(k + t * delta) % n for t in range(4)]
            if 0 in ks:
                continue
            vecs = [eval_wires(kind, kt) for kt in ks]
            if any(v is None for v in vecs):
                continue
            valid += 1
            w0, w1, w2, w3 = [v[0] for v in vecs]
            # Discrete Schwarzian: 3*(w0 - w2)*(w1 - w3) - 4*(w0 - w3)*(w1 - w2) == 0 mod p
            val = (3 * (w0 - w2) * (w1 - w3) - 4 * (w0 - w3) * (w1 - w2)) % p
            if val == 0:
                zeros += 1
        schw_res.append((kind, zeros, valid))

    return n, wron_res, schw_res


def ap_hit_rate_fence(p, a, b, B):
    """Measure max arithmetic-progression hits Q, Q+d, ..., Q+(S+1)d in same bucket for B > sqrt(n)."""
    n, G, table = build_group_table(p, a, b)
    # Balanced LSB(x) router
    route = {k: table[k][0] % B for k in range(1, n)}
    res = {}
    for S in [0, 1, 2]:
        length = S + 2
        max_hits = 0
        total_hits = 0
        for d in range(1, n):
            hits = 0
            for k in range(1, n):
                ks = [(k + t * d) % n for t in range(length)]
                if 0 in ks:
                    continue
                b0 = route[ks[0]]
                if all(route[kt] == b0 for kt in ks[1:]):
                    hits += 1
            total_hits += hits
            if hits > max_hits:
                max_hits = hits
        res[S] = (max_hits, total_hits / (n - 1), (n - 1) / (B ** (S + 1)))
    return n, res


# =============================================================================
# LAW C: Global Exterior Plucker P_S on Lambda^S(V_D / 1)
# =============================================================================

def plucker_matrix_S2(table, p, D, buckets_list, extra_col_fn=None):
    """
    Build Koszul-basis global Plucker linear system P_2 * omega = 0 on Lambda^2(V_D / 1).
    Each 4-tuple (k0, k1, k2, k3) in bucket b gives:
      det([ [dv1_a, dv1_b, dk1], [dv2_a, dv2_b, dk2], [dv3_a, dv3_b, dk3] ]) = 0
    which is LINEAR in omega_{a,b} = w1_a w2_b - w1_b w2_a (a < b)!
    """
    basis_map = {}
    for k, (x, y) in table.items():
        v = poly_basis_vals(x, y, D, p)
        if extra_col_fn is not None:
            v = [extra_col_fn(k)] + v
        basis_map[k] = v
    d = len(next(iter(basis_map.values())))
    pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
    ncols = len(pairs)

    eqs = []
    for bkt in buckets_list:
        m = len(bkt)
        if m < 4:
            continue
        k0 = bkt[0]
        v0 = basis_map[k0]
        dvs = [[(basis_map[kt][c] - v0[c]) % p for c in range(d)] for kt in bkt[1:]]
        dks = [(kt - k0) % p for kt in bkt[1:]]
        # Koszul basis of 3-subsets of {0..m-2}: fix index 0 (gives C(m-2, 2) independent rows!)
        # Wait: fixing one anchor i0 = 0 and taking all pairs 1 <= i1 < i2 <= m-2 gives C(m-2, 2) rows!
        for i1 in range(1, m - 1):
            for i2 in range(i1 + 1, m - 1):
                u0, u1, u2 = dvs[0], dvs[i1], dvs[i2]
                c0, c1, c2 = dks[0], dks[i1], dks[i2]
                # Coefficient of omega_{a,b} in det([[u0_a, u0_b, c0], [u1_a, u1_b, c1], [u2_a, u2_b, c2]]):
                # = c0*(u1_a*u2_b - u1_b*u2_a) - c1*(u0_a*u2_b - u0_b*u2_a) + c2*(u0_a*u1_b - u0_b*u1_a)
                row = []
                for a_idx, b_idx in pairs:
                    val = (
                        c0 * (u1[a_idx] * u2[b_idx] - u1[b_idx] * u2[a_idx])
                        - c1 * (u0[a_idx] * u2[b_idx] - u0[b_idx] * u2[a_idx])
                        + c2 * (u0[a_idx] * u1[b_idx] - u0[b_idx] * u1[a_idx])
                    ) % p
                    row.append(val)
                eqs.append(row)
    rk = rank_mod_p(eqs, p)
    return rk, ncols, len(eqs)


# =============================================================================
# LAW D (BRAND NEW!): Global Cross-Ratio Sym^2(V_D / 1) Linearization for S = 1 Mobius
# =============================================================================

def cross_ratio_sym2_matrix(table, p, D, buckets_list, extra_col_fn=None):
    """
    For S = 1 projective rational (Mobius) combiners k(P) = (c0 + a1*w(P))/(d0 + b1*w(P)),
    EVERY 4-tuple (k1, k2, k3, k4) in bucket b obeys:
      (k1 - k4)(k2 - k3)(w1 - w3)(w2 - w4) - (k1 - k3)(k2 - k4)(w1 - w4)(w2 - w3) = 0 (mod p).
    Writing w = sum_{a} alpha_a e_a (mod constants), this is EXACTLY LINEAR in the
    symmetric square z_{a,b} = alpha_a * alpha_b in Sym^2(V_D / 1) (dim = d*(d+1)/2)!
    """
    basis_map = {}
    for k, (x, y) in table.items():
        v = poly_basis_vals(x, y, D, p)
        if extra_col_fn is not None:
            v = [extra_col_fn(k)] + v
        basis_map[k] = v
    d = len(next(iter(basis_map.values())))
    sym_pairs = [(a, b) for a in range(d) for b in range(a, d)]
    ncols = len(sym_pairs)

    eqs = []
    for bkt in buckets_list:
        m = len(bkt)
        if m < 4:
            continue
        # Fix 2 anchors k1 = bkt[0], k2 = bkt[1] and vary ALL pairs (k3, k4) among bkt[2:]
        # (Wait: let's also check if fixing 1 anchor or taking all pairs gives more rank!)
        k1, k2 = bkt[0], bkt[1]
        v1, v2 = basis_map[k1], basis_map[k2]
        for idx3 in range(2, m):
            k3 = bkt[idx3]
            v3 = basis_map[k3]
            u13 = [(v1[c] - v3[c]) % p for c in range(d)]
            u23 = [(v2[c] - v3[c]) % p for c in range(d)]
            dk13 = (k1 - k3) % p
            dk23 = (k2 - k3) % p
            for idx4 in range(idx3 + 1, m):
                k4 = bkt[idx4]
                v4 = basis_map[k4]
                u14 = [(v1[c] - v4[c]) % p for c in range(d)]
                u24 = [(v2[c] - v4[c]) % p for c in range(d)]
                cA = (((k1 - k4) % p) * dk23) % p
                cB = (dk13 * ((k2 - k4) % p)) % p
                # Equation: cA * (u13 . alpha)(u24 . alpha) - cB * (u14 . alpha)(u23 . alpha) = 0
                row = []
                for a_idx, b_idx in sym_pairs:
                    if a_idx == b_idx:
                        val = (cA * u13[a_idx] * u24[a_idx] - cB * u14[a_idx] * u23[a_idx]) % p
                    else:
                        val = (
                            cA * (u13[a_idx] * u24[b_idx] + u13[b_idx] * u24[a_idx])
                            - cB * (u14[a_idx] * u23[b_idx] + u14[b_idx] * u23[a_idx])
                        ) % p
                    row.append(val)
                eqs.append(row)
    rk = rank_mod_p(eqs, p)
    return rk, ncols, len(eqs)


def check_single_bucket_sym2_rank(p, M_vals):
    """Verify exact rank contributed by ONE bucket of size M to Sym^2(F_p^{M-1})!"""
    # Use generic curve points from (p=97, n=79) with basis of dim M-1 (free coordinates)
    results = []
    rng = random.Random(77)
    for M in M_vals:
        ks = rng.sample(range(1, p), M)
        # Coordinates of w_i - w_0 are free variables u_1, ..., u_{M-1} (dim d = M-1)
        d = M - 1
        sym_pairs = [(a, b) for a in range(d) for b in range(a, d)]
        # Basis vector for point 0 is 0; for point t >= 1 is e_{t-1}
        vecs = [[0] * d] + [[1 if c == t - 1 else 0 for c in range(d)] for t in range(1, M)]
        eqs = []
        # Test ALL 4-tuples vs. 2-anchor 4-tuples
        for i1, i2, i3, i4 in combinations(range(M), 4):
            k1, k2, k3, k4 = ks[i1], ks[i2], ks[i3], ks[i4]
            v1, v2, v3, v4 = vecs[i1], vecs[i2], vecs[i3], vecs[i4]
            u13 = [(v1[c] - v3[c]) % p for c in range(d)]
            u24 = [(v2[c] - v4[c]) % p for c in range(d)]
            u14 = [(v1[c] - v4[c]) % p for c in range(d)]
            u23 = [(v2[c] - v3[c]) % p for c in range(d)]
            cA = ((k1 - k4) * (k2 - k3)) % p
            cB = ((k1 - k3) * (k2 - k4)) % p
            row = []
            for a_idx, b_idx in sym_pairs:
                if a_idx == b_idx:
                    val = (cA * u13[a_idx] * u24[a_idx] - cB * u14[a_idx] * u23[a_idx]) % p
                else:
                    val = (
                        cA * (u13[a_idx] * u24[b_idx] + u13[b_idx] * u24[a_idx])
                        - cB * (u14[a_idx] * u23[b_idx] + u14[b_idx] * u23[a_idx])
                    ) % p
                row.append(val)
            eqs.append(row)
        rk = rank_mod_p(eqs, p)
        results.append((M, rk, math.comb(M - 2, 2), d * (d + 1) // 2))
    return results


# =============================================================================
# Main Eraser Test #2 Runner
# =============================================================================

def main():
    t0 = time.time()
    print("=" * 82)
    print("TRACK 2 — ERASER TEST #2: PLUCKER, WRONSKIAN, SCHWARZIAN & CROSS-RATIO ELIMINATION")
    print("=" * 82)

    print("\n--- LAW A & LAW B: DISCRETE WRONSKIAN W_Delta^(S) & DISCRETE SCHWARZIAN S_Delta ---")
    print("(Completely independent of per-bucket coefficients c^(b), delta, and k(Q)!)")
    for label, p, a, b, is_anom in [
        ("GOOD y^2=x^3+7", 43, 0, 7, False),
        ("GOOD y^2=x^3+7", 79, 0, 7, False),
        ("GOOD y^2=x^3+7", 97, 0, 7, False),
        ("GOOD y^2=x^3+7", 211, 0, 7, False),
        ("ANOM n=p (j=0)", 61, 0, 2, True),
        ("ANOM n=p",       79, 1, 14, True),
    ]:
        n, wron_res, schw_res = test_wronskian_and_schwarzian(p, a, b, is_anom=is_anom)
        print(f"\n  [{label}  p={p}, n={n}]")
        print("    Discrete Wronskian W_Delta^(S) zeros / valid:")
        for kind, S, z, v in wron_res:
            tag = "IDENTICALLY ZERO!" if z == v else f"nonzero ({100*z/v:5.2f}% zeros)"
            print(f"      S={S} {kind:<34} -> {z:3d}/{v:3d}  [{tag}]")
        print("    Discrete Schwarzian S_Delta (S=1 Mobius eliminant) zeros / valid:")
        for kind, z, v in schw_res:
            tag = "IDENTICALLY ZERO!" if z == v else f"nonzero ({100*z/v:5.2f}% zeros)"
            print(f"      S=1 {kind:<34} -> {z:3d}/{v:3d}  [{tag}]")

    print("\n--- FENCE CHECK FOR LAWS A & B: SAME-BUCKET ARITHMETIC-PROGRESSION HITS AT B > sqrt(n) ---")
    for p, a, b in [(79, 0, 7), (97, 0, 7), (211, 0, 7)]:
        n_est = {79: 67, 97: 79, 211: 199}[p]
        B = math.ceil(n_est ** 0.6)
        n, res = ap_hit_rate_fence(p, a, b, B)
        print(f"  Good ({p:3d}, {n:3d}), B={B:2d} (> sqrt(n)={math.sqrt(n):.1f}): "
              f"S=0 max={res[0][0]:2d} (avg={res[0][1]:.2f}, n/B={res[0][2]:.2f}) | "
              f"S=1 max={res[1][0]:2d} (avg={res[1][1]:.2f}, n/B^2={res[1][2]:.2f}) | "
              f"S=2 max={res[2][0]:2d} (avg={res[2][1]:.2f}, n/B^3={res[2][2]:.3f})")

    print("\n--- LAW C: GLOBAL EXTERIOR PLUCKER P_2 ON Lambda^2(V_D / 1) (B > sqrt(n), ZERO SHIFT COLLISIONS!) ---")
    for p, a, b, is_anom in [(43, 0, 7, False), (79, 0, 7, False), (97, 0, 7, False), (61, 0, 2, True), (79, 1, 14, True)]:
        n, G, table = build_group_table(p, a, b)
        B = math.ceil(n ** 0.55)  # strictly > sqrt(n) while keeping buckets >= 4
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        if not is_anom:
            # Find largest D with full column rank
            best_D = 0
            last_info = None
            for D in range(1, 8):
                rk, ncols, nrows = plucker_matrix_S2(table, p, D, bkt)
                if rk == ncols:
                    best_D = D
                    last_info = (rk, ncols, nrows)
                else:
                    break
            print(f"  GOOD ({p:3d},{n:3d}), B={B:2d} (> sqrt(n)={math.sqrt(n):.1f}): "
                  f"FULL RANK up to D={best_D} (rk={last_info[0]}/{last_info[1]}, eqs={last_info[2]}) => proves D >= {best_D + 1}!")
        else:
            _, phi_map = smart_lift_phi(p, a, b, G, table)
            rk, ncols, nrows = plucker_matrix_S2(table, p, 1, bkt, extra_col_fn=lambda k: phi_map[k])
            print(f"  ANOM ({p:3d},{n:3d}), B={B:2d}, D=1 + Smart phi: "
                  f"rk={rk}/{ncols} (ker dim = {ncols - rk} > 0 -> COLLAPSES AT D = 1!)")

    print("\n--- LAW D (BRAND NEW!): GLOBAL CROSS-RATIO Sym^2(V_D / 1) LINEARIZATION FOR S = 1 MOBIUS ---")
    print("Step D1: Exact rank of cross-ratio equations inside ONE single bucket of size M:")
    single_rks = check_single_bucket_sym2_rank(97, [4, 5, 6, 7, 8])
    for M, rk, c_m2, dim_s2 in single_rks:
        print(f"  Bucket size M={M}: exact cross-ratio rank = {rk:2d}  (vs. C(M-2, 2) = {c_m2:2d}, dim Sym^2(F^{M-1}) = {dim_s2:2d})")

    print("\nStep D2: Full global Cross-Ratio matrix R_1 on Sym^2(V_D / 1) at B > sqrt(n) (GOOD vs. ANOMALOUS):")
    for p, a, b, is_anom in [(43, 0, 7, False), (79, 0, 7, False), (97, 0, 7, False), (211, 0, 7, False), (61, 0, 2, True), (79, 1, 14, True)]:
        n, G, table = build_group_table(p, a, b)
        # Choose B > sqrt(n) with avg bucket size >= 5 (so M_b >= 4)
        B = math.ceil(n ** 0.55)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        if not is_anom:
            best_D = 0
            last_info = None
            fail_info = None
            for D in range(1, 16):
                rk, ncols, nrows = cross_ratio_sym2_matrix(table, p, D, bkt)
                if rk == ncols:
                    best_D = D
                    last_info = (rk, ncols, nrows)
                else:
                    fail_info = (D, rk, ncols, nrows)
                    break
            f_str = f" [hits eq-cap at D={fail_info[0]}: rk={fail_info[1]}/{fail_info[2]}, eqs={fail_info[3]}]" if fail_info else ""
            print(f"  GOOD ({p:3d},{n:3d}), B={B:2d} (> sqrt(n)={math.sqrt(n):.1f}): "
                  f"FULL Sym^2 RANK up to D={best_D} (rk={last_info[0]}/{last_info[1]}, eqs={last_info[2]}) "
                  f"=> proves S=1 Mobius D >= {best_D + 1}!{f_str}")
        else:
            _, phi_map = smart_lift_phi(p, a, b, G, table)
            rk, ncols, nrows = cross_ratio_sym2_matrix(table, p, 1, bkt, extra_col_fn=lambda k: phi_map[k])
            print(f"  ANOM ({p:3d},{n:3d}), B={B:2d}, D=1 + Smart phi: "
                  f"rk={rk}/{ncols} (ker dim = {ncols - rk} >= 1: phi o phi in ker(R_1) -> COLLAPSES AT D = 1!)")

    print("\nStep D3: Adversarial 2-Opt Rank-Minimizing Router Attack on Cross-Ratio R_1 (Sym^2(V_D/1)):")
    rng = random.Random(2026)
    for p, a, b, D_test in [(43, 0, 7, 2), (79, 0, 7, 3), (97, 0, 7, 3)]:
        n, G, table = build_group_table(p, a, b)
        B = math.ceil(n ** 0.55)
        bkt = [[] for _ in range(B)]
        for k in range(1, n):
            bkt[table[k][0] % B].append(k)
        rk0, ncols, _ = cross_ratio_sym2_matrix(table, p, D_test, bkt)
        best_rk = rk0
        cur_bkt = [list(x) for x in bkt]
        for _ in range(120):
            # Try random swap between two non-empty buckets
            b1, b2 = rng.sample(range(B), 2)
            if not cur_bkt[b1] or not cur_bkt[b2]:
                continue
            i1 = rng.randrange(len(cur_bkt[b1]))
            i2 = rng.randrange(len(cur_bkt[b2]))
            cur_bkt[b1][i1], cur_bkt[b2][i2] = cur_bkt[b2][i2], cur_bkt[b1][i1]
            rk_new, _, _ = cross_ratio_sym2_matrix(table, p, D_test, cur_bkt)
            if rk_new < best_rk:
                best_rk = rk_new
            else:
                cur_bkt[b1][i1], cur_bkt[b2][i2] = cur_bkt[b2][i2], cur_bkt[b1][i1]
        print(f"  GOOD ({p:3d},{n:3d}), B={B:2d}, D={D_test}: init rk={rk0}/{ncols}, "
              f"after 120 adversarial 2-opt swaps min rk={best_rk}/{ncols} "
              f"({'SURVIVED FULL RANK!' if best_rk == ncols else 'RANK DROPPED!'})")

    print(f"\nDone in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
