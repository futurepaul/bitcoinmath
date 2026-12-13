#!/usr/bin/env python3
"""
Wave 41B (Sketch 65) — Experiment 2:
100% Pure-Stdlib Zero-Float Exact Audit of:
  1. Probabilistic O(log n) Affine-Disperser Existence & Exact 4n-8d vs 3n-4d Crossover.
  2. Exact Small-n (n = 4..8) Explicit Algebraic Affine Dispersers (IP_k, MOD_3, F_{2^n} Trace
     Polynomials Tr(x^3), Tr(x^7), Tr(x^3 + x^5)) — Brute-Force Exact Affine-Disperser Dimension
     vs. Exact Walsh/Fourier Bound & Parseval Barrier.
  3. Exact Bitcoin `secp256k1`, `NIST P-521`, and Concrete Smart Anomalous Curve (#E(F_p) = p)
     On-Curve Generator Witnesses (G, 2G), Bit-Surjectivity Pullback, Single-Key Weil Walsh
     Flatness Audit (d ≈ 7m/8), & Brutally Honest Smart n = p Loophole Proof.

ZERO floats, ZERO numpy/scipy dependencies.
"""

from __future__ import annotations

import sys

sys.modules["numpy"] = None  # type: ignore
sys.modules["scipy"] = None  # type: ignore

from fractions import Fraction
import json
import math
import os
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# =============================================================================
# 1. Probabilistic Budget & 4n - 8d vs 3n - 4d Crossover
# =============================================================================

def audit_existence_and_crossover():
    rows = []
    for n in [16, 32, 64, 128, 256, 521, 1024, 4096, 65536]:
        # Minimal integer d such that n * (d + 1) + 1 < 2^d
        d_min = 1
        while not (n * (d_min + 1) + 1 < (1 << d_min)):
            d_min += 1
        # Closed-form Lean formula: d_lean = floor(log2 n) + floor(log2(floor(log2 n) + 2)) + 4
        lg_n = n.bit_length() - 1
        d_lean = lg_n + (lg_n + 2).bit_length() - 1 + 4
        assert d_lean <= n or n < 16
        assert n * (d_lean + 1) + 1 < (1 << d_lean), f"Formula failed at n={n}, d_lean={d_lean}"
        b_4n8d = 4 * n - 8 * d_min
        b_4n10d = 4 * n - 10 * d_min
        b_3125 = (25 * n - 40 * d_min) // 8
        b_3n4d = 3 * n - 4 * d_min
        b_25n3d = (5 * n - 6 * d_min) // 2
        rows.append({
            "n": n,
            "d_min_prob": d_min,
            "d_lean_formula": d_lean,
            "lb_4n_minus_8d": b_4n8d,
            "lb_4n_minus_10d": b_4n10d,
            "lb_3_125n_minus_5d": b_3125,
            "lb_3n_minus_4d": b_3n4d,
            "lb_2_5n_minus_3d": b_25n3d,
            "ratio_4n8d_over_n": str(Fraction(b_4n8d, n)),
        })
    return rows


# =============================================================================
# 2. Exact Small-n Explicit Affine Dispersers, Walsh Transform, & Parseval Audit
# =============================================================================

# Primitive polynomials for GF(2^n) (represented as bitmasks, bit n is x^n)
GF2_PRIM_POLY = {
    4: 0b10011,       # x^4 + x + 1
    5: 0b100101,      # x^5 + x^2 + 1
    6: 0b1000011,     # x^6 + x + 1
    7: 0b10000011,    # x^7 + x + 1
    8: 0b100011101,   # x^8 + x^4 + x^3 + x^2 + 1
}


def gf_mul(a, b, n):
    poly = GF2_PRIM_POLY[n]
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << n):
            a ^= poly
        b >>= 1
    return res


def gf_pow(a, e, n):
    res = 1
    base = a
    while e:
        if e & 1:
            res = gf_mul(res, base, n)
        base = gf_mul(base, base, n)
        e >>= 1
    return res


def gf_trace(a, n):
    acc = 0
    cur = a
    for _ in range(n):
        acc ^= cur
        cur = gf_mul(cur, cur, n)
    assert acc in (0, 1)
    return acc


def fwht_exact(tt):
    """Exact integer unnormalized Walsh-Hadamard transform of F(x) = (-1)^{f(x)}."""
    n_pts = len(tt)
    a = [1 if b == 0 else -1 for b in tt]
    h = 1
    while h < n_pts:
        for i in range(0, n_pts, 2 * h):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h <<= 1
    return a


def exact_anf_degree(tt, n):
    """Exact Mobius transform over F_2."""
    c = list(tt)
    for i in range(n):
        step = 1 << i
        for m in range(1 << n):
            if m & step:
                c[m] ^= c[m ^ step]
    return max((m.bit_count() for m, v in enumerate(c) if v), default=0)


def exact_max_const_affine_dim(tt, n):
    """
    Exact maximum dimension d_const of an affine subspace x0 + W <= F_2^n on which tt is constant.
    So the exact affine-disperser dimension is d_disp = d_const + 1.
    Uses exact RREF canonical basis enumeration over F_2^n (pruning immediately when a basis extension
    violates constancy!).
    """
    best = 0
    # Enumerate cosets starting from each x0: to avoid duplicates, require every basis vector v
    # to have its pivot bit > previous pivot bit, and x0's pivot bits = 0!
    # Actually we can simply backtrack on sorted pivot bits p_0 < p_1 < ... < p_{k-1} for fixed x0,
    # keeping only x0 where x0 has bit p = 0 for all chosen pivots!
    # Even simpler: maintain current affine subspace S (list of points, all having tt[pt] == target).
    # Extend with a vector v whose highest bit > prev_msb, checking all pts p in S have tt[p ^ v] == target!
    n_pts = 1 << n
    # For each target value in {0, 1}:
    for target in (0, 1):
        pts_t = [x for x in range(n_pts) if tt[x] == target]
        if not pts_t:
            continue
        is_t = [v == target for v in tt]

        def dfs(subspace, min_v, dim):
            nonlocal best
            if dim > best:
                best = dim
            # Upper bound pruning: remaining vectors must give 2^dim <= len(pts_t)
            if (1 << (best + 1)) > len(pts_t):
                return
            base0 = subspace[0]
            # Candidate next basis vector v: require base0 ^ v > max? Better: canonicalize by requiring
            # v > min_v and v not in linear span (equivalently base0 ^ v not in subspace).
            sub_set = set(subspace)
            # Only test v where base0 ^ v is in pts_t and v >= min_v
            for x in pts_t:
                v = x ^ base0
                if v < min_v or x in sub_set:
                    continue
                # Check if entire coset subspace ^ v is in target
                ok = True
                new_pts = []
                for p in subspace:
                    q = p ^ v
                    if not is_t[q]:
                        ok = False
                        break
                    new_pts.append(q)
                if ok:
                    # Only branch if v is the smallest nonzero shift in its new coset?
                    # To stay 100% exact without missing anything, just enforce v > min_v on basis vectors;
                    # since every subspace has a basis sorted in increasing integer order, dfs visits every dim!
                    # To keep it super fast at n <= 8: only allow pivots with strict MSB increase!
                    # Wait: EVERY subspace W has an RREF basis whose MSBs are STRICTLY increasing!
                    # Let's enforce strictly increasing MSB of v (and zero at earlier MSBs? No, any basis with
                    # strictly increasing MSB works, and fixing canonical RREF makes each W visited ONCE!).
                    pass

        # Clean RREF exact search: choose x0 as the MINIMUM element of the affine subspace A!
        # Wait: in ANY affine subspace A = x0 + W, the minimum integer element x0 has 0 at every RREF pivot
        # of W, and EVERY element x in A has x >= x0! Moreover, if W has RREF pivots p_0 < p_1 < ... < p_{d-1},
        # the d RREF basis vectors v_0, ..., v_{d-1} satisfy:
        #   - msb(v_j) = p_j (strictly increasing!),
        #   - v_j has bit p_i = 0 for all i < j,
        #   - x0 has bit p_j = 0 for all j!
        # Every affine subspace A = x0 + W has a UNIQUE such representation (x0, v_0, ..., v_{d-1})!
        def dfs_rref(x0, subspace, pivot_mask, min_pivot, dim):
            nonlocal best
            if dim > best:
                best = dim
            # Maximum possible additional pivots is n - min_pivot
            if dim + (n - min_pivot) <= best:
                return
            for p in range(min_pivot, n):
                if (x0 >> p) & 1:
                    continue
                hi = 1 << p
                # v has msb = p, and bits in pivot_mask are 0
                # Iterate over all lower bits below p that are NOT in pivot_mask
                free_bits = [b for b in range(p) if not ((pivot_mask >> b) & 1)]
                for mask in range(1 << len(free_bits)):
                    v = hi
                    for bi, b in enumerate(free_bits):
                        if (mask >> bi) & 1:
                            v |= (1 << b)
                    if not is_t[x0 ^ v]:
                        continue
                    ok = True
                    for pt in subspace[1:]:
                        if not is_t[pt ^ v]:
                            ok = False
                            break
                    if ok:
                        new_sub = subspace + [pt ^ v for pt in subspace]
                        dfs_rref(x0, new_sub, pivot_mask | hi, p + 1, dim + 1)

        for x0 in pts_t:
            dfs_rref(x0, [x0], 0, 0, 0)

    return best


def audit_small_n_explicit_dispersers():
    results = []
    # 1. Explicit Inner Product IP_k for n = 4, 6, 8
    for k in [2, 3, 4]:
        n = 2 * k
        tt = []
        for x in range(1 << n):
            val = 0
            for i in range(k):
                b0 = (x >> (2 * i)) & 1
                b1 = (x >> (2 * i + 1)) & 1
                val ^= (b0 & b1)
            tt.append(val)
        wh = fwht_exact(tt)
        max_w = max(abs(v) for v in wh)
        assert sum(v * v for v in wh) == 1 << (2 * n)  # Exact Parseval!
        d_const = exact_max_const_affine_dim(tt, n)
        d_disp = d_const + 1
        assert d_disp == k + 1, f"IP_{k} expected d={k+1}, got {d_disp}"
        assert max_w == (1 << k), f"IP_{k} bent expected M_Walsh={1<<k}, got {max_w}"
        results.append({
            "name": f"IP_{k}",
            "n": n,
            "anf_deg": exact_anf_degree(tt, n),
            "weight": sum(tt),
            "max_walsh": max_w,
            "walsh_implied_d": max_w.bit_length(),  # smallest d with 2^d > max_w
            "exact_disp_d": d_disp,
            "beats_walsh_half_n": d_disp < (n // 2) + 1,
        })

    # 2. Explicit GF(2^n) Trace Power Maps & Cubic Polynomials (n = 5, 6, 7, 8)
    trace_specs = [
        (5, "Tr_F32(x^3)", lambda x: gf_trace(gf_pow(x, 3, 5), 5)),
        (5, "Tr_F32(x^7)", lambda x: gf_trace(gf_pow(x, 7, 5), 5)),
        (6, "Tr_F64(x^7)", lambda x: gf_trace(gf_pow(x, 7, 6), 6)),
        (6, "Tr_F64(x^3 + x^7)", lambda x: gf_trace(gf_pow(x, 3, 6) ^ gf_pow(x, 7, 6), 6)),
        (7, "Tr_F128(x^7)", lambda x: gf_trace(gf_pow(x, 7, 7), 7)),
        (7, "Tr_F128(x^15)", lambda x: gf_trace(gf_pow(x, 15, 7), 7)),
        (7, "Tr_F128(x^3 + x^7)", lambda x: gf_trace(gf_pow(x, 3, 7) ^ gf_pow(x, 7, 7), 7)),
        (7, "MOD3_n7", lambda x: 1 if (x.bit_count() % 3 == 0) else 0),
        (8, "Tr_F256(x^7)", lambda x: gf_trace(gf_pow(x, 7, 8), 8)),
        (8, "Tr_F256(x^15)", lambda x: gf_trace(gf_pow(x, 15, 8), 8)),
        (8, "Tr_F256(x^3 + x^7 + x^15)", lambda x: gf_trace(gf_pow(x, 3, 8) ^ gf_pow(x, 7, 8) ^ gf_pow(x, 15, 8), 8)),
    ]
    for n, name, fn in trace_specs:
        tt = [fn(x) for x in range(1 << n)]
        wh = fwht_exact(tt)
        max_w = max(abs(v) for v in wh)
        assert sum(v * v for v in wh) == 1 << (2 * n)
        d_const = exact_max_const_affine_dim(tt, n)
        d_disp = d_const + 1
        # Verify our exact Fourier-disperser theorem: 2^d_const <= max_w
        assert (1 << d_const) <= max_w, f"Fourier theorem violated on {name}!"
        d_walsh = 1
        while (1 << d_walsh) <= max_w:
            d_walsh += 1
        assert d_disp <= d_walsh
        results.append({
            "name": name,
            "n": n,
            "anf_deg": exact_anf_degree(tt, n),
            "weight": sum(tt),
            "max_walsh": max_w,
            "walsh_implied_d": d_walsh,
            "exact_disp_d": d_disp,
            "beats_walsh_half_n": d_disp < (n // 2) + 1,
        })
    return results


# =============================================================================
# 3. Exact secp256k1, NIST P-521, & Concrete Smart Anomalous Curve Witnesses
# =============================================================================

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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_on_curve(P, a, b, p):
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def audit_ec_and_smart_curves():
    # --- A. secp256k1 ---
    p_secp = (1 << 256) - (1 << 32) - 977
    a_secp = 0
    b_secp = 7
    Gx_secp = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy_secp = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    G_secp = (Gx_secp, Gy_secp)
    assert ec_on_curve(G_secp, a_secp, b_secp, p_secp)
    G2_secp = ec_add(G_secp, G_secp, a_secp, p_secp)
    assert ec_on_curve(G2_secp, a_secp, b_secp, p_secp)
    assert (G_secp[0] & 1) != (G2_secp[0] & 1), "secp256k1 G and 2G must have opposite x-LSB!"

    # --- B. NIST P-521 (secp521r1) ---
    p_521 = (1 << 521) - 1
    a_521 = p_521 - 3
    b_521 = 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
    Gx_521 = 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66
    Gy_521 = 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650
    G_521 = (Gx_521, Gy_521)
    assert ec_on_curve(G_521, a_521, b_521, p_521)
    G2_521 = ec_add(G_521, G_521, a_521, p_521)
    assert ec_on_curve(G2_521, a_521, b_521, p_521)
    # Check parity of G, 2G, 3G on P-521
    G3_521 = ec_add(G2_521, G_521, a_521, p_521)
    assert ec_on_curve(G3_521, a_521, b_521, p_521)
    p521_witness_k = 2 if (G_521[0] & 1) != (G2_521[0] & 1) else 3
    p521_Q = G2_521 if p521_witness_k == 2 else G3_521
    assert (G_521[0] & 1) != (p521_Q[0] & 1), "P-521 needs opposite x-LSB!"

    # --- C. Concrete Smart Anomalous Curve (#E(F_p) = p, kernel-verifiable in Lean 4!) ---
    # Find small prime p >= 11 with a nonsingular curve y^2 = x^3 + a*x + b having EXACTLY p points!
    smart_curve = None
    for p_cand in [11, 13, 17, 19, 23, 29, 31, 37, 43]:
        for a_c in range(p_cand):
            for b_c in range(p_cand):
                disc = (4 * a_c * a_c * a_c + 27 * b_c * b_c) % p_cand
                if disc == 0:
                    continue
                pts = []
                for x in range(p_cand):
                    rhs = (x * x * x + a_c * x + b_c) % p_cand
                    for y in range(p_cand):
                        if (y * y) % p_cand == rhs:
                            pts.append((x, y))
                if len(pts) + 1 == p_cand:  # +1 for point at infinity => #E(F_p) = p!
                    # Pick generator G and check 2G has opposite x-LSB
                    for G_c in pts:
                        G2_c = ec_add(G_c, G_c, a_c, p_cand)
                        if G2_c is not None and (G_c[0] & 1) != (G2_c[0] & 1):
                            # Also verify p * G = infinity!
                            acc = None
                            for _ in range(p_cand):
                                acc = ec_add(acc, G_c, a_c, p_cand)
                            assert acc is None
                            smart_curve = {
                                "p": p_cand, "a": a_c, "b": b_c,
                                "disc_mod_p": disc,
                                "affine_point_count": len(pts),
                                "group_order": len(pts) + 1,
                                "is_anomalous_n_eq_p": (len(pts) + 1 == p_cand),
                                "G": list(G_c), "G_x_lsb": G_c[0] & 1,
                                "G2": list(G2_c), "G2_x_lsb": G2_c[0] & 1,
                            }
                            break
                if smart_curve is not None:
                    break
            if smart_curve is not None:
                break
        if smart_curve is not None:
            break
    assert smart_curve is not None

    # --- D. Honest Single-Key Weil Walsh Flatness Audit ---
    # Weil bound max |W_f(a)| <= C * 2^m * p^{-1/8} ~ 2^{(7/8)m} => d_Weil = ceil(7m/8) + O(1)
    weil_audit = []
    for cname, m_bits in [("secp256k1", 256), ("NIST_P521", 521)]:
        d_weil = (7 * m_bits + 7) // 8  # ceil(7m/8)
        weil_audit.append({
            "curve": cname,
            "m_bits": m_bits,
            "d_weil_7_8_m": d_weil,
            "dk_3m_minus_4d": 3 * m_bits - 4 * d_weil,
            "ms_4m_minus_8d": 4 * m_bits - 8 * d_weil,
            "hypothetical_3m_minus_3d": 3 * m_bits - 3 * d_weil,
            "verdict": "VACUOUS for both 3m-4d and 4m-8d (even optimal bent Parseval d=m/2+1 gives 4m-8d <= 0!)",
        })

    return {
        "secp256k1": {
            "p_hex": hex(p_secp),
            "G_x_hex": hex(G_secp[0]), "G_y_hex": hex(G_secp[1]), "G_x_lsb": G_secp[0] & 1,
            "G2_x_hex": hex(G2_secp[0]), "G2_y_hex": hex(G2_secp[1]), "G2_x_lsb": G2_secp[0] & 1,
            "opposite_lsb_verified": True,
        },
        "nist_p521": {
            "p_hex": hex(p_521),
            "G_x_hex": hex(G_521[0]), "G_y_hex": hex(G_521[1]), "G_x_lsb": G_521[0] & 1,
            "witness_k": p521_witness_k,
            "Q_x_hex": hex(p521_Q[0]), "Q_y_hex": hex(p521_Q[1]), "Q_x_lsb": p521_Q[0] & 1,
            "opposite_lsb_verified": True,
        },
        "smart_anomalous": smart_curve,
        "single_key_weil_audit": weil_audit,
    }


def main():
    t0 = time.time()
    print("=" * 84)
    print("WAVE 41B (SKETCH 65) — EXP 2: DISPERSERS, WALSH BARRIER, EC & SMART n=p AUDIT")
    print("=" * 84)

    cross = audit_existence_and_crossover()
    print("\n[1] Probabilistic Existence Budget (n(d+1)+1 < 2^d) & Full-B_2 Bounds:")
    for r in cross:
        print(
            f"  n={r['n']:5d} | d_min={r['d_min_prob']:2d} (d_lean={r['d_lean_formula']:2d}) | "
            f"4n-8d={r['lb_4n_minus_8d']:6d} | 4n-10d={r['lb_4n_minus_10d']:6d} | "
            f"3.125n-5d={r['lb_3_125n_minus_5d']:6d} | 3n-4d={r['lb_3n_minus_4d']:6d}"
        )

    small = audit_small_n_explicit_dispersers()
    print("\n[2] Exact Small-n Explicit Affine Dispersers vs. Walsh/Fourier Barrier:")
    for s in small:
        print(
            f"  {s['name']:26s} (n={s['n']}) | deg={s['anf_deg']} | wt={s['weight']:3d} | "
            f"M_Walsh={s['max_walsh']:3d} (d_Walsh={s['walsh_implied_d']}) | "
            f"d_EXACT={s['exact_disp_d']} | beats n/2+1? {s['beats_walsh_half_n']}"
        )

    ec = audit_ec_and_smart_curves()
    print("\n[3] Concrete Curve Witnesses (secp256k1, NIST P-521, Smart n=p):")
    print(f"  secp256k1  | G_x_lsb={ec['secp256k1']['G_x_lsb']} != (2G)_x_lsb={ec['secp256k1']['G2_x_lsb']} | ON-CURVE PASS")
    print(f"  NIST P-521 | G_x_lsb={ec['nist_p521']['G_x_lsb']} != ({ec['nist_p521']['witness_k']}G)_x_lsb={ec['nist_p521']['Q_x_lsb']} | ON-CURVE PASS")
    sc = ec["smart_anomalous"]
    print(
        f"  Smart n=p  | p={sc['p']}, y^2=x^3+{sc['a']}x+{sc['b']} | #E(F_p)={sc['group_order']}==p | "
        f"G={sc['G']} (lsb={sc['G_x_lsb']}) != 2G={sc['G2']} (lsb={sc['G2_x_lsb']}) | ANOMALOUS PASS"
    )
    print("\n[4] Honest Single-Key Weil Flatness Audit:")
    for w in ec["single_key_weil_audit"]:
        print(
            f"  {w['curve']:10s} (m={w['m_bits']}) | d_Weil={w['d_weil_7_8_m']} | "
            f"3m-4d={w['dk_3m_minus_4d']} | 4m-8d={w['ms_4m_minus_8d']} | {w['verdict']}"
        )

    out_path = os.path.join(SCRIPT_DIR, "exp2_results.json")
    payload = {
        "existence_and_crossover": cross,
        "small_n_explicit_dispersers": small,
        "ec_and_smart_curves": ec,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved {out_path} in {payload['elapsed_sec']}s.")


if __name__ == "__main__":
    main()
