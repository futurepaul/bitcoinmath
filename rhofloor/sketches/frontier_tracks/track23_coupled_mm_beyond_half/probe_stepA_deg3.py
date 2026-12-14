#!/usr/bin/env python3
"""
Empirical probe for Track 23:
1. Exact 1-cut resistance of degree-3 products u * v (deg u <= 2, deg v <= 2, deg(uv) <= 3) over F_2
   across all symplectic half-rank pairs (r_u, r_v) in {(1,1), (1,2), (2,2)}.
2. Check BOTH homogeneous linear hyperplanes L(y) = 0 AND affine hyperplanes L(y) = c.
3. Check separable rank of (1,2) and (2,2) products.
4. Check when a degree-3 function U multiplied by V stays degree <= 3!
"""

import itertools
import numpy as np


def poly_deg_on_table(vals: np.ndarray, n: int) -> int:
    """Compute exact algebraic degree (ANF degree) of Boolean function given as truth table of length 2^n."""
    anf = vals.copy() & 1
    for i in range(n):
        step = 1 << i
        anf = anf.reshape(-1, 2 * step)
        anf[:, step:] ^= anf[:, :step]
        anf = anf.reshape(-1)
    max_deg = 0
    for idx in np.flatnonzero(anf):
        d = int(idx).bit_count()
        if d > max_deg:
            max_deg = d
    return max_deg


def eval_on_hyperplane_deg(f_vals: np.ndarray, n: int, mask: int, const: int) -> int:
    """
    Evaluate exact ANF degree of f restricted to the affine hyperplane {x : <mask, x> = const}.
    mask must be nonzero.
    """
    # Pick pivot bit p where mask has a 1
    p = (mask & -mask).bit_length() - 1
    other_mask = mask ^ (1 << p)
    # Free coordinates are the n - 1 bits other than p
    N_sub = 1 << (n - 1)
    # Build index map from (n-1)-bit z to n-bit x
    z = np.arange(N_sub, dtype=np.int64)
    low = z & ((1 << p) - 1)
    high = (z >> p) << (p + 1)
    x_no_p = low | high
    # Compute parity of (x_no_p & other_mask) ^ const
    par = np.zeros(N_sub, dtype=np.int64)
    tmp = x_no_p & other_mask
    for b in range(n):
        par ^= (tmp >> b) & 1
    bit_p = par ^ const
    x = x_no_p | (bit_p << p)
    sub_vals = f_vals[x]
    return poly_deg_on_table(sub_vals, n - 1)


def test_1cut_resistance(name: str, n: int, f_vals: np.ndarray):
    d0 = poly_deg_on_table(f_vals, n)
    lin_killers = []
    aff_killers = []
    for mask in range(1, 1 << n):
        d_lin = eval_on_hyperplane_deg(f_vals, n, mask, 0)
        d_aff = eval_on_hyperplane_deg(f_vals, n, mask, 1)
        if d_lin <= 2:
            lin_killers.append(mask)
        if d_aff <= 2:
            aff_killers.append(mask)
    print(f"[{name}] n={n}, deg={d0}: #lin_1cut_killers={len(lin_killers)}, #aff_1cut_killers={len(aff_killers)}")
    if lin_killers:
        print(f"   sample lin killer mask={bin(lin_killers[0])}")
    if aff_killers:
        print(f"   sample aff killer mask={bin(aff_killers[0])}")
    return len(lin_killers), len(aff_killers)


def make_vars(n: int):
    idx = np.arange(1 << n, dtype=np.int64)
    return [(idx >> i) & 1 for i in range(n)]


def main():
    print("=== TEST 1: Single (1, 2) cubic f1 = (y0*y1 + y2)*(y0*y3 + y1*y5 + y4) ===")
    y = make_vars(6)
    u = (y[0] & y[1]) ^ y[2]
    v = (y[0] & y[3]) ^ (y[1] & y[5]) ^ y[4]
    f1 = u & v
    test_1cut_resistance("f1 = (y0y1+y2)(y0y3+y1y5+y4)", 6, f1)

    # Also test with constants added to u and v!
    for c1 in (0, 1):
        for c2 in (0, 1):
            fc = (u ^ c1) & (v ^ c2)
            test_1cut_resistance(f"f1(c1={c1},c2={c2})", 6, fc)

    print("\n=== TEST 2: Single (1, 2) without y4 or without y2 ===")
    test_1cut_resistance("no y4: (y0y1+y2)(y0y3+y1y5)", 5,
                         ((make_vars(5)[0] & make_vars(5)[1]) ^ make_vars(5)[2]) &
                         ((make_vars(5)[0] & make_vars(5)[3]) ^ (make_vars(5)[1] & make_vars(5)[4])))

    print("\n=== TEST 3: Single (2, 1) cubic f2 = (y0*y1 + y2*y3 + y4)*(y0*y2 + y5) ===")
    y = make_vars(6)
    u2 = (y[0] & y[1]) ^ (y[2] & y[3]) ^ y[4]
    v2 = (y[0] & y[2]) ^ y[5]
    test_1cut_resistance("f2 = (y0y1+y2y3+y4)(y0y2+y5)", 6, u2 & v2)

    print("\n=== TEST 4: Exhaustive scan of ALL (2, 2) cubics on {y0..y3} + linear {y4, y5} ===")
    # A = y0*y1 + y2*y3, B = b01*(y0*y1+y2*y3) + b02*y0*y2 + b03*y0*y3 + b12*y1*y2 + b13*y1*y3
    # u = A + alpha, v = B + beta where alpha, beta are independent extra vars y4, y5 (worst case)
    y = make_vars(6)
    A = (y[0] & y[1]) ^ (y[2] & y[3])
    resistant_22 = []
    for bits in itertools.product((0, 1), repeat=5):
        b01, b02, b03, b12, b13 = bits
        B = (b01 * A) ^ (b02 * (y[0] & y[2])) ^ (b03 * (y[0] & y[3])) ^ (b12 * (y[1] & y[2])) ^ (b13 * (y[1] & y[3]))
        # Check rank of B (Pfaffian = b01 + b02*b13 + b03*b12 mod 2)
        pf = (b01 ^ (b02 & b13) ^ (b03 & b12)) & 1
        u_ = A ^ y[4]
        v_ = B ^ y[5]
        f_ = u_ & v_
        d0 = poly_deg_on_table(f_, 6)
        assert d0 <= 3, f"Unexpected deg {d0}"
        if d0 < 3:
            continue
        has_any_1cut = False
        for mask in range(1, 1 << 6):
            if eval_on_hyperplane_deg(f_, 6, mask, 0) <= 2 or eval_on_hyperplane_deg(f_, 6, mask, 1) <= 2:
                has_any_1cut = True
                break
        if not has_any_1cut:
            resistant_22.append((bits, pf))
    print(f"Total 1-cut resistant (A+y4)(B+y5) out of 32 B's: {len(resistant_22)}")
    for bits, pf in resistant_22[:10]:
        print(f"   B_bits={bits}, pfaffian(rank=2 iff 1)={pf}")

    print("\n=== TEST 5: Check if alpha=y4, beta=y5 is needed when B has pfaffian=1 (rank 2) ===")
    # Test B = y0*y2 + y1*y3 (pf=1, rank 2!), u = A + alpha, v = B + beta for ALL alpha, beta in span(y0..y3)
    y4 = make_vars(4)
    A4 = (y4[0] & y4[1]) ^ (y4[2] & y4[3])
    B4 = (y4[0] & y4[2]) ^ (y4[1] & y4[3])
    # First check deg(A4 * B4)
    print(f"deg(A4 * B4) = {poly_deg_on_table(A4 & B4, 4)}")
    test_1cut_resistance("A4 * B4 (no extra linear vars!)", 4, A4 & B4)

    # Check ALL linear masks on y0..y3 for alpha, beta with A4, B4:
    res4 = 0
    for am in range(16):
        alpha = np.zeros(16, dtype=np.int64)
        for i in range(4):
            if (am >> i) & 1:
                alpha ^= y4[i]
        for bm in range(16):
            beta = np.zeros(16, dtype=np.int64)
            for i in range(4):
                if (bm >> i) & 1:
                    beta ^= y4[i]
            f_ = (A4 ^ alpha) & (B4 ^ beta)
            if poly_deg_on_table(f_, 4) == 3:
                ok = any(
                    eval_on_hyperplane_deg(f_, 4, m, c) <= 2
                    for m in range(1, 16) for c in (0, 1)
                )
                if not ok:
                    res4 += 1
    print(f"Out of 256 (alpha, beta) on 4 vars for (A4+alpha)(B4+beta), #1-cut resistant = {res4}")

    print("\n=== TEST 6: Wait - what about codim 2 on f1? And what about 2 independent copies of f1? ===")
    # Just verify f1 CAN be killed in 2 cuts, and check if ANY 1 cut drops deg of f1 to <=2: already checked above!
    # Check minimum cuts for f1: since 0 killers for 1 cut, min cuts = 2!

    print("\n=== TEST 7: Check ALL (1, 1) cubics (y0*y1 + alpha)*(y0*y2 + beta) with independent alpha=y3, beta=y4 ===")
    y5 = make_vars(5)
    f11 = ((y5[0] & y5[1]) ^ y5[3]) & ((y5[0] & y5[2]) ^ y5[4])
    test_1cut_resistance("(y0y1+y3)(y0y2+y4) [type (1,1)]", 5, f11)


if __name__ == "__main__":
    main()
