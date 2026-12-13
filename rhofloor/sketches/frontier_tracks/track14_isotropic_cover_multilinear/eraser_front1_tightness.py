#!/usr/bin/env python3
"""
Fast Eraser 1B (Front 1 tightness):
1. Inspect exact winning minimal-codim fiber-avoiding sheets for field-mult F_{2^b} -> F_2^m
   and Toeplitz bilinear maps B : F_2^b x F_2^b -> F_2^m (b=2,3,4).
2. Test Q^{-1}(0) spread cover at b=4 (F_2^8): verify 2^{b-1}+1 = 9 sheets!
3. Check exact Gauss-sum / symplectic-rank bound on X Y^T and test if any codim-2 sheet
   avoids a target at (m=2, b=3, F_2) via structured algebraic families.
"""
import itertools
import random
import time

t0 = time.time()

def f2_poly_mul_mod(a, b_val, deg, mod_poly):
    res = 0
    for i in range(deg):
        if (b_val >> i) & 1:
            res ^= (a << i)
    for i in range(2*deg - 2, deg - 1, -1):
        if (res >> i) & 1:
            res ^= (mod_poly << (i - deg))
    return res

def find_one_sheet(avoid_pts, dim):
    pts = sorted(avoid_pts)
    pts_set = avoid_pts
    for p0 in pts:
        cands = [p ^ p0 for p in pts if p > p0]
        if len(cands) < (1 << dim) - 1:
            continue
        cands_set = set(cands)
        res = [None]
        def bt(span_list, idx, basis):
            if res[0] is not None:
                return
            if len(span_list) == (1 << dim):
                res[0] = (p0, list(basis))
                return
            for ii in range(idx, len(cands)):
                v = cands[ii]
                ok = True
                ne = []
                for s in span_list:
                    vs = v ^ s
                    if s != 0 and (vs not in cands_set or vs < v):
                        ok = False
                        break
                    ne.append(vs)
                if ok:
                    bt(span_list + ne, ii + 1, basis + [v])
                    if res[0] is not None:
                        return
        bt([0], 0, [])
        if res[0] is not None:
            return res[0]
    return None

def eqs_of_sheet(p0, basis, n):
    """Compute parity-check equations A v = c of affine subspace p0 + span(basis) in F_2^n."""
    # Find nullspace of basis rows
    M = list(basis)
    # RREF of M (dim x n)
    pivs = []
    r = 0
    for col in range(n):
        piv = -1
        for i in range(r, len(M)):
            if (M[i] >> col) & 1:
                piv = i
                break
        if piv == -1:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and ((M[i] >> col) & 1):
                M[i] ^= M[r]
        pivs.append(col)
        r += 1
    free_cols = [c for c in range(n) if c not in pivs]
    eqs = []
    for fc in free_cols:
        row = 1 << fc
        for i, pc in enumerate(pivs):
            if (M[i] >> fc) & 1:
                row |= (1 << pc)
        rhs = bin(row & p0).count('1') & 1
        eqs.append((row, rhs))
    return eqs

def fmt_eq(row, rhs, b):
    terms = []
    for i in range(b):
        if (row >> i) & 1:
            terms.append(f"x{i}")
    for j in range(b):
        if (row >> (b + j)) & 1:
            terms.append(f"y{j}")
    return " + ".join(terms) + f" = {rhs}"

print("=== 1. Inspect winning fiber-avoiding sheets for Field-Mult F_{2^b} -> F_2^m ===")
for b, poly in [(2, 0b111), (3, 0b1011)]:
    for m in range(1, b + 1):
        mask_m = (1 << m) - 1
        table = [0] * (1 << (2 * b))
        for x in range(1 << b):
            for y in range(1 << b):
                table[(y << b) | x] = f2_poly_mul_mod(x, y, b, poly) & mask_m
        for target_c in [0, 1]:
            avoid_pts = {v for v in range(1 << (2 * b)) if table[v] != target_c}
            for d in range(2 * b, -1, -1):
                if (1 << d) > len(avoid_pts):
                    continue
                sh = find_one_sheet(avoid_pts, d)
                if sh is not None:
                    p0, basis = sh
                    eqs = eqs_of_sheet(p0, basis, 2 * b)
                    eq_strs = [fmt_eq(row, rhs, b) for row, rhs in eqs]
                    # Also check what image B(S) is!
                    span = [0]
                    for v in basis:
                        span += [s ^ v for s in span]
                    img = sorted({table[p0 ^ s] for s in span})
                    print(f"  b={b}, m={m}, avoid c={target_c}: max_dim={d}, codim={2*b-d}, |img|={len(img)}/{1<<m} img={img}")
                    print(f"    eqs: {eq_strs}")
                    break

print("\n=== 2. Check Toeplitz map B_i(x,y) = sum_{t=0}^{rho-1} x_t y_{t+i} (b=3, rho=2, m=2) ===")
# b=3, rho=2, m=2: B0 = x0 y0 + x1 y1, B1 = x0 y1 + x1 y2 (pencil rank rho = 2!)
b, rho, m = 3, 2, 2
table = [0] * (1 << (2 * b))
for x in range(1 << b):
    for y in range(1 << b):
        b0 = ((x & 1) & (y & 1)) ^ (((x >> 1) & 1) & ((y >> 1) & 1))
        b1 = ((x & 1) & ((y >> 1) & 1)) ^ (((x >> 1) & 1) & ((y >> 2) & 1))
        table[(y << b) | x] = b0 | (b1 << 1)
for target_c in range(4):
    avoid_pts = {v for v in range(1 << (2 * b)) if table[v] != target_c}
    for d in range(2 * b, -1, -1):
        if (1 << d) > len(avoid_pts):
            continue
        sh = find_one_sheet(avoid_pts, d)
        if sh is not None:
            p0, basis = sh
            eqs = eqs_of_sheet(p0, basis, 2 * b)
            print(f"  Toeplitz(b=3,rho=2,m=2) avoid c={target_c}: max_dim={d}, codim={2*b-d} (Gauss LB rho-m+1={rho-m+1})")
            print(f"    eqs: {[fmt_eq(r, rhs, b) for r, rhs in eqs]}")
            break

print("\n=== 3. Check Q^{-1}(0) spread cover at b=4 (F_2^8) using alternating matrices ===")
# Search for a 3-dim subspace of Alt_4(F_2) where every nonzero matrix is invertible!
# Alt_4(F_2) has dimension C(4,2) = 6 (64 matrices).
# A 4x4 alternating matrix over F_2 is invertible iff Pfaffian != 0:
# Pf(A) = a01*a23 + a02*a13 + a03*a12 (which is itself a hyperbolic quadratic form on F_2^6!!)
# WAIT A SECOND!! Pf(A) = 1 on ALL 7 nonzero vectors of a 3-dim subspace V <= F_2^6!!
# WAIT: Can a 3-dim linear subspace of F_2^6 lie ENTIRELY in {0} U Pf^{-1}(1)??!!
# NO!! Pf is a quadratic form of rank 6 on F_2^6 (hyperbolic Q^+(5, 2)!!).
# A 3-dim linear subspace V <= F_2^6 has |V \ {0}| = 7. Can Pf(v) = 1 for all v != 0 in V?
# Check: on V, Pf(u+v) = Pf(u) + Pf(v) + omega(u,v) => 1 = 1 + 1 + omega(u,v) => omega(u,v) = 1 for all distinct nonzero u, v in V!
# Take u, v, u+v in V: omega(u, u+v) = omega(u, v) = 1, wait: for dim V = 3, take u, v, w basis:
# omega(u, v) = 1, omega(u, w) = 1 => omega(u, v+w) = 1+1 = 0 != 1!! CONTRADICTION!!
# WHOA!! CHECK THAT!!
def pf4(mask):
    # bits: 0:a01, 1:a02, 2:a03, 3:a12, 4:a13, 5:a23
    a01 = (mask >> 0) & 1
    a02 = (mask >> 1) & 1
    a03 = (mask >> 2) & 1
    a12 = (mask >> 3) & 1
    a13 = (mask >> 4) & 1
    a23 = (mask >> 5) & 1
    return (a01 & a23) ^ (a02 & a13) ^ (a03 & a12)

inv_alt4 = [m for m in range(1, 64) if pf4(m) == 1]
print(f"  Invertible Alt_4(F_2) count = {len(inv_alt4)} (should be 28 = |Q1| in F_2^6!)")
# Does there exist a NON-LINEAR set of 8 matrices {0, M1..M7} in Alt_4(F_2) whose pairwise differences are all invertible?
# That's a 8-clique in the graph where M ~ M' iff Pf(M ^ M') = 1!
# Wait: since 0 is in it, M1..M7 are in inv_alt4 and pairwise Pf(Mi ^ Mj) = 1!
# Check max clique in inv_alt4!
adj = {m: {m2 for m2 in inv_alt4 if m2 != m and pf4(m ^ m2) == 1} for m in inv_alt4}
best_clique = []
def find_clique(cur, cands):
    global best_clique
    if len(cur) > len(best_clique):
        best_clique = list(cur)
    if len(cur) + len(cands) <= len(best_clique):
        return
    for i, v in enumerate(cands):
        nxt = [u for u in cands[i+1:] if u in adj[v]]
        find_clique(cur + [v], nxt)
find_clique([], inv_alt4)
print(f"  Max clique of pairwise-invertible-diff matrices in Alt_4(F_2) (incl. 0): size = {len(best_clique) + 1} (need 8 for 9-sheet spread of Q^+(7,2)!)")
if len(best_clique) + 1 == 8:
    mats = [0] + best_clique
    # Verify these 8 sheets S_M = {(M y, y)} plus {y = 0} EXACTLY cover Q_4^{-1}(0) (size 136)!
    def mat_mul_vec(mask, y):
        # 4x4 skew matrix from 6 bits
        a = [[0]*4 for _ in range(4)]
        pairs = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
        for k, (i, j) in enumerate(pairs):
            if (mask >> k) & 1:
                a[i][j] = a[j][i] = 1
        x = 0
        for i in range(4):
            bit = 0
            for j in range(4):
                if a[i][j] and ((y >> j) & 1):
                    bit ^= 1
            if bit:
                x |= (1 << i)
        return x
    covered = set()
    # Sheet y = 0
    for x in range(16):
        covered.add((x, 0))
    for msk in mats:
        for y in range(16):
            x = mat_mul_vec(msk, y)
            assert bin(x & y).count('1') % 2 == 0
            covered.add((x, y))
    q0_4 = {(x, y) for x in range(16) for y in range(16) if bin(x & y).count('1') % 2 == 0}
    print(f"  VERIFY 9-sheet cover of Q_4^(-1)(0): |covered|={len(covered)}, |Q0|={len(q0_4)}, EXACT={covered == q0_4}!")

print(f"\nElapsed: {time.time() - t0:.2f}s")
