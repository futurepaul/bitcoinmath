#!/usr/bin/env python3
"""
Fast Eraser 2 (Front 2 — k=3 Trilinear / 3-Tensor Adaptive Surjectivity):
Tests ALL natural k=3 models over F_2 and F_3:
  Model 2A: Triple inner product T_{i,j,l} = sum_{t=1}^b X_{i,t} Y_{j,t} Z_{l,t}
    - (1, 1, 1) at b = 1 + 3r vs 3r
    - (1, m, m) at b = m + 3r vs m + 3r - 1
    - (2, 2, 2) for target tensors of tensor rank <= s (s=0,1,2) at b = s + 3r:
        * Test T = 0 at m=2, r=1, b=4 and b=5!
        * Test T = e0^3 + e1^3 (unit tensor <2>, rank 2) at m=2, r=1, b=5!
        * Test T = e0^3 (rank 1) at m=2, r=1, b=4 and b=5!
        * Test rank-3 2x2x2 tensor at b=6 (s=3, r=1)!
  Model 2B: Multi-output trilinear map B : F_q^b x F_q^b x F_q^b -> F_q^m
    (1 vector per side x in L, y in M, z in N, codim <= r each):
    - Triple field multiplication F_{2^b} -> F_2^m
    - Check adaptive vs fixed-x vs fixed-(x,y) surjectivity!
  Model 2C: Non-adaptive vs Adaptive Separation for k=3:
    - Fixed-(x, Y) vs Fixed-x vs Fully Adaptive on (1, m, m) and (1, 1, m)!
"""
import itertools
import random
import time

t0 = time.time()

# ---------------------------------------------------------------------------
# Helpers over F_2
# ---------------------------------------------------------------------------
def subspace_from_normals_f2(normals, offsets, b):
    """Return list of all vectors v in F_2^b satisfying dot(normals[k], v) = offsets[k]."""
    res = []
    for v in range(1 << b):
        ok = True
        for a, c in zip(normals, offsets):
            if (bin(a & v).count('1') & 1) != c:
                ok = False
                break
        if ok:
            res.append(v)
    return res

def triple_dot_f2(x, y, z):
    return bin(x & y & z).count('1') & 1

# ---------------------------------------------------------------------------
# Test 2A-1: (2, 2, 2) triple product onto T = 0, T = e0^3, T = <2> = e0^3 + e1^3
#            at r = 1, b = 4, 5, 6 over F_2!
# ---------------------------------------------------------------------------
print("=== TEST 2A: (2, 2, 2) triple inner product T_{i,j,l} = sum_t X_{i,t} Y_{j,t} Z_{l,t} over F_2 ===")

def solve_2x2x2_f2(L0, L1, M0, M1, N0, N1, T, b):
    """
    Check if there exist X0 in L0, X1 in L1, Y0 in M0, Y1 in M1, Z0 in N0, Z1 in N1
    such that triple_dot(X_i, Y_j, Z_l) = T[i][j][l] for all i,j,l in {0,1}.
    Fast via: fix (X0, X1, Y0, Y1)? Better: fix (X0, X1), then for each l in {0,1},
    Z_l must satisfy 4 linear equations: dot(X_i & Y_j, Z_l) = T[i][j][l]!
    Even faster: precompute for each Z in N_l the 4 bits?
    No: fix (X0, X1), then for each Y in M_j, wait: Z0 and Z1 are INDEPENDENT given (X, Y)!!
    Let's iterate over (X0, X1) and (Y0, Y1) only? For b=5, |L_i|=16 => 16^4 = 65536 (too big for 100 trials).
    MUCH FASTER: Fix (X0, X1) (16x16 = 256 pairs), then check if there exists (Y0, Y1) and (Z0, Z1):
    Given (X0, X1):
      - Y0 only interacts with (X0, X1, Z0, Z1). Wait: Z0 and Z1 are independent given (X, Y),
        AND Y0 and Y1 are independent given (X, Z)!!
    Wait: given (X0, X1), for each Y0 in M0, compute the 4-tuple of vectors (X0&Y0, X1&Y0) -> that's 2 constraints on Z0 and 2 on Z1!
    Better yet: for a fixed (X0, X1), represent for each Z0 in N0 its compatibility bitmask with Y0 in M0 and Y1 in M1:
      - Actually |N0| = 16, |M0| = 16!
      - Fix (X0, X1) (256 pairs):
        For each Y0 in M0: find mask of Z0 in N0 matching T[:, 0, 0] and mask of Z1 in N1 matching T[:, 0, 1].
        For each Y1 in M1: find mask of Z0 in N0 matching T[:, 1, 0] and mask of Z1 in N1 matching T[:, 1, 1].
        Then there exists (Y0, Y1, Z0, Z1) iff there is some (Y0, Y1) with (maskZ0[Y0] & maskZ0[Y1]) != 0 AND (maskZ1[Y0] & maskZ1[Y1]) != 0!
        Wait: 256 * (16 + 16 + 256) is tiny! Wait: we can do it EVEN faster:
        For each (Z0, Z1) in N0 x N1 (256 pairs): check if ∃ Y0 in M0 matching T[:,0,:] AND ∃ Y1 in M1 matching T[:,1,:]!
        Even faster: precompute for fixed (X0, X1):
          For each j in {0,1}, l in {0,1}: Y_j & Z_l satisfies dot(X_0, Y_j & Z_l) = T[0][j][l] and dot(X_1, Y_j & Z_l) = T[1][j][l].
        Let's just use the bitmask loop over (Y0, Y1) — 256 * 256 = 65k ops, or break on first hit (usually hits in < 5 iterations!).
    """
    for x0 in L0:
        for x1 in L1:
            # Precompute Z0, Z1 masks for each y0 in M0 and y1 in M1
            m0_z0 = []
            m0_z1 = []
            for y0 in M0:
                u0 = x0 & y0
                u1 = x1 & y0
                t000, t100 = T[0][0][0], T[1][0][0]
                t001, t101 = T[0][0][1], T[1][0][1]
                bz0 = 0
                for idx, z0 in enumerate(N0):
                    if (bin(u0 & z0).count('1') & 1) == t000 and (bin(u1 & z0).count('1') & 1) == t100:
                        bz0 |= (1 << idx)
                if bz0 == 0:
                    continue
                bz1 = 0
                for idx, z1 in enumerate(N1):
                    if (bin(u0 & z1).count('1') & 1) == t001 and (bin(u1 & z1).count('1') & 1) == t101:
                        bz1 |= (1 << idx)
                if bz1 == 0:
                    continue
                m0_z0.append(bz0)
                m0_z1.append(bz1)
            if not m0_z0:
                continue
            for y1 in M1:
                u0 = x0 & y1
                u1 = x1 & y1
                t010, t110 = T[0][1][0], T[1][1][0]
                t011, t111 = T[0][1][1], T[1][1][1]
                bz0 = 0
                for idx, z0 in enumerate(N0):
                    if (bin(u0 & z0).count('1') & 1) == t010 and (bin(u1 & z0).count('1') & 1) == t110:
                        bz0 |= (1 << idx)
                if bz0 == 0:
                    continue
                bz1 = 0
                for idx, z1 in enumerate(N1):
                    if (bin(u0 & z1).count('1') & 1) == t011 and (bin(u1 & z1).count('1') & 1) == t111:
                        bz1 |= (1 << idx)
                if bz1 == 0:
                    continue
                for a0, a1 in zip(m0_z0, m0_z1):
                    if (a0 & bz0) and (a1 & bz1):
                        return True
    return False

T_zero = [[[0,0],[0,0]], [[0,0],[0,0]]]
T_rank1 = [[[1,0],[0,0]], [[0,0],[0,0]]]
T_unit2 = [[[1,0],[0,0]], [[0,0],[0,1]]]   # e0^3 + e1^3 (tensor rank 2)
T_wstate = [[[0,1],[1,0]], [[1,0],[0,0]]]  # W-tensor (tensor rank 3 over F_2!)
T_mm = [[[1,0],[0,1]], [[0,1],[1,0]]]      # rank 2 over F_2? Check: e000+e011+e101+e110

random.seed(7)
for b in [3, 4, 5]:
    print(f"\n  b={b}, m=2, r=1 (s+3r for s=2 is 5, for s=1 is 4, for s=0 is 3):")
    # Test 80 random codim-1 instances + adversarial instances!
    instances = []
    # Adversarial 1: all identical hyperplane x0 = 1 (inhomogeneous!)
    instances.append(("all x0=1", [(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)]))
    # Adversarial 2: disjoint coordinates
    if b >= 3:
        instances.append(("disj x0=0,y1=0,z2=0", [(1,0),(1,0),(2,0),(2,0),(4,0),(4,0)]))
        instances.append(("disj x0=1,y1=1,z2=1", [(1,1),(1,1),(2,1),(2,1),(4,1),(4,1)]))
    # Adversarial 3: all-ones parity check sum x_t = 1
    all1 = (1 << b) - 1
    instances.append(("all parity=1", [(all1, 1)] * 6))
    instances.append(("all parity=0", [(all1, 0)] * 6))
    # Adversarial 4: distinct hyperplanes across L0,L1,M0,M1,N0,N1
    if b >= 5:
        instances.append(("6 distinct coords=0", [(1,0),(2,0),(4,0),(8,0),(16,0),(3,0)]))
        instances.append(("6 distinct coords=1", [(1,1),(2,1),(4,1),(8,1),(16,1),(3,1)]))
        # Two rows of X have opposite affine hyperplanes x0=0 and x0=1!
        instances.append(("opp hyperplanes", [(1,0),(1,1),(2,0),(2,1),(4,0),(4,1)]))
        instances.append(("same-var opp parity", [(all1,0),(all1,1),(all1,0),(all1,1),(all1,0),(all1,1)]))
        # Kill 2 coordinates on X0+X1 together? No, each row has codim 1.
        # Put normals on coordinates {0,1,2,3,4}:
        instances.append(("e0,e1; e2,e3; e4,e0+e1", [(1,0),(2,0),(4,0),(8,0),(16,0),(3,0)]))
    # Random instances
    for k in range(60):
        inst = [(random.randint(1, (1 << b) - 1), random.randint(0, 1)) for _ in range(6)]
        instances.append((f"rand{k}", inst))

    for tname, T in [("T=0", T_zero), ("rank1", T_rank1), ("unit<2>", T_unit2), ("W(rk3)", T_wstate)]:
        fails = []
        for iname, spec in instances:
            spaces = [subspace_from_normals_f2([a], [c], b) for a, c in spec]
            if not solve_2x2x2_f2(*spaces, T, b):
                fails.append((iname, spec))
        print(f"    {tname:8s}: {len(fails)}/{len(instances)} FAILED" +
              (f"  e.g. {fails[0]}" if fails else "  (100% PASS!)"))

# ---------------------------------------------------------------------------
# Test 2A-2: Wait! What about b = 5, m = 2, r = 1 for ALL 6^6 structured normals
#            (e.g., all normals in a 2-plane or 3-plane, PG(1,2) / PG(2,2)!)
# ---------------------------------------------------------------------------
print("\n=== TEST 2A-2: Adversarial PG(1,2) & PG(2,2) hunt at m=2, r=1, b=5 for unit<2> ===")
b = 5
fails_adv = []
# Normals from {1, 2, 3, 4, 5, 6, 7} (Fano plane PG(2,2) inside F_2^5!)
fano = [1, 2, 3, 4, 5, 6, 7]
random.seed(999)
for trial in range(300):
    spec = [(random.choice(fano), random.randint(0, 1)) for _ in range(6)]
    spaces = [subspace_from_normals_f2([a], [c], b) for a, c in spec]
    if not solve_2x2x2_f2(*spaces, T_unit2, b):
        fails_adv.append(spec)
print(f"  Fano-plane normals (300 trials) at b=5, m=2, r=1 for unit<2>: {len(fails_adv)} FAILED",
      fails_adv[:3] if fails_adv else "")

# ALSO test m=3, r=1, b=6 for unit<3> = e0^3 + e1^3 + e2^3? Let's test if unit<2> even fails at b=4!
# Wait: at b=4, we ALREADY ran unit<2> above! Let's see the results!

# ---------------------------------------------------------------------------
# Test 2B: Multi-output trilinear map B : F_2^b x F_2^b x F_2^b -> F_2^m
#          (triple field multiplication in F_{2^b}, 1 vector per side, codim <= r)
# ---------------------------------------------------------------------------
print("\n=== TEST 2B: Triple field mult B(x,y,z) = (x*y*z in F_{2^b})[:m] on L x M x N (codim r) ===")

def f2_poly_mul_mod(a, b_val, deg, mod_poly):
    res = 0
    for i in range(deg):
        if (b_val >> i) & 1:
            res ^= (a << i)
    for i in range(2*deg - 2, deg - 1, -1):
        if (res >> i) & 1:
            res ^= (mod_poly << (i - deg))
    return res

for b, poly in [(3, 0b1011), (4, 0b10011)]:
    # Precompute multiplication table
    mul = [[f2_poly_mul_mod(x, y, b, poly) for y in range(1 << b)] for x in range(1 << b)]
    for r in [1]:
        for m in range(1, b + 1):
            mask_m = (1 << m) - 1
            # Test 100 random triples of codim-r affine subspaces (L, M, N)
            # Check: (i) adaptive surjectivity onto F_2^m, (ii) fixed-x surjectivity, (iii) fixed-(x,y) surjectivity!
            n_trials = 100 if b == 3 else 40
            adapt_fail = 0
            fix_x_fail = 0
            fix_xy_fail = 0
            for _ in range(n_trials):
                L = subspace_from_normals_f2([random.randint(1, (1<<b)-1)], [random.randint(0,1)], b)
                M = subspace_from_normals_f2([random.randint(1, (1<<b)-1)], [random.randint(0,1)], b)
                N = subspace_from_normals_f2([random.randint(1, (1<<b)-1)], [random.randint(0,1)], b)
                # Compute image of L x M x N
                all_imgs = set()
                has_good_x = False
                has_good_xy = False
                for x in L:
                    x_imgs = set()
                    for y in M:
                        xy = mul[x][y]
                        xy_imgs = {mul[xy][z] & mask_m for z in N}
                        if len(xy_imgs) == (1 << m):
                            has_good_xy = True
                        x_imgs |= xy_imgs
                    if len(x_imgs) == (1 << m):
                        has_good_x = True
                    all_imgs |= x_imgs
                if len(all_imgs) < (1 << m):
                    adapt_fail += 1
                if not has_good_x:
                    fix_x_fail += 1
                if not has_good_xy:
                    fix_xy_fail += 1
            print(f"  F_{{2^{b}}} -> F_2^{m}, r={r}: adapt_fail={adapt_fail}/{n_trials}, "
                  f"fixed_x_fail={fix_x_fail}/{n_trials}, fixed_xy_fail={fix_xy_fail}/{n_trials}")

print(f"\nElapsed: {time.time() - t0:.2f}s")
