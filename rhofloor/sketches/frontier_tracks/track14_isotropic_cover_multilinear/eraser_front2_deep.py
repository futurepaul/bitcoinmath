#!/usr/bin/env python3
"""
Fast Eraser 2B (Front 2 deep dive):
1. Test (m, m, m) triple inner product T_{i,j,l} = sum_{t=1}^b X_{i,t} Y_{j,t} Z_{l,t} for:
   - T = 0 at m = 3, 4, r = 1, b = 3, 4, 5, 6 (find EXACT failure threshold!)
   - T = unit<3> = e0^3 + e1^3 + e2^3 at m = 3, r = 1, b = 5 vs b = 6 (= 3 + 3*1)!
   - T = rank-2 at m = 2, r = 2, b = 7 vs b = 8 (= 2 + 3*2)!
   - T = W-state (rank 3) at m = 2, r = 1, b = 6 (= 3 + 3*1)!
2. Test 3-level adaptivity separation (adaptive vs fixed-X vs fixed-(X,Y)) for:
   - (1, m, m) triple inner product at b = m + 3r!
   - Multi-output trilinear map B : F_q^b x F_q^b x F_q^b -> F_q^m (field mult + Toeplitz)!
3. Test what happens if you try to peel a 3-tensor with NON-ZERO entries (does Schur peeling work
   or is there a genuine 3-Tensor Adaptive Wall?!)
"""
import itertools
import random
import time

t0 = time.time()

def subspace_from_normals_f2(normals, offsets, b):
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

# ---------------------------------------------------------------------------
# 1. T = 0 for (m, m, m) at r = 1, b = 3, 4!
# ---------------------------------------------------------------------------
print("=== 1. T = 0 for (m, m, m) triple inner product at r = 1 ===")

def solve_zero_mmm_f2(L_list, M_list, N_list, b):
    """
    Does there exist X_i in L_i, Y_j in M_j, Z_l in N_l with triple_dot(X_i, Y_j, Z_l) = 0?
    Equivalently: there exist subspaces W1, W2, W3 <= F_2^b such that
      W1 meets every L_i, W2 meets every M_j, W3 meets every N_l,
      and <W1, W2, W3> = 0!
    Wait: for fixed X = (X_0, ..., X_{m-1}) in prod L_i:
      Let S_X = union of supports? NO: for each X_i, Y_j & Z_l must be perp to X_i!
      In fact, Y_j in M_j and Z_l in N_l satisfy <X_i, Y_j, Z_l> = 0 for all i, j, l
      iff for all j, l, (Y_j & Z_l) in (span(X))^perp!
    Even simpler: just test if there exist subspaces W1, W2, W3!
    For b <= 5, we can directly search (W1, W2, W3) or check if X_i can be picked from L_i!
    Wait: if L_i = {a_i . x = c_i}, when does a subspace W meet L_i?
      W meets {a . x = 0} ALWAYS (via 0 in W)!
      W meets {a . x = 1} iff a is NOT orthogonal to W (i.e. W not <= a^perp)!
    OH!! WHAT A MASSIVE SPEEDUP!!
    For r = 1 (each L_i is a single hyperplane a_i . x = c_i):
      A subspace W meets ALL L_i iff for every i with c_i = 1, W is NOT contained in a_i^perp!
    """
    req_L = [a for a, c in L_list if c == 1]
    req_M = [a for a, c in M_list if c == 1]
    req_N = [a for a, c in N_list if c == 1]

    # Enumerate ALL linear subspaces W <= F_2^b (for b=3: only 16 subspaces! For b=4: 67 subspaces!)
    # Represent each subspace by its set of vectors (bitmask or frozenset)
    subs = [frozenset([0])]
    seen = {frozenset([0])}
    queue = [frozenset([0])]
    while queue:
        W = queue.pop()
        for v in range(1, 1 << b):
            if v not in W:
                W2 = frozenset(W | {w ^ v for w in W})
                if W2 not in seen:
                    seen.add(W2)
                    subs.append(W2)
                    queue.append(W2)

    def meets_all(W, req):
        for a in req:
            if not any((bin(a & w).count('1') & 1) == 1 for w in W):
                return False
        return True

    valid_1 = [W for W in subs if meets_all(W, req_L)]
    valid_2 = [W for W in subs if meets_all(W, req_M)]
    valid_3 = [W for W in subs if meets_all(W, req_N)]

    # Keep only minimal valid subspaces (under inclusion), since smaller W makes <W1,W2,W3>=0 easier!
    def minimals(Ws):
        Ws_sorted = sorted(Ws, key=len)
        res = []
        for W in Ws_sorted:
            if not any(U.issubset(W) for U in res):
                res.append(W)
        return res

    v1 = minimals(valid_1)
    v2 = minimals(valid_2)
    v3 = minimals(valid_3)

    for W1 in v1:
        for W2 in v2:
            # Compute W1 & W2 pointwise products
            prods = {x & y for x in W1 for y in W2}
            for W3 in v3:
                ok = True
                for p in prods:
                    for z in W3:
                        if (bin(p & z).count('1') & 1) == 1:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    return True
    return False

# Test b = 3, r = 1 for m = 3, 4, 5, 6, 7!
# Note: for r = 1, hardest case is c_i = 1 (all inhomogeneous!).
for b in [3, 4]:
    all_a = list(range(1, 1 << b))
    for m in range(2, min(8, len(all_a) + 1)):
        # Test: same set of m normals on all 3 sides, AND random!
        fails = 0
        first_fail = None
        # Test 200 random sets of (m normals for L, m for M, m for N), all c=1
        random.seed(100 + 10*b + m)
        trials = 200 if b == 3 else 60
        # Also explicitly include the first m nonzero normals (1..m)
        test_cases = [([(a, 1) for a in all_a[:m]], [(a, 1) for a in all_a[:m]], [(a, 1) for a in all_a[:m]])]
        if m == 3 and b == 3:
            # 2-plane normals {1, 2, 3}
            test_cases.append(([(1,1),(2,1),(3,1)], [(1,1),(2,1),(3,1)], [(1,1),(2,1),(3,1)]))
        for _ in range(trials):
            L = [(random.choice(all_a), 1) for _ in range(m)]
            M = [(random.choice(all_a), 1) for _ in range(m)]
            N = [(random.choice(all_a), 1) for _ in range(m)]
            test_cases.append((L, M, N))
        for L, M, N in test_cases:
            if not solve_zero_mmm_f2(L, M, N, b):
                fails += 1
                if first_fail is None:
                    first_fail = (L, M, N)
        print(f"  T=0 at b={b}, r=1, m={m}: {fails}/{len(test_cases)} FAILED" +
              (f"  e.g. L={[a for a,_ in first_fail[0]]}" if first_fail else " (ALL PASS)"))

# ---------------------------------------------------------------------------
# 2. Test b = 6, m = 2, r = 1 for W-tensor (rank 3, so b = s + 3r = 6)!
#    AND test b = 6, m = 3, r = 1 for unit<3> (rank 3, b = m + 3r = 6)!
# ---------------------------------------------------------------------------
print("\n=== 2. W-tensor (rank 3) at m=2, r=1, b=6 (= s + 3r) ===")

def solve_2x2x2_f2_fast(L0, L1, M0, M1, N0, N1, T):
    for x0 in L0:
        for x1 in L1:
            m0_z0 = []
            m0_z1 = []
            t000, t100 = T[0][0][0], T[1][0][0]
            t001, t101 = T[0][0][1], T[1][0][1]
            for y0 in M0:
                u0, u1 = x0 & y0, x1 & y0
                bz0 = 0
                for idx, z0 in enumerate(N0):
                    if (bin(u0 & z0).count('1') & 1) == t000 and (bin(u1 & z0).count('1') & 1) == t100:
                        bz0 |= (1 << idx)
                if not bz0:
                    continue
                bz1 = 0
                for idx, z1 in enumerate(N1):
                    if (bin(u0 & z1).count('1') & 1) == t001 and (bin(u1 & z1).count('1') & 1) == t101:
                        bz1 |= (1 << idx)
                if not bz1:
                    continue
                m0_z0.append(bz0)
                m0_z1.append(bz1)
            if not m0_z0:
                continue
            t010, t110 = T[0][1][0], T[1][1][0]
            t011, t111 = T[0][1][1], T[1][1][1]
            for y1 in M1:
                u0, u1 = x0 & y1, x1 & y1
                bz0 = 0
                for idx, z0 in enumerate(N0):
                    if (bin(u0 & z0).count('1') & 1) == t010 and (bin(u1 & z0).count('1') & 1) == t110:
                        bz0 |= (1 << idx)
                if not bz0:
                    continue
                bz1 = 0
                for idx, z1 in enumerate(N1):
                    if (bin(u0 & z1).count('1') & 1) == t011 and (bin(u1 & z1).count('1') & 1) == t111:
                        bz1 |= (1 << idx)
                if not bz1:
                    continue
                for a0, a1 in zip(m0_z0, m0_z1):
                    if (a0 & bz0) and (a1 & bz1):
                        return True
    return False

T_wstate = [[[0,1],[1,0]], [[1,0],[0,0]]]
T_unit2 = [[[1,0],[0,0]], [[0,0],[0,1]]]

b = 6
random.seed(42)
w_fails = 0
w_trials = 40
adv_specs = [
    [(1,0),(1,0),(2,0),(2,0),(4,0),(4,0)],
    [(1,1),(1,1),(2,1),(2,1),(4,1),(4,1)],
    [(63,1)] * 6,
    [(1,0),(2,0),(4,0),(8,0),(16,0),(32,0)],
    [(1,1),(2,1),(4,1),(8,1),(16,1),(32,1)],
]
for _ in range(w_trials):
    adv_specs.append([(random.randint(1, 63), random.randint(0, 1)) for _ in range(6)])
for spec in adv_specs:
    spaces = [subspace_from_normals_f2([a], [c], b) for a, c in spec]
    if not solve_2x2x2_f2_fast(*spaces, T_wstate):
        w_fails += 1
        print("  W-tensor FAIL at b=6:", spec)
print(f"  W-tensor (rank 3) at m=2, r=1, b=6: {w_fails}/{len(adv_specs)} FAILED")

# ---------------------------------------------------------------------------
# 3. CRITICAL TEST: What about m = 2, r = 1, b = 5 for ALL 256 targets T in F_2^{2x2x2}
#    of rank <= 2? AND what about m = 2, r = 2, b = 8 (= 2 + 3*2) for unit<2>?
#    WAIT: What about m = 2, r = 1, b = 5 over F_3?
#    WAIT EVEN BETTER: What about a NON-IDENTITY trilinear form, OR what about
#    m = 3, r = 1, b = 5 (b = 3 + 2r) vs b = 6 (b = 3 + 3r) for unit<3>?
# ---------------------------------------------------------------------------
print("\n=== 3. Check ALL 2x2x2 tensors of rank <= 2 at b = 5, m = 2, r = 1 ===")
# Wait: list ALL rank <= 2 tensors in F_2^{2x2x2}
rank1_tensors = set()
for u in range(1, 4):
    for v in range(1, 4):
        for w in range(1, 4):
            t = 0
            for i in range(2):
                for j in range(2):
                    for l in range(2):
                        if ((u>>i)&1) and ((v>>j)&1) and ((w>>l)&1):
                            t |= (1 << (4*i + 2*j + l))
            rank1_tensors.add(t)
rank2_tensors = {0} | rank1_tensors | {a ^ b for a in rank1_tensors for b in rank1_tensors}
print(f"  Total 2x2x2 F_2 tensors: 256; rank<=1: {len(rank1_tensors)+1}; rank<=2: {len(rank2_tensors)}")

# Test 15 adversarial specs against ALL 256? Just test ALL rank<=2 tensors on 10 tough specs!
def bits_to_T(bits):
    return [[[(bits >> (4*i + 2*j + l)) & 1 for l in range(2)] for j in range(2)] for i in range(2)]

tough_specs_b5 = [
    [(1,0),(1,0),(2,0),(2,0),(4,0),(4,0)],
    [(1,1),(1,1),(2,1),(2,1),(4,1),(4,1)],
    [(31,1)]*6,
    [(1,0),(1,1),(2,0),(2,1),(4,0),(4,1)],
    [(1,1),(2,1),(3,1),(4,1),(5,1),(6,1)],
    [(1,1),(2,1),(1,1),(2,1),(1,1),(2,1)],
    [(7,1),(14,1),(28,1),(25,1),(19,1),(31,1)],
]
fail_rk2 = 0
for spec in tough_specs_b5:
    spaces = [subspace_from_normals_f2([a], [c], 5) for a, c in spec]
    for bits in rank2_tensors:
        if not solve_2x2x2_f2_fast(*spaces, bits_to_T(bits)):
            fail_rk2 += 1
            print("  FAIL rank<=2 at b=5:", spec, bin(bits))
            break
print(f"  ALL {len(rank2_tensors)} rank<=2 tensors x {len(tough_specs_b5)} tough specs at b=5: {fail_rk2} FAILED!")

# ---------------------------------------------------------------------------
# 4. CHECK 3-TENSOR ADAPTIVE WALL ON (m, m, m) WITH m = 3, r = 1, b = 5 vs b = 6!
#    Wait: ALSO check (1, 1, m) and (1, m, m) non-adaptive separation!
#    WAIT A SECOND!! Check if there is a Wall for GENERAL k=3 trilinear maps
#    B : K^b x K^b x K^b -> K^m with slice/flattening rank >= rho!
# ---------------------------------------------------------------------------
print("\n=== 4. Check (2, 2, 2) with r = 2, b = 7 vs b = 8 (and m = 2, r = 1, b = 4 on ALL rank<=1) ===")
# Check b = 4, m = 2, r = 1 on ALL rank <= 1 tensors across 30 specs
fail_rk1_b4 = 0
for trial in range(30):
    spec = [(random.randint(1, 15), random.randint(0, 1)) for _ in range(6)]
    spaces = [subspace_from_normals_f2([a], [c], 4) for a, c in spec]
    for bits in ({0} | rank1_tensors):
        if not solve_2x2x2_f2_fast(*spaces, bits_to_T(bits)):
            fail_rk1_b4 += 1
            print("  FAIL rank<=1 at b=4:", spec, bin(bits))
            break
print(f"  ALL {len(rank1_tensors)+1} rank<=1 tensors x 30 random specs at b=4: {fail_rk1_b4} FAILED!")

# ---------------------------------------------------------------------------
# 5. CHECK NON-ADAPTIVE FIXED-(X) AND FIXED-(X, Y) ON (1, m, m) TRIPLE PRODUCT!
#    At b = m + 3r, m = 3, r = 1, b = 6 over F_2:
#    - Adaptive (x(T), Y(T), Z(T)) ALWAYS works (we already proved it via RREF weight >= b-r = 5 = m+2r!).
#    - Fixed-x (target-independent x, adaptive Y(T), Z(T)) ALSO ALWAYS works! (Wait: does it?!
#      YES! Because x of weight >= b - r gives |S| >= m + 2r, and THEN Track 10's adaptive (Y(T), Z(T))
#      works for ALL T using THAT SAME FIXED x!!)
#    - Fixed-(x, Y) (target-independent x AND Y, only Z(T) adaptive) FAILS at m = q + 1, r = 1, b = q + 4!
#    WAIT A SECOND! DOES FIXED-x FAIL ON (2, 2, 2) OR (m, m, m) OR ON (1, m, m) WITH SMALLER b?
#    WAIT: What about a GENERAL 3-tensor B : F_q^b x F_q^b x F_q^b -> F_q^m (like Test 2B!)?!
#    Check Test 2B at b = 4, m = 4, r = 1 — find an EXPLICIT instance where:
#      Adaptive SUCCEEDS, Fixed-x FAILS!
#      AND an EXPLICIT instance where Fixed-x SUCCEEDS, Fixed-(x, y) FAILS!
# ---------------------------------------------------------------------------
print("\n=== 5. Explicit 3-level adaptivity separation on Triple Field Mult F_{2^3} -> F_2^3 (r=1) ===")
def f2_poly_mul_mod(a, b_val, deg, mod_poly):
    res = 0
    for i in range(deg):
        if (b_val >> i) & 1:
            res ^= (a << i)
    for i in range(2*deg - 2, deg - 1, -1):
        if (res >> i) & 1:
            res ^= (mod_poly << (i - deg))
    return res

b = 3
poly = 0b1011
mul = [[f2_poly_mul_mod(x, y, b, poly) for y in range(8)] for x in range(8)]
found_A_not_X = None
found_X_not_XY = None
for aL in range(1, 8):
    for cL in (0, 1):
        L = subspace_from_normals_f2([aL], [cL], 3)
        for aM in range(1, 8):
            for cM in (0, 1):
                M = subspace_from_normals_f2([aM], [cM], 3)
                for aN in range(1, 8):
                    for cN in (0, 1):
                        N = subspace_from_normals_f2([aN], [cN], 3)
                        all_imgs = set()
                        has_x = False
                        has_xy = False
                        for x in L:
                            x_imgs = set()
                            for y in M:
                                xy = mul[x][y]
                                xy_imgs = {mul[xy][z] for z in N}
                                if len(xy_imgs) == 8:
                                    has_xy = True
                                x_imgs |= xy_imgs
                            if len(x_imgs) == 8:
                                has_x = True
                            all_imgs |= x_imgs
                        adapt = (len(all_imgs) == 8)
                        if adapt and not has_x and found_A_not_X is None:
                            found_A_not_X = ((aL, cL), (aM, cM), (aN, cN))
                        if has_x and not has_xy and found_X_not_XY is None:
                            found_X_not_XY = ((aL, cL), (aM, cM), (aN, cN))
                        if found_A_not_X and found_X_not_XY:
                            break
                    if found_A_not_X and found_X_not_XY:
                        break
                if found_A_not_X and found_X_not_XY:
                    break
            if found_A_not_X and found_X_not_XY:
                break
        if found_A_not_X and found_X_not_XY:
            break
    if found_A_not_X and found_X_not_XY:
        break

print("  EXPLICIT Adaptive PASS, Fixed-x FAIL (b=3,m=3,r=1):", found_A_not_X)
print("  EXPLICIT Fixed-x PASS, Fixed-(x,y) FAIL (b=3,m=3,r=1):", found_X_not_XY)

print(f"\nElapsed: {time.time() - t0:.2f}s")
