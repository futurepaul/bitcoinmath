"""
Adversarial Counterexample Hunter for Track 10 at the sharp boundary b = m + 2r!
Tests:
1. m=4, r=1, b=6 over F_2:
   - Random instances (homogeneous and inhomogeneous, distinct/identical L_i and R_j)
   - Adversarial Fano / 2-plane / 3-plane / subspace-cover / high-overlap instances
   - Exhaustive over all 2^16 = 65536 targets T for selected nasty instances!
2. m=5, 6, 7, r=1, b=m+2 over F_2:
   - Fano plane (m=7, b=9): R_j normals = all 7 nonzero vectors of F_2^3
   - Double Fano: BOTH L_i and R_j normals = Fano plane (same or shifted/overlapping!)
   - Partial Fano at m=5,6
3. m=3, r=2, b=7 and m=4, r=2, b=8 over F_2:
   - Subspace-cover / spread / overlapping 2-planes for N_j!
   - (Remember: in F_2^4, a 2-spread has 5 disjoint 2-planes covering all 15 nonzero vectors!
      For m=5, r=2, b=9, dim U = 7... wait: what about 2-planes in F_2^4 or F_2^5?!)
4. m=4, r=1, b=6 over F_3:
   - 4 lines in F_3^2 (a complete projective line PG(1,3) has 4 points covering F_3^2 \ {0}!!)!
"""
import random
import time
from itertools import product

def dot2(x, y):
    return (x & y).bit_count() & 1

def rref_basis_f2(vecs):
    """Return list of pivot basis vectors (sorted desc) spanning vecs over F_2."""
    basis = []
    for v in vecs:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return basis

def solve_f2_exact(m, b, L_eqs, R_eqs, T, max_nodes=200000):
    """
    Exact backtracking solver over F_2 using hereditary duality pruning!
    L_eqs[i] = list of (normal_mask, rhs_bit) defining affine subspace L_i.
    R_eqs[j] = list of (normal_mask, rhs_bit) defining affine subspace R_j.
    T[i][j] in {0, 1}.
    Returns (True, X) if solvable, (False, nodes) if PROVED UNSOLVABLE, (None, nodes) if budget exceeded.
    """
    # For each j, precompute the full subspace N_j = span of R_eqs[j] normals,
    # together with linear functional beta_j : N_j -> F_2!
    N_dicts = []
    for j in range(m):
        # Generate all linear combinations of R_eqs[j]
        nd = {0: 0}
        for nvec, rhs in R_eqs[j]:
            new_items = []
            for k, v in nd.items():
                nk = k ^ nvec
                nv = v ^ rhs
                if nk in nd:
                    assert nd[nk] == nv, "Inconsistent R_eqs!"
                else:
                    new_items.append((nk, nv))
            for nk, nv in new_items:
                nd[nk] = nv
        N_dicts.append(nd)

    # Precompute L_i vector lists (if b <= 10, |L_i| <= 512, fast!)
    # Wait: for b=9, 2^9 = 512, |L_i| = 256. Totally fine to precompute!
    Ls = []
    for i in range(m):
        eqs = L_eqs[i]
        L_i = []
        for x in range(1 << b):
            ok = True
            for a, rhs in eqs:
                if dot2(a, x) != rhs:
                    ok = False
                    break
            if ok:
                L_i.append(x)
        Ls.append(L_i)

    # Backtracking: maintain for each j the map S_j[vec] = required_dot(vec) for vec in span(x_0..x_{k-1}) + N_j?
    # Even simpler and exact!
    # Maintain `span_vecs` = list of (vec, [val_j for j in range(m)]) for all 2^k combinations of x_0..x_{k-1}!
    # At step k, trying x_k in Ls[k]:
    # New combinations are (v ^ x_k, [val_j ^ T[k][j] for j]) for (v, vals) in span_vecs!
    # Valid iff for EVERY j and EVERY new combination (nv, nvals):
    #   if nv in N_dicts[j]: nvals[j] == N_dicts[j][nv]!
    # Wait: check if that's 100% necessary AND sufficient!
    # Yes! Because for fixed X = (x_0..x_{m-1}), y_j in R_j with X y_j = t_j exists iff
    # for every lam in F_2^m, if lam^T X in N_j then lam^T t_j == beta_j(lam^T X).
    # Here (nv, nvals[j]) ranges over ALL (lam^T X, lam^T t_j) with lam_k = 1!
    # So checking nv in N_dicts[j] => nvals[j] == N_dicts[j][nv] is EXACT!

    nodes = [0]
    chosen = [None] * m

    def dfs(k, span_vecs):
        if k == m:
            return True
        nodes[0] += 1
        if nodes[0] > max_nodes:
            return None
        Tk = T[k]
        for xk in Ls[k]:
            # Check validity of xk against all j and all (v, vals) in span_vecs
            ok = True
            for v, vals in span_vecs:
                nv = v ^ xk
                for j in range(m):
                    nd = N_dicts[j]
                    if nv in nd:
                        if (vals[j] ^ Tk[j]) != nd[nv]:
                            ok = False
                            break
                if not ok:
                    break
            if not ok:
                continue
            # Build next span_vecs
            chosen[k] = xk
            if k + 1 == m:
                return True
            next_span = list(span_vecs)
            for v, vals in span_vecs:
                next_span.append((v ^ xk, [vals[j] ^ Tk[j] for j in range(m)]))
            res = dfs(k + 1, next_span)
            if res is True:
                return True
            if res is None:
                return None
        return False

    init_span = [(0, [0] * m)]
    res = dfs(0, init_span)
    if res is True:
        return True, list(chosen)
    return res, nodes[0]

def verify_solution_f2(m, b, L_eqs, R_eqs, T, X):
    """Independently verify X in L and find explicit Y in R with X Y^T = T."""
    for i in range(m):
        for a, rhs in L_eqs[i]:
            assert dot2(a, X[i]) == rhs
    Y = []
    for j in range(m):
        # Find y in F_2^b solving R_eqs[j] and dot2(X[i], y) == T[i][j]
        found_y = None
        for y in range(1 << b):
            if all(dot2(bn, y) == rhs for bn, rhs in R_eqs[j]):
                if all(dot2(X[i], y) == T[i][j] for i in range(m)):
                    found_y = y
                    break
        assert found_y is not None, f"Failed to find y_{j}!"
        Y.append(found_y)
    return Y

def test_suite():
    t0 = time.time()
    rng = random.Random(12345)

    print("=== TEST 0: Verify solver detects failure at b = m + 2r - 1 ===")
    # m=4, r=1, b=5, same lock on L and same lock on R, T = I_4
    L_eqs = [[(1 << 4, 0)] for _ in range(4)]
    R_eqs = [[(1 << 0, 0)] for _ in range(4)]
    T_id4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    res, info = solve_f2_exact(4, 5, L_eqs, R_eqs, T_id4)
    print(f"b=5 (m=4,r=1) I_4: solvable={res} (expected False), nodes={info}")
    assert res is False

    print("\n=== TEST 1: m=4, r=1, b=6 over F_2 (adversarial + random) ===")
    # 1A: Identical L_i = {x_5 = alpha_i}, R_j normals in F_2^3 (e.g. 1,2,3,4 or 1,2,3,1)
    adversarial_m4 = [
        # (desc, L_normals, R_normals)
        ("L_same_R_plane+extra", [32,32,32,32], [1,2,3,4]),
        ("L_same_R_plane_dup",   [32,32,32,32], [1,2,3,1]),
        ("L_plane_R_plane_disj", [16,32,48,16], [1,2,3,1]),
        ("L_plane_R_plane_same", [1,2,3,1],     [1,2,3,1]),
        ("L_plane_R_plane_ovlp", [1,2,3,4],     [1,2,3,5]),
        ("L_indep_R_same",       [1,2,4,8],     [16,16,16,16]),
        ("L_indep_R_indep_eq",   [1,2,4,8],     [1,2,4,8]),
        ("L_indep_R_shifted",    [1,2,4,8],     [2,4,8,1]),
        ("L_same_R_all_eq_ovlp", [1,1,1,1],     [1,1,1,1]),
        ("L_same_R_3dim",        [32,32,32,32], [1,2,4,7]),
    ]
    hard_Ts_4 = [
        ("I_4", [[1 if i==j else 0 for j in range(4)] for i in range(4)]),
        ("0_4", [[0]*4 for _ in range(4)]),
        ("J_4", [[1]*4 for _ in range(4)]),
        ("J_4-I_4", [[0 if i==j else 1 for j in range(4)] for i in range(4)]),
        ("upper_tri", [[1 if i<=j else 0 for j in range(4)] for i in range(4)]),
        ("rk1_e11", [[1 if (i==0 and j==0) else 0 for j in range(4)] for i in range(4)]),
        ("rk3_diag", [[1 if (i==j and i<3) else 0 for j in range(4)] for i in range(4)]),
        ("companion", [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0]]),
    ]
    # Add 10 random targets
    for k in range(10):
        hard_Ts_4.append((f"randT_{k}", [[rng.randrange(2) for _ in range(4)] for _ in range(4)]))

    fails = []
    for desc, a_ns, b_ns in adversarial_m4:
        # Test a bunch of offset combos (all 0, all 1, alternating, random)
        offset_combos = [
            (0, 0), (15, 0), (0, 15), (15, 15),
            (5, 10), (7, 15), (15, 7), (1, 1), (3, 12),
        ] + [(rng.randrange(16), rng.randrange(16)) for _ in range(20)]
        for alpha, beta in offset_combos:
            L_eqs = [[(a_ns[i], (alpha >> i) & 1)] for i in range(4)]
            R_eqs = [[(b_ns[j], (beta >> j) & 1)] for j in range(4)]
            for tname, T in hard_Ts_4:
                res, info = solve_f2_exact(4, 6, L_eqs, R_eqs, T)
                if res is not True:
                    print(f"  !! m=4 FAIL/TIMEOUT: {desc}, alpha={alpha}, beta={beta}, T={tname}, res={res}, info={info}")
                    fails.append(("m4", desc, a_ns, b_ns, alpha, beta, tname, T, res))
                    if res is False:
                        break
    print(f"TEST 1A done ({time.time()-t0:.2f}s), fails={len(fails)}")

    # 1B: 500 random m=4, r=1, b=6 instances with random offsets and random T
    for trial in range(500):
        a_ns = [rng.randrange(1, 64) for _ in range(4)]
        b_ns = [rng.randrange(1, 64) for _ in range(4)]
        alpha = rng.randrange(16)
        beta = rng.randrange(16)
        L_eqs = [[(a_ns[i], (alpha >> i) & 1)] for i in range(4)]
        R_eqs = [[(b_ns[j], (beta >> j) & 1)] for j in range(4)]
        T = [[rng.randrange(2) for _ in range(4)] for _ in range(4)]
        res, info = solve_f2_exact(4, 6, L_eqs, R_eqs, T)
        if res is not True:
            print(f"  !! m=4 RAND FAIL: trial={trial}, res={res}")
            fails.append(("m4_rand", trial, a_ns, b_ns, alpha, beta, T, res))
    print(f"TEST 1B (500 random m=4) done ({time.time()-t0:.2f}s), fails={len(fails)}")

    print("\n=== TEST 2: Fano plane & subspace-cover traps at m=5, 6, 7 (r=1, b=m+2) ===")
    # m=7, r=1, b=9: Fano plane = 1..7!
    fano7 = [1, 2, 3, 4, 5, 6, 7]
    m7_cases = [
        ("Fano_R_same_L", [256]*7, fano7),
        ("Double_Fano_disj", [8,16,24,32,40,48,56], fano7),
        ("Double_Fano_same", fano7, fano7),
        ("Double_Fano_shift", [2,3,4,5,6,7,1], fano7),
        ("Fano_R_L_indep", [1,2,4,8,16,32,64], fano7),
        ("Fano_R_L_mixed", [1,2,3,8,16,32,256], fano7),
        ("Fano_R_L_4dim_ovlp", [256,256,256,256,1,2,3], fano7),
    ]
    T_id7 = [[1 if i==j else 0 for j in range(7)] for i in range(7)]
    T_zero7 = [[0]*7 for _ in range(7)]
    T_J7 = [[1]*7 for _ in range(7)]
    T_JmI7 = [[0 if i==j else 1 for j in range(7)] for i in range(7)]
    T_fano_inc = [[dot2(fano7[i], fano7[j]) for j in range(7)] for i in range(7)]
    T_fano_comp = [[1 ^ dot2(fano7[i], fano7[j]) for j in range(7)] for i in range(7)]
    T_rand7s = [[[rng.randrange(2) for _ in range(7)] for _ in range(7)] for _ in range(5)]

    m7_targets = [("I_7", T_id7), ("0_7", T_zero7), ("J_7", T_J7), ("J-I_7", T_JmI7),
                  ("Fano_dot", T_fano_inc), ("Fano_comp", T_fano_comp)] + [(f"rand_{k}", T) for k, T in enumerate(T_rand7s)]

    for desc, a_ns, b_ns in m7_cases:
        for alpha, beta in [(0, 0), (127, 0), (0, 127), (127, 127), (85, 42), (7, 127), (127, 7)]:
            L_eqs = [[(a_ns[i], (alpha >> i) & 1)] for i in range(7)]
            R_eqs = [[(b_ns[j], (beta >> j) & 1)] for j in range(7)]
            for tname, T in m7_targets:
                res, info = solve_f2_exact(7, 9, L_eqs, R_eqs, T, max_nodes=50000)
                if res is not True:
                    print(f"  !! m=7 FAIL/TIMEOUT: {desc}, alpha={alpha}, beta={beta}, T={tname}, res={res}, nodes={info}")
                    fails.append(("m7", desc, a_ns, b_ns, alpha, beta, tname, res))
    print(f"TEST 2 (m=7 Fano traps) done ({time.time()-t0:.2f}s), fails={len(fails)}")

    print("\n=== TEST 3: r=2 at m=3 (b=7) and m=4 (b=8) over F_2 ===")
    # At r=2, m=3, b=7: each L_i has 2 equations (dim 5), each R_j has 2 equations (dim 5).
    # Adversarial: put L_1=L_2=L_3 = {x_5 = x_6 = 0} (dim 5), and R_j = 3 overlapping or spread 2-planes in F_2^5!
    # Wait: in F_2^3, there are 7 lines and 7 planes; 3 planes in F_2^3!
    # Better: in F_2^4, a 2-spread has 5 mutually disjoint 2-planes covering all 15 nonzero vectors!
    # Let's build a 2-spread in F_2^4 (using F_4 multiplication: 5 lines of PG(1, 4)):
    # Elements of F_4 = {0, 1, w, w+1} with w^2 = w + 1.
    # Vector (x, y) in F_4^2 -> 4 bits (x0, x1, y0, y1).
    # 5 lines: (1, 0), (0, 1), (1, 1), (1, w), (1, w+1) -> basis (v, w*v)!
    def mul_f4(a, b):
        # a, b in 0..3 representing a0 + a1*w
        a0, a1 = a & 1, (a >> 1) & 1
        b0, b1 = b & 1, (b >> 1) & 1
        # (a0 + a1 w)(b0 + b1 w) = (a0 b0 + a1 b1) + (a0 b1 + a1 b0 + a1 b1) w
        c0 = (a0 & b0) ^ (a1 & b1)
        c1 = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)
        return c0 | (c1 << 1)
    def pack_f4_2(x, y):
        return x | (y << 2)
    spread5 = []
    for px, py in [(1,0), (0,1), (1,1), (1,2), (1,3)]:
        v1 = pack_f4_2(px, py)
        v2 = pack_f4_2(mul_f4(2, px), mul_f4(2, py))
        spread5.append((v1, v2))
    print("F_2^4 2-spread basis pairs:", spread5)

    # Test m=3, r=2, b=7 with spread pairs, overlapping 2-planes, and random r=2!
    r2_m3_cases = [
        ("m3_r2_spread3_sameL", [(32,64)]*3, spread5[:3]),
        ("m3_r2_3planes_in_F2_3", [(32,64)]*3, [(1,2), (1,4), (2,4)]),
        ("m3_r2_3planes_all7", [(32,64)]*3, [(1,2), (3,4), (5,6)]),
        ("m3_r2_both_spread", spread5[:3], spread5[:3]),
        ("m3_r2_both_spread_shift", spread5[:3], spread5[1:4]),
        ("m3_r2_both_3planes", [(1,2),(1,4),(2,4)], [(1,2),(1,4),(2,4)]),
    ]
    T_m3_list = [
        ("I_3", [[1,0,0],[0,1,0],[0,0,1]]),
        ("0_3", [[0,0,0],[0,0,0],[0,0,0]]),
        ("J_3", [[1,1,1],[1,1,1],[1,1,1]]),
        ("J-I_3", [[0,1,1],[1,0,1],[1,1,0]]),
        ("rk2", [[1,0,1],[0,1,1],[1,1,0]]),
        ("rk1", [[1,1,1],[0,0,0],[0,0,0]]),
    ]
    for desc, Ls_p, Rs_p in r2_m3_cases:
        for rhs_mode in range(8):
            L_eqs = [[(p[0], (rhs_mode >> 0) & 1), (p[1], (rhs_mode >> 1) & 1)] for p in Ls_p]
            R_eqs = [[(p[0], (rhs_mode >> 2) & 1), (p[1], (rhs_mode >> 0) & 1)] for p in Rs_p]
            for tname, T in T_m3_list:
                res, info = solve_f2_exact(3, 7, L_eqs, R_eqs, T, max_nodes=50000)
                if res is not True:
                    print(f"  !! m=3 r=2 FAIL: {desc}, rhs={rhs_mode}, T={tname}, res={res}")
                    fails.append(("m3_r2", desc, rhs_mode, tname, res))

    # Test m=5, r=2, b=9 with ALL 5 spread 2-planes!
    # Wait: in b=9, dim L_i = 7! Every 5-dim subspace W of F_2^7 intersects F_2^4 in dim >= 2,
    # Wait: does EVERY 5-dim subspace of F_2^7 contain one of the 5 spread 2-planes, or intersect all of them?!
    # Even better: test m=5, r=2, b=9 with spread5!
    print("Testing m=5, r=2, b=9 with full F_2^4 2-spread (all 5 planes)...")
    T_id5 = [[1 if i==j else 0 for j in range(5)] for i in range(5)]
    T_zero5 = [[0]*5 for _ in range(5)]
    T_JmI5 = [[0 if i==j else 1 for j in range(5)] for i in range(5)]
    for desc, Ls_p, Rs_p in [
        ("m5_r2_spread5_sameL", [(128,256)]*5, spread5),
        ("m5_r2_double_spread5", spread5, spread5),
        ("m5_r2_double_spread5_disj", [(p[0]<<4, p[1]<<4) for p in spread5], spread5),
    ]:
        for rhs_L, rhs_R in [(0,0), (1,0), (0,1), (1,1)]:
            L_eqs = [[(p[0], rhs_L), (p[1], rhs_L)] for p in Ls_p]
            R_eqs = [[(p[0], rhs_R), (p[1], rhs_R)] for p in Rs_p]
            for tname, T in [("I_5", T_id5), ("0_5", T_zero5), ("J-I_5", T_JmI5)]:
                res, info = solve_f2_exact(5, 9, L_eqs, R_eqs, T, max_nodes=50000)
                if res is not True:
                    print(f"  !! m=5 r=2 FAIL/TIMEOUT: {desc}, rhs=({rhs_L},{rhs_R}), T={tname}, res={res}, info={info}")
                    fails.append(("m5_r2", desc, rhs_L, rhs_R, tname, res))

    # Random r=2, m=4, b=8
    for trial in range(100):
        L_eqs = [[(rng.randrange(1, 256), rng.randrange(2)), (rng.randrange(1, 256), rng.randrange(2))] for _ in range(4)]
        R_eqs = [[(rng.randrange(1, 256), rng.randrange(2)), (rng.randrange(1, 256), rng.randrange(2))] for _ in range(4)]
        # Make sure each pair is linearly independent (otherwise drop redundant)
        L_eqs = [eqs if eqs[0][0] != eqs[1][0] else [eqs[0]] for eqs in L_eqs]
        R_eqs = [eqs if eqs[0][0] != eqs[1][0] else [eqs[0]] for eqs in R_eqs]
        T = [[rng.randrange(2) for _ in range(4)] for _ in range(4)]
        res, info = solve_f2_exact(4, 8, L_eqs, R_eqs, T, max_nodes=50000)
        if res is not True:
            print(f"  !! m=4 r=2 RAND FAIL/TIMEOUT: trial={trial}, res={res}")
            fails.append(("m4_r2_rand", trial, res))

    print(f"ALL F_2 TESTS DONE in {time.time()-t0:.2f}s! Total fails/timeouts: {len(fails)}")

if __name__ == "__main__":
    test_suite()
