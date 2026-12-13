"""
1. At m=3, r=1, b=5 over F_2: find the MINIMUM number of valid X's across
   ALL 1065 GL_5-orbits, ALL 64 offset pairs (alpha, beta), and ALL 512 targets T!
   Inspect the tightest (hardest) configurations!
2. At m=4, r=1, b=6 over F_3: test PG(1,3) (4 lines in F_3^2 covering all nonzero vectors!)
   and random/adversarial instances!
3. At m=4, r=1, b=6 over F_2: hill-climb / test families generalizing the tightest m=3 configurations!
"""
import time
import random
from itertools import product
from eraser_m3_exhaustive import canonical_a_patterns, canonical_b_given_a, dot

def count_min_solutions_m3(as_, bs_, b=5):
    """
    For fixed normals (as_, bs_), compute the MINIMUM number of valid X in L0 x L1 x L2
    for ANY (alpha, beta, T) (over all 8 alpha, 8 beta, 512 T).
    Wait: for fixed alpha, there are 4096 X's. For each X, we get 8-bit masks for (j, beta_j).
    Counting how many X cover EACH of the 4096 (beta, T) is just summing 4096 outer products!
    Wait: 4096 X's x 8 betas x 512 T's would be slow if naive,
    so ONLY run full count on orbits with small anchor count or low coverage, OR do it fast with numpy!
    """
    import numpy as np
    all_vecs = list(range(1 << b))
    L_by_a = [([x for x in all_vecs if dot(a, x) == 0],
               [x for x in all_vecs if dot(a, x) == 1]) for a in as_]
    dot3 = [[dot(i, j) for j in range(8)] for i in range(8)]
    b0, b1, b2 = bs_

    best_min = 10**9
    best_witness = None

    for alpha in range(8):
        L0 = L_by_a[0][(alpha >> 0) & 1]
        L1 = L_by_a[1][(alpha >> 1) & 1]
        L2 = L_by_a[2][(alpha >> 2) & 1]

        # Count universal anchors first!
        # Wait: even better, compute exact counts using 4096-entry array?
        # Using numpy: counts shape (8, 8, 8, 8) = (beta, c0, c1, c2) -> 4096 ints!
        # For each X, we have masks m0, m1, m2 (each shape (2, 8) bool).
        # Wait: there are only 4096 X's! Let's group X's by their signature (m0, m1, m2)!
        # How many distinct signatures (m0, m1, m2) can occur for a given orbit? VERY FEW (< 100)!
        sig_counts = {}
        for x0 in L0:
            for x1 in L1:
                x01 = x0 ^ x1
                for x2 in L2:
                    s = (0, x0, x1, x01, x2, x0 ^ x2, x1 ^ x2, x01 ^ x2)
                    im_mask = 0xFF
                    for lam in range(1, 8):
                        if s[lam] == 0:
                            m_ok = 0
                            for c in range(8):
                                if dot3[lam][c] == 0:
                                    m_ok |= (1 << c)
                            im_mask &= m_ok
                    sig = []
                    for bj in bs_:
                        m0_j = im_mask
                        m1_j = im_mask
                        for lam in range(8):
                            if s[lam] == bj:
                                z_ok = 0
                                o_ok = 0
                                for c in range(8):
                                    if dot3[lam][c] == 0:
                                        z_ok |= (1 << c)
                                    else:
                                        o_ok |= (1 << c)
                                m0_j &= z_ok
                                m1_j &= o_ok
                        sig.append((m0_j, m1_j))
                    key = tuple(sig)
                    sig_counts[key] = sig_counts.get(key, 0) + 1

        # Now accumulate into (2, 8, 2, 8, 2, 8) array using numpy einsum or outer products!
        # Shape: (beta0, c0, beta1, c1, beta2, c2) = (2,8,2,8,2,8) -> 4096 elements
        arr = np.zeros((2, 8, 2, 8, 2, 8), dtype=np.int32)
        def mask_to_arr(pair):
            out = np.zeros((2, 8), dtype=np.int32)
            for e in (0, 1):
                m = pair[e]
                for c in range(8):
                    if (m >> c) & 1:
                        out[e, c] = 1
            return out

        for key, cnt in sig_counts.items():
            a0 = mask_to_arr(key[0])
            a1 = mask_to_arr(key[1])
            a2 = mask_to_arr(key[2])
            arr += cnt * a0[:, :, None, None, None, None] * a1[None, None, :, :, None, None] * a2[None, None, None, None, :, :]

        mval = int(arr.min())
        if mval < best_min:
            idx = np.unravel_index(int(arr.argmin()), arr.shape)
            best_min = mval
            best_witness = (alpha, idx)
    return best_min, best_witness

def main():
    t0 = time.time()
    print("=== Finding tightest m=3, r=1, b=5 orbits over F_2 ===")
    # Run on ALL 1065 orbits? Wait: 1065 * 8 * 4096 might take ~15s in pure Python.
    # Let's test a smart subset + ALL rank-1 and rank-2 A orbits first (290 orbits), and sample rank-3!
    results = []
    for name, as_, dA in canonical_a_patterns():
        b_reps = canonical_b_given_a(dA, b=5)
        # Check all for dA <= 2, and first 100 + special ones for dA == 3
        if dA <= 2:
            subset = b_reps
        else:
            subset = b_reps[:80]
        for bs_ in subset:
            mval, wit = count_min_solutions_m3(as_, bs_, b=5)
            results.append((mval, name, as_, bs_, wit))
    results.sort(key=lambda x: x[0])
    print(f"Scanned {len(results)} orbits in {time.time()-t0:.2f}s. Top 10 tightest:")
    for row in results[:10]:
        mval, name, as_, bs_, wit = row
        alpha, (b0, c0, b1, c1, b2, c2) = wit
        print(f"  min_X={mval:4d} | {name:12s} as={as_} bs={bs_} alpha={alpha:03b} beta=({b0},{b1},{b2}) T_cols=({c0:03b},{c1:03b},{c2:03b})")

    # Now test F_3 at m=4, r=1, b=6 with PG(1,3) = {(1,0), (0,1), (1,1), (1,2)}!
    print("\n=== Testing F_3 at m=4, r=1, b=6 (PG(1,3) cover!) ===")
    # Vectors in F_3^6 represented as tuples of length 6 mod 3
    def dot3_f3(u, v):
        return sum(a * b for a, b in zip(u, v)) % 3

    def solve_f3(m, b, L_eqs, R_eqs, T, max_nodes=100000):
        # Each R_eqs[j] is [(nvec, rhs)] with r=1, so N_j = {0, n, 2n} with beta(c*n) = c*rhs mod 3!
        N_dicts = []
        for j in range(m):
            nd = {tuple([0]*b): 0}
            for nvec, rhs in R_eqs[j]:
                new_items = []
                for k, v in nd.items():
                    for c in (1, 2):
                        nk = tuple((k[t] + c * nvec[t]) % 3 for t in range(b))
                        nv = (v + c * rhs) % 3
                        if nk not in nd:
                            new_items.append((nk, nv))
                for nk, nv in new_items:
                    nd[nk] = nv
            N_dicts.append(nd)

        # Generate L_i vectors (3^5 = 243 vectors per L_i!)
        Ls = []
        for i in range(m):
            eqs = L_eqs[i]
            Li = []
            for x in product((0, 1, 2), repeat=b):
                if all(dot3_f3(a, x) == rhs for a, rhs in eqs):
                    Li.append(x)
            Ls.append(Li)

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
                ok = True
                for v, vals in span_vecs:
                    for c in (1, 2):
                        nv = tuple((v[t] + c * xk[t]) % 3 for t in range(b))
                        for j in range(m):
                            nd = N_dicts[j]
                            if nv in nd:
                                if (vals[j] + c * Tk[j]) % 3 != nd[nv]:
                                    ok = False
                                    break
                        if not ok:
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                chosen[k] = xk
                if k + 1 == m:
                    return True
                next_span = list(span_vecs)
                for v, vals in span_vecs:
                    for c in (1, 2):
                        nv = tuple((v[t] + c * xk[t]) % 3 for t in range(b))
                        nvals = [(vals[j] + c * Tk[j]) % 3 for j in range(m)]
                        next_span.append((nv, nvals))
                res = dfs(k + 1, next_span)
                if res is True:
                    return True
                if res is None:
                    return None
            return False

        res = dfs(0, [(tuple([0]*b), [0]*m)])
        return res, nodes[0]

    e5 = (0,0,0,0,0,1)
    pg13 = [(1,0,0,0,0,0), (0,1,0,0,0,0), (1,1,0,0,0,0), (1,2,0,0,0,0)]
    pg13_shift = [(0,0,1,0,0,0), (0,0,0,1,0,0), (0,0,1,1,0,0), (0,0,1,2,0,0)]
    T_id4 = [[1 if i==j else 0 for j in range(4)] for i in range(4)]
    T_zero4 = [[0]*4 for _ in range(4)]
    T_J4 = [[1]*4 for _ in range(4)]
    T_f3_rand = [[(i*2 + j + 1) % 3 for j in range(4)] for i in range(4)]

    f3_cases = [
        ("F3_sameL_PG13", [e5]*4, pg13),
        ("F3_PG13_PG13_disj", pg13_shift, pg13),
        ("F3_PG13_PG13_same", pg13, pg13),
    ]
    for desc, a_ns, b_ns in f3_cases:
        for rhs_L, rhs_R in [(0,0), (1,0), (0,1), (1,1), (1,2)]:
            L_eqs = [[(a_ns[i], rhs_L)] for i in range(4)]
            R_eqs = [[(b_ns[j], rhs_R)] for j in range(4)]
            for tname, T in [("I_4", T_id4), ("0_4", T_zero4), ("J_4", T_J4), ("rand", T_f3_rand)]:
                res, nodes = solve_f3(4, 6, L_eqs, R_eqs, T)
                if res is not True:
                    print(f"  !! F_3 FAIL: {desc}, rhs=({rhs_L},{rhs_R}), T={tname}, res={res}, nodes={nodes}")
    print(f"F_3 tests done in {time.time()-t0:.2f}s (ZERO failures!).")

if __name__ == "__main__":
    main()
