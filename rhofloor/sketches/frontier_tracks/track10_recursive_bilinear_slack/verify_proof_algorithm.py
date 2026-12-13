"""
Direct constructive implementation of our Track 10 Proof at sharp width b = m + 2r over F_2!
Verifies EVERY SINGLE STEP of:
1. Schur complement peeling (T != 0)
2. Zero-target solver (T == 0):
   - m <= 3: greedy 0-in-L_k vs 0-notin-L_k avoidance
   - m >= 4: random d = r + floor(m/2) tuple w_1..w_d in E^d
3. Exact reconstruction of X in prod L_i, Y in prod R_j with X Y^T = T!
"""
import random
import time

def dot2(x, y):
    return (x & y).bit_count() & 1

def rref_f2(rows, ncols):
    """Gaussian elimination over F_2 on list of bitmasks (length ncols). Returns (basis, piv_cols)."""
    rows = list(rows)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= rows[r]
        piv_cols.append(c)
        r += 1
    return rows[:r], piv_cols

def solve_linear_f2(eqs, ncols):
    """
    Solve system of linear equations over F_2: list of (mask, rhs_bit).
    Returns (particular_sol, kernel_basis) or None if inconsistent.
    """
    # Augmented matrix: bit ncols is rhs
    aug = [m | (rhs << ncols) for m, rhs in eqs]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(aug)):
            if (aug[i] >> c) & 1:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(len(aug)):
            if i != r and ((aug[i] >> c) & 1):
                aug[i] ^= aug[r]
        piv_cols.append(c)
        r += 1
    # Check inconsistency
    for i in range(r, len(aug)):
        if (aug[i] >> ncols) & 1:
            return None
    # Particular solution: free vars = 0, pivot var c = rhs of its row
    part = 0
    for idx, c in enumerate(piv_cols):
        if (aug[idx] >> ncols) & 1:
            part |= (1 << c)
    # Kernel basis: one vector per free column
    piv_set = set(piv_cols)
    ker = []
    for fc in range(ncols):
        if fc in piv_set:
            continue
        v = 1 << fc
        for idx, pc in enumerate(piv_cols):
            if (aug[idx] >> fc) & 1:
                v |= (1 << pc)
        ker.append(v)
    return part, ker

def in_span_f2(v, basis):
    """Check if bitmask v is in F_2-span of basis."""
    b, _ = rref_f2(basis, 64)
    # Reduce v by b
    # Actually simpler: use MSB elimination
    msb_basis = []
    for x in basis:
        y = x
        for mb in msb_basis:
            if (y ^ mb) < y:
                y ^= mb
        if y:
            msb_basis.append(y)
            msb_basis.sort(reverse=True)
    y = v
    for mb in msb_basis:
        if (y ^ mb) < y:
            y ^= mb
    return y == 0

def span_intersect_affine_f2(W_basis, L_eqs, ncols):
    """Find a vector in span(W_basis) satisfying L_eqs = [(normal, rhs)], or None."""
    d = len(W_basis)
    # Unknowns are c_0..c_{d-1} in F_2: sum_t c_t * W_basis[t] satisfies <a, sum c_t w_t> = rhs
    eqs = []
    for a, rhs in L_eqs:
        mask = 0
        for t, wt in enumerate(W_basis):
            if dot2(a, wt):
                mask |= (1 << t)
        eqs.append((mask, rhs))
    sol = solve_linear_f2(eqs, d)
    if sol is None:
        return None
    c_mask, _ = sol
    x = 0
    for t in range(d):
        if (c_mask >> t) & 1:
            x ^= W_basis[t]
    return x

def sample_affine_f2(part, ker, rng):
    x = part
    for v in ker:
        if rng.getrandbits(1):
            x ^= v
    return x

def solve_track10_proof(m, r, b_orig, E_eqs, F_eqs, L_eqs, R_eqs, T, rng):
    """
    Constructive proof over F_2 with ambient coordinates in F_2^{b_orig}:
    E = {x : E_eqs(x) = 0} (dim b), F = {y : F_eqs(y) = 0} (dim b),
    with nondegenerate dot product on E x F.
    L_eqs[i] = list of (a, rhs) INSIDE ambient F_2^{b_orig} (so L_i = E cap {a.x = rhs}).
    R_eqs[j] = list of (bn, rhs) INSIDE ambient F_2^{b_orig} (so R_j = F cap {bn.y = rhs}).
    Returns (X, Y) with x_i in L_i, y_j in R_j, and dot2(x_i, y_j) = T[i][j].
    """
    if m == 0:
        return [], []

    # Check if T == 0
    nz = None
    for i in range(m):
        for j in range(m):
            if T[i][j] != 0:
                nz = (i, j)
                break
        if nz is not None:
            break

    # Compute ambient affine descriptions for L_i and R_j:
    L_full = [E_eqs + L_eqs[i] for i in range(m)]
    R_full = [F_eqs + R_eqs[j] for j in range(m)]
    L_sols = [solve_linear_f2(eqs, b_orig) for eqs in L_full]
    R_sols = [solve_linear_f2(eqs, b_orig) for eqs in R_full]
    assert all(s is not None for s in L_sols), "Empty L_i!"
    assert all(s is not None for s in R_sols), "Empty R_j!"

    # Compute N_j = {x in E : forall v in V_j, dot2(x, v) == 0}
    # and M_i = {y in F : forall u in U_i, dot2(u, y) == 0}
    N_bases = []
    for j in range(m):
        _, Vj = R_sols[j]
        eqs_Nj = E_eqs + [(v, 0) for v in Vj]
        _, Nj_basis = solve_linear_f2(eqs_Nj, b_orig)
        assert len(Nj_basis) <= r, f"dim N_j = {len(Nj_basis)} > r = {r}"
        N_bases.append(Nj_basis)

    M_bases = []
    for i in range(m):
        _, Ui = L_sols[i]
        eqs_Mi = F_eqs + [(u, 0) for u in Ui]
        _, Mi_basis = solve_linear_f2(eqs_Mi, b_orig)
        assert len(Mi_basis) <= r, f"dim M_i = {len(Mi_basis)} > r = {r}"
        M_bases.append(Mi_basis)

    if nz is None:
        # CASE T == 0!
        if m <= 3:
            # Subcase 3B-1: greedy W_k = span(x_0..x_{k-1}) avoiding N_j!
            X = []
            W = []
            for k in range(m):
                # Check if 0 in L_k
                if all(rhs == 0 for _, rhs in L_full[k]):
                    X.append(0)
                    continue
                part_k, ker_k = L_sols[k]
                # Find xk in L_k avoiding N_j + W for all j
                S_bases = [N_bases[j] + W for j in range(m)]
                xk = None
                # Random sampling succeeds with prob > 1/4!
                for _ in range(500):
                    cand = sample_affine_f2(part_k, ker_k, rng)
                    if all(not in_span_f2(cand, sb) for sb in S_bases):
                        xk = cand
                        break
                assert xk is not None, f"Greedy T=0 failed at m={m}, k={k}!"
                X.append(xk)
                W.append(xk)
            # Now solve y_j in W^perp cap R_j!
            W_perp_eqs = [(w, 0) for w in W]
            Y = []
            for j in range(m):
                sol = solve_linear_f2(R_full[j] + W_perp_eqs, b_orig)
                assert sol is not None, f"W^perp cap R_{j} empty!"
                Y.append(sol[0])
            return X, Y
        else:
            # Subcase 3B-2: random d = r + m // 2 vectors in E!
            _, E_basis = solve_linear_f2(E_eqs, b_orig)
            d = r + (m // 2)
            for attempt in range(5000):
                W_vecs = [sample_affine_f2(0, E_basis, rng) for _ in range(d)]
                # Check W cap L_i != empty for all i
                X = []
                ok = True
                for i in range(m):
                    xi = span_intersect_affine_f2(W_vecs, L_full[i], b_orig)
                    if xi is None:
                        ok = False
                        break
                    X.append(xi)
                if not ok:
                    continue
                # Check W^perp cap R_j != empty for all j
                W_perp_eqs = [(w, 0) for w in W_vecs]
                Y = []
                for j in range(m):
                    sol = solve_linear_f2(R_full[j] + W_perp_eqs, b_orig)
                    if sol is None:
                        ok = False
                        break
                    Y.append(sol[0])
                if ok:
                    return X, Y
            raise RuntimeError(f"Random subspace T=0 failed after 5000 attempts at m={m}, r={r}!")

    # CASE T != 0: Schur complement peeling at (i0, j0)!
    i0, j0 = nz
    # Step 2a: pick x_{i0} in L_{i0} avoiding all N_j (j=0..m-1)
    part_i0, ker_i0 = L_sols[i0]
    x_i0 = None
    for _ in range(500):
        cand = sample_affine_f2(part_i0, ker_i0, rng)
        if all(not in_span_f2(cand, N_bases[j]) for j in range(m)):
            x_i0 = cand
            break
    assert x_i0 is not None, "Step 2a failed!"

    # Step 2b: pick y_{j0} in R_{j0}^* = {y in R_{j0} : dot(x_{i0}, y) == 1} avoiding M_i for i != i0
    R_j0_star = solve_linear_f2(R_full[j0] + [(x_i0, 1)], b_orig)
    assert R_j0_star is not None, "R_j0_star empty!"
    part_j0s, ker_j0s = R_j0_star
    y_j0 = None
    for _ in range(500):
        cand = sample_affine_f2(part_j0s, ker_j0s, rng)
        if all(not in_span_f2(cand, M_bases[i]) for i in range(m) if i != i0):
            y_j0 = cand
            break
    assert y_j0 is not None, "Step 2b failed!"
    assert dot2(x_i0, y_j0) == 1

    # Step 2c: Schur complement reduction!
    E_eqs_new = E_eqs + [(y_j0, 0)]
    F_eqs_new = F_eqs + [(x_i0, 0)]
    rem_i = [i for i in range(m) if i != i0]
    rem_j = [j for j in range(m) if j != j0]

    # For i != i0: x_i = T[i][j0] * x_i0 + x'_i in L_i
    # <=> a . (T[i][j0] * x_i0 + x'_i) = rhs <=> a . x'_i = rhs ^ (T[i][j0] & dot(a, x_i0))!
    L_eqs_new = []
    for i in rem_i:
        t_ij0 = T[i][j0]
        L_eqs_new.append([(a, rhs ^ (t_ij0 & dot2(a, x_i0))) for a, rhs in L_eqs[i]])

    R_eqs_new = []
    for j in rem_j:
        t_i0j = T[i0][j]
        R_eqs_new.append([(bn, rhs ^ (t_i0j & dot2(bn, y_j0))) for bn, rhs in R_eqs[j]])

    T_new = [[T[i][j] ^ (T[i][j0] & T[i0][j]) for j in rem_j] for i in rem_i]

    X_sub, Y_sub = solve_track10_proof(m - 1, r, b_orig, E_eqs_new, F_eqs_new, L_eqs_new, R_eqs_new, T_new, rng)

    X = [None] * m
    Y = [None] * m
    X[i0] = x_i0
    Y[j0] = y_j0
    for idx, i in enumerate(rem_i):
        X[i] = X_sub[idx] ^ (x_i0 if T[i][j0] else 0)
    for idx, j in enumerate(rem_j):
        Y[j] = Y_sub[idx] ^ (y_j0 if T[i0][j] else 0)
    return X, Y

def run_tests():
    t0 = time.time()
    rng = random.Random(20261213)
    tests_passed = 0

    def check(m, r, L_eqs, R_eqs, T):
        nonlocal tests_passed
        b = m + 2 * r
        X, Y = solve_track10_proof(m, r, b, [], [], L_eqs, R_eqs, T, rng)
        for i in range(m):
            for a, rhs in L_eqs[i]:
                assert dot2(a, X[i]) == rhs
        for j in range(m):
            for bn, rhs in R_eqs[j]:
                assert dot2(bn, Y[j]) == rhs
        for i in range(m):
            for j in range(m):
                assert dot2(X[i], Y[j]) == T[i][j]
        tests_passed += 1

    # 1. Test ALL combinations of (m, r) with random full-rank, singular, and ZERO T (inhomogeneous!)
    for m in range(1, 10):
        for r in range(0, 5):
            b = m + 2 * r
            for mode in ("zero", "id", "rank1", "rand"):
                L_eqs = []
                R_eqs = []
                for _ in range(m):
                    # Generate r linearly independent equations with RHS=1 (maximally inhomogeneous!)
                    eqsL = []
                    vecs = []
                    while len(eqsL) < r:
                        v = rng.randrange(1, 1 << b)
                        if not in_span_f2(v, vecs):
                            vecs.append(v)
                            eqsL.append((v, 1 if mode == "zero" else rng.randrange(2)))
                    L_eqs.append(eqsL)
                    eqsR = []
                    vecs = []
                    while len(eqsR) < r:
                        v = rng.randrange(1, 1 << b)
                        if not in_span_f2(v, vecs):
                            vecs.append(v)
                            eqsR.append((v, 1 if mode == "zero" else rng.randrange(2)))
                    R_eqs.append(eqsR)
                if mode == "zero":
                    T = [[0]*m for _ in range(m)]
                elif mode == "id":
                    T = [[1 if i==j else 0 for j in range(m)] for i in range(m)]
                elif mode == "rank1":
                    u = [rng.randrange(2) for _ in range(m)]
                    v = [rng.randrange(2) for _ in range(m)]
                    T = [[u[i] & v[j] for j in range(m)] for i in range(m)]
                else:
                    T = [[rng.randrange(2) for _ in range(m)] for _ in range(m)]
                check(m, r, L_eqs, R_eqs, T)

    # 2. Stress test T=0 at m=4, r=1..6 and m=3, r=1..6 with ALL inhomogeneous constraints (0 not in L_i, R_j)
    # including Fano-plane / subspace-cover constraints!
    for m, r in [(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4), (7, 1), (7, 2), (8, 3)]:
        b = m + 2 * r
        for trial in range(10):
            # Adversarial: make L_eqs and R_eqs share low-dim normal spaces!
            L_eqs = []
            R_eqs = []
            for i in range(m):
                eqsL = [((1 << t) ^ (i + 1) if t == 0 else (1 << (t + 3)), 1) for t in range(r)]
                # ensure valid system by picking independent normals
                vecs = []
                cleanL = []
                for idx in range(r):
                    v = (1 << (idx + (i % max(1, b - r)))) if idx > 0 else ((i % 7) + 1)
                    while v == 0 or in_span_f2(v, vecs):
                        v = rng.randrange(1, 1 << b)
                    vecs.append(v)
                    cleanL.append((v, 1))
                L_eqs.append(cleanL)
                vecs = []
                cleanR = []
                for idx in range(r):
                    v = ((i % 7) + 1) if idx == 0 else rng.randrange(1, 1 << b)
                    while v == 0 or in_span_f2(v, vecs):
                        v = rng.randrange(1, 1 << b)
                    vecs.append(v)
                    cleanR.append((v, 1))
                R_eqs.append(cleanR)
            check(m, r, L_eqs, R_eqs, [[0]*m for _ in range(m)])
            check(m, r, L_eqs, R_eqs, [[1 if i==j else 0 for j in range(m)] for i in range(m)])

    print(f"ALL {tests_passed} constructive proof executions PASSED with 100% exact verification in {time.time()-t0:.2f}s!")

if __name__ == "__main__":
    run_tests()
