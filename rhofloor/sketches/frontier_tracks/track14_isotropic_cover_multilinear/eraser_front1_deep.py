#!/usr/bin/env python3
"""
Fast Eraser 2 (Front 1 deep dive):
1. Analyze WHY Q^{-1}(0) at b=3 needs 6 sheets (intersection graph of dim-b sheets in Q0)
   and check b=4 (lower/upper bounds + exact structure).
2. Analyze c*(m, b; q) for matrix multiplication X Y^T over F_2 and F_3:
   - What is the EXACT minimum codimension of a fiber-avoiding affine sheet for:
     (m=1, b=1..4), (m=2, b=2,3,4), (m=3, b=3,4)?
   - Check affine hull of fibers F^{-1}(T) for all T!
   - Test BOTH decoupled (row-by-row) AND coupled affine sheets!
3. Analyze multi-output bilinear map B : F_q^b x F_q^b -> F_q^m (e.g. field mult, Toeplitz,
   and arbitrary full-rank bilinear maps) — exact max dim of fiber-avoiding sheet!
"""
import itertools
import random
import time

t0 = time.time()

# ---------------------------------------------------------------------------
# 1. Intersection sizes of dim-b affine sheets in Q^{-1}(0) for b=1,2,3
# ---------------------------------------------------------------------------
def ip_f2(v, b):
    x = v & ((1 << b) - 1)
    y = v >> b
    return bin(x & y).count('1') & 1

def all_dim_b_sheets_Q0(b):
    """Enumerate all dim-b affine subspaces inside Q^{-1}(0) in F_2^{2b}."""
    n = 2 * b
    q0 = {v for v in range(1 << n) if ip_f2(v, b) == 0}
    pts = sorted(q0)
    sheets = set()
    for p0 in pts:
        cands = [p ^ p0 for p in pts if p > p0]
        if len(cands) < (1 << b) - 1:
            continue
        cands_set = set(cands)
        def bt(span_list, idx):
            if len(span_list) == (1 << b):
                sheets.add(frozenset(p0 ^ s for s in span_list))
                return
            for i in range(idx, len(cands)):
                v = cands[i]
                ok = True
                new_e = []
                for s in span_list:
                    vs = v ^ s
                    if s != 0 and (vs not in cands_set or vs < v):
                        ok = False
                        break
                    new_e.append(vs)
                if ok:
                    bt(span_list + new_e, i + 1)
        bt([0], 0)
    return list(sheets)

print("=== 1. Intersection spectrum of dim-b affine sheets in Q^{-1}(0) ===")
for b in [1, 2, 3]:
    sh = all_dim_b_sheets_Q0(b)
    # Check intersection sizes with fixed sheet S0 = {y = 0} (linear) and an affine sheet
    lin_s = next(s for s in sh if 0 in s)
    aff_s = next(s for s in sh if 0 not in s)
    dist_lin = {}
    dist_aff = {}
    for s in sh:
        k1 = len(lin_s & s)
        dist_lin[k1] = dist_lin.get(k1, 0) + 1
        k2 = len(aff_s & s)
        dist_aff[k2] = dist_aff.get(k2, 0) + 1
    # Check max pairwise disjoint set size!
    # Build adjacency for disjoint pairs
    disj_pairs = sum(1 for i in range(len(sh)) for j in range(i+1, len(sh)) if len(sh[i] & sh[j]) == 0)
    # Check if ANY pair of sheets is disjoint
    print(f"b={b}: #sheets={len(sh)}, disjoint_pairs={disj_pairs}")
    print(f"  |lin_s & s| dist: {sorted(dist_lin.items())}")
    print(f"  |aff_s & s| dist: {sorted(dist_aff.items())}")

# ---------------------------------------------------------------------------
# 2. Check max fiber-avoiding sheet dim for Q(x,y) = x.y over F_3 (b=1, 2)
# ---------------------------------------------------------------------------
print("\n=== 2. Q(x, y) = x . y over F_3 (b=1, 2) ===")
def test_ip_fq(q, b):
    # Enumerate points in F_q^{2b}
    # Check if any codim = b-1 affine subspace avoids a target, and check codim = b avoiding 0!
    pts = list(itertools.product(range(q), repeat=2*b))
    def Q(v):
        return sum(v[i] * v[b + i] for i in range(b)) % q
    # Check all affine subspaces of dim b avoiding 0
    # A dim-b subspace avoiding 0 has |S| = q^b inside Q^{-1}(F_q^*)
    # Instead, just sample/enumerate linear subspaces W of dim b (or b+1)
    # For b=1, q=3: 2b=2, dim 1 = lines (12 affine lines)
    if b == 1 and q == 3:
        lines = []
        dirs = [(1,0),(0,1),(1,1),(1,2)]
        for d in dirs:
            seen_cosets = set()
            for p in pts:
                coset = frozenset(((p[0]+t*d[0])%q, (p[1]+t*d[1])%q) for t in range(q))
                if coset not in seen_cosets:
                    seen_cosets.add(coset)
                    vals = {Q(x) for x in coset}
                    lines.append((coset, vals))
        print(f"  q=3, b=1: total affine lines={len(lines)}")
        print(f"    lines avoiding 0: {sum(1 for _,v in lines if 0 not in v)}")
        print(f"    lines avoiding 1: {sum(1 for _,v in lines if 1 not in v)}")
        print(f"    lines avoiding 2: {sum(1 for _,v in lines if 2 not in v)}")
        print(f"    lines hitting all of F_3: {sum(1 for _,v in lines if len(v)==3)}")

test_ip_fq(3, 1)

# ---------------------------------------------------------------------------
# 3. Matrix Multiplication F(X, Y) = X Y^T:
#    Check affine hull of EVERY fiber F^{-1}(T) and search for small-codim
#    fiber-avoiding affine sheets!
# ---------------------------------------------------------------------------
print("\n=== 3. Affine hull & min-codim fiber-avoiding sheets for X Y^T ===")

def gf_rref_rank(rows, n, q):
    """Rank of matrix `rows` (list of list of int mod q) over F_q."""
    M = [r[:] for r in rows]
    r = 0
    for col in range(n):
        piv = -1
        for i in range(r, len(M)):
            if M[i][col] % q != 0:
                piv = i
                break
        if piv == -1:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][col], q - 2, q)
        M[r] = [(x * inv) % q for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[r][j]) % q for j in range(n)]
        r += 1
    return r

def fiber_affine_hull_codim(m, b, q, T, samples=None):
    """
    Compute codimension of the affine hull of F^{-1}(T) in F_q^{2mb}.
    If samples is None, enumerate all (X, Y) (for small sizes).
    """
    N = 2 * m * b
    pts = []
    if samples is None:
        # Enumerate X, solve for Y! Much faster!
        for X_flat in itertools.product(range(q), repeat=m*b):
            X = [list(X_flat[i*b:(i+1)*b]) for i in range(m)]
            # Solve X Y_j = T_{., j} for each column j of Y^T (row j of Y)
            # Build linear system for Y_j
            # Actually just solve via RREF once for X
            # RREF of X (m x b)
            M = [X[i][:] for i in range(m)]
            # Keep track of row ops on I_m
            aug = [X[i][:] + [1 if i == k else 0 for k in range(m)] for i in range(m)]
            pivs = []
            r = 0
            for col in range(b):
                piv = -1
                for i in range(r, m):
                    if aug[i][col] % q != 0:
                        piv = i
                        break
                if piv == -1:
                    continue
                aug[r], aug[piv] = aug[piv], aug[r]
                inv = pow(aug[r][col], q - 2, q)
                aug[r] = [(x * inv) % q for x in aug[r]]
                for i in range(m):
                    if i != r and aug[i][col] != 0:
                        f = aug[i][col]
                        aug[i] = [(aug[i][c] - f * aug[r][c]) % q for c in range(b + m)]
                pivs.append(col)
                r += 1
            # For each j in 0..m-1, apply row ops to T[:, j]
            free_cols = [c for c in range(b) if c not in pivs]
            ok_X = True
            y_parts = []
            y_ker = []
            for fc in free_cols:
                v = [0] * b
                v[fc] = 1
                for i, pc in enumerate(pivs):
                    v[pc] = (-aug[i][fc]) % q
                y_ker.append(v)
            for j in range(m):
                rhs = [sum(aug[i][b + k] * T[k][j] for k in range(m)) % q for i in range(m)]
                if any(rhs[i] != 0 for i in range(r, m)):
                    ok_X = False
                    break
                yp = [0] * b
                for i, pc in enumerate(pivs):
                    yp[pc] = rhs[i]
                y_parts.append(yp)
            if not ok_X:
                continue
            # Particular point (X, y_parts) + basis directions (0, e_j x y_ker)
            pts.append(list(X_flat) + [val for row in y_parts for val in row])
            for j in range(m):
                for kv in y_ker:
                    vec = list(X_flat) + [val for row in y_parts for val in row]
                    for t in range(b):
                        vec[m*b + j*b + t] = (vec[m*b + j*b + t] + kv[t]) % q
                    pts.append(vec)
    if not pts:
        return N + 1
    p0 = pts[0]
    diffs = [[(p[k] - p0[k]) % q for k in range(N)] for p in pts[1:]]
    # Incremental Gaussian elimination for rank of diffs
    basis = {}
    for v in diffs:
        for piv, bv in basis.items():
            if v[piv] != 0:
                f = v[piv]
                v = [(v[k] - f * bv[k]) % q for k in range(N)]
        # find first nonzero
        for k in range(N):
            if v[k] != 0:
                inv = pow(v[k], q - 2, q)
                basis[k] = [(x * inv) % q for x in v]
                break
        if len(basis) == N:
            break
    return N - len(basis)

for (m, b, q) in [(2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 3, 2)]:
    # Test T = I_m, rank-(m-1), rank-1, T = 0
    targets = [
        ("I_m", [[1 if i==j else 0 for j in range(m)] for i in range(m)]),
        ("0", [[0]*m for _ in range(m)]),
        ("E_00", [[1 if (i==0 and j==0) else 0 for j in range(m)] for i in range(m)]),
    ]
    if m == 3 and b == 3 and q == 2:
        # 2^9 = 512 X's - super fast!
        pass
    print(f"F_{q}, m={m}, b={b} (N={2*m*b}):")
    for name, T in targets:
        cod = fiber_affine_hull_codim(m, b, q, T)
        print(f"  Target {name}: affine-hull codim of F^-1(T) = {cod} (0 means NO hyperplane avoids F^-1(T)!)")

# ---------------------------------------------------------------------------
# 4. CHECK m=2, b=3 over F_2: Can ANY codim-2 sheet avoid I_2 or E_00 or 0?!
#    WAIT: Try BOTH adversarial constructions AND search!
# ---------------------------------------------------------------------------
print("\n=== 4. Adversarial codim search for X Y^T at (m=2, b=3, q=2) and (m=3, b=3, q=2) ===")

def check_XY_avoids_T_f2(m, b, T_mat, eq_rows, rhs):
    """Fast check if affine sheet A z = rhs avoids T_mat (m x m over F_2)."""
    N = 2 * m * b
    c = len(eq_rows)
    aug = [(eq_rows[i] << 1) | rhs[i] for i in range(c)]
    pivots = []
    r = 0
    for col in range(N):
        bit = 1 << (col + 1)
        piv = -1
        for i in range(r, c):
            if aug[i] & bit:
                piv = i
                break
        if piv == -1:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(c):
            if i != r and (aug[i] & bit):
                aug[i] ^= aug[r]
        pivots.append(col)
        r += 1
    for i in range(r, c):
        if aug[i] & 1:
            return "EMPTY"
    # Fix X from sheet? Better: if we just want to check existence of (X, Y) in sheet with X Y^T = T:
    # For m=2, b=3, sheet dim is 12 - c <= 10 (1024 points) -> instant enumeration!
    free_cols = [col for col in range(N) if col not in pivots]
    z0 = 0
    for i, pcol in enumerate(pivots):
        if aug[i] & 1:
            z0 |= (1 << pcol)
    basis = []
    for fcol in free_cols:
        v = 1 << fcol
        for i, pcol in enumerate(pivots):
            if aug[i] & (1 << (fcol + 1)):
                v |= (1 << pcol)
        basis.append(v)
    d = len(basis)
    target_bits = 0
    bp = 0
    for i in range(m):
        for j in range(m):
            if T_mat[i][j]:
                target_bits |= (1 << bp)
            bp += 1
    row_mask = (1 << b) - 1
    def matches(zv):
        xs = [(zv >> (i * b)) & row_mask for i in range(m)]
        ys = [(zv >> (m * b + j * b)) & row_mask for j in range(m)]
        for i in range(m):
            xi = xs[i]
            for j in range(m):
                if (bin(xi & ys[j]).count('1') & 1) != T_mat[i][j]:
                    return False
        return True
    z = z0
    if matches(z):
        return False
    for step in range(1, 1 << d):
        flip = (step & -step).bit_length() - 1
        z ^= basis[flip]
        if matches(z):
            return False
    return True

# Wait: for m=2, b=3, can we set X = [*, *, 0; *, *, 0] (2 eqs) -> no, that gives b=2, still hits I_2!
# What if we set: x_{02} = 0, x_{12} = 0, AND x_{01} + y_{00} = 1 (3 eqs = b!) -> avoids T = [[0,1],[1,0]]!
# Wait: what if we ONLY use 2 eqs on m=2, b=3? Can we couple x_{02} with y?
# Test ALL pairs of weight-<=2 equations at m=2, b=3 (super fast!)
m, b = 2, 3
N = 12
T_id = [[1,0],[0,1]]
T_swap = [[0,1],[1,0]]
T_zero = [[0,0],[0,0]]
T_e00 = [[1,0],[0,0]]

# Wait: test a clever candidate for m=2, b=3, c=2!
# Can we force X_0 . Y_0 != 1? No, that takes 3 eqs.
# Can we force rank(X) <= 1? That takes 3 eqs (X_0 = 0 or X_0 = X_1).
# What about coupled eqs? Let's test 10,000 random pairs of eqs against T_id, T_zero, T_e00!
# Better: for a FIXED X_0? No, for c=2, dim=10, 1024 checks per pair is ~0.3ms, wait:
# Even faster: we can test a specific T by checking if there is a solution with random X!
found_23_c2 = None
random.seed(123)
for trial in range(500):
    rows = [random.randint(1, (1 << N) - 1), random.randint(1, (1 << N) - 1)]
    rhs = [random.randint(0, 1), random.randint(0, 1)]
    for name, T in [("I2", T_id), ("0", T_zero), ("E00", T_e00)]:
        res = check_XY_avoids_T_f2(2, 3, T, rows, rhs)
        if res is True:
            found_23_c2 = (name, rows, rhs)
            break
    if found_23_c2:
        break
print("m=2, b=3, c=2 random search (500 pairs x 3 targets):", found_23_c2)

# TEST m=2, b=3, c=2 with equations ONLY on the first 2 columns + column 2:
# Wait: what if eq1 is x00 + y11 = 1 and eq2 is x02 = 0? Still 2 eqs.
# What if eq1 is x02 + x12 = 0, eq2 is ...?
# Let's test ALL pairs of SINGLE-VARIABLE equations (12 choose 2 = 66) x 4 rhs = 264!
c2_single = []
for i in range(N):
    for j in range(i+1, N):
        for r1 in (0, 1):
            for r2 in (0, 1):
                for name, T in [("I2", T_id), ("0", T_zero), ("E00", T_e00)]:
                    if check_XY_avoids_T_f2(2, 3, T, [1<<i, 1<<j], [r1, r2]) is True:
                        c2_single.append((name, i, j, r1, r2))
print("m=2, b=3, c=2 ALL single-var pairs:", len(c2_single), c2_single[:5])

# ---------------------------------------------------------------------------
# 5. Multi-output bilinear map B : F_2^b x F_2^b -> F_2^m
#    Test e.g. F_{2^b} multiplication truncated to m outputs!
#    (Every nonzero linear combination of outputs has FULL RANK b!!)
# ---------------------------------------------------------------------------
print("\n=== 5. Multi-output full-rank bilinear map B : F_2^b x F_2^b -> F_2^m (field mult) ===")

def f2_poly_mul_mod(a, b_val, deg, mod_poly):
    res = 0
    for i in range(deg):
        if (b_val >> i) & 1:
            res ^= (a << i)
    for i in range(2*deg - 2, deg - 1, -1):
        if (res >> i) & 1:
            res ^= (mod_poly << (i - deg))
    return res

# Primitive polynomials over F_2:
# deg 2: x^2 + x + 1 = 0b111
# deg 3: x^3 + x + 1 = 0b1011
# deg 4: x^4 + x + 1 = 0b10011
# For B(x, y) = first m bits of (x * y in F_{2^b}):
# Every nonzero linear combo sum lam_i B_i(x,y) is Tr(alpha * x * y), which has FULL RANK b!
for b, poly in [(2, 0b111), (3, 0b1011)]:
    for m in range(1, b + 1):
        mask_m = (1 << m) - 1
        # Precompute B(x, y) for all (x, y) in F_2^{2b}
        table = [0] * (1 << (2 * b))
        for x in range(1 << b):
            for y in range(1 << b):
                table[(y << b) | x] = f2_poly_mul_mod(x, y, b, poly) & mask_m
        # Find MAXIMUM dimension of an affine subspace S in F_2^{2b} that avoids SOME c in F_2^m!
        # Wait: for b=2 (2b=4) and b=3 (2b=6), we can check exact max dim avoiding c=0 and c=1!
        for target_c in [0, 1]:
            avoid_pts = {v for v in range(1 << (2 * b)) if table[v] != target_c}
            max_d = -1
            for d in range(2 * b, -1, -1):
                if (1 << d) > len(avoid_pts):
                    continue
                sh = all_dim_b_sheets_Q0(1) if False else None
                # reuse general finder
                pts = sorted(avoid_pts)
                cands_found = False
                # quick search for ANY dim-d affine subspace in avoid_pts
                pts_set = avoid_pts
                for p0 in pts:
                    cands = [p ^ p0 for p in pts if p > p0]
                    if len(cands) < (1 << d) - 1:
                        continue
                    cands_set = set(cands)
                    found = [False]
                    def bt(span_list, idx):
                        if found[0]:
                            return
                        if len(span_list) == (1 << d):
                            found[0] = True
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
                                bt(span_list + ne, ii + 1)
                                if found[0]:
                                    return
                    bt([0], 0)
                    if found[0]:
                        cands_found = True
                        break
                if cands_found:
                    max_d = d
                    break
            print(f"  Field-mult F_{{2^{b}}} -> F_2^{m}, avoid c={target_c}: |avoid|={len(avoid_pts)}, max_dim={max_d} (min_codim={2*b - max_d})")

print(f"\nElapsed: {time.time() - t0:.2f}s")
