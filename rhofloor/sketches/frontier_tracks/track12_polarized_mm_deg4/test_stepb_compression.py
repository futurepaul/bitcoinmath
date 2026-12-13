import itertools
import random

def rref_rank(rows, ncols):
    """Rank of binary matrix given as list of int bitmasks."""
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)

def span_from_basis(basis_mats, n):
    """Return all matrices in F2-span of basis_mats (each mat is list of n ints of n bits)."""
    res = [[0]*n]
    for M in basis_mats:
        new = []
        for A in res:
            new.append([A[i] ^ M[i] for i in range(n)])
        res.extend(new)
    return res

def mat_transpose_mul_vec(M, v, n):
    """Compute M^T v as int bitmask (row j of M^T is col j of M; entry j is sum_i M[i][j] v[i])."""
    out = 0
    for i in range(n):
        if (v >> i) & 1:
            out ^= M[i]
    return out

def check_one_sided_cover(H_all, n, u_dim, w_dim, all_subspaces_u):
    """Check if there exist U (dim u_dim), W (dim w_dim) s.t. H cap (U^perp x F^n) <= F^n x W."""
    for U_basis in all_subspaces_u:
        # Filter M in H with M^T u = 0 for all u in U_basis
        # Collect all rows of surviving M; need dim(span of all rows) <= w_dim!
        row_basis = {}
        ok = True
        for M in H_all:
            surv = True
            for u in U_basis:
                if mat_transpose_mul_vec(M, u, n) != 0:
                    surv = False
                    break
            if surv:
                for row in M:
                    x = row
                    while x:
                        lsb = x & -x
                        if lsb in row_basis:
                            x ^= row_basis[lsb]
                        else:
                            row_basis[lsb] = x
                            break
                    if len(row_basis) > w_dim:
                        ok = False
                        break
            if not ok:
                break
        if ok:
            return True, U_basis
    return False, None

def all_dim_k_subspaces(n, k):
    """Generate all k-dim subspaces of F2^n in RREF form (list of k ints)."""
    if k == 0:
        return [()]
    res = []
    # Pivots are k distinct bit positions in 0..n-1
    for pivots in itertools.combinations(range(n), k):
        # Free columns for row i are those > pivots[i] not in pivots? Actually standard RREF:
        # row i has 1 at pivots[i], 0 at all other pivots, arbitrary at cols > pivots[i] not in pivots
        pivot_set = set(pivots)
        free_per_row = [[c for c in range(pivots[i]+1, n) if c not in pivot_set] for i in range(k)]
        # Enumerate choices
        choices_per_row = []
        for i in range(k):
            fcols = free_per_row[i]
            row_opts = []
            for mask in range(1 << len(fcols)):
                v = 1 << pivots[i]
                for b, c in enumerate(fcols):
                    if (mask >> b) & 1:
                        v |= (1 << c)
                row_opts.append(v)
            choices_per_row.append(row_opts)
        for comb in itertools.product(*choices_per_row):
            res.append(comb)
    return res

def test_one_sided(n, h, u, w, trials=500):
    subs_u = all_dim_k_subspaces(n, u)
    # Test special adversarial H's AND random H's
    # 1. Random H
    fails = 0
    for _ in range(trials):
        # Random h-dim subspace of F2^{n x n}
        basis = []
        pivs = {}
        while len(basis) < h:
            M = [random.randrange(1 << n) for _ in range(n)]
            flat = 0
            for i in range(n):
                flat |= (M[i] << (i * n))
            x = flat
            while x:
                lsb = x & -x
                if lsb in pivs:
                    x ^= pivs[lsb]
                else:
                    pivs[lsb] = x
                    basis.append(M)
                    break
        H_all = span_from_basis(basis, n)
        ok, _ = check_one_sided_cover(H_all, n, u, w, subs_u)
        if not ok:
            fails += 1
    return fails

# Test (n=3): check ALL (h, u, w) near (u+1)(w+1) > h!
print("=== Testing n=3 random subspaces ===")
for h in range(1, 7):
    for u in range(0, 4):
        for w in range(0, 4):
            if (u+1)*(w+1) > h and u + w <= 3:
                f = test_one_sided(3, h, u, w, trials=100)
                if f > 0:
                    print(f"FAIL n=3 h={h} u={u} w={w}: {f}/100 failed!")
print("Done random n=3.")

# Test SPECIFIC adversarial subspaces for n=3, 4!
def test_specific(name, basis, n):
    H_all = span_from_basis(basis, n)
    h = len(basis)
    print(f"\nSubspace {name}: n={n}, h={h}")
    for u in range(n+1):
        subs_u = all_dim_k_subspaces(n, u)
        for w in range(n+1):
            if (u+1)*(w+1) > h:
                ok, _ = check_one_sided_cover(H_all, n, u, w, subs_u)
                if not ok:
                    print(f"  COUNTEREXAMPLE to (u+1)(w+1)>h: u={u}, w={w} ((u+1)(w+1)={(u+1)*(w+1)} > {h}) FAILS!")

# so_3 (skew symmetric 3x3, dim 3)
so3 = [
    [0b010, 0b001, 0b000],
    [0b100, 0b000, 0b001],
    [0b000, 0b100, 0b010],
]
test_specific("so_3", so3, 3)

# Symmetric 3x3 (dim 6)
sym3 = [
    [0b001, 0, 0],
    [0, 0b010, 0],
    [0, 0, 0b100],
    [0b010, 0b001, 0],
    [0b100, 0, 0b001],
    [0, 0b100, 0b010],
]
test_specific("sym_3", sym3, 3)

# Upper triangular 3x3 (dim 6)
ut3 = []
for i in range(3):
    for j in range(i, 3):
        M = [0]*3
        M[i] = 1 << j
        ut3.append(M)
test_specific("upper_tri_3", ut3, 3)

# Block L-shape 3x3: row 0 + col 0 (dim 5)
l3 = []
for j in range(3):
    M = [0]*3; M[0] = 1 << j; l3.append(M)
for i in range(1, 3):
    M = [0]*3; M[i] = 1; l3.append(M)
test_specific("L_shape_3", l3, 3)

# 2x2 block + (2,2) entry (dim 5)
b22_plus = []
for i in range(2):
    for j in range(2):
        M = [0]*3; M[i] = 1 << j; b22_plus.append(M)
M = [0]*3; M[2] = 1 << 2; b22_plus.append(M)
test_specific("block2x2_plus_e22", b22_plus, 3)

# Top-left 2x2 block + row 2 col 0 + row 0 col 2 (dim 6)
stair3 = []
for i in range(3):
    for j in range(3):
        if i + j <= 2:
            M = [0]*3; M[i] = 1 << j; stair3.append(M)
test_specific("anti_tri_3", stair3, 3)

# Rank-1 heavy: 3x3 with 0 at (2,2) (dim 8)
# Test n=4 anti-triangular (dim 10) vs u, w
stair4 = []
for i in range(4):
    for j in range(4):
        if i + j <= 3:
            M = [0]*4; M[i] = 1 << j; stair4.append(M)
test_specific("anti_tri_4", stair4, 4)

# Test n=4 L-shape: 2 rows + 2 cols - 2x2 overlap (dim 12? No, 12 entries)
# Wait: 1 row + 1 col in 4x4 (dim 7)
l4 = []
for j in range(4):
    M = [0]*4; M[0] = 1 << j; l4.append(M)
for i in range(1, 4):
    M = [0]*4; M[i] = 1; l4.append(M)
test_specific("L_shape_4", l4, 4)
