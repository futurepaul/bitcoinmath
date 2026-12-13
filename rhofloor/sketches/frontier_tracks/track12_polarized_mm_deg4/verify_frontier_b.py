import itertools
import numpy as np

# ---------------------------------------------------------
# 1. Exhaustive verification of w_hat_1 = (x0*x1 + x4)*(x2*x3 + x5) on F2^6:
#    Check EVERY affine subspace of codim <= 1 (63 linear hyperplanes x 2 shifts = 126!)
#    Confirm 0/126 drop deg(w_hat_1) to <= 2, while 2 cuts (x0=0, x4=0) kill it!
# ---------------------------------------------------------
def eval_deg_on_table(vals, d_dim):
    """Exact algebraic degree of a Boolean function on F2^{d_dim} via Mobius transform (ANF)."""
    anf = vals.copy() & 1
    for i in range(d_dim):
        step = 1 << i
        for start in range(0, 1 << d_dim, step << 1):
            anf[start + step : start + (step << 1)] ^= anf[start : start + step]
    max_deg = -1
    for mask in range(1 << d_dim):
        if anf[mask]:
            w = mask.bit_count()
            if w > max_deg:
                max_deg = w
    return max_deg

def verify_w_hat_1():
    N = 6
    def w_hat(z):
        x = [(z >> i) & 1 for i in range(N)]
        return ((x[0] & x[1]) ^ x[4]) & ((x[2] & x[3]) ^ x[5])

    full_vals = np.array([w_hat(z) for z in range(1 << N)], dtype=np.uint8)
    assert eval_deg_on_table(full_vals, N) == 4

    # Check all 63 nonzero linear functionals L and both shifts c in {0, 1}
    min_deg = 10
    deg_counts = {}
    for L in range(1, 1 << N):
        # Find pivot bit of L
        piv = (L & -L).bit_length() - 1
        free_bits = [b for b in range(N) if b != piv]
        for c in (0, 1):
            vals = np.zeros(1 << (N - 1), dtype=np.uint8)
            for idx in range(1 << (N - 1)):
                z = 0
                parity = c
                for j, b in enumerate(free_bits):
                    bit = (idx >> j) & 1
                    if bit:
                        z |= (1 << b)
                        if (L >> b) & 1:
                            parity ^= 1
                if parity:
                    z |= (1 << piv)
                assert ((z & L).bit_count() & 1) == c
                vals[idx] = w_hat(z)
            deg = eval_deg_on_table(vals, N - 1)
            deg_counts[deg] = deg_counts.get(deg, 0) + 1
            if deg < min_deg:
                min_deg = deg
    print(f"w_hat_1 (r=1, N=6) over ALL 126 affine hyperplanes: min_deg={min_deg}, distribution={deg_counts}")
    assert min_deg >= 3, "ERROR: some codim-1 affine subspace dropped w_hat_1 to deg <= 2!"

    # Verify 2 cuts (x0=0, x4=0) kill it identically
    for z in range(1 << N):
        if ((z >> 0) & 1) == 0 and ((z >> 4) & 1) == 0:
            assert w_hat(z) == 0
    print("PASS: w_hat_1 resists ALL 126 codim-1 affine subspaces for deg <= 2, killed by 2 cuts!")

# ---------------------------------------------------------
# 2. Verify w_hat_2 = (x0*x1 + x2*x3 + x8)*(x4*x5 + x6*x7 + x9) on F2^10
#    over 200 random codim-2 affine subspaces (including ALL-first-8-coord cuts!)
# ---------------------------------------------------------
def verify_w_hat_2():
    N = 10
    def w_hat(z):
        x = [(z >> i) & 1 for i in range(N)]
        A = (x[0] & x[1]) ^ (x[2] & x[3]) ^ x[8]
        B = (x[4] & x[5]) ^ (x[6] & x[7]) ^ x[9]
        return A & B

    rng = np.random.default_rng(123)
    # Test 50 purely-first-8 codim-2 cuts AND 150 general codim-2 affine cuts
    for trial in range(200):
        while True:
            if trial < 50:
                H = np.zeros((2, N), dtype=np.uint8)
                H[:, :8] = rng.integers(0, 2, size=(2, 8), dtype=np.uint8)
            else:
                H = rng.integers(0, 2, size=(2, N), dtype=np.uint8)
            # Check rank 2
            if not np.all(H[0] == 0) and not np.all(H[1] == 0) and not np.all(H[0] == H[1]):
                break
        rhs = rng.integers(0, 2, size=2, dtype=np.uint8)
        # Parameterize the 8-dim affine space
        # Find 2 pivot cols via simple Gauss
        A = H.copy()
        b = rhs.copy()
        pivs = []
        r = 0
        for col in range(N):
            if r == 2:
                break
            p = -1
            for i in range(r, 2):
                if A[i, col]:
                    p = i; break
            if p == -1:
                continue
            if p != r:
                A[[r, p]] = A[[p, r]]; b[[r, p]] = b[[p, r]]
            for i in range(2):
                if i != r and A[i, col]:
                    A[i] ^= A[r]; b[i] ^= b[r]
            pivs.append(col); r += 1
        assert len(pivs) == 2
        free = [c for c in range(N) if c not in pivs]
        vals = np.zeros(1 << 8, dtype=np.uint8)
        for idx in range(1 << 8):
            z = 0
            for j, c in enumerate(free):
                if (idx >> j) & 1:
                    z |= (1 << c)
            for row, p in enumerate(pivs):
                bit = int(b[row])
                for j, c in enumerate(free):
                    if ((idx >> j) & 1) and A[row, c]:
                        bit ^= 1
                if bit:
                    z |= (1 << p)
            vals[idx] = w_hat(z)
        deg = eval_deg_on_table(vals, 8)
        assert deg >= 3, f"FAIL at trial {trial}: deg={deg}!"
    print("PASS: w_hat_2 (r=2, N=10) resisted 200/200 codim-2 affine subspaces (all deg >= 3)!")

# ---------------------------------------------------------
# 3. Verify Product-Form Annihilation Wall V_prod (h = n^2/2) vs Polarized MM_{n,m,n}
# ---------------------------------------------------------
def verify_product_vs_polarized_wall(m=3):
    n = 2 * m
    # V_prod = {(A, B) : A[:, m:] == B[:m, :].T} (codim = n*m = n^2/2)
    # Check that ANY (A, 0) in V_prod and (0, B) in V_prod satisfy A @ B == 0!
    rng = np.random.default_rng(7)
    for _ in range(50):
        A = np.zeros((n, n), dtype=np.uint8)
        A[:, :m] = rng.integers(0, 2, size=(n, m), dtype=np.uint8) # (A, 0) in V_prod
        B = np.zeros((n, n), dtype=np.uint8)
        B[m:, :] = rng.integers(0, 2, size=(m, n), dtype=np.uint8) # (0, B) in V_prod
        assert np.all(((A @ B) & 1) == 0)
    # Meanwhile, polarized coupled embedding (A(X,Y), B(X,Y)) = ([Y | X^T], [X; 0]) in V_prod
    # gives A(X,Y) @ B(X,Y) = Y @ X (exact MM_{n, m, n}!)
    for _ in range(20):
        X = rng.integers(0, 2, size=(m, n), dtype=np.uint8)
        Y = rng.integers(0, 2, size=(n, m), dtype=np.uint8)
        A = np.hstack([Y, X.T])
        B = np.vstack([X, np.zeros((m, n), dtype=np.uint8)])
        assert np.all(A[:, m:] == B[:m, :].T)
        assert np.all(((A @ B) & 1) == ((Y @ X) & 1))
    print(f"PASS: Product-form vs Polarized wall verified at n={n}, h={n*m}=n^2/2!")

# ---------------------------------------------------------
# 4. Verify Submatrix-Embedding Delocalized Quartic Wall threshold: C(k^2, 2) > 2*k*n
# ---------------------------------------------------------
def verify_delocalized_submatrix_wall():
    # Require k <= n so full-rank L in F2^{n x k}, S in F2^{k x n} exist (nonvacuous regime).
    # For n=2, k=2 gives C(4,2) = 6 <= 8 = 2*2*2 (no nonvacuous k <= 2 meets the counting threshold).
    for n in [3, 4, 8, 16, 64]:
        k_min = 1
        while (k_min * k_min * (k_min * k_min - 1)) // 2 <= 2 * k_min * n:
            k_min += 1
        assert k_min <= n, f"Expected nonvacuous k_min <= n, got k_min={k_min}, n={n}"
        print(f"Submatrix delocalized wall: n={n:2d} -> k_min={k_min} <= n (C(k^2,2)={(k_min**2*(k_min**2-1))//2} > 2kn={2*k_min*n})")
    print("PASS: Nonvacuous (k <= n) delocalized submatrix wall thresholds verified!")

verify_w_hat_1()
verify_w_hat_2()
verify_product_vs_polarized_wall(3)
verify_delocalized_submatrix_wall()
