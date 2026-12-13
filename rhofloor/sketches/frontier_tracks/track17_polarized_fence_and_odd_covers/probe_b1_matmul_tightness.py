#!/usr/bin/env python3
"""
Fast Python Eraser 1 — Fence B1: Exact minimum avoiding codimension of X * Y^T
across (m, b, q) over F_q!
We check:
1. m = b = 2 over F_2, F_3, F_5: does a codim-1 hyperplane avoid ANY target T?
2. m = b = 3 over F_2: does a codim-1 hyperplane avoid ANY target T (especially I_3)?
3. m = 2, b = 3 over F_2: does a codim-2 (= b - m + 1) sheet avoid ANY target T?
4. General theoretical test: for m = b >= 2 over F_q, exact classification!
"""
import itertools
import numpy as np

def check_m2_b2_fq(q):
    """Exhaustive / algebraic check: for m = b = 2 over F_q, does ANY codim-1
    hyperplane <U, X> + <V, Y> = c avoid ANY target T in M_2(F_q)?"""
    # By GL_2 left/right action, every T is equivalent to diag(1,1), diag(1,0), or 0.
    # For T = 0: X=0, Y free (or Y=0, X free) -> never avoided by 1 hyperplane.
    # For T = diag(1,0): row 1 of X can be 0 and row 1 of Y free, or col manipulation.
    # Check T = I_2, diag(1,0), 0 exhaustively for q = 2, 3, 5!
    targets = {
        "I_2": np.array([[1, 0], [0, 1]]) % q,
        "E_00": np.array([[1, 0], [0, 0]]) % q,
        "0": np.array([[0, 0], [0, 0]]) % q,
    }
    # Precompute fiber of each target
    mats = [np.array([[a, b], [c, d]], dtype=int)
            for a, b, c, d in itertools.product(range(q), repeat=4)]
    for name, T in targets.items():
        # Fiber F_T = {(X, Y) : X @ Y.T == T mod q}
        fiber = []
        if name == "I_2":
            # Y.T = X^{-1}, so X in GL_2(F_q)
            for X in mats:
                det = (X[0,0]*X[1,1] - X[0,1]*X[1,0]) % q
                if det != 0:
                    inv_det = pow(int(det), -1, q)
                    Xinv = (inv_det * np.array([[X[1,1], -X[0,1]], [-X[1,0], X[0,0]]])) % q
                    Y = Xinv.T % q
                    fiber.append(np.concatenate([X.ravel(), Y.ravel()]))
        else:
            for X in mats:
                for Y in mats:
                    if np.array_equal((X @ Y.T) % q, T):
                        fiber.append(np.concatenate([X.ravel(), Y.ravel()]))
        F = np.array(fiber, dtype=int) # shape (N, 8)
        # A hyperplane L . z = c avoids F_T iff L . z != c for all z in F_T,
        # i.e. the image {L . z : z in F_T} has size < q!
        # Since L is up to scaling, check all nonzero L in F_q^8 (for q=2,3; for q=5 sample + structured)
        found = None
        if q <= 3:
            for L in itertools.product(range(q), repeat=8):
                if not any(L):
                    continue
                # normalize first nonzero entry to 1
                first = next(x for x in L if x != 0)
                if first != 1:
                    continue
                vals = (F @ np.array(L, dtype=int)) % q
                if len(set(vals.tolist())) < q:
                    missing = set(range(q)) - set(vals.tolist())
                    found = (L, missing)
                    break
        else:
            # For q = 5, check if F_T has affine span < F_q^8 or check special L
            # Actually for q=5, check all L with <= 4 nonzero entries + random 50000
            rng = np.random.default_rng(42)
            # First check affine rank of F_T
            # Even better: check if every nonzero L hits all q values!
            # Wait: 5^8 / 4 = 97656 — super fast in numpy!
            all_L = np.array(list(itertools.product(range(q), repeat=8)), dtype=int)
            # filter nonzero
            nz = all_L[all_L.any(axis=1)]
            # normalize: keep those whose first nonzero is 1
            first_nz_idx = (nz != 0).argmax(axis=1)
            mask = nz[np.arange(len(nz)), first_nz_idx] == 1
            Ls = nz[mask] # 97656 vectors
            # batch check
            B = 2000
            for start in range(0, len(Ls), B):
                chunk = Ls[start:start+B] # (B, 8)
                vals = (chunk @ F.T) % q # (B, |F|)
                # check if all 0..q-1 appear in each row
                hit_all = np.ones(len(chunk), dtype=bool)
                for c in range(q):
                    hit_all &= (vals == c).any(axis=1)
                if not hit_all.all():
                    idx = np.where(~hit_all)[0][0]
                    L = tuple(chunk[idx].tolist())
                    missing = set(range(q)) - set(vals[idx].tolist())
                    found = (L, missing)
                    break
        print(f"m=2, b=2, q={q}, T={name} (|fiber|={len(F)}): codim-1 avoiding hyperplane = {found}")

def check_m3_b3_f2():
    """Check m = b = 3 over F_2 for T = I_3 (|GL_3(F_2)| = 168)!
    A codim-1 avoiding hyperplane L . (X, Y) = c avoids F_{I_3} iff L . (X, X^{-T}) is CONSTANT on GL_3(F_2)!
    Wait: that's literally checking the affine span of {(X, X^{-T}) : X in GL_3(F_2)} in F_2^{18}!!"""
    # Generate all 168 matrices in GL_3(F_2)
    gl3 = []
    for bits in range(1 << 9):
        M = np.array([[(bits >> (3*i + j)) & 1 for j in range(3)] for i in range(3)], dtype=int)
        # det mod 2
        det = (M[0,0]*(M[1,1]*M[2,2] - M[1,2]*M[2,1])
             - M[0,1]*(M[1,0]*M[2,2] - M[1,2]*M[2,0])
             + M[0,2]*(M[1,0]*M[2,1] - M[1,1]*M[2,0])) % 2
        if det == 1:
            # adjugate mod 2 = inverse mod 2
            adj = np.zeros((3, 3), dtype=int)
            for i in range(3):
                for j in range(3):
                    sub = np.delete(np.delete(M, i, axis=0), j, axis=1)
                    adj[j, i] = (sub[0,0]*sub[1,1] - sub[0,1]*sub[1,0]) % 2
            Y = adj.T % 2
            assert np.array_equal((M @ Y.T) % 2, np.eye(3, dtype=int))
            gl3.append(np.concatenate([M.ravel(), Y.ravel()]))
    F = np.array(gl3, dtype=int) # (168, 18)
    # Compute F_2 rank of [F | 1] (19 cols): codim-1 avoiding hyperplane exists iff rank < 19!
    aug = np.hstack([F, np.ones((len(F), 1), dtype=int)])
    # GF(2) Gaussian elimination
    A = aug.copy()
    r = 0
    for c in range(A.shape[1]):
        piv = None
        for i in range(r, A.shape[0]):
            if A[i, c] == 1:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        for i in range(A.shape[0]):
            if i != r and A[i, c] == 1:
                A[i] ^= A[r]
        r += 1
    print(f"m=3, b=3, q=2, T=I_3 (|GL_3|={len(F)}): affine rank+1 = {r}/19 -> codim-1 avoiding hyperplane exists? {r < 19}")
    # Also check minimum avoiding codimension for T = I_3!
    # Check codim 2: does any pair (L1, L2) miss one of the 4 cosets on F?
    # Wait: test ALL codim-2 subspaces? No, 18 bits: test random + structured, or check rank of quadratic?
    # Wait: at m=3, b=3, check if ANY codim-2 sheet avoids I_3!
    # Check structured: X_{0,0}=0, X_{0,1}=0 -> no, X_{0,2}=1 still invertible!
    # Fixing an ENTIRE ROW of X to 0 takes 3 equations (codim 3), which avoids I_3!
    # Can codim 2 avoid I_3 over F_2? Let's test!
    # Note: a codim-2 sheet avoids F iff there exist independent L1, L2 and (c1, c2) such that
    # no z in F has L1.z = c1 and L2.z = c2.
    # For each of the 2^18 - 1 nonzero L1? Better: sample 2000 random L1 and check affine rank of {z in F : L1.z = c1}!
    rng = np.random.default_rng(123)
    min_codim2 = None
    # Also check all 18 coordinate hyperplanes and weight-2 hyperplanes!
    candidates = []
    for i in range(18):
        v = np.zeros(18, dtype=int); v[i] = 1; candidates.append(v)
    for i in range(18):
        for j in range(i+1, 18):
            v = np.zeros(18, dtype=int); v[i] = 1; v[j] = 1; candidates.append(v)
    for _ in range(3000):
        v = rng.integers(0, 2, size=18)
        if v.any():
            candidates.append(v)
    for L1 in candidates:
        vals = (F @ L1) % 2
        for c1 in (0, 1):
            subF = F[vals == c1]
            # check if affine rank+1 of subF is < 18 (since L1.z = c1 is already 1 relation, rank+1 <= 18)
            aug2 = np.hstack([subF, np.ones((len(subF), 1), dtype=int)])
            # fast rank over F_2
            M = aug2.copy()
            rk = 0
            for col in range(19):
                p = None
                for row in range(rk, len(M)):
                    if M[row, col]:
                        p = row; break
                if p is None: continue
                M[[rk, p]] = M[[p, rk]]
                for row in range(len(M)):
                    if row != rk and M[row, col]:
                        M[row] ^= M[rk]
                rk += 1
            if rk < 18:
                min_codim2 = (L1, c1, len(subF), rk)
                break
        if min_codim2:
            break
    print(f"m=3, b=3, q=2, T=I_3: codim-2 avoiding sheet found in search? {min_codim2 is not None}", min_codim2[:3] if min_codim2 else "")

def check_m2_b3_f2():
    """Check m = 2, b = 3 over F_2! Track 14 bound: codim <= b - m = 1 is surjective,
    so avoiding needs codim >= 2 (= b - m + 1). Is codim = 2 achievable?!"""
    # Build fiber of T = I_2 in (F_2^{2x3})^2 (total 2^12 = 4096 pairs, super fast!)
    Xs = [np.array([[(bits >> (3*i + j)) & 1 for j in range(3)] for i in range(2)], dtype=int)
          for bits in range(64)]
    T = np.eye(2, dtype=int)
    fiber = []
    for X in Xs:
        for Y in Xs:
            if np.array_equal((X @ Y.T) % 2, T):
                fiber.append(np.concatenate([X.ravel(), Y.ravel()]))
    F = np.array(fiber, dtype=int) # shape (N, 12)
    print(f"m=2, b=3, q=2, T=I_2: |fiber| = {len(F)}")
    # Check ALL 2^12 - 1 = 4095 nonzero L1! For each (L1, c1), check affine rank of subF!
    # A codim-2 sheet avoids F iff for some L1, c1, affine rank+1 of {z in F : L1.z = c1} < 12!
    # Wait: total 12 vars + 1 const = 13 cols; on L1.z = c1, max rank is 12; < 12 means a second independent equation vanishes!
    found = None
    for mask in range(1, 1 << 12):
        L1 = np.array([(mask >> b) & 1 for b in range(12)], dtype=int)
        vals = (F @ L1) % 2
        for c1 in (0, 1):
            subF = F[vals == c1]
            # compute GF(2) rank of [subF | 1] using bitmasks for speed!
            basis = []
            for row in subF:
                x = 1 # const bit at pos 0
                for j in range(12):
                    if row[j]:
                        x |= (1 << (j + 1))
                for b in basis:
                    x = min(x, x ^ b)
                if x:
                    basis.append(x)
                    if len(basis) == 12:
                        break
            if len(basis) < 12:
                found = (L1.tolist(), c1, len(subF), len(basis))
                break
        if found:
            break
    print(f"m=2, b=3, q=2, T=I_2: EXHAUSTIVE codim-2 avoiding sheet exists? {found}")
    # Also check singular targets T = diag(1,0) and T = 0!
    for name, T in [("E_00", np.array([[1,0],[0,0]])), ("0", np.zeros((2,2), dtype=int))]:
        fiber = []
        for X in Xs:
            for Y in Xs:
                if np.array_equal((X @ Y.T) % 2, T):
                    fiber.append(np.concatenate([X.ravel(), Y.ravel()]))
        F = np.array(fiber, dtype=int)
        found = None
        for mask in range(1, 1 << 12):
            L1 = np.array([(mask >> b) & 1 for b in range(12)], dtype=int)
            vals = (F @ L1) % 2
            for c1 in (0, 1):
                subF = F[vals == c1]
                basis = []
                for row in subF:
                    x = 1
                    for j in range(12):
                        if row[j]:
                            x |= (1 << (j + 1))
                    for b in basis:
                        x = min(x, x ^ b)
                    if x:
                        basis.append(x)
                        if len(basis) == 12:
                            break
                if len(basis) < 12:
                    found = (L1.tolist(), c1, len(subF), len(basis))
                    break
            if found:
                break
        print(f"m=2, b=3, q=2, T={name} (|fiber|={len(F)}): EXHAUSTIVE codim-2 avoiding sheet? {found}")

if __name__ == "__main__":
    for q in [2, 3, 5]:
        check_m2_b2_fq(q)
    print("-" * 60)
    check_m3_b3_f2()
    print("-" * 60)
    check_m2_b3_f2()
