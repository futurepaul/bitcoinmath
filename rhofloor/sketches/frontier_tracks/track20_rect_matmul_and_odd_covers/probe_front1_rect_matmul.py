#!/usr/bin/env python3
"""
Track 20 Front 1 Discovery Script:
Probe minAvoidCodim(m, b, K) for rectangular X * Y^T (2 <= m < b):
  1. (m=3, b=4, q=2): distinguishes b-m+1 (=2), b-m+2 (=3), and b (=4)!
  2. (m=2, b=4, q=2): tests codim 3 (= b-m+1) vs codim 4 (= b = b-m+2)!
  3. (m=2, b=3, q=3): tests codim 2 (= b-m+1) vs codim 3 (= b = b-m+2)!
"""
import numpy as np


def gf2_rank_int64(arr):
    """Exact rank over GF(2) of an array of uint64 bitmasks."""
    basis = []
    for x in arr:
        v = int(x)
        for b in basis:
            if (v ^ b) < v:
                v ^= b
        if v:
            basis.append(v)
    return len(basis)


def gf2_rank_fast(arr):
    """Fast GF(2) rank using numpy vectorized pivot elimination."""
    v = arr.copy()
    rank = 0
    while v.size > 0:
        nz = np.flatnonzero(v)
        if nz.size == 0:
            break
        piv = int(v[nz[0]])
        rank += 1
        bit = 1 << (piv.bit_length() - 1)
        v = v[nz[1:]]
        mask = (v & bit) != 0
        v[mask] ^= piv
    return rank


def enum_fiber_f2(m, b, T):
    """Enumerate ALL (X, Y) in (F_2^{m x b})^2 with X @ Y.T == T as bitmasks (with leading 1-bit for affine)."""
    # Precompute all vectors in F_2^b
    n_vec = 1 << b
    vecs = np.array([[(v >> j) & 1 for j in range(b)] for v in range(n_vec)], dtype=np.uint8)
    # All X in F_2^{m x b}: total 2^{m*b}
    nX = 1 << (m * b)
    # Wait: for m=3, b=4, nX = 4096. For each X, solve X @ y_r = T[:, r] for each row r of Y!
    # That's 4096 * 16 = 65536 vector products — super fast!
    masks = []
    # Precompute dot products table of size n_vec x n_vec
    dots = (vecs @ vecs.T) & 1  # shape (n_vec, n_vec)
    T_cols = [tuple(int(T[i, r]) for i in range(m)) for r in range(m)]

    # Better: represent X as tuple of m row-indices in 0..n_vec-1
    # For each row-tuple of X, compute X @ vecs.T (m x n_vec) via lookup in dots!
    for x_int in range(nX):
        rows = [(x_int >> (i * b)) & (n_vec - 1) for i in range(m)]
        # For each v in 0..n_vec-1, compute (X @ v) as an m-bit integer
        xv = np.zeros(n_vec, dtype=np.uint8)
        for i in range(m):
            xv |= (dots[rows[i]] << i)
        # Find solutions for each column r of T
        sols = []
        ok = True
        for r in range(m):
            target_bits = sum((int(T[i, r]) << i) for i in range(m))
            s = np.flatnonzero(xv == target_bits)
            if s.size == 0:
                ok = False
                break
            sols.append(s)
        if not ok:
            continue
        # Cartesian product of sols
        if m == 2:
            s0, s1 = sols
            y_ints = (s0[:, None] | (s1[None, :] << b)).ravel()
        elif m == 3:
            s0, s1, s2 = sols
            y_ints = (s0[:, None, None] | (s1[None, :, None] << b) | (s2[None, None, :] << (2 * b))).ravel()
        else:
            raise ValueError("m must be 2 or 3")
        # Full mask: bit 0 = 1 (affine), bits 1..mb = x_int, bits mb+1..2mb = y_int
        full = (1 | (x_int << 1) | (y_ints.astype(np.int64) << (1 + m * b)))
        masks.append(full)
    if not masks:
        return np.array([], dtype=np.int64)
    return np.concatenate(masks)


def parity_array(arr, mask):
    """Compute popcount(arr & mask) & 1 for int64 array."""
    x = arr & mask
    # Fast SWAR popcount for up to 32 bits
    x = x - ((x >> 1) & 0x55555555)
    x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
    x = (x + (x >> 4)) & 0x0F0F0F0F
    x = (x + (x >> 8)) & 0x00FF00FF
    x = (x + (x >> 16)) & 0x0000FFFF
    return x & 1


def probe_f2_case(m, b, n_rand_l1=2000, n_rand_pairs=3000):
    print(f"\n=== PROBE (m={m}, b={b}, q=2): 2mb={2*m*b}, b-m={b-m}, b-m+1={b-m+1}, b-m+2={b-m+2}, b={b} ===")
    dim_amb = 2 * m * b
    rng = np.random.default_rng(202604)
    targets = []
    for r in range(m + 1):
        T = np.zeros((m, m), dtype=np.uint8)
        for i in range(r):
            T[i, i] = 1
        targets.append((f"diag_rank_{r}", T))

    # Candidate L1s: all weight-1, all weight-2, plus random
    cands_l1 = []
    for i in range(dim_amb):
        cands_l1.append(1 << (i + 1))
    for i in range(dim_amb):
        for j in range(i + 1, dim_amb):
            cands_l1.append((1 << (i + 1)) | (1 << (j + 1)))
    for _ in range(n_rand_l1):
        cands_l1.append(int(rng.integers(1, 1 << dim_amb)) << 1)
    # Deduplicate preserving order
    cands_l1 = list(dict.fromkeys(cands_l1))

    for name, T in targets:
        fib = enum_fiber_f2(m, b, T)
        aff_rk = gf2_rank_fast(fib)
        print(f"  Target {name}: |fiber|={len(fib)}, aff_rank+1={aff_rk}/{dim_amb+1}")

        # 1. Check codim-2 avoiding sheets (need aff_rank(fib cap {L1=c1}) < dim_amb)
        hit_c2 = None
        for l1 in cands_l1:
            p1 = parity_array(fib, l1)
            for c1 in (0, 1):
                sub = fib[p1 == c1]
                rk = gf2_rank_fast(sub)
                if rk < dim_amb:
                    hit_c2 = (l1, c1, len(sub), rk)
                    break
            if hit_c2:
                break
        print(f"    codim-2 avoiding ({len(cands_l1)} L1s): {hit_c2}")

        # 2. Check codim-3 avoiding sheets (need aff_rank(fib cap {L1=c1, L2=c2}) < dim_amb - 1)
        # Try ALL coordinate pairs (i, j) + structured pairs + random pairs
        hit_c3 = None
        pairs = []
        # All coordinate pairs
        for i in range(dim_amb):
            for j in range(i + 1, dim_amb):
                pairs.append((1 << (i + 1), 1 << (j + 1)))
        # Random coupled pairs
        for _ in range(n_rand_pairs):
            a = int(rng.integers(1, 1 << dim_amb)) << 1
            b_m = int(rng.integers(1, 1 << dim_amb)) << 1
            if a != b_m:
                pairs.append((a, b_m))
        for l1, l2 in pairs:
            p1 = parity_array(fib, l1)
            p2 = parity_array(fib, l2)
            for c1 in (0, 1):
                for c2 in (0, 1):
                    sub = fib[(p1 == c1) & (p2 == c2)]
                    rk = gf2_rank_fast(sub)
                    if rk < dim_amb - 1:
                        hit_c3 = (bin(l1 >> 1), c1, bin(l2 >> 1), c2, len(sub), rk)
                        break
                if hit_c3:
                    break
            if hit_c3:
                break
        print(f"    codim-3 avoiding ({len(pairs)} pairs): {hit_c3}")

        # If m=2, b=4, also check codim-4 (already know row=0 avoids I_2)
        if b == 4 and m == 2:
            # Check coordinate triples for codim-4 avoiding!
            hit_c4 = None
            triples = []
            for i in range(dim_amb):
                for j in range(i + 1, dim_amb):
                    for k in range(j + 1, dim_amb):
                        triples.append((1 << (i + 1), 1 << (j + 1), 1 << (k + 1)))
            for l1, l2, l3 in triples:
                p1 = parity_array(fib, l1)
                p2 = parity_array(fib, l2)
                p3 = parity_array(fib, l3)
                for c1 in (0, 1):
                    for c2 in (0, 1):
                        for c3 in (0, 1):
                            sub = fib[(p1 == c1) & (p2 == c2) & (p3 == c3)]
                            rk = gf2_rank_fast(sub)
                            if rk < dim_amb - 2:
                                hit_c4 = (l1 >> 1, c1, l2 >> 1, c2, l3 >> 1, c3, len(sub), rk)
                                break
                        if hit_c4:
                            break
                    if hit_c4:
                        break
                if hit_c4:
                    break
            print(f"    codim-4 avoiding (all {len(triples)} coord triples): {hit_c4 is not None}")


def probe_m2_b3_f3():
    """Probe (m=2, b=3, q=3): 2mb = 12, b-m+1 = 2!
    Does ANY codim-2 affine sheet in (F_3^{2x3})^2 avoid T = I_2, diag(1,0), or 0?
    Over F_3, a codim-2 sheet is {L1(z)=c1, L2(z)=c2}, avoiding T iff (L1, L2)(F(T)) misses (c1, c2) in F_3^2!"""
    print("\n=== PROBE (m=2, b=3, q=3): 2mb=12, b-m+1=2 ===")
    # Enumerate ALL 3^6 = 729 matrices X in F_3^{2x3}
    vecs = np.array([[a, b, c] for a in range(3) for b in range(3) for c in range(3)], dtype=np.int8)  # 27 x 3
    dots = (vecs @ vecs.T) % 3  # 27 x 27

    def enum_fiber_f3(T):
        pts = []
        for r0 in range(27):
            for r1 in range(27):
                # X has rows vecs[r0], vecs[r1]
                d0 = dots[r0]
                d1 = dots[r1]
                s0 = np.flatnonzero((d0 == T[0, 0]) & (d1 == T[1, 0]))
                if s0.size == 0:
                    continue
                s1 = np.flatnonzero((d0 == T[0, 1]) & (d1 == T[1, 1]))
                if s1.size == 0:
                    continue
                xvec = np.concatenate([vecs[r0], vecs[r1]])
                for y0 in s0:
                    for y1 in s1:
                        pts.append(np.concatenate([xvec, vecs[y0], vecs[y1]]))
        return np.array(pts, dtype=np.int8)

    rng = np.random.default_rng(202604)
    targets = [
        ("I_2", np.array([[1, 0], [0, 1]])),
        ("diag_1_0", np.array([[1, 0], [0, 0]])),
        ("zero", np.array([[0, 0], [0, 0]])),
    ]
    # Test structured + random pairs (L1, L2) in F_3^{12}
    # First: all coordinate pairs, weight-2 pairs, and 10000 random pairs!
    for name, T in targets:
        fib = enum_fiber_f3(T)
        print(f"  Target {name}: |fiber|={len(fib)}")
        # Check 1: all 66 coordinate pairs + 5000 random independent pairs of functionals
        # Vectorized batch check!
        L1s = rng.integers(0, 3, size=(5000, 12), dtype=np.int8)
        L2s = rng.integers(0, 3, size=(5000, 12), dtype=np.int8)
        # Also include sparse coupled pairs (weight <= 3 on X and Y)
        sparse1 = []
        sparse2 = []
        for i in range(12):
            for j in range(i + 1, 12):
                v1 = np.zeros(12, dtype=np.int8); v1[i] = 1
                v2 = np.zeros(12, dtype=np.int8); v2[j] = 1
                sparse1.append(v1); sparse2.append(v2)
        # Add random weight-2 and weight-3 functionals
        for _ in range(2000):
            for w in (2, 3):
                v1 = np.zeros(12, dtype=np.int8)
                v2 = np.zeros(12, dtype=np.int8)
                idx1 = rng.choice(12, size=w, replace=False)
                idx2 = rng.choice(12, size=w, replace=False)
                v1[idx1] = rng.integers(1, 3, size=w)
                v2[idx2] = rng.integers(1, 3, size=w)
                sparse1.append(v1); sparse2.append(v2)
        L1_all = np.vstack([np.array(sparse1), L1s])
        L2_all = np.vstack([np.array(sparse2), L2s])
        # Keep only linearly independent pairs
        found = None
        for k in range(len(L1_all)):
            u, v = L1_all[k], L2_all[k]
            if not np.any(u) or not np.any(v):
                continue
            if np.array_equal(u, v) or np.array_equal(u, (2 * v) % 3):
                continue
            vals = ((fib @ u) % 3) * 3 + ((fib @ v) % 3)
            if np.unique(vals).size < 9:
                found = (u.tolist(), v.tolist(), np.unique(vals).tolist())
                break
        print(f"    codim-2 avoiding ({len(L1_all)} pairs): {found}")


if __name__ == "__main__":
    probe_f2_case(3, 4, n_rand_l1=1500, n_rand_pairs=3000)
    probe_f2_case(2, 4, n_rand_l1=1000, n_rand_pairs=2000)
    probe_m2_b3_f3()
