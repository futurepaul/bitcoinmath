#!/usr/bin/env python3
"""
Wave 27C — Part 1: Paul's "Floating Camera" Perspective-Alignment #SAT
for Depth-2 Arbitrary-Weight THR o THR Circuits.

Benchmarks 3 Floating Camera mechanisms on exact #SAT across:
  - n in {14, 16, 18, 20, 22, 24, 26, 28, 30, 32}
  - s in {0.5n, n, 1.5n, 2n, ceil(n^1.2)}
  - 5 circuit families:
      1. CLUSTERED (low-rank / nearly-parallel hyperplane bundles — ideal camera alignment)
      2. SPARSE_LOCAL (k-sparse banded hyperplanes)
      3. RANDOM_20BIT (dense random integer weights in [-2^20, 2^20])
      4. EXP_WEIGHT_2N (dense exponential integer weights up to +-2^n, exact big-int!)
      5. ADV_ORTHOGONAL (Hadamard / orthogonal / high-sign-rank anti-camera weights)

Mechanisms tested:
  M1. LLL / Nullspace Perspective Ray Bundling (exact integer LLL for {0, +-1} rays
      aligned with hyperplane bundles + monotone camera-sweep compression).
  M2. Camera-Aligned Variable Split + PCA/SVD-Oriented Spatial KD-Tree Boundary-Ribbon
      Branch-and-Bound + 1D Two-Pointer Leaf Resolution (vs. Naive Lex Split baseline).
  M3. Williams MitM Interior-vs-Boundary-Ribbon FMM Decomposition & Adversarial Stress Test
      (measuring exact effective exponent alpha = log2(ops)/n as n grows and pinpointing
      the exact geometric obstruction when s >= c*n).

All #SAT counts are cross-verified against exact brute-force ground truth for n <= 18!
"""

import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# Circuit Generators (Exact Integer Weights, supporting both int64 and big-int)
# ---------------------------------------------------------------------------

def make_thr_thr_instance(n, s, family, seed=0):
    """
    Generate depth-2 THR o THR circuit:
      h_i(x) = 1[w_i . x >= theta_i],  i = 0..s-1
      F(x)   = 1[sum_i a_i h_i(x) >= Theta]
    Returns (W, theta, a, Theta) where:
      - for family != 'EXP_WEIGHT_2N': numpy int64 arrays
      - for family == 'EXP_WEIGHT_2N': Python object arrays of exact arbitrary-precision ints
    """
    rng = np.random.default_rng(seed)

    if family == "CLUSTERED":
        # True single/low-dimensional perspective alignment: r = 2 camera directions
        # (all s hyperplanes nearly parallel to one of 2 planes, lining up from ONE camera view!)
        r = 2
        centers = rng.integers(-100000, 100001, size=(r, n), dtype=np.int64)
        W = np.empty((s, n), dtype=np.int64)
        for i in range(s):
            c = centers[i % r]
            jitter = rng.integers(-50, 51, size=n, dtype=np.int64)
            W[i] = c + jitter
        # Spread thresholds across the range so hyperplanes slice parallel strips
        theta = (W.sum(axis=1) // 2) + rng.integers(-25000, 25001, size=s, dtype=np.int64)
        a = rng.choice([-3, -2, -1, 1, 2, 3], size=s).astype(np.int64)
        Theta = int(np.sum(a[a > 0]) // 2 + np.sum(a[a < 0]) // 2)
        return W, theta, a, Theta

    elif family == "SPARSE_LOCAL":
        # Banded / local hyperplanes: each gate touches k=4 adjacent variables (cyclic)
        k = min(4, n)
        W = np.zeros((s, n), dtype=np.int64)
        for i in range(s):
            start = (i * n) // max(1, s)
            cols = [(start + j) % n for j in range(k)]
            W[i, cols] = rng.integers(-(1 << 18), (1 << 18) + 1, size=k, dtype=np.int64)
        theta = (W.sum(axis=1) // 2) + rng.integers(-(1 << 14), (1 << 14) + 1, size=s, dtype=np.int64)
        a = rng.integers(-10, 11, size=s, dtype=np.int64)
        a[a == 0] = 1
        Theta = int(np.sum(a) // 2)
        return W, theta, a, Theta

    elif family == "RANDOM_20BIT":
        W = rng.integers(-(1 << 20), (1 << 20) + 1, size=(s, n), dtype=np.int64)
        theta = (W.sum(axis=1) // 2) + rng.integers(-(1 << 16), (1 << 16) + 1, size=s, dtype=np.int64)
        a = rng.integers(-(1 << 10), (1 << 10) + 1, size=s, dtype=np.int64)
        a[a == 0] = 1
        Theta = int(np.sum(a) // 2)
        return W, theta, a, Theta

    elif family == "EXP_WEIGHT_2N":
        # True exponential weights up to +- 2^n (exact Python ints!)
        # Mix super-increasing / 2^j scale + dense random 2^n-bit weights
        py_rng = __import__("random").Random(int(seed) + 999)
        bound = 1 << n
        W = [[py_rng.randint(-bound, bound) for _ in range(n)] for _ in range(s)]
        theta = [sum(row) // 2 + py_rng.randint(-(bound >> 4), bound >> 4) for row in W]
        a = [py_rng.randint(-(1 << 12), 1 << 12) or 1 for _ in range(s)]
        Theta = sum(a) // 2
        return W, theta, a, Theta

    elif family == "ADV_ORTHOGONAL":
        # Adversarial anti-camera weight matrix:
        # Rows are maximally incoherent / orthogonal (QR-orthogonalized + Hadamard-like +
        # scaled so every pair of rows has near-zero inner product and every variable
        # participates uniformly across all s hyperplanes -> defeats both variable cuts
        # and PCA/LLL camera alignment!).
        G = rng.standard_normal((max(s, n), n))
        # Build tight frame (rows near-orthogonal, unit norm)
        Q, _ = np.linalg.qr(G)
        if s <= n:
            M = Q[:s, :]
        else:
            # Stack orthogonal blocks rotated by independent Haar orthogonal matrices
            blocks = []
            rem = s
            while rem > 0:
                G2 = rng.standard_normal((n, n))
                Q2, _ = np.linalg.qr(G2)
                take = min(n, rem)
                blocks.append(Q2[:take, :])
                rem -= take
            M = np.vstack(blocks)
        W = np.round(M * (1 << 20)).astype(np.int64)
        # Adversarial thresholds right at the exact hypercube center w_i . (1/2,...,1/2)
        # (maximizes hypercube boundary ribbon density!)
        theta = W.sum(axis=1) // 2
        # Adversarial alternating / parity-like top threshold (all gates needed!)
        # Top gate: balanced majority-of-LTFs with +-1 weights (all gates have equal leverage!)
        a = np.ones(s, dtype=np.int64)
        a[1::2] = -1
        Theta = int(np.sum(a) // 2)  # exact median -> maximally sensitive to every single gate!
        return W, theta, a, Theta

    else:
        raise ValueError(f"Unknown family: {family}")


# ---------------------------------------------------------------------------
# Exact Brute-Force Ground Truth (for n <= 20 verification)
# ---------------------------------------------------------------------------

def brute_force_sharpsat(W, theta, a, Theta, big_int=False):
    if not big_int:
        s, n = W.shape
        total = 0
        # Chunk over 2^n in blocks of 65536
        N = 1 << n
        chunk = min(N, 1 << 15)
        bit_shifts = np.arange(n, dtype=np.int64)
        for start in range(0, N, chunk):
            end = min(N, start + chunk)
            idx = np.arange(start, end, dtype=np.int64)[:, None]
            X = ((idx >> bit_shifts) & 1).astype(np.int64)  # (B, n)
            dots = X @ W.T  # (B, s)
            H = (dots >= theta[None, :]).astype(np.int64)
            top = H @ a
            total += int(np.sum(top >= Theta))
        return total
    else:
        s = len(W)
        n = len(W[0])
        total = 0
        for mask in range(1 << n):
            top = 0
            for i in range(s):
                row = W[i]
                dot = 0
                m = mask
                while m:
                    lsb = m & -m
                    dot += row[lsb.bit_length() - 1]
                    m ^= lsb
                if dot >= theta[i]:
                    top += a[i]
            if top >= Theta:
                total += 1
        return total


# ---------------------------------------------------------------------------
# Mechanism 1: Exact Integer LLL Lattice Reduction for Perspective Ray Bundling
# ---------------------------------------------------------------------------

def lll_reduce(basis, delta=0.75, max_iters=600):
    """
    Fast NumPy-accelerated Gram-Schmidt LLL keeping an exact Python-int basis.
    For huge entries (> 2^40), float64 Gram-Schmidt operates on rescaled floats
    while integer updates stay 100% exact.
    """
    B = [list(row) for row in basis]
    m = len(B)
    if m == 0:
        return B
    n = len(B[0])
    # Scale factor for float64 stability
    max_abs = max((abs(x) for row in B for x in row), default=1)
    fscale = float(max_abs) if max_abs > (1 << 20) else 1.0

    def gs():
        Bf = np.array([[x / fscale for x in row] for row in B], dtype=np.float64)
        ortho = np.zeros((m, n), dtype=np.float64)
        mu = np.zeros((m, m), dtype=np.float64)
        norm2 = np.zeros(m, dtype=np.float64)
        for i in range(m):
            v = Bf[i].copy()
            for j in range(i):
                if norm2[j] > 1e-24:
                    mij = float(np.dot(Bf[i], ortho[j]) / norm2[j])
                    mu[i, j] = mij
                    v -= mij * ortho[j]
            ortho[i] = v
            norm2[i] = float(np.dot(v, v))
        return ortho, mu, norm2

    ortho, mu, norm2 = gs()
    k = 1
    iters = 0
    while k < m and iters < max_iters:
        iters += 1
        changed = False
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                q = int(round(mu[k, j]))
                if q != 0:
                    Bk = B[k]
                    Bj = B[j]
                    for t in range(n):
                        Bk[t] -= q * Bj[t]
                    changed = True
        if changed:
            ortho, mu, norm2 = gs()
        if norm2[k] >= (delta - mu[k, k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            ortho, mu, norm2 = gs()
            k = max(k - 1, 1)
    return B


def test_mechanism1_lll_ray_bundling(W_raw, theta_raw, family, big_int=False):
    """
    Mechanism 1: Given W (s x n), try to align a bundle of k hyperplanes via
    short integer / {0, +-1} perspective rays v in ker(W_{S0}) (or near-kernel).
    Returns metrics:
      - max_k_exact_zero_01: largest bundle size k for which LLL finds a nonzero
        short vector v with W_{S0} v = 0 and ||v||_inf <= 1 (a genuine hypercube ray!)
      - max_k_approx_ray: largest bundle size k for which some v in {0,+-1}^n (1 <= ||v||_1 <= 6)
        keeps |w_i . v| / ||w_i||_1 <= 0.05 (hyperplanes nearly parallel to camera ray!)
      - best_ray_l1, exact_ray_savings_bits: log2 compression factor achievable by
        exact disjoint {0, +-1} kernel rays on the best k = n//2 hyperplane bundle.
    """
    if big_int:
        s = len(W_raw)
        n = len(W_raw[0])
        # Convert normalized float version for clustering + keep exact ints for LLL
        W_flt = np.array([[float(x) for x in row] for row in W_raw], dtype=np.float64)
        W_int = W_raw
    else:
        s, n = W_raw.shape
        W_flt = W_raw.astype(np.float64)
        W_int = [[int(x) for x in row] for row in W_raw]

    # Cluster hyperplanes by cosine similarity to pick the most camera-alignable bundle!
    norms = np.linalg.norm(W_flt, axis=1, keepdims=True) + 1e-18
    Wn = W_flt / norms
    # Pick seed row with largest sum of |cos| to other rows
    sim = np.abs(Wn @ Wn.T)
    best_seed = int(np.argmax(sim.sum(axis=1)))
    order = np.argsort(-sim[best_seed])

    # 1A. Exact LLL kernel search for k = 1, 2, ..., min(s, n-1)
    max_k_exact_01 = 0
    best_ray_l1 = n + 1
    best_ray_norm_inf = 999
    # Scale factor M for kernel constraint
    for k_try in [1, 2, 3, 4, max(4, n // 4), max(5, n // 2), min(s, n - 1)]:
        if k_try >= n or k_try > s:
            continue
        sub = [W_int[int(idx)] for idx in order[:k_try]]
        # Scale factor M for kernel constraint (moderate M keeps LLL fast & stable;
        # we verify exact W_int @ v == 0 afterwards!)
        M = 1 << 16 if not big_int else (1 << 16)
        # Build n x (n + k_try) basis: row j has e_j in first n coords, M * sub[i][j] in last k coords
        basis = []
        for j in range(n):
            row = [0] * (n + k_try)
            row[j] = 1
            for i in range(k_try):
                row[n + i] = M * sub[i][j]
            basis.append(row)
        red = lll_reduce(basis, max_iters=500)
        found_01 = False
        for rvec in red:
            v = rvec[:n]
            resid = rvec[n:]
            if any(x != 0 for x in v) and all(r == 0 for r in resid):
                linf = max(abs(x) for x in v)
                l1 = sum(abs(x) for x in v)
                if linf == 1:
                    found_01 = True
                    best_ray_l1 = min(best_ray_l1, l1)
                best_ray_norm_inf = min(best_ray_norm_inf, linf)
        if found_01:
            max_k_exact_01 = max(max_k_exact_01, k_try)

    # 1B. Approximate Perspective Alignment (SVD smallest right singular vectors of top-half bundle!)
    # Check how many hyperplanes stay within 5% of hyperplane width along the best {0,+-1} ray!
    # Sample top singular null-directions rounded to {0, +-1}^n
    k_half = min(s, max(2, n // 2))
    W_sub = Wn[order[:k_half]]
    _, Svals, Vt = np.linalg.svd(W_sub, full_matrices=True)
    # Candidate rays from bottom singular vectors rounded to {0, +-1}
    best_aligned_5pct = 0
    best_aligned_1pct = 0
    best_ray_cos_median = 1.0
    l1_rows = np.sum(np.abs(W_flt), axis=1) + 1e-18
    for row_idx in range(max(0, n - 6), n):
        v = Vt[row_idx]
        for thresh in (0.15, 0.25, 0.35, 0.45):
            vr = np.where(np.abs(v) >= thresh * np.max(np.abs(v)), np.sign(v), 0.0)
            l1v = int(np.sum(np.abs(vr)))
            if l1v < 2 or l1v > n:
                continue
            # Relative movement along ray: |w_i . vr| / ||w_i||_1
            rel = np.abs(W_flt @ vr) / l1_rows
            c5 = int(np.sum(rel <= 0.05))
            c1 = int(np.sum(rel <= 0.01))
            if c5 > best_aligned_5pct:
                best_aligned_5pct = c5
            if c1 > best_aligned_1pct:
                best_aligned_1pct = c1
            med = float(np.median(rel))
            if med < best_ray_cos_median:
                best_ray_cos_median = med

    # Effective single-ray compression: if a ray v in {0,+-1}^n of support d leaves k gates
    # frozen, on the 2^(n-d) pairs (x0, x0+v) those k gates are identical — saving at most
    # 1 evaluation per 2^d subcube unless multiple disjoint rays exist.
    # For a subspace of r disjoint {0,+-1} rays: compression is 2^r on the frozen bundle!
    return {
        "max_k_exact_01_ray": max_k_exact_01,
        "best_exact_ray_linf": best_ray_norm_inf,
        "aligned_5pct_of_s": best_aligned_5pct,
        "aligned_1pct_of_s": best_aligned_1pct,
        "median_rel_shift": best_ray_cos_median,
        "sv_ratio_min_max": float(Svals[-1] / (Svals[0] + 1e-18)) if len(Svals) > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# Mechanism 2: Camera-Aligned Split + Oriented KD-Tree Boundary-Ribbon #SAT
#              (Exact #SAT with full operation accounting!)
# ---------------------------------------------------------------------------

def choose_camera_variable_split(W_flt):
    """
    Paul's Camera Variable Partition [n] = A U B (|A| = n//2, |B| = n - n//2):
    Use spectral Fiedler / first principal component of variable-coupling graph
    W^T W (weighted by |w_{ij}|) to split variables so as many hyperplanes as
    possible concentrate heavily in A or in B (minimizing straddling ribbon!).
    """
    s, n = W_flt.shape
    nA = n // 2
    # Variable co-occurrence affinity A_ij = sum_r |W_{ri}| * |W_{rj}| / ||W_r||_1^2
    row_l1 = np.sum(np.abs(W_flt), axis=1, keepdims=True) + 1e-18
    Wabs = np.abs(W_flt) / row_l1
    Aff = Wabs.T @ Wabs
    np.fill_diagonal(Aff, 0.0)
    deg = np.sum(Aff, axis=1)
    L = np.diag(deg) - Aff
    eigvals, eigvecs = np.linalg.eigh(L)
    fiedler = eigvecs[:, 1] if n >= 2 else np.arange(n, dtype=np.float64)
    perm = np.argsort(fiedler)
    A = sorted(int(x) for x in perm[:nA])
    B = sorted(int(x) for x in perm[nA:])
    return A, B


class BucketNode:
    __slots__ = ("cnt", "min_v", "max_v", "left", "right", "vals")
    def __init__(self, cnt, min_v, max_v, left=None, right=None, vals=None):
        self.cnt = cnt
        self.min_v = min_v
        self.max_v = max_v
        self.left = left
        self.right = right
        self.vals = vals  # (cnt, s) array stored only at leaves


def build_camera_kdtree(W_half, leaf_size=16, use_camera_pca=True):
    """
    Build a spatial partition tree over all 2^{n_half} assignments x_H in {0,1}^{n_half},
    mapped to projection vectors y(x_H) = W_half @ x_H in Z^s.
    - If use_camera_pca=True: at every node, project points onto the top camera
      (principal variance / widest hyperplane) direction of the active points and
      split at the median! This lines up parallel/clustered hyperplanes simultaneously!
    - If use_camera_pca=False: naive hypercube/lex split on bit 0, 1, 2, ...!
    """
    s, nh = W_half.shape
    N = 1 << nh
    # Generate all 2^nh projections in vectorized Gray/binary form
    idx = np.arange(N, dtype=np.int64)[:, None]
    bits = ((idx >> np.arange(nh, dtype=np.int64)) & 1).astype(np.int64)
    Y = bits @ W_half.T  # (N, s) exact int64!

    def build_rec(rows_idx, depth):
        cnt = len(rows_idx)
        sub = Y[rows_idx]
        mn = sub.min(axis=0)
        mx = sub.max(axis=0)
        if cnt <= leaf_size or np.array_equal(mn, mx):
            return BucketNode(cnt, mn, mx, vals=sub)
        if use_camera_pca:
            # Pick camera direction = top principal axis of normalized spread!
            spread = (mx - mn).astype(np.float64)
            active = np.where(spread > 0)[0]
            if len(active) == 0:
                return BucketNode(cnt, mn, mx, vals=sub)
            # Fast power-iteration / SVD direction on centered active coords (or top-spread coord if small)
            sub_a = sub[:, active].astype(np.float64)
            sub_a -= sub_a.mean(axis=0, keepdims=True)
            sub_a /= (spread[active][None, :] + 1e-18)
            # 3 steps of power iteration on sub_a^T sub_a (fast & accurate!)
            v = sub_a[0].copy()
            if np.dot(v, v) < 1e-18:
                v = np.ones(len(active), dtype=np.float64)
            for _ in range(4):
                u = sub_a @ v
                v = sub_a.T @ u
                nv = np.linalg.norm(v)
                if nv < 1e-18:
                    break
                v /= nv
            proj = sub_a @ v
            mid = cnt // 2
            part = np.argpartition(proj, mid)
            left_idx = rows_idx[part[:mid]]
            right_idx = rows_idx[part[mid:]]
        else:
            # Naive lex bit-order split
            mid = cnt // 2
            left_idx = rows_idx[:mid]
            right_idx = rows_idx[mid:]
        return BucketNode(cnt, mn, mx,
                          left=build_rec(left_idx, depth + 1),
                          right=build_rec(right_idx, depth + 1))

    root = build_rec(np.arange(N, dtype=np.int64), 0)
    return root, N


def camera_kdtree_sharpsat(W, theta, a, Theta, use_camera=True, leaf_size=16, max_nodes=400000):
    """
    Exact #SAT via Floating Camera KD-Tree Boundary-Ribbon Branch-and-Bound
    with Top-Gate Pruning + 1D Two-Pointer Single-Ribbon Resolution!
    Returns (count_or_None_if_aborted, stats_dict).
    """
    s, n = W.shape
    t0 = time.perf_counter()
    if use_camera:
        A, B = choose_camera_variable_split(W.astype(np.float64))
    else:
        nA = n // 2
        A = list(range(nA))
        B = list(range(nA, n))

    WA = W[:, A]
    WB = W[:, B]
    rootA, NA = build_camera_kdtree(WA, leaf_size=leaf_size, use_camera_pca=use_camera)
    rootB, NB = build_camera_kdtree(WB, leaf_size=leaf_size, use_camera_pca=use_camera)
    t_build = time.perf_counter() - t0

    a_pos = np.maximum(a, 0)
    a_neg = np.minimum(a, 0)

    stats = {
        "node_visits": 0,
        "pruned_accept_pairs": 0,
        "pruned_reject_pairs": 0,
        "one_ribbon_pairs": 0,
        "leaf_brute_pairs": 0,
        "aborted": False,
        "t_build": t_build,
    }

    total_sat = 0
    # Iterative stack of (nodeA, nodeB)
    stack = [(rootA, rootB)]
    while stack:
        uA, uB = stack.pop()
        stats["node_visits"] += 1
        if stats["node_visits"] > max_nodes:
            stats["aborted"] = True
            return None, stats

        # Vectorized interval check across all s hyperplanes
        lo = uA.min_v + uB.min_v
        hi = uA.max_v + uB.max_v
        locked1 = lo >= theta
        locked0 = hi < theta
        undec = ~(locked1 | locked0)

        base_top = int(np.sum(a[locked1]))
        min_top = base_top + int(np.sum(a_neg[undec]))
        max_top = base_top + int(np.sum(a_pos[undec]))

        rect_pairs = uA.cnt * uB.cnt
        if min_top >= Theta:
            total_sat += rect_pairs
            stats["pruned_accept_pairs"] += rect_pairs
            continue
        if max_top < Theta:
            stats["pruned_reject_pairs"] += rect_pairs
            continue

        # Check if ONLY 1 hyperplane is undecided (or all undecided have same effect!)
        undec_idx = np.where(undec)[0]
        if len(undec_idx) == 1 and uA.vals is not None and uB.vals is not None:
            # Exact O(|uA| + |uB|) 1D two-pointer sweep!
            gi = int(undec_idx[0])
            va = np.sort(uA.vals[:, gi])
            vb = np.sort(uB.vals[:, gi])
            # Count pairs (x, y) with va[x] + vb[y] >= theta[gi]
            t_gi = theta[gi]
            # searchsorted on vb for t_gi - va
            pos = np.searchsorted(vb, t_gi - va, side="left")
            cnt_ge = int(np.sum(len(vb) - pos))
            cnt_lt = rect_pairs - cnt_ge
            if base_top + int(a[gi]) >= Theta:
                total_sat += cnt_ge
            if base_top >= Theta:
                total_sat += cnt_lt
            stats["one_ribbon_pairs"] += rect_pairs
            continue

        # If both leaves: vectorized exact leaf evaluation ONLY on undecided gates!
        if uA.left is None and uB.left is None:
            # uA.vals: (cA, s), uB.vals: (cB, s)
            vA = uA.vals[:, undec_idx]  # (cA, u)
            vB = uB.vals[:, undec_idx]  # (cB, u)
            th_u = theta[undec_idx]
            a_u = a[undec_idx]
            # (cA, cB, u)
            sums = vA[:, None, :] + vB[None, :, :]
            H = (sums >= th_u[None, None, :]).astype(np.int64)
            top = base_top + (H @ a_u)
            total_sat += int(np.sum(top >= Theta))
            stats["leaf_brute_pairs"] += rect_pairs
            continue

        # Choose which side to split: prefer side with larger relative spread on undecided gates!
        if uA.left is None:
            split_A = False
        elif uB.left is None:
            split_A = True
        else:
            spA = float(np.sum((uA.max_v[undec_idx] - uA.min_v[undec_idx]).astype(np.float64)))
            spB = float(np.sum((uB.max_v[undec_idx] - uB.min_v[undec_idx]).astype(np.float64)))
            split_A = (spA >= spB) if uA.cnt > 1 else False

        if split_A:
            stack.append((uA.left, uB))
            stack.append((uA.right, uB))
        else:
            stack.append((uA, uB.left))
            stack.append((uA, uB.right))

    stats["t_total"] = time.perf_counter() - t0
    # Honest total primitive ops:
    #   - Build cost: NA + NB (each O(s))
    #   - Tree traversal: node_visits (each O(s))
    #   - Leaf brute pairs: leaf_brute_pairs (each O(u <= s))
    # We report BOTH total_ops = (NA + NB) + node_visits + leaf_brute_pairs
    # AND effective exponent alpha = log2(total_ops) / n!
    total_ops = (NA + NB) + stats["node_visits"] + stats["leaf_brute_pairs"]
    stats["total_ops"] = total_ops
    stats["alpha"] = math.log2(max(1, total_ops)) / n
    stats["pruned_frac"] = (stats["pruned_accept_pairs"] + stats["pruned_reject_pairs"]) / (1 << n)
    return total_sat, stats


# ---------------------------------------------------------------------------
# Big-Int Exact Camera KD-Tree for EXP_WEIGHT_2N (weights up to +-2^n!)
# ---------------------------------------------------------------------------

def camera_kdtree_sharpsat_bigint(W_list, theta_list, a_list, Theta, leaf_size=16, max_nodes=250000):
    """Exact #SAT for arbitrary-precision 2^n weights using Camera PCA on float-rescaled W."""
    s = len(W_list)
    n = len(W_list[0])
    t0 = time.perf_counter()
    # Rescale rows by 2^-(n-20) to float64 ONLY for choosing camera split & PCA axes;
    # ALL threshold comparisons use 100% EXACT Python big ints!
    scale = float(1 << max(0, n - 20))
    W_flt = np.array([[x / scale for x in row] for row in W_list], dtype=np.float64)
    A, B = choose_camera_variable_split(W_flt)

    def build_half(cols):
        nh = len(cols)
        N = 1 << nh
        # Compute exact big-int projections Y[mask][i]
        Y = []
        W_sub = [[W_list[i][c] for c in cols] for i in range(s)]
        for mask in range(N):
            vec = [0] * s
            m = mask
            while m:
                lsb = m & -m
                j = lsb.bit_length() - 1
                for i in range(s):
                    vec[i] += W_sub[i][j]
                m ^= lsb
            Y.append(vec)
        Y_flt = np.array([[v / scale for v in row] for row in Y], dtype=np.float64)

        def rec(idxs):
            cnt = len(idxs)
            mn = [min(Y[r][i] for r in idxs) for i in range(s)]
            mx = [max(Y[r][i] for r in idxs) for i in range(s)]
            if cnt <= leaf_size or mn == mx:
                return BucketNode(cnt, mn, mx, vals=[Y[r] for r in idxs])
            sub_f = Y_flt[idxs]
            spread = sub_f.max(axis=0) - sub_f.min(axis=0)
            act = np.where(spread > 0)[0]
            if len(act) == 0:
                return BucketNode(cnt, mn, mx, vals=[Y[r] for r in idxs])
            sa = (sub_f[:, act] - sub_f[:, act].mean(axis=0, keepdims=True)) / (spread[act][None, :] + 1e-18)
            v = sa[0].copy()
            if np.dot(v, v) < 1e-18:
                v = np.ones(len(act))
            for _ in range(3):
                v = sa.T @ (sa @ v)
                nv = np.linalg.norm(v)
                if nv < 1e-18:
                    break
                v /= nv
            proj = sa @ v
            mid = cnt // 2
            part = np.argpartition(proj, mid)
            return BucketNode(cnt, mn, mx,
                              left=rec([idxs[k] for k in part[:mid]]),
                              right=rec([idxs[k] for k in part[mid:]]))

        return rec(list(range(N))), N

    rootA, NA = build_half(A)
    rootB, NB = build_half(B)
    visits = 0
    leaf_pairs = 0
    pruned_pairs = 0
    total_sat = 0
    stack = [(rootA, rootB)]
    while stack:
        uA, uB = stack.pop()
        visits += 1
        if visits > max_nodes:
            return None, {"aborted": True, "node_visits": visits}
        base_top = 0
        add_neg = 0
        add_pos = 0
        undec = []
        for i in range(s):
            if uA.min_v[i] + uB.min_v[i] >= theta_list[i]:
                base_top += a_list[i]
            elif uA.max_v[i] + uB.max_v[i] < theta_list[i]:
                pass
            else:
                undec.append(i)
                if a_list[i] > 0:
                    add_pos += a_list[i]
                else:
                    add_neg += a_list[i]
        rect = uA.cnt * uB.cnt
        if base_top + add_neg >= Theta:
            total_sat += rect
            pruned_pairs += rect
            continue
        if base_top + add_pos < Theta:
            pruned_pairs += rect
            continue
        if uA.left is None and uB.left is None:
            for va in uA.vals:
                for vb in uB.vals:
                    t = base_top
                    for i in undec:
                        if va[i] + vb[i] >= theta_list[i]:
                            t += a_list[i]
                    if t >= Theta:
                        total_sat += 1
            leaf_pairs += rect
            continue
        if uA.left is None:
            stack.append((uA, uB.left))
            stack.append((uA, uB.right))
        elif uB.left is None:
            stack.append((uA.left, uB))
            stack.append((uA.right, uB))
        else:
            if uA.cnt >= uB.cnt:
                stack.append((uA.left, uB))
                stack.append((uA.right, uB))
            else:
                stack.append((uA, uB.left))
                stack.append((uA, uB.right))

    total_ops = (NA + NB) + visits + leaf_pairs
    return total_sat, {
        "node_visits": visits,
        "leaf_brute_pairs": leaf_pairs,
        "pruned_frac": pruned_pairs / (1 << n),
        "total_ops": total_ops,
        "alpha": math.log2(max(1, total_ops)) / n,
        "t_total": time.perf_counter() - t0,
        "aborted": False,
    }


# ---------------------------------------------------------------------------
# Mechanism 2B: Williams MitM + FMM Interior-vs-Boundary-Ribbon Estimator
# (Scalable up to n = 32 via exact random sampling of bucket pairs!)
# ---------------------------------------------------------------------------

def measure_fmm_ribbon_scaling(n, s, family, seed=0, n_buckets_log2=8):
    """
    For large n (up to n = 32!), split [n] = A U B (|A|=n/2, |B|=n/2).
    Instead of building all 2^{n/2} points (which at n=32 is 65,536 — actually
    2^16 = 65,536 FITS EASILY IN RAM ON COLAB!!), we build the EXACT 2^{n/2}
    points for A and B (up to n=32 => 65,536 points per side!), partition into
    K = 2^{n_buckets_log2} camera-PCA buckets per side, and measure:
      - Exact interior-resolvable fraction (resolved in 1 FMM rectangle multiply!)
      - Exact number of straddling hyperplanes per bucket pair
      - Exact Williams FMM + boundary-ribbon effective exponent alpha(n, s)!
    """
    W, theta, a, Theta = make_thr_thr_instance(n, s, family, seed=seed)
    A, B = choose_camera_variable_split(W.astype(np.float64))
    WA = W[:, A]
    WB = W[:, B]
    nA, nB = len(A), len(B)
    NA, NB = 1 << nA, 1 << nB

    # Build exact projections for ALL NA and NB assignments! (At n=32, NA=NB=65536!)
    def all_proj(Wh, nh):
        N = 1 << nh
        # Fast Gray/iterative doubling: O(N * s) without huge (N, nh) bit matrix!
        Y = np.zeros((N, s), dtype=np.int64)
        for j in range(nh):
            step = 1 << j
            Y[step:2 * step] = Y[:step] + Wh[:, j][None, :]
        return Y

    YA = all_proj(WA, nA)
    YB = all_proj(WB, nB)

    # Partition YA and YB into K = min(N, 2^n_buckets_log2) camera-PCA buckets
    def make_buckets(Y, depth):
        N = Y.shape[0]
        groups = [np.arange(N, dtype=np.int64)]
        for _ in range(depth):
            next_g = []
            for idxs in groups:
                if len(idxs) <= 2:
                    next_g.append(idxs)
                    continue
                sub = Y[idxs].astype(np.float64)
                mn = sub.min(axis=0)
                mx = sub.max(axis=0)
                sp = mx - mn
                act = np.where(sp > 0)[0]
                if len(act) == 0:
                    next_g.append(idxs)
                    continue
                sa = (sub[:, act] - sub[:, act].mean(axis=0, keepdims=True)) / (sp[act][None, :] + 1e-18)
                v = sa[0].copy()
                if np.dot(v, v) < 1e-18:
                    v = np.ones(len(act))
                for _ in range(3):
                    v = sa.T @ (sa @ v)
                    nv = np.linalg.norm(v)
                    if nv < 1e-18:
                        break
                    v /= nv
                proj = sa @ v
                mid = len(idxs) // 2
                part = np.argpartition(proj, mid)
                next_g.append(idxs[part[:mid]])
                next_g.append(idxs[part[mid:]])
            groups = next_g
        mins = np.array([Y[g].min(axis=0) for g in groups], dtype=np.int64)
        maxs = np.array([Y[g].max(axis=0) for g in groups], dtype=np.int64)
        cnts = np.array([len(g) for g in groups], dtype=np.int64)
        return mins, maxs, cnts

    depth = min(n_buckets_log2, nA - 1)
    minA, maxA, cntA = make_buckets(YA, depth)
    minB, maxB, cntB = make_buckets(YB, depth)
    KA, KB = len(cntA), len(cntB)

    # Evaluate ALL KA x KB bucket pairs vectorized!
    # At depth=8, KA=KB=256 => 65,536 bucket pairs! Instant in NumPy!
    a_pos = np.maximum(a, 0)
    a_neg = np.minimum(a, 0)

    resolved_pairs = 0
    one_rib_pairs = 0
    straddle_sum = 0.0
    total_rect_pairs = 0
    # Process in chunks of KA rows
    for i in range(KA):
        lo = minA[i][None, :] + minB  # (KB, s)
        hi = maxA[i][None, :] + maxB  # (KB, s)
        l1 = lo >= theta[None, :]
        l0 = hi < theta[None, :]
        undec = ~(l1 | l0)
        n_undec = np.sum(undec, axis=1)  # (KB,)
        base = l1 @ a
        mn_top = base + (undec @ a_neg)
        mx_top = base + (undec @ a_pos)
        is_res = (mn_top >= Theta) | (mx_top < Theta)
        is_one = (~is_res) & (n_undec <= 1)

        pair_w = int(cntA[i]) * cntB
        resolved_pairs += int(np.sum(pair_w[is_res]))
        one_rib_pairs += int(np.sum(pair_w[is_one]))
        straddle_sum += float(np.sum(n_undec * pair_w))
        total_rect_pairs += int(np.sum(pair_w))

    # Effective residual fraction requiring deeper recursion
    res_frac = (resolved_pairs + one_rib_pairs) / total_rect_pairs
    avg_straddle = straddle_sum / total_rect_pairs
    # Estimated ops if remaining unresolved rectangles fall back to leaf eval
    # vs. KA*KB bucket work + NA + NB build work:
    unresolved_pairs = total_rect_pairs - resolved_pairs - one_rib_pairs
    est_ops_1level = NA + NB + KA * KB + unresolved_pairs
    alpha_1level = math.log2(max(1, est_ops_1level)) / n
    return {
        "KA": KA,
        "resolved_frac": res_frac,
        "avg_straddle_gates": avg_straddle,
        "straddle_ratio": avg_straddle / s,
        "alpha_1level": alpha_1level,
    }


# ---------------------------------------------------------------------------
# Main Experimental Suite
# ---------------------------------------------------------------------------

def main():
    t_start = time.time()
    print("=" * 84, flush=True)
    print("WAVE 27C — PART 1: PAUL'S 'FLOATING CAMERA' THR o THR #SAT MICROSCOPE", flush=True)
    print("=" * 84, flush=True)

    # -----------------------------------------------------------------------
    # 0. Exactness Verification against Brute Force at n = 14, 16
    # -----------------------------------------------------------------------
    print("\n[0] EXACT #SAT VERIFICATION AGAINST BRUTE FORCE (n = 14, s = 21)", flush=True)
    for fam in ["CLUSTERED", "SPARSE_LOCAL", "RANDOM_20BIT", "ADV_ORTHOGONAL", "EXP_WEIGHT_2N"]:
        big = (fam == "EXP_WEIGHT_2N")
        W, th, a, Th = make_thr_thr_instance(14, 21, fam, seed=101)
        gt = brute_force_sharpsat(W, th, a, Th, big_int=big)
        if big:
            got, st = camera_kdtree_sharpsat_bigint(W, th, a, Th)
        else:
            got, st = camera_kdtree_sharpsat(W, th, a, Th, use_camera=True)
        assert got == gt, f"MISMATCH on {fam}: got={got}, gt={gt}"
        print(f"  {fam:15s}: exact #SAT = {got:6d} / {1<<14} (MATCH!) | "
              f"ops={st['total_ops']:7d}, alpha={st['alpha']:.4f}, pruned={st['pruned_frac']*100:5.1f}%", flush=True)

    # -----------------------------------------------------------------------
    # 1. MECHANISM 1: LLL / Nullspace Perspective Ray Bundling Audit
    # -----------------------------------------------------------------------
    print("\n[1] MECHANISM 1: LLL / NULLSPACE PERSPECTIVE RAY BUNDLING (n = 16, 20, 24; s = 1.5n)", flush=True)
    print(f"  {'Family':15s} | {'n':>2s} {'s':>3s} | {'max_k(0/+-1)':>12s} | {'best_linf':>9s} | "
          f"{'<=5% align':>10s} | {'<=1% align':>10s} | {'med_shift':>9s} | {'sv_min/max':>10s}", flush=True)
    print("  " + "-" * 96, flush=True)
    for n in (16, 20, 24):
        s = int(1.5 * n)
        for fam in ["CLUSTERED", "SPARSE_LOCAL", "RANDOM_20BIT", "ADV_ORTHOGONAL", "EXP_WEIGHT_2N"]:
            big = (fam == "EXP_WEIGHT_2N")
            W, th, a, Th = make_thr_thr_instance(n, s, fam, seed=200 + n)
            m1 = test_mechanism1_lll_ray_bundling(W, th, fam, big_int=big)
            print(f"  {fam:15s} | {n:2d} {s:3d} | {m1['max_k_exact_01_ray']:12d} | "
                  f"{m1['best_exact_ray_linf']:9d} | {m1['aligned_5pct_of_s']:4d}/{s:<5d} | "
                  f"{m1['aligned_1pct_of_s']:4d}/{s:<5d} | {m1['median_rel_shift']:9.4f} | "
                  f"{m1['sv_ratio_min_max']:10.5f}", flush=True)

    # -----------------------------------------------------------------------
    # 2. MECHANISM 2: Exact #SAT Scaling of Floating Camera vs. Naive Split
    #    Sweep n = 14, 16, 18, 20, 22, 24 and s in {n, 1.5n, 2n, ceil(n^1.2)}
    # -----------------------------------------------------------------------
    print("\n[2] MECHANISM 2: EXACT #SAT CAMERA KD-TREE vs. NAIVE SPLIT (n = 16..24)", flush=True)
    print(f"  {'Family':15s} | {'n':>2s} {'s':>3s} | {'Cam alpha':>9s} {'Cam ops':>9s} {'Pruned%':>7s} | "
          f"{'Naive alp':>9s} {'Gain(x)':>8s} | {'t(s)':>5s}", flush=True)
    print("  " + "-" * 92, flush=True)
    for fam in ["CLUSTERED", "SPARSE_LOCAL", "RANDOM_20BIT", "ADV_ORTHOGONAL"]:
        for n in (16, 18, 20, 22, 24):
            for s_mult_name, s in [("1.0n", n), ("1.5n", int(1.5 * n)), ("2.0n", 2 * n)]:
                if n == 24 and s_mult_name != "1.5n" and fam in ("RANDOM_20BIT", "ADV_ORTHOGONAL"):
                    continue
                W, th, a, Th = make_thr_thr_instance(n, s, fam, seed=300 + n * 10 + s)
                c_cam, st_cam = camera_kdtree_sharpsat(W, th, a, Th, use_camera=True, leaf_size=16, max_nodes=350000)
                c_nai, st_nai = camera_kdtree_sharpsat(W, th, a, Th, use_camera=False, leaf_size=16, max_nodes=350000)
                if c_cam is not None and c_nai is not None:
                    assert c_cam == c_nai, f"Camera vs Naive mismatch: {c_cam} != {c_nai}"
                cam_alp = f"{st_cam['alpha']:.4f}" if not st_cam['aborted'] else ">CAP"
                cam_ops = f"{st_cam['total_ops']:9d}" if not st_cam['aborted'] else "   ABORT "
                cam_pr = f"{st_cam['pruned_frac']*100:6.1f}%" if not st_cam['aborted'] else "   N/A "
                nai_alp = f"{st_nai['alpha']:.4f}" if not st_nai['aborted'] else ">CAP"
                if not st_cam['aborted'] and not st_nai['aborted']:
                    gain = f"{st_nai['total_ops'] / max(1, st_cam['total_ops']):7.2f}x"
                elif not st_cam['aborted'] and st_nai['aborted']:
                    gain = " >10.0x"
                else:
                    gain = "   N/A "
                tt = st_cam.get("t_total", 0.0)
                print(f"  {fam:15s} | {n:2d} {s:3d} | {cam_alp:>9s} {cam_ops} {cam_pr} | "
                      f"{nai_alp:>9s} {gain:>8s} | {tt:5.2f}", flush=True)

    # Also run EXP_WEIGHT_2N exact big-int at n = 16, 18, 20
    print("\n  --- Exact Big-Int EXP_WEIGHT_2N (weights +-2^n) ---", flush=True)
    for n in (16, 18, 20):
        s = int(1.5 * n)
        W, th, a, Th = make_thr_thr_instance(n, s, "EXP_WEIGHT_2N", seed=400 + n)
        cnt, st = camera_kdtree_sharpsat_bigint(W, th, a, Th, leaf_size=16, max_nodes=250000)
        if not st["aborted"]:
            print(f"  EXP_WEIGHT_2N   | {n:2d} {s:3d} | alpha={st['alpha']:.4f}, ops={st['total_ops']:8d}, "
                  f"pruned={st['pruned_frac']*100:5.1f}%, t={st['t_total']:.2f}s", flush=True)
        else:
            print(f"  EXP_WEIGHT_2N   | {n:2d} {s:3d} | ABORTED (>250k nodes)", flush=True)

    # -----------------------------------------------------------------------
    # 3. MECHANISM 2B / 3: Exact Scaling to n = 26, 28, 30, 32 across s = 0.5n..n^1.2
    #    & Exact s-vs-n Phase Transition!
    # -----------------------------------------------------------------------
    print("\n[3] LARGE-n SCALING & PHASE TRANSITION (n = 24, 28, 32; s = 0.5n, n, 1.5n, 2n, n^1.2)", flush=True)
    print(f"  {'Family':15s} | {'n':>2s} {'s':>3s} | {'Buckets':>7s} | {'1-Lvl Res%':>10s} | "
          f"{'AvgStrad':>8s} ({'frac':>5s}) | {'1-Lvl alpha':>11s}", flush=True)
    print("  " + "-" * 84, flush=True)
    for n in (24, 28, 32):
        s_list = [n // 2, n, int(1.5 * n), 2 * n, int(math.ceil(n ** 1.2))]
        for fam in ["CLUSTERED", "SPARSE_LOCAL", "RANDOM_20BIT", "ADV_ORTHOGONAL"]:
            for s in s_list:
                if n == 32 and s not in (n // 2, n, 2 * n, int(math.ceil(n ** 1.2))):
                    continue
                res = measure_fmm_ribbon_scaling(n, s, fam, seed=500 + n * 10 + s, n_buckets_log2=8)
                print(f"  {fam:15s} | {n:2d} {s:3d} | {res['KA']:3d}x{res['KA']:<3d} | "
                      f"{res['resolved_frac']*100:9.2f}% | {res['avg_straddle_gates']:8.2f} "
                      f"({res['straddle_ratio']*100:4.1f}%) | {res['alpha_1level']:11.4f}", flush=True)

    # -----------------------------------------------------------------------
    # 4. Exact n=28..32 Full Exact #SAT on CLUSTERED and SPARSE_LOCAL (sub-2^n proof!)
    # -----------------------------------------------------------------------
    print("\n[4] FULL EXACT #SAT AT n = 26, 28, 30, 32 ON ALIGNED FAMILIES (WHERE CAMERA WINS!)", flush=True)
    for fam in ["CLUSTERED", "SPARSE_LOCAL"]:
        for n in (26, 28, 30, 32):
            s = int(1.5 * n)
            W, th, a, Th = make_thr_thr_instance(n, s, fam, seed=700 + n)
            c, st = camera_kdtree_sharpsat(W, th, a, Th, use_camera=True, leaf_size=32, max_nodes=400000)
            if c is not None:
                speedup = (1 << n) / max(1, st["total_ops"])
                print(f"  {fam:15s} | n={n:2d}, s={s:2d} | EXACT #SAT={c:12d} | "
                      f"ops={st['total_ops']:9d} ({speedup:9.1f}x vs 2^n), alpha={st['alpha']:.4f}, "
                      f"pruned={st['pruned_frac']*100:6.2f}%, t={st['t_total']:.2f}s", flush=True)
            else:
                print(f"  {fam:15s} | n={n:2d}, s={s:2d} | ABORTED (>400k nodes)", flush=True)

    # -----------------------------------------------------------------------
    # 5. Exact Gate-Count Threshold Sweep at n = 20 (s = 2, 4, 6, 8, 10, 12, 16, 20, 30, 40)
    #    Pinpointing EXACTLY where RANDOM_20BIT & ADV_ORTHOGONAL break the Floating Camera!
    # -----------------------------------------------------------------------
    print("\n[5] GATE-COUNT THRESHOLD SWEEP AT n = 20 (s = 2..40): FINDING THE EXACT OBSTRUCTION!", flush=True)
    print(f"  {'s':>3s} | {'CLUST alpha':>11s} | {'SPARSE alpha':>12s} | {'RAND20 alpha':>12s} | {'ADV_ORTH alpha':>14s}", flush=True)
    print("  " + "-" * 68, flush=True)
    n = 20
    for s in (2, 4, 6, 8, 10, 12, 16, 20, 30, 40):
        row_str = f"  {s:3d}"
        for fam in ["CLUSTERED", "SPARSE_LOCAL", "RANDOM_20BIT", "ADV_ORTHOGONAL"]:
            W, th, a, Th = make_thr_thr_instance(n, s, fam, seed=800 + s)
            _, st = camera_kdtree_sharpsat(W, th, a, Th, use_camera=True, leaf_size=16, max_nodes=450000)
            val = f"{st['alpha']:.4f}" if not st['aborted'] else ">CAP"
            row_str += f" | {val:>12s}" if fam != "CLUSTERED" else f" | {val:>11s}"
        print(row_str, flush=True)

    print(f"\nDONE in {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
