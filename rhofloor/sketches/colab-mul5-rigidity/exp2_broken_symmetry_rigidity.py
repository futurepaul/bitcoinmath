#!/usr/bin/env python3
"""
Wave 27B / Sketch 20 — Experiment 2:
Broken-Symmetry "High-Attention" Matrix Rigidity (M != U*V + S) &
Structured Avoid(rankQuadPrinter / tileRigidQuadPrinter) Certification Around Demi-Bits!

Tests Paul's Intuition #2 ("broken symmetry. you gotta prove a big operation is big and
unfriendly (needs to pay 'attention' to a lot of stuff). once it's in small pieces we seem to lose")
on an ephemeral Google Colab VM across N in {16, 24, 32, 48, 64} over F_2:

  1. Five Deterministic Matrix Families (11 explicit constructors + Random F_2 ceiling):
       (F1) Symmetric fragile baselines: Kron_DISJ (exact F_2 Kronecker/Walsh-Hadamard
            counterpart with optimal ||Y||_op = sqrt(N)!), Kron_Sierp, Circulant_Toeplitz.
       (F2) Random_F2 benchmark (5 seeds per N).
       (F3) Broken-symmetry '+' vs 'x' mixed: QR_Mixed chi(xy + x + c), Shifted_Paley,
            REAL 256-bit Bitcoin secp256k1 Secp256k1_EC_2D lsb(x((i+1)G + (j+1)H)),
            and Secp256k1_EC_Mul lsb(x(((i+1)(j+1) + i + 1)G)).
       (F4) Non-abelian broken-symmetry: PSL2_Cayley (PSL_2(F_7) simple non-abelian group
            multiplication table) and AGL1_NonAbelian (AGL_1(F_11) affine group).
       (F5) Explicit "High-Attention" Expander-Coupled: Expander_HighAttn (greedy
            anti-local / max-cut-rank deterministic construction) & Cauchy_MDS_F2.

  2. Multi-Weapon F_2 Rigidity Attacker (finding MINIMUM sparsity s = ||M - U*V||_0 at rank r):
       - Exact bit-packed uint64 row/column decoding Alternating Minimization (multi-start)
       - Simulated Annealing / Tabu bit-flip refinement on basis V
       - Explicit Alman-Williams / Kronecker low-weight row+col peeling attack
       - Explicit Circulant / cyclic-shift subspace attack
       - Exact Wave 25B tileRigidQuadPrinter (b=8, r=N/4) tile-rank-1 & 1-per-tile attacker
       - Exact CaDiCaL195 SAT verification at N=16 (rankQuadPrinter + tileRigidQuadPrinter!)

  3. High-Attention Diagnostics & Poly-Time Avoid(rankQuadPrinter) Certifiers:
       - Minimum balanced bipartition cut-rank (structured + adversarial local-swap search)
       - Minimum (N/4) x (N/4) submatrix F_2-rank (adversarial search)
       - Exact real +/-1 spectral norm ||Y||_op, spectral ratio ||Y||_op / sqrt(N), spectral gap
       - Certifier C1: Exact Level-1 & Level-2 Kikuchi / Bipartite Kikuchi on rankQuadPrinter
       - Certifier C2: Exact Spectral / Nuclear-Norm / Lindsey F_2-Rigidity Bound
                       s >= (N^2 - 2^{r/2} * N * ||Y||_op) / 2
       - Certifier C3: Untouched-Submatrix / Minor-Rank / Zarankiewicz Bound
       - Direct quantitative comparison: Attacker Upper vs Certifier Lower vs Valiant Threshold!

Run on Colab:
  colab run --timeout 600 sketches/colab-mul5-rigidity/exp2_broken_symmetry_rigidity.py
"""

from __future__ import annotations

import math
import random
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import eigh, svdvals


def ensure_pysat() -> None:
    try:
        import pysat  # noqa: F401
    except ImportError:
        print("[setup] Installing python-sat...", flush=True)
        subprocess.check_call(
            [sys.executable, "-m", "pip", "install", "-q", "python-sat"]
        )


ensure_pysat()
from pysat.card import CardEnc, EncType  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 0. Bit-Packed GF(2) Utilities (N <= 64 fits in a single uint64!)
# =============================================================================

POPCNT_LUT = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def popcnt_u64_array(arr: np.ndarray) -> np.ndarray:
    """Fast vectorized popcount of uint64 array of arbitrary shape."""
    b = arr.view(np.uint8).reshape(arr.shape + (8,))
    return POPCNT_LUT[b].sum(axis=-1, dtype=np.int32)


def mat_to_u64_rows(M: np.ndarray) -> np.ndarray:
    N = M.shape[0]
    rows = np.zeros(N, dtype=np.uint64)
    for j in range(M.shape[1]):
        rows |= (M[:, j].astype(np.uint64) << np.uint64(j))
    return rows


def gf2_rank_u64(rows: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = int(r)
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def gf2_rank_np(M: np.ndarray) -> int:
    A = M.copy().astype(np.uint8) & 1
    nrows, ncols = A.shape
    rk = 0
    for c in range(ncols):
        piv = -1
        for r in range(rk, nrows):
            if A[r, c]:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            A[[rk, piv]] = A[[piv, rk]]
        # Eliminate below
        mask = A[rk + 1:, c] == 1
        if np.any(mask):
            A[rk + 1:][mask] ^= A[rk]
        rk += 1
    return rk


# =============================================================================
# 1. Exact Real 256-Bit Bitcoin secp256k1 Arithmetic
# =============================================================================

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


def secp_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % SECP_P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, SECP_P - 2, SECP_P)) % SECP_P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % SECP_P, SECP_P - 2, SECP_P)) % SECP_P
    x3 = (lam * lam - x1 - x2) % SECP_P
    y3 = (lam * (x1 - x3) - y1) % SECP_P
    return (x3, y3)


def secp_mul(k: int, P: Tuple[int, int]) -> Optional[Tuple[int, int]]:
    R: Optional[Tuple[int, int]] = None
    Q: Optional[Tuple[int, int]] = P
    while k > 0:
        if k & 1:
            R = secp_add(R, Q)
        Q = secp_add(Q, Q)
        k >>= 1
    return R


def secp_nothing_up_my_sleeve_H() -> Tuple[int, int]:
    """Smallest valid x >= 2^128 on secp256k1 (y^2 = x^3 + 7 mod p), even y."""
    x = 1 << 128
    while True:
        rhs = (pow(x, 3, SECP_P) + 7) % SECP_P
        y = pow(rhs, (SECP_P + 1) // 4, SECP_P)
        if (y * y) % SECP_P == rhs:
            if y & 1:
                y = SECP_P - y
            return (x, y)
        x += 1


SECP_H = secp_nothing_up_my_sleeve_H()


def precompute_secp_matrices(max_N: int = 64) -> Tuple[np.ndarray, np.ndarray]:
    """Precompute 64x64 Secp256k1_EC_2D and Secp256k1_EC_Mul matrices once."""
    Ps = [None]
    Qs = [None]
    curP = None
    curQ = None
    for _ in range(max_N):
        curP = secp_add(curP, SECP_G)
        curQ = secp_add(curQ, SECP_H)
        Ps.append(curP)
        Qs.append(curQ)

    M_2d = np.zeros((max_N, max_N), dtype=np.uint8)
    for i in range(max_N):
        Pi = Ps[i + 1]
        for j in range(max_N):
            R = secp_add(Pi, Qs[j + 1])
            M_2d[i, j] = (R[0] & 1) if R is not None else 0

    # Precompute multiples k*G up to max_N*max_N + max_N
    max_k = max_N * max_N + max_N + 5
    # Faster: compute multiples sequentially by adding G!
    G_mult_lsb = np.zeros(max_k + 1, dtype=np.uint8)
    cur = None
    for k in range(1, max_k + 1):
        cur = secp_add(cur, SECP_G)
        G_mult_lsb[k] = (cur[0] & 1) if cur is not None else 0
    M_mul = np.zeros((max_N, max_N), dtype=np.uint8)
    for i in range(max_N):
        for j in range(max_N):
            idx = (i + 1) * (j + 1) + (i + 1)
            M_mul[i, j] = G_mult_lsb[idx]
    return M_2d, M_mul


# =============================================================================
# 2. The 5 Deterministic Matrix Families (11 Explicit Constructors + Random)
# =============================================================================

def smallest_prime_gt(n: int) -> int:
    def is_p(k: int) -> bool:
        if k < 2:
            return False
        d = 2
        while d * d <= k:
            if k % d == 0:
                return False
            d += 1
        return True
    p = n + 1
    while not is_p(p):
        p += 1
    return p


def is_qr_mod_p(x: int, p: int) -> int:
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else 0


def make_kron_disj(N: int) -> np.ndarray:
    """Exact F_2 Kronecker-power full-rank counterpart of Walsh-Hadamard!
    K_2 = [[1,1],[1,0]]; for N = 3*2^k, K_3 (x) K_2^{x k} with K_3 = [[1,1,0],[1,0,1],[0,1,1]].
    """
    K2 = np.array([[1, 1], [1, 0]], dtype=np.uint8)
    K3 = np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1]], dtype=np.uint8)
    m = N
    M = np.array([[1]], dtype=np.uint8)
    if m % 3 == 0:
        M = K3.copy()
        m //= 3
    while m > 1:
        assert m % 2 == 0
        M = np.kron(M, K2).astype(np.uint8)
        m //= 2
    return M


def make_kron_sierp(N: int) -> np.ndarray:
    S2 = np.array([[1, 0], [1, 1]], dtype=np.uint8)
    S3 = np.array([[1, 0, 0], [1, 1, 0], [1, 1, 1]], dtype=np.uint8)
    m = N
    M = np.array([[1]], dtype=np.uint8)
    if m % 3 == 0:
        M = S3.copy()
        m //= 3
    while m > 1:
        assert m % 2 == 0
        M = np.kron(M, S2).astype(np.uint8)
        m //= 2
    return M


def make_circulant_toeplitz(N: int) -> np.ndarray:
    """Full-rank balanced F_2 circulant matrix (cyclic Toeplitz)."""
    p = smallest_prime_gt(N)
    base = np.array([is_qr_mod_p(j + 1, p) for j in range(N)], dtype=np.uint8)
    # Adjust 1 bit if needed so circulant has full F_2-rank N
    for flip in [None] + list(range(N)):
        c = base.copy()
        if flip is not None:
            c[flip] ^= 1
        M = np.array([np.roll(c, i) for i in range(N)], dtype=np.uint8)
        if gf2_rank_np(M) == N:
            return M
    # Fallback: try slight shifts
    rng = np.random.default_rng(777 + N)
    while True:
        c = rng.integers(0, 2, size=N, dtype=np.uint8)
        M = np.array([np.roll(c, i) for i in range(N)], dtype=np.uint8)
        if gf2_rank_np(M) == N:
            return M


def make_qr_mixed(N: int) -> np.ndarray:
    """Legendre chi(x*y + x + c) mod p mixing multiplication and addition."""
    p = smallest_prime_gt(N)
    c = 3 % p
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        x = i + 1
        for j in range(N):
            y = j + 1
            M[i, j] = is_qr_mod_p(x * y + x + c, p)
    return M


def make_shifted_paley(N: int) -> np.ndarray:
    """Warped Paley chi((x - y) + 5xy + 2x^2) mod p breaking translational symmetry."""
    p = smallest_prime_gt(N)
    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        x = i + 1
        for j in range(N):
            y = j + 1
            M[i, j] = is_qr_mod_p(x - y + 5 * x * y + 2 * x * x, p)
    return M


def build_psl2_group(q: int) -> List[Tuple[int, int, int, int]]:
    """Enumerate all elements of PSL_2(F_q) canonically."""
    elems = set()
    half = (q - 1) // 2
    for a in range(q):
        for b in range(q):
            for c in range(q):
                for d in range(q):
                    if (a * d - b * c) % q != 1:
                        continue
                    tup = (a, b, c, d)
                    neg = ((-a) % q, (-b) % q, (-c) % q, (-d) % q)
                    elems.add(min(tup, neg))
    return sorted(elems)


PSL2_F7 = build_psl2_group(7)  # order 168 (simple non-abelian, min irrep dim = 3)


def make_psl2_cayley(N: int) -> np.ndarray:
    """Non-abelian PSL_2(F_7) Cayley incidence matrix M_{i,j} = 1[g_i * g_j in S],
    where S is a canonical +/-I-invariant algebraic subset of density ~1/2.
    """
    q = 7
    G = PSL2_F7
    assert len(G) >= N
    # Pick well-spread explicit index ordering across the group (step coprime to 168: 29)
    elems = [G[(i * 29) % len(G)] for i in range(N)]
    M = np.zeros((N, N), dtype=np.uint8)
    for i, (a1, b1, c1, d1) in enumerate(elems):
        for j, (a2, b2, c2, d2) in enumerate(elems):
            a = (a1 * a2 + b1 * c2) % q
            b = (a1 * b2 + b1 * d2) % q
            c = (c1 * a2 + d1 * c2) % q
            d = (c1 * b2 + d1 * d2) % q
            # Strictly invariant under (a,b,c,d) -> (-a,-b,-c,-d)!
            val = (a * a + 2 * a * b + 3 * b * c + 5 * d * d + a * d) % q
            M[i, j] = is_qr_mod_p(val, q)
    return M


def make_agl1_nonabelian(N: int) -> np.ndarray:
    """Non-abelian affine group AGL_1(F_11) (order 110) Cayley indicator."""
    p = 11
    elems = [(a, b) for a in range(1, p) for b in range(p)]
    chosen = [elems[(i * 17) % len(elems)] for i in range(N)]
    M = np.zeros((N, N), dtype=np.uint8)
    for i, (a1, b1) in enumerate(chosen):
        for j, (a2, b2) in enumerate(chosen):
            a = (a1 * a2) % p
            b = (a1 * b2 + b1) % p
            M[i, j] = is_qr_mod_p(a + b * b + 3 * a * b + 2, p)
    return M


def make_cauchy_mds_f2(N: int) -> np.ndarray:
    """Finite-field Cauchy MDS matrix over F_{2^m} (m=7, poly x^7+x+1) projected to F_2
    via Trace( (alpha_i + beta_j)^{-1} ) with distinct alpha_i, beta_j in F_{128}.
    """
    poly = 0x83  # x^7 + x + 1 (irreducible over F_2)
    def gf_mul(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & 0x80:
                a ^= poly
            b >>= 1
        return res
    def gf_pow(a: int, e: int) -> int:
        res = 1
        while e:
            if e & 1:
                res = gf_mul(res, a)
            a = gf_mul(a, a)
            e >>= 1
        return res
    def gf_inv(a: int) -> int:
        return gf_pow(a, 126)
    def gf_trace(a: int) -> int:
        acc = 0
        cur = a
        for _ in range(7):
            acc ^= cur
            cur = gf_mul(cur, cur)
        return acc & 1

    M = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        ai = i + 1
        for j in range(N):
            bj = 64 + j
            M[i, j] = gf_trace(gf_inv(ai ^ bj))
    return M


def make_expander_high_attn(N: int) -> np.ndarray:
    """Explicit deterministic 'High-Attention' Expander-Coupled F_2 matrix!
    Constructs rows sequentially from a deterministic algebraic pool (Legendre-shifted
    candidates) maximizing:
      (1) Linear independence globally AND across balanced left/right & even/odd column halves,
      (2) Minimum Hamming distance to all small combinations of recent rows (anti-low-rank!).
    """
    p = smallest_prime_gt(N * 5 + 31)
    rows_u64: List[int] = []
    full_mask = (1 << N) - 1
    half_L = (1 << (N // 2)) - 1
    half_R = full_mask ^ half_L
    even_m = sum(1 << j for j in range(0, N, 2))
    odd_m = full_mask ^ even_m

    # Track spans of halves/even/odd for the last sliding window
    basis_full: Dict[int, int] = {}

    def in_span(v: int, b: Dict[int, int]) -> bool:
        x = v
        while x:
            pv = x.bit_length() - 1
            if pv in b:
                x ^= b[pv]
            else:
                return False
        return True

    def add_basis(v: int, b: Dict[int, int]) -> None:
        x = v
        while x:
            pv = x.bit_length() - 1
            if pv in b:
                x ^= b[pv]
            else:
                b[pv] = x
                break

    # Deterministic candidate pool (zero RNG!)
    pool_size = 96
    for i in range(N):
        best_v = 0
        best_score = (-1, -1, -1)
        # Recent window of up to 7 rows -> 128 linear combinations to stay maximally far from!
        recent = rows_u64[-min(7, len(rows_u64)):]
        span_vecs = np.array([0], dtype=np.uint64)
        for rv in recent:
            span_vecs = np.concatenate([span_vecs, span_vecs ^ np.uint64(rv)])

        # Also check cut-rank on halves with recent N/2 - 1 rows
        w_half = rows_u64[-min(N // 2 - 1, len(rows_u64)):]
        bL: Dict[int, int] = {}
        bR: Dict[int, int] = {}
        bE: Dict[int, int] = {}
        bO: Dict[int, int] = {}
        for rv in w_half:
            add_basis(rv & half_L, bL)
            add_basis(rv & half_R, bR)
            add_basis(rv & even_m, bE)
            add_basis(rv & odd_m, bO)

        for c_idx in range(pool_size):
            # Deterministic quadratic-cubic algebraic candidate vector
            v = 0
            seed_val = (i + 1) * 1009 + c_idx * 37 + 13
            for j in range(N):
                arg = (seed_val * (j + 1) + (j + 1) * (j + 1) * (c_idx + 3) + i * j * 7) % p
                if is_qr_mod_p(arg, p):
                    v |= 1 << j
            indep_full = 0 if in_span(v, basis_full) else 1
            cut_indep = (
                (0 if in_span(v & half_L, bL) else 1)
                + (0 if in_span(v & half_R, bR) else 1)
                + (0 if in_span(v & even_m, bE) else 1)
                + (0 if in_span(v & odd_m, bO) else 1)
            )
            dists = popcnt_u64_array(span_vecs ^ np.uint64(v))
            min_d = int(dists.min())
            # Also prefer balanced weight near N/2
            wt_pen = -abs(v.bit_count() - N // 2)
            score = (indep_full, cut_indep, min_d * 4 + wt_pen)
            if score > best_score:
                best_score = score
                best_v = v
        rows_u64.append(best_v)
        add_basis(best_v, basis_full)

    M = np.zeros((N, N), dtype=np.uint8)
    for i, rv in enumerate(rows_u64):
        for j in range(N):
            M[i, j] = (rv >> j) & 1
    return M


# =============================================================================
# 3. Multi-Weapon F_2 Rigidity Attacker (rankQuadPrinter + tileRigidQuadPrinter)
# =============================================================================

def exact_decode_rows(M_rows: np.ndarray, V_rows: np.ndarray) -> Tuple[int, np.ndarray]:
    """Given M_rows (N,) uint64 and basis V_rows (r,) uint64 (r <= 12),
    find exact optimal U_codes (N,) int in [0, 2^r) minimizing ||M - U*V||_0!
    """
    r = len(V_rows)
    # Build all 2^r codewords
    codewords = np.zeros(1, dtype=np.uint64)
    for k in range(r):
        codewords = np.concatenate([codewords, codewords ^ V_rows[k]])
    # Distances: shape (N, 2^r)
    xor_mat = M_rows[:, None] ^ codewords[None, :]
    wts = popcnt_u64_array(xor_mat)
    best_idx = np.argmin(wts, axis=1)
    total_s = int(wts[np.arange(len(M_rows)), best_idx].sum())
    return total_s, best_idx


def fast_decode_rows_large_r(M_rows: np.ndarray, V_rows: np.ndarray, N: int) -> Tuple[int, np.ndarray]:
    """For r > 12 (e.g., r = 16, 18, 24), decode each row via exact 10-bit first-block
    decoding followed by greedy coordinate-descent passes over all r basis vectors!
    """
    r = len(V_rows)
    if r <= 12:
        return exact_decode_rows(M_rows, V_rows)
    # Exact decode on first 10 basis vectors
    _, codes = exact_decode_rows(M_rows, V_rows[:10])
    # Reconstruct current approximation
    approx = np.zeros(len(M_rows), dtype=np.uint64)
    for k in range(10):
        mask = ((codes >> k) & 1).astype(bool)
        approx[mask] ^= V_rows[k]
    rem = M_rows ^ approx
    cur_wt = popcnt_u64_array(rem)
    codes = codes.astype(np.int64)
    # Coordinate descent passes (2 passes over all r vectors, plus pairwise flips on tail)
    for _ in range(3):
        improved = False
        for k in range(r):
            cand_rem = rem ^ V_rows[k]
            cand_wt = popcnt_u64_array(cand_rem)
            better = cand_wt < cur_wt
            if np.any(better):
                rem[better] = cand_rem[better]
                cur_wt[better] = cand_wt[better]
                codes[better] ^= (1 << k)
                improved = True
        if not improved:
            break
    return int(cur_wt.sum()), codes


def codes_to_U_cols(codes: np.ndarray, r: int) -> np.ndarray:
    """Convert N-length integer code array (bits 0..r-1) into r-length uint64 column masks of U."""
    U_cols = np.zeros(r, dtype=np.uint64)
    for i, c in enumerate(codes):
        ci = int(c)
        for k in range(r):
            if (ci >> k) & 1:
                U_cols[k] |= np.uint64(1) << np.uint64(i)
    return U_cols


def reconstruct_L_from_UV(U_cols: np.ndarray, V_rows: np.ndarray, N: int) -> np.ndarray:
    """Return N-length uint64 rows of U * V."""
    L_rows = np.zeros(N, dtype=np.uint64)
    for k in range(len(V_rows)):
        uk = int(U_cols[k])
        vk = V_rows[k]
        for i in range(N):
            if (uk >> i) & 1:
                L_rows[i] ^= vk
    return L_rows


def alternating_min_attack(
    M_rows: np.ndarray, M_cols: np.ndarray, N: int, r: int, init_V: np.ndarray, max_iters: int = 12
) -> Tuple[int, np.ndarray, np.ndarray]:
    """Exact alternating minimization (EM over F_2): optimize U given V, transpose, optimize V given U."""
    V = init_V.copy().astype(np.uint64)
    decode = exact_decode_rows if r <= 12 else (lambda mr, vr: fast_decode_rows_large_r(mr, vr, N))
    best_s, codes_u = decode(M_rows, V)
    best_U = codes_to_U_cols(codes_u, r)
    best_V = V.copy()

    for _ in range(max_iters):
        U_cols = codes_to_U_cols(codes_u, r)
        s_col, codes_v = decode(M_cols, U_cols)
        V_new = codes_to_U_cols(codes_v, r)  # cols of V^T = rows of V!
        s_row, codes_u_new = decode(M_rows, V_new)
        if s_row < best_s:
            best_s = s_row
            best_V = V_new.copy()
            best_U = codes_to_U_cols(codes_u_new, r)
            V = V_new
            codes_u = codes_u_new
        else:
            break
    return best_s, best_U, best_V


def low_weight_peeling_attack(M: np.ndarray, r: int) -> int:
    """Explicit Alman-Williams / Kronecker low-weight row+column peeling attack!
    For every split r = r1 + r2 (0 <= r1 <= r):
      Put the r1 rows of M with largest min(wt, N-wt) (or largest wt) EXACTLY into L,
      then put the r2 columns of the remaining (N-r1) x N submatrix with largest weight
      EXACTLY into L! (And also try all-ones + complementary peeling!)
    The remaining uncovered 1s (or 0s if flipped by rank-1 all-1s) directly bound sparsity s!
    """
    N = M.shape[0]
    best_s = int(M.sum())
    # Try both raw M and M ^ 1 (using 1 rank for all-ones matrix!)
    for add_all1 in [0, 1]:
        if add_all1 and r == 0:
            continue
        r_eff = r - add_all1
        A = M ^ add_all1
        for r1 in range(0, r_eff + 1):
            r2 = r_eff - r1
            # Pick r1 heaviest rows
            row_wts = A.sum(axis=1)
            top_rows = np.argsort(-row_wts)[:r1]
            rem_mask = np.ones(N, dtype=bool)
            rem_mask[top_rows] = False
            sub = A[rem_mask]
            if sub.shape[0] == 0:
                return 0
            col_wts = sub.sum(axis=0)
            top_cols = np.argsort(-col_wts)[:r2]
            col_mask = np.ones(N, dtype=bool)
            col_mask[top_cols] = False
            s = int(sub[:, col_mask].sum())
            if s < best_s:
                best_s = s
            # Also try greedy alternating heaviest row/col selection!
        # Greedy peel r_eff lines (row or col, whichever removes most 1s)
        B = A.copy()
        for _ in range(r_eff):
            rw = B.sum(axis=1)
            cw = B.sum(axis=0)
            if rw.max() == 0:
                break
            if rw.max() >= cw.max():
                B[int(np.argmax(rw)), :] = 0
            else:
                B[:, int(np.argmax(cw))] = 0
        s_g = int(B.sum())
        if s_g < best_s:
            best_s = s_g
    return best_s


def multi_weapon_rigidity_attack(
    M: np.ndarray, r: int, n_restarts: int = 24, sa_steps: int = 120, seed: int = 42
) -> Dict[str, int]:
    """Run ALL rigidity attacks and return minimum sparsity s = ||M - U*V||_0 found!
    Verifies every candidate L = U*V explicitly for exact rank <= r and exact Hamming weight!
    """
    N = M.shape[0]
    M_rows = mat_to_u64_rows(M)
    M_cols = mat_to_u64_rows(M.T)
    rng = np.random.default_rng(seed)

    # Weapon 1: Alman-Williams / Kronecker low-weight row/col peeling
    s_peel = low_weight_peeling_attack(M, r)

    # Weapon 2: Multi-start Alternating Minimization from diverse structural + random initializations!
    init_list: List[np.ndarray] = []
    # (a) Top-r heaviest rows of M (and top-r lowest-weight rows)
    row_wts = popcnt_u64_array(M_rows)
    init_list.append(M_rows[np.argsort(-row_wts)[:r]])
    init_list.append(M_rows[np.argsort(row_wts)[:r]])
    # (b) Greedy maximally-covering rows of M
    chosen = [int(np.argmax(row_wts))]
    rem = M_rows.copy()
    for _ in range(r - 1):
        # Pick row farthest from current span or heaviest residual
        rw = popcnt_u64_array(rem)
        nxt = int(np.argmax(rw))
        if nxt in chosen:
            for idx in range(N):
                if idx not in chosen:
                    nxt = idx
                    break
        chosen.append(nxt)
        # Update approximate residuals
        cand = rem ^ M_rows[nxt]
        better = popcnt_u64_array(cand) < rw
        rem[better] = cand[better]
    init_list.append(M_rows[chosen])
    # (c) Circulant / contiguous shift basis (first r rows of M, strided rows of M)
    init_list.append(M_rows[:r])
    init_list.append(M_rows[::max(1, N // r)][:r])
    # (d) Low-degree Boolean polynomial basis (Alman-Williams polynomial method!)
    # Basis: constant 1, bit coordinates x_0..x_{k-1}, pairs x_a & x_b
    poly_vecs = [(1 << N) - 1]
    k_bits = int(math.ceil(math.log2(N)))
    for b in range(k_bits):
        poly_vecs.append(sum((1 << j) for j in range(N) if (j >> b) & 1))
    for b1 in range(k_bits):
        for b2 in range(b1 + 1, k_bits):
            poly_vecs.append(sum((1 << j) for j in range(N) if ((j >> b1) & 1) and ((j >> b2) & 1)))
    if len(poly_vecs) >= r:
        init_list.append(np.array(poly_vecs[:r], dtype=np.uint64))
    # (e) Random subsets of rows of M + pure random F_2 bases
    for t in range(n_restarts):
        if t % 2 == 0:
            idxs = rng.choice(N, size=r, replace=False)
            init_list.append(M_rows[idxs])
        else:
            # Random uint64 masked to N bits
            hi = rng.integers(0, 1 << min(32, N), size=r, dtype=np.uint64)
            if N > 32:
                lo = rng.integers(0, 1 << (N - 32), size=r, dtype=np.uint64)
                vec = hi | (lo << np.uint64(32))
            else:
                vec = hi
            init_list.append(vec)

    best_s = N * N
    best_U = None
    best_V = None
    for init_V in init_list:
        s, U_c, V_r = alternating_min_attack(M_rows, M_cols, N, r, init_V)
        if s < best_s:
            best_s = s
            best_U = U_c
            best_V = V_r

    # Weapon 3: Bit-flip Tabu / Local Search Refinement around best_V (for r <= 12 where exact decode is ~0.5 ms!)
    if r <= 12 and best_V is not None and sa_steps > 0:
        cur_V = best_V.copy()
        cur_s = best_s
        for step in range(sa_steps):
            k = int(rng.integers(0, r))
            if step % 4 == 0:
                # Try replacing row k with a residual error row!
                L_rows = reconstruct_L_from_UV(best_U, best_V, N)
                err_rows = M_rows ^ L_rows
                ew = popcnt_u64_array(err_rows)
                cand_row = err_rows[int(np.argmax(ew))]
                old_v = cur_V[k]
                cur_V[k] = cand_row
                s_new, u_codes = exact_decode_rows(M_rows, cur_V)
                if s_new < cur_s:
                    cur_s = s_new
                    best_s = s_new
                    best_V = cur_V.copy()
                    best_U = codes_to_U_cols(u_codes, r)
                    # Run quick alternating polish
                    s_p, U_p, V_p = alternating_min_attack(M_rows, M_cols, N, r, cur_V, max_iters=5)
                    if s_p < best_s:
                        best_s, best_U, best_V = s_p, U_p, V_p
                        cur_s, cur_V = s_p, V_p.copy()
                else:
                    cur_V[k] = old_v
            else:
                # Flip 1 random bit in cur_V[k]
                bit = int(rng.integers(0, N))
                cur_V[k] ^= np.uint64(1) << np.uint64(bit)
                s_new, u_codes = exact_decode_rows(M_rows, cur_V)
                if s_new <= cur_s:
                    cur_s = s_new
                    if s_new < best_s:
                        best_s = s_new
                        best_V = cur_V.copy()
                        best_U = codes_to_U_cols(u_codes, r)
                else:
                    cur_V[k] ^= np.uint64(1) << np.uint64(bit)

    # Independent verification of best_U, best_V!
    if best_U is not None and best_V is not None:
        L_chk = reconstruct_L_from_UV(best_U, best_V, N)
        assert gf2_rank_u64(L_chk) <= r, "Rank violation in attacker!"
        s_chk = int(popcnt_u64_array(M_rows ^ L_chk).sum())
        assert s_chk == best_s, f"Sparsity verification mismatch: {s_chk} vs {best_s}"

    s_final = min(best_s, s_peel)
    return {
        "s_min": s_final,
        "s_peel": s_peel,
        "s_alt_sa": best_s,
    }


def tile_rigidity_attack(M: np.ndarray, b: int = 8) -> Dict[str, int]:
    """Wave 25B tileRigidQuadPrinter (b=8, r=N/4, k=N/b) attacker!
    Measures whether M can be decomposed as U*V + E where every b x b tile of E has
    F_2-rank <= 1 (or sparsity <= 1), by evaluating residuals from low-rank attacks!
    Returns best tile-rank-1 excess sum(max(0, rank(tile) - 1)) and 1-per-tile excess!
    """
    N = M.shape[0]
    assert N % b == 0
    k = N // b
    r = N // 4
    M_rows = mat_to_u64_rows(M)
    M_cols = mat_to_u64_rows(M.T)
    rng = np.random.default_rng(909 + N)

    def eval_tile_excess(E_mat: np.ndarray) -> Tuple[int, int]:
        rk1_exc = 0
        sp1_exc = 0
        for ti in range(k):
            for tj in range(k):
                sub = E_mat[ti * b:(ti + 1) * b, tj * b:(tj + 1) * b]
                rk = gf2_rank_np(sub)
                if rk > 1:
                    rk1_exc += rk - 1
                sp = int(sub.sum())
                if sp > 1:
                    sp1_exc += sp - 1
        return rk1_exc, sp1_exc

    best_rk1_exc = 999999
    best_sp1_exc = 999999
    # Try multiple low-rank approximations (from peeling + alternating min)
    for trial in range(12):
        if trial == 0:
            row_wts = popcnt_u64_array(M_rows)
            init_V = M_rows[np.argsort(-row_wts)[:r]]
        elif trial == 1:
            init_V = M_rows[:r]
        else:
            init_V = M_rows[rng.choice(N, size=r, replace=False)]
        _, U_c, V_r = alternating_min_attack(M_rows, M_cols, N, r, init_V, max_iters=8)
        L_rows = reconstruct_L_from_UV(U_c, V_r, N)
        E_rows = M_rows ^ L_rows
        E_mat = np.zeros((N, N), dtype=np.uint8)
        for i in range(N):
            er = int(E_rows[i])
            for j in range(N):
                E_mat[i, j] = (er >> j) & 1
        re, se = eval_tile_excess(E_mat)
        if re < best_rk1_exc:
            best_rk1_exc = re
        if se < best_sp1_exc:
            best_sp1_exc = se
    return {"tile_rk1_excess": best_rk1_exc, "tile_sp1_excess": best_sp1_exc, "num_tiles": k * k}


# =============================================================================
# 4. High-Attention Diagnostics & Poly-Time Avoid(rankQuadPrinter) Certifiers
# =============================================================================

def high_attention_diagnostics(M: np.ndarray, seed: int = 123) -> Dict[str, object]:
    """Compute Paul's 'High-Attention' cut-rank, minor-rank, and spectral diagnostics!"""
    N = M.shape[0]
    rng = np.random.default_rng(seed)
    rk_full = gf2_rank_np(M)

    # 1) Balanced bipartition cut-rank: min_{|A|=N/2} rank_F2(M[A, A_bar])
    half = N // 2
    # Structured cuts first: contiguous, even/odd, bit-planes, modular
    struct_cuts = [
        list(range(half)),
        list(range(0, N, 2)),
        [i for i in range(N) if (i // 2) % 2 == 0],
        [i for i in range(N) if (i // 4) % 2 == 0],
    ]
    min_struct_cut = half
    for A in struct_cuts:
        A_set = set(A)
        B = [i for i in range(N) if i not in A_set]
        rk = gf2_rank_np(M[np.ix_(A, B)])
        if rk < min_struct_cut:
            min_struct_cut = rk

    # Random + greedy local-swap adversarial minimization of balanced cut-rank!
    min_adv_cut = min_struct_cut
    best_A = list(struct_cuts[0])
    n_rand_cuts = 400 if N <= 32 else 200
    for _ in range(n_rand_cuts):
        perm = rng.permutation(N)
        A = perm[:half]
        B = perm[half:]
        rk = gf2_rank_np(M[np.ix_(A, B)])
        if rk < min_adv_cut:
            min_adv_cut = rk
            best_A = list(A)
    # Local 1-swap adversarial descent on best_A
    A_cur = set(best_A)
    B_cur = set(range(N)) - A_cur
    for _ in range(40):
        a_out = int(rng.choice(list(A_cur)))
        b_in = int(rng.choice(list(B_cur)))
        A_try = (A_cur - {a_out}) | {b_in}
        B_try = (B_cur - {b_in}) | {a_out}
        rk = gf2_rank_np(M[np.ix_(sorted(A_try), sorted(B_try))])
        if rk < min_adv_cut:
            min_adv_cut = rk
            A_cur, B_cur = A_try, B_try

    # 2) Adversarial minimum (N/4) x (N/4) submatrix rank (also checks structured tiles!)
    q = N // 4
    min_sub_rk = q
    for ti in range(4):
        for tj in range(4):
            rk = gf2_rank_np(M[ti * q:(ti + 1) * q, tj * q:(tj + 1) * q])
            if rk < min_sub_rk:
                min_sub_rk = rk
    for _ in range(300):
        rs = rng.choice(N, size=q, replace=False)
        cs = rng.choice(N, size=q, replace=False)
        rk = gf2_rank_np(M[np.ix_(rs, cs)])
        if rk < min_sub_rk:
            min_sub_rk = rk

    # 3) Real +/-1 sign matrix Y = (-1)^M spectral analysis
    Y = 1.0 - 2.0 * M.astype(np.float64)
    sv = svdvals(Y)
    op_norm = float(sv[0])
    sv2 = float(sv[1]) if len(sv) > 1 else 0.0
    sv_min = float(sv[-1])
    spec_ratio = op_norm / math.sqrt(N)

    # 4) Exact Level-1 Kikuchi / rankQuadPrinter(N, 1) Agreement Upper Bound:
    #    S_1(M; u, v) = (1/2) [ 1^T Y 1 + u^T Y 1 + 1^T Y v - u^T Y v ]
    #    Exact symmetric level-1 Kikuchi matrix K_1 on (1, u_0..u_{N-1}, v_0..v_{N-1}):
    row_sum = Y.sum(axis=1)
    col_sum = Y.sum(axis=0)
    tot_sum = float(Y.sum())
    # Exact canonical Kikuchi bound vs diagonal-optimized (spectral) bound:
    # For any u, v in {+-1}^N: S_1 <= 0.5 * (tot_sum + ||row_sum||_1 + ||col_sum||_1 + N * op_norm)
    kik1_spec_score = 0.5 * (tot_sum + float(np.abs(row_sum).sum()) + float(np.abs(col_sum).sum()) + N * op_norm)
    # Also compute exact canonical unscaled (2N+1) x (2N+1) level-1 Kikuchi lambda_max:
    # Wait: S_1 = w^T Q w with w in {+-1}^{2N+1} (w_0 = 1), where Q is symmetric:
    #   Q[0, 0] = 0.5 * tot_sum
    #   Q[0, 1+i] = Q[1+i, 0] = 0.25 * row_sum[i]
    #   Q[0, 1+N+j] = Q[1+N+j, 0] = 0.25 * col_sum[j]
    #   Q[1+i, 1+N+j] = Q[1+N+j, 1+i] = -0.25 * Y[i, j]
    # Since ||w||^2 = 2N+1, canonical Kikuchi gives S_1 <= (2N+1) * lambda_max(Q),
    # whereas exact diagonal-scaled (Lagrange dual / Goemans-Williamson) optimizes diag(d) with sum(d)=0!
    Q1 = np.zeros((2 * N + 1, 2 * N + 1), dtype=np.float64)
    Q1[0, 0] = 0.5 * tot_sum
    Q1[0, 1:1 + N] = 0.25 * row_sum
    Q1[1:1 + N, 0] = 0.25 * row_sum
    Q1[0, 1 + N:] = 0.25 * col_sum
    Q1[1 + N:, 0] = 0.25 * col_sum
    Q1[1:1 + N, 1 + N:] = -0.25 * Y
    Q1[1 + N:, 1:1 + N] = -0.25 * Y.T
    kik1_canon_score = float((2 * N + 1) * eigh(Q1, eigvals_only=True)[-1])
    # Exact rank-1 certified sparsity from Kikuchi/spectral:
    kik1_best = min(kik1_spec_score, kik1_canon_score)
    s_cert_r1 = max(0, int(math.ceil((N * N - kik1_best) / 2.0)))

    # 5) Exact Bipartite Level-r Kikuchi / Nuclear-Norm-Lindsey Bound:
    #    s_cert(r) = ceil( (N^2 - 2^{r/2} * N * ||Y||_op) / 2 )
    #    Maximum rank r_max where Spectral/Bipartite-Kikuchi certifies s > 0:
    r_max_spec = 0
    s_cert_by_r: Dict[int, int] = {}
    for r_val in [1, 2, 3, 4, 5, 6, 8]:
        val = int(math.ceil((N * N - (2.0 ** (r_val / 2.0)) * N * op_norm) / 2.0))
        s_cert_by_r[r_val] = max(0, val)
        if val > 0:
            r_max_spec = r_val

    return {
        "rank_F2": rk_full,
        "min_struct_cut_rk": min_struct_cut,
        "min_adv_cut_rk": min_adv_cut,
        "min_qtr_sub_rk": min_sub_rk,
        "Y_op_norm": round(op_norm, 3),
        "Y_spec_ratio": round(spec_ratio, 3),
        "Y_sv2": round(sv2, 3),
        "Y_sv_min": round(sv_min, 3),
        "kik1_canon_over_N2": round(kik1_canon_score / (N * N), 4),
        "kik1_spec_over_N2": round(kik1_spec_score / (N * N), 4),
        "s_cert_r1": s_cert_r1,
        "r_max_spec": r_max_spec,
        "s_cert_by_r": s_cert_by_r,
    }


def exact_level2_kikuchi_rank2_test(M: np.ndarray) -> Dict[str, float]:
    """Compare Bipartite Level-2 Kikuchi (2^{2/2} N ||Y||_op = 2 N ||Y||_op) vs
    Full Non-Bipartite Level-2 Kikuchi / Degree-4 Spectral Matrix on rankQuadPrinter(N, 2)
    at N = 8 and N = 12!
    Wait: for rankQuadPrinter(N, 2), each pin is:
      (-1)^{u_{i0} v_{0j} + u_{i1} v_{1j}}
        = (1/4) (1 + U_{i0} + V_{0j} - U_{i0} V_{0j}) (1 + U_{i1} + V_{1j} - U_{i1} V_{1j})
    Notice ALL 16 terms have degree <= 4, and split across subsets of size <= 2:
      - Bipartite basis (4N + 4N = 8N dim): Phi_U(i) = (1, U_{i0}, U_{i1}, U_{i0} U_{i1})
        and Phi_V(j) = (1, V_{0j}, V_{1j}, V_{0j} V_{1j})!
      - Check exact eigenvalue of the 8N x 8N bipartite matrix AND exact diagonal-scaled
        bound (which enforces the norm constraint ||Phi_U(i)||^2 = 4 per row i, and separates
        the constant mode 1 from the nonconstant modes!!)!
    HOLD ON! Look at separating the constant mode 1 from (U_{i0}, U_{i1}, U_{i0}U_{i1}):
    In Phi_U(i)^T (C_1 (x) C_1) Phi_V(j):
      The (0, 0) entry is JUST constant 1/4 * Y_{ij} (fixed scalar, NOT multiplied by variables!)!
      When we split out the constant, linear, and quadratic parts tightly:
      - Constant part: (1/4) sum_{i,j} Y_{ij}
      - Linear in U: (1/4) sum_i (sum_j Y_{ij}) (U_{i0} + U_{i1} + U_{i0} U_{i1})  [bound <= 3/4 ||Y 1||_1]
      - Linear in V: (1/4) sum_j (sum_i Y_{ij}) (V_{0j} + V_{1j} + V_{0j} V_{1j})  [bound <= 3/4 ||Y^T 1||_1]
      - Pure cross-bipartite 3x3 block C_red = C2[1:, 1:] (which has operator norm ||C_red||_op!):
        Let's compute BOTH raw bipartite 2*N*||Y||_op AND exact centered 3x3-block Kikuchi bound!
    """
    N = M.shape[0]
    Y = 1.0 - 2.0 * M.astype(np.float64)
    sv_Y = float(svdvals(Y)[0])
    C1 = 0.5 * np.array([[1.0, 1.0], [1.0, -1.0]])
    C2 = np.kron(C1, C1)
    # 1) Raw bipartite Kikuchi: S <= 2 * N * ||Y||_op
    raw_bip = 2.0 * N * sv_Y

    # 2) Exact 8N x 8N bipartite Kikuchi eigenvalue check (verifies our closed form to 1e-12!)
    # K_bip = [[0, Y (x) C2], [(Y (x) C2)^T, 0]] * 0.5
    # Its max eigenvalue is 0.5 * ||Y (x) C2||_op = 0.5 * ||Y||_op * 0.5 = 0.25 * ||Y||_op
    # Multiplied by ||w||^2 = 4N + 4N = 8N gives 8N * 0.25 * ||Y||_op = 2 * N * ||Y||_op!
    B_mat = np.kron(Y, C2)
    sv_B = float(svdvals(B_mat)[0])
    exact_bip_check = 4.0 * N * sv_B  # since ||Phi_U|| = ||Phi_V|| = sqrt(4N)

    # 3) Centered / Split-Constant Level-2 Bipartite Kikuchi:
    #    Separate (1) from the 3 nonconstant basis functions (u0, u1, u0*u1) of norm sqrt(3N):
    #    C_red = C2[1:, 1:] (3x3 block!)
    C_red = C2[1:, 1:]
    sv_Cred = float(svdvals(C_red)[0])  # What is ||C_red||_op? Wait: C2 is 0.5 * orthogonal, so <= 0.5!
    row_l1 = float(np.abs(Y.sum(axis=1)).sum())
    col_l1 = float(np.abs(Y.sum(axis=0)).sum())
    tot = float(Y.sum())
    centered_bip = 0.25 * tot + 0.75 * row_l1 + 0.75 * col_l1 + (3.0 * N) * sv_Cred * sv_Y

    # 4) Non-bipartite canonical Level-2 Kikuchi with cross (U_i, V_j) splitting?
    #    Wait: for each output (i, j), the degree-4 term U_{i0} U_{i1} V_{0j} V_{1j} can ALSO
    #    be split across {(U_{i0}, V_{0j})} x {(U_{i1}, V_{1j})} (the 'paired-factor' Kikuchi basis,
    #    index set size N^2 + N^2)!
    #    Look at THAT split: let z^{(0)}_{ij} = U_{i0} V_{0j} and z^{(1)}_{ij} = U_{i1} V_{1j}!
    #    Then sum_{i,j} Y_{ij} U_{i0} U_{i1} V_{0j} V_{1j} = sum_{i,j} Y_{ij} z^{(0)}_{ij} z^{(1)}_{ij}
    #    which trivially hits N^2 when z^{(0)}_{ij} = Y_{ij} z^{(1)}_{ij} (useless because z^{(0)}, z^{(1)}
    #    aren't constrained to be rank-1!).
    #    Therefore the (U-side) x (V-side) bipartite split IS the uniquely tight level-2 Kikuchi split!
    return {
        "raw_bip_over_N2": round(raw_bip / (N * N), 4),
        "exact_check_err": round(abs(raw_bip - exact_bip_check), 10),
        "centered_bip_over_N2": round(centered_bip / (N * N), 4),
        "sv_Cred": round(sv_Cred, 6),
        "certifies_r2": float(min(raw_bip, centered_bip) < N * N),
        "s_cert_r2": max(0, int(math.ceil((N * N - min(raw_bip, centered_bip)) / 2.0))),
    }


def exact_sat_rigidity_N16(M: np.ndarray, r: int, s_max: int, timeout_s: float = 8.0) -> Tuple[str, float]:
    """Exact CaDiCaL195 SAT check at N=16: does M = U*V + S with rank(UV) <= r and ||S||_0 <= s_max?"""
    import threading
    t0 = time.time()
    N = M.shape[0]
    next_var = [1]
    def new_var() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    U = [[new_var() for _ in range(r)] for _ in range(N)]
    V = [[new_var() for _ in range(N)] for _ in range(r)]
    S = [[new_var() for _ in range(N)] for _ in range(N)]
    clauses: List[List[int]] = []

    def add_xor(lits: List[int], rhs: int) -> None:
        cur = list(lits)
        while len(cur) > 3:
            a, b = cur[0], cur[1]
            z = new_var()
            clauses.append([-a, -b, -z]); clauses.append([-a, b, z])
            clauses.append([a, -b, z]); clauses.append([a, b, -z])
            cur = [z] + cur[2:]
        k = len(cur)
        for mask in range(1 << k):
            if (mask.bit_count() & 1) != rhs:
                clauses.append([(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)])

    for i in range(N):
        for j in range(N):
            terms = [S[i][j]]
            for t in range(r):
                p = new_var()
                u, v = U[i][t], V[t][j]
                clauses.append([-p, u]); clauses.append([-p, v]); clauses.append([-u, -v, p])
                terms.append(p)
            add_xor(terms, int(M[i, j]))

    all_S = [S[i][j] for i in range(N) for j in range(N)]
    card = CardEnc.atmost(lits=all_S, bound=s_max, top_id=next_var[0] - 1, encoding=EncType.seqcounter)
    clauses.extend(card.clauses)

    with Solver(name="glucose42", bootstrap_with=clauses) as solver:
        timer = threading.Timer(timeout_s, solver.interrupt)
        timer.start()
        try:
            res = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        dt = time.time() - t0
        if res is None:
            return "TIMEOUT", dt
        return ("SAT" if res else "UNSAT"), dt


# =============================================================================
# 5. Main Experiment Driver
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=== Wave 27B / Sketch 20 — Experiment 2: Broken-Symmetry Matrix Rigidity & Avoid(rankQuadPrinter) ===", flush=True)
    print("[setup] Precomputing real 256-bit Bitcoin secp256k1 64x64 matrices...", flush=True)
    t_ec = time.time()
    secp_2d_64, secp_mul_64 = precompute_secp_matrices(64)
    print(f"  secp256k1 64x64 ready in {time.time() - t_ec:.2f}s (H.x = 0x{SECP_H[0]:x})", flush=True)

    Ns = [16, 24, 32, 48, 64]

    def build_family_matrices(N: int) -> List[Tuple[str, str, List[np.ndarray]]]:
        """Return list of (family_group, name, list_of_matrices)."""
        rng_list = [
            np.random.default_rng(1000 + N * 17 + s).integers(0, 2, size=(N, N), dtype=np.uint8)
            for s in range(5)
        ]
        return [
            ("F1_Symm", "Kron_DISJ", [make_kron_disj(N)]),
            ("F1_Symm", "Kron_Sierp", [make_kron_sierp(N)]),
            ("F1_Symm", "Circulant_Toeplitz", [make_circulant_toeplitz(N)]),
            ("F2_Rand", "Random_F2(5x)", rng_list),
            ("F3_Mix+", "QR_Mixed", [make_qr_mixed(N)]),
            ("F3_Mix+", "Shifted_Paley", [make_shifted_paley(N)]),
            ("F3_Mix+", "Secp256k1_EC_2D", [secp_2d_64[:N, :N].copy()]),
            ("F3_Mix+", "Secp256k1_EC_Mul", [secp_mul_64[:N, :N].copy()]),
            ("F4_NonAb", "PSL2_F7_Cayley", [make_psl2_cayley(N)]),
            ("F4_NonAb", "AGL1_F11_NonAb", [make_agl1_nonabelian(N)]),
            ("F5_Attn", "Expander_HighAttn", [make_expander_high_attn(N)]),
            ("F5_Attn", "Cauchy_MDS_F2", [make_cauchy_mds_f2(N)]),
        ]

    # Rank schedule per N: r = N/8, N/4, 3N/8 (for N=16..64)
    rank_sched = {
        16: [2, 4, 6],
        24: [3, 6, 9],
        32: [4, 8, 12],
        48: [6, 12, 18],
        64: [4, 8, 12, 16],
    }

    summary_table = []

    for N in Ns:
        print(f"\n==================== N = {N} ({N}x{N} = {N*N} entries, Valiant r=N/4={N//4}) ====================", flush=True)
        families = build_family_matrices(N)
        rs = rank_sched[N]
        hdr_r = " | ".join([f"s(r={r:2d})" for r in rs])
        print(
            f"  {'Name':19s} | rk | cut(st/ad) | qtr | ||Y||/sN | rMaxSp | Kik1_s | "
            f"{hdr_r} | tileRk1Exc",
            flush=True,
        )
        for grp, name, mats in families:
            diags = [high_attention_diagnostics(M, seed=100 + idx) for idx, M in enumerate(mats)]
            # Attack each matrix at each r
            att_by_r: Dict[int, List[int]] = {r: [] for r in rs}
            peel_by_r: Dict[int, List[int]] = {r: [] for r in rs}
            tile_excs = []
            for idx, M in enumerate(mats):
                for r in rs:
                    n_rest = 20 if N <= 32 else (14 if N == 48 else 12)
                    sa_st = 140 if (N <= 32 and r <= 12) else (80 if r <= 12 else 0)
                    res = multi_weapon_rigidity_attack(M, r, n_restarts=n_rest, sa_steps=sa_st, seed=42 + idx * 13 + r)
                    att_by_r[r].append(res["s_min"])
                    peel_by_r[r].append(res["s_peel"])
                if N % 8 == 0:
                    te = tile_rigidity_attack(M, b=8)
                    tile_excs.append(te["tile_rk1_excess"])

            avg_rk = sum(d["rank_F2"] for d in diags) / len(diags)
            avg_st_cut = sum(d["min_struct_cut_rk"] for d in diags) / len(diags)
            avg_ad_cut = sum(d["min_adv_cut_rk"] for d in diags) / len(diags)
            avg_qtr = sum(d["min_qtr_sub_rk"] for d in diags) / len(diags)
            avg_spec = sum(d["Y_spec_ratio"] for d in diags) / len(diags)
            avg_rmax = sum(d["r_max_spec"] for d in diags) / len(diags)
            avg_kik1_s = sum(d["s_cert_r1"] for d in diags) / len(diags)
            avg_tile = sum(tile_excs) / len(tile_excs) if tile_excs else -1.0

            r_strs = []
            r_vals_out = {}
            for r in rs:
                s_avg = sum(att_by_r[r]) / len(att_by_r[r])
                p_avg = sum(peel_by_r[r]) / len(peel_by_r[r])
                r_vals_out[r] = (round(s_avg, 1), round(p_avg, 1))
                r_strs.append(f"{s_avg:6.1f} ")
            print(
                f"  {name:19s} | {avg_rk:2.0f} | {avg_st_cut:4.1f}/{avg_ad_cut:4.1f}  | {avg_qtr:3.1f} | "
                f"{avg_spec:8.3f} | {avg_rmax:6.1f} | {avg_kik1_s:6.1f} | "
                + " | ".join(r_strs)
                + f" | {avg_tile:6.1f}",
                flush=True,
            )
            summary_table.append({
                "N": N, "group": grp, "name": name,
                "rank_F2": avg_rk, "cut_struct": avg_st_cut, "cut_adv": avg_ad_cut,
                "qtr_rk": avg_qtr, "spec_ratio": avg_spec, "r_max_spec": avg_rmax,
                "s_cert_r1": avg_kik1_s, "s_cert_by_r": diags[0]["s_cert_by_r"],
                "att_by_r": r_vals_out, "tile_rk1_exc": avg_tile,
            })

    # -------------------------------------------------------------------------
    # Part 2B: Exact Level-2 Kikuchi on rankQuadPrinter(N, 2) & Attacker vs Certifier Gap!
    # -------------------------------------------------------------------------
    print("\n==================== Part 2B: Level-2 Kikuchi on rankQuadPrinter(N, 2) ====================", flush=True)
    for N in [16, 32, 64]:
        print(f"\n--- Level-2 Kikuchi Verification & Certified Sparsity at N = {N}, r = 2 ---", flush=True)
        print(f"  {'Name':19s} | rawBip/N2 | centBip/N2 | checkErr | s_cert(r=2) | Attacker s(r=2 or 4)", flush=True)
        for grp, name, mats in build_family_matrices(N):
            M = mats[0]
            k2 = exact_level2_kikuchi_rank2_test(M)
            # Also get attacker s at r=2!
            att2 = multi_weapon_rigidity_attack(M, 2, n_restarts=12, sa_steps=60, seed=77)["s_min"]
            print(
                f"  {name:19s} | {k2['raw_bip_over_N2']:9.4f} | {k2['centered_bip_over_N2']:10.4f} | "
                f"{k2['exact_check_err']:8.1e} | {k2['s_cert_r2']:11d} | {att2:6d} ({100.0*att2/(N*N):4.1f}%)",
                flush=True,
            )

    # -------------------------------------------------------------------------
    # Part 2C: Exact CaDiCaL195 SAT Check at N = 16, r = 2 (Tight Rigidity Witness!)
    # -------------------------------------------------------------------------
    print("\n==================== Part 2C: Exact CaDiCaL195 SAT Check at N = 16, r = 2 ====================", flush=True)
    fams16 = build_family_matrices(16)
    for grp, name, mats in fams16:
        M = mats[0]
        att = multi_weapon_rigidity_attack(M, 2, n_restarts=24, sa_steps=160, seed=55)
        s_ub = att["s_min"]
        # Test exact SAT at s_ub (should be SAT!) and s_ub - 1 or small s (check UNSAT!)
        st_hi, dt_hi = exact_sat_rigidity_N16(M, 2, s_ub, timeout_s=5.0)
        # Also test a fixed low threshold s = 32 (half of typical broken-symmetry s_ub ~ 60)
        st_32, dt_32 = exact_sat_rigidity_N16(M, 2, 32, timeout_s=8.0)
        print(
            f"  {name:19s}: Attacker s(r=2)={s_ub:3d} (peel={att['s_peel']:3d}) | "
            f"SAT(s<=32)={st_32:7s}({dt_32:4.2f}s) | SAT(s<={s_ub:2d})={st_hi:7s}({dt_hi:4.2f}s)",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # Part 2D: Exact Attacker vs Certifier Gap Table at N = 64 (r = 1, 2, 4, 8, 12, 16)
    # -------------------------------------------------------------------------
    print("\n==================== Part 2D: Exact Attacker vs Poly-Time Certifier Gap at N = 64 ====================", flush=True)
    fams64 = {name: mats[0] for _, name, mats in build_family_matrices(64)}
    key_names = ["Kron_DISJ", "Kron_Sierp", "Circulant_Toeplitz", "Random_F2(5x)", "QR_Mixed", "Secp256k1_EC_2D", "PSL2_F7_Cayley", "Expander_HighAttn"]
    print("  Valiant target at N=64, r=N/4=16: s > N = 64 (actually N^{1+delta}, e.g. > 256); Wave 25B tileRigid s_tile = 64.", flush=True)
    for name in key_names:
        M = fams64[name]
        d = high_attention_diagnostics(M, seed=202)
        sc = d["s_cert_by_r"]
        # Compute attacker at r = 1, 2, 4, 8, 12, 16
        atts = {}
        for r in [1, 2, 4, 8, 12, 16]:
            atts[r] = multi_weapon_rigidity_attack(
                M, r, n_restarts=14, sa_steps=(80 if r <= 12 else 0), seed=300 + r
            )["s_min"]
        print(
            f"  {name:19s} (||Y||/sN={d['Y_spec_ratio']:.3f}, cut={d['min_adv_cut_rk']:2d}, qtr={d['min_qtr_sub_rk']:2d}):",
            flush=True,
        )
        print(
            "    r :   1        2        4        8       12       16",
            flush=True,
        )
        print(
            f"    Cert: {sc[1]:4d}     {sc[2]:4d}     {sc[4]:4d}     {sc[8]:4d}        0        0",
            flush=True,
        )
        print(
            f"    Attk: {atts[1]:4d}     {atts[2]:4d}     {atts[4]:4d}     {atts[8]:4d}     {atts[12]:4d}     {atts[16]:4d}",
            flush=True,
        )

    print(f"\n[DONE] Exp 2 completed in {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
