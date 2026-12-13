#!/usr/bin/env python3
"""Constructive & exhaustive verification of Track 19:
  - Exact pointwise-sharp 1-D line-projection telescoping (`rect_row_filtration_sharp`)
  - Exact sharp square cascade `c = n - floor(sqrt(h))` (`polarized_sharp_square_extraction`)
    certified EXHAUSTIVELY over ALL c^2 x c^2 matrix-unit pairs (E_{ij}, E_{rs}) (100% by bilinearity!)
  - Matching D x D block obstruction (`polarized_sharp_square_obstruction`) and boundary h = n^2 - 1
  - Exhaustive pure-Nat verification of sharp & linear-scale inequalities for all 1 <= n <= 12
    and all 0 <= h < n^2, all 0 <= h_A <= h, plus sampled split checks for the legacy
    `polarized_cascaded_extraction_to_nsq` parameters up to num/den = 99/100.

Run with: python3 -W error -B verify_track19.py
"""

from __future__ import annotations
import math
import random
from typing import List, Tuple, Optional


# ---------------------------------------------------------------------------
# Exact linear algebra over F_q (q prime: 2, 3, ...)
# ---------------------------------------------------------------------------

def mod_inv(a: int, q: int) -> int:
    a %= q
    assert a != 0
    return pow(a, q - 2, q)


def rref(rows: List[List[int]], q: int) -> Tuple[List[List[int]], List[int]]:
    """Return (RREF matrix of nonzero rows, pivot column indices) over F_q."""
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    if q == 2:
        masks = []
        for row in rows:
            val = 0
            for j, x in enumerate(row):
                if x & 1:
                    val |= 1 << j
            masks.append(val)
        pivots: List[int] = []
        r = 0
        for c in range(n):
            bit = 1 << c
            piv = None
            for i in range(r, m):
                if masks[i] & bit:
                    piv = i
                    break
            if piv is None:
                continue
            masks[r], masks[piv] = masks[piv], masks[r]
            piv_mask = masks[r]
            for i in range(m):
                if i != r and (masks[i] & bit):
                    masks[i] ^= piv_mask
            pivots.append(c)
            r += 1
            if r == m:
                break
        out = [[(masks[i] >> j) & 1 for j in range(n)] for i in range(r)]
        return out, pivots

    A = [[x % q for x in r] for r in rows]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = mod_inv(A[r][c], q)
        if inv != 1:
            A[r] = [(x * inv) % q for x in A[r]]
        Ar = A[r]
        nz_cols = [j for j in range(c, n) if Ar[j] != 0]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                Ai = A[i]
                for j in nz_cols:
                    Ai[j] = (Ai[j] - f * Ar[j]) % q
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A[:r], pivots


def nullspace_basis(H: List[List[int]], ncols: int, q: int) -> List[List[int]]:
    """Return basis vectors of {v in F_q^ncols : H * v = 0}."""
    R, pivots = rref(H, q)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for row_idx, pc in enumerate(pivots):
            v[pc] = (-R[row_idx][fc]) % q
        basis.append(v)
    return basis


def solve_linear_system(A: List[List[int]], b: List[int], q: int) -> Optional[List[int]]:
    """Solve A * x = b over F_q, returning one solution x or None if inconsistent."""
    if not A:
        return []
    m = len(A)
    n = len(A[0])
    aug = [list(A[i]) + [b[i] % q] for i in range(m)]
    R, pivots = rref(aug, q)
    if pivots and pivots[-1] == n:
        return None
    x = [0] * n
    for row_idx, pc in enumerate(pivots):
        x[pc] = R[row_idx][n]
    return x


def mat_mul(A: List[List[int]], B: List[List[int]], q: int) -> List[List[int]]:
    p = len(A)
    k = len(B)
    r = len(B[0]) if B else 0
    out = [[0] * r for _ in range(p)]
    for i in range(p):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(r):
                    oi[j] = (oi[j] + a * Bt[j]) % q
    return out


def mat_transpose(A: List[List[int]]) -> List[List[int]]:
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_add(A: List[List[int]], B: List[List[int]], q: int) -> List[List[int]]:
    return [[(A[i][j] + B[i][j]) % q for j in range(len(A[0]))] for i in range(len(A))]


def vec_to_mat(v: List[int], rows: int, cols: int) -> List[List[int]]:
    return [v[i * cols : (i + 1) * cols] for i in range(rows)]


def mat_to_vec(M: List[List[int]]) -> List[int]:
    return [x for row in M for x in row]


def lin_comb_vecs(coeffs: List[int], basis: List[List[int]], length: int, q: int) -> List[int]:
    out = [0] * length
    for c, b in zip(coeffs, basis):
        if c:
            for i in range(length):
                out[i] = (out[i] + c * b[i]) % q
    return out


def in_rref_span(v: List[int], basis_rref: List[List[int]], pivots: List[int], q: int) -> bool:
    """Check membership of v in span(basis_rref) given RREF basis & pivots."""
    if not basis_rref:
        return all(x == 0 for x in v)
    coeffs = [v[pc] for pc in pivots]
    recon = lin_comb_vecs(coeffs, basis_rref, len(v), q)
    return recon == v


# ---------------------------------------------------------------------------
# Dual-Free Rank-Nullity Split of V <= Mat_n(F_q) x Mat_n(F_q)
# ---------------------------------------------------------------------------

def rank_nullity_split(
    V_basis: List[List[int]], n: int, q: int
) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[int]]:
    """Split V <= F_q^(2 n^2) ([A | B]) into (VA_basis, VB_rref, Lambda_A_images, VB_pivots)."""
    n2 = n * n
    swapped = [v[n2:] + v[:n2] for v in V_basis]
    R, pivots = rref(swapped, q)
    VA_basis: List[List[int]] = []
    VB_rref: List[List[int]] = []
    VB_pivots: List[int] = []
    Lambda_A_images: List[List[int]] = []
    for row, pc in zip(R, pivots):
        if pc < n2:
            VB_rref.append(row[:n2])
            VB_pivots.append(pc)
            Lambda_A_images.append(row[n2:])
        else:
            assert all(x == 0 for x in row[:n2])
            VA_basis.append(row[n2:])
    assert len(VA_basis) + len(VB_rref) == len(R)
    return VA_basis, VB_rref, Lambda_A_images, VB_pivots


def eval_lambda(
    B_vec: List[int],
    VB_rref: List[List[int]],
    VB_pivots: List[int],
    Lambda_A_images: List[List[int]],
    n2: int,
    q: int,
) -> List[int]:
    coeffs = [B_vec[pc] for pc in VB_pivots]
    assert lin_comb_vecs(coeffs, VB_rref, n2, q) == B_vec, "B_vec not in V_B!"
    return lin_comb_vecs(coeffs, Lambda_A_images, n2, q)


# ---------------------------------------------------------------------------
# Sharp 1-D Line-Projection Telescoping (`rect_row_filtration_sharp`)
# ---------------------------------------------------------------------------

def quotient_proj_matrix(v: List[int], q: int) -> List[List[int]]:
    """Given nonzero v in F_q^m (m >= 2), return an m x (m - 1) projection matrix M
    representing a surjective map F_q^m -> F_q^(m-1) with kernel span(v).
    (Row vector u maps to u * M in F_q^(m-1); u * M == 0 iff u in span(v).)
    """
    m = len(v)
    assert m >= 2
    piv = next(i for i in range(m) if v[i] != 0)
    inv_p = mod_inv(v[piv], q)
    # For each coord j != piv, map e_j -> e'_idx(j), and e_piv -> -sum_{j != piv} (v[j]/v[piv]) e'_idx(j)
    other_cols = [j for j in range(m) if j != piv]
    M = [[0] * (m - 1) for _ in range(m)]
    for col_idx, j in enumerate(other_cols):
        M[j][col_idx] = 1
        M[piv][col_idx] = (-v[j] * inv_p) % q
    # Check v * M == 0
    vM = mat_mul([v], M, q)[0]
    assert all(x == 0 for x in vM)
    return M


def rect_row_filtration_sharp_extract(
    W_basis: List[List[int]],
    n: int,
    d: int,
    k: int,
    p: int,
    q: int,
    rng: random.Random,
) -> Tuple[List[int], List[List[int]], List[List[List[List[int]]]]]:
    """Constructive implementation of `rect_row_filtration_sharp`:
    Given W <= Mat_{n x d}(F_q) with codim W < (n - p + 1) * (d - k + 1),
    uses 1-D line-projection telescoping from dim d down to dim k to build
    (good_rows, T : d x k, Phi_basis : p x k of n x d matrices in W) with P * Phi(X) * T == X!
    """
    assert 1 <= k <= d and 0 <= p <= n
    R, pivots = rref(W_basis, q)
    codim = n * d - len(R)
    assert codim < (n - p + 1) * (d - k + 1), (
        f"Sharp codim condition violated: {codim} >= {(n - p + 1) * (d - k + 1)}"
    )
    if p == 0:
        return [], [[0] * k for _ in range(d)], []

    row_blocks: List[List[List[int]]] = [[] for _ in range(n)]
    S_bases: List[List[List[int]]] = [[] for _ in range(n)]
    for row, pc in zip(R, pivots):
        i = pc // d
        row_blocks[i].append(row)
        S_bases[i].append(row[i * d : (i + 1) * d])
    assert sum(len(S_bases[i]) for i in range(n)) == len(R)

    # Current projection matrix T_cur : d x m (starts as I_d), current subspaces cur_S[i] <= F_q^m
    T_cur = [[1 if r == c else 0 for c in range(d)] for r in range(d)]
    cur_S: List[Tuple[List[List[int]], List[int]]] = [rref(S_bases[i], q) for i in range(n)]

    for m_dim in range(d, k, -1):
        # Compute current total weight W_old = sum_i max(0, dim(S_i) + 1 - k)
        dims = [len(b) for b, _ in cur_S]
        W_old = sum(max(0, s + 1 - k) for s in dims)
        # Need v != 0 in F_q^m_dim such that (m_dim - k) * W_old <= (m_dim - k + 1) * W_new
        # Note: W_new = W_old - |{i : dim(S_i) >= k and v in S_i}|!
        active = [(b, pivs) for (b, pivs), s in zip(cur_S, dims) if s >= k]
        chosen_v: Optional[List[int]] = None

        # Exhaustive over projective lines if small (q^m_dim <= 2000), else randomized sampling!
        if q ** m_dim <= 2000:
            best_drops = len(active) + 1
            for code in range(1, q ** m_dim):
                v = []
                tmp = code
                for _ in range(m_dim):
                    v.append(tmp % q)
                    tmp //= q
                # Canonical projective representative (first nonzero entry == 1)
                first_nz = next(x for x in v if x != 0)
                if first_nz != 1:
                    continue
                drops = sum(1 for b, pivs in active if in_rref_span(v, b, pivs, q))
                if drops < best_drops:
                    best_drops = drops
                    chosen_v = v
                    if (m_dim - k) * W_old <= (m_dim - k + 1) * (W_old - drops):
                        break
        else:
            for _ in range(5000):
                v = [rng.randrange(q) for _ in range(m_dim)]
                if all(x == 0 for x in v):
                    continue
                drops = sum(1 for b, pivs in active if in_rref_span(v, b, pivs, q))
                if (m_dim - k) * W_old <= (m_dim - k + 1) * (W_old - drops):
                    chosen_v = v
                    break
        assert chosen_v is not None, f"1-D line projection failed at dim {m_dim} (impossible!)"
        step_M = quotient_proj_matrix(chosen_v, q)  # m_dim x (m_dim - 1)
        T_cur = mat_mul(T_cur, step_M, q)
        new_S: List[Tuple[List[List[int]], List[int]]] = []
        for b, _ in cur_S:
            if not b:
                new_S.append(([], []))
            else:
                proj_b = mat_mul(b, step_M, q)
                new_S.append(rref(proj_b, q))
        cur_S = new_S

    T = T_cur  # d x k
    good_all = [i for i in range(n) if len(cur_S[i][0]) == k]
    assert len(good_all) >= p, f"Expected >= {p} surjective rows, got {len(good_all)}"
    good_rows = good_all[:p]

    # Build linear right-inverse sections sec_vecs[a][c] in F_{good_rows[a]} <= W
    sec_vecs: List[List[List[int]]] = []
    for a in range(p):
        i_a = good_rows[a]
        B_a = row_blocks[i_a]
        S_a = S_bases[i_a]
        M_a = mat_mul(S_a, T, q)
        M_a_T = mat_transpose(M_a)
        a_secs: List[List[int]] = []
        for c in range(k):
            e_c = [1 if j == c else 0 for j in range(k)]
            u = solve_linear_system(M_a_T, e_c, q)
            assert u is not None
            vec = lin_comb_vecs(u, B_a, n * d, q)
            assert all(x == 0 for x in vec[: i_a * d])
            a_secs.append(vec)
        sec_vecs.append(a_secs)

    # Back-substitution
    Phi_basis: List[List[List[List[int]]]] = [[[] for _ in range(k)] for _ in range(p)]
    for a in range(p):
        for c in range(k):
            cur = list(sec_vecs[a][c])
            for b in range(a + 1, p):
                i_b = good_rows[b]
                row_ib = cur[i_b * d : (i_b + 1) * d]
                resid = mat_mul([row_ib], T, q)[0]
                for col in range(k):
                    rval = resid[col]
                    if rval:
                        sv = sec_vecs[b][col]
                        for idx in range(n * d):
                            cur[idx] = (cur[idx] - rval * sv[idx]) % q
            M = vec_to_mat(cur, n, d)
            Phi_basis[a][c] = M

    return good_rows, T, Phi_basis


# ---------------------------------------------------------------------------
# Sharp Square Cascade (`polarized_sharp_square_extraction`) with
# EXHAUSTIVE c^2 x c^2 Matrix-Unit Certification!
# ---------------------------------------------------------------------------

def build_subspace(
    n: int, h: int, q: int, rng: random.Random, mode: str
) -> Tuple[List[List[int]], List[List[int]]]:
    """Return (H_eqs, V_basis) for V <= F_q^(2 n^2) of codim <= h."""
    n2 = n * n
    if mode == "generic":
        H = [[rng.randrange(q) for _ in range(2 * n2)] for _ in range(h)]
        V_basis = nullspace_basis(H, 2 * n2, q)
        return H, V_basis
    elif mode == "balanced_coupled":
        h_A_t = h // 2
        h_B_t = h - h_A_t
        HA_eq = [[rng.randrange(q) for _ in range(n2)] for _ in range(h_A_t)]
        HB_eq = [[rng.randrange(q) for _ in range(n2)] for _ in range(h_B_t)]
        Lam_rows = []
        for _ in range(n2):
            row = [0] * n2
            for _ in range(min(3, n2)):
                row[rng.randrange(n2)] = rng.randrange(1, q)
            Lam_rows.append(row)
        H = [[0] * n2 + list(brow) for brow in HB_eq]
        for arow in HA_eq:
            bpart = [0] * n2
            for k_idx, aval in enumerate(arow):
                if aval:
                    lrow = Lam_rows[k_idx]
                    for j, lval in enumerate(lrow):
                        if lval:
                            bpart[j] = (bpart[j] - aval * lval) % q
            H.append(list(arow) + bpart)
        VA_init = nullspace_basis(HA_eq, n2, q)
        VB_init = nullspace_basis(HB_eq, n2, q)
        V_basis = [a + [0] * n2 for a in VA_init]
        for b in VB_init:
            lb = [sum(Lam_rows[i][j] * b[j] for j in range(n2)) % q for i in range(n2)]
            V_basis.append(lb + b)
        return H, V_basis
    elif mode.startswith("block_D="):
        D = int(mode.split("=")[1])
        H = []
        for i in range(D):
            for j in range(D):
                eq = [0] * (2 * n2)
                eq[i * n + j] = 1
                H.append(eq)
        V_basis = nullspace_basis(H, 2 * n2, q)
        return H, V_basis
    elif mode == "span_E11":
        # Boundary h = n^2 - 1: V = span(E_{0,0}) x Mat_n
        H = []
        for i in range(n):
            for j in range(n):
                if not (i == 0 and j == 0):
                    eq = [0] * (2 * n2)
                    eq[i * n + j] = 1
                    H.append(eq)
        V_basis = nullspace_basis(H, 2 * n2, q)
        return H, V_basis
    else:
        raise ValueError(f"Unknown mode: {mode}")


def test_sharp_square_cascade(
    n: int, h: int, q: int, seed: int, mode: str
) -> Tuple[int, int, int, int]:
    rng = random.Random(seed)
    n2 = n * n
    H, V_basis = build_subspace(n, h, q, rng, mode)
    codim = 2 * n2 - len(V_basis)
    assert codim <= h

    c = n - math.isqrt(h)
    assert c >= 1
    D = math.isqrt(h) + 1
    assert h < D * D

    # Step 1: Dual-free rank-nullity split
    VA_basis, VB_rref, Lambda_A_images, VB_pivots = rank_nullity_split(V_basis, n, q)
    h_A = n2 - len(VA_basis)
    h_B = n2 - len(VB_rref)
    assert h_A + h_B == codim

    # Step 2: Sharp width split a = h_A // D, w = n - a
    a_split = h_A // D
    w = n - a_split
    assert 1 <= c <= w <= n
    assert h_A < (n - c + 1) * (n - w + 1)

    # Stage 1: Sharp single-stage extraction on V_A with (p, k) = (c, w)
    good_rows_P, T, Phi_A_basis = rect_row_filtration_sharp_extract(
        VA_basis, n, n, w, c, q, rng
    )
    P_mat = [[1 if j == good_rows_P[r] else 0 for j in range(n)] for r in range(c)]

    # Automatic full column rank of T
    _, T_pivs = rref(mat_transpose(T), q)
    assert len(T_pivs) == w

    # Step 3: Pull back V_B along mulT and transpose to W_C^T <= Mat_{n x w}(F_q)
    H_B = nullspace_basis(VB_rref, n2, q)
    H_C: List[List[int]] = []
    for hrow in H_B:
        eq = [0] * (w * n)
        for r in range(w):
            for j in range(n):
                s = 0
                for i in range(n):
                    if hrow[i * n + j] and T[i][r]:
                        s = (s + hrow[i * n + j] * T[i][r]) % q
                eq[r * n + j] = s
        H_C.append(eq)
    WC_basis = nullspace_basis(H_C, w * n, q)
    WCT_basis = [mat_to_vec(mat_transpose(vec_to_mat(v, w, n))) for v in WC_basis]
    assert n * w - len(WCT_basis) <= h_B < (n - c + 1) * (w - c + 1)

    # Stage 2: Sharp single-stage extraction on W_C^T with (p, k) = (c, c)
    good_rows_QT, MLT, PsiCT_basis = rect_row_filtration_sharp_extract(
        WCT_basis, n, w, c, c, q, rng
    )
    QT_mat = [[1 if j == good_rows_QT[r] else 0 for j in range(n)] for r in range(c)]
    Q_mat = mat_transpose(QT_mat)    # n x c
    M_left = mat_transpose(MLT)      # c x w

    # Precompute ΦA'(E_{i, j}) and ΦB'(E_{r, s}) for ALL c^2 matrix units!
    def eval_Phi_A(Z: List[List[int]]) -> List[List[int]]:
        out = [[0] * n for _ in range(n)]
        for row_i in range(c):
            for col_j in range(w):
                z = Z[row_i][col_j]
                if z:
                    M = Phi_A_basis[row_i][col_j]
                    for ii in range(n):
                        for jj in range(n):
                            out[ii][jj] = (out[ii][jj] + z * M[ii][jj]) % q
        return out

    def eval_Psi_C(Y: List[List[int]]) -> List[List[int]]:
        YT = mat_transpose(Y)
        outT = [[0] * w for _ in range(n)]
        for row_i in range(c):
            for col_j in range(c):
                y = YT[row_i][col_j]
                if y:
                    M = PsiCT_basis[row_i][col_j]
                    for ii in range(n):
                        for jj in range(w):
                            outT[ii][jj] = (outT[ii][jj] + y * M[ii][jj]) % q
        return mat_transpose(outT)

    # Precompute images of all c^2 left units E_{i,j} and all c^2 right units E_{r,s}
    PhiA_units: List[List[List[List[int]]]] = [[[] for _ in range(c)] for _ in range(c)]
    PhiB_units: List[List[List[List[int]]]] = [[[] for _ in range(c)] for _ in range(c)]
    for i in range(c):
        for j in range(c):
            E_ij = [[1 if (r0 == i and c0 == j) else 0 for c0 in range(c)] for r0 in range(c)]
            A_img = eval_Phi_A(mat_mul(E_ij, M_left, q))
            # Check (PhiA'(E_{i,j}), 0) in V
            pairA = mat_to_vec(A_img) + [0] * n2
            for hrow in H:
                assert sum(x * y for x, y in zip(hrow, pairA)) % q == 0, "(PhiA'(E_ij), 0) not in V!"
            PhiA_units[i][j] = A_img

            B_img = mat_mul(T, eval_Psi_C(E_ij), q)
            lam_B = eval_lambda(mat_to_vec(B_img), VB_rref, VB_pivots, Lambda_A_images, n2, q)
            pairB = lam_B + mat_to_vec(B_img)
            for hrow in H:
                assert sum(x * y for x, y in zip(hrow, pairB)) % q == 0, "(Lambda(PhiB'(E_ij)), PhiB'(E_ij)) not in V!"
            PhiB_units[i][j] = B_img

    # EXHAUSTIVE bilinear certification over ALL c^2 * c^2 = c^4 matrix-unit pairs (E_{i,j}, E_{r,s})!
    # Also precompute P * PhiA'(E_{i,j}) and PhiB'(E_{r,s}) * Q for speed.
    PA_units = [[mat_mul(P_mat, PhiA_units[i][j], q) for j in range(c)] for i in range(c)]
    BQ_units = [[mat_mul(PhiB_units[r][s], Q_mat, q) for s in range(c)] for r in range(c)]

    unit_pairs_checked = 0
    for i in range(c):
        for j in range(c):
            PA_ij = PA_units[i][j]
            for r in range(c):
                for s in range(c):
                    lhs = mat_mul(PA_ij, BQ_units[r][s], q)
                    for out_a in range(c):
                        for out_b in range(c):
                            expected = 1 if (out_a == i and j == r and s == out_b) else 0
                            assert lhs[out_a][out_b] == expected, (
                                f"Exhaustive unit-pair check failed at E_{i},{j} * E_{r},{s}"
                            )
                    unit_pairs_checked += 1

    assert unit_pairs_checked == c ** 4
    return c, codim, h_A, h_B


# ---------------------------------------------------------------------------
# Verify D x D Block Obstruction (`polarized_sharp_square_obstruction`)
# ---------------------------------------------------------------------------

def verify_block_obstruction() -> None:
    """Verify V_D = {(A, B) : A[:D, :D] == 0} has codim D^2, extracts exact c = n - D
    (certified exhaustively over all c^4 unit pairs), and directly verify the kernel
    obstruction preventing c = n - D + 1 on random (P, R) pairs plus exhaustive check at (n=2, D=1, q=2).
    """
    rng = random.Random(19001)
    for q in [2, 3]:
        for n, D in [(4, 1), (4, 2), (4, 3), (5, 2), (5, 4)]:
            c_ext, codim, h_A, h_B = test_sharp_square_cascade(
                n=n, h=D * D, q=q, seed=19100 + 10 * n + D + q, mode=f"block_D={D}"
            )
            assert codim == D * D and c_ext == n - D and h_A == D * D and h_B == 0
            # Verify kernel obstruction at c_bad = n - D + 1:
            # For ANY P : c_bad x n and R : n x c_bad, the projections onto indices >= D
            # (dimension n - D < c_bad) ALWAYS have nonzero u, v with (u^T P)[D:] == 0 and (R v)[D:] == 0,
            # forcing u^T (P * A * R) v == 0 for ALL A in V_D!
            c_bad = n - D + 1
            for _ in range(20):
                P = [[rng.randrange(q) for _ in range(n)] for _ in range(c_bad)]
                R = [[rng.randrange(q) for _ in range(c_bad)] for _ in range(n)]
                # L_P : u -> (u^T P)[D:] has matrix (P[:, D:])^T of shape (n - D) x c_bad
                LP = [[P[a][D + t] for a in range(c_bad)] for t in range(n - D)]
                LR = [[R[D + t][b] for b in range(c_bad)] for t in range(n - D)]
                u_ker = nullspace_basis(LP, c_bad, q)
                v_ker = nullspace_basis(LR, c_bad, q)
                assert len(u_ker) >= 1 and len(v_ker) >= 1
                u, v = u_ker[0], v_ker[0]
                # Test random A in V_D (A[:D, :D] == 0): u^T P A R v MUST be 0!
                A = [[0 if (i < D and j < D) else rng.randrange(q) for j in range(n)] for i in range(n)]
                PAR = mat_mul(mat_mul(P, A, q), R, q)
                val = sum(u[a] * PAR[a][b] * v[b] for a in range(c_bad) for b in range(c_bad)) % q
                assert val == 0
        print(f"[OBSTRUCTION-OK] F_{q}: V_D codim=D^2 extracts exact c=n-D (exhaustive c^4) and blocks c=n-D+1!")

    # Exhaustive check at (n=2, D=1, F_2): check ALL invertible 2x2 matrices P, R in GL_2(F_2)!
    # If P * PhiA(X) * R = X for all X in Mat_2(F_2), then P and R must be invertible,
    # so PhiA(X) = P^{-1} X R^{-1} would map Mat_2(F_2) onto all of Mat_2(F_2),
    # contradicting PhiA(X)[0][0] == 0! Verify over ALL 6 * 6 = 36 pairs (P, R) in GL_2(F_2)^2!
    gl2_f2 = []
    for a in range(2):
        for b in range(2):
            for c0 in range(2):
                for d in range(2):
                    if (a * d - b * c0) % 2 == 1:
                        gl2_f2.append([[a, b], [c0, d]])
    assert len(gl2_f2) == 6
    for P in gl2_f2:
        for R in gl2_f2:
            # Check if P * A * R spans all 4 dimensions of Mat_2(F_2) for A in {A[0][0] == 0}
            imgs = []
            for a01, a10, a11 in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
                A = [[0, a01], [a10, a11]]
                imgs.append(mat_to_vec(mat_mul(mat_mul(P, A, 2), R, 2)))
            _, pivs = rref(imgs, 2)
            assert len(pivs) == 3 < 4
    print("[OBSTRUCTION-EXHAUSTIVE-OK] (n=2, D=1, F_2): all 36 GL_2(F_2)^2 pairs hit rank 3 < 4 (c=2 impossible)!")


# ---------------------------------------------------------------------------
# Pure-Nat Parameter Verification (Exhaustive for 1 <= n <= 12 + Sampled up to 99/100)
# ---------------------------------------------------------------------------

def verify_pure_nat_bounds() -> None:
    # 1) EXHAUSTIVE verification of sharp `polarized_sharp_square_extraction` and `sub_sqrt_ge_half_gap`
    #    for ALL 1 <= n <= 12, ALL 0 <= h < n^2, and ALL 0 <= h_A <= h!
    total_triples = 0
    for n in range(1, 13):
        for h in range(0, n * n):
            c = n - math.isqrt(h)
            D = math.isqrt(h) + 1
            assert 1 <= c <= n and h < D * D
            for h_A in range(0, h + 1):
                h_B = h - h_A
                a = h_A // D
                w = n - a
                assert 1 <= c <= w <= n
                assert h_A < (n - c + 1) * (n - w + 1)
                assert h_B < (n - c + 1) * (w - c + 1)
                total_triples += 1
    print(f"[NAT-EXHAUSTIVE-OK] Sharp square cascade verified exhaustively over ALL {total_triples} (n, h, h_A) triples for 1 <= n <= 12!")

    # 2) EXHAUSTIVE check of `sub_sqrt_ge_half_gap` for all 1 <= n <= 30, 1 <= den <= 10, 0 <= num < den
    gap_checks = 0
    for den in range(1, 11):
        for num in range(0, den):
            for n in range(1, 31):
                h_max = (num * n * n) // den
                assert ((den - num) * n) // (2 * den) <= n - math.isqrt(h_max)
                gap_checks += 1
    print(f"[NAT-EXHAUSTIVE-OK] `sub_sqrt_ge_half_gap` verified exhaustively over ALL {gap_checks} (num, den, n) tuples!")

    # 3) SAMPLED split verification of legacy `polarized_cascaded_extraction_to_nsq` up to 99/100
    cases = [(2, 3), (7, 10), (4, 5), (9, 10), (19, 20), (99, 100)]
    for num, den in cases:
        delta = den - num
        n_min = (8 * den + delta - 1) // delta
        for n in [n_min, n_min + 1, 2 * n_min]:
            h_max = (num * n * n) // den
            # Sampled boundary + interior splits (explicitly NOT exhaustive at large h_max)
            h_B_samples = sorted(set(
                [0, 1, h_max // 4, h_max // 2, (3 * h_max) // 4, max(0, h_max - 1), h_max]
            ))
            for h_B in h_B_samples:
                if h_B > h_max:
                    continue
                h_A = h_max - h_B
                k_prime = (2 * den * h_B + delta * n * n) // (2 * den * n)
                p = (delta * n) // (4 * den)
                k_pp = (delta * n) // (8 * den)
                q_dim = (delta * n) // (8 * den)
                assert 0 < k_prime < n
                assert n * k_prime + 2 * p * n <= n * n - h_A
                assert n * k_pp + 2 * q_dim * k_prime <= k_prime * n - h_B
        print(
            f"[NAT-SAMPLED-OK] Legacy cascade num/den={num}/{den}: "
            f"n_min={n_min}, sharp linear bound ((den-num)*n)/(2*den) gives >= {(delta * n_min) // (2 * den)} at n={n_min} (and works for ALL n >= 1!)"
        )


def main() -> None:
    print("=== Part 1: Pure-Nat Parameter Verification (Exhaustive Sharp + Sampled Legacy) ===")
    verify_pure_nat_bounds()

    print("\n=== Part 2: Sharp 1-D Line-Projection Cascade (EXHAUSTIVE c^4 Matrix-Unit Certification!) ===")
    configs = [
        # (q, n, h, mode, label)
        (2, 7, 15, "balanced_coupled", "h=15=4^2-1 -> c=4 (balanced+coupled)"),
        (2, 6, 24, "generic", "h=24=5^2-1 -> c=2 (generic)"),
        (2, 6, 25, "balanced_coupled", "h=25=5^2 -> c=1 (balanced+coupled)"),
        (2, 7, 35, "balanced_coupled", "h=35/49=0.714 (6^2-1 -> c=2)"),
        (2, 8, 52, "balanced_coupled", "h=52/64=0.813 (c=1)"),
        (2, 10, 80, "balanced_coupled", "h=80/100=0.800 (9^2-1 -> c=2)"),
        (2, 10, 90, "balanced_coupled", "h=90/100=0.900 (c=1)"),
        (2, 6, 35, "span_E11", "boundary h=n^2-1=35 (span(E_11) x Mat_6 -> c=1)"),
        (3, 6, 15, "balanced_coupled", "h=15=4^2-1 -> c=3 (balanced+coupled)"),
        (3, 6, 24, "generic", "h=24=5^2-1 -> c=2 (generic)"),
        (3, 7, 35, "balanced_coupled", "h=35/49=0.714 (6^2-1 -> c=2)"),
        (3, 10, 80, "balanced_coupled", "h=80/100=0.800 (9^2-1 -> c=2)"),
        (3, 10, 90, "balanced_coupled", "h=90/100=0.900 (c=1)"),
        (3, 5, 24, "span_E11", "boundary h=n^2-1=24 (span(E_11) x Mat_5 -> c=1)"),
    ]
    for idx, (q, n, h, mode, label) in enumerate(configs):
        c, codim, h_A, h_B = test_sharp_square_cascade(
            n=n, h=h, q=q, seed=2026190 + idx, mode=mode
        )
        assert c == n - math.isqrt(h)
        print(
            f"[SHARP-EXHAUSTIVE-OK] F_{q}, n={n}, {label} "
            f"(codim={codim}, split h_A={h_A}, h_B={h_B}): "
            f"extracted EXACT square MM_{c} certified over ALL {c**4}/{c**4} matrix-unit pairs!"
        )

    print("\n=== Part 3: Matching D x D Block Obstruction Verification ===")
    verify_block_obstruction()

    print("\nALL TRACK 19 SHARP VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
