#!/usr/bin/env python3
"""
Track 35 Verification & Stress-Testing Suite
============================================
Independently verifies every major theorem, proof step, and sharpness counterexample
in `RhoFloor/Frontier/Track35.lean`:

1. Algebraic Bridge (`quad_mul_deg4_part_eq_wedge`):
   - 4th discrete derivative `f2DerivIter` of `q₁ * q₂` equals `wedge22Eval (polarForm q₁) (polarForm q₂)`
     identically across 1,125 random tuples for N = 4, 6, 8.
2. Core Proof Engine for General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`):
   - Lemma L1 (`exterior_threeForm_contraction_rigidity`, `min_rank >= 2s + 2`):
     `ker((alpha_1, ..., alpha_s) -> sum alpha_i ^ omega_i in Lambda^3) == 0` for s = 1, 2, 3.
   - Lemma L2 (`local_span_implies_global_span`, `min_rank >= 2s + 2`):
     exact dimension of `{u in Lambda^2 | forall v, u v in span(omega_i v)}` equals `s`
     for s = 0, 1, 2, 3, plus an explicit counterexample below threshold (`K_4` matchings
     on F_2^4: s = 3, min_rank = 2 < 8, local-span dim = 4 > 3).
   - Lemma L3 (`exterior_wedge_pair_linear_independent`, `min_rank >= 2s + 2`):
     exact rank C(s, 2) for `{omega_i ^ omega_j : i < j}` for s = 2, 3.
   - Full General-`s` Koszul Rigidity (`B2.3`, `min_rank >= 4s + 2 => ker_dim = s(s+1)/2`)
     for s = 1 (N = 6), s = 2 (N = 10), s = 3 (N = 14).
3. Exact General-`s` Galois Obstruction Family `F_{2^s}^4` (`s = 1, 2, 3, 4`):
   - Explicit `omega_i = lambda_i o Omega`, `u_i = tau(e_i * Omega')` with `min_rank == 4s`,
     exact 4-form syzygy, and `rank(u_0) == 2s < 4s` (proving non-Koszulness).
4. Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`B2.4` gate-count variant):
   - Bound check `2*t4^2 + 3*t4 <= 4*t4^2 + 2*t4` for 0 <= t4 <= 100.
   - Concrete 4-bit boundary witness (`H = (ab*cd + 1 + ab)(c + d + cd) = c + d + cd + abc + abd`)
     illustrating nonlinear quartic reuse outside `IsDeg3OrUnstructured22Program`.
   - Full multi-gate synthetic circuit on F_2^12 with t4 = 3 arbitrary-rank `(2, 2)` quartic gates
     (including a low-rank component forcing active isotropic peeling cuts >= 1) AND a downstream
     cubic AND gate reading a cancelling quartic combination: executes active peeling -> V*,
     chronological basis J, affine-tail cuts -> W_1, explicit pure degree-3 program `P'`
     reconstruction, and exhaustive agreement check over ALL points of W_1!
5. Degree-4 Gate Anatomy (`B2.1`, product of two disjoint bent quadratics `disjointBentQuartic r`):
   - Exact 4-term Fourier identity, exact weight `(2^{2r-1} - 2^{r-1})^2`, exact bias
     `1/2 + 2^{-r} - 2^{-(2r+1)} > 1/2`.
   - Exact 7-block `polarForm` identity: exhaustive across all 16 x 16 = 256 pairs for r = 1,
     and verified on 200 sampled pairs each for r = 2, 3.
   - Full GF(2) rank == `4r^2 + 8r + 2` verified for BOTH left (`G`) and right (`H`) factor families!

Run strictly with:
    taskset -c 4 python3 -W error -B rhofloor/sketches/frontier_tracks/track35_exterior_koszul_deg4/verify_track35.py
"""

from __future__ import annotations

import itertools
import random
import numpy as np


def gf2_rank(rows: list[int]) -> int:
    """Exact GF(2) rank of a list of integer bitmasks."""
    basis: dict[int, int] = {}
    for x in rows:
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)


def mat_gf2_rank(M: np.ndarray) -> int:
    rows = []
    for i in range(M.shape[0]):
        bm = 0
        for j in range(M.shape[1]):
            if int(M[i, j]) & 1:
                bm |= 1 << j
        rows.append(bm)
    return gf2_rank(rows)


def gf2_nullspace_basis(M: np.ndarray) -> np.ndarray:
    """Return a matrix whose rows form a GF(2) basis of ker(M) (vectors x with M @ x == 0 mod 2)."""
    nrows, ncols = M.shape
    A = (M.copy() & 1).astype(np.int8)
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i, c]:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        for i in range(nrows):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = np.zeros((len(free_cols), ncols), dtype=np.int8)
    for k, fc in enumerate(free_cols):
        basis[k, fc] = 1
        for row_i, pc in enumerate(pivots):
            if A[row_i, fc]:
                basis[k, pc] = 1
    return basis


def gf2_solve(A: np.ndarray, b: np.ndarray) -> np.ndarray | None:
    """Solve A @ x == b (mod 2); returns one solution or None if inconsistent."""
    nrows, ncols = A.shape
    Aug = np.concatenate([(A & 1).astype(np.int8), (b.reshape(-1, 1) & 1).astype(np.int8)], axis=1)
    pivots: list[tuple[int, int]] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if Aug[i, c]:
                piv = i
                break
        if piv is None:
            continue
        Aug[[r, piv]] = Aug[[piv, r]]
        for i in range(nrows):
            if i != r and Aug[i, c]:
                Aug[i] ^= Aug[r]
        pivots.append((r, c))
        r += 1
    for i in range(r, nrows):
        if Aug[i, ncols]:
            return None
    x = np.zeros(ncols, dtype=np.int8)
    for row_i, col_i in pivots:
        x[col_i] = Aug[row_i, ncols]
    return x


def wedge22_eval(w1: np.ndarray, w2: np.ndarray, v1: np.ndarray, v2: np.ndarray, v3: np.ndarray, v4: np.ndarray) -> int:
    def b(M: np.ndarray, x: np.ndarray, y: np.ndarray) -> int:
        return int(x @ M @ y) & 1

    return (
        (b(w1, v1, v2) & b(w2, v3, v4))
        ^ (b(w1, v1, v3) & b(w2, v2, v4))
        ^ (b(w1, v1, v4) & b(w2, v2, v3))
        ^ (b(w1, v3, v4) & b(w2, v1, v2))
        ^ (b(w1, v2, v4) & b(w2, v1, v3))
        ^ (b(w1, v2, v3) & b(w2, v1, v4))
    )


def verify_section1_algebraic_bridge() -> None:
    print("[Section 1] Algebraic Bridge: 4th Discrete Derivative of q1*q2 == wedge22Eval...")
    rng = np.random.default_rng(3501)
    for N in [4, 6, 8]:
        for _ in range(15):
            U1 = np.triu(rng.integers(0, 2, size=(N, N), dtype=np.int8), k=1)
            U2 = np.triu(rng.integers(0, 2, size=(N, N), dtype=np.int8), k=1)
            L1 = rng.integers(0, 2, size=N, dtype=np.int8)
            L2 = rng.integers(0, 2, size=N, dtype=np.int8)
            c1, c2 = int(rng.integers(0, 2)), int(rng.integers(0, 2))

            def eval_q(U: np.ndarray, L: np.ndarray, c: int, x: np.ndarray) -> int:
                return (int(x @ U @ x) + int(L @ x) + c) & 1

            def eval_prod(x: np.ndarray) -> int:
                return eval_q(U1, L1, c1, x) & eval_q(U2, L2, c2, x)

            w1 = (U1 ^ U1.T) & 1
            w2 = (U2 ^ U2.T) & 1

            for _ in range(10):
                x = rng.integers(0, 2, size=N, dtype=np.int8)
                y = rng.integers(0, 2, size=N, dtype=np.int8)
                pf1 = eval_q(U1, L1, c1, x ^ y) ^ eval_q(U1, L1, c1, x) ^ eval_q(U1, L1, c1, y) ^ c1
                assert pf1 == (int(x @ w1 @ y) & 1)

            for _ in range(25):
                vs = [rng.integers(0, 2, size=N, dtype=np.int8) for _ in range(4)]
                x = rng.integers(0, 2, size=N, dtype=np.int8)
                d4 = 0
                for mask in range(16):
                    pt = x.copy()
                    for bit in range(4):
                        if (mask >> bit) & 1:
                            pt ^= vs[bit]
                    d4 ^= eval_prod(pt)
                wval = wedge22_eval(w1, w2, vs[0], vs[1], vs[2], vs[3])
                assert d4 == wval, f"Mismatch: d4={d4} vs wedge={wval}"
    print("  Verified exact 4th-derivative == wedge22Eval identity across 1,125 random tuples!")


def syz_ker_dim(ws: list[np.ndarray], N: int) -> int:
    idx_map = {}
    idx = 0
    for a in range(N):
        for b in range(a + 1, N):
            for c in range(b + 1, N):
                for d in range(c + 1, N):
                    idx_map[(a, b, c, d)] = idx
                    idx += 1
    basis_pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    cols = []
    for w in ws:
        for (i, j) in basis_pairs:
            bm = 0
            for u in range(N):
                if u == i or u == j:
                    continue
                for v in range(u + 1, N):
                    if v == i or v == j:
                        continue
                    if int(w[u, v]) & 1:
                        tup = tuple(sorted((i, j, u, v)))
                        bm |= 1 << idx_map[tup]
            cols.append(bm)
    return len(ws) * len(basis_pairs) - gf2_rank(cols)


def min_comb_rank(ws: list[np.ndarray]) -> int:
    s = len(ws)
    if s == 0:
        return 0
    N = ws[0].shape[0]
    best = N + 1
    for mask in range(1, 1 << s):
        M = np.zeros((N, N), dtype=np.int8)
        for i in range(s):
            if (mask >> i) & 1:
                M ^= ws[i]
        best = min(best, mat_gf2_rank(M))
    return best


def local_span_subspace_dim(ws: list[np.ndarray], N: int) -> tuple[int, list[np.ndarray]]:
    """
    Exact GF(2) dimension and basis of
      {u in Lambda^2(F_2^N) | forall v in F_2^N, u v in span(w_0 v, ..., w_{s-1} v)}.
    Uses exact exhaustive enumeration over all nonzero v in F_2^N (fast for N <= 8).
    """
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    pidx = {p: k for k, p in enumerate(pairs)}
    constraints: list[int] = []
    for vm in range(1, 1 << N):
        v = np.array([(vm >> i) & 1 for i in range(N)], dtype=np.int8)
        if len(ws) == 0:
            ker_basis = np.eye(N, dtype=np.int8)
        else:
            M = np.array([(w @ v) & 1 for w in ws], dtype=np.int8)
            ker_basis = gf2_nullspace_basis(M)
        for k in ker_basis:
            bm = 0
            for (i, j), idx in pidx.items():
                if (int(k[i]) & int(v[j])) ^ (int(k[j]) & int(v[i])):
                    bm |= 1 << idx
            if bm:
                constraints.append(bm)
    # Build constraint matrix to also extract explicit basis of local-span solutions
    if not constraints:
        C = np.zeros((0, len(pairs)), dtype=np.int8)
    else:
        uniq = list(dict.fromkeys(constraints))
        C = np.array([[(bm >> c) & 1 for c in range(len(pairs))] for bm in uniq], dtype=np.int8)
    sol_basis = gf2_nullspace_basis(C)
    mats = []
    for row in sol_basis:
        U = np.zeros((N, N), dtype=np.int8)
        for (i, j), idx in pidx.items():
            if row[idx]:
                U[i, j] = U[j, i] = 1
        mats.append(U)
    return len(mats), mats


def verify_section2_proof_lemmas_and_galois_family() -> None:
    print("\n[Section 2] Proof Lemmas (L1, L2, L3) + General-s Koszul Rigidity + Galois Family F_{2^s}^4...")

    # 2A. Test Lemma L1 (3-form contraction rigidity at min_rank >= 2s + 2)
    def check_L1_3form_ker_zero(ws: list[np.ndarray], N: int) -> int:
        idx3 = {}
        k = 0
        for a in range(N):
            for b in range(a + 1, N):
                for c in range(b + 1, N):
                    idx3[(a, b, c)] = k
                    k += 1
        cols = []
        for w in ws:
            for e in range(N):
                bm = 0
                for u in range(N):
                    if u == e:
                        continue
                    for v in range(u + 1, N):
                        if v == e:
                            continue
                        if int(w[u, v]) & 1:
                            tup = tuple(sorted((e, u, v)))
                            bm |= 1 << idx3[tup]
                cols.append(bm)
        return len(ws) * N - gf2_rank(cols)

    rng = random.Random(3502)
    for s, N in [(1, 4), (2, 6), (3, 8)]:
        tested = 0
        while tested < 15:
            ws = []
            for _ in range(s):
                M = np.zeros((N, N), dtype=np.int8)
                for i in range(N):
                    for j in range(i + 1, N):
                        M[i, j] = M[j, i] = rng.randint(0, 1)
                ws.append(M)
            if min_comb_rank(ws) >= 2 * s + 2:
                assert check_L1_3form_ker_zero(ws, N) == 0
                tested += 1
        print(f"  L1 (3-form rigidity): s={s}, N={N}, min_rank >= {2*s+2}: 15/15 random tuples have ker == 0!")

    # 2B. Test Lemma L2 (local-to-global linear span at min_rank >= 2s + 2) for s = 0, 1, 2, 3
    #     + explicit counterexample below threshold!
    dim0, _ = local_span_subspace_dim([], 4)
    assert dim0 == 0
    print("  L2 (local-to-global span): s=0, N=4: exact local-span dim == 0!")
    for s, N, trials in [(1, 4, 8), (2, 6, 8), (3, 8, 4)]:
        tested = 0
        while tested < trials:
            ws = []
            for _ in range(s):
                M = np.zeros((N, N), dtype=np.int8)
                for i in range(N):
                    for j in range(i + 1, N):
                        M[i, j] = M[j, i] = rng.randint(0, 1)
                ws.append(M)
            if min_comb_rank(ws) >= 2 * s + 2:
                ldim, _ = local_span_subspace_dim(ws, N)
                assert ldim == s, f"L2 failed for s={s}, N={N}: got {ldim}"
                tested += 1
        print(f"  L2 (local-to-global span): s={s}, N={N}, min_rank >= {2*s+2}: {trials}/{trials} ALL have exact local-span dim == {s}!")

    # Explicit L2 counterexample below threshold: 3 perfect matchings of K_4 on F_2^4 (s=3, min_rank=2 < 8)
    w_k4_0 = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=np.int8)
    w_k4_1 = np.array([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]], dtype=np.int8)
    w_k4_2 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=np.int8)
    ws_k4 = [w_k4_0, w_k4_1, w_k4_2]
    assert min_comb_rank(ws_k4) == 2
    ldim_k4, basis_k4 = local_span_subspace_dim(ws_k4, 4)
    assert ldim_k4 == 4 > 3
    # Verify an explicit basis element lies outside span(ws_k4) yet satisfies pointwise local-span everywhere!
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    span_cols = np.array([[w[i, j] for (i, j) in pairs4] for w in ws_k4], dtype=np.int8).T
    witness_u = None
    for cand in basis_k4:
        vec = np.array([cand[i, j] for (i, j) in pairs4], dtype=np.int8)
        if gf2_solve(span_cols, vec) is None:
            witness_u = cand
            break
    assert witness_u is not None
    for vm in range(16):
        v = np.array([(vm >> i) & 1 for i in range(4)], dtype=np.int8)
        M_v = np.array([(w @ v) & 1 for w in ws_k4], dtype=np.int8).T
        assert gf2_solve(M_v, (witness_u @ v) & 1) is not None
    print("  L2 counterexample below threshold (K_4 matchings on F_2^4, s=3, min_rank=2 < 8): exact local-span dim == 4 > 3 (explicit u not in span verified on all 16 vectors)!")

    # 2C. Test Lemma L3 (wedge independence of {w_i ^ w_j : i < j} at min_rank >= 2s + 2)
    for s, N in [(2, 6), (3, 8)]:
        tested = 0
        while tested < 15:
            ws = []
            for _ in range(s):
                M = np.zeros((N, N), dtype=np.int8)
                for i in range(N):
                    for j in range(i + 1, N):
                        M[i, j] = M[j, i] = rng.randint(0, 1)
                ws.append(M)
            if min_comb_rank(ws) >= 2 * s + 2:
                idx4 = {}
                k = 0
                for a in range(N):
                    for b in range(a + 1, N):
                        for c in range(b + 1, N):
                            for d in range(c + 1, N):
                                idx4[(a, b, c, d)] = k
                                k += 1
                vecs = []
                for i in range(s):
                    for j in range(i + 1, s):
                        bm = 0
                        for (a, b, c, d), bit in idx4.items():
                            val = (
                                (int(ws[i][a, b]) & int(ws[j][c, d]))
                                ^ (int(ws[i][a, c]) & int(ws[j][b, d]))
                                ^ (int(ws[i][a, d]) & int(ws[j][b, c]))
                                ^ (int(ws[i][c, d]) & int(ws[j][a, b]))
                                ^ (int(ws[i][b, d]) & int(ws[j][a, c]))
                                ^ (int(ws[i][b, c]) & int(ws[j][a, d]))
                            )
                            if val:
                                bm |= 1 << bit
                        vecs.append(bm)
                assert gf2_rank(vecs) == s * (s - 1) // 2
                tested += 1
        print(f"  L3 (wedge independence): s={s}, N={N}, min_rank >= {2*s+2}: 15/15 have C(s,2)={s*(s-1)//2} independent wedges!")

    # 2D. Test full s-form Koszul Rigidity at min_rank >= 4s + 2 for s=1 (N=6), s=2 (N=10), s=3 (N=14)
    for s, N, trials in [(1, 6, 15), (2, 10, 20), (3, 14, 5)]:
        tested = 0
        expected_ker = s * (s + 1) // 2
        while tested < trials:
            ws = []
            for _ in range(s):
                M = np.zeros((N, N), dtype=np.int8)
                for i in range(N):
                    for j in range(i + 1, N):
                        M[i, j] = M[j, i] = rng.randint(0, 1)
                ws.append(M)
            if min_comb_rank(ws) >= 4 * s + 2:
                kd = syz_ker_dim(ws, N)
                assert kd == expected_ker, f"s={s}, N={N}: expected {expected_ker}, got {kd}"
                tested += 1
        print(f"  Full Koszul B2.3: s={s}, N={N}, min_rank >= {4*s+2}: {trials}/{trials} ALL have ker_dim == {expected_ker}!")

    # 2E. Exact General-s Galois Obstruction Family F_{2^s}^4 for s = 1, 2, 3, 4
    irred_polys = {
        1: 0b10,
        2: 0b111,
        3: 0b1011,
        4: 0b10011,
    }

    def gf2s_mul(a: int, b: int, s: int, poly: int) -> int:
        res = 0
        for i in range(s):
            if (b >> i) & 1:
                res ^= a << i
        if s == 1:
            return res & 1
        for deg in range(2 * s - 2, s - 1, -1):
            if (res >> deg) & 1:
                res ^= poly << (deg - s)
        return res

    for s in [1, 2, 3, 4]:
        poly = irred_polys[s]
        N = 4 * s
        ws = [np.zeros((N, N), dtype=np.int8) for _ in range(s)]
        us = [np.zeros((N, N), dtype=np.int8) for _ in range(s)]

        for p, q in [(0, 1), (2, 3)]:
            for a in range(s):
                for b in range(s):
                    prod = gf2s_mul(1 << a, 1 << b, s, poly)
                    for i in range(s):
                        if (prod >> i) & 1:
                            ws[i][p * s + a, q * s + b] ^= 1
                            ws[i][q * s + b, p * s + a] ^= 1

        for a in range(s):
            for b in range(s):
                ab = gf2s_mul(1 << a, 1 << b, s, poly)
                for i in range(s):
                    e_i_ab = gf2s_mul(1 << i, ab, s, poly)
                    if e_i_ab & 1:
                        us[i][0 * s + a, 2 * s + b] ^= 1
                        us[i][2 * s + b, 0 * s + a] ^= 1

        mrk = min_comb_rank(ws)
        assert mrk == 4 * s, f"s={s}: expected min_rank={4*s}, got {mrk}"

        for a in range(N):
            for b in range(a + 1, N):
                for c in range(b + 1, N):
                    for d in range(c + 1, N):
                        acc = 0
                        for i in range(s):
                            acc ^= (
                                (int(ws[i][a, b]) & int(us[i][c, d]))
                                ^ (int(ws[i][a, c]) & int(us[i][b, d]))
                                ^ (int(ws[i][a, d]) & int(us[i][b, c]))
                                ^ (int(ws[i][c, d]) & int(us[i][a, b]))
                                ^ (int(ws[i][b, d]) & int(us[i][a, c]))
                                ^ (int(ws[i][b, c]) & int(us[i][a, d]))
                            )
                        assert acc == 0, f"s={s}: syzygy failed at {(a, b, c, d)}"

        rk_u0 = mat_gf2_rank(us[0])
        assert rk_u0 == 2 * s, f"s={s}: expected rank(u_0)={2*s}, got {rk_u0}"
        print(f"  Galois Family F_{{2^{s}}}^4 (N={N:2d}): min_rank={mrk} == 4s, exact 4-form syzygy, rank(u_0)={rk_u0} == 2s < 4s => NON-KOSZUL!")


def isotropic_subspace_basis(B: np.ndarray) -> np.ndarray:
    """
    Given an alternating binary matrix B (d x d) of rank 2r, construct a basis matrix P (dim x d)
    for an isotropic subspace I <= F_2^d of codimension r (so P @ B @ P.T == 0 mod 2 and dim = d - r).
    Directly mirrors `Track23.alternating_exists_isotropic_codim_le`.
    """
    d = B.shape[0]
    basis = np.eye(d, dtype=np.int8)  # rows span current working subspace
    while True:
        B_sub = (basis @ B @ basis.T) & 1
        nz = np.argwhere(B_sub == 1)
        if len(nz) == 0:
            return basis
        i, j = int(nz[0, 0]), int(nz[0, 1])
        # Pick hyperbolic pair (e = basis[i], f = basis[j]) with e^T B f = 1.
        # Keep e and orthogonal complement {w : w^T B e = 0 and w^T B f = 0}; drop f (1 cut!).
        e_vec = basis[i]
        f_vec = basis[j]
        # Build ker([B @ e_vec, B @ f_vec]) inside span(basis):
        # Rows of C are (basis @ B @ e_vec, basis @ B @ f_vec) in coordinates of `basis`.
        be = (basis @ B @ e_vec) & 1
        bf = (basis @ B @ f_vec) & 1
        C = np.stack([be, bf], axis=0)
        orth_coords = gf2_nullspace_basis(C)
        orth_vecs = (orth_coords @ basis) & 1
        # New subspace is span({e_vec} union orth_vecs), codimension dropped by 1!
        basis = np.vstack([e_vec.reshape(1, -1), orth_vecs]) & 1


def peel_alt2_span(Bs: list[np.ndarray], mult: int = 1) -> tuple[np.ndarray, int, list[int]]:
    """
    Exact executable implementation of `peel_alt2_span_to_min_rank`:
    Given alternating binary matrices Bs on F_2^N, iteratively restrict to an isotropic subspace
    whenever any nonzero span element has rank < 2 * mult * s + 2.
    Returns (basis_Vstar, total_cuts, cut_history).
    """
    N = Bs[0].shape[0]
    V_basis = np.eye(N, dtype=np.int8)
    cut_history: list[int] = []

    while True:
        d = V_basis.shape[0]
        # Restrict every B to V_basis (in coordinates of V_basis)
        B_res = [(V_basis @ B @ V_basis.T) & 1 for B in Bs]
        # Compute basis of span(B_res)
        pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
        span_vecs: list[np.ndarray] = []
        basis_mats: list[np.ndarray] = []
        for M in B_res:
            v = np.array([M[i, j] for (i, j) in pairs], dtype=np.int8)
            if len(span_vecs) == 0:
                if np.any(v):
                    span_vecs.append(v)
                    basis_mats.append(M)
            else:
                if gf2_solve(np.stack(span_vecs, axis=1), v) is None:
                    span_vecs.append(v)
                    basis_mats.append(M)
        s = len(basis_mats)
        if s == 0:
            break
        target = 2 * mult * s + 2
        low_omega = None
        for mask in range(1, 1 << s):
            Omega = np.zeros((d, d), dtype=np.int8)
            for idx in range(s):
                if (mask >> idx) & 1:
                    Omega ^= basis_mats[idx]
            rk = mat_gf2_rank(Omega)
            if rk < target:
                low_omega = Omega
                break
        if low_omega is None:
            break
        iso_coords = isotropic_subspace_basis(low_omega)
        cuts = d - iso_coords.shape[0]
        assert cuts <= mult * s
        cut_history.append(cuts)
        V_basis = (iso_coords @ V_basis) & 1

    return V_basis, N - V_basis.shape[0], cut_history


def verify_section3_unstructured_deg4_collapse() -> None:
    print("\n[Section 3] Unstructured (2,2) Degree-4 Collapse (B2.4): Active Peeling + Chronological P' Rebuild...")
    # 3A. Improved bound vs Blueprint-B bound inequality for all 0 <= t4 <= 100
    for t4 in range(101):
        assert 2 * t4 * t4 + 3 * t4 <= 4 * t4 * t4 + 2 * t4

    # 3B. Concrete 4-bit boundary witness (P1-1):
    #     A = a*b, B = c*d, G = A*B (deg 4), H = (G + 1 + A)*(c + d + B) = c + d + c*d + a*b*c + a*b*d (deg 3!)
    #     Demonstrates nonlinear quartic reuse producing a cubic without a deg<=3 earlier-wire factorization.
    for mask in range(16):
        a, b, c, d = (mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1
        A = a & b
        B = c & d
        G = A & B
        H = (G ^ 1 ^ A) & (c ^ d ^ B)
        expected = c ^ d ^ (c & d) ^ (a & b & c) ^ (a & b & d)
        assert H == expected
    print("  Verified 4-bit boundary witness H = (ab*cd + 1 + ab)(c + d + cd) == c + d + cd + abc + abd on all 16 inputs!")

    # 3C. Genuine multi-gate synthetic circuit on N = 12 with:
    #     - t4 = 3 arbitrary-rank (2,2) quartic gates (g0, g1, g2)
    #     - active low-rank perturbation r_low = x_0 * x_1 (rank 2!) inside g2 forcing >= 1 active peeling cut!
    #     - genuine downstream cubic AND gate g3 = (g0 + g1 + x_11) * (x_10 + 1) reading earlier quartic wires!
    #     - global degree-<=3 outputs reading both cubic and cancelling quartic gates!
    N = 12
    rng = np.random.default_rng(3503)

    # Construct two high-rank quadratics q1, q2 supported on variables {2..11} (10 vars) with min_rank >= 8
    while True:
        U1 = np.zeros((N, N), dtype=np.int8)
        U2 = np.zeros((N, N), dtype=np.int8)
        U1[2:, 2:] = np.triu(rng.integers(0, 2, size=(10, 10), dtype=np.int8), k=1)
        U2[2:, 2:] = np.triu(rng.integers(0, 2, size=(10, 10), dtype=np.int8), k=1)
        w1 = (U1 ^ U1.T) & 1
        w2 = (U2 ^ U2.T) & 1
        if min_comb_rank([w1, w2]) >= 8:
            break
    rk_w1, rk_w2, rk_w12 = mat_gf2_rank(w1), mat_gf2_rank(w2), mat_gf2_rank(w1 ^ w2)
    assert min(rk_w1, rk_w2, rk_w12) >= 8

    # Low-rank quadratic r_low = x_0 * x_1 (rank 2!)
    U_low = np.zeros((N, N), dtype=np.int8)
    U_low[0, 1] = 1
    w_low = (U_low ^ U_low.T) & 1
    assert mat_gf2_rank(w_low) == 2

    # Nonzero linear forms l1, l2 on coordinates {2..11}
    l1 = np.zeros(N, dtype=np.int8)
    l2 = np.zeros(N, dtype=np.int8)
    l1[2:] = rng.integers(0, 2, size=10, dtype=np.int8)
    l2[2:] = rng.integers(0, 2, size=10, dtype=np.int8)
    l1[2] = 1
    l2[3] = 1
    c1, c2 = 1, 1

    # Enumerate all 2^12 = 4,096 inputs
    M = 1 << N
    X = np.array([[(x >> j) & 1 for j in range(N)] for x in range(M)], dtype=np.int8)

    def eval_quad_vec(U: np.ndarray, L: np.ndarray, c: int) -> np.ndarray:
        quad = np.einsum("ij,mj,mi->m", U, X, X) & 1
        lin = (X @ L) & 1
        return (quad ^ lin ^ c) & 1

    q1 = eval_quad_vec(U1, np.zeros(N, dtype=np.int8), 0)
    q2 = eval_quad_vec(U2, np.zeros(N, dtype=np.int8), 0)
    r_low = eval_quad_vec(U_low, np.zeros(N, dtype=np.int8), 0)
    x10 = X[:, 10]
    x11 = X[:, 11]

    # Multi-gate synthetic program P on N = 12 variables (beyond pre-computed deg<=2 wires q1, q2, r_low):
    #   g0 = (q1 + l2 + c2) * (q2 + l1 + c1)              (deg 4, polar forms w1, w2)
    #   g1 = (q1 + l2 + c2) * (q2 + l1 + c1 + x10 + 1)    (deg 4, polar forms w1, w2; g0 + g1 = u0 * (x10 + 1), deg 3!)
    #   g2 = (q1 + r_low) * r_low                         (deg 4, polar forms w1 + w_low, w_low -> forces active peeling!)
    #   g3 = (g0 + g1 + x11) * (x10 + 1)                  (deg 3! Equals (u0 + x11)*(x10 + 1), reads quartics g0, g1!)
    #   g4 = (q2 + x11) * x10                             (deg 3!)
    # Outputs: out0 = g0 + g1 + g4, out1 = g3 + q1 + x11 (BOTH globally IsDegLe 3, and nonzero on W_1!)
    u0 = (q1 ^ ((X @ l2) & 1) ^ c2) & 1
    v0 = (q2 ^ ((X @ l1) & 1) ^ c1) & 1
    u1 = u0.copy()
    v1 = (v0 ^ x10 ^ 1) & 1
    u2 = (q1 ^ r_low) & 1
    v2 = r_low.copy()

    g0 = u0 & v0
    g1 = u1 & v1
    g2 = u2 & v2
    g3 = (g0 ^ g1 ^ x11) & (x10 ^ 1)
    g4 = (q2 ^ x11) & x10

    out0 = g0 ^ g1 ^ g4
    out1 = g3 ^ q1 ^ x11

    # Verify g0, g1, g2 are ALL genuinely degree 4 via non-vanishing exterior 4-form wedge!
    eyeN = np.eye(N, dtype=np.int8)
    for label, wa, wb in [("g0", w1, w2), ("g1", w1, w2), ("g2", (w1 ^ w_low) & 1, w_low)]:
        nonzero_wedge = any(
            wedge22_eval(wa, wb, eyeN[a], eyeN[b], eyeN[c], eyeN[d]) == 1
            for a, b, c, d in itertools.combinations(range(N), 4)
        )
        assert nonzero_wedge, f"{label} must have nontrivial degree-4 exterior wedge"

    # Verify g0 + g1 and g3 are genuinely degree 3 (4th derivative vanishes identically on random 4-tuples)
    for fn in [g0 ^ g1, g3, out0, out1]:
        for _ in range(100):
            vs = [int(rng.integers(0, M)) for _ in range(4)]
            x0 = int(rng.integers(0, M))
            d4 = 0
            for msk in range(16):
                pt = x0
                for b in range(4):
                    if (msk >> b) & 1:
                        pt ^= vs[b]
                d4 ^= int(fn[pt])
            assert d4 == 0

    # Run the EXACT Track 35 Section 3 algorithm on the 2*t4 = 6 operands of G4 = {g0, g1, g2}:
    t4 = 3
    ops = [u0, v0, u1, v1, u2, v2]
    Bops = [w1, w2, w1, w2, (w1 ^ w_low) & 1, w_low]

    # Step 1: ACTIVE low-rank alternating-span peeling -> V*
    Vstar_basis, peel_cuts, cut_hist = peel_alt2_span(Bops, mult=1)
    assert peel_cuts >= 1, "Peeling must perform at least 1 active isotropic cut to kill rank-2 w_low!"
    assert peel_cuts <= 2 * t4 * t4 + t4

    # Check every nonzero restricted span element on V* has rank >= 2*s* + 2!
    d_star = Vstar_basis.shape[0]
    Bops_star = [(Vstar_basis @ B @ Vstar_basis.T) & 1 for B in Bops]
    pairs_star = [(i, j) for i in range(d_star) for j in range(i + 1, d_star)]

    # Step 2: Greedy chronological basis J of {Bops_star}
    J: list[int] = []
    J_vecs: list[np.ndarray] = []
    lam = np.zeros((2 * t4, 2 * t4), dtype=np.int8)
    for k, Bk in enumerate(Bops_star):
        vk = np.array([Bk[i, j] for (i, j) in pairs_star], dtype=np.int8)
        if len(J_vecs) == 0:
            if np.any(vk):
                J.append(k)
                J_vecs.append(vk)
                lam[k, k] = 1
        else:
            sol = gf2_solve(np.stack(J_vecs, axis=1), vk)
            if sol is None:
                J.append(k)
                J_vecs.append(vk)
                lam[k, k] = 1
            else:
                for idx_j, a in enumerate(J):
                    lam[k, a] = sol[idx_j]
    s_star = len(J)
    assert s_star == 2 and J == [0, 1]
    assert min_comb_rank([Bops_star[a] for a in J]) >= 2 * s_star + 2

    # Step 3: Solve exact affine tails Ltail_k, ctail_k on V* and cut to W_1 = V* cap cap ker(Ltail_k)
    # Represent V* points via basis rows Vstar_basis (d_star x N): evaluating at 0 and basis vectors gives ctail, Ltail!
    def eval_op_at_vec(op_table: np.ndarray, vec: np.ndarray) -> int:
        idx = sum((int(vec[j]) & 1) << j for j in range(N))
        return int(op_table[idx])

    Ltails = np.zeros((2 * t4, d_star), dtype=np.int8)
    ctails = np.zeros(2 * t4, dtype=np.int8)
    zero_vec = np.zeros(N, dtype=np.int8)
    for k in range(2 * t4):
        def diff_at(v: np.ndarray, kk: int = k) -> int:
            acc = eval_op_at_vec(ops[kk], v)
            for a in J:
                if lam[kk, a]:
                    acc ^= eval_op_at_vec(ops[a], v)
            return acc
        ctails[k] = diff_at(zero_vec)
        for bi in range(d_star):
            Ltails[k, bi] = diff_at(Vstar_basis[bi]) ^ ctails[k]
    W1_coords = gf2_nullspace_basis(Ltails)
    W1_basis = (W1_coords @ Vstar_basis) & 1
    d_W1 = W1_basis.shape[0]
    codim_W1 = N - d_W1
    assert codim_W1 <= 2 * t4 * t4 + 3 * t4

    # Step 4: Explicitly reconstruct pure degree-3 replacement program P' on W_1!
    # Enumerate ALL 2^{d_W1} vectors of W_1 cleanly.
    W1_indices = []
    for cm in range(1 << d_W1):
        vec = np.zeros(N, dtype=np.int8)
        for bi in range(d_W1):
            if (cm >> bi) & 1:
                vec ^= W1_basis[bi]
        W1_indices.append(sum((int(vec[j]) & 1) << j for j in range(N)))
    W1_idx = np.array(W1_indices, dtype=np.int64)

    # On W_1, chronological elimination maps g0 + g1 -> c_bad + eta_0*u0 + eta_1*v0!
    # Compute c_bad and eta directly from Section 3's formula for alphaBadP = [1, 1, 0]:
    alpha_bad = [1, 1, 0]
    c_bad = 0
    eta = {a: 0 for a in J}
    for p in range(t4):
        if not alpha_bad[p]:
            continue
        c_bad ^= int(ctails[2 * p]) & int(ctails[2 * p + 1])
        for a in J:
            eta[a] ^= (int(lam[2 * p, a]) & int(lam[2 * p + 1, a]))
            eta[a] ^= (int(lam[2 * p, a]) & int(ctails[2 * p + 1]))
            eta[a] ^= (int(ctails[2 * p]) & int(lam[2 * p + 1, a]))
    elim_g0_plus_g1 = np.full(len(W1_idx), c_bad, dtype=np.int8)
    for a in J:
        if eta[a]:
            elim_g0_plus_g1 ^= ops[a][W1_idx]

    # Reconstructed pure degree-3 program P' on W_1:
    #   g0' = 0, g1' = 0, g2' = 0  (replaced by 0 * 0!)
    #   g3' = (elim_g0_plus_g1 ^ x11) * (x10 ^ 1)  (uses ONLY deg<=2 earlier wires + x10, x11!)
    #   g4' = (q2 ^ x11) * x10
    #   out0' = elim_g0_plus_g1 ^ g4'
    #   out1' = g3' ^ q1 ^ x11
    g3_prime = (elim_g0_plus_g1 ^ x11[W1_idx]) & (x10[W1_idx] ^ 1)
    g4_prime = (q2[W1_idx] ^ x11[W1_idx]) & x10[W1_idx]
    out0_prime = elim_g0_plus_g1 ^ g4_prime
    out1_prime = g3_prime ^ q1[W1_idx] ^ x11[W1_idx]

    # Non-triviality + exhaustive agreement check across ALL points of W_1!
    assert np.any(elim_g0_plus_g1) and np.any(g3_prime)
    assert np.array_equal(elim_g0_plus_g1, (g0 ^ g1)[W1_idx])
    assert np.array_equal(g3_prime, g3[W1_idx])
    assert np.array_equal(out0_prime, out0[W1_idx])
    assert np.array_equal(out1_prime, out1[W1_idx])

    # Verify every wire of P' has IsDegLe 3 on W_1 (check 4th derivative on 100 random 4-tuples in W_1)
    for wire_W1 in [elim_g0_plus_g1, g3_prime, g4_prime, out0_prime, out1_prime]:
        for _ in range(100):
            cs = [int(rng.integers(0, 1 << d_W1)) for _ in range(4)]
            x0 = int(rng.integers(0, 1 << d_W1))
            d4 = 0
            for msk in range(16):
                pt = x0
                for b in range(4):
                    if (msk >> b) & 1:
                        pt ^= cs[b]
                d4 ^= int(wire_W1[pt])
            assert d4 == 0

    print(
        f"  N={N}, t4={t4}, ranks(w1,w2,w1+w2)=({rk_w1},{rk_w2},{rk_w12}), rank(w_low)=2: "
        f"ACTIVE peeling performed {peel_cuts} cut(s) (history={cut_hist}, <= {2*t4*t4+t4}); "
        f"W1 codim={codim_W1} <= {2*t4*t4+3*t4}; rebuilt deg-3 program P' matches P on ALL {len(W1_idx)} points of W1!"
    )


def verify_section4_deg4_anatomy() -> None:
    print("\n[Section 4] Degree-4 Gate Anatomy (B2.1): 4-Term Identity, Weight, & 7-Block Linear Independence (BOTH G & H)...")
    # 1. 4-term Fourier identity for all (a, b) in F_2^2
    for a in (0, 1):
        for b in (0, 1):
            lhs = 1.0 if (a & b) == 0 else -1.0
            rhs = 0.5 * (
                1.0
                + (1.0 if a == 0 else -1.0)
                + (1.0 if b == 0 else -1.0)
                - (1.0 if (a ^ b) == 0 else -1.0)
            )
            assert lhs == rhs

    # 2. Product of two disjoint bent quadratics (`disjointBentQuartic r`) for r = 1, 2, 3
    for r in [1, 2, 3]:
        N = 4 * r
        M = 1 << N
        X = np.array([[(x >> j) & 1 for j in range(N)] for x in range(M)], dtype=np.int8)
        X1 = X[:, : 2 * r]
        X2 = X[:, 2 * r :]

        def eval_q(U: np.ndarray) -> np.ndarray:
            out = np.zeros(U.shape[0], dtype=np.int8)
            for i in range(r):
                out ^= U[:, 2 * i] & U[:, 2 * i + 1]
            return out

        q1 = eval_q(X1)
        q2 = eval_q(X2)
        f = q1 & q2
        wt = int(np.sum(f))
        exact_wt = ((1 << (2 * r - 1)) - (1 << (r - 1))) ** 2
        assert wt == exact_wt
        assert 4 * wt < M
        bias = (M - 2 * wt) / M
        exact_bias = 0.5 + 2.0 ** (-r) - 2.0 ** (-(2 * r + 1))
        assert abs(bias - exact_bias) < 1e-12 and bias > 0.5

        R = 4 * r * r + 8 * r + 2
        Gs: list[np.ndarray] = []
        Hs: list[np.ndarray] = []
        Gs.append(q1)
        Hs.append(q2)
        Gs.append(q2)
        Hs.append(q1)
        for k in range(2 * r):
            Gs.append(q1 & X2[:, k])
            Hs.append(X2[:, k ^ 1])
        for j in range(2 * r):
            Gs.append(q2 & X1[:, j])
            Hs.append(X1[:, j ^ 1])
        for j in range(2 * r):
            Gs.append(X1[:, j])
            Hs.append(q2 & X1[:, j ^ 1])
        for k in range(2 * r):
            Gs.append(X2[:, k])
            Hs.append(q1 & X2[:, k ^ 1])
        for j in range(2 * r):
            for k in range(2 * r):
                Gs.append(X1[:, j] & X2[:, k])
                Hs.append(X1[:, j ^ 1] & X2[:, k ^ 1])
        assert len(Gs) == R and len(Hs) == R

        Gmat = np.stack(Gs, axis=0)
        Hmat = np.stack(Hs, axis=0)
        if r == 1:
            # Exhaustive verification across ALL 16 x 16 = 256 pairs!
            for x in range(M):
                for y in range(M):
                    pf = int(f[x ^ y]) ^ int(f[x]) ^ int(f[y]) ^ int(f[0])
                    sep = int(np.sum(Gmat[:, x] & Hmat[:, y])) & 1
                    assert pf == sep
            pair_note = "exhaustive 256/256 pairs"
        else:
            rng = random.Random(3504 + r)
            for _ in range(200):
                x = rng.randrange(M)
                y = rng.randrange(M)
                pf = int(f[x ^ y]) ^ int(f[x]) ^ int(f[y]) ^ int(f[0])
                sep = int(np.sum(Gmat[:, x] & Hmat[:, y])) & 1
                assert pf == sep
            pair_note = "200 sampled pairs"

        # 7-block test points for G and partner-flipped/block-swapped 7-block test points for H
        pts_G = []
        for j in range(2 * r):
            pts_G.append(1 << j)
        for k in range(2 * r):
            pts_G.append(1 << (2 * r + k))
        for j in range(2 * r):
            for k in range(2 * r):
                pts_G.append((1 << j) | (1 << (2 * r + k)))
        pts_G.append(0b11)
        pts_G.append(0b11 << (2 * r))
        for k in range(2 * r):
            pts_G.append(0b11 | (1 << (2 * r + k)))
        for j in range(2 * r):
            pts_G.append((1 << j) | (0b11 << (2 * r)))
        assert len(pts_G) == R

        # Apply exact involution (y1, y2) -> (pi(y2), pi(y1)) to obtain test points for H!
        def flip_swap(mask: int) -> int:
            out = 0
            for j in range(2 * r):
                if (mask >> j) & 1:
                    out |= 1 << (2 * r + (j ^ 1))
                if (mask >> (2 * r + j)) & 1:
                    out |= 1 << (j ^ 1)
            return out

        pts_H = [flip_swap(p) for p in pts_G]
        rk_G = mat_gf2_rank(Gmat[:, pts_G])
        rk_H = mat_gf2_rank(Hmat[:, pts_H])
        assert rk_G == R, f"r={r}: G eval matrix rank {rk_G} != {R}"
        assert rk_H == R, f"r={r}: H eval matrix rank {rk_H} != {R}"
        print(
            f"  r={r} (N={N:2d}): exact wt={wt}, bias={bias:.6f}, polarForm checked ({pair_note}), "
            f"BOTH G and H 7-block eval matrices have FULL GF(2) rank == {R} (= 4r^2+8r+2)!"
        )


def main() -> None:
    print("=" * 78)
    print("TRACK 35 — EXTERIOR 4-FORM KOSZUL RIGIDITY & DEGREE-4 MM_n VERIFICATION")
    print("=" * 78)
    verify_section1_algebraic_bridge()
    verify_section2_proof_lemmas_and_galois_family()
    verify_section3_unstructured_deg4_collapse()
    verify_section4_deg4_anatomy()
    print("\nALL TRACK 35 VERIFICATIONS PASSED (EXIT 0)!")


if __name__ == "__main__":
    main()
