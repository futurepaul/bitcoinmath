#!/usr/bin/env python3
"""
Executable verification suite for Track 30 (Beyond the Track 23 MM_n Frontier):
  1. Front A — Coset Dickson cross-polar rank <= 2 on genuinely unrestricted quadratic+pure_B
     trials (asserting rk = 2 is attained and rk >= 3 is rejected by quarter-weight), plus
     coupled Lambda != 0 checks (Pure_B rk = 0, Aff * Pure_B rk <= 1, and non-trivial pure-A check).
  2. Front A — Symbolic ANF verification of pureBSeparationCircuit n (n = 2, 3, 4):
     computes cubicSpanDim, mixedCubicSpanDimB, mixedCubicSpanDimA, and d_mix directly from gate ANFs
     (and verifies dead-gate zeroing fails the cubicSpanDim >= n^2 assertion).
  3. Front A Rim Walls 30A (exact Lean witness a0*a2*(a1+a3) with wt=32/256, rk=6 >= 6 and
     (a0*a1+a2*a3)*b0 with wt=48/256, rk=4 >= 4), 30B (uncoupled A/B hyperplanes rk >= k-1;
     1 coupled cut rk = 0), and 30C (Span(Aff_A * Quad_B) exact rk = k).
  4. Front B1 — Exact asymmetric threshold (D^2 + D - 2), Wall 30D (Parts 1 & 2), exact finite-n
     positivity equivalences for BOTH off-diagonal (c > 0 <-> h0 < (n//2)^2, asymptotic 5/4 n^2)
     and direct block-orthogonal (c > 0 <-> 3*h0 < 2*(n//2)^2, asymptotic 7/6 n^2; explicitly
     confirming odd-n n=5, h0=3 fails 7/6 positivity), plus constructive GF(2) execution of BOTH
     diagonal extractors on random codim > n^2 subspaces (including h0 = 3 at n = 4 and h0 = 8
     at n = 6 where 7/6 collapses to c = 0 while 5/4 still extracts MM_1!).
  5. Front B2 — Arf-1 witness, homogeneous/rank-2 non-radical-free counterexamples
     (xy+xz+yz and xy+z), and 300-trial affine restriction-invariance verification checking
     BOTH full-rank (radical-free affine collapse in <= r) AND rank-drop (linear collapse in <= r)
     branches explicitly and reporting exact full-rank vs. rank-drop counts.
  6. Front B2 — Wall 30E: degree-4 quarter-weight dichotomy wall f_k = (a.b)(c.d) for k = 1, 2, 3
     and exhaustive 510/510 affine hyperplane sweep at k = 2.

Run with: python3 -W error -B verify_track30.py
"""

import math
import random


def gf2_rank(rows, ncols):
    """Exact rank over GF(2) of a list of integer bitmasks of width ncols."""
    basis = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def gf2_rref(mat):
    """Exact RREF over GF(2) for list-of-lists 0/1 matrix; returns (rref, pivot_cols)."""
    if not mat:
        return [], []
    m = [row[:] for row in mat]
    nrows, ncols = len(m), len(m[0])
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if m[i][c]:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        for i in range(nrows):
            if i != r and m[i][c]:
                m[i] = [m[i][j] ^ m[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    return m, pivots


def gf2_nullspace(mat, ncols):
    """Basis of right nullspace {x : mat * x = 0} over GF(2)."""
    rref, pivots = gf2_rref(mat)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            if rref[row_idx][fc]:
                vec[pc] = 1
        basis.append(vec)
    return basis


def gf2_mat_mul(A, B):
    p, k, q = len(A), len(B), len(B[0])
    out = [[0] * q for _ in range(p)]
    for i in range(p):
        for j in range(q):
            acc = 0
            for r in range(k):
                acc ^= (A[i][r] & B[r][j])
            out[i][j] = acc
    return out


def gf2_mat_add(A, B):
    return [[A[i][j] ^ B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def gf2_rank_01(mat):
    if not mat:
        return 0
    _, pivs = gf2_rref(mat)
    return len(pivs)


def popcount(x):
    return x.bit_count()


def dot_bits(a, b):
    return popcount(a & b) & 1


def anf_add(p1, p2):
    """Symmetric difference of sets of frozenset monomials over GF(2)."""
    return p1 ^ p2


def anf_mul(p1, p2):
    """Product of two GF(2) ANF polynomials (sets of frozenset monomials)."""
    out = set()
    for m1 in p1:
        for m2 in p2:
            m = m1 | m2
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def anf_span_dim(polys):
    """Exact GF(2) dimension of the linear span of a list of ANF polynomials."""
    monos = sorted({m for p in polys for m in p}, key=lambda m: (len(m), sorted(m)))
    if not monos:
        return 0
    idx = {m: i for i, m in enumerate(monos)}
    rows = []
    for p in polys:
        mask = 0
        for m in p:
            mask |= (1 << idx[m])
        if mask:
            rows.append(mask)
    return gf2_rank(rows, len(monos))


def verify_front_a_coset_dickson():
    print("[1/6] Front A — Coset Dickson cross-polar rank <= 2 & Aff * Pure_B rank <= 1...")
    rng = random.Random(20263001)
    # 1a-i. Exhaustive check over ALL 2^11 = 2048 tuples (q, Phi, l, h) on (d1, d2) = (2, 2).
    # Covers every cross-polar rank in {0, 1, 2} exhaustively without sampling bias.
    exh_accepted = {0: 0, 1: 0, 2: 0}
    for q_bit in range(2):
        for phi_bits in range(16):
            p00, p01, p10, p11 = (phi_bits & 1), ((phi_bits >> 1) & 1), ((phi_bits >> 2) & 1), ((phi_bits >> 3) & 1)
            for l_mask in range(4):
                for h_mask in range(16):
                    wt = 0
                    table = [[0] * 4 for _ in range(4)]
                    for x in range(4):
                        x0, x1 = x & 1, (x >> 1) & 1
                        qx = (q_bit & x0 & x1) ^ dot_bits(l_mask, x)
                        for y in range(4):
                            y0, y1 = y & 1, (y >> 1) & 1
                            cross = (p00 & x0 & y0) ^ (p01 & x0 & y1) ^ (p10 & x1 & y0) ^ (p11 & x1 & y1)
                            val = qx ^ cross ^ ((h_mask >> y) & 1)
                            table[x][y] = val
                            wt += val
                    if 4 * wt <= 16:
                        pf_rows = [
                            sum(((table[x][y] ^ table[x][0] ^ table[0][y] ^ table[0][0]) << y) for y in range(4))
                            for x in range(4)
                        ]
                        rk = gf2_rank(pf_rows, 4)
                        assert rk <= 2
                        exh_accepted[rk] += 1
    assert exh_accepted[0] > 0 and exh_accepted[1] > 0 and exh_accepted[2] > 0, (
        f"Exhaustive (2,2) failed to hit all ranks 0..2: {exh_accepted}"
    )

    # 1a-ii. Higher dimensions (3,3), (4,3), (3,4), (4,4):
    #   - Unrestricted random (q, Phi, l, h) verifying rk >= 3 is rejected by quarter-weight;
    #   - Arbitrary-degree pure-y h(y) (deg(h) >= 3) at rk=1 passing quarter-weight;
    #   - Half-rank-1 q(x) = u1*u2 with rk(Phi)=2 and coset-aligned vs perturbed h(y) testing rk=2 acceptance/rejection.
    accepted_by_rk = {0: 0, 1: 0, 2: 0}
    accepted_high_deg_h = 0
    rejected_high_rk = 0

    def check_instance(d1, d2, q_table, phi_row_masks, h_table):
        nonlocal rejected_high_rk
        n1, n2 = 1 << d1, 1 << d2
        table = [[0] * n2 for _ in range(n1)]
        wt = 0
        for x in range(n1):
            qx = q_table[x]
            xphi = 0
            for i in range(d1):
                if (x >> i) & 1:
                    xphi ^= phi_row_masks[i]
            for y in range(n2):
                val = qx ^ dot_bits(xphi, y) ^ h_table[y]
                table[x][y] = val
                wt += val
        pf_rows = []
        for x in range(n1):
            mask = 0
            for y in range(n2):
                if table[x][y] ^ table[x][0] ^ table[0][y] ^ table[0][0]:
                    mask |= (1 << y)
            pf_rows.append(mask)
        rk = gf2_rank(pf_rows, n2)
        if 4 * wt <= n1 * n2:
            assert rk <= 2, f"Coset Dickson violated: d1={d1}, d2={d2}, wt={wt}/{n1*n2}, rk={rk}"
            accepted_by_rk[rk] += 1
            return True, rk
        if rk >= 3:
            rejected_high_rk += 1
        return False, rk

    for d1, d2 in [(3, 3), (4, 3), (3, 4), (4, 4)]:
        n1, n2 = 1 << d1, 1 << d2
        # Pool 1: purely unrestricted random (q, Phi, l, h) -> exercises rk >= 3 rejections
        for _ in range(500):
            q_mat = [[rng.randint(0, 1) if j > i else 0 for j in range(d1)] for i in range(d1)]
            phi_row_masks = [rng.randrange(n2) for _ in range(d1)]
            lin_x = rng.randrange(n1)
            h_table = [rng.randint(0, 1) if rng.random() < 0.25 else 0 for _ in range(n2)]
            q_table = [
                dot_bits(lin_x, x) ^ sum(
                    1 for i in range(d1) if (x >> i) & 1
                    for j in range(i + 1, d1) if q_mat[i][j] and ((x >> j) & 1)
                ) % 2
                for x in range(n1)
            ]
            check_instance(d1, d2, q_table, phi_row_masks, h_table)

        # Pool 2: rank-1 cross-polar with genuine degree >= 3 pure-y h(y) vanishing on ker(Phi)
        for _ in range(100):
            u = rng.randrange(1, n1)
            v = rng.randrange(1, n2)
            phi_row_masks = [v if ((u >> i) & 1) else 0 for i in range(d1)]
            q_table = [0] * n1
            # h(y) = 0 whenever <v, y> = 0, arbitrary random bits (high degree) where <v, y> = 1
            h_table = [rng.randint(0, 1) if dot_bits(v, y) == 1 else 0 for y in range(n2)]
            # Verify h_table has algebraic degree >= 3 via Mobius transform over GF(2)^d2
            mob = h_table[:]
            for bit in range(d2):
                step = 1 << bit
                for m in range(n2):
                    if m & step:
                        mob[m] ^= mob[m ^ step]
            deg_h = max((m.bit_count() for m, c in enumerate(mob) if c), default=0)
            acc, rk = check_instance(d1, d2, q_table, phi_row_masks, h_table)
            assert acc and rk == 1
            if deg_h >= 3:
                accepted_high_deg_h += 1

        # Pool 3: rank-2 cross-polar (u1(x) + v1(y))(u2(x) + v2(y)) + optional perturbation in h(y)
        for _ in range(100):
            while True:
                u1, u2 = rng.randrange(1, n1), rng.randrange(1, n1)
                if u1 != u2:
                    break
            while True:
                v1, v2 = rng.randrange(1, n2), rng.randrange(1, n2)
                if v1 != v2:
                    break
            q_table = [dot_bits(u1, x) & dot_bits(u2, x) for x in range(n1)]
            phi_row_masks = [
                (v2 if ((u1 >> i) & 1) else 0) ^ (v1 if ((u2 >> i) & 1) else 0)
                for i in range(d1)
            ]
            # Exact coset-aligned h(y) = v1(y)*v2(y) gives wt = 1/4 and rk = 2; random flip pushes wt > 1/4
            h_table = [dot_bits(v1, y) & dot_bits(v2, y) for y in range(n2)]
            if rng.random() < 0.5:
                h_table[rng.randrange(n2)] ^= 1
            check_instance(d1, d2, q_table, phi_row_masks, h_table)

    assert accepted_by_rk[2] > 0, f"Higher-dim trials did not hit accepted rk=2: {accepted_by_rk}"
    assert accepted_high_deg_h > 0, "Did not test any accepted deg(h) >= 3 quarter-weight instances!"
    assert rejected_high_rk > 0, "Unrestricted pool did not produce any rk >= 3 instances!"

    # 1b. Coupled Lambda != 0 split: evaluate f(a, b) genuinely on p1(a1)=(a1,0), p2(b2)=(Lambda(b2),b2)
    coupled_checked = 0
    pureA_nonzero_seen = 0
    for _ in range(200):
        dA, dB = 3, 3
        nA, nB = 1 << dA, 1 << dB
        Lambda_cols = [rng.randrange(1, nA) for _ in range(dB)]

        def apply_Lambda(b):
            res = 0
            for j in range(dB):
                if (b >> j) & 1:
                    res ^= Lambda_cols[j]
            return res

        def cross_polar_rank_coupled(f_ab):
            rows = []
            for a1 in range(nA):
                mask = 0
                for b2 in range(nB):
                    lam = apply_Lambda(b2)
                    # Evaluate polarForm f_ab ((a1, 0), (lam, b2)) via 4 genuine (A, B) evaluations:
                    pf = (
                        f_ab(a1 ^ lam, b2)
                        ^ f_ab(a1, 0)
                        ^ f_ab(lam, b2)
                        ^ f_ab(0, 0)
                    )
                    if pf:
                        mask |= (1 << b2)
                rows.append(mask)
            return gf2_rank(rows, nB)

        h = [rng.randint(0, 1) for _ in range(nB)]
        assert cross_polar_rank_coupled(lambda a, b: h[b]) == 0

        # Positive control: pure-A cubic on the SAME coupled Lambda != 0 has nonzero cross-polar rank
        if cross_polar_rank_coupled(lambda a, _b: (a & 1) & ((a >> 1) & 1) & ((a >> 2) & 1)) > 0:
            pureA_nonzero_seen += 1

        c0 = rng.randint(0, 1)
        mA = rng.randrange(nA)
        mB = rng.randrange(nB)
        assert cross_polar_rank_coupled(
            lambda a, b: (c0 ^ dot_bits(mA, a) ^ dot_bits(mB, b)) & h[b]
        ) <= 1
        coupled_checked += 1

    assert pureA_nonzero_seen > 0, "Coupled positive control never triggered!"
    print(f"    PASS: exhaustive (2,2) quarter-weight rk={exh_accepted}; "
          f"higher-dim accepted rk={accepted_by_rk} (deg(h)>=3: {accepted_high_deg_h}, rejected rk>=3: {rejected_high_rk}); "
          f"{coupled_checked} coupled Lambda!=0 trials (Pure_B rk=0, Aff*Pure_B rk<=1, pure-A control={pureA_nonzero_seen}/200).")


def verify_pureB_separation_circuit():
    print("[2/6] Front A — Pure-B Separation Circuit (symbolic ANF cubicSpanDim = n^2, d_mix = 0)...")
    rng = random.Random(20263002)
    for n in [2, 3, 4]:
        M = n * n
        N = 2 * M
        mc_size = 2 * M + n * n * n

        def build_circuit_anfs(include_phase1=True):
            # Input wire polynomials x_0, ..., x_{N-1}
            wire_anfs = [{frozenset([k])} for k in range(N)]
            # Phase 1: 2*M gates computing b_t*b_{t+1} and b_t*b_{t+1}*b_{t+2} (mod M)
            for t in range(M):
                if include_phase1:
                    b0 = wire_anfs[M + t]
                    b1 = wire_anfs[M + (t + 1) % M]
                    b2 = wire_anfs[M + (t + 2) % M]
                    g_even = anf_mul(b0, b1)
                    g_odd = anf_mul(g_even, b2)
                else:
                    g_even = set()
                    g_odd = set()
                wire_anfs.append(g_even)
                wire_anfs.append(g_odd)
            # Phase 2: n^3 schoolbook products A[i, r] * B[r, j]
            for i in range(n):
                for j in range(n):
                    for r in range(n):
                        wire_anfs.append(anf_mul(wire_anfs[i * n + r], wire_anfs[M + r * n + j]))
            assert len(wire_anfs) == N + mc_size
            return wire_anfs

        wire_anfs = build_circuit_anfs(include_phase1=True)
        # Verify max degree of every wire is <= 3
        assert max((len(m) for p in wire_anfs for m in p), default=0) <= 3

        # Compute exact cubicSpanDim, mixedCubicSpanDimB, mixedCubicSpanDimA symbolically from wire ANFs!
        deg_gt2 = [{m for m in p if len(m) >= 3} for p in wire_anfs]
        mod_deg2_pureB = [{m for m in p if len(m) >= 3 and any(v < M for v in m)} for p in wire_anfs]
        mod_deg2_pureA = [{m for m in p if len(m) >= 3 and any(v >= M for v in m)} for p in wire_anfs]

        cubic_span_dim = anf_span_dim(deg_gt2)
        mixed_B = anf_span_dim(mod_deg2_pureB)
        mixed_A = anf_span_dim(mod_deg2_pureA)
        d_mix = min(mixed_B, mixed_A)

        assert cubic_span_dim == M, f"Expected cubicSpanDim={M} at n={n}, got {cubic_span_dim}"
        assert mixed_B == 0 and mixed_A == M and d_mix == 0
        assert n - math.isqrt(cubic_span_dim) == 0

        # Sensitivity test: zeroing Phase 1 must drop cubicSpanDim to 0 (confirming non-hardcoded check)
        zeroed_anfs = build_circuit_anfs(include_phase1=False)
        assert anf_span_dim([{m for m in p if len(m) >= 3} for p in zeroed_anfs]) == 0

        # Functional evaluation check against f2MM n
        def eval_circuit(x_bits):
            wires = list(x_bits)
            for t in range(M):
                g_even = wires[M + t] & wires[M + (t + 1) % M]
                g_odd = g_even & wires[M + (t + 2) % M]
                wires.append(g_even)
                wires.append(g_odd)
            for i in range(n):
                for j in range(n):
                    for r in range(n):
                        wires.append(wires[i * n + r] & wires[M + r * n + j])
            out = []
            for idx in range(M):
                acc = 0
                base = N + 2 * M + idx * n
                for r in range(n):
                    acc ^= wires[base + r]
                out.append(acc)
            return out

        if n == 2:
            for mask in range(1 << N):
                xb = [(mask >> k) & 1 for k in range(N)]
                A = [[xb[i * n + j] for j in range(n)] for i in range(n)]
                B = [[xb[M + i * n + j] for j in range(n)] for i in range(n)]
                C_ref = gf2_mat_mul(A, B)
                assert eval_circuit(xb) == [C_ref[i][j] for i in range(n) for j in range(n)]
        else:
            for _ in range(200):
                xb = [rng.randint(0, 1) for _ in range(N)]
                A = [[xb[i * n + j] for j in range(n)] for i in range(n)]
                B = [[xb[M + i * n + j] for j in range(n)] for i in range(n)]
                C_ref = gf2_mat_mul(A, B)
                assert eval_circuit(xb) == [C_ref[i][j] for i in range(n) for j in range(n)]

    print("    PASS: symbolic ANF verified n=2,3,4 (cubicSpanDim=n^2, mixedB=0, mixedA=n^2, d_mix=0; "
          "Phase-1 sensitivity check passed; functional f2MM 256/256 at n=2, 200/200 at n=3,4).")


def verify_front_a_walls():
    print("[3/6] Front A Rim Walls 30A, 30B, 30C (aligned with MMBeyondNSq/TightDeg4AndWalls.lean witnesses)...")
    nA = nB = 16
    # Wall 30A.1: exact Lean witness fA(a, b) = a0 * (a1 * a2 ^ a2 * a3) = a0 * a2 * (a1 ^ a3)
    def fA(a, _b):
        return ((a >> 0) & 1) & ((((a >> 1) & 1) & ((a >> 2) & 1)) ^ (((a >> 2) & 1) & ((a >> 3) & 1)))

    wt1 = sum(fA(a, b) for a in range(nA) for b in range(nB))
    assert wt1 == 32 and 4 * wt1 <= nA * nB
    rows1 = []
    for a1 in range(nA):
        mask = 0
        for b2 in range(nB):
            pf = fA(a1 ^ b2, b2) ^ fA(a1, 0) ^ fA(b2, b2) ^ fA(0, 0)
            if pf:
                mask |= (1 << b2)
        rows1.append(mask)
    rk1 = gf2_rank(rows1, nB)
    assert rk1 == 6, f"Expected exact rk=6 (>=6) for Wall 30A fA, got {rk1}"
    # Verify Lean's exact 6x6 identity submatrix xs=[1..6], ys=[6..1]
    xs_lean = [1, 2, 3, 4, 5, 6]
    ys_lean = [6, 5, 4, 3, 2, 1]
    for i, a1 in enumerate(xs_lean):
        for j, b2 in enumerate(ys_lean):
            pf = fA(a1 ^ b2, b2) ^ fA(a1, 0) ^ fA(b2, b2) ^ fA(0, 0)
            assert pf == (1 if i == j else 0)

    # Wall 30A.2: exact Lean witness fql(a, b) = (a0*a1 ^ a2*a3) * b0
    def fql(a, b):
        return ((((a >> 0) & 1) & ((a >> 1) & 1)) ^ (((a >> 2) & 1) & ((a >> 3) & 1))) & (b & 1)

    wt2 = sum(fql(a, b) for a in range(nA) for b in range(nB))
    assert wt2 == 48 and 4 * wt2 <= nA * nB
    rows2 = []
    for a1 in range(nA):
        mask = 0
        for b2 in range(nB):
            pf = fql(a1 ^ b2, b2) ^ fql(a1, 0) ^ fql(b2, b2) ^ fql(0, 0)
            if pf:
                mask |= (1 << b2)
        rows2.append(mask)
    rk2 = gf2_rank(rows2, nB)
    assert rk2 == 4, f"Expected exact rk=4 (>=4) for Wall 30A fql, got {rk2}"

    # Wall 30B: g_k(a, b) = (a0 ^ b0) * sum_{i=1}^k a_i b_i on GF(2)^{k+1} x GF(2)^{k+1}
    for k in [2, 3, 4]:
        dim = k + 1
        sz = 1 << dim

        def g_k(a, b):
            return ((a & 1) ^ (b & 1)) & dot_bits(a >> 1, b >> 1)

        wt = sum(g_k(a, b) for a in range(sz) for b in range(sz))
        assert wt == (1 << (2 * k)) - (1 << k)
        assert 4 * wt <= sz * sz
        # 1 coupled cut a0 = b0 kills g_k identically
        assert all(g_k(a, b) == 0 for a in range(sz) for b in range(sz) if (a & 1) == (b & 1))
        # Every nonzero uncoupled A-hyperplane and B-hyperplane leaves cross-polar rank >= k - 1
        min_rk_A = k + 10
        for L in range(1, sz):
            kerA = [a for a in range(sz) if dot_bits(L, a) == 0]
            rows = [sum((1 << b) for b in range(sz) if g_k(a, b)) for a in kerA]
            min_rk_A = min(min_rk_A, gf2_rank(rows, sz))
        min_rk_B = k + 10
        for L in range(1, sz):
            kerB = [b for b in range(sz) if dot_bits(L, b) == 0]
            rows = [sum((1 << j_idx) for j_idx, b in enumerate(kerB) if g_k(a, b)) for a in range(sz)]
            min_rk_B = min(min_rk_B, gf2_rank(rows, len(kerB)))
        assert min_rk_A >= k - 1 and min_rk_B >= k - 1

    # Wall 30C: h_k(a, b) = b0 * sum_{i=1}^k a_i b_i in Span(Aff_A * Quad_B)
    for k in [1, 2, 3, 4]:
        szA, szB = 1 << k, 1 << (k + 1)

        def h_k(a, b):
            return (b & 1) & dot_bits(a, b >> 1)

        wt = sum(h_k(a, b) for a in range(szA) for b in range(szB))
        assert 2 * wt == (1 << (2 * k)) - (1 << k) and 4 * wt <= szA * szB
        rows = [sum((1 << b) for b in range(szB) if h_k(a, b)) for a in range(szA)]
        assert gf2_rank(rows, szB) == k

    print("    PASS: Wall 30A (a0*a2*(a1+a3) wt=32/256 exact rk=6 + 6x6 ID; (a0*a1+a2*a3)*b0 wt=48/256 exact rk=4), "
          "Wall 30B (k=2,3,4 coupled=0, uncoupled>=k-1), Wall 30C (k=1..4 exact rk=k).")


def solve_row_filtration_gf2(n, d, k, p, W_basis):
    """Constructive GF(2) implementation of MMBeyondNSq.Proofs.rect_row_filtration_sharp."""
    dimW = len(W_basis)
    flat_W = [[M[i][j] for i in range(n) for j in range(d)] for M in W_basis]
    rref_W, pivs_W = gf2_rref(flat_W)
    S_bases = []
    for i in range(n):
        rows_i = [row[i * d:(i + 1) * d] for row, pc in zip(rref_W, pivs_W) if i * d <= pc < (i + 1) * d]
        S_bases.append(rows_i)

    cur_T = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    cur_d = d
    while cur_d > k:
        best_score = -1
        best_T = None
        for v_mask in range(1, 1 << cur_d):
            piv_bit = v_mask.bit_length() - 1
            pi_mat = [[0] * (cur_d - 1) for _ in range(cur_d)]
            col_idx = 0
            for j in range(cur_d):
                if j == piv_bit:
                    continue
                pi_mat[j][col_idx] = 1
                if (v_mask >> j) & 1:
                    pi_mat[piv_bit][col_idx] = 1
                col_idx += 1
            cand_T = gf2_mat_mul(cur_T, pi_mat)
            score = 0
            for i in range(n):
                if not S_bases[i]:
                    continue
                rk = gf2_rank_01(gf2_mat_mul(S_bases[i], cand_T))
                if rk >= k:
                    score += rk + 1 - k
            if score > best_score:
                best_score = score
                best_T = cand_T
        cur_T = best_T
        cur_d -= 1

    T = cur_T
    good_rows = [i for i in range(n) if S_bases[i] and gf2_rank_01(gf2_mat_mul(S_bases[i], T)) == k]
    assert len(good_rows) >= p, f"Filtration failed: got {len(good_rows)} < {p} good rows"
    chosen = good_rows[:p]
    P = [[1 if j == chosen[a] else 0 for j in range(n)] for a in range(p)]

    sys_mat = [[0] * dimW for _ in range(p * k)]
    for w_idx, M in enumerate(W_basis):
        PMT = gf2_mat_mul(gf2_mat_mul(P, M), T)
        for a in range(p):
            for b in range(k):
                sys_mat[a * k + b][w_idx] = PMT[a][b]

    basis_lifts = {}
    for a in range(p):
        for b in range(k):
            aug = [sys_mat[row][:] + [1 if row == a * k + b else 0] for row in range(p * k)]
            rref, pivs = gf2_rref(aug)
            assert dimW not in pivs
            coeffs = [0] * dimW
            for row_idx, pc in enumerate(pivs):
                coeffs[pc] = rref[row_idx][dimW]
            M_lift = [[0] * d for _ in range(n)]
            for w_idx, cv in enumerate(coeffs):
                if cv:
                    M_lift = gf2_mat_add(M_lift, W_basis[w_idx])
            expected = [[1 if (ii == a and jj == b) else 0 for jj in range(k)] for ii in range(p)]
            assert gf2_mat_mul(gf2_mat_mul(P, M_lift), T) == expected
            basis_lifts[(a, b)] = M_lift

    def Phi(X):
        res = [[0] * d for _ in range(n)]
        for a in range(p):
            for b in range(k):
                if X[a][b]:
                    res = gf2_mat_add(res, basis_lifts[(a, b)])
        return res

    return P, T, Phi


def solve_polarized_square_gf2(m, h0, V_pair_basis):
    """Constructive GF(2) implementation of MMBeyondNSq.Proofs.polarized_sharp_square_extraction on V <= Mat_m^2."""
    c = m - math.isqrt(h0)
    assert c >= 1
    D = math.isqrt(h0) + 1
    # Split V into V_A = {A : (A, 0) in V}, V_B = pi_B(V), and linear lift Lambda
    # Represent (A, B) as length 2*m^2 vector [flat(A) | flat(B)]
    mm = m * m
    # V_A = nullspace of projection onto B inside V
    B_cols = [[vec[mm + j] for vec in V_pair_basis] for j in range(mm)]
    ker_B_coeffs = gf2_nullspace(B_cols, len(V_pair_basis))
    VA_basis = []
    for coeff in ker_B_coeffs:
        A_flat = [0] * mm
        for idx_v, bit in enumerate(coeff):
            if bit:
                for t in range(mm):
                    A_flat[t] ^= V_pair_basis[idx_v][t]
        VA_basis.append([[A_flat[i * m + j] for j in range(m)] for i in range(m)])
    # V_B basis + paired lifts (A_lift, B_vec)
    VB_rows = [vec[mm:] for vec in V_pair_basis]
    rref_B, pivs_B = gf2_rref(VB_rows)
    # Track pivot pairs by running RREF on [flat(B) | flat(A)]:
    # pivots with pc < mm form a basis of V_B = pi_B(V) together with lifts A_flat;
    # pivots with pc >= mm lie in V_A x {0}.
    BA_rows = [vec[mm:] + vec[:mm] for vec in V_pair_basis]
    rref_BA, pivs_BA = gf2_rref(BA_rows)
    VB_basis = []
    VB_lifts = []
    VB_pivs = []
    VB_rref_rows = []
    for row_idx, pc in enumerate(pivs_BA):
        if pc < mm:
            B_flat = rref_BA[row_idx][:mm]
            A_flat = rref_BA[row_idx][mm:]
            VB_basis.append([[B_flat[i * m + j] for j in range(m)] for i in range(m)])
            VB_lifts.append([[A_flat[i * m + j] for j in range(m)] for i in range(m)])
            VB_pivs.append(pc)
            VB_rref_rows.append(B_flat)
    hA = mm - len(VA_basis)
    hB = mm - len(VB_basis)
    assert hA + hB <= h0

    def lift_Lambda(B_mat):
        b_flat = [B_mat[i][j] for i in range(m) for j in range(m)]
        A_res = [[0] * m for _ in range(m)]
        for idx_b, pc in enumerate(VB_pivs):
            if b_flat[pc]:
                A_res = gf2_mat_add(A_res, VB_lifts[idx_b])
        return A_res

    a = hA // D
    w = m - a
    P0, T, PhiA_w = solve_row_filtration_gf2(m, m, w, c, VA_basis)
    # W_C = {C in Mat_{w x m} : T * C in V_B}
    VB_constraints = gf2_nullspace(VB_rref_rows, mm)
    WC_constraints = []
    for L in VB_constraints:
        eq = [0] * (w * m)
        for idx_w in range(w):
            for j in range(m):
                acc = 0
                for i in range(m):
                    acc ^= (L[i * m + j] & T[i][idx_w])
                eq[idx_w * m + j] = acc
        WC_constraints.append(eq)
    WC_flat = gf2_nullspace(WC_constraints, w * m)
    WCT_basis = [[[vec[j * m + i] for j in range(w)] for i in range(m)] for vec in WC_flat]
    QT, MLT, PsiCT = solve_row_filtration_gf2(m, w, c, c, WCT_basis)
    Q0 = [[QT[j][i] for j in range(c)] for i in range(m)]
    M_left = [[MLT[j][i] for j in range(w)] for i in range(c)]

    def PhiA(X):
        return PhiA_w(gf2_mat_mul(X, M_left))

    def PhiB(Y):
        YT = [[Y[j][i] for j in range(c)] for i in range(c)]
        Z = PsiCT(YT)
        C_mat = [[Z[j][i] for j in range(m)] for i in range(w)]
        return gf2_mat_mul(T, C_mat)

    return P0, Q0, PhiA, PhiB, lift_Lambda


def verify_front_b1_asymmetric_and_coupled_diagonal():
    print("[4/6] Front B1 — Asymmetric (h_A, h_B), Wall 30D, Off-Diag (5/4 n^2) & Block-Orth (7/6 n^2)...")
    # 4a. Asymmetric floor-quotient threshold
    for n in range(2, 13):
        for c in range(1, n + 1):
            D = n - c + 1
            max_sum = -1
            for hA in range(n * n + 1):
                if hA // D >= D:
                    break
                hB_max = min(n * n, (D - 1 - (hA // D)) * D + (D - 1))
                max_sum = max(max_sum, hA + hB_max)
            assert max_sum == D * D + D - 2
            if c == 1 and n >= 3:
                assert max_sum == n * n + n - 2 > n * n

    # 4b. Wall 30D Parts 1 & 2 (plus noting char-2 nilpotent + I has codim one smaller for anticommutator)
    for n in [2, 4, 6]:
        r = n // 2
        assert (n - r) * n == r * n == (n * n) // 2
        VA_basis = [[[1 if (ii == i and jj == j) else 0 for jj in range(n)] for ii in range(n)]
                    for i in range(n) for j in range(r)]
        VB_basis = [[[1 if (ii == i and jj == j) else 0 for jj in range(n)] for ii in range(n)]
                    for i in range(r, n) for j in range(n)]
        Unil_basis = [[[1 if (ii == i and jj == j) else 0 for jj in range(n)] for ii in range(n)]
                      for i in range(r) for j in range(r, n)]
        zero_mat = [[0] * n for _ in range(n)]
        for A in VA_basis:
            for B in VB_basis:
                assert gf2_mat_mul(A, B) == zero_mat
        for A1 in Unil_basis:
            for A2 in Unil_basis:
                assert gf2_mat_mul(A1, A2) == zero_mat

    # 4c. EXACT finite-n positivity equivalences (NO silent skipping!)
    # Explicitly confirm odd-n counterexample to naive "h0 < n^2 / 6": at n = 5, h0 = 3 < 25/6 = 4.167 yet c = 0!
    assert 3 * 6 < 5 * 5 and (5 // 2 - math.isqrt((3 * 3) // 2)) == 0
    for n in range(2, 41):
        m = n // 2
        s = n - m
        for h0 in range(n * n + 1):
            # Off-diagonal (5/4 n^2) exact positivity: c_off > 0 <-> h0 < m^2
            c_off = m - math.isqrt(h0)
            assert (c_off > 0) == (h0 < m * m), f"Off-diag positivity mismatch at n={n}, h0={h0}"
            # Direct block-orthogonal (7/6 n^2) exact positivity: c_dir > 0 <-> 3*h0 < 2*m^2
            c_dir = m - math.isqrt((3 * h0) // 2)
            assert (c_dir > 0) == (3 * h0 < 2 * m * m), f"Direct positivity mismatch at n={n}, h0={h0}"
            if c_dir > 0:
                D = math.isqrt((3 * h0) // 2) + 1
                a = h0 // D
                w = s - a
                assert 1 <= c_dir <= w <= s
                assert h0 < (m - c_dir + 1) * (s - w + 1)
                assert h0 < (n - c_dir + 1) * (w - c_dir + 1)

    # 4d. Constructive GF(2) execution of Off-Diagonal Extraction (5/4 n^2) on random U <= Mat_n(GF(2)),
    # INCLUDING (n=4, h0=3) and (n=6, h0=8) where 7/6 collapses to c = 0 while 5/4 extracts MM_1!
    rng = random.Random(20263004)
    offdiag_cases = [(4, 1), (4, 2), (4, 3), (5, 3), (6, 5), (6, 8)]
    for n, h0 in offdiag_cases:
        m = n // 2
        c = m - math.isqrt(h0)
        assert c >= 1
        while True:
            constraints = [[rng.randint(0, 1) for _ in range(n * n)] for _ in range(h0)]
            if gf2_rank_01(constraints) == h0:
                break

        def in_U(M):
            v = [M[i][j] for i in range(n) for j in range(n)]
            return all((sum(row[t] & v[t] for t in range(n * n)) & 1) == 0 for row in constraints)

        def J_embed(A, B):
            out = [[0] * n for _ in range(n)]
            for i in range(m):
                for j in range(m):
                    out[i][m + j] = A[i][j]
                    out[m + i][j] = B[i][j]
            return out

        # Pull back constraints along J : Mat_m^2 -> Mat_n
        V_constraints = []
        for L in constraints:
            eq = [0] * (2 * m * m)
            for i in range(m):
                for j in range(m):
                    eq[i * m + j] = L[i * n + (m + j)]
                    eq[m * m + i * m + j] = L[(m + i) * n + j]
            V_constraints.append(eq)
        V_pair_basis = gf2_nullspace(V_constraints, 2 * m * m)
        P0, Q0, PhiA, PhiB, lift_Lambda = solve_polarized_square_gf2(m, h0, V_pair_basis)
        P = [[P0[i][k] if k < m else 0 for k in range(n)] for i in range(c)]
        Q = [[Q0[k][j] if k < m else 0 for j in range(c)] for k in range(n)]
        zero_m = [[0] * m for _ in range(m)]
        for a1 in range(c):
            for b1 in range(c):
                X = [[1 if (ii == a1 and jj == b1) else 0 for jj in range(c)] for ii in range(c)]
                A1 = J_embed(PhiA(X), zero_m)
                assert in_U(A1)
                for c1 in range(c):
                    for d1 in range(c):
                        Y = [[1 if (ii == c1 and jj == d1) else 0 for jj in range(c)] for ii in range(c)]
                        BY = PhiB(Y)
                        A2 = J_embed(lift_Lambda(BY), BY)
                        assert in_U(A2)
                        anti = gf2_mat_add(gf2_mat_mul(A1, A2), gf2_mat_mul(A2, A1))
                        assert gf2_mat_mul(gf2_mat_mul(P, anti), Q) == gf2_mat_mul(X, Y)

    # 4e. Constructive GF(2) execution of companion Direct Block-Orthogonal Extraction (7/6 n^2)
    direct_cases = [(4, 1), (4, 2), (6, 3), (6, 5)]
    for n, h0 in direct_cases:
        r, s = n // 2, n - n // 2
        c = r - math.isqrt((3 * h0) // 2)
        D = math.isqrt((3 * h0) // 2) + 1
        a = h0 // D
        w = s - a
        assert c >= 1
        while True:
            constraints = [[rng.randint(0, 1) for _ in range(n * n)] for _ in range(h0)]
            if gf2_rank_01(constraints) == h0:
                break
        U_flat = gf2_nullspace(constraints, n * n)
        U_mats = [[[vec[i * n + j] for j in range(n)] for i in range(n)] for vec in U_flat]

        def in_U_dir(M):
            v = [M[i][j] for i in range(n) for j in range(n)]
            return all((sum(row[t] & v[t] for t in range(n * n)) & 1) == 0 for row in constraints)

        UR_flat = [[M[i][r + j] for i in range(r) for j in range(s)] for M in U_mats]
        rref_UR, pivs_UR = gf2_rref(UR_flat)
        UR_basis = [[[row[i * s + j] for j in range(s)] for i in range(r)] for row in rref_UR[:len(pivs_UR)]]
        P0, T0, Phi0 = solve_row_filtration_gf2(r, s, w, c, UR_basis)
        proj_mat = [[U_mats[u_idx][i][r + j] for u_idx in range(len(U_mats))] for i in range(r) for j in range(s)]
        PhiA_lifts = {}
        for i in range(c):
            for j in range(w):
                Eij = [[1 if (ii == i and jj == j) else 0 for jj in range(w)] for ii in range(c)]
                target = Phi0(Eij)
                rhs = [target[ii][jj] for ii in range(r) for jj in range(s)]
                aug = [proj_mat[row][:] + [rhs[row]] for row in range(r * s)]
                rref_l, pivs_l = gf2_rref(aug)
                assert len(U_mats) not in pivs_l
                coeffs = [0] * len(U_mats)
                for row_idx, pc in enumerate(pivs_l):
                    coeffs[pc] = rref_l[row_idx][len(U_mats)]
                M_lift = [[0] * n for _ in range(n)]
                for u_idx, cv in enumerate(coeffs):
                    if cv:
                        M_lift = gf2_mat_add(M_lift, U_mats[u_idx])
                assert in_U_dir(M_lift)
                PhiA_lifts[(i, j)] = M_lift

        def Phi_A(X):
            res = [[0] * n for _ in range(n)]
            for i in range(c):
                for j in range(w):
                    if X[i][j]:
                        res = gf2_mat_add(res, PhiA_lifts[(i, j)])
            return res

        P = [[P0[i][k] if k < r else 0 for k in range(n)] for i in range(c)]
        T = [[T0[k - r][j] if k >= r else 0 for j in range(w)] for k in range(n)]
        assert gf2_mat_mul(P, T) == [[0] * w for _ in range(c)]
        WC_constraints = []
        for L in constraints:
            eq = [0] * (w * n)
            for idx_w in range(w):
                for j in range(n):
                    acc = 0
                    for i in range(n):
                        acc ^= (L[i * n + j] & T[i][idx_w])
                    eq[idx_w * n + j] = acc
            WC_constraints.append(eq)
        WC_flat = gf2_nullspace(WC_constraints, w * n)
        WCT_basis = [[[vec[j * n + i] for j in range(w)] for i in range(n)] for vec in WC_flat]
        QT, MLT, PsiCT = solve_row_filtration_gf2(n, w, c, c, WCT_basis)
        Q = [[QT[j][i] for j in range(c)] for i in range(n)]
        M_left = [[MLT[j][i] for j in range(w)] for i in range(c)]

        def Psi_C(Y):
            YT = [[Y[j][i] for j in range(c)] for i in range(c)]
            Z = PsiCT(YT)
            return [[Z[j][i] for j in range(n)] for i in range(w)]

        for a1 in range(c):
            for b1 in range(c):
                X = [[1 if (ii == a1 and jj == b1) else 0 for jj in range(c)] for ii in range(c)]
                A1 = Phi_A(gf2_mat_mul(X, M_left))
                assert in_U_dir(A1)
                for c1 in range(c):
                    for d1 in range(c):
                        Y = [[1 if (ii == c1 and jj == d1) else 0 for jj in range(c)] for ii in range(c)]
                        A2 = gf2_mat_mul(T, Psi_C(Y))
                        assert in_U_dir(A2)
                        anti = gf2_mat_add(gf2_mat_mul(A1, A2), gf2_mat_mul(A2, A1))
                        assert gf2_mat_mul(gf2_mat_mul(P, anti), Q) == gf2_mat_mul(X, Y)

    print(f"    PASS: exact finite-n positivity for n=2..40 (incl. n=5,h0=3 odd-n check), Wall 30D, "
          f"{len(offdiag_cases)} constructive 5/4 off-diag instances (incl. (4,3),(5,3),(6,8)), "
          f"and {len(direct_cases)} constructive 7/6 direct instances.")


def verify_front_b2_arf_affine_collapse():
    print("[5/6] Front B2 — Arf-1 Affine Collapse, Non-Radical-Free Counterexamples, & Restriction Invariance...")
    # 5a. Explicit Arf-1 witness q(u, v) = u*v ^ u ^ v on GF(2)^2 (r = 1, radical-free!)
    def q_arf1(x):
        u, v = x & 1, (x >> 1) & 1
        return (u & v) ^ u ^ v

    for v_nz in [1, 2, 3]:
        assert q_arf1(0) != q_arf1(v_nz)
    assert q_arf1(0 ^ 1) == q_arf1(2 ^ 1) == 1

    # 5b. Explicit non-radical-free counterexamples (homogeneous xy+xz+yz and rank-2 xy+z):
    # NEITHER is radical-free, and NEITHER becomes constant on ANY codim-1 affine subspace!
    def has_codim1_const_affine(fn, d):
        sz = 1 << d
        for L in range(1, sz):
            ker = [x for x in range(sz) if dot_bits(L, x) == 0]
            s1 = next(x for x in range(1, sz) if dot_bits(L, x) == 1)
            for s in [0, s1]:
                vals = {fn(x ^ s) for x in ker}
                if len(vals) == 1:
                    return True
        return False

    q_hom = lambda x: ((x & 1) & ((x >> 1) & 1)) ^ ((x & 1) & ((x >> 2) & 1)) ^ (((x >> 1) & 1) & ((x >> 2) & 1))
    q_rk2_lin = lambda x: ((x & 1) & ((x >> 1) & 1)) ^ ((x >> 2) & 1)
    assert q_hom(0b111) == 1 != q_hom(0) and not has_codim1_const_affine(q_hom, 3)
    assert q_rk2_lin(0b100) == 1 != q_rk2_lin(0) and not has_codim1_const_affine(q_rk2_lin, 3)

    # 5c. Stress-test tight_symp_half_rank_affine_collapse across 300 random affine restrictions:
    # Check BOTH full-rank (radical-freeness preserved -> affine collapse in <= r) AND
    # rank-drop (rk_BV <= 2*(r-1) -> linear collapse in <= (r-1)+1 = r) explicitly!
    rng = random.Random(20263005)
    full_rank_cnt = 0
    rank_drop_cnt = 0
    rank_drop_lost_rf = 0
    arf0_cnt = 0
    arf1_cnt = 0
    for d in [4, 5, 6]:
        sz = 1 << d
        for _ in range(100):
            r = rng.randint(1, d // 2)
            while True:
                M = [[rng.randint(0, 1) for _ in range(d)] for _ in range(d)]
                if gf2_rank_01(M) == d:
                    break
            arf = rng.randint(0, 1)
            c0 = rng.randint(0, 1)
            arf0_cnt += (arf == 0)
            arf1_cnt += (arf == 1)

            def eval_q(x):
                y = [0] * d
                for i in range(d):
                    acc = 0
                    for j in range(d):
                        acc ^= (M[i][j] & ((x >> j) & 1))
                    y[i] = acc
                val = c0
                for i in range(r):
                    val ^= (y[2 * i] & y[2 * i + 1])
                if arf:
                    val ^= (y[0] ^ y[1])
                return val

            k_sub = rng.randint(2, d)
            while True:
                V_basis = [rng.randrange(1, sz) for _ in range(k_sub)]
                if gf2_rank(V_basis, d) == k_sub:
                    break
            s0 = rng.randrange(sz)
            BV = [
                [
                    eval_q(V_basis[i] ^ V_basis[j] ^ s0) ^ eval_q(V_basis[i] ^ s0)
                    ^ eval_q(V_basis[j] ^ s0) ^ eval_q(s0)
                    for j in range(k_sub)
                ]
                for i in range(k_sub)
            ]
            rk_BV = gf2_rank_01(BV)
            assert rk_BV % 2 == 0 and rk_BV <= 2 * r

            # Build maximal isotropic subspace I of dim = k_sub - rk_BV // 2 containing ker(BV)
            ker_BV = gf2_nullspace(BV, k_sub)
            iso = list(ker_BV)
            for mask in range(1, 1 << k_sub):
                if len(iso) == k_sub - rk_BV // 2:
                    break
                vec = [(mask >> i) & 1 for i in range(k_sub)]
                ok = True
                for u in iso:
                    ip = 0
                    for a_i in range(k_sub):
                        if vec[a_i]:
                            for b_i in range(k_sub):
                                if u[b_i]:
                                    ip ^= BV[a_i][b_i]
                    if ip:
                        ok = False
                        break
                if ok and gf2_rank_01(iso + [vec]) > len(iso):
                    iso.append(vec)
            assert len(iso) == k_sub - rk_BV // 2

            def coeff_to_vec(u):
                z = 0
                for idx_b, bit in enumerate(u):
                    if bit:
                        z ^= V_basis[idx_b]
                return z

            iso_vecs = [coeff_to_vec(u) for u in iso]
            is_rf_on_V = all(eval_q(coeff_to_vec(kv) ^ s0) == eval_q(s0) for kv in ker_BV)

            if rk_BV == 2 * r:
                full_rank_cnt += 1
                assert is_rf_on_V, "Radical-freeness MUST be preserved when rk_BV == 2*r!"
                # Find affine shift sV in V making q(. + sV + s0) constant on I (codim = r)
                found_shift = False
                for smask in range(1 << k_sub):
                    sV = coeff_to_vec([(smask >> i) & 1 for i in range(k_sub)])
                    base_val = eval_q(sV ^ s0)
                    if all(eval_q(z ^ sV ^ s0) == base_val for z in iso_vecs):
                        found_shift = True
                        break
                assert found_shift, "Radical-free affine collapse failed on full-rank branch!"
            else:
                rank_drop_cnt += 1
                if not is_rf_on_V:
                    rank_drop_lost_rf += 1
                assert rk_BV <= 2 * (r - 1)
                # On isotropic I, g(z) = q(z + s0) is affine: L(z) + g(0); ker(L) inside I has codim <= rk_BV//2 + 1 <= r!
                g0 = eval_q(s0)
                L_row = [eval_q(z ^ s0) ^ g0 for z in iso_vecs]
                # Kernel of L inside I (represented in iso coordinates)
                kerL_iso = gf2_nullspace([L_row], len(iso))
                codim_K = k_sub - len(kerL_iso)
                assert codim_K <= (rk_BV // 2) + 1 <= r
                for u_iso in kerL_iso:
                    z = 0
                    for idx_i, bit in enumerate(u_iso):
                        if bit:
                            z ^= iso_vecs[idx_i]
                    assert eval_q(z ^ s0) == g0

    assert full_rank_cnt > 0 and rank_drop_cnt > 0 and rank_drop_lost_rf > 0
    print(f"    PASS: Arf-1 witness + non-radical-free counterexamples (xy+xz+yz, xy+z) verified; "
          f"300/300 affine restrictions ({arf0_cnt} Arf-0, {arf1_cnt} Arf-1; "
          f"{full_rank_cnt} full-rank [100% radical-free + affine collapse <= r], "
          f"{rank_drop_cnt} rank-drop [{rank_drop_lost_rf} lost radical-freeness, 100% linear collapse <= r]).")


def verify_wall_30e_deg4():
    print("[6/6] Front B2 — Wall 30E: Degree-4 Quarter-Weight Dichotomy Wall f_k = (a.b)(c.d)...")
    for k in [1, 2, 3]:
        half = ((1 << (2 * k)) - (1 << k)) // 2
        wt_expected = half * half
        total = 1 << (4 * k)
        assert 4 * wt_expected < total

        sz_half = 1 << (2 * k)
        mask_k = (1 << k) - 1
        dp_table = [dot_bits(u & mask_k, u >> k) for u in range(sz_half)]
        assert sum(dp_table) == half and sum(dp_table) ** 2 == wt_expected

        def eval_fk(p):
            u = p & ((1 << (2 * k)) - 1)
            v = p >> (2 * k)
            return dp_table[u] & dp_table[v]

        xs = [(1 << i) | (1 << (2 * k + j)) for i in range(k) for j in range(k)]
        ys = [(1 << (k + i)) | (1 << (3 * k + j)) for i in range(k) for j in range(k)]
        submat = [
            [eval_fk(x ^ y) ^ eval_fk(x) ^ eval_fk(y) ^ eval_fk(0) for y in ys]
            for x in xs
        ]
        for idx1 in range(k * k):
            for idx2 in range(k * k):
                assert submat[idx1][idx2] == (1 if idx1 == idx2 else 0)
        assert gf2_rank_01(submat) == k * k

    # Exhaustive hyperplane sweep at k = 2 (510 affine hyperplanes)
    k = 2
    sz = 1 << (4 * k)
    mask_k = (1 << k) - 1
    dp2 = [dot_bits(u & mask_k, u >> k) for u in range(1 << (2 * k))]
    fk2 = [dp2[p & 15] & dp2[p >> 4] for p in range(sz)]
    assert sum(fk2) == 36
    dropped = 0
    for L in range(1, sz):
        ker_basis = gf2_nullspace([[(L >> j) & 1 for j in range(8)]], 8)
        basis_ints = [sum(bit << j for j, bit in enumerate(vec)) for vec in ker_basis]
        s1 = next(x for x in range(1, sz) if dot_bits(L, x) == 1)
        for s in [0, s1]:
            anf = [0] * 128
            for z in range(128):
                pt = s
                for b in range(7):
                    if (z >> b) & 1:
                        pt ^= basis_ints[b]
                anf[z] = fk2[pt]
            for b in range(7):
                step = 1 << b
                for z in range(128):
                    if z & step:
                        anf[z] ^= anf[z ^ step]
            if max((popcount(z) for z in range(128) if anf[z]), default=0) <= 3:
                dropped += 1
    assert dropped == 0
    print("    PASS: Wall 30E verified for k=1,2,3 (wt = 1/16, 36/256, 784/4096; exact k^2 x k^2 ID submatrix); "
          "0/510 affine hyperplanes drop f_2 to deg <= 3.")


def main():
    verify_front_a_coset_dickson()
    verify_pureB_separation_circuit()
    verify_front_a_walls()
    verify_front_b1_asymmetric_and_coupled_diagonal()
    verify_front_b2_arf_affine_collapse()
    verify_wall_30e_deg4()
    print("\nALL 6 TRACK 30 VERIFICATION SUITES PASSED WITH ZERO ERRORS AND ZERO WARNINGS.")


if __name__ == "__main__":
    main()
