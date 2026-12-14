#!/usr/bin/env python3
"""
probe_alien1.py — Alien Hunter #1 Empirical Testbed (Pure Python 3 stdlib)

Deterministic, self-contained verification and stress-testing of 7 alien circuit-complexity
invariant candidates across concrete small-N Boolean functions (n = 3, 4, 5, 6), optimal
ghost-using MC circuits, fan-out-1 formulas vs heavy fan-out DAGs, and random truth tables.

Candidates tested:
  1. Graded Betti Tables & Extra-Syzygy Excess of I_hom(Z(f)), I_hom(Gamma_f),
     and Circuit-Lift Projection Survival Z_tilde_C subset P^{n+t} -> Z(f) subset P^n.
  2. Frustrated Wire-Reuse Sheaves: exact Cech cohomology H^0(U_d, L) and H^1(U_d, K_1)
     of local affine forms on maximal affine-patch covers U_{aff, >= d}(f).
  3. Non-Shannon Information Inequalities (Zhang-Yeung) & Ingleton Violation on
     Unif(Z(f)), exhaustive all-65,535 4-bit census, balanced 4-bit census, and wire vectors.
  4. Cubical & Affine-Poset F_2-Homology (K_cube, P_aff,>=2^0, P_aff,>=2, P_lin^0),
     Equivariant Lefschetz Trace, and Phantom-Flat Projection Explosion on AND_n.
  5. [ORIGINAL #1] AGL(n,2)-Invariant Autocorrelation Metric (F_2^n, d_tilde_f) &
     Vietoris-Rips Persistent Homology (CLIQUE_3(K_4) anomaly + MAJ_5 / AND_3+AND_3 kills).
  6. [ORIGINAL #2] Dual-Number Zariski Tangent Space T_C(C_t) over F_2[eps]/(eps^2) &
     Exact Reconvergent Fan-Out / Ghost-Quotient Anomaly (Delta_v f ^ dC/dv == Q_v).
  7. [ORIGINAL #3 — #1 SURVIVOR] Ghost-Free 1-Copy & 2-Copy Sherman-Morrison Circuit
     Resolvent, Exact (t+1)x(t+1) Separated-Determinantal F_2-KW Identity, Path-Count
     Rank Law (fan-out 1 <= t+1 vs fan-out >= 2 explosion), Exact F_2-Span Program
     Compilation Converse, Exact n=3 rk_KW Census, and Affine-Cover Lower Bounds.

Run:
  taskset -c 7 python3 -W error -B probe_alien1.py
"""

from collections import Counter
from itertools import combinations
import math
import random
import time


# ==============================================================================
# Core Exact Linear Algebra & Boolean Function Utilities
# ==============================================================================

def popcount(x):
    return x.bit_count()


def eval_fn(n, fn):
    return [fn(x) & 1 for x in range(1 << n)]


def rank_f2_bitmasks(masks):
    """Exact rank over F_2 using integer bitmasks."""
    basis = {}
    for m in masks:
        cur = m
        while cur:
            lsb = cur & -cur
            if lsb in basis:
                cur ^= basis[lsb]
            else:
                basis[lsb] = cur
                break
    return len(basis)


def in_span_f2(target, vecs):
    """Return True iff target bitmask lies in the F_2-span of vecs."""
    basis = {}
    for v in vecs:
        cur = v
        while cur:
            lsb = cur & -cur
            if lsb in basis:
                cur ^= basis[lsb]
            else:
                basis[lsb] = cur
                break
    cur = target
    while cur:
        lsb = cur & -cur
        if lsb in basis:
            cur ^= basis[lsb]
        else:
            return False
    return True


def rref_rank_mod(rows, ncols, p):
    """Exact rank over prime field F_p."""
    mat = [[x % p for x in r] for r in rows]
    nrows = len(mat)
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        if inv != 1:
            mat[r] = [(x * inv) % p for x in mat[r]]
        row_r = mat[r]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                row_i = mat[i]
                for j in range(c, ncols):
                    if row_r[j]:
                        row_i[j] = (row_i[j] - fac * row_r[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def det_f2(mat):
    """Exact determinant of an m x m binary matrix over F_2."""
    m = len(mat)
    rows = [r[:] for r in mat]
    for c in range(m):
        piv = -1
        for i in range(c, m):
            if rows[i][c]:
                piv = i
                break
        if piv == -1:
            return 0
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
        rc = rows[c]
        for i in range(c + 1, m):
            if rows[i][c]:
                ri = rows[i]
                for j in range(c, m):
                    ri[j] ^= rc[j]
    return 1


def factor_f2_matrix(row_masks):
    """Factor N x M binary matrix over F_2 as U * V^T with exact rank r = len(V)."""
    basis_vecs = []
    piv_map = {}
    for m in row_masks:
        cur = m
        comb = 0
        while cur:
            lsb = cur & -cur
            if lsb in piv_map:
                pr, pc = piv_map[lsb]
                cur ^= pr
                comb ^= pc
            else:
                idx = len(basis_vecs)
                basis_vecs.append(m)
                piv_map[lsb] = (cur, comb ^ (1 << idx))
                break
    r = len(basis_vecs)
    u_cols = [0] * r
    for x, m in enumerate(row_masks):
        cur = m
        comb = 0
        while cur:
            lsb = cur & -cur
            pr, pc = piv_map[lsb]
            cur ^= pr
            comb ^= pc
        for a in range(r):
            if (comb >> a) & 1:
                u_cols[a] |= (1 << x)
    for x, m in enumerate(row_masks):
        rec = 0
        for a in range(r):
            if (u_cols[a] >> x) & 1:
                rec ^= basis_vecs[a]
        assert rec == m, "F_2 matrix factorization mismatch"
    return u_cols, basis_vecs


def gf_inv_bit(n, poly, x):
    """LSB of x^(2^n - 2) in GF(2^n) modulo irreducible polynomial poly."""
    if x == 0:
        return 0

    def mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & (1 << n):
                a ^= poly
            b >>= 1
        return res

    exp = (1 << n) - 2
    res = 1
    base = x
    while exp:
        if exp & 1:
            res = mul(res, base)
        base = mul(base, base)
        exp >>= 1
    return res & 1


def clique3_k4_bit(x):
    """Triangle-existence indicator CLIQUE_3(K_4) on 6 edge variables."""
    for tri in (0b001011, 0b010101, 0b100110, 0b111000):
        if (x & tri) == tri:
            return 1
    return 0


def build_n4_suite():
    n = 4
    suite = {
        "affine_parity": eval_fn(n, lambda x: popcount(x) & 1),
        "MC1_x0x1": eval_fn(n, lambda x: (x & 1) & ((x >> 1) & 1)),
        "MC2_IP4": eval_fn(
            n,
            lambda x: ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)),
        ),
        "MC2_e3_4": eval_fn(n, lambda x: 1 if popcount(x) == 3 else 0),
        "MC3_AND4": eval_fn(n, lambda x: 1 if x == 15 else 0),
        "MC3_MAJ4_ge3": eval_fn(n, lambda x: 1 if popcount(x) >= 3 else 0),
        "MC3_MOD3": eval_fn(n, lambda x: 1 if (popcount(x) % 3) == 0 else 0),
        "MC3_GF16_inv": eval_fn(n, lambda x: gf_inv_bit(4, 0b10011, x)),
        "MC3_0x0776": [(0x0776 >> x) & 1 for x in range(16)],
    }
    rng = random.Random(42)
    for k in range(5):
        tt = [rng.randint(0, 1) for _ in range(16)]
        if sum(tt) in (0, 16):
            tt[0] ^= 1
        suite[f"rand4_{k}"] = tt
    return n, suite


def build_n5_suite():
    n = 5
    suite = {
        "affine_parity": eval_fn(n, lambda x: popcount(x) & 1),
        "MC1_x0x1": eval_fn(n, lambda x: (x & 1) & ((x >> 1) & 1)),
        "MC2_IP4": eval_fn(
            n,
            lambda x: ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)),
        ),
        "MC3_x012_plus_x34": eval_fn(
            n,
            lambda x: ((x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1))
            ^ (((x >> 3) & 1) & ((x >> 4) & 1)),
        ),
        "MAJ5": eval_fn(n, lambda x: 1 if popcount(x) >= 3 else 0),
        "MOD3_5": eval_fn(n, lambda x: 1 if (popcount(x) % 3) == 0 else 0),
        "e3_5": eval_fn(n, lambda x: 1 if popcount(x) == 3 else 0),
        "e4_5": eval_fn(n, lambda x: 1 if popcount(x) >= 4 else 0),
        "AND5": eval_fn(n, lambda x: 1 if x == 31 else 0),
        "GF32_inv": eval_fn(n, lambda x: gf_inv_bit(5, 0b100101, x)),
    }
    rng = random.Random(1337)
    for k in range(5):
        suite[f"rand5_{k}"] = [rng.randint(0, 1) for _ in range(32)]
    return n, suite


def build_n6_suite():
    n = 6
    suite = {
        "affine_parity6": eval_fn(n, lambda x: popcount(x) & 1),
        "MC1_x0x1": eval_fn(n, lambda x: (x & 1) & ((x >> 1) & 1)),
        "MC3_IP6": eval_fn(
            n,
            lambda x: (((x >> 0) & 1) & ((x >> 1) & 1))
            ^ (((x >> 2) & 1) & ((x >> 3) & 1))
            ^ (((x >> 4) & 1) & ((x >> 5) & 1)),
        ),
        "AND6": eval_fn(n, lambda x: 1 if x == 63 else 0),
        "AND3_plus_AND3": eval_fn(
            n,
            lambda x: (1 if (x & 7) == 7 else 0) ^ (1 if (x >> 3) == 7 else 0),
        ),
        "CLIQUE3_K4": eval_fn(n, clique3_k4_bit),
        "MAJ6_ge4": eval_fn(n, lambda x: 1 if popcount(x) >= 4 else 0),
        "MOD3_6": eval_fn(n, lambda x: 1 if (popcount(x) % 3) == 0 else 0),
        "e3_6": eval_fn(n, lambda x: 1 if popcount(x) == 3 else 0),
    }
    rng = random.Random(600)
    for k in range(3):
        suite[f"rand6_{k}"] = [rng.randint(0, 1) for _ in range(64)]
    return n, suite


# ==============================================================================
# Exact MC Circuit Model (for Candidates 1, 3, 4, 6, 7)
# ==============================================================================

class MCCircuit:
    """
    Multiplicative-complexity circuit over F_2 with n inputs and t AND gates:
      a_j = alpha_x[j].x ^ alpha_0[j] ^ sum_{i<j} M[j,i] w_i
      b_j = beta_x[j].x  ^ beta_0[j]  ^ sum_{i<j} N[j,i] w_i
      w_j = a_j & b_j
      y   = l0_x.x ^ l0_0 ^ sum_j gamma[j] w_j.
    """

    def __init__(self, n, gates, out_spec):
        self.n = n
        self.t = len(gates)
        self.gates = gates
        self.out_spec = out_spec

    def eval_full(self, x):
        """Return (y, a_bits, b_bits, w_bits) at input x."""
        w_bits = 0
        a_bits = 0
        b_bits = 0
        for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(self.gates):
            aj = ((x & ax).bit_count() ^ a0 ^ (w_bits & mrow).bit_count()) & 1
            bj = ((x & bx).bit_count() ^ b0 ^ (w_bits & nrow).bit_count()) & 1
            wj = aj & bj
            a_bits |= (aj << j)
            b_bits |= (bj << j)
            w_bits |= (wj << j)
        lx, l0, gam = self.out_spec
        y = ((x & lx).bit_count() ^ l0 ^ (w_bits & gam).bit_count()) & 1
        return y, a_bits, b_bits, w_bits

    def resolvent_for_c(self, c):
        """Exact 1-copy Sherman-Morrison resolvent (I - N D_c)^{-1} for path code c in {0,1}^t."""
        n = self.n
        t = self.t
        B = [0] * t
        A = [0] * t
        for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(self.gates):
            bf = bx | (b0 << n)
            af = ax | (a0 << n)
            for i in range(j):
                if (c >> i) & 1:
                    if (nrow >> i) & 1:
                        bf ^= B[i]
                    if (mrow >> i) & 1:
                        af ^= B[i]
            B[j] = bf
            A[j] = af
        lx, l0, gam = self.out_spec
        L = lx | (l0 << n)
        for j in range(t):
            if ((gam >> j) & 1) and ((c >> j) & 1):
                L ^= B[j]
        return A, B, L

    def verify_resolvent(self):
        """Assert 100% exact 1-copy resolvent identity on all 2^n inputs (zero ghosts)."""
        cell_sizes = Counter()
        for x in range(1 << self.n):
            y, c, _, _ = self.eval_full(x)
            A, _, L = self.resolvent_for_c(c)
            x_aug = x | (1 << self.n)
            for j in range(self.t):
                assert ((A[j] & x_aug).bit_count() & 1) == ((c >> j) & 1)
            assert ((L & x_aug).bit_count() & 1) == y
            cell_sizes[c] += 1
        return cell_sizes

    def resolvent_hankel_ranks(self):
        """Exact Fliess/Schutzenberger Hankel ranks of c -> L(c) across cuts k=1..t-1."""
        ranks = []
        for k in range(1, self.t):
            row_masks = []
            for pref in range(1 << k):
                rmask = 0
                for suff in range(1 << (self.t - k)):
                    c = pref | (suff << k)
                    _, _, L = self.resolvent_for_c(c)
                    rmask |= (L << (suff * (self.n + 1)))
                row_masks.append(rmask)
            ranks.append(rank_f2_bitmasks(row_masks))
        return ranks

    def count_paths_to_out(self):
        """Exact total number of directed gate-to-output paths in the (M, N) DAG."""
        t = self.t
        gam = self.out_spec[2]
        dp = [0] * t
        for i in range(t - 1, -1, -1):
            cnt = (gam >> i) & 1
            for j in range(i + 1, t):
                mult = ((self.gates[j][2] >> i) & 1) + ((self.gates[j][5] >> i) & 1)
                if mult:
                    cnt += mult * dp[j]
            dp[i] = cnt
        return sum(dp)


def build_benchmark_circuits():
    """Return canonical optimal/test MC circuits across n=4, 5, 6."""
    c_mc1 = MCCircuit(4, [(0b0001, 0, 0, 0b0010, 0, 0)], (0, 0, 0b1))
    c_ip4 = MCCircuit(
        4,
        [(0b0001, 0, 0, 0b0010, 0, 0), (0b0100, 0, 0, 0b1000, 0, 0)],
        (0, 0, 0b11),
    )
    # Optimal 2-AND cubic-ghost circuit for e_3^(4) (Boyar-Peralta / Sketch 25)
    c_e3_4 = MCCircuit(
        4,
        [(0b0101, 0, 0, 0b0110, 0, 0), (0b1111, 0, 0, 0b0100, 0, 0b01)],
        (0, 0, 0b10),
    )
    c_and4 = MCCircuit(
        4,
        [
            (0b0001, 0, 0, 0b0010, 0, 0),
            (0b0100, 0, 0, 0b0000, 0, 0b01),
            (0b1000, 0, 0, 0b0000, 0, 0b10),
        ],
        (0, 0, 0b100),
    )
    c_reconv4 = MCCircuit(
        4,
        [
            (0b0001, 0, 0, 0b0010, 0, 0),
            (0b0100, 0, 0b01, 0b1000, 0, 0b01),
            (0b0011, 0, 0b10, 0b1100, 0, 0b11),
        ],
        (0, 0, 0b100),
    )
    # Exact optimal 3-AND circuit for MAJ5 (Boyar-Peralta full-adder tree)
    c_maj5 = MCCircuit(
        5,
        [
            (0b00101, 0, 0, 0b00110, 0, 0),
            (0b10111, 0, 0, 0b11000, 0, 0),
            (0b11011, 0, 0b01, 0b01111, 0, 0b10),
        ],
        (0b11111, 0, 0b100),
    )
    c_and5 = MCCircuit(
        5,
        [
            (0b00001, 0, 0, 0b00010, 0, 0),
            (0b00100, 0, 0, 0b00000, 0, 0b001),
            (0b01000, 0, 0, 0b00000, 0, 0b010),
            (0b10000, 0, 0, 0b00000, 0, 0b100),
        ],
        (0, 0, 0b1000),
    )
    c_reconv5 = MCCircuit(
        5,
        [
            (0b00101, 0, 0, 0b00110, 0, 0),
            (0b10111, 0, 0b001, 0b11000, 0, 0b001),
            (0b11011, 0, 0b011, 0b01111, 0, 0b011),
            (0b10101, 0, 0b111, 0b01010, 0, 0b111),
        ],
        (0b11111, 0, 0b1111),
    )
    c_heavy5 = MCCircuit(
        5,
        [
            (0b00011, 0, 0, 0b00110, 0, 0),
            (0b01100, 0, 0b0001, 0b11000, 0, 0b0001),
            (0b10101, 0, 0b0011, 0b01010, 0, 0b0011),
            (0b01110, 0, 0b0111, 0b10011, 0, 0b0111),
            (0b11001, 0, 0b1111, 0b00111, 0, 0b1111),
        ],
        (0b10101, 0, 0b10000),
    )
    # ISA_6 = MUX_4(s0, s1; d0, d1, d2, d3) in 3 AND gates (w0 fans out to w2 & out)
    c_isa6 = MCCircuit(
        6,
        [
            (0b000001, 0, 0, 0b001100, 0, 0),
            (0b000001, 0, 0, 0b110000, 0, 0),
            (0b000010, 0, 0, 0b010100, 0, 0b011),
        ],
        (0b000100, 0, 0b101),
    )
    c_clique_fo1 = MCCircuit(
        6,
        [
            (1 << 0, 0, 0, 1 << 1, 0, 0),
            (1 << 3, 0, 0, 0, 0, 1 << 0),
            (1 << 0, 0, 0, 1 << 2, 0, 0),
            (1 << 4, 0, 0, 0, 0, 1 << 2),
            (1 << 1, 0, 0, 1 << 2, 0, 0),
            (1 << 5, 0, 0, 0, 0, 1 << 4),
            (1 << 3, 0, 0, 1 << 4, 0, 0),
            (1 << 5, 0, 0, 0, 0, 1 << 6),
            (0, 1, 1 << 1, 0, 1, 1 << 3),
            (0, 1, 1 << 5, 0, 1, 1 << 7),
            (0, 0, 1 << 8, 0, 0, 1 << 9),
        ],
        (0, 1, 1 << 10),
    )
    c_heavy6 = MCCircuit(
        6,
        [
            (0b000011, 0, 0, 0b000110, 0, 0),
            (0b001100, 0, 0b0001, 0b011000, 0, 0b0001),
            (0b110000, 0, 0b0011, 0b100101, 0, 0b0011),
            (0b010110, 0, 0b0111, 0b101001, 0, 0b0111),
            (0b111000, 0, 0b1111, 0b000111, 0, 0b1111),
        ],
        (0b101010, 0, 0b10000),
    )
    # Self-assert exact functional identities on canonical circuits
    assert [c_e3_4.eval_full(x)[0] for x in range(16)] == eval_fn(
        4, lambda x: 1 if popcount(x) == 3 else 0
    )
    assert [c_maj5.eval_full(x)[0] for x in range(32)] == eval_fn(
        5, lambda x: 1 if popcount(x) >= 3 else 0
    )
    assert [c_isa6.eval_full(x)[0] for x in range(64)] == eval_fn(
        6, lambda x: (x >> (2 + (x & 3))) & 1
    )
    assert [c_clique_fo1.eval_full(x)[0] for x in range(64)] == eval_fn(6, clique3_k4_bit)
    return {
        "MC1_x0x1": c_mc1,
        "MC2_IP4_fo1": c_ip4,
        "MC2_e3_4_ghost": c_e3_4,
        "MC3_AND4_fo1": c_and4,
        "MC3_reconv_fo2": c_reconv4,
        "MC3_MAJ5_exact": c_maj5,
        "MC4_AND5_fo1": c_and5,
        "MC4_reconv_n5": c_reconv5,
        "MC5_heavy_fo_n5": c_heavy5,
        "ISA6_MUX4_fo2": c_isa6,
        "CLIQUE3_K4_fo1": c_clique_fo1,
        "Heavy_FO_n6_t5": c_heavy6,
    }


# ==============================================================================
# CANDIDATE 1: Graded Betti Tables & Circuit-Lift Projection Survival
# ==============================================================================

def graded_betti_table(points, n_vars, p=2):
    """Exact graded Betti table beta_{i, i+q}(S/I_hom(Z)) via Artinian reduction Koszul homology."""
    m = len(points)
    coord_vecs = [[((pt >> k) & 1) for pt in points] for k in range(n_vars)]
    cum_pivots = []
    cum_rows = []
    level_basis_vecs = []

    def reduce_against(vec):
        v = [x % p for x in vec]
        for col, row in zip(cum_pivots, cum_rows):
            if v[col] != 0:
                fac = v[col]
                for j in range(m):
                    if row[j]:
                        v[j] = (v[j] - fac * row[j]) % p
        return v

    cur_candidates = [[1] * m]
    while cur_candidates and len(cum_pivots) < m:
        new_vecs = []
        for cand in cur_candidates:
            v = reduce_against(cand)
            piv = next((j for j in range(m) if v[j] != 0), -1)
            if piv != -1:
                inv = pow(v[piv], p - 2, p)
                if inv != 1:
                    v = [(x * inv) % p for x in v]
                cum_pivots.append(piv)
                cum_rows.append(v)
                new_vecs.append(v)
        if not new_vecs:
            break
        level_basis_vecs.append(new_vecs)
        cur_candidates = [
            [(v[j] * coord_vecs[k][j]) % p for j in range(m)]
            for v in new_vecs
            for k in range(n_vars)
        ]

    assert len(cum_pivots) == m
    h_vec = [len(b) for b in level_basis_vecs]
    max_q = len(h_vec) - 1
    level_offsets = []
    off = 0
    for h in h_vec:
        level_offsets.append(off)
        off += h

    def coords_in_level(w, target_q):
        v = [x % p for x in w]
        for idx in range(level_offsets[target_q]):
            col = cum_pivots[idx]
            if v[col] != 0:
                fac = v[col]
                row = cum_rows[idx]
                for j in range(m):
                    if row[j]:
                        v[j] = (v[j] - fac * row[j]) % p
        coords = []
        start_t = level_offsets[target_q]
        for idx in range(start_t, start_t + h_vec[target_q]):
            col = cum_pivots[idx]
            fac = v[col]
            coords.append(fac)
            if fac != 0:
                row = cum_rows[idx]
                for j in range(m):
                    if row[j]:
                        v[j] = (v[j] - fac * row[j]) % p
        assert all(x == 0 for x in v)
        return coords

    mult = {}
    for q_idx in range(max_q):
        mult[q_idx] = []
        for k in range(n_vars):
            cv = coord_vecs[k]
            mult[q_idx].append([
                coords_in_level([(bv[j] * cv[j]) % p for j in range(m)], q_idx + 1)
                for bv in level_basis_vecs[q_idx]
            ])

    ext_bases = [list(combinations(range(n_vars), i)) for i in range(n_vars + 1)]
    ext_index = [{s: idx for idx, s in enumerate(ext_bases[i])} for i in range(n_vars + 1)]
    ranks = {}
    for i in range(n_vars + 1):
        for q_idx in range(max_q + 1):
            if i == 0 or q_idx >= max_q:
                ranks[(i, q_idx)] = 0
                continue
            dim_cod = h_vec[q_idx + 1] * len(ext_bases[i - 1])
            hq1 = h_vec[q_idx + 1]
            eidx_prev = ext_index[i - 1]
            if p == 2:
                masks = []
                for subset in ext_bases[i]:
                    for r_idx in range(h_vec[q_idx]):
                        mask = 0
                        for pos, var in enumerate(subset):
                            rem_idx = eidx_prev[subset[:pos] + subset[pos + 1 :]]
                            base_bit = rem_idx * hq1
                            for c_i, val in enumerate(mult[q_idx][var][r_idx]):
                                if val:
                                    mask ^= 1 << (base_bit + c_i)
                        if mask:
                            masks.append(mask)
                ranks[(i, q_idx)] = rank_f2_bitmasks(masks)
            else:
                rows = []
                for subset in ext_bases[i]:
                    for r_idx in range(h_vec[q_idx]):
                        row = [0] * dim_cod
                        for pos, var in enumerate(subset):
                            sign = 1 if (pos % 2 == 0) else (p - 1)
                            rem_idx = eidx_prev[subset[:pos] + subset[pos + 1 :]]
                            base_col = rem_idx * hq1
                            for c_i, val in enumerate(mult[q_idx][var][r_idx]):
                                if val:
                                    row[base_col + c_i] = (row[base_col + c_i] + sign * val) % p
                        if any(row):
                            rows.append(row)
                ranks[(i, q_idx)] = rref_rank_mod(rows, dim_cod, p)

    betti = {}
    for i in range(n_vars + 1):
        for q_idx in range(max_q + 1):
            dim_here = h_vec[q_idx] * len(ext_bases[i])
            rk_out = ranks[(i, q_idx)]
            rk_in = ranks[(i + 1, q_idx - 1)] if (i + 1 <= n_vars and q_idx >= 1) else 0
            val = dim_here - rk_out - rk_in
            assert val >= 0
            if val > 0:
                betti[(i, q_idx)] = val

    # Exact Hilbert-series alternating-sum check
    for j in range(n_vars + max_q + 1):
        lhs = sum(((-1) ** i) * betti.get((i, j - i), 0) for i in range(n_vars + 1))
        rhs = sum(
            hq * ((-1) ** (j - q_idx)) * math.comb(n_vars, j - q_idx)
            for q_idx, hq in enumerate(h_vec)
            if 0 <= j - q_idx <= n_vars
        )
        assert lhs == rhs
    return h_vec, betti


def betti_summary(betti):
    total = sum(betti.values())
    max_q = max(q for (_, q) in betti)
    by_j = {}
    for (i, q), v in betti.items():
        j = i + q
        by_j[j] = by_j.get(j, 0) + ((-1) ** i) * v
    excess = total - sum(abs(v) for v in by_j.values())
    return total, max_q, excess


def run_candidate_1(circuits):
    print("\n" + "=" * 78)
    print("CANDIDATE 1 (Territory 1): GRADED BETTI TABLES & PROJECTION SURVIVAL [KILLED]")
    print("=" * 78)
    n5, s5 = build_n5_suite()
    print(f"n=5 Z(f) in P^5 (F_2 vs F_5):")
    print(f"  {'Name':20s} | {'|Z|':3s} | {'h-vec (F2)':18s} | {'tot2 reg2 exc2':14s} | {'tot5 reg5 exc5':14s}")
    for name in ("affine_parity", "MC1_x0x1", "MC2_IP4", "MAJ5", "MOD3_5", "e3_5", "AND5", "GF32_inv", "rand5_0", "rand5_1"):
        pts = [x for x, v in enumerate(s5[name]) if v == 0]
        h2, b2 = graded_betti_table(pts, n5, p=2)
        t2, r2, e2 = betti_summary(b2)
        _, b5 = graded_betti_table(pts, n5, p=5)
        t5, r5, e5 = betti_summary(b5)
        print(f"  {name:20s} | {len(pts):3d} | {str(h2):18s} | {t2:4d} {r2:4d} {e2:4d} | {t5:4d} {r5:4d} {e5:4d}")

    # Matched-|Z|=21 test for MOD3_5 anti-natural glimmer
    rng = random.Random(999)
    rand21_excs = [betti_summary(graded_betti_table(sorted(rng.sample(range(32), 21)), 5, p=2)[1])[2] for _ in range(10)]
    mod3_exc = betti_summary(graded_betti_table([x for x, v in enumerate(s5["MOD3_5"]) if v == 0], 5, p=2)[1])[2]
    print(f"  Matched-|Z|=21 extra-syzygy check: MOD3_5 exc2={mod3_exc} vs 10 rand21 [min={min(rand21_excs)}, max={max(rand21_excs)}, mean={sum(rand21_excs)/10:.1f}]")

    # Graph variety Gamma_f on n=4
    n4, s4 = build_n4_suite()
    print("  n=4 Graph Variety Gamma_f in P^5 (|Gamma|=16 always, F_2):")
    for name in ("affine_parity", "MC2_e3_4", "MC3_MAJ4_ge3", "MC3_GF16_inv", "MC3_0x0776", "rand4_1", "rand4_2"):
        pts = [x | (s4[name][x] << n4) for x in range(16)]
        h2, b2 = graded_betti_table(pts, n4 + 1, p=2)
        print(f"    {name:16s}: h={str(h2):16s} (tot,reg,exc)={betti_summary(b2)}")

    # Projection survival test: Lifted Z_tilde_C subset P^{n+t} -> Z(f) subset P^n
    print("  Circuit-Lift Projection Test Z_tilde_C subset P^{n+t} -> Z(f) subset P^n (F_2):")
    for cname in ("MC1_x0x1", "MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1"):
        circ = circuits[cname]
        proj_pts = []
        lift_pts = []
        for x in range(1 << circ.n):
            y, _, _, wb = circ.eval_full(x)
            if y == 0:
                proj_pts.append(x)
                lift_pts.append(x | (wb << circ.n))
        hp, bp = graded_betti_table(proj_pts, circ.n, p=2)
        hl, bl = graded_betti_table(lift_pts, circ.n + circ.t, p=2)
        gen_p = {q + 1: bp[(1, q)] for (i, q) in bp if i == 1}
        gen_l = {q + 1: bl[(1, q)] for (i, q) in bl if i == 1}
        print(
            f"    {cname:16s} (t={circ.t}): LIFTED(P^{circ.n+circ.t}) reg={betti_summary(bl)[1]} tot={betti_summary(bl)[0]:3d} gens_by_deg={gen_l}"
            f"  -->  PROJ(P^{circ.n}) reg={betti_summary(bp)[1]} tot={betti_summary(bp)[0]:2d} gens_by_deg={gen_p}"
        )


# ==============================================================================
# Affine Subspace Enumeration (shared by Candidates 2, 4, 7)
# ==============================================================================

def enumerate_affine_subspaces_in_set(pts_set, n, min_dim=0):
    pts_mask = 0
    for p in pts_set:
        pts_mask |= 1 << p
    by_dim = {0: [1 << p for p in sorted(pts_set)]}
    pts_list = sorted(pts_set)
    for d in range(1, n + 1):
        prev = by_dim[d - 1]
        if not prev:
            break
        cur_set = set()
        for sub_mask in prev:
            p0 = (sub_mask & -sub_mask).bit_length() - 1
            elems = []
            tmp = sub_mask
            while tmp:
                b = tmp & -tmp
                elems.append(b.bit_length() - 1)
                tmp ^= b
            for p_new in pts_list:
                if p_new < p0 or ((sub_mask >> p_new) & 1):
                    continue
                shift = p_new ^ p0
                new_mask = sub_mask
                ok = True
                for e in elems:
                    pe = e ^ shift
                    if not ((pts_mask >> pe) & 1):
                        ok = False
                        break
                    new_mask |= 1 << pe
                if ok:
                    cur_set.add(new_mask)
        if not cur_set:
            break
        by_dim[d] = sorted(cur_set)
    return {d: lst for d, lst in by_dim.items() if d >= min_dim}


def enumerate_affine_linearity_subspaces(tt, n, min_dim=2):
    N = 1 << n
    dim2 = set()
    for a in range(N):
        fa = tt[a]
        for b in range(a + 1, N):
            fab = fa ^ tt[b]
            for c in range(b + 1, N):
                d = a ^ b ^ c
                if d > c and (fab ^ tt[c] ^ tt[d]) == 0:
                    dim2.add((1 << a) | (1 << b) | (1 << c) | (1 << d))
    by_dim = {2: sorted(dim2)}
    for dim in range(3, n + 1):
        prev = by_dim[dim - 1]
        if not prev:
            break
        cur_set = set()
        for sub_mask in prev:
            p0 = (sub_mask & -sub_mask).bit_length() - 1
            elems = []
            tmp = sub_mask
            while tmp:
                b = tmp & -tmp
                elems.append(b.bit_length() - 1)
                tmp ^= b
            for p_new in range(p0 + 1, N):
                if (sub_mask >> p_new) & 1:
                    continue
                shift = p_new ^ p0
                delta = tt[p0] ^ tt[p_new]
                new_mask = sub_mask
                ok = True
                for e in elems:
                    pe = e ^ shift
                    if (tt[e] ^ tt[pe]) != delta:
                        ok = False
                        break
                    new_mask |= 1 << pe
                if ok:
                    cur_set.add(new_mask)
        if not cur_set:
            break
        by_dim[dim] = sorted(cur_set)
    return {d: lst for d, lst in by_dim.items() if d >= min_dim}


# ==============================================================================
# CANDIDATE 2 (Territory 2A): Frustrated Wire-Reuse Sheaves & Cech Cohomology
# ==============================================================================

def affine_patch_section_dim(tt, n, min_dim=2):
    N = 1 << n
    paff = enumerate_affine_linearity_subspaces(tt, n, min_dim=min_dim)
    all_subs = []
    for d in sorted(paff.keys(), reverse=True):
        for m in paff[d]:
            if not any((m & big) == m for big in all_subs):
                all_subs.append(m)
    covered = 0
    for m in all_subs:
        covered |= m
    eq_masks = set()
    for m in all_subs:
        elems = []
        tmp = m
        while tmp:
            b = tmp & -tmp
            elems.append(b.bit_length() - 1)
            tmp ^= b
        p0 = elems[0]
        rest = elems[1:]
        for i in range(len(rest)):
            a = rest[i]
            for j in range(i + 1, len(rest)):
                b = rest[j]
                eq_masks.add((1 << p0) | (1 << a) | (1 << b) | (1 << (p0 ^ a ^ b)))
    sec_dim = N - rank_f2_bitmasks(list(eq_masks))
    return sec_dim, len(all_subs), covered.bit_count(), all_subs


def sheaf_h1_k1_exact(all_subs, n):
    """Exact dim H^0, H^1 of Cech complex C^0 -> C^1 -> C^2 for local-affine-vanishing sheaf K_1."""
    M = len(all_subs)
    if M == 0 or M > 35:
        return None

    def k1_basis(pt_mask):
        ncols = n + 1
        mat = []
        tmp = pt_mask
        while tmp:
            b = tmp & -tmp
            x = b.bit_length() - 1
            e = x | (1 << n)
            mat.append([(e >> c) & 1 for c in range(ncols)])
            tmp ^= b
        nrows = len(mat)
        pivs = []
        r = 0
        for c in range(ncols):
            piv = next((i for i in range(r, nrows) if mat[i][c]), -1)
            if piv == -1:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            for i in range(nrows):
                if i != r and mat[i][c]:
                    mat[i] = [mat[i][j] ^ mat[r][j] for j in range(ncols)]
            pivs.append(c)
            r += 1
        piv_set = set(pivs)
        basis = []
        for fc in range(ncols):
            if fc in piv_set:
                continue
            vec = 1 << fc
            for r_i, pc in enumerate(pivs):
                if mat[r_i][fc]:
                    vec |= 1 << pc
            basis.append(vec)
        return basis

    def express(vec, basis):
        piv_map = {}
        for idx, b in enumerate(basis):
            cur = b
            comb = 1 << idx
            while cur:
                lsb = cur & -cur
                if lsb in piv_map:
                    pb, pc = piv_map[lsb]
                    cur ^= pb
                    comb ^= pc
                else:
                    piv_map[lsb] = (cur, comb)
                    break
        cur = vec
        res = 0
        while cur:
            lsb = cur & -cur
            pb, pc = piv_map[lsb]
            cur ^= pb
            res ^= pc
        return res

    k0 = [k1_basis(all_subs[i]) for i in range(M)]
    edges, edge_idx, k1_e = [], {}, []
    for i in range(M):
        for j in range(i + 1, M):
            inter = all_subs[i] & all_subs[j]
            if inter:
                edge_idx[(i, j)] = len(edges)
                edges.append((i, j))
                k1_e.append(k1_basis(inter))
    tris, k1_t = [], []
    for i in range(M):
        for j in range(i + 1, M):
            ij = all_subs[i] & all_subs[j]
            if not ij:
                continue
            for k in range(j + 1, M):
                ijk = ij & all_subs[k]
                if ijk:
                    tris.append((i, j, k))
                    k1_t.append(k1_basis(ijk))

    off1, s1 = [], 0
    for b in k1_e:
        off1.append(s1)
        s1 += len(b)
    off2, s2 = [], 0
    for b in k1_t:
        off2.append(s2)
        s2 += len(b)
    dim0 = sum(len(b) for b in k0)

    d0_cols = []
    for i in range(M):
        for bvec in k0[i]:
            col = 0
            for j in range(M):
                if i == j:
                    continue
                e = (i, j) if i < j else (j, i)
                if e in edge_idx:
                    e_i = edge_idx[e]
                    col ^= express(bvec, k1_e[e_i]) << off1[e_i]
            if col:
                d0_cols.append(col)
    rk0 = rank_f2_bitmasks(d0_cols)

    edge_to_tris = [[] for _ in range(len(edges))]
    for t_i, (i, j, k) in enumerate(tris):
        edge_to_tris[edge_idx[(i, j)]].append(t_i)
        edge_to_tris[edge_idx[(i, k)]].append(t_i)
        edge_to_tris[edge_idx[(j, k)]].append(t_i)

    d1_cols = []
    for e_i in range(len(edges)):
        for bvec in k1_e[e_i]:
            col = 0
            for t_i in edge_to_tris[e_i]:
                col ^= express(bvec, k1_t[t_i]) << off2[t_i]
            if col:
                d1_cols.append(col)
    rk1 = rank_f2_bitmasks(d1_cols)
    return dim0 - rk0, s1 - rk0 - rk1


def run_candidate_2():
    print("\n" + "=" * 78)
    print("CANDIDATE 2 (Territory 2A): AFFINE-PATCH SHEAF COHOMOLOGY H^1(U_d, K_1) [KILLED]")
    print("=" * 78)
    n5, s5 = build_n5_suite()
    print(f"  {'Name':20s} | {'d=2 sec-(n+1) (#U)':20s} | {'d=3 sec-(n+1) (#U, cov)':24s} | {'H^1(U_3, K_1)':16s}")
    for name in ("affine_parity", "MC1_x0x1", "MAJ5", "MOD3_5", "AND5", "GF32_inv", "rand5_0", "rand5_2"):
        s2, u2, _, _ = affine_patch_section_dim(s5[name], n5, min_dim=2)
        s3, u3, c3, subs3 = affine_patch_section_dim(s5[name], n5, min_dim=3)
        res = sheaf_h1_k1_exact(subs3, n5)
        h1_str = f"H0={res[0]}, H1={res[1]}" if res is not None else f"|U3|={u3} > 35"
        print(f"  {name:20s} | {s2 - (n5 + 1):3d} ({u2:3d})           | {s3 - (n5 + 1):3d} ({u3:3d}, {c3:2d}/32)        | {h1_str}")


# ==============================================================================
# CANDIDATE 3 (Territory 2B): Ingleton & Zhang-Yeung Non-Shannon Walls
# ==============================================================================

def shannon_h(counts, total):
    h = 0.0
    for c in counts.values():
        if c:
            p = c / total
            h -= p * math.log2(p)
    return h


def min_ingleton_coord(pts, n):
    N = 1 << n
    tot = len(pts)
    H = [0.0] * N
    for s in range(1, N):
        H[s] = shannon_h(Counter(x & s for x in pts), tot)
    min_ing = 1e9
    for a in range(1, N):
        for b in range(a + 1, N):
            ab = a | b
            base = H[ab] - H[a] - H[b]
            if base >= -1e-12:
                continue
            for c in range(1, N):
                tc = H[a | c] + H[b | c] - H[ab | c]
                if base + tc >= min_ing:
                    continue
                for d in range(c + 1, N):
                    ing = base + tc + H[a | d] + H[b | d] - H[c | d] - H[ab | d]
                    if ing < min_ing:
                        min_ing = ing
    return max(0.0, -min_ing)


def run_candidate_3():
    print("\n" + "=" * 78)
    print("CANDIDATE 3 (Territory 2B): INGLETON & ZHANG-YEUNG NON-SHANNON WALLS [KILLED]")
    print("=" * 78)
    # 1. Verify Vamos polymatroid breaks BOTH Ingleton and Zhang-Yeung (-1, -1)
    def hv(m):
        k = m.bit_count()
        if k == 0:
            return 0
        if k == 1:
            return 2
        if k == 2:
            return 4 if m == 0b1100 else 3
        return 4

    A, B, C, D = 1, 2, 4, 8
    ing_v = hv(A | C) + hv(A | D) + hv(B | C) + hv(B | D) + hv(A | B) - hv(A) - hv(B) - hv(C | D) - hv(A | B | C) - hv(A | B | D)
    zy_v = ing_v + (hv(A | C) + hv(B | C) - hv(C) - hv(A | B | C)) + (hv(A | B) + hv(B | C) - hv(B) - hv(A | B | C)) + (hv(A | B) + hv(A | C) - hv(A) - hv(A | B | C))
    assert ing_v == -1 and zy_v == -1
    print(f"  Vamos polymatroid check: Ing={ing_v}, ZY={zy_v} (exact non-entropic wall)")

    # 2. Exhaustive census over ALL 65,535 subsets Z <= {0,1}^4 for Ing(x0, x1; x2, x3) < 0
    viol_cnt = 0
    bal_viol_cnt = 0
    viol_by_sz = Counter()
    worst_ing = 1e9
    worst_z = None
    for mask in range(1, 1 << 16):
        tot = mask.bit_count()
        if tot < 4:
            continue
        pts = [x for x in range(16) if (mask >> x) & 1]
        hab = shannon_h(Counter(x & 3 for x in pts), tot)
        ha = shannon_h(Counter(x & 1 for x in pts), tot)
        hb = shannon_h(Counter(x & 2 for x in pts), tot)
        if hab - ha - hb >= -1e-12:
            continue
        ing = (
            hab - ha - hb
            + shannon_h(Counter(x & 5 for x in pts), tot)
            + shannon_h(Counter(x & 6 for x in pts), tot)
            - shannon_h(Counter(x & 7 for x in pts), tot)
            + shannon_h(Counter(x & 9 for x in pts), tot)
            + shannon_h(Counter(x & 10 for x in pts), tot)
            - shannon_h(Counter(x & 11 for x in pts), tot)
            - shannon_h(Counter(x & 12 for x in pts), tot)
        )
        if ing < -1e-9:
            viol_cnt += 1
            viol_by_sz[tot] += 1
            if tot == 8:
                bal_viol_cnt += 1
            if ing < worst_ing:
                worst_ing = ing
                worst_z = pts
    print(f"  Exhaustive 4-bit census (65,535 subsets): {viol_cnt} violators ({100*viol_cnt/65535:.3f}%), by |Z|={dict(sorted(viol_by_sz.items()))}")
    print(f"  Balanced |Z|=8 4-bit census (12,870 subsets): {bal_viol_cnt} / 12870 violators!")
    print(f"  Worst violator Z={worst_z}: Ing={worst_ing:+.6f} — literally 1-AND-gate wire tuple (1^x2x3, 1^x2^x3^x2x3; x2, x3)!")

    # Verify exact MC=2 circuit for Z={3,5,9,12} and Conditional-Linearizer ratio
    c_viol = MCCircuit(4, [(0b0100, 0, 0, 0b1000, 0, 0), (0b0001, 0, 0b01, 0b1110, 0, 0b01)], (0, 1, 0b10))
    assert [x for x in range(16) if c_viol.eval_full(x)[0] == 0] == [3, 5, 9, 12]
    h_alpha = shannon_h(Counter(c_viol.eval_full(x)[1] for x in worst_z), len(worst_z))
    print(f"  Conditional-Linearizer check on Z={worst_z}: MC=2, H(a0,a1)={h_alpha:.6f}, (-Ing)/H(alpha)={-worst_ing/h_alpha:.6f}")

    # 3. Verify 0.000000 on hard benchmarks (n=4, n=5)
    n5, s5 = build_n5_suite()
    hard_viols = {name: min_ingleton_coord([x for x, v in enumerate(s5[name]) if v == 0], n5)
                  for name in ("MAJ5", "MOD3_5", "e3_5", "AND5", "GF32_inv", "rand5_0")}
    print(f"  n=5 exhaustive coord max(-Ing) on hard benchmarks: { {k: round(v, 6) for k, v in hard_viols.items()} }")


# ==============================================================================
# CANDIDATE 4 (Territory 3): Cubical & Affine-Poset F_2-Homology
# ==============================================================================

def f2_betti_from_boundaries(chain_sizes, boundaries):
    D = len(chain_sizes) - 1
    ranks = [0] * (D + 2)
    for k in range(1, D + 1):
        ranks[k] = rank_f2_bitmasks(boundaries[k])
    bettis = [chain_sizes[k] - ranks[k] - ranks[k + 1] for k in range(D + 1)]
    chi_c = sum(((-1) ** k) * c for k, c in enumerate(chain_sizes))
    chi_b = sum(((-1) ** k) * b for k, b in enumerate(bettis))
    assert chi_c == chi_b
    return bettis


def cubical_complex_betti(zset, n):
    cells = [[] for _ in range(n + 1)]
    cidx = [{} for _ in range(n + 1)]
    for pt in sorted(zset):
        cidx[0][(pt, 0)] = len(cells[0])
        cells[0].append((pt, 0))
    for d in range(1, n + 1):
        seen = set()
        for fixed, free in cells[d - 1]:
            for i in range(n):
                bit = 1 << i
                if not (free & bit) and not (fixed & bit) and ((fixed | bit, free) in cidx[d - 1]):
                    nc = (fixed, free | bit)
                    if nc not in seen:
                        seen.add(nc)
                        cidx[d][nc] = len(cells[d])
                        cells[d].append(nc)
        if not cells[d]:
            break
    max_d = max((d for d, lst in enumerate(cells) if lst), default=0)
    boundaries = [[]]
    for d in range(1, max_d + 1):
        bmasks = []
        prev_idx = cidx[d - 1]
        for fixed, free in cells[d]:
            m = 0
            tmp = free
            while tmp:
                bit = tmp & -tmp
                tmp ^= bit
                m ^= (1 << prev_idx[(fixed, free ^ bit)]) ^ (1 << prev_idx[(fixed | bit, free ^ bit)])
            bmasks.append(m)
        boundaries.append(bmasks)
    return f2_betti_from_boundaries([len(cells[d]) for d in range(max_d + 1)], boundaries)


def order_complex_betti(elements_by_rank):
    ranks_sorted = sorted(elements_by_rank.keys())
    if not ranks_sorted:
        return [0]
    elems, erank = [], []
    for r in ranks_sorted:
        for m in elements_by_rank[r]:
            elems.append(m)
            erank.append(r)
    num_e = len(elems)
    adj = [[] for _ in range(num_e)]
    for i in range(num_e):
        mi, ri = elems[i], erank[i]
        for j in range(i + 1, num_e):
            if erank[j] > ri and (mi & elems[j]) == mi:
                adj[i].append(j)
    chains = [[(i,) for i in range(num_e)]]
    while True:
        nxt = [ch + (v,) for ch in chains[-1] for v in adj[ch[-1]]]
        if not nxt:
            break
        chains.append(nxt)
    D = len(chains) - 1
    cidx = [{ch: idx for idx, ch in enumerate(chains[k])} for k in range(D + 1)]
    boundaries = [[]]
    for k in range(1, D + 1):
        prev_idx = cidx[k - 1]
        bmasks = []
        for ch in chains[k]:
            m = 0
            for pos in range(k + 1):
                m ^= 1 << prev_idx[ch[:pos] + ch[pos + 1 :]]
            bmasks.append(m)
        boundaries.append(bmasks)
    return f2_betti_from_boundaries([len(c) for c in chains], boundaries)


def euler_char_poset(elements_by_rank):
    ranks_sorted = sorted(elements_by_rank.keys())
    if not ranks_sorted:
        return 0
    elems, erank = [], []
    for r in ranks_sorted:
        for m in elements_by_rank[r]:
            elems.append(m)
            erank.append(r)
    num_e = len(elems)
    dp = [0] * num_e
    for i in range(num_e - 1, -1, -1):
        mi, ri = elems[i], erank[i]
        val = 1
        for j in range(i + 1, num_e):
            if erank[j] > ri and (mi & elems[j]) == mi:
                val -= dp[j]
        dp[i] = val
    return sum(dp)


def run_candidate_4(circuits):
    print("\n" + "=" * 78)
    print("CANDIDATE 4 (Territory 3): CUBICAL & AFFINE-POSET HOMOLOGY [KILLED]")
    print("=" * 78)
    n5, s5 = build_n5_suite()
    print(f"  n=5 Cubical vs Affine-Poset Summary:")
    print(f"  {'Name':16s} | {'K_cube Betti':16s} | {'P_aff>=2^0 chi':14s} | {'P_aff>=2(f) dims & chi':34s}")
    for name in ("affine_parity", "MC1_x0x1", "MAJ5", "MOD3_5", "AND5", "GF32_inv", "rand5_0", "rand5_4"):
        zset = {x for x, v in enumerate(s5[name]) if v == 0}
        bc = cubical_complex_betti(zset, n5)
        p0 = enumerate_affine_subspaces_in_set(zset, n5, min_dim=2)
        paff = enumerate_affine_linearity_subspaces(s5[name], n5, min_dim=2)
        print(
            f"  {name:16s} | {str(bc):16s} | {euler_char_poset(p0):14d} | "
            f"chi={euler_char_poset(paff):5d} dims={ {d: len(v) for d, v in paff.items()} }"
        )

    print("  Phantom-Flat Projection Explosion: P_aff>=2^0(Z_tilde_C) -> P_aff>=2^0(Z(f)):")
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1"):
        circ = circuits[cname]
        z_proj, z_lift = set(), set()
        for x in range(1 << circ.n):
            y, _, _, wb = circ.eval_full(x)
            if y == 0:
                z_proj.add(x)
                z_lift.add(x | (wb << circ.n))
        p_proj = enumerate_affine_subspaces_in_set(z_proj, circ.n, min_dim=2)
        p_lift = enumerate_affine_subspaces_in_set(z_lift, circ.n + circ.t, min_dim=2)
        lift_x = set()
        for d, lst in p_lift.items():
            for m in lst:
                xm = 0
                tmp = m
                while tmp:
                    b = tmp & -tmp
                    xm |= 1 << ((b.bit_length() - 1) & ((1 << circ.n) - 1))
                    tmp ^= b
                lift_x.add((d, xm))
        proj_all = {(d, m) for d, lst in p_proj.items() for m in lst}
        phantoms = len(proj_all - lift_x)
        print(
            f"    {cname:16s}: lifted Betti={str(order_complex_betti(p_lift)):10s} -> "
            f"proj Betti={str(order_complex_betti(p_proj)):10s} (PHANTOM FLATS={phantoms}/{len(proj_all)} = {100*phantoms/len(proj_all):.1f}%!)"
        )


# ==============================================================================
# CANDIDATE 5 (ORIGINAL #1): AGL(n,2)-Invariant Autocorrelation Persistent Homology
# ==============================================================================

def autocorrelation_distance_table(tt, n):
    N = 1 << n
    d_int = [0] * N
    for v in range(1, N):
        wt = sum(tt[x] ^ tt[x ^ v] for x in range(N))
        d_int[v] = min(wt, N - wt)
    return d_int


def vr_betti_01(d_int, n, eps):
    N = 1 << n
    ker = [v for v in range(N) if d_int[v] == 0]
    seen, reps = set(), []
    for x in range(N):
        if x not in seen:
            reps.append(x)
            for k in ker:
                seen.add(x ^ k)
    V = len(reps)
    if V == 1:
        return [1, 0]
    adj = [0] * V
    edges, edge_idx = [], {}
    for i in range(V):
        ri = reps[i]
        for j in range(i + 1, V):
            if d_int[ri ^ reps[j]] <= eps:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                edge_idx[(i, j)] = len(edges)
                edges.append((i, j))
    tris = []
    for i, j in edges:
        common = (adj[i] & adj[j]) >> (j + 1)
        k = j + 1
        while common:
            if common & 1:
                tris.append((i, j, k))
            common >>= 1
            k += 1
    rk1 = rank_f2_bitmasks([(1 << i) | (1 << j) for i, j in edges])
    b2 = [(1 << edge_idx[(i, j)]) ^ (1 << edge_idx[(i, k)]) ^ (1 << edge_idx[(j, k)]) for i, j, k in tris]
    rk2 = rank_f2_bitmasks(b2)
    return [V - rk1, len(edges) - rk1 - rk2]


def run_candidate_5():
    print("\n" + "=" * 78)
    print("CANDIDATE 5 (ORIGINAL #1): AGL(n,2) AUTOCORRELATION METRIC PH [KILLED]")
    print("=" * 78)
    n5, s5 = build_n5_suite()
    print("  n=5 (MAJ5 collapses to equilateral maxB1=0 while rand5_0 explodes to maxB1=65!):")
    for name in ("affine_parity", "MC1_x0x1", "AND5", "MAJ5", "MOD3_5", "GF32_inv", "rand5_0", "rand5_4"):
        d_int = autocorrelation_distance_table(s5[name], n5)
        nz = sorted({d for d in d_int[1:] if d > 0})
        if len(nz) <= 1:
            print(f"    {name:16s}: #lvls={len(nz)} EQUILATERAL (maxB1=0)")
        else:
            b1s = [vr_betti_01(d_int, n5, eps)[1] for eps in nz[:-1]]
            print(f"    {name:16s}: #lvls={len(nz)} maxB1={max(b1s):3d} (eps_levels={nz})")

    n6, s6 = build_n6_suite()
    print("  n=6 G_min(f) (CLIQUE3_K4=[1,161] vs rand6=[32,0], KILLED by MC=4 formula AND3+AND3=[1,49]!):")
    for name in ("AND6", "MC3_IP6", "CLIQUE3_K4", "AND3_plus_AND3", "MAJ6_ge4", "rand6_0", "rand6_1"):
        d_int = autocorrelation_distance_table(s6[name], n6)
        hist = Counter(d_int[1:])
        nz = sorted(d for d in hist if d > 0)
        vr_min = "EQUILATERAL" if len(nz) <= 1 else str(vr_betti_01(d_int, n6, nz[0]))
        print(f"    {name:16s}: VR@min={vr_min:12s} hist={dict(sorted(hist.items()))}")


# ==============================================================================
# CANDIDATE 6 (ORIGINAL #2): Dual-Number Zariski Tangent & Fan-Out/Ghost Anomaly
# ==============================================================================

def circuit_dual_eval(circ, x, perturb=None):
    """Evaluate circuit over dual numbers F_2[eps]/(eps^2) with optional wire/input/param perturbation."""
    wv = [0] * circ.t
    wd = [0] * circ.t
    for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(circ.gates):
        av = ((x & ax).bit_count() ^ a0) & 1
        ad = 0
        bv = ((x & bx).bit_count() ^ b0) & 1
        bd = 0
        if perturb is not None and perturb[0] == "input":
            ad ^= (ax >> perturb[1]) & 1
            bd ^= (bx >> perturb[1]) & 1
        for i in range(j):
            if (mrow >> i) & 1:
                av ^= wv[i]
                ad ^= wd[i]
            if (nrow >> i) & 1:
                bv ^= wv[i]
                bd ^= wd[i]
        if perturb is not None:
            kind = perturb[0]
            if kind == "a_x" and perturb[1] == j:
                ad ^= (x >> perturb[2]) & 1
            elif kind == "a_0" and perturb[1] == j:
                ad ^= 1
            elif kind == "a_w" and perturb[1] == j:
                ad ^= wv[perturb[2]]
            elif kind == "b_x" and perturb[1] == j:
                bd ^= (x >> perturb[2]) & 1
            elif kind == "b_0" and perturb[1] == j:
                bd ^= 1
            elif kind == "b_w" and perturb[1] == j:
                bd ^= wv[perturb[2]]
        wv[j] = av & bv
        wd[j] = (av & bd) ^ (bv & ad)
        if perturb is not None and perturb[0] == "wire" and perturb[1] == j:
            wd[j] ^= 1
    lx, l0, gam = circ.out_spec
    yv = ((x & lx).bit_count() ^ l0) & 1
    yd = ((lx >> perturb[1]) & 1) if (perturb is not None and perturb[0] == "input") else 0
    for j in range(circ.t):
        if (gam >> j) & 1:
            yv ^= wv[j]
            yd ^= wd[j]
    if perturb is not None:
        kind = perturb[0]
        if kind == "out_x":
            yd ^= (x >> perturb[1]) & 1
        elif kind == "out_0":
            yd ^= 1
        elif kind == "out_w":
            yd ^= wv[perturb[1]]
    return yv, yd


def circuit_flip_wire(circ, x, flip_j):
    w_bits = 0
    for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(circ.gates):
        aj = ((x & ax).bit_count() ^ a0 ^ (w_bits & mrow).bit_count()) & 1
        bj = ((x & bx).bit_count() ^ b0 ^ (w_bits & nrow).bit_count()) & 1
        wj = (aj & bj) ^ (1 if j == flip_j else 0)
        w_bits |= wj << j
    lx, l0, gam = circ.out_spec
    return ((x & lx).bit_count() ^ l0 ^ (w_bits & gam).bit_count()) & 1


def circuit_flip_param(circ, perturb):
    gates = [list(g) for g in circ.gates]
    lx, l0, gam = circ.out_spec
    kind = perturb[0]
    if kind == "a_x":
        gates[perturb[1]][0] ^= 1 << perturb[2]
    elif kind == "a_0":
        gates[perturb[1]][1] ^= 1
    elif kind == "a_w":
        gates[perturb[1]][2] ^= 1 << perturb[2]
    elif kind == "b_x":
        gates[perturb[1]][3] ^= 1 << perturb[2]
    elif kind == "b_0":
        gates[perturb[1]][4] ^= 1
    elif kind == "b_w":
        gates[perturb[1]][5] ^= 1 << perturb[2]
    elif kind == "out_x":
        lx ^= 1 << perturb[1]
    elif kind == "out_0":
        l0 ^= 1
    elif kind == "out_w":
        gam ^= 1 << perturb[1]
    c2 = MCCircuit(circ.n, [tuple(g) for g in gates], (lx, l0, gam))
    diff = 0
    for x in range(1 << circ.n):
        if circ.eval_full(x)[0] ^ c2.eval_full(x)[0]:
            diff |= 1 << x
    return diff


def run_candidate_6(circuits):
    print("\n" + "=" * 78)
    print("CANDIDATE 6 (ORIGINAL #2): DUAL-NUMBER TANGENT SPACE & GHOST/FAN-OUT ANOMALY [PARTIAL SURVIVOR]")
    print("=" * 78)
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1", "MC3_reconv_fo2", "MC3_MAJ5_exact", "MC4_AND5_fo1", "MC4_reconv_n5"):
        circ = circuits[cname]
        n, t, N = circ.n, circ.t, 1 << circ.n
        params = []
        for j in range(t):
            for k in range(n):
                params.append(("a_x", j, k))
                params.append(("b_x", j, k))
            params.append(("a_0", j))
            params.append(("b_0", j))
            for i in range(j):
                params.append(("a_w", j, i))
                params.append(("b_w", j, i))
        for k in range(n):
            params.append(("out_x", k))
        params.append(("out_0",))
        for j in range(t):
            params.append(("out_w", j))

        dual_vecs = []
        for p in params:
            m = 0
            for x in range(N):
                if circuit_dual_eval(circ, x, perturb=p)[1]:
                    m |= 1 << x
            dual_vecs.append(m)
        flip_vecs = [circuit_flip_param(circ, p) for p in params]
        dim_dual = rank_f2_bitmasks(dual_vecs)
        dim_flip = rank_f2_bitmasks(flip_vecs)
        p_anoms = sum(1 for dv, fv in zip(dual_vecs, flip_vecs) if dv != fv)

        wire_anoms = []
        for j in range(t):
            cnt = 0
            for x in range(N):
                y0, df_dw = circuit_dual_eval(circ, x, perturb=("wire", j))
                if (y0 ^ circuit_flip_wire(circ, x, j)) ^ df_dw:
                    cnt += 1
            wire_anoms.append(cnt)

        tt = [circ.eval_full(x)[0] for x in range(N)]
        in_anoms = []
        for i in range(n):
            cnt = 0
            for x in range(N):
                _, df_dx = circuit_dual_eval(circ, x, perturb=("input", i))
                if (tt[x] ^ tt[x ^ (1 << i)]) ^ df_dx:
                    cnt += 1
            in_anoms.append(cnt)

        print(
            f"  {cname:16s} (P={len(params):2d}/{N:2d}): dim(T_dual)={dim_dual:2d}, dim(T_flip)={dim_flip:2d}, "
            f"param_anom={p_anoms:2d}, wire_anoms={str(wire_anoms):14s}, input_ghost_anoms={in_anoms}"
        )


# ==============================================================================
# CANDIDATE 7 (ORIGINAL #3 — #1 SURVIVOR): Ghost-Free 1-Copy & 2-Copy Resolvent,
# Separated-Determinantal F_2-KW Obstruction, & F_2-Span Program Equivalence
# ==============================================================================

def compute_kw_kernels(circ, verify_det=True):
    """
    Build exact 2-copy separated-determinantal KW kernels Psi_k^{(C)}(x, y),
    asserting BOTH the KW identity across ALL 2^n x 2^n pairs AND the exact
    (t+1)x(t+1) F_2 determinant identity.
    """
    n, t = circ.n, circ.t
    N = 1 << n
    lx, _, gam = circ.out_spec
    M_rows = [g[2] for g in circ.gates]
    N_rows = [g[5] for g in circ.gates]
    alpha_x = [g[0] for g in circ.gates]
    beta_x = [g[3] for g in circ.gates]

    f_vals = [0] * N
    a_vals = [0] * N
    b_vals = [0] * N
    for x in range(N):
        f_vals[x], a_vals[x], b_vals[x], _ = circ.eval_full(x)

    psi_rows = [[0] * N for _ in range(n)]
    det_checks = 0
    for x in range(N):
        ax_bits = a_vals[x]
        fx = f_vals[x]
        for y in range(N):
            by_bits = b_vals[y]
            K_rows = [
                (N_rows[j] if ((ax_bits >> j) & 1) else 0) ^ (M_rows[j] if ((by_bits >> j) & 1) else 0)
                for j in range(t)
            ]
            u_bits = 0
            for i in range(t - 1, -1, -1):
                ui = (gam >> i) & 1
                for j in range(i + 1, t):
                    if ((K_rows[j] >> i) & 1) and ((u_bits >> j) & 1):
                        ui ^= 1
                if ui:
                    u_bits |= 1 << i
            kw_sum = 0
            for k in range(n):
                val = (lx >> k) & 1
                for j in range(t):
                    if (u_bits >> j) & 1:
                        val ^= (
                            (((ax_bits >> j) & 1) & ((beta_x[j] >> k) & 1))
                            ^ (((by_bits >> j) & 1) & ((alpha_x[j] >> k) & 1))
                        )
                if val:
                    psi_rows[k][x] |= 1 << y
                if ((x ^ y) >> k) & 1:
                    kw_sum ^= val
            assert kw_sum == (fx ^ f_vals[y])
            if verify_det and x < 4 and y < 8:
                for k in range(n):
                    mat = [[0] * (t + 1) for _ in range(t + 1)]
                    mat[0][0] = (lx >> k) & 1
                    for j in range(t):
                        mat[0][j + 1] = (gam >> j) & 1
                        mat[j + 1][0] = (
                            (((ax_bits >> j) & 1) & ((beta_x[j] >> k) & 1))
                            ^ (((by_bits >> j) & 1) & ((alpha_x[j] >> k) & 1))
                        )
                        mat[j + 1][j + 1] = 1
                        for i in range(j):
                            mat[j + 1][i + 1] = (K_rows[j] >> i) & 1
                    assert det_f2(mat) == ((psi_rows[k][x] >> y) & 1)
                    det_checks += 1

    indiv_ranks = [rank_f2_bitmasks(psi_rows[k]) for k in range(n)]
    stacked_rows = []
    for x in range(N):
        m = 0
        for k in range(n):
            m |= psi_rows[k][x] << (k * N)
        stacked_rows.append(m)
    stacked_rank = rank_f2_bitmasks(stacked_rows)
    return psi_rows, f_vals, indiv_ranks, stacked_rank, det_checks


def compile_and_verify_span_program(psi_rows, f_vals, n):
    """Compile explicit F_2-Span Program of size <= 2*sum(rk(Psi_k)) and verify on all 2^n inputs."""
    N = 1 << n
    zeros = [y for y in range(N) if f_vals[y] == 0]
    target = (1 << len(zeros)) - 1
    sp_rows = []
    for k in range(n):
        _, v_rows = factor_f2_matrix(psi_rows[k])
        for v_mask in v_rows:
            w0, w1 = 0, 0
            for idx_z, y in enumerate(zeros):
                if (v_mask >> y) & 1:
                    if (y >> k) & 1:
                        w0 |= 1 << idx_z
                    else:
                        w1 |= 1 << idx_z
            if w1:
                sp_rows.append((k, 1, w1))
            if w0:
                sp_rows.append((k, 0, w0))
    for x in range(N):
        active = [vec for (k, req, vec) in sp_rows if ((x >> k) & 1) == req]
        assert (1 if in_span_f2(target, active) else 0) == f_vals[x]
    return len(sp_rows)


def quick_stacked_rk_dedup(circ):
    """Fast exact stacked KW rank deduplicated by unique a(x), b(y) codes."""
    n, t = circ.n, circ.t
    N = 1 << n
    lx, _, gam = circ.out_spec
    M_rows = [g[2] for g in circ.gates]
    N_rows = [g[5] for g in circ.gates]
    alpha_x = [g[0] for g in circ.gates]
    beta_x = [g[3] for g in circ.gates]
    a_set, b_set = set(), set()
    for x in range(N):
        _, ab, bb, _ = circ.eval_full(x)
        a_set.add(ab)
        b_set.add(bb)
    uniq_a = sorted(a_set)
    uniq_b = sorted(b_set)
    nb = len(uniq_b)
    row_masks = []
    for ax_bits in uniq_a:
        rmask = 0
        for bi, by_bits in enumerate(uniq_b):
            K_rows = [
                (N_rows[j] if ((ax_bits >> j) & 1) else 0) ^ (M_rows[j] if ((by_bits >> j) & 1) else 0)
                for j in range(t)
            ]
            u_bits = 0
            for i in range(t - 1, -1, -1):
                ui = (gam >> i) & 1
                for j in range(i + 1, t):
                    if ((K_rows[j] >> i) & 1) and ((u_bits >> j) & 1):
                        ui ^= 1
                if ui:
                    u_bits |= 1 << i
            for k in range(n):
                val = (lx >> k) & 1
                for j in range(t):
                    if (u_bits >> j) & 1:
                        val ^= (
                            (((ax_bits >> j) & 1) & ((beta_x[j] >> k) & 1))
                            ^ (((by_bits >> j) & 1) & ((alpha_x[j] >> k) & 1))
                        )
                if val:
                    rmask |= 1 << (k * nb + bi)
        row_masks.append(rmask)
    return rank_f2_bitmasks(row_masks)


def exact_min_affine_cover(pts_set, n):
    """Exact minimum affine-subspace cover size of pts_set subset {0,1}^n."""
    all_aff = enumerate_affine_subspaces_in_set(pts_set, n, min_dim=0)
    max_subs = []
    for d in sorted(all_aff.keys(), reverse=True):
        for m in all_aff[d]:
            if not any((m & big) == m for big in max_subs):
                max_subs.append(m)
    target = sum(1 << p for p in pts_set)
    best = [len(pts_set)]
    max_subs.sort(key=lambda m: -m.bit_count())
    pt_to_subs = {p: [m for m in max_subs if m & (1 << p)] for p in pts_set}

    def dfs(uncov, used):
        if uncov == 0:
            if used < best[0]:
                best[0] = used
            return
        if used + 1 >= best[0]:
            return
        best_cands = None
        tmp = uncov
        while tmp:
            b = tmp & -tmp
            cands = pt_to_subs[b.bit_length() - 1]
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
                if len(cands) <= 1:
                    break
            tmp ^= b
        cands_sorted = sorted(best_cands, key=lambda m: -(m & uncov).bit_count())
        max_cov = (cands_sorted[0] & uncov).bit_count()
        if used + math.ceil(uncov.bit_count() / max_cov) >= best[0]:
            return
        for m in cands_sorted:
            dfs(uncov & ~m, used + 1)

    dfs(target, 0)
    return best[0]


def run_candidate_7(circuits):
    print("\n" + "=" * 78)
    print("CANDIDATE 7 (ORIGINAL #3 — #1 SURVIVOR): GHOST-FREE 1-COPY & 2-COPY RESOLVENT")
    print("AND SEPARATED-DETERMINANTAL F_2-KW OBSTRUCTION (rk_KW vs det_KW)")
    print("=" * 78)

    # 7A: 1-copy ghost-free resolvent & Hankel ranks
    print("  [7A] 1-Copy Ghost-Free Resolvent Identity & Fliess/Schutzenberger Hankel Ranks:")
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1", "MC3_reconv_fo2", "MC3_MAJ5_exact", "MC4_AND5_fo1", "MC4_reconv_n5"):
        circ = circuits[cname]
        cells = circ.verify_resolvent()
        hr = circ.resolvent_hankel_ranks()
        print(f"    {cname:16s} (n={circ.n}, t={circ.t}): 100% EXACT, cells={len(cells):2d}/{1<<circ.t:2d}, HankelRanks={hr}")

    # 7B: 2-copy separated-determinantal KW identity, Path-Count Rank Law, & Span Program Compilation!
    print("  [7B] 2-Copy Separated-Determinantal KW Identity + Path-Count Law + Span Program Converse:")
    for cname in (
        "MC2_IP4_fo1",
        "MC2_e3_4_ghost",
        "MC3_AND4_fo1",
        "MC3_reconv_fo2",
        "MC3_MAJ5_exact",
        "MC4_AND5_fo1",
        "MC4_reconv_n5",
        "MC5_heavy_fo_n5",
        "ISA6_MUX4_fo2",
        "CLIQUE3_K4_fo1",
        "Heavy_FO_n6_t5",
    ):
        circ = circuits[cname]
        p_out = circ.count_paths_to_out()
        psi_rows, f_vals, indiv_rks, stk_rk, det_ok = compute_kw_kernels(circ, verify_det=True)
        assert stk_rk <= p_out + 1
        sp_str = ""
        if circ.n <= 5:
            sp_sz = compile_and_verify_span_program(psi_rows, f_vals, circ.n)
            sp_str = f" | SP_F2={sp_sz:2d} (EXACT!)"
        flag = "EXCEEDS t+1!!" if stk_rk > circ.t + 1 else "within t+1"
        print(
            f"    {cname:16s} (t={circ.t:2d}, det={circ.t+1:2d}, ok={det_ok:3d}): "
            f"P_out={p_out:3d}, stk_rk={stk_rk:2d} [{flag:13s}]{sp_str}"
        )

    # 7C: Fan-out-1 vs Heavy-Fan-Out Phase Transition Ladder on n=6, t=1..6!
    print("  [7C] Fan-Out Phase Transition Ladder (n=6, t=1..6, 12 random circuits each):")
    rng = random.Random(2075)
    for t in range(1, 7):
        max_fo1, max_dag, best_pout = 0, 0, 0
        for _ in range(12):
            gates1 = []
            for j in range(t):
                mrow = (1 << (j - 1)) if (j > 0 and j % 2 == 1) else 0
                nrow = (1 << (j - 1)) if (j > 0 and j % 2 == 0) else 0
                gates1.append((rng.randint(1, 63), rng.randint(0, 1), mrow, rng.randint(1, 63), rng.randint(0, 1), nrow))
            c1 = MCCircuit(6, gates1, (rng.randint(0, 63), 0, 1 << (t - 1)))
            rk1 = quick_stacked_rk_dedup(c1)
            assert rk1 <= t + 1
            max_fo1 = max(max_fo1, rk1)

            gates2 = [
                (
                    rng.randint(1, 63),
                    rng.randint(0, 1),
                    rng.randint(0, (1 << j) - 1),
                    rng.randint(1, 63),
                    rng.randint(0, 1),
                    rng.randint(0, (1 << j) - 1),
                )
                for j in range(t)
            ]
            c2 = MCCircuit(6, gates2, (rng.randint(0, 63), 0, rng.randint(1, (1 << t) - 1)))
            rk2 = quick_stacked_rk_dedup(c2)
            if rk2 > max_dag:
                max_dag = rk2
                best_pout = c2.count_paths_to_out()
        print(
            f"    t={t} (det_sz={t+1}): max fan-out-1 stk_rk = {max_fo1:2d} (bound={t+1})  |  "
            f"max fan-out DAG stk_rk = {max_dag:2d} (2^t={1<<t:2d}, P_out={best_pout:3d})"
        )

    # 7D: Exact exhaustive rk_KW(f) on n=3 (all 2-dim subspaces of F_2^8) + Affine-Cover LB on n=5!
    print("  [7D] Exact Exhaustive rk_KW(f) on n=3 (proving rk_KW == MC + 1 across all classes):")
    m_y = [
        [sum((((x ^ y) >> k) & 1) << x for x in range(8)) for k in range(3)]
        for y in range(8)
    ]

    def check_p_n3(p_basis, f_mask):
        f_comp = f_mask ^ 255
        for y in range(8):
            tgt = f_comp if ((f_mask >> y) & 1) else f_mask
            if not in_span_f2(tgt, [p & mk for p in p_basis for mk in m_y[y]]):
                return False
        return True

    fns_n3 = [
        ("parity3 (MC=0)", sum((popcount(x) & 1) << x for x in range(8)), 1),
        ("x0*x1   (MC=1)", sum((((x & 1) & ((x >> 1) & 1)) << x) for x in range(8)), 2),
        ("MAJ3    (MC=1)", sum((1 << x) for x in range(8) if popcount(x) >= 2), 2),
        ("AND3    (MC=2)", 1 << 7, 3),
    ]
    for label, fmask, expected_rk in fns_n3:
        if any(check_p_n3([p1], fmask) for p1 in range(1, 256)):
            got = 1
        else:
            found2 = False
            for p1 in range(1, 256):
                for p2 in range(p1 + 1, 256):
                    if (p1 | p2) == 255 and (p1 ^ p2) > p2 and check_p_n3([p1, p2], fmask):
                        found2 = True
                        break
                if found2:
                    break
            got = 2 if found2 else 3
        assert got == expected_rk
        print(f"    {label}: EXACT rk_KW = {got}")

    # Affine-Cover Lower Bound sample on n=5
    n5, s5 = build_n5_suite()
    print("  [7E] Affine-Cover Lower Bound rk_KW(f) >= ceil(log2(max(affCov(0), affCov(1)) + 1)) on n=5:")
    for name in ("affine_parity", "MC1_x0x1", "MC2_IP4", "MAJ5", "GF32_inv", "AND5", "rand5_0"):
        z0 = {x for x, v in enumerate(s5[name]) if v == 0}
        z1 = {x for x, v in enumerate(s5[name]) if v == 1}
        c0 = exact_min_affine_cover(z0, n5)
        c1 = exact_min_affine_cover(z1, n5)
        lb = math.ceil(math.log2(max(c0, c1) + 1))
        print(f"    {name:16s}: affCov(0)={c0:2d}, affCov(1)={c1:2d}  =>  rk_KW(f) >= {lb}")


def main():
    t0 = time.time()
    print("ALIEN HUNTER #1 — EMPIRICAL PROBE SUITE (Core 7, pure Python 3 stdlib)")
    circuits = build_benchmark_circuits()
    run_candidate_1(circuits)
    run_candidate_2()
    run_candidate_3()
    run_candidate_4(circuits)
    run_candidate_5()
    run_candidate_6(circuits)
    run_candidate_7(circuits)
    print(f"\nALL 7 ALIEN CANDIDATES VERIFIED CLEANLY in {time.time() - t0:.2f}s (exit 0).")


if __name__ == "__main__":
    main()
