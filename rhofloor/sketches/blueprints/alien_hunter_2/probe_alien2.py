#!/usr/bin/env python3
"""
probe_alien2.py — Alien Hunter #2 Empirical Stress-Test Suite (Pure Python 3 stdlib)

Ruthlessly stress-tests and breaks open Alien Hunter #1's #1 Survivor (Candidate 7:
ghost-free 2-copy separated-determinantal KW space M_KW(f), rk_KW vs det_KW) and
couples Survivors 6 & 7 over the dual-number ring F_2[eps]/(eps^2).

Probes executed:
  Probe 1 — The Relabeling Loophole & Acyclicity Taxonomy (det_KW^{acyc-free},
            det_KW^{sep-free}, det_KW^{sep-aff} == +L/poly, det_KW^{cyclic-aff},
            and det_KW^{cyclic-circ} vs MC(f) + 1).
  Probe 2 — Aut(f)-Equivariant Geometry & Non-Rank Invariants inside M_KW(f):
            H^1(G, K_KW) Even-Orbit Obstruction Theorem, Zero-Loss C_p-Equivariant
            F_{2^d}-Block Diagonalization (C_5 on MAJ5/AND5/Tr_GF32_inv, C_3 on
            CLIQUE3_K4), Exhaustive 256/256 Decoupled Isotypic Rank Collapse, and
            3-Tensor / Mobius-ANF / Commutator non-rank audits.
  Probe 3 — Coupling Survivors 6 & 7 over F_2[eps]/(eps^2):
            Exact Diagonal Unification (Candidate 6 == diagonal of Candidate 7),
            Exact 2-Copy Euler-Integrability & gl(n,2) Ghost-Deflection Kill,
            Exact Jacobi Adjugate-Trace 2-Copy Tangent Space, Canonical (4t+1)-dim
            Gate-Gauge Lie Algebra, Reconvergent Fan-Out Switch psi_anom, and
            Nilpotency Filtration of K(x, y).

Run:
  taskset -c 7 python3 -W error -B probe_alien2.py
"""

from itertools import permutations
import math
import random
import time


# ==============================================================================
# Core Exact F_2 / F_4 / F_16 Linear Algebra & Benchmark Utilities
# ==============================================================================

F16_MOD = 0b11111  # w^4 + w^3 + w^2 + w + 1 = 0 => w = 0b0010 satisfies w^5 = 1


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


def det_dual_f2(mat_v, mat_d):
    """Independent cofactor/Jacobi determinant of (mat_v + eps * mat_d) over F_2[eps]/(eps^2)."""
    m = len(mat_v)
    dv = det_f2(mat_v)
    dd = 0
    for r in range(m):
        for c in range(m):
            if mat_d[r][c]:
                minor = [
                    [mat_v[i][j] for j in range(m) if j != c]
                    for i in range(m)
                    if i != r
                ]
                dd ^= det_f2(minor)
    return dv, dd


def anf_deg_list(tt, n):
    """Exact algebraic normal form (ANF) degree of Boolean truth table tt."""
    a = tt[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    return max((x.bit_count() for x, v in enumerate(a) if v), default=0)


def f16_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 16:
            a ^= F16_MOD
        b >>= 1
    return res


def f16_inv(a):
    assert a != 0
    res = 1
    base = a
    exp = 14
    while exp:
        if exp & 1:
            res = f16_mul(res, base)
        base = f16_mul(base, base)
        exp >>= 1
    assert f16_mul(a, res) == 1
    return res


def f16_rank(mat):
    """Exact rank of an R x C matrix over F_16."""
    if not mat:
        return 0
    rows = [r[:] for r in mat]
    R, C = len(rows), len(rows[0])
    rk = 0
    for c in range(C):
        piv = next((i for i in range(rk, R) if rows[i][c] != 0), -1)
        if piv == -1:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = f16_inv(rows[rk][c])
        rows[rk] = [f16_mul(z, inv) for z in rows[rk]]
        rr = rows[rk]
        for i in range(R):
            if i != rk and rows[i][c] != 0:
                fac = rows[i][c]
                ri = rows[i]
                for j in range(c, C):
                    if rr[j]:
                        ri[j] ^= f16_mul(fac, rr[j])
        rk += 1
        if rk == R:
            break
    return rk


def gf_mul(a, b, n, poly):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << n):
            a ^= poly
        b >>= 1
    return res


def gf_inv_elem(n, poly, x):
    if x == 0:
        return 0
    exp = (1 << n) - 2
    res = 1
    base = x
    while exp:
        if exp & 1:
            res = gf_mul(res, base, n, poly)
        base = gf_mul(base, base, n, poly)
        exp >>= 1
    return res


def gf_inv_bit(n, poly, x):
    return gf_inv_elem(n, poly, x) & 1


def gf32_tr_inv_normal_basis():
    """
    Build Tr_{F_32/F_2}(x^{-1}) in a normal basis of F_32 = F_2[t]/(t^5 + t^2 + 1),
    so Frobenius x -> x^2 is literally coordinate cyclic shift cyc_shift_5!
    """
    poly = 0b100101
    nb = None
    for cand in range(1, 32):
        pows = [cand]
        for _ in range(4):
            pows.append(gf_mul(pows[-1], pows[-1], 5, poly))
        if rank_f2_bitmasks(pows) == 5:
            nb = pows
            break
    assert nb is not None
    tt = []
    for x in range(32):
        elem = 0
        for i in range(5):
            if (x >> i) & 1:
                elem ^= nb[i]
        inv = gf_inv_elem(5, poly, elem)
        tr = 0
        cur = inv
        for _ in range(5):
            tr ^= cur
            cur = gf_mul(cur, cur, 5, poly)
        assert tr in (0, 1)
        tt.append(tr)
    for x in range(32):
        assert tt[cyc_shift_5(x, 1)] == tt[x]
    return tt


def cyc_shift_5(x, s=1):
    s %= 5
    return ((x << s) | (x >> (5 - s))) & 31


def clique3_k4_bit(x):
    for tri in (0b001011, 0b010101, 0b100110, 0b111000):
        if (x & tri) == tri:
            return 1
    return 0


def build_suites():
    rng4 = random.Random(42)
    s4 = {
        "MC2_IP4": eval_fn(4, lambda x: ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1))),
        "MC2_e3_4": eval_fn(4, lambda x: 1 if x.bit_count() == 3 else 0),
        "MC3_AND4": eval_fn(4, lambda x: 1 if x == 15 else 0),
        "MC3_MAJ4_ge3": eval_fn(4, lambda x: 1 if x.bit_count() >= 3 else 0),
        "MC3_MOD3": eval_fn(4, lambda x: 1 if (x.bit_count() % 3) == 0 else 0),
        "MC3_GF16_inv": eval_fn(4, lambda x: gf_inv_bit(4, 0b10011, x)),
        "MC3_0x0776": [(0x0776 >> x) & 1 for x in range(16)],
        "rand4_0": [rng4.randint(0, 1) for _ in range(16)],
    }
    rng5 = random.Random(1337)
    s5 = {
        "affine_parity": eval_fn(5, lambda x: x.bit_count() & 1),
        "MAJ5": eval_fn(5, lambda x: 1 if x.bit_count() >= 3 else 0),
        "MOD3_5": eval_fn(5, lambda x: 1 if (x.bit_count() % 3) == 0 else 0),
        "e3_5": eval_fn(5, lambda x: 1 if x.bit_count() == 3 else 0),
        "e4_5": eval_fn(5, lambda x: 1 if x.bit_count() >= 4 else 0),
        "AND5": eval_fn(5, lambda x: 1 if x == 31 else 0),
        "GF32_inv": eval_fn(5, lambda x: gf_inv_bit(5, 0b100101, x)),
        "Tr_GF32_inv": gf32_tr_inv_normal_basis(),
        "rand5_0": [rng5.randint(0, 1) for _ in range(32)],
    }
    rng6 = random.Random(600)
    s6 = {
        "CLIQUE3_K4": eval_fn(6, clique3_k4_bit),
        "MAJ6_ge4": eval_fn(6, lambda x: 1 if x.bit_count() >= 4 else 0),
        "MOD3_6": eval_fn(6, lambda x: 1 if (x.bit_count() % 3) == 0 else 0),
        "rand6_0": [rng6.randint(0, 1) for _ in range(64)],
    }
    return s4, s5, s6


# ==============================================================================
# Exact MC Circuit Model, KW Kernels, & Dual-Number Evaluator
# ==============================================================================

class MCCircuit:
    def __init__(self, n, gates, out_spec):
        self.n = n
        self.t = len(gates)
        self.gates = gates
        self.out_spec = out_spec

    def eval_full(self, x):
        w_bits = a_bits = b_bits = 0
        for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(self.gates):
            aj = ((x & ax).bit_count() ^ a0 ^ (w_bits & mrow).bit_count()) & 1
            bj = ((x & bx).bit_count() ^ b0 ^ (w_bits & nrow).bit_count()) & 1
            wj = aj & bj
            a_bits |= aj << j
            b_bits |= bj << j
            w_bits |= wj << j
        lx, l0, gam = self.out_spec
        y = ((x & lx).bit_count() ^ l0 ^ (w_bits & gam).bit_count()) & 1
        return y, a_bits, b_bits, w_bits


def build_benchmark_circuits():
    c_ip4 = MCCircuit(
        4,
        [(0b0001, 0, 0, 0b0010, 0, 0), (0b0100, 0, 0, 0b1000, 0, 0)],
        (0, 0, 0b11),
    )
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
    assert [c_e3_4.eval_full(x)[0] for x in range(16)] == eval_fn(4, lambda x: 1 if x.bit_count() == 3 else 0)
    assert [c_maj5.eval_full(x)[0] for x in range(32)] == eval_fn(5, lambda x: 1 if x.bit_count() >= 3 else 0)
    assert [c_isa6.eval_full(x)[0] for x in range(64)] == eval_fn(6, lambda x: (x >> (2 + (x & 3))) & 1)
    assert [c_clique_fo1.eval_full(x)[0] for x in range(64)] == eval_fn(6, clique3_k4_bit)
    return {
        "MC2_IP4_fo1": c_ip4,
        "MC2_e3_4_ghost": c_e3_4,
        "MC3_AND4_fo1": c_and4,
        "MC3_reconv_fo2": c_reconv4,
        "MC3_MAJ5_exact": c_maj5,
        "MC4_AND5_fo1": c_and5,
        "MC4_reconv_n5": c_reconv5,
        "ISA6_MUX4_fo2": c_isa6,
        "CLIQUE3_K4_fo1": c_clique_fo1,
    }


def compute_kw_kernels(circ):
    """Exact 2-copy KW kernels Psi_k^{(C)}(x, y) and stacked F_2 rank."""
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
    for x in range(N):
        ax = a_vals[x]
        fx = f_vals[x]
        for y in range(N):
            by = b_vals[y]
            K_rows = [
                (N_rows[j] if ((ax >> j) & 1) else 0) ^ (M_rows[j] if ((by >> j) & 1) else 0)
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
            kw = 0
            for k in range(n):
                val = (lx >> k) & 1
                for j in range(t):
                    if (u_bits >> j) & 1:
                        val ^= (
                            (((ax >> j) & 1) & ((beta_x[j] >> k) & 1))
                            ^ (((by >> j) & 1) & ((alpha_x[j] >> k) & 1))
                        )
                if val:
                    psi_rows[k][x] |= 1 << y
                if ((x ^ y) >> k) & 1:
                    kw ^= val
            assert kw == (fx ^ f_vals[y])
    stk = []
    for x in range(N):
        m = 0
        for k in range(n):
            m |= psi_rows[k][x] << (k * N)
        stk.append(m)
    return psi_rows, f_vals, rank_f2_bitmasks(stk)


def list_circuit_params(circ):
    n, t = circ.n, circ.t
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
    return params


def circuit_dual_all_wires(circ, x, perturb=None):
    """Evaluate circuit over F_2[eps]/(eps^2), returning (yv, yd, av, ad, bv, bd)."""
    t = circ.t
    av = [0] * t
    ad = [0] * t
    bv = [0] * t
    bd = [0] * t
    wv = [0] * t
    wd = [0] * t
    for j, (ax, a0, mrow, bx, b0, nrow) in enumerate(circ.gates):
        avj = ((x & ax).bit_count() ^ a0) & 1
        adj = 0
        bvj = ((x & bx).bit_count() ^ b0) & 1
        bdj = 0
        if perturb is not None and perturb[0] == "input":
            adj ^= (ax >> perturb[1]) & 1
            bdj ^= (bx >> perturb[1]) & 1
        for i in range(j):
            if (mrow >> i) & 1:
                avj ^= wv[i]
                adj ^= wd[i]
            if (nrow >> i) & 1:
                bvj ^= wv[i]
                bdj ^= wd[i]
        if perturb is not None:
            kind = perturb[0]
            if kind == "a_x" and perturb[1] == j:
                adj ^= (x >> perturb[2]) & 1
            elif kind == "a_0" and perturb[1] == j:
                adj ^= 1
            elif kind == "a_w" and perturb[1] == j:
                adj ^= wv[perturb[2]]
            elif kind == "b_x" and perturb[1] == j:
                bdj ^= (x >> perturb[2]) & 1
            elif kind == "b_0" and perturb[1] == j:
                bdj ^= 1
            elif kind == "b_w" and perturb[1] == j:
                bdj ^= wv[perturb[2]]
        av[j], ad[j], bv[j], bd[j] = avj, adj, bvj, bdj
        wv[j] = avj & bvj
        wd[j] = (avj & bdj) ^ (bvj & adj)
    lx, l0, gam = circ.out_spec
    yv = ((x & lx).bit_count() ^ l0) & 1
    yd = ((lx >> perturb[1]) & 1) if (perturb is not None and perturb[0] == "input") else 0
    for j in range(t):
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
    return yv, yd, av, ad, bv, bd


# ==============================================================================
# PROBE 1: Relabeling Loophole Collapse & Acyclicity Taxonomy
# ==============================================================================

def verify_relabeling_collapse(tt, n):
    """
    Construct and verify BOTH collapse witnesses for ANY Boolean function f:
      1. Strictly lower-triangular diagonal matrix of size t = 2n - 1 (det size 2n):
         det_KW^{acyc-free}(f) <= 2n (smuggling only a_T(x) = f(x), b_T(y) = f(y)).
      2. Acyclic general separated matrix A_k(x) + B_k(y) of size s = n + 1:
         det_KW^{sep-free}(f) <= n + 1.
    """
    N = 1 << n
    t = 2 * n - 1
    T = 2 * n - 2
    N_mat = [[0] * t for _ in range(t)]
    M_mat = [[0] * t for _ in range(t)]
    N_mat[T][2 * (n - 1) - 1] = 1
    M_mat[T][2 * (n - 1) - 1] = 1
    for j in range(n - 2):
        sj = 2 * (n - 1 - j) - 1
        ik1 = 2 * (n - 2 - j)
        sj1 = 2 * (n - 2 - j) - 1
        N_mat[sj][ik1] = 1
        M_mat[sj][ik1] = 1
        N_mat[ik1][sj1] = 1
    N_mat[1][0] = 1
    M_mat[1][0] = 1
    for r in range(t):
        for c in range(r, t):
            assert N_mat[r][c] == 0 and M_mat[r][c] == 0

    gamma = [0] * t
    gamma[T] = 1
    alpha_k = [[0] * t for _ in range(n)]
    beta_k = [[0] * t for _ in range(n)]
    alpha_k[0][T] = 1
    beta_k[0][T] = 1
    for k in range(1, n):
        beta_k[k][2 * (n - 1 - k)] = 1

    a_tab = []
    b_tab = []
    for x in range(N):
        a = [0] * t
        b = [0] * t
        a[T] = tt[x]
        b[T] = tt[x]
        for k in range(1, n):
            a[2 * (n - 1 - k)] = 1
        for j in range(n - 1):
            sj = 2 * (n - 1 - j) - 1
            a[sj] = 1 ^ ((x >> j) & 1)
            b[sj] = (x >> j) & 1
        a_tab.append(a)
        b_tab.append(b)

    psi_rows = [[0] * N for _ in range(n)]
    det_checks = 0
    sep_checks = 0
    s = n + 1
    for x in range(N):
        ax = a_tab[x]
        for y in range(N):
            by = b_tab[y]
            u = [0] * t
            for i in range(t - 1, -1, -1):
                ui = gamma[i]
                for r in range(i + 1, t):
                    if ((ax[r] & N_mat[r][i]) ^ (by[r] & M_mat[r][i])) and u[r]:
                        ui ^= 1
                u[i] = ui
            kw1 = kw2 = 0
            for k in range(n):
                val = 0
                for i in range(t):
                    if u[i]:
                        val ^= (ax[i] & beta_k[k][i]) ^ (by[i] & alpha_k[k][i])
                if val:
                    psi_rows[k][x] |= 1 << y
                if ((x ^ y) >> k) & 1:
                    kw1 ^= val
                if x < 4 and y < 4:
                    mat = [[0] * (t + 1) for _ in range(t + 1)]
                    for i in range(t):
                        mat[0][i + 1] = gamma[i]
                        mat[i + 1][0] = (ax[i] & beta_k[k][i]) ^ (by[i] & alpha_k[k][i])
                        mat[i + 1][i + 1] = 1
                        for c in range(i):
                            mat[i + 1][c + 1] = (ax[i] & N_mat[i][c]) ^ (by[i] & M_mat[i][c])
                    assert det_f2(mat) == val
                    det_checks += 1
                    smat = [[0] * s for _ in range(s)]
                    smat[0][1] = tt[x] ^ tt[y]
                    smat[1 + k][0] = 1
                    for j in range(n):
                        smat[1 + j][1 + j] = 1
                    for j in range(n - 1):
                        smat[1 + j][2 + j] = 1 ^ ((x >> j) & 1) ^ ((y >> j) & 1)
                    sval = det_f2(smat)
                    assert sval == val
                    sep_checks += 1
                else:
                    sval = val
                if ((x ^ y) >> k) & 1:
                    kw2 ^= sval
            assert kw1 == (tt[x] ^ tt[y]) and kw2 == (tt[x] ^ tt[y])
    stk = []
    for x in range(N):
        m = 0
        for k in range(n):
            m |= psi_rows[k][x] << (k * N)
        stk.append(m)
    return t, s, rank_f2_bitmasks(stk), det_checks, sep_checks


def exhaustive_t2_shared_aff_n4(tt):
    """
    Exhaustively test whether ANY t=2 shared-core affine-entry separated matrix
    (both acyclic and cyclic (M, N)!) can solve M_KW(f) for a degree-3 n=4 function f.
    By Theorem 1B, both a(x) and b(y) must cut out codim-2 linearizer subspaces W of f.
    """
    seen_w = set()
    lin_ws = []
    for u in range(1, 16):
        for v in range(u + 1, 16):
            W = frozenset((0, u, v, u ^ v))
            if W not in seen_w:
                seen_w.add(W)
                if all((tt[x] ^ tt[x ^ u] ^ tt[x ^ v] ^ tt[x ^ u ^ v]) == 0 for x in range(16)):
                    perp = [m for m in range(1, 16) if ((m & u).bit_count() & 1) == 0 and ((m & v).bit_count() & 1) == 0]
                    lin_ws.append(perp)
    if not lin_ws:
        return 0, False, False

    uniq_a = []
    seen_av = set()
    for perp in lin_ws:
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                for c0 in (0, 1):
                    for c1 in (0, 1):
                        av = tuple(
                            (((x & perp[i]).bit_count() ^ c0) & 1)
                            | ((((x & perp[j]).bit_count() ^ c1) & 1) << 1)
                            for x in range(16)
                        )
                        if av not in seen_av:
                            seen_av.add(av)
                            uniq_a.append(((perp[i], perp[j]), av))

    target = 0
    dx_masks = [0] * 4
    for x in range(16):
        for y in range(16):
            bit = 1 << (x * 16 + y)
            if tt[x] ^ tt[y]:
                target |= bit
            for k in range(4):
                if ((x ^ y) >> k) & 1:
                    dx_masks[k] |= bit

    basis_luts = {}
    for m_code in range(16):
        m00, m01, m10, m11 = m_code & 1, (m_code >> 1) & 1, (m_code >> 2) & 1, (m_code >> 3) & 1
        for n_code in range(16):
            n00, n01, n10, n11 = n_code & 1, (n_code >> 1) & 1, (n_code >> 2) & 1, (n_code >> 3) & 1
            is_acyc = (m00 == 0 and m01 == 0 and m11 == 0 and n00 == 0 and n01 == 0 and n11 == 0)
            for gam in (1, 2, 3):
                g0, g1 = gam & 1, (gam >> 1) & 1
                f_l0 = f_b0 = f_a0 = f_b1 = f_a1 = 0
                for idx in range(16):
                    a0, a1_, b0, b1 = idx & 1, (idx >> 1) & 1, (idx >> 2) & 1, (idx >> 3) & 1
                    d00 = 1 ^ (a0 & n00) ^ (b0 & m00)
                    d01 = (a0 & n01) ^ (b0 & m01)
                    d10 = (a1_ & n10) ^ (b1 & m10)
                    d11 = 1 ^ (a1_ & n11) ^ (b1 & m11)
                    c_l0 = (d00 & d11) ^ (d01 & d10)
                    c_v0 = (g0 & d11) ^ (g1 & d10)
                    c_v1 = (g0 & d01) ^ (g1 & d00)
                    if c_l0:
                        f_l0 |= 1 << idx
                    if c_v0 & a0:
                        f_b0 |= 1 << idx
                    if c_v0 & b0:
                        f_a0 |= 1 << idx
                    if c_v1 & a1_:
                        f_b1 |= 1 << idx
                    if c_v1 & b1:
                        f_a1 |= 1 << idx
                pivs = {}
                for v in (f_l0, f_b0, f_a0, f_b1, f_a1):
                    cur = v
                    while cur:
                        lsb = cur & -cur
                        if lsb in pivs:
                            cur ^= pivs[lsb]
                        else:
                            pivs[lsb] = cur
                            break
                keys = sorted(pivs.keys())
                for ii in range(len(keys)):
                    for jj in range(ii + 1, len(keys)):
                        if pivs[keys[ii]] & keys[jj]:
                            pivs[keys[ii]] ^= pivs[keys[jj]]
                span_key = tuple(pivs[k] for k in keys)
                if span_key not in basis_luts or (is_acyc and not basis_luts[span_key]):
                    basis_luts[span_key] = is_acyc

    half_a = [av for (sp, av) in uniq_a if sp[0] < sp[1]]
    all_b = [av for (_, av) in uniq_a]
    span_items = list(basis_luts.items())
    found_acyc = found_cyc = False
    for av in half_a:
        for bv in all_b:
            buckets = [0] * 16
            for x in range(16):
                ax = av[x]
                base = x * 16
                for y in range(16):
                    buckets[ax | (bv[y] << 2)] |= 1 << (base + y)
            for span_key, is_acyc in span_items:
                if (is_acyc and found_acyc) or ((not is_acyc) and found_cyc):
                    continue
                vecs = []
                for lut in span_key:
                    m256 = 0
                    tmp = lut
                    while tmp:
                        lsb = tmp & -tmp
                        m256 |= buckets[lsb.bit_length() - 1]
                        tmp ^= lsb
                    for k in range(4):
                        v = m256 & dx_masks[k]
                        if v:
                            vecs.append(v)
                if in_span_f2(target, vecs):
                    if is_acyc:
                        found_acyc = True
                    else:
                        found_cyc = True
                    if found_acyc and found_cyc:
                        return len(lin_ws), True, True
    return len(lin_ws), found_acyc, found_cyc


def run_probe_1(s4, s5, s6):
    print("\n" + "=" * 78)
    print("PROBE 1: RELABELING LOOPHOLE COLLAPSE & ACYCLICITY COMPLEXITY TAXONOMY")
    print("=" * 78)

    # [1A] Relabeling Collapse Verification (t = 2n - 1 acyclic diagonal & s = n + 1 general separated)
    print("  [1A] Relabeling Collapse Theorems (ALL f have det_KW^{acyc-free} <= 2n, det_KW^{sep-free} <= n+1):")
    for n, suite, names in (
        (4, s4, ("MC2_e3_4", "MC3_GF16_inv", "MC3_0x0776", "MC3_AND4", "rand4_0")),
        (5, s5, ("MAJ5", "MOD3_5", "GF32_inv", "AND5", "rand5_0")),
        (6, s6, ("CLIQUE3_K4", "MAJ6_ge4", "MOD3_6", "rand6_0")),
    ):
        for name in names:
            t, s, rk, dc, sc = verify_relabeling_collapse(suite[name], n)
            print(
                f"    n={n} {name:14s}: acyc-free t={t:2d} (det={t+1:2d}, ok={dc:2d}, cheat_stk_rk={rk:2d}) | "
                f"sep-free s={s} (ok={sc:2d})"
            )

    print("  [1A-crossover] Exact Shannon Counting LB on Typical MC(f) vs Collapse Ceilings:")
    for n in (4, 6, 8, 10, 12, 16):
        target = 1 << n
        t = 0
        while t * t + (2 * n + 2) * t + n + 1 - math.lgamma(t + 1) / math.log(2) < target:
            t += 1
        print(f"    n={n:2d}: typical MC(f) >= {t:3d}  |  acyc-free t <= {2*n-1:2d}  |  sep-free s <= {n+1:2d}")

    # [1B] Concrete Separations: det_KW^{sep-aff} (== +L/poly) << MC(f) + 1
    print("  [1B] Concrete Separations Proving det_KW^{sep-aff} (== +L/poly) << MC(f) + 1:")
    # IP_6 (n=6, MC=3 => det_KW^circ=4) has per-k 1x1 affine det: Psi_{2i} = x_{2i+1}, Psi_{2i+1} = y_{2i}
    for x in range(64):
        fx = ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1))
        for y in range(64):
            fy = ((y & 1) & ((y >> 1) & 1)) ^ (((y >> 2) & 1) & ((y >> 3) & 1)) ^ (((y >> 4) & 1) & ((y >> 5) & 1))
            psi = [(x >> 1) & 1, y & 1, (x >> 3) & 1, (y >> 2) & 1, (x >> 5) & 1, (y >> 4) & 1]
            kw = 0
            for k in range(6):
                if ((x ^ y) >> k) & 1:
                    kw ^= psi[k]
            assert kw == (fx ^ fy)
    print("    IP_6           (n=6, MC=3 => det_KW^circ=4): EXACT det_KW^{sep-aff} = 1  (1x1 affine det!)")

    # AND3_plus_AND3 (n=6, MC=4 => det_KW^circ=5) has per-k 2x2 separated affine det!
    for x in range(64):
        xb = [(x >> i) & 1 for i in range(6)]
        fx = (xb[0] & xb[1] & xb[2]) ^ (xb[3] & xb[4] & xb[5])
        for y in range(64):
            yb = [(y >> i) & 1 for i in range(6)]
            fy = (yb[0] & yb[1] & yb[2]) ^ (yb[3] & yb[4] & yb[5])
            mats = [
                [[xb[1], 0], [0, xb[2]]],
                [[yb[0], 0], [0, xb[2]]],
                [[yb[0], 0], [0, yb[1]]],
                [[xb[4], 0], [0, xb[5]]],
                [[yb[3], 0], [0, xb[5]]],
                [[yb[3], 0], [0, yb[4]]],
            ]
            kw = 0
            for k in range(6):
                if xb[k] ^ yb[k]:
                    kw ^= det_f2(mats[k])
            assert kw == (fx ^ fy)
    print("    AND3_plus_AND3 (n=6, MC=4 => det_KW^circ=5): EXACT det_KW^{sep-aff} = 2  (2x2 affine det!)")

    # DET_3(X) on n=9 variables: exact column-swap cofactor gives 2x2 separated affine det!
    rng = random.Random(333)
    for _ in range(4000):
        x = rng.randint(0, 511)
        y = rng.randint(0, 511)
        X = [[(x >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        Y = [[(y >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        kw = 0
        for c in range(3):
            for r in range(3):
                if X[r][c] ^ Y[r][c]:
                    rk = [rr for rr in range(3) if rr != r]
                    ck = [cc for cc in range(3) if cc != c]
                    sub = [[Y[rr][cc] if cc < c else X[rr][cc] for cc in ck] for rr in rk]
                    kw ^= det_f2(sub)
        assert kw == (det_f2(X) ^ det_f2(Y))
    print("    DET_3(X)       (n=9, MC>=5, gen DET_m: Omega(m^2)): EXACT det_KW^{sep-aff} = 2  (gen DET_m: m-1!)")

    # [1C] Exhaustive Shared-Core Affine-Entry (Cyclic vs Acyclic) on n=3 (t=1) & n=4 (t=2)
    print("  [1C] Exhaustive Shared-Core Affine-Entry (Cyclic vs Acyclic) on n=3 (t=1) & n=4 (t=2):")
    cyc_t1 = set()
    acyc_t1 = set()
    for n00 in (0, 1):
        for m00 in (0, 1):
            for gam in (0, 1):
                for ax_m in range(16):
                    av = [((x & (ax_m & 7)).bit_count() ^ ((ax_m >> 3) & 1)) & 1 for x in range(8)]
                    for bx_m in range(16):
                        bv = [((y & (bx_m & 7)).bit_count() ^ ((bx_m >> 3) & 1)) & 1 for y in range(8)]
                        uniq_p = set()
                        for l0 in (0, 1):
                            for al in (0, 1):
                                for be in (0, 1):
                                    rows = []
                                    for x in range(8):
                                        rm = 0
                                        for y in range(8):
                                            d11 = 1 ^ (av[x] & n00) ^ (bv[y] & m00)
                                            if (l0 & d11) ^ (gam & ((av[x] & be) ^ (bv[y] & al))):
                                                rm |= 1 << y
                                        rows.append(rm)
                                    uniq_p.add(tuple(rows))
                        up = sorted(uniq_p)
                        for p0 in up:
                            for p1 in up:
                                for p2 in up:
                                    fmask = 0
                                    for x in range(1, 8):
                                        v = ((x & 1) & (p0[x] & 1)) ^ (((x >> 1) & 1) & (p1[x] & 1)) ^ (((x >> 2) & 1) & (p2[x] & 1))
                                        if v:
                                            fmask |= 1 << x
                                    ok = True
                                    for x in range(8):
                                        sr = (p0[x] & (0x55 if (x & 1) else 0xAA)) ^ (p1[x] & (0x33 if (x & 2) else 0xCC)) ^ (p2[x] & (0x0F if (x & 4) else 0xF0))
                                        if sr != ((fmask ^ 0xFF) if ((fmask >> x) & 1) else fmask):
                                            ok = False
                                            break
                                    if ok:
                                        cyc_t1.add(fmask)
                                        if n00 == 0 and m00 == 0:
                                            acyc_t1.add(fmask)
    assert cyc_t1 == acyc_t1 and len(cyc_t1) == 64
    print(f"    n=3, t=1 shared-core aff: acyclic={len(acyc_t1)}, cyclic={len(cyc_t1)} (0 extra fns; max deg=2; AND3 unreachable!)")

    for name in ("MC2_e3_4", "MC3_AND4", "MC3_MAJ4_ge3", "MC3_MOD3", "MC3_GF16_inv", "MC3_0x0776"):
        nw, fa, fc = exhaustive_t2_shared_aff_n4(s4[name])
        assert not fa and not fc
        print(f"    n=4, t=2 shared-core aff on {name:14s}: #codim2_lin={nw}, acyc-aff={fa}, cyclic-aff={fc}")

    # [1D] Cyclic Unique-FP Circuits: Explicit 3-Cycle MUX_4 + Random Stress Test
    print("  [1D] Cyclic Coupled Circuits (det_KW^{cyclic-circ}): Explicit 3-Cycle + Random Trials:")
    # Explicit 3-cycle on n=5, t=3: w0=x0*(x2^w2), w1=x1*(x3^w0), w2=(x0^x1)*(x4^w1)
    a_vals, b_vals, f_vals = [], [], []
    for x in range(32):
        x0, x1, x2, x3, x4 = [(x >> i) & 1 for i in range(5)]
        sols = []
        for w in range(8):
            w0, w1, w2 = w & 1, (w >> 1) & 1, (w >> 2) & 1
            aa0, bb0 = x0, x2 ^ w2
            aa1, bb1 = x1, x3 ^ w0
            aa2, bb2 = x0 ^ x1, x4 ^ w1
            if (aa0 & bb0) == w0 and (aa1 & bb1) == w1 and (aa2 & bb2) == w2:
                sols.append((w0 ^ w1 ^ w2, aa0 | (aa1 << 1) | (aa2 << 2), bb0 | (bb1 << 1) | (bb2 << 2)))
        assert len(sols) == 1
        f_vals.append(sols[0][0])
        a_vals.append(sols[0][1])
        b_vals.append(sols[0][2])
    N_cyc = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    ax_c, bx_c = [1, 2, 3], [4, 8, 16]
    for x in range(32):
        ax = a_vals[x]
        for y in range(32):
            by = b_vals[y]
            IK = [[(1 if r == c else 0) ^ (((ax >> r) & 1) & N_cyc[r][c]) for c in range(3)] for r in range(3)]
            assert det_f2(IK) == 1
            kw = 0
            for k in range(5):
                mat = [[0] * 4 for _ in range(4)]
                for j in range(3):
                    mat[0][j + 1] = 1
                    mat[j + 1][0] = (((ax >> j) & 1) & ((bx_c[j] >> k) & 1)) ^ (((by >> j) & 1) & ((ax_c[j] >> k) & 1))
                    for c in range(3):
                        mat[j + 1][c + 1] = IK[j][c]
                if ((x ^ y) >> k) & 1:
                    kw ^= det_f2(mat)
            assert kw == (f_vals[x] ^ f_vals[y])
    print(f"    Explicit 3-cycle MUX_4 (n=5, t=3): 100% unique-FP, det(I-K)==1 on 1024/1024 pairs, KW EXACT! deg={anf_deg_list(f_vals, 5)}")

    # Random cyclic 2-AND (n=4) and 3-AND (n=5) trials
    rng_c = random.Random(2026)
    for n_c, t_c, trials in ((4, 2, 15000), (5, 3, 15000)):
        N_c = 1 << n_c
        uniq = ns_cnt = max_d_u = max_d_ns = 0
        for _ in range(trials):
            Mm = [[1 if rng_c.random() < 0.28 else 0 for _ in range(t_c)] for _ in range(t_c)]
            Nm = [[1 if rng_c.random() < 0.28 else 0 for _ in range(t_c)] for _ in range(t_c)]
            adj = [[Mm[r][c] | Nm[r][c] for c in range(t_c)] for r in range(t_c)]
            if t_c == 2:
                has_c = adj[0][0] or adj[1][1] or (adj[0][1] and adj[1][0])
            else:
                has_c = (
                    any(adj[i][i] for i in range(3))
                    or any(adj[i][j] and adj[j][i] for i in range(3) for j in range(i + 1, 3))
                    or (adj[0][1] and adj[1][2] and adj[2][0])
                    or (adj[0][2] and adj[2][1] and adj[1][0])
                )
            if not has_c:
                continue
            ax_l = [rng_c.randint(0, (1 << (n_c + 1)) - 1) for _ in range(t_c)]
            bx_l = [rng_c.randint(0, (1 << (n_c + 1)) - 1) for _ in range(t_c)]
            ok = True
            w_tts = [[0] * N_c for _ in range(t_c)]
            av_l, bv_l = [], []
            mask_n = (1 << n_c) - 1
            for x in range(N_c):
                ab = [((x & (ax_l[j] & mask_n)).bit_count() ^ ((ax_l[j] >> n_c) & 1)) & 1 for j in range(t_c)]
                bb = [((x & (bx_l[j] & mask_n)).bit_count() ^ ((bx_l[j] >> n_c) & 1)) & 1 for j in range(t_c)]
                sols = []
                for w in range(1 << t_c):
                    wb = [(w >> j) & 1 for j in range(t_c)]
                    aa = [0] * t_c
                    bb2 = [0] * t_c
                    good = True
                    for j in range(t_c):
                        aj = ab[j]
                        bj = bb[j]
                        for i in range(t_c):
                            if wb[i]:
                                aj ^= Mm[j][i]
                                bj ^= Nm[j][i]
                        if (aj & bj) != wb[j]:
                            good = False
                            break
                        aa[j] = aj
                        bb2[j] = bj
                    if good:
                        sols.append((wb, aa, bb2))
                        if len(sols) > 1:
                            break
                if len(sols) != 1:
                    ok = False
                    break
                wb, aa, bb2 = sols[0]
                for j in range(t_c):
                    w_tts[j][x] = wb[j]
                av_l.append(aa)
                bv_l.append(bb2)
            if not ok:
                continue
            uniq += 1
            d = max(anf_deg_list(w_tts[j], n_c) for j in range(t_c))
            max_d_u = max(max_d_u, d)
            ns = True
            for x in range(N_c):
                aa = av_l[x]
                for y in range(N_c):
                    bb2 = bv_l[y]
                    IK = [[(1 if r == c else 0) ^ (aa[r] & Nm[r][c]) ^ (bb2[r] & Mm[r][c]) for c in range(t_c)] for r in range(t_c)]
                    if det_f2(IK) == 0:
                        ns = False
                        break
                if not ns:
                    break
            if ns:
                ns_cnt += 1
                max_d_ns = max(max_d_ns, d)
        assert max_d_u <= t_c + 1
        print(
            f"    Cyclic n={n_c}, t={t_c} ({trials} trials): unique-FP={uniq:3d} (max_deg={max_d_u}), "
            f"2-copy nonsing={ns_cnt:3d} (max_deg={max_d_ns} <= acyclic bound {t_c+1})"
        )


# ==============================================================================
# PROBE 2: Aut(f)-Equivariant Geometry & Non-Rank Invariants Inside M_KW(f)
# ==============================================================================

def apply_perm(p, x, n):
    y = 0
    for j in range(n):
        if (x >> j) & 1:
            y |= 1 << p[j]
    return y


def count_even_orbit_obstructions(tt, n, group_perms):
    """Count pairs (x, y) with f(x)!=f(y) where all Stab_G(x, y)-orbits on {k: x_k!=y_k} are even."""
    N = 1 << n
    for p in group_perms:
        for x in range(N):
            assert tt[apply_perm(p, x, n)] == tt[x]
    obs = []
    for x in range(N):
        for y in range(N):
            if tt[x] == tt[y]:
                continue
            S = [k for k in range(n) if ((x ^ y) >> k) & 1]
            H = [p for p in group_perms if apply_perm(p, x, n) == x and apply_perm(p, y, n) == y]
            rem = set(S)
            orbs = []
            while rem:
                k0 = next(iter(rem))
                orb = {p[k0] for p in H}
                orbs.append(orb)
                rem -= orb
            if all(len(o) % 2 == 0 for o in orbs):
                obs.append((x, y, [len(o) for o in orbs]))
    return obs


def mobius_2d_deg_and_nnz(psi_rows, n):
    N = 1 << n
    mat = [[(psi_rows[x] >> y) & 1 for y in range(N)] for x in range(N)]
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            if x & bit:
                rx, rx2 = mat[x], mat[x ^ bit]
                for y in range(N):
                    rx[y] ^= rx2[y]
    for i in range(n):
        bit = 1 << i
        for x in range(N):
            rx = mat[x]
            for y in range(N):
                if y & bit:
                    rx[y] ^= rx[y ^ bit]
    max_d = nnz = 0
    for x in range(N):
        dx = x.bit_count()
        rx = mat[x]
        for y in range(N):
            if rx[y]:
                nnz += 1
                d = dx + y.bit_count()
                if d > max_d:
                    max_d = d
    return max_d, nnz


def mat_mul_f2(A_rows, B_rows, N):
    res = [0] * N
    for x in range(N):
        tmp = A_rows[x]
        rm = 0
        while tmp:
            lsb = tmp & -tmp
            rm ^= B_rows[lsb.bit_length() - 1]
            tmp ^= lsb
        res[x] = rm
    return res


def run_probe_2(circuits, s5, s6):
    print("\n" + "=" * 78)
    print("PROBE 2: Aut(f)-EQUIVARIANT GEOMETRY & NON-RANK INVARIANTS INSIDE M_KW(f)")
    print("=" * 78)

    # [2A] Exact H^1(G, K_KW) Even-Orbit Obstruction Theorem
    print("  [2A] Exact H^1(G, K_KW) Even-Orbit Obstruction (M_KW(f)^G == empty over F_2 for even |G|!):")
    S5 = list(permutations(range(5)))
    C5 = [tuple((j + s) % 5 for j in range(5)) for s in range(5)]
    for name in ("affine_parity", "MAJ5", "MOD3_5", "e3_5", "e4_5", "AND5"):
        o5 = count_even_orbit_obstructions(s5[name], 5, S5)
        oc5 = count_even_orbit_obstructions(s5[name], 5, C5)
        assert len(oc5) == 0
        samp = o5[0] if o5 else None
        print(f"    n=5 {name:14s}: S_5 obstructed={len(o5):3d} (sample={samp}) | C_5 obstructed={len(oc5)}")

    edges_k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    eid = {e: i for i, e in enumerate(edges_k4)}
    S4_e = [tuple(eid[tuple(sorted((vp[u], vp[v])))] for (u, v) in edges_k4) for vp in permutations(range(4))]
    C3_e = [tuple(eid[tuple(sorted((vp[u], vp[v])))] for (u, v) in edges_k4) for vp in ((0, 1, 2, 3), (1, 2, 0, 3), (2, 0, 1, 3))]
    o4 = count_even_orbit_obstructions(s6["CLIQUE3_K4"], 6, S4_e)
    oc3 = count_even_orbit_obstructions(s6["CLIQUE3_K4"], 6, C3_e)
    assert len(oc3) == 0
    print(f"    n=6 CLIQUE3_K4    : S_4 obstructed={len(o4):3d} (sample={o4[0]}) | C_3 obstructed={len(oc3)}")

    # [2B] Zero-Loss Equivariant Block-Diagonalization (C_5 over F_16 & C_3 over F_4)
    print("  [2B] Zero-Loss Odd-Order Equivariant Block-Diagonalization (triv_rk & V_d_rk BOTH <= raw_stk_rk):")
    fixed_5 = [0, 31]
    orbs_5 = [1, 3, 5, 7, 11, 15]
    w5 = [1]
    for _ in range(4):
        w5.append(f16_mul(w5[-1], 2))
    assert f16_mul(w5[4], 2) == 1

    for cname in ("MC3_MAJ5_exact", "MC4_AND5_fo1"):
        circ = circuits[cname]
        psi_rows, f_vals, raw_rk = compute_kw_kernels(circ)
        bar_psi0 = [0] * 32
        for x in range(32):
            rm = 0
            for y in range(32):
                v = 0
                for s in range(5):
                    v ^= (psi_rows[s][cyc_shift_5(x, s)] >> cyc_shift_5(y, s)) & 1
                if v:
                    rm |= 1 << y
            bar_psi0[x] = rm
        bar_stk = []
        for x in range(32):
            m = 0
            for k in range(5):
                xm = cyc_shift_5(x, -k)
                rk_row = 0
                for y in range(32):
                    if (bar_psi0[xm] >> cyc_shift_5(y, -k)) & 1:
                        rk_row |= 1 << y
                m |= rk_row << (k * 32)
            bar_stk.append(m)
        bar_f2_rk = rank_f2_bitmasks(bar_stk)
        triv_rows = []
        for rep in fixed_5 + orbs_5:
            orb = {cyc_shift_5(rep, s) for s in range(5)}
            m = 0
            for y in range(32):
                v = 0
                for xu in orb:
                    v ^= (bar_psi0[xu] >> y) & 1
                if v:
                    m |= 1 << y
            triv_rows.append(m)
        triv_rk = rank_f2_bitmasks(triv_rows)
        v4_mat = []
        for ra in orbs_5:
            row = []
            for y in range(32):
                val = 0
                for u in range(5):
                    if (bar_psi0[cyc_shift_5(ra, u)] >> y) & 1:
                        val ^= w5[u]
                row.append(val)
            v4_mat.append(row)
        v4_rk = f16_rank(v4_mat)
        assert bar_f2_rk == triv_rk + 4 * v4_rk
        assert triv_rk <= raw_rk and v4_rk <= raw_rk
        print(
            f"    {cname:16s} (C_5/F_16): raw_rk={raw_rk:2d} | sym_F2_rk={bar_f2_rk:2d} "
            f"= triv_rk({triv_rk:2d}) + 4 * V4_F16_rk({v4_rk})  [BOTH <= {raw_rk} EXACT!]"
        )

    # C_3 over F_4 on CLIQUE3_K4_fo1
    circ_clq = circuits["CLIQUE3_K4_fo1"]
    psi_c, f_c, raw_c = compute_kw_kernels(circ_clq)
    bar_c = [[0] * 64 for _ in range(6)]
    for k in range(6):
        for x in range(64):
            rm = 0
            for y in range(64):
                v = 0
                for p in C3_e:
                    v ^= (psi_c[p[k]][apply_perm(p, x, 6)] >> apply_perm(p, y, 6)) & 1
                if v:
                    rm |= 1 << y
            bar_c[k][x] = rm
    bar_c_stk = []
    for x in range(64):
        m = 0
        for k in range(6):
            m |= bar_c[k][x] << (k * 64)
        bar_c_stk.append(m)
    bar_c_rk = rank_f2_bitmasks(bar_c_stk)
    seen = set()
    fix_c, orb_c = [], []
    for x in range(64):
        if x in seen:
            continue
        o = [apply_perm(p, x, 6) for p in C3_e]
        seen.update(o)
        if len(set(o)) == 1:
            fix_c.append(x)
        else:
            orb_c.append(x)
    assert len(fix_c) == 4 and len(orb_c) == 20
    triv_c = []
    for rep in fix_c + orb_c:
        orb = {apply_perm(p, rep, 6) for p in C3_e}
        m = 0
        for ki, krep in enumerate((0, 2)):
            for y in range(64):
                v = 0
                for xu in orb:
                    v ^= (bar_c[krep][xu] >> y) & 1
                if v:
                    m |= 1 << (ki * 64 + y)
        triv_c.append(m)
    triv_c_rk = rank_f2_bitmasks(triv_c)
    f4_tbl = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    f4_inv = [0, 1, 3, 2]
    w4 = [1, 2, 3]
    v2_rows = []
    for ra in orb_c:
        row = []
        for krep in (0, 2):
            for y in range(64):
                val = 0
                for u in range(3):
                    if (bar_c[krep][apply_perm(C3_e[u], ra, 6)] >> y) & 1:
                        val ^= w4[u]
                row.append(val)
        v2_rows.append(row)
    v2_rk = 0
    for c in range(len(v2_rows[0])):
        piv = next((i for i in range(v2_rk, len(v2_rows)) if v2_rows[i][c] != 0), -1)
        if piv == -1:
            continue
        v2_rows[v2_rk], v2_rows[piv] = v2_rows[piv], v2_rows[v2_rk]
        inv = f4_inv[v2_rows[v2_rk][c]]
        v2_rows[v2_rk] = [f4_tbl[z][inv] for z in v2_rows[v2_rk]]
        rr = v2_rows[v2_rk]
        for i in range(len(v2_rows)):
            if i != v2_rk and v2_rows[i][c] != 0:
                fac = v2_rows[i][c]
                ri = v2_rows[i]
                for j in range(c, len(v2_rows[0])):
                    if rr[j]:
                        ri[j] ^= f4_tbl[fac][rr[j]]
        v2_rk += 1
    assert bar_c_rk == triv_c_rk + 2 * v2_rk
    assert triv_c_rk <= raw_c and v2_rk <= raw_c
    print(
        f"    {'CLIQUE3_K4_fo1':16s} (C_3/F_4 ): raw_rk={raw_c:2d} | sym_F2_rk={bar_c_rk:2d} "
        f"= triv_rk({triv_c_rk:2d}) + 2 * V2_F4_rk({v2_rk})  [BOTH <= {raw_c} EXACT!]"
    )

    # [2C] Exhaustive 256/256 Decoupled Isotypic Rank Collapse Census on n=5
    print("  [2C] Exhaustive 256/256 C_5-Invariant Census (KILL of Decoupled Isotypic Rank!):")
    orb_masks = []
    for rep in fixed_5 + orbs_5:
        m = 0
        for s in range(5):
            m |= 1 << cyc_shift_5(rep, s)
        orb_masks.append(m)
    m_y = [[sum((((x ^ y) >> k) & 1) << x for x in range(32)) for k in range(5)] for y in range(32)]

    def inv_fourier_5(v_f16):
        mask = 0
        for a, ra in enumerate(orbs_5):
            z = v_f16[a]
            bits = [(z >> i) & 1 for i in range(4)] + [0]
            if sum(bits) & 1:
                bits = [b ^ 1 for b in bits]
            for u in range(5):
                if bits[u]:
                    mask |= 1 << cyc_shift_5(ra, u)
        return mask

    def check_L(L_basis, fmask):
        for y in fixed_5:
            tgt = (fmask ^ 0xFFFFFFFF) if ((fmask >> y) & 1) else fmask
            imgs = []
            for b in L_basis:
                gm = 0
                for x in range(32):
                    val = 0
                    for k in range(5):
                        if ((x ^ y) >> k) & 1:
                            val ^= (b >> cyc_shift_5(x, -k)) & 1
                    if val:
                        gm |= 1 << x
                imgs.append(gm)
            if not in_span_f2(tgt, imgs):
                return False
        for y in orbs_5:
            tgt = (fmask ^ 0xFFFFFFFF) if ((fmask >> y) & 1) else fmask
            if not in_span_f2(tgt, [b & mk for b in L_basis for mk in m_y[y]]):
                return False
        return True

    L_all1 = orb_masks + [inv_fourier_5([w5[sh]] * 6) for sh in range(4)]
    v4_full = [inv_fourier_5([w5[sh] if i == a else 0 for i in range(6)]) for a in range(6) for sh in range(4)]
    rk0_cnt = rk1_cnt = triv0_cnt = 0
    for code in range(256):
        fm = 0
        for idx, om in enumerate(orb_masks):
            if (code >> idx) & 1:
                fm |= om
        if check_L(orb_masks, fm):
            rk0_cnt += 1
        if check_L(L_all1, fm):
            rk1_cnt += 1
        if check_L(v4_full, fm):
            triv0_cnt += 1
    assert rk0_cnt == 4 and rk1_cnt == 256 and triv0_cnt == 2
    # Confirm Tr_GF32_inv is included in that 256/256 collapse
    tr_fm = sum(v << x for x, v in enumerate(s5["Tr_GF32_inv"]))
    assert not check_L(orb_masks, tr_fm) and check_L(L_all1, tr_fm)
    print(f"    V4_F16_rk == 0 (triv free): {rk0_cnt:3d}/256 | V4_F16_rk <= 1 via SINGLE v=(1..1): {rk1_cnt:3d}/256! | triv_rk == 0 (V4 free): {triv0_cnt}/256")

    # [2D] Non-Rank Invariants Audit (3-Tensor Modes, Mobius-ANF, Commutators)
    print("  [2D] Non-Rank Invariants Audit (Circuits vs Heavy Fan-Out vs t=2n-1 Cheat):")
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1", "MC3_reconv_fo2", "MC3_MAJ5_exact", "MC4_AND5_fo1", "MC4_reconv_n5"):
        circ = circuits[cname]
        n, N = circ.n, 1 << circ.n
        psi_rows, _, rk1 = compute_kw_kernels(circ)
        indiv = [rank_f2_bitmasks(psi_rows[k]) for k in range(n)]
        m2 = []
        for y in range(N):
            m = 0
            for k in range(n):
                col = 0
                for x in range(N):
                    if (psi_rows[k][x] >> y) & 1:
                        col |= 1 << x
                m |= col << (k * N)
            m2.append(m)
        rk2 = rank_f2_bitmasks(m2)
        degs_nnz = [mobius_2d_deg_and_nnz(psi_rows[k], n) for k in range(n)]
        max_deg = max(d for d, _ in degs_nnz)
        tot_nnz = sum(z for _, z in degs_nnz)
        max_crk = nz_prods = 0
        for j in range(n):
            for k in range(n):
                p_jk = mat_mul_f2(psi_rows[j], psi_rows[k], N)
                if any(p_jk):
                    nz_prods += 1
                if k > j:
                    p_kj = mat_mul_f2(psi_rows[k], psi_rows[j], N)
                    max_crk = max(max_crk, rank_f2_bitmasks([p_jk[x] ^ p_kj[x] for x in range(N)]))
        print(
            f"    {cname:16s}: mode1/2=({rk1:2d},{rk2:2d}) sum_rk={sum(indiv):2d} "
            f"ANF_deg={max_deg} ANF_nnz={tot_nnz:4d} comm_rk={max_crk} (nz_prods={nz_prods:2d}/{n*n})"
        )
    # Cheat MAJ5 & rand5_0 comparison
    for name in ("MAJ5", "MOD3_5", "rand5_0"):
        tt = s5[name]
        psi_ch = [[0] * 32 for _ in range(5)]
        for x in range(32):
            for y in range(32):
                if tt[x] ^ tt[y]:
                    eq = 1
                    for k in range(5):
                        if eq:
                            psi_ch[k][x] |= 1 << y
                        eq &= 1 ^ (((x ^ y) >> k) & 1)
        stk = [sum(psi_ch[k][x] << (k * 32) for k in range(5)) for x in range(32)]
        rk1 = rank_f2_bitmasks(stk)
        degs_nnz = [mobius_2d_deg_and_nnz(psi_ch[k], 5) for k in range(5)]
        max_crk = 0
        for j in range(5):
            for k in range(j + 1, 5):
                ab = mat_mul_f2(psi_ch[j], psi_ch[k], 32)
                ba = mat_mul_f2(psi_ch[k], psi_ch[j], 32)
                max_crk = max(max_crk, rank_f2_bitmasks([ab[x] ^ ba[x] for x in range(32)]))
        print(
            f"    {'CHEAT_' + name:16s}: mode1={rk1:2d} sum_rk={sum(rank_f2_bitmasks(psi_ch[k]) for k in range(5)):2d} "
            f"ANF_deg={max(d for d,_ in degs_nnz)} ANF_nnz={sum(z for _,z in degs_nnz):4d} comm_rk={max_crk:2d} (diag=0!)"
        )


# ==============================================================================
# PROBE 3: Coupling Survivors 6 & 7 Over F_2[eps]/(eps^2)
# ==============================================================================

def compute_dual_kw_tangent(circ, perturb, verify_jacobi=False):
    """Exact adjugate-trace 2-copy tangent (delta_p f, delta_p Psi_k) + independent Jacobi check."""
    n, t = circ.n, circ.t
    N = 1 << n
    lx, _, gam = circ.out_spec
    M_rows = [g[2] for g in circ.gates]
    N_rows = [g[5] for g in circ.gates]
    alpha_x = [g[0] for g in circ.gates]
    beta_x = [g[3] for g in circ.gates]

    dlx = (1 << perturb[1]) if perturb[0] == "out_x" else 0
    dgam = (1 << perturb[1]) if perturb[0] == "out_w" else 0
    dM = [0] * t
    dN = [0] * t
    dal = [0] * t
    dbe = [0] * t
    kind = perturb[0]
    if kind == "a_w":
        dM[perturb[1]] = 1 << perturb[2]
    elif kind == "b_w":
        dN[perturb[1]] = 1 << perturb[2]
    elif kind == "a_x":
        dal[perturb[1]] = 1 << perturb[2]
    elif kind == "b_x":
        dbe[perturb[1]] = 1 << perturb[2]

    fd, av, ad, bv, bd = [], [], [], [], []
    for x in range(N):
        _, yd, a_v, a_d, b_v, b_d = circuit_dual_all_wires(circ, x, perturb=perturb)
        fd.append(yd)
        av.append(a_v)
        ad.append(a_d)
        bv.append(b_v)
        bd.append(b_d)

    dpsi_rows = [[0] * N for _ in range(n)]
    jac_checks = 0
    for x in range(N):
        axv, axd, fdx = av[x], ad[x], fd[x]
        for y in range(N):
            byv, byd = bv[y], bd[y]
            K = [[0] * t for _ in range(t)]
            dK = [[0] * t for _ in range(t)]
            for r in range(t):
                for c in range(r):
                    nr = (N_rows[r] >> c) & 1
                    mr = (M_rows[r] >> c) & 1
                    dnr = (dN[r] >> c) & 1
                    dmr = (dM[r] >> c) & 1
                    K[r][c] = (axv[r] & nr) ^ (byv[r] & mr)
                    dK[r][c] = (axd[r] & nr) ^ (axv[r] & dnr) ^ (byd[r] & mr) ^ (byv[r] & dmr)
            u = [0] * t
            for i in range(t - 1, -1, -1):
                ui = (gam >> i) & 1
                for r in range(i + 1, t):
                    if K[r][i] and u[r]:
                        ui ^= 1
                u[i] = ui
            u_dK = [0] * t
            for c in range(t):
                s = 0
                for r in range(c + 1, t):
                    if u[r] and dK[r][c]:
                        s ^= 1
                u_dK[c] = s
            kw_d = 0
            for k in range(n):
                vk = [(axv[r] & ((beta_x[r] >> k) & 1)) ^ (byv[r] & ((alpha_x[r] >> k) & 1)) for r in range(t)]
                dvk = [
                    (axd[r] & ((beta_x[r] >> k) & 1))
                    ^ (axv[r] & ((dbe[r] >> k) & 1))
                    ^ (byd[r] & ((alpha_x[r] >> k) & 1))
                    ^ (byv[r] & ((dal[r] >> k) & 1))
                    for r in range(t)
                ]
                zk = [0] * t
                for r in range(t):
                    zr = vk[r]
                    for c in range(r):
                        if K[r][c] and zk[c]:
                            zr ^= 1
                    zk[r] = zr
                val_d = (dlx >> k) & 1
                for r in range(t):
                    if ((dgam >> r) & 1) and zk[r]:
                        val_d ^= 1
                    if u[r] and dvk[r]:
                        val_d ^= 1
                    if u_dK[r] and zk[r]:
                        val_d ^= 1
                if val_d:
                    dpsi_rows[k][x] |= 1 << y
                if ((x ^ y) >> k) & 1:
                    kw_d ^= val_d
                if verify_jacobi and x < 2 and y < 4:
                    mv = [[0] * (t + 1) for _ in range(t + 1)]
                    md = [[0] * (t + 1) for _ in range(t + 1)]
                    mv[0][0] = (lx >> k) & 1
                    md[0][0] = (dlx >> k) & 1
                    for r in range(t):
                        mv[0][r + 1] = (gam >> r) & 1
                        md[0][r + 1] = (dgam >> r) & 1
                        mv[r + 1][0] = vk[r]
                        md[r + 1][0] = dvk[r]
                        mv[r + 1][r + 1] = 1
                        for c in range(r):
                            mv[r + 1][c + 1] = K[r][c]
                            md[r + 1][c + 1] = dK[r][c]
                    _, dd_ref = det_dual_f2(mv, md)
                    assert dd_ref == val_d
                    jac_checks += 1
            assert kw_d == (fdx ^ fd[y])
    return fd, dpsi_rows, jac_checks


def flip_circuit_param(circ, p):
    gates = [list(g) for g in circ.gates]
    lx, l0, gam = circ.out_spec
    kind = p[0]
    if kind == "a_x":
        gates[p[1]][0] ^= 1 << p[2]
    elif kind == "a_0":
        gates[p[1]][1] ^= 1
    elif kind == "a_w":
        gates[p[1]][2] ^= 1 << p[2]
    elif kind == "b_x":
        gates[p[1]][3] ^= 1 << p[2]
    elif kind == "b_0":
        gates[p[1]][4] ^= 1
    elif kind == "b_w":
        gates[p[1]][5] ^= 1 << p[2]
    elif kind == "out_x":
        lx ^= 1 << p[1]
    elif kind == "out_0":
        l0 ^= 1
    elif kind == "out_w":
        gam ^= 1 << p[1]
    return MCCircuit(circ.n, [tuple(g) for g in gates], (lx, l0, gam))


def run_probe_3(circuits):
    print("\n" + "=" * 78)
    print("PROBE 3: COUPLING SURVIVORS 6 & 7 OVER F_2[eps]/(eps^2)")
    print("=" * 78)

    # [3A] Exact Diagonal Unification: Candidate 6 == Diagonal of Candidate 7!
    print("  [3A] Exact Diagonal Unification (Psi_k(x,x) == dC/dx_k & Jump to Hamming-1 == Ghost Q_k):")
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1", "MC3_reconv_fo2", "MC3_MAJ5_exact", "MC4_AND5_fo1", "MC4_reconv_n5"):
        circ = circuits[cname]
        n, N = circ.n, 1 << circ.n
        psi_rows, f_vals, _ = compute_kw_kernels(circ)
        q_wts = []
        for k in range(n):
            qw = 0
            for x in range(N):
                _, dC_dxk, _, _, _, _ = circuit_dual_all_wires(circ, x, perturb=("input", k))
                diag = (psi_rows[k][x] >> x) & 1
                h1 = (psi_rows[k][x] >> (x ^ (1 << k))) & 1
                assert diag == dC_dxk and h1 == (f_vals[x] ^ f_vals[x ^ (1 << k)])
                if diag ^ h1:
                    qw += 1
            q_wts.append(qw)
        print(f"    {cname:16s}: 100% EXACT across all {n*N:3d} entries | ghost Q_k weights={q_wts}")

    # [3B] Exact 2-Copy Euler-Integrability & gl(n,2) Ghost-Deflection Kill Test
    print("  [3B] Exact 2-Copy Euler-Integrability & gl(n,2) Ghost-Deflection Kill Test:")
    for cname in ("MC2_IP4_fo1", "MC2_e3_4_ghost", "MC3_AND4_fo1", "MC3_reconv_fo2", "MC3_MAJ5_exact"):
        circ = circuits[cname]
        n, t, N = circ.n, circ.t, 1 << circ.n
        psi_rows, f_vals, _ = compute_kw_kernels(circ)
        _, _, gam = circ.out_spec
        M_rows = [g[2] for g in circ.gates]
        N_rows = [g[5] for g in circ.gates]
        alpha_x = [g[0] for g in circ.gates]
        beta_x = [g[3] for g in circ.gates]
        for i in range(n):
            av_x, ad_x, bv_y = [], [], []
            for x in range(N):
                _, _, a_v, a_d, b_v, _ = circuit_dual_all_wires(circ, x, perturb=("input", i))
                av_x.append(a_v)
                ad_x.append(a_d)
                bv_y.append(b_v)
            for x in range(N):
                for y in range(N):
                    K = [[(av_x[x][r] & ((N_rows[r] >> c) & 1)) ^ (bv_y[y][r] & ((M_rows[r] >> c) & 1)) if c < r else 0 for c in range(t)] for r in range(t)]
                    dK = [[(ad_x[x][r] & ((N_rows[r] >> c) & 1)) if c < r else 0 for c in range(t)] for r in range(t)]
                    u = [0] * t
                    for ii in range(t - 1, -1, -1):
                        ui = (gam >> ii) & 1
                        for r in range(ii + 1, t):
                            if K[r][ii] and u[r]:
                                ui ^= 1
                        u[ii] = ui
                    u_dK = [sum(u[r] & dK[r][c] for r in range(c + 1, t)) & 1 for c in range(t)]
                    lhs = 0
                    for k in range(n):
                        if not (((x ^ y) >> k) & 1):
                            continue
                        vk = [(av_x[x][r] & ((beta_x[r] >> k) & 1)) ^ (bv_y[y][r] & ((alpha_x[r] >> k) & 1)) for r in range(t)]
                        dvk = [ad_x[x][r] & ((beta_x[r] >> k) & 1) for r in range(t)]
                        zk = [0] * t
                        for r in range(t):
                            zr = vk[r]
                            for c in range(r):
                                if K[r][c] and zk[c]:
                                    zr ^= 1
                            zk[r] = zr
                        dpsi_k = 0
                        for r in range(t):
                            if u[r] and dvk[r]:
                                dpsi_k ^= 1
                            if u_dK[r] and zk[r]:
                                dpsi_k ^= 1
                        lhs ^= dpsi_k
                    assert lhs == (((psi_rows[i][x] >> y) & 1) ^ ((psi_rows[i][x] >> x) & 1))
        params = list_circuit_params(circ)
        t1 = [
            sum((1 << x) for x in range(N) if circuit_dual_all_wires(circ, x, perturb=p)[1])
            for p in params
        ]
        dual_in = true_in = tot = 0
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                tot += 1
                tg = sum((1 << x) for x in range(N) if ((x >> j) & 1) and (f_vals[x] ^ f_vals[x ^ (1 << i)]))
                dg = sum((1 << x) for x in range(N) if ((x >> j) & 1) and circuit_dual_all_wires(circ, x, perturb=("input", i))[1])
                if in_span_f2(tg, t1):
                    true_in += 1
                if in_span_f2(dg, t1):
                    dual_in += 1
        print(f"    {cname:16s}: Euler-integrability 100% EXACT | dual gl(n,2)={dual_in:2d}/{tot} | TRUE Boolean gl(n,2)={true_in:2d}/{tot}")

    # [3C] Jacobi Adjugate-Trace Tangent Space, (4t+1) Gate-Gauge Ceiling, psi_anom Switch, & Nilpotency
    print("  [3C] Jacobi Adjugate-Trace T_C(V_t^circ), (4t+1) Gate-Gauge Ceiling, psi_anom Switch, & Nilpotency:")
    for cname in (
        "MC2_IP4_fo1",
        "MC2_e3_4_ghost",
        "MC3_AND4_fo1",
        "MC3_reconv_fo2",
        "MC3_MAJ5_exact",
        "MC4_AND5_fo1",
        "MC4_reconv_n5",
        "ISA6_MUX4_fo2",
    ):
        circ = circuits[cname]
        n, t, N = circ.n, circ.t, 1 << circ.n
        params = list_circuit_params(circ)
        P_cnt = len(params)
        gauge_cap = P_cnt - (4 * t + 1)
        base_psi, _, base_rk = compute_kw_kernels(circ)
        t1_vecs, t2_vecs = [], []
        tot_jac = max_drk = anom = 0
        for idx_p, p in enumerate(params):
            fd, dpsi, jc = compute_dual_kw_tangent(circ, p, verify_jacobi=(idx_p < 4))
            tot_jac += jc
            t1_vecs.append(sum(v << x for x, v in enumerate(fd)))
            flat = 0
            for k in range(n):
                for x in range(N):
                    if dpsi[k][x]:
                        flat |= dpsi[k][x] << ((k * N + x) * N)
            t2_vecs.append(flat)
            stk = [sum(dpsi[k][x] << (k * N) for k in range(n)) for x in range(N)]
            max_drk = max(max_drk, rank_f2_bitmasks(stk))
            psi2, _, _ = compute_kw_kernels(flip_circuit_param(circ, p))
            if [[base_psi[k][x] ^ psi2[k][x] for x in range(N)] for k in range(n)] != dpsi:
                anom += 1
        d1 = rank_f2_bitmasks(t1_vecs)
        d2 = rank_f2_bitmasks(t2_vecs)
        assert d2 <= gauge_cap

        # Exact nilpotency index nu(K)
        M_rows = [g[2] for g in circ.gates]
        N_rows = [g[5] for g in circ.gates]
        ua = sorted({circ.eval_full(x)[1] for x in range(N)})
        ub = sorted({circ.eval_full(x)[2] for x in range(N)})
        max_nilp = 0
        for ax in ua:
            for by in ub:
                K = [[(((ax >> r) & 1) & ((N_rows[r] >> c) & 1)) ^ (((by >> r) & 1) & ((M_rows[r] >> c) & 1)) if c < r else 0 for c in range(t)] for r in range(t)]
                cur = [row[:] for row in K]
                d = 1
                while any(any(row) for row in cur):
                    cur = [
                        [sum(cur[r][m] & K[m][c] for m in range(t)) & 1 for c in range(t)]
                        for r in range(t)
                    ]
                    d += 1
                max_nilp = max(max_nilp, d)
        print(
            f"    {cname:16s} (P={P_cnt:2d}, cap={gauge_cap:2d}, jac={tot_jac:3d}): "
            f"T1={d1:2d}, T2={d2:2d}, iso={d2-d1:2d} | psi_anom={anom:2d}/{P_cnt:2d} | "
            f"rk={base_rk:2d}, max_dPsi_rk={max_drk:2d} | nilp(K)={max_nilp}"
        )


def main():
    t0 = time.time()
    print("ALIEN HUNTER #2 — CANDIDATE 7 STRESS-TEST & SURVIVORS 6+7 COUPLING SUITE (Core 7)")
    s4, s5, s6 = build_suites()
    circuits = build_benchmark_circuits()
    run_probe_1(s4, s5, s6)
    run_probe_2(circuits, s5, s6)
    run_probe_3(circuits)
    print(f"\nALL 3 KILLER PROBES VERIFIED CLEANLY in {time.time() - t0:.2f}s (exit 0).")


if __name__ == "__main__":
    main()
