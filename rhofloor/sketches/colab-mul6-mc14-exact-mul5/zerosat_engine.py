#!/usr/bin/env python3
r"""
Wave 33A / Sketch 38 — Pure-Stdlib, ZERO-SAT Algebraic 1-Slack Closure Engine (v2).

ZERO SAT solvers, ZERO NumPy, ZERO floats! Pure Python stdlib finite-field linear
algebra, alternating-matrix Pfaffians, and ANF degree-2/3/4 separation ONLY.

Three-Tier Zero-SAT Hierarchy (100% Sound -> Direct Lean 4 Kernel Translation):
  Given any quadratic map F : F_2^d -> F_2^{r_1} represented by linearly independent
  pure-quadratic alternating forms Q_0 = span(q_0, ..., q_{r_1-1}):
    - 0-Slack: Q* = span{ m in F_2^{r_1} : rk(S_m) <= 2 } certified by explicit 4x4
      Pfaffians (`minors4`) proving rk(S_m) >= 4 for every m not in Q*.
    - Case 1 (deg(g) <= 2):
      * Fast Path (`universal_lambda`): single Lambda in (R_{<=4})^perp + 6x6 Pfaffians.
      * Exact Path (`ch1_lambdas`): exact Ch_1(R_4) 2-planes + per-plane Lambda_p.
    - Case 2 (deg(g) >= 3, g = u*v in (V*)^2 \ Poly_{<=2}(d)):
      * Tier 1 (`universal_qtrap`): ONE universal proper subspace Q* <= Q_trap < Q_0
        closed under exact linear-algebraic Type F + Type L across ALL g (exact analogue
        of `MulAsymOneSlackCert` in `RhoFloor/Mul5EntanglementMCFloor.lean`!).
      * Tier 2 (`profile_qtrap`): ONE proper subspace Q* <= Q_trap(Pi_A) < Q_0 per
        normalized quadratic profile Pi_A in (Q* \ {0}) union Gr_2(Q*), closed under
        exact linear-algebraic Type F + profile-restricted Type L!
      * Tier 3 (`l1_refined_qtrap`): if any individual cubic profile (0, q_2) still
        grows to r_1 in Tier 2, refines ONLY that profile by fixed linear factor l_1 in F_2^d
        (exact linear Type F + exact affine-linear Type L for fixed (q_2, l_1))!
"""

from __future__ import annotations

import itertools
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


# =============================================================================
# 1. Exact GF(2) Linear Algebra (Full True RREF!)
# =============================================================================

def gf2_rank(vecs: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def gf2_rref(vecs: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                for r in list(basis.keys()):
                    if (x >> r) & 1:
                        x ^= basis[r]
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
    return sorted(basis.items(), reverse=True)


def gf2_full_reduce(v: int, rref: Sequence[Tuple[int, int]]) -> int:
    x = v
    for p, bv in rref:
        if (x >> p) & 1:
            x ^= bv
    return x


def gf2_solve_system(cols: Sequence[int], rhs: int) -> Tuple[bool, int, List[int]]:
    """
    Solve sum_{j=0}^{m-1} x_j * cols[j] == rhs over GF(2) using TRUE RREF.
    Returns (consistent, particular_sol_mask, nullspace_basis_masks).
    """
    m = len(cols)
    u_bits = rhs
    for c in cols:
        u_bits |= c
    basis: Dict[int, int] = {}
    mask_m = (1 << m) - 1
    tmp = u_bits
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        row = 0
        for j in range(m):
            if (cols[j] >> bit) & 1:
                row |= 1 << j
        if (rhs >> bit) & 1:
            row |= 1 << m
        if row == 0:
            continue
        x = row
        while True:
            var_part = x & mask_m
            if var_part == 0:
                if (x >> m) & 1:
                    return False, 0, []
                break
            p = (var_part & -var_part).bit_length() - 1
            b = basis.get(p)
            if b is None:
                for q, brow in basis.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
            x ^= b

    part = 0
    for p, row in basis.items():
        if (row >> m) & 1:
            part |= 1 << p

    null_basis: List[int] = []
    for f in range(m):
        if f in basis:
            continue
        vec = 1 << f
        for p, row in basis.items():
            if (row >> f) & 1:
                vec |= 1 << p
        null_basis.append(vec)
    return True, part, null_basis


def gf2_nullspace_of_rows(rows: Sequence[int], ncols: int) -> List[int]:
    """Return basis of { v in GF(2)^ncols : popcount(r & v) == 0 mod 2 for all r in rows }."""
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = (x & -x).bit_length() - 1
            b = basis.get(p)
            if b is None:
                for q, brow in basis.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
            x ^= b
    out: List[int] = []
    for f in range(ncols):
        if f in basis:
            continue
        vec = 1 << f
        for p, row in basis.items():
            if (row >> f) & 1:
                vec |= 1 << p
        out.append(vec)
    return out


def gf2_mat_mul_vec(mat: Sequence[int], vec: int) -> int:
    out = 0
    for i, row in enumerate(mat):
        if (row & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_transpose(mat: Sequence[int], ncols: int) -> List[int]:
    cols = [0] * ncols
    for i, row in enumerate(mat):
        for j in range(ncols):
            if (row >> j) & 1:
                cols[j] |= 1 << i
    return cols


def gf2_mat_mul(A: Sequence[int], B: Sequence[int], n: int) -> List[int]:
    BT = gf2_transpose(B, n)
    out = [0] * len(A)
    for i, row in enumerate(A):
        val = 0
        for j in range(n):
            if (row & BT[j]).bit_count() & 1:
                val |= 1 << j
        out[i] = val
    return out


def mul_symmetry_group(na: int, nb: int) -> List[List[int]]:
    N = na + nb
    Pa = [sum((1 << i) for i in range(k, na) if (i & k) == k) for k in range(na)]
    Pb = [sum((1 << i) for i in range(k, nb) if (i & k) == k) for k in range(nb)]
    Ra = [1 << (na - 1 - i) for i in range(na)]
    Rb = [1 << (nb - 1 - i) for i in range(nb)]
    P2 = [Pa[i] for i in range(na)] + [Pb[j] << na for j in range(nb)]
    R2 = [Ra[i] for i in range(na)] + [Rb[j] << na for j in range(nb)]
    gens = [P2, R2]
    if na == nb:
        S2 = [1 << (na + i) for i in range(na)] + [1 << i for i in range(na)]
        gens.append(S2)
    I2 = [1 << i for i in range(N)]
    seen = {tuple(I2): I2}
    q = [I2]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = gf2_mat_mul(g, cur, N)
            k = tuple(nxt)
            if k not in seen:
                seen[k] = nxt
                q.append(nxt)
    return list(seen.values())


def enumerate_hyperplane_orbits(na: int, nb: int) -> List[Tuple[int, int]]:
    d = na + nb
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    vis: Set[int] = set()
    orbits = []
    for h in range(1, 1 << d):
        if h in vis:
            continue
        orb = {gf2_mat_mul_vec(gt, h) for gt in GT}
        vis |= orb
        orbits.append((min(orb), len(orb)))
    return orbits


# =============================================================================
# 2. Pure-ANF Quadratic Map Representation
# =============================================================================

class ANFContext:
    """Cached monomial tables for F_2[x_0..x_{d-1}] / <x_i^2 - x_i> up to degree 4."""

    def __init__(self, d: int):
        self.d = d
        self.pairs2: List[Tuple[int, int]] = [
            (i, j) for i in range(d) for j in range(i + 1, d)
        ]
        self.pair_id: Dict[Tuple[int, int], int] = {
            p: idx for idx, p in enumerate(self.pairs2)
        }
        self.pair_bits: List[int] = [(1 << i) | (1 << j) for (i, j) in self.pairs2]
        self.n2 = len(self.pairs2)

        self.triples3: List[Tuple[int, int, int]] = [
            (i, j, k) for i in range(d) for j in range(i + 1, d) for k in range(j + 1, d)
        ]
        self.triple_id: Dict[int, int] = {
            (1 << i) | (1 << j) | (1 << k): idx
            for idx, (i, j, k) in enumerate(self.triples3)
        }
        self.n3 = len(self.triples3)

        self.quads4: List[Tuple[int, int, int, int]] = [
            (a, b, c, e)
            for a in range(d)
            for b in range(a + 1, d)
            for c in range(b + 1, d)
            for e in range(c + 1, d)
        ]
        self.quad_id: Dict[int, int] = {
            (1 << a) | (1 << b) | (1 << c) | (1 << e): idx
            for idx, (a, b, c, e) in enumerate(self.quads4)
        }
        self.n4 = len(self.quads4)

        self.edge_mul_x_deg3: List[List[int]] = [[0] * d for _ in range(self.n2)]
        self.edge_mul_x_deg2: List[List[int]] = [[0] * d for _ in range(self.n2)]
        for ei, (i, j) in enumerate(self.pairs2):
            eb = (1 << i) | (1 << j)
            for k in range(d):
                kb = 1 << k
                if eb & kb:
                    self.edge_mul_x_deg2[ei][k] = 1 << ei
                else:
                    self.edge_mul_x_deg3[ei][k] = 1 << self.triple_id[eb | kb]

        self.edge_pair_deg4: List[List[int]] = [[0] * self.n2 for _ in range(self.n2)]
        self.edge_pair_deg3: List[List[int]] = [[0] * self.n2 for _ in range(self.n2)]
        for e1 in range(self.n2):
            b1 = self.pair_bits[e1]
            for e2 in range(e1 + 1, self.n2):
                b2 = self.pair_bits[e2]
                u = b1 | b2
                pc = u.bit_count()
                if pc == 4:
                    bit = 1 << self.quad_id[u]
                    self.edge_pair_deg4[e1][e2] = bit
                    self.edge_pair_deg4[e2][e1] = bit
                elif pc == 3:
                    bit = 1 << self.triple_id[u]
                    self.edge_pair_deg3[e1][e2] = bit
                    self.edge_pair_deg3[e2][e1] = bit

    def qmask_to_alt(self, qm: int) -> List[int]:
        S = [0] * self.d
        tmp = qm
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            tmp ^= lsb
            i, j = self.pairs2[ei]
            S[i] |= 1 << j
            S[j] |= 1 << i
        return S

    def wedge_qmask(self, l1: int, l2: int) -> int:
        qm = 0
        for ei, (i, j) in enumerate(self.pairs2):
            if (((l1 >> i) & 1) & ((l2 >> j) & 1)) ^ (((l1 >> j) & 1) & ((l2 >> i) & 1)):
                qm |= 1 << ei
        return qm

    def q_mul_q(self, qa: int, qb: int) -> Tuple[int, int, int]:
        d4 = 0
        d3 = 0
        d2 = qa & qb
        e1s = []
        t = qa
        while t:
            lsb = t & -t
            e1s.append(lsb.bit_length() - 1)
            t ^= lsb
        e2s = []
        t = qb
        while t:
            lsb = t & -t
            e2s.append(lsb.bit_length() - 1)
            t ^= lsb
        ep4 = self.edge_pair_deg4
        ep3 = self.edge_pair_deg3
        for e1 in e1s:
            r4 = ep4[e1]
            r3 = ep3[e1]
            for e2 in e2s:
                if e1 != e2:
                    d4 ^= r4[e2]
                    d3 ^= r3[e2]
        return d4, d3, d2

    def q_mul_lin(self, qa: int, l_mask: int) -> Tuple[int, int]:
        d3 = 0
        d2 = 0
        t = qa
        em3 = self.edge_mul_x_deg3
        em2 = self.edge_mul_x_deg2
        while t:
            lsb = t & -t
            ei = lsb.bit_length() - 1
            t ^= lsb
            tl = l_mask
            r3 = em3[ei]
            r2 = em2[ei]
            while tl:
                lsbl = tl & -tl
                k = lsbl.bit_length() - 1
                tl ^= lsbl
                d3 ^= r3[k]
                d2 ^= r2[k]
        return d3, d2

    def eval_pf4(self, S: Sequence[int], quad: Tuple[int, int, int, int]) -> int:
        a, b, c, e = quad
        return (
            (((S[a] >> b) & 1) & ((S[c] >> e) & 1))
            ^ (((S[a] >> c) & 1) & ((S[b] >> e) & 1))
            ^ (((S[a] >> e) & 1) & ((S[b] >> c) & 1))
        )

    def eval_pf6(self, S: Sequence[int], idx6: Tuple[int, int, int, int, int, int]) -> int:
        i0, i1, i2, i3, i4, i5 = idx6
        res = 0
        if (S[i0] >> i1) & 1:
            res ^= self.eval_pf4(S, (i2, i3, i4, i5))
        if (S[i0] >> i2) & 1:
            res ^= self.eval_pf4(S, (i1, i3, i4, i5))
        if (S[i0] >> i3) & 1:
            res ^= self.eval_pf4(S, (i1, i2, i4, i5))
        if (S[i0] >> i4) & 1:
            res ^= self.eval_pf4(S, (i1, i2, i3, i5))
        if (S[i0] >> i5) & 1:
            res ^= self.eval_pf4(S, (i1, i2, i3, i4))
        return res


_CTX_CACHE: Dict[int, ANFContext] = {}


def get_ctx(d: int) -> ANFContext:
    if d not in _CTX_CACHE:
        _CTX_CACHE[d] = ANFContext(d)
    return _CTX_CACHE[d]


def mul_pure_quads(na: int, nb: int) -> Tuple[int, List[int]]:
    d = na + nb
    ctx = get_ctx(d)
    outs = []
    for k in range(na + nb - 1):
        qm = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                qm ^= 1 << ctx.pair_id[(i, na + j)]
        outs.append(qm)
    return d, outs


def restrict_quads_to_subspace_anf(
    d: int, basis_qmasks: Sequence[int], eq_masks: Sequence[int]
) -> Tuple[int, List[int]]:
    """Restrict ANY quadratic map (d, basis_qmasks) to { eq . x = 0 } purely in ANF."""
    rref_eqs: Dict[int, int] = {}
    for eq in eq_masks:
        x = eq
        while x:
            p = (x & -x).bit_length() - 1
            b = rref_eqs.get(p)
            if b is None:
                for q, brow in rref_eqs.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(rref_eqs.keys()):
                    if (rref_eqs[q] >> p) & 1:
                        rref_eqs[q] ^= x
                rref_eqs[p] = x
                break
            x ^= b
    pivots = set(rref_eqs.keys())
    free_vars = [i for i in range(d) if i not in pivots]
    d_sub = len(free_vars)
    free_pos = {v: idx for idx, v in enumerate(free_vars)}

    orig_lin = [0] * d
    for v, idx in free_pos.items():
        orig_lin[v] = 1 << idx
    for p, row in rref_eqs.items():
        lm = 0
        rem = row ^ (1 << p)
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            lm |= 1 << free_pos[v]
        orig_lin[p] = lm

    ctx_old = get_ctx(d)
    ctx_new = get_ctx(d_sub)
    indep_q: List[int] = []
    cur_rref: List[Tuple[int, int]] = []
    for qm in basis_qmasks:
        new_qm = 0
        t = qm
        while t:
            lsb = t & -t
            ei = lsb.bit_length() - 1
            t ^= lsb
            i, j = ctx_old.pairs2[ei]
            new_qm ^= ctx_new.wedge_qmask(orig_lin[i], orig_lin[j])
        if gf2_full_reduce(new_qm, cur_rref) != 0:
            indep_q.append(new_qm)
            cur_rref = gf2_rref(indep_q)
    return d_sub, indep_q


def restrict_mul_to_subspace_anf(
    na: int, nb: int, eq_masks: Sequence[int]
) -> Tuple[int, List[int]]:
    d, qms = mul_pure_quads(na, nb)
    return restrict_quads_to_subspace_anf(d, qms, eq_masks)


# =============================================================================
# 3. Fast Precomputed Quadratic Space Algebra (Q_0)
# =============================================================================

def span_elements(basis: Sequence[int]) -> List[int]:
    elems = [0]
    for b in basis:
        elems.extend([x ^ b for x in elems])
    return elems


def canon_2plane(u: int, v: int) -> Tuple[int, int]:
    arr = sorted((u, v, u ^ v))
    return (arr[0], arr[1])


def planes_in_basis(basis: Sequence[int]) -> List[Tuple[int, int]]:
    vecs = span_elements(basis)[1:]
    pset: Set[Tuple[int, int]] = set()
    m = len(vecs)
    for i in range(m):
        vi = vecs[i]
        for j in range(i + 1, m):
            pset.add(canon_2plane(vi, vecs[j]))
    return sorted(pset)


class QuadSpace:
    """Exact precomputed ANF algebra for Q_0 = span(q_0..q_{r1-1}) on F_2^d."""

    def __init__(self, d: int, basis_qmasks: Sequence[int]):
        self.d = d
        self.ctx = get_ctx(d)
        self.r1 = len(basis_qmasks)
        self.basis_q = list(basis_qmasks)
        self.basis_S = [self.ctx.qmask_to_alt(q) for q in self.basis_q]

        N = 1 << self.r1
        self.q_all = [0] * N
        for b in range(self.r1):
            qb = self.basis_q[b]
            step = 1 << b
            for m in range(step):
                self.q_all[m | step] = self.q_all[m] ^ qb

        self.mul_d4 = [[0] * self.r1 for _ in range(self.r1)]
        self.mul_d3 = [[0] * self.r1 for _ in range(self.r1)]
        self.mul_d2 = [[0] * self.r1 for _ in range(self.r1)]
        for i in range(self.r1):
            self.mul_d2[i][i] = self.basis_q[i]
            for j in range(i + 1, self.r1):
                d4, d3, d2 = self.ctx.q_mul_q(self.basis_q[i], self.basis_q[j])
                self.mul_d4[i][j] = self.mul_d4[j][i] = d4
                self.mul_d3[i][j] = self.mul_d3[j][i] = d3
                self.mul_d2[i][j] = self.mul_d2[j][i] = d2

        self.qlin_d3 = [[0] * d for _ in range(self.r1)]
        self.qlin_d2 = [[0] * d for _ in range(self.r1)]
        for i in range(self.r1):
            for k in range(d):
                d3, d2 = self.ctx.q_mul_lin(self.basis_q[i], 1 << k)
                self.qlin_d3[i][k] = d3
                self.qlin_d2[i][k] = d2

        self.ranks = [0] * N
        self.rk2_list: List[int] = []
        self.rk4_list: List[int] = []
        S_c = [0] * d
        prev_g = 0
        for st in range(1, N):
            g = st ^ (st >> 1)
            bit = (g ^ prev_g).bit_length() - 1
            prev_g = g
            Sb = self.basis_S[bit]
            for r in range(d):
                S_c[r] ^= Sb[r]
            rk = gf2_rank(S_c)
            self.ranks[g] = rk
            if rk == 2:
                self.rk2_list.append(g)
            elif rk == 4:
                self.rk4_list.append(g)

        self.qstar_rref = gf2_rref(self.rk2_list)
        self.qstar_basis = [bv for _, bv in self.qstar_rref]
        self.dim_qstar = len(self.qstar_basis)
        self.qstar_set = set(span_elements(self.qstar_basis))
        self.miss = self.r1 - self.dim_qstar

        # Cache cols3 per mask on demand
        self._cols3_cache: Dict[int, List[int]] = {}

    def alt_of_mask(self, m: int) -> List[int]:
        S = [0] * self.d
        t = m
        while t:
            lsb = t & -t
            b = lsb.bit_length() - 1
            t ^= lsb
            Sb = self.basis_S[b]
            for r in range(self.d):
                S[r] ^= Sb[r]
        return S

    def prod_deg4(self, m1: int, m2: int) -> int:
        res = 0
        u = m1 | m2
        bits = []
        while u:
            lsb = u & -u
            bits.append(lsb.bit_length() - 1)
            u ^= lsb
        md4 = self.mul_d4
        nb = len(bits)
        for ai in range(nb):
            i = bits[ai]
            a1 = (m1 >> i) & 1
            a2 = (m2 >> i) & 1
            row = md4[i]
            for bi in range(ai + 1, nb):
                j = bits[bi]
                if (a1 & ((m2 >> j) & 1)) ^ (a2 & ((m1 >> j) & 1)):
                    res ^= row[j]
        return res

    def prod_deg3_deg2(self, m1: int, m2: int) -> Tuple[int, int]:
        d3 = 0
        d2 = self.q_all[m1 & m2]
        u = m1 | m2
        bits = []
        while u:
            lsb = u & -u
            bits.append(lsb.bit_length() - 1)
            u ^= lsb
        md3 = self.mul_d3
        md2 = self.mul_d2
        nb = len(bits)
        for ai in range(nb):
            i = bits[ai]
            a1 = (m1 >> i) & 1
            a2 = (m2 >> i) & 1
            r3 = md3[i]
            r2 = md2[i]
            for bi in range(ai + 1, nb):
                j = bits[bi]
                if (a1 & ((m2 >> j) & 1)) ^ (a2 & ((m1 >> j) & 1)):
                    d3 ^= r3[j]
                    d2 ^= r2[j]
        return d3, d2

    def qlin_cols_deg3(self, m: int) -> List[int]:
        c = self._cols3_cache.get(m)
        if c is not None:
            return c
        cols = [0] * self.d
        t = m
        while t:
            lsb = t & -t
            b = lsb.bit_length() - 1
            t ^= lsb
            row = self.qlin_d3[b]
            for k in range(self.d):
                cols[k] ^= row[k]
        self._cols3_cache[m] = cols
        return cols

    def qlin_deg3_deg2(self, m: int, l_mask: int) -> Tuple[int, int]:
        d3 = 0
        d2 = 0
        t = m
        while t:
            lsb = t & -t
            b = lsb.bit_length() - 1
            t ^= lsb
            r3 = self.qlin_d3[b]
            r2 = self.qlin_d2[b]
            tl = l_mask
            while tl:
                lsbl = tl & -tl
                k = lsbl.bit_length() - 1
                tl ^= lsbl
                d3 ^= r3[k]
                d2 ^= r2[k]
        return d3, d2


# =============================================================================
# 4. Exact Linear-Algebraic Residue Checker & Type-F / Type-L Engines
# =============================================================================

def check_residue_hits_outside(
    qs: QuadSpace,
    r0_qmask: int,
    m_lin_forms: Sequence[int],
    qtrap_rref: Sequence[Tuple[int, int]],
) -> List[int]:
    r"""
    Exact GF(2) test: does there exist m in F_2^{r1} \ Q_trap such that
      (S_{q_m} + S_{r0})|_{K} == 0, where K = cap ker(l_i)?
    Returns list of witness masks m in Q_0 \ Q_trap (empty iff all solutions lie in Q_trap).
    """
    nz_forms = [l for l in m_lin_forms if l != 0]
    K_basis = gf2_nullspace_of_rows(nz_forms, qs.d) if nz_forms else [1 << i for i in range(qs.d)]
    nk = len(K_basis)
    if nk < 2:
        for b in range(qs.r1):
            if gf2_full_reduce(1 << b, qtrap_rref) != 0:
                return [1 << b]
        return []

    S_r0 = qs.ctx.qmask_to_alt(r0_qmask)
    cols = [0] * qs.r1
    rhs = 0
    eq_idx = 0
    for a in range(nk):
        u = K_basis[a]
        Su_r0 = gf2_mat_mul_vec(S_r0, u)
        Su_basis = [gf2_mat_mul_vec(qs.basis_S[r], u) for r in range(qs.r1)]
        for b in range(a + 1, nk):
            v = K_basis[b]
            if (Su_r0 & v).bit_count() & 1:
                rhs |= 1 << eq_idx
            for r in range(qs.r1):
                if (Su_basis[r] & v).bit_count() & 1:
                    cols[r] |= 1 << eq_idx
            eq_idx += 1

    ok, part, null_b = gf2_solve_system(cols, rhs)
    if not ok:
        return []
    hits = []
    if gf2_full_reduce(part, qtrap_rref) != 0:
        hits.append(part)
    for nb in null_b:
        if gf2_full_reduce(part ^ nb, qtrap_rref) != 0:
            hits.append(part ^ nb)
    return hits


def factor_rank2_alt(S: Sequence[int], d: int) -> Tuple[int, int]:
    """Factor a rank-2 alternating matrix S into two linear masks (a, b) with S = a ^ b."""
    b2 = [bv for _, bv in gf2_rref(S)]
    assert len(b2) == 2
    return b2[0], b2[1]


def restrict_qmask_to_hyperplane(d: int, qm: int, h_mask: int) -> Tuple[int, int, List[int]]:
    """Restrict a single pure-quadratic mask qm and return (d-1, qm_H, orig_lin_map)."""
    piv = (h_mask & -h_mask).bit_length() - 1
    free_vars = [i for i in range(d) if i != piv]
    d_sub = d - 1
    free_pos = {v: idx for idx, v in enumerate(free_vars)}
    orig_lin = [0] * d
    for v, idx in free_pos.items():
        orig_lin[v] = 1 << idx
    lm = 0
    rem = h_mask ^ (1 << piv)
    while rem:
        lsb = rem & -rem
        v = lsb.bit_length() - 1
        rem ^= lsb
        lm |= 1 << free_pos[v]
    orig_lin[piv] = lm
    ctx_old = get_ctx(d)
    ctx_new = get_ctx(d_sub)
    new_qm = 0
    t = qm
    while t:
        lsb = t & -t
        ei = lsb.bit_length() - 1
        t ^= lsb
        i, j = ctx_old.pairs2[ei]
        new_qm ^= ctx_new.wedge_qmask(orig_lin[i], orig_lin[j])
    return d_sub, new_qm, orig_lin


def _can_profile_vanish_deg3_on_rank2_y0(
    qs: QuadSpace,
    qy: int,
    profile_kind: str,
    profile_val: Tuple[int, ...],
) -> bool:
    """
    Sound & exact Type-F profile filter when rk(S_{qy}) == 2 (so y_0 + 1 = (a + ca)*(b + cb)):
      (x_0 + g)*y_0 = f requires deg(g|_{a=ca}) <= 2 AND deg(g|_{b=cb}) <= 2!
    Returns False iff it is IMPOSSIBLE for ANY escape gate g of this profile (deg(g) >= 3)
    to satisfy deg(g|_{a=ca}) <= 2 and deg(g|_{b=cb}) <= 2!
    """
    d = qs.d
    S_y = qs.alt_of_mask(qy)
    if gf2_rank(S_y) != 2:
        return True  # conservative
    alpha, beta = factor_rank2_alt(S_y, d)
    # Note: for top-degree check (deg_4 for 2-planes, deg_3 for cubics), c_a and c_b do NOT affect
    # the top degree on the restricted hyperplane!
    if profile_kind == "cubic":
        (q2,) = profile_val
        # g = l1*(q2 + l2) with deg3(l1*q2) != 0.
        # Need deg3(l1|_H * q2|_H) == 0 on BOTH H_alpha and H_beta!
        cols_both = []
        for h_mask in (alpha, beta):
            d_sub, q2_H, orig_lin = restrict_qmask_to_hyperplane(d, qs.q_all[q2], h_mask)
            ctx_sub = get_ctx(d_sub)
            # For each basis variable x_k (k=0..d-1), compute deg3(orig_lin[k] * q2_H) on F_2^{d-1}!
            cols_H = [ctx_sub.q_mul_lin(q2_H, orig_lin[k])[0] for k in range(d)]
            cols_both.append((ctx_sub.n3, cols_H))
        # Combine both linear systems over l1 in F_2^d by bit-shifting second system!
        shift = cols_both[0][0]
        comb_cols = [cols_both[0][1][k] | (cols_both[1][1][k] << shift) for k in range(d)]
        _, _, ker_l1 = gf2_solve_system(comb_cols, 0)
        # Check if ANY basis vector of ker_l1 has deg3(l1 * q2) != 0!
        # (Since l1 -> deg3(l1 * q2) is linear, it vanishes on ker_l1 iff it vanishes on its basis!)
        return any(qs.qlin_deg3_deg2(q2, v)[0] != 0 for v in ker_l1)
    elif profile_kind == "fixed_l1":
        q2, l1 = profile_val
        for h_mask in (alpha, beta):
            d_sub, q2_H, orig_lin = restrict_qmask_to_hyperplane(d, qs.q_all[q2], h_mask)
            ctx_sub = get_ctx(d_sub)
            # Restrict l1 to H
            l1_H = 0
            for k in range(d):
                if (l1 >> k) & 1:
                    l1_H ^= orig_lin[k]
            if ctx_sub.q_mul_lin(q2_H, l1_H)[0] != 0:
                return False
        return True
    elif profile_kind == "plane":
        q1, q2 = profile_val
        # g = (q1 + l1)*(q2 + l2): need deg4(q1|_H * q2|_H) == 0 on BOTH H_alpha and H_beta!
        for h_mask in (alpha, beta):
            d_sub, q1_H, _ = restrict_qmask_to_hyperplane(d, qs.q_all[q1], h_mask)
            _, q2_H, _ = restrict_qmask_to_hyperplane(d, qs.q_all[q2], h_mask)
            ctx_sub = get_ctx(d_sub)
            d4_H, _, _ = ctx_sub.q_mul_q(q1_H, q2_H)
            if d4_H != 0:
                return False
        return True
    return True


def restrict_qmask_to_affine_hyperplane(
    d: int, qm: int, h_mask: int, c: int
) -> Tuple[int, int, int, List[int]]:
    """Restrict pure-quad qm to {h_mask . x = c}. Returns (d-1, qm_H, lin_shift_H, orig_lin)."""
    piv = (h_mask & -h_mask).bit_length() - 1
    free_vars = [i for i in range(d) if i != piv]
    d_sub = d - 1
    free_pos = {v: idx for idx, v in enumerate(free_vars)}
    orig_lin = [0] * d
    for v, idx in free_pos.items():
        orig_lin[v] = 1 << idx
    lm = 0
    rem = h_mask ^ (1 << piv)
    while rem:
        lsb = rem & -rem
        v = lsb.bit_length() - 1
        rem ^= lsb
        lm |= 1 << free_pos[v]
    orig_lin[piv] = lm
    ctx_old = get_ctx(d)
    ctx_new = get_ctx(d_sub)
    new_qm = 0
    lin_shift = 0
    t = qm
    while t:
        lsb = t & -t
        ei = lsb.bit_length() - 1
        t ^= lsb
        i, j = ctx_old.pairs2[ei]
        new_qm ^= ctx_new.wedge_qmask(orig_lin[i], orig_lin[j])
        if c:
            if i == piv:
                lin_shift ^= orig_lin[j]
            elif j == piv:
                lin_shift ^= orig_lin[i]
    return d_sub, new_qm, lin_shift, orig_lin


def factor_rank2_y0_plus_1_exact(
    qs: QuadSpace, qy: int, ly: int, cy: int
) -> Tuple[bool, int, int, int, int]:
    """
    Exact ANF factorization of (q_all[qy] + ly + cy) == (u + ca)*(v + cb) over F_2[x]/<x_i^2-x_i>.
    Accounts for diagonal linear terms (u & v) across all 3 unordered pairs in span(a, b).
    """
    S_y = qs.alt_of_mask(qy)
    if gf2_rank(S_y) != 2:
        return False, 0, 0, 0, 0
    a, b = factor_rank2_alt(S_y, qs.d)
    for (u, v) in ((a, b), (a, a ^ b), (b, a ^ b)):
        uv_and = u & v
        for ca in (0, 1):
            for cb in (0, 1):
                if (uv_and ^ (cb * u) ^ (ca * v)) == ly and cy == (ca & cb):
                    return True, u, ca, v, cb
    return False, 0, 0, 0, 0


def _can_plane_do_typeF_on_y0_qf(
    qs: QuadSpace,
    pA: Tuple[int, int],
    qtrap_basis: Sequence[int],
    qy: int,
    ly: int,
    cy: int,
    qf: int,
) -> bool:
    """
    100% sound & exact affine-hyperplane deg-3 + deg-2 Type-F test for 2-plane profile pA = (q1, q2)
    against rank-2 y_0 + 1 = (alpha + ca)*(beta + cb) and target qf outside Q_trap.
    """
    ok_fac, alpha, ca, beta, cb = factor_rank2_y0_plus_1_exact(qs, qy, ly, cy)
    if not ok_fac:
        return True
    d = qs.d
    mask_d = (1 << d) - 1
    q1, q2 = pA
    d4_val = qs.prod_deg4(q1, q2)
    d3_12, _ = qs.prod_deg3_deg2(q1, q2)

    cols_all = [0] * (2 * d)
    rhs_all = 0
    bit_off = 0
    H_info = []
    for (hm, cv) in ((alpha, ca), (beta, cb)):
        ds, q1H, s1H, ol = restrict_qmask_to_affine_hyperplane(d, qs.q_all[q1], hm, cv)
        _, q2H, s2H, _ = restrict_qmask_to_affine_hyperplane(d, qs.q_all[q2], hm, cv)
        _, qfH, _, _ = restrict_qmask_to_affine_hyperplane(d, qs.q_all[qf], hm, cv)
        cs = get_ctx(ds)
        d4H, d3H, d2H = cs.q_mul_q(q1H, q2H)
        if d4H != 0:
            return False
        d3_s1, _ = cs.q_mul_lin(q2H, s1H)
        d3_s2, _ = cs.q_mul_lin(q1H, s2H)
        rhsH = d3H ^ d3_s1 ^ d3_s2
        rhs_all |= rhsH << bit_off
        for k in range(d):
            cols_all[k] |= cs.q_mul_lin(q2H, ol[k])[0] << bit_off
            cols_all[d + k] |= cs.q_mul_lin(q1H, ol[k])[0] << bit_off
        bit_off += cs.n3
        qtH = [restrict_qmask_to_affine_hyperplane(d, qs.q_all[b], hm, cv)[1] for b in qtrap_basis]
        H_info.append((cs, q1H, s1H, q2H, s2H, qfH, d2H, ol, qtH))

    ok, part, ker = gf2_solve_system(cols_all, rhs_all)
    if not ok:
        return False
    if len(ker) > 14:
        return True

    n2_a = H_info[0][0].n2
    qt_comb_rref = gf2_rref(
        [H_info[0][8][i] | (H_info[1][8][i] << n2_a) for i in range(len(qtrap_basis))]
    )
    qf_comb = H_info[0][5] | (H_info[1][5] << n2_a)

    def restrict_lin(l_mask: int, ol: Sequence[int]) -> int:
        out = 0
        t = l_mask
        while t:
            lsb = t & -t
            out ^= ol[lsb.bit_length() - 1]
            t ^= lsb
        return out

    cs_a, q1Ha, s1Ha, q2Ha, s2Ha, _, d2Ha, ol_a, _ = H_info[0]
    cs_b, q1Hb, s1Hb, q2Hb, s2Hb, _, d2Hb, ol_b, _ = H_info[1]
    for so in span_elements(ker):
        sol = part ^ so
        l1 = sol & mask_d
        l2 = (sol >> d) & mask_d
        if d4_val == 0:
            if (d3_12 ^ qs.qlin_deg3_deg2(q2, l1)[0] ^ qs.qlin_deg3_deg2(q1, l2)[0]) == 0:
                continue
        L1a = restrict_lin(l1, ol_a) ^ s1Ha
        L2a = restrict_lin(l2, ol_a) ^ s2Ha
        qg_a = (
            d2Ha ^ cs_a.q_mul_lin(q2Ha, L1a)[1] ^ cs_a.q_mul_lin(q1Ha, L2a)[1]
            ^ cs_a.wedge_qmask(L1a, L2a)
        )
        L1b = restrict_lin(l1, ol_b) ^ s1Hb
        L2b = restrict_lin(l2, ol_b) ^ s2Hb
        qg_b = (
            d2Hb ^ cs_b.q_mul_lin(q2Hb, L1b)[1] ^ cs_b.q_mul_lin(q1Hb, L2b)[1]
            ^ cs_b.wedge_qmask(L1b, L2b)
        )
        if gf2_full_reduce((qg_a | (qg_b << n2_a)) ^ qf_comb, qt_comb_rref) == 0:
            return True
    return False


def check_typeF_zerosat(
    qs: QuadSpace,
    qtrap_basis: Sequence[int],
    profile: Optional[Tuple[str, Tuple[int, ...]]] = None,
) -> Tuple[bool, List[int], Dict]:
    r"""
    Pure linear-algebraic Type-F check on V_trap = Aff_d + Q_trap.
    If `profile` is given (Tier 2 / Tier 3 / Tier 4), applies the exact affine-hyperplane
    degree-<=2 filter (including deg-3 + deg-2 quadratic-part matching on 2-plane profiles!)
    whenever rk(S_{q_y}) == 2!
    """
    qtrap_rref = gf2_rref(qtrap_basis)
    qtrap_elems = span_elements(qtrap_basis)[1:]
    deg4_pure_ok = True
    deg3_fallback_used = 0
    hyperplane_kills = 0
    d = qs.d
    mask_d = (1 << d) - 1

    for qy in qtrap_elems:
        cols_d4 = [qs.prod_deg4(1 << r, qy) for r in range(qs.r1)]
        _, _, ker_d4 = gf2_solve_system(cols_d4, 0)
        extra_qf = [m for m in ker_d4 if gf2_full_reduce(m, qtrap_rref) != 0]
        if not extra_qf:
            continue
        # If profile is given and rk(S_{qy}) == 2, test fast hyperplane deg_4/deg_3 filter FIRST!
        if profile is not None and qs.ranks[qy] == 2:
            if not _can_profile_vanish_deg3_on_rank2_y0(qs, qy, profile[0], profile[1]):
                hyperplane_kills += 1
                continue
        deg4_pure_ok = False
        for qf in span_elements(ker_d4):
            if gf2_full_reduce(qf, qtrap_rref) == 0:
                continue
            deg3_fallback_used += 1
            rhs3, d2_qq = qs.prod_deg3_deg2(qf, qy)
            ok3, part3, null3 = gf2_solve_system(
                qs.qlin_cols_deg3(qf) + qs.qlin_cols_deg3(qy), rhs3
            )
            if not ok3:
                continue
            if len(null3) > 10:
                return False, [qf], {"deg4_pure_ok": False, "deg3_fallback_used": deg3_fallback_used, "reason": "deg3_kernel_large"}
            for sol_off in span_elements(null3):
                sol = part3 ^ sol_off
                ly = sol & mask_d
                lf = (sol >> d) & mask_d
                _, d2_1 = qs.qlin_deg3_deg2(qf, ly)
                _, d2_2 = qs.qlin_deg3_deg2(qy, lf)
                d2_base = d2_qq ^ d2_1 ^ d2_2 ^ qs.ctx.wedge_qmask(lf, ly)
                for cf in (0, 1):
                    for cy in (0, 1):
                        tot2 = d2_base ^ (qs.q_all[qy] if cf else 0) ^ (qs.q_all[qf] if cy else 0)
                        if tot2 == 0:
                            if profile is not None and profile[0] == "plane" and qs.ranks[qy] == 2:
                                if not _can_plane_do_typeF_on_y0_qf(
                                    qs, (profile[1][0], profile[1][1]), qtrap_basis, qy, ly, cy, qf
                                ):
                                    hyperplane_kills += 1
                                    continue
                            return False, [qf], {"deg4_pure_ok": False, "deg3_fallback_used": deg3_fallback_used, "reason": "exact_divisor_hit"}

    return True, [], {
        "deg4_pure_ok": deg4_pure_ok,
        "deg3_fallback_used": deg3_fallback_used,
        "hyperplane_kills": hyperplane_kills,
    }


def _check_typeL_cubic_profile(
    qs: QuadSpace,
    q2: int,
    qtrap_basis: Sequence[int],
    qtrap_rref: Sequence[Tuple[int, int]],
    qtrap_nz: Sequence[int],
    deg4_B_zero: Sequence[Tuple[int, int]],
    collect_all: bool = False,
) -> Tuple[bool, List[int]]:
    """Exact Zero-SAT Type-L check for a SINGLE cubic profile u = l1, v = q2 + l2."""
    d = qs.d
    mask_d = (1 << d) - 1
    c2 = qs.qlin_cols_deg3(q2)
    hits: Set[int] = set()

    def rec(hs: Sequence[int]) -> bool:
        hits.update(hs)
        return (not collect_all) and bool(hits)

    # Branch 1: (0, q2) vs (0, q4)
    for q4 in qtrap_nz:
        if q2 == q4:
            _, _, ker_m = gf2_solve_system(c2, 0)
            for m_vec in span_elements(ker_m):
                if m_vec == 0:
                    continue
                _, d2_qm = qs.qlin_deg3_deg2(q2, m_vec)
                S_d2 = qs.ctx.qmask_to_alt(d2_qm)
                for mf in range(1, 1 << qs.r1):
                    if gf2_full_reduce(mf, qtrap_rref) == 0:
                        continue
                    Sm = qs.alt_of_mask(mf)
                    Sdiff = [Sm[r] ^ S_d2[r] for r in range(d)]
                    rk = gf2_rank(Sdiff)
                    if rk <= 2 or (rk == 4 and gf2_rank(Sdiff + [m_vec]) == 4):
                        if rec([mf]):
                            return False, sorted(hits)
            continue

        c4 = qs.qlin_cols_deg3(q4)
        _, _, ker = gf2_solve_system(c2 + c4, 0)
        if len(ker) > 12:
            return False, []
        for sol in span_elements(ker):
            l1 = sol & mask_d
            l3 = (sol >> d) & mask_d
            if l1 == 0:
                continue
            d3_u, d2_u = qs.qlin_deg3_deg2(q2, l1)
            if d3_u == 0:
                continue
            _, d2_x = qs.qlin_deg3_deg2(q4, l3)
            hs = check_residue_hits_outside(qs, d2_u ^ d2_x, [l1, l3], qtrap_rref)
            if hs and rec(hs):
                return False, sorted(hits)

    # Branch 2: (0, q2) vs 2-plane (q3, q4) in Q_trap with deg4(q3*q4) == 0
    for (q3, q4) in deg4_B_zero:
        if q2 in (q3, q4, q3 ^ q4):
            q_oth = q4 if q2 == q3 else q3
            rhs3_r, d2_r = qs.prod_deg3_deg2(q2, q_oth)
            ok, part, ker = gf2_solve_system(c2 + qs.qlin_cols_deg3(q_oth), rhs3_r)
            if not ok:
                continue
            if len(ker) > 12:
                return False, []
            for sol_off in span_elements(ker):
                sol = part ^ sol_off
                m_vec = sol & mask_d
                l3 = (sol >> d) & mask_d
                _, d2_m = qs.qlin_deg3_deg2(q2, m_vec)
                _, d2_l3 = qs.qlin_deg3_deg2(q_oth, l3)
                r0 = d2_r ^ d2_m ^ d2_l3 ^ qs.ctx.wedge_qmask(l3, m_vec)
                S_r0 = qs.ctx.qmask_to_alt(r0)
                for mf in range(1, 1 << qs.r1):
                    if gf2_full_reduce(mf, qtrap_rref) == 0:
                        continue
                    Sm = qs.alt_of_mask(mf)
                    Sdiff = [Sm[r] ^ S_r0[r] for r in range(d)]
                    rk = gf2_rank(Sdiff)
                    if rk <= 2:
                        if rk == 0:
                            if any(c2) and rec([mf]):
                                return False, sorted(hits)
                        else:
                            b2 = [bv for _, bv in gf2_rref(Sdiff)]
                            if any(qs.qlin_deg3_deg2(q2, v)[0] != 0 for v in (b2[0], b2[1], b2[0] ^ b2[1])):
                                if rec([mf]):
                                    return False, sorted(hits)
            continue

        rhs3, d2_34 = qs.prod_deg3_deg2(q3, q4)
        ok, part, ker = gf2_solve_system(c2 + qs.qlin_cols_deg3(q4) + qs.qlin_cols_deg3(q3), rhs3)
        if not ok:
            continue
        if len(ker) > 12:
            return False, []
        for sol_off in span_elements(ker):
            sol = part ^ sol_off
            l1 = sol & mask_d
            l3 = (sol >> d) & mask_d
            l4 = (sol >> (2 * d)) & mask_d
            if l1 == 0:
                continue
            d3_u, d2_u = qs.qlin_deg3_deg2(q2, l1)
            if d3_u == 0:
                continue
            _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
            _, d2_4 = qs.qlin_deg3_deg2(q3, l4)
            r0 = d2_34 ^ d2_u ^ d2_3 ^ d2_4 ^ qs.ctx.wedge_qmask(l3, l4)
            hs = check_residue_hits_outside(qs, r0, [l1], qtrap_rref)
            if hs and rec(hs):
                return False, sorted(hits)

    return (len(hits) == 0), sorted(hits)


def _check_typeL_plane_profile(
    qs: QuadSpace,
    pA: Tuple[int, int],
    d4_val: int,
    qtrap_rref: Sequence[Tuple[int, int]],
    qtrap_nz: Sequence[int],
    matching_planes_B: Sequence[Tuple[int, int]],
    collect_all: bool = False,
) -> Tuple[bool, List[int]]:
    """Exact Zero-SAT Type-L check for a SINGLE 2-plane profile Pi_A = span{q1, q2} <= Q*."""
    d = qs.d
    mask_d = (1 << d) - 1
    q1, q2 = pA
    setA = {q1, q2, q1 ^ q2}
    hits: Set[int] = set()

    def rec(hs: Sequence[int]) -> bool:
        hits.update(hs)
        return (not collect_all) and bool(hits)

    # Branch 3 (only if deg4(Pi_A) == 0): Pi_A vs (0, q4)
    if d4_val == 0:
        rhs3, d2_12 = qs.prod_deg3_deg2(q1, q2)
        c1 = qs.qlin_cols_deg3(q1)
        c2 = qs.qlin_cols_deg3(q2)
        for q4 in qtrap_nz:
            c4 = qs.qlin_cols_deg3(q4)
            if q4 in setA:
                q_oth = q2 if q4 == q1 else q1
                rhs3_r, d2_r = qs.prod_deg3_deg2(q4, q_oth)
                ok, part, ker = gf2_solve_system(qs.qlin_cols_deg3(q_oth) + c4, rhs3_r)
                if not ok:
                    continue
                if len(ker) > 12:
                    return False, []
                for sol_off in span_elements(ker):
                    sol = part ^ sol_off
                    l1 = sol & mask_d
                    m_vec = (sol >> d) & mask_d
                    _, d2_1 = qs.qlin_deg3_deg2(q_oth, l1)
                    _, d2_m = qs.qlin_deg3_deg2(q4, m_vec)
                    r0 = d2_r ^ d2_1 ^ d2_m ^ qs.ctx.wedge_qmask(l1, m_vec)
                    S_r0 = qs.ctx.qmask_to_alt(r0)
                    for mf in range(1, 1 << qs.r1):
                        if gf2_full_reduce(mf, qtrap_rref) == 0:
                            continue
                        Sm = qs.alt_of_mask(mf)
                        Sdiff = [Sm[r] ^ S_r0[r] for r in range(d)]
                        rk = gf2_rank(Sdiff)
                        if rk <= 2:
                            if rk == 0:
                                if any(c4) and rec([mf]):
                                    return False, sorted(hits)
                            else:
                                b2 = [bv for _, bv in gf2_rref(Sdiff)]
                                if any(qs.qlin_deg3_deg2(q4, v)[0] != 0 for v in (b2[0], b2[1], b2[0] ^ b2[1])):
                                    if rec([mf]):
                                        return False, sorted(hits)
                continue

            ok, part, ker = gf2_solve_system(c2 + c1 + c4, rhs3)
            if not ok:
                continue
            if len(ker) > 12:
                return False, []
            for sol_off in span_elements(ker):
                sol = part ^ sol_off
                l1 = sol & mask_d
                l2 = (sol >> d) & mask_d
                l3 = (sol >> (2 * d)) & mask_d
                if l3 == 0:
                    continue
                d3_3, d2_3 = qs.qlin_deg3_deg2(q4, l3)
                if d3_3 == 0:
                    continue
                _, d2_1 = qs.qlin_deg3_deg2(q2, l1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, l2)
                r0 = d2_12 ^ d2_1 ^ d2_2 ^ d2_3 ^ qs.ctx.wedge_qmask(l1, l2)
                hs = check_residue_hits_outside(qs, r0, [l3], qtrap_rref)
                if hs and rec(hs):
                    return False, sorted(hits)

    # Branch 4: Pi_A vs matching 2-planes Pi_B in Q_trap
    for pB in matching_planes_B:
        setB = {pB[0], pB[1], pB[0] ^ pB[1]}
        inter = setA & setB

        if len(inter) == 3:
            c1 = qs.qlin_cols_deg3(q1)
            c2 = qs.qlin_cols_deg3(q2)
            _, _, ker = gf2_solve_system(c2 + c1, 0)
            if len(ker) > 12:
                return False, []
            for sol in span_elements(ker):
                m1 = sol & mask_d
                m2 = (sol >> d) & mask_d
                if m1 == 0 and m2 == 0:
                    continue
                _, d2_1 = qs.qlin_deg3_deg2(q2, m1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, m2)
                hs = check_residue_hits_outside(qs, d2_1 ^ d2_2, [m1, m2], qtrap_rref)
                if hs:
                    if d4_val != 0:
                        if rec(hs):
                            return False, sorted(hits)
                    else:
                        rhs3_u, _ = qs.prod_deg3_deg2(q1, q2)
                        d3_m2, _ = qs.qlin_deg3_deg2(q1, m2)
                        targ3 = rhs3_u ^ d3_m2
                        for mf in hs:
                            target_q = qs.q_all[mf] ^ d2_1 ^ d2_2
                            cols_w = [qs.ctx.wedge_qmask(m2, 1 << k) for k in range(d)] + [
                                qs.ctx.wedge_qmask(m1, 1 << k) for k in range(d)
                            ]
                            okw, partw, nullw = gf2_solve_system(cols_w, target_q)
                            if not okw:
                                continue
                            def deg3_val(wm: int) -> int:
                                return qs.qlin_deg3_deg2(q2, wm & mask_d)[0] ^ qs.qlin_deg3_deg2(q1, (wm >> d) & mask_d)[0]
                            if deg3_val(partw) != targ3 or any(deg3_val(partw ^ v) != targ3 for v in nullw):
                                if rec([mf]):
                                    return False, sorted(hits)

        elif len(inter) == 1:
            qa = next(iter(inter))
            qb = q2 if q1 == qa else q1
            qd = pB[1] if pB[0] == qa else pB[0]
            rhs3_1, d2_ab = qs.prod_deg3_deg2(qa, qb)
            rhs3_2, d2_ad = qs.prod_deg3_deg2(qa, qd)
            ok, part, ker = gf2_solve_system(
                qs.qlin_cols_deg3(qa) + qs.qlin_cols_deg3(qb) + qs.qlin_cols_deg3(qd),
                rhs3_1 ^ rhs3_2,
            )
            if not ok:
                continue
            if len(ker) > 12:
                return False, []
            for sol_off in span_elements(ker):
                sol = part ^ sol_off
                m2 = sol & mask_d
                l1 = (sol >> d) & mask_d
                l3 = (sol >> (2 * d)) & mask_d
                _, d2_m2 = qs.qlin_deg3_deg2(qa, m2)
                _, d2_l1 = qs.qlin_deg3_deg2(qb, l1)
                _, d2_l3 = qs.qlin_deg3_deg2(qd, l3)
                r0 = d2_ab ^ d2_ad ^ d2_m2 ^ d2_l1 ^ d2_l3 ^ qs.ctx.wedge_qmask(l1, m2)
                hs = check_residue_hits_outside(qs, r0, [l1 ^ l3], qtrap_rref)
                if hs:
                    if d4_val != 0:
                        if rec(hs):
                            return False, sorted(hits)
                    else:
                        d3_base = rhs3_1 ^ qs.qlin_deg3_deg2(qb, l1)[0] ^ qs.qlin_deg3_deg2(qa, m2)[0]
                        m13 = l1 ^ l3
                        for mf in hs:
                            target_q = qs.q_all[mf] ^ r0
                            cols_w = [qs.ctx.wedge_qmask(m13, 1 << k) for k in range(d)]
                            okw, partw, nullw = gf2_solve_system(cols_w, target_q)
                            if not okw:
                                continue
                            if (qs.qlin_deg3_deg2(qa, partw)[0] ^ d3_base) != 0 or any(
                                (qs.qlin_deg3_deg2(qa, partw ^ v)[0] ^ d3_base) != 0 for v in nullw
                            ):
                                if rec([mf]):
                                    return False, sorted(hits)

        else:
            q3, q4 = pB
            rhs3_1, d2_12 = qs.prod_deg3_deg2(q1, q2)
            rhs3_2, d2_34 = qs.prod_deg3_deg2(q3, q4)
            ok, part, ker = gf2_solve_system(
                qs.qlin_cols_deg3(q2) + qs.qlin_cols_deg3(q1)
                + qs.qlin_cols_deg3(q4) + qs.qlin_cols_deg3(q3),
                rhs3_1 ^ rhs3_2,
            )
            if not ok:
                continue
            if len(ker) > 12:
                return False, []
            for sol_off in span_elements(ker):
                sol = part ^ sol_off
                l1 = sol & mask_d
                l2 = (sol >> d) & mask_d
                l3 = (sol >> (2 * d)) & mask_d
                l4 = (sol >> (3 * d)) & mask_d
                if d4_val == 0:
                    d3_u = rhs3_1 ^ qs.qlin_deg3_deg2(q2, l1)[0] ^ qs.qlin_deg3_deg2(q1, l2)[0]
                    if d3_u == 0:
                        continue
                _, d2_1 = qs.qlin_deg3_deg2(q2, l1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, l2)
                _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
                _, d2_4 = qs.qlin_deg3_deg2(q3, l4)
                r0 = (
                    d2_12 ^ d2_34 ^ d2_1 ^ d2_2 ^ d2_3 ^ d2_4
                    ^ qs.ctx.wedge_qmask(l1, l2) ^ qs.ctx.wedge_qmask(l3, l4)
                )
                okq, mf, _ = gf2_solve_system(qs.basis_q, r0)
                if okq and gf2_full_reduce(mf, qtrap_rref) != 0:
                    if rec([mf]):
                        return False, sorted(hits)

    return (len(hits) == 0), sorted(hits)


def _check_typeL_fixed_q2_l1(
    qs: QuadSpace,
    q2: int,
    l1: int,
    qtrap_rref: Sequence[Tuple[int, int]],
    qtrap_nz: Sequence[int],
    deg4_B_zero: Sequence[Tuple[int, int]],
) -> Tuple[bool, List[int]]:
    """
    Tier-3 EXACT Zero-SAT Type-L check for FIXED cubic factor (q2, l1) (deg3(l1*q2) != 0)!
      u = l1, v = q2 + l2 (ONLY l2 is free!).
    Eliminates ALL q2==q4 over-approximation!
    """
    d = qs.d
    mask_d = (1 << d) - 1
    d3_u, d2_u = qs.qlin_deg3_deg2(q2, l1)
    assert d3_u != 0
    hits: Set[int] = set()

    # Branch 1: l3*(q4 + l4) + l1*(q2 + l2) = f
    # Exact deg3 equation: deg3(q4 * l3) == d3_u (linear in l3 ONLY!)
    for q4 in qtrap_nz:
        ok, part, ker = gf2_solve_system(qs.qlin_cols_deg3(q4), d3_u)
        if not ok:
            continue
        if len(ker) > 10:
            return False, []
        for so in span_elements(ker):
            l3 = part ^ so
            _, d2_x = qs.qlin_deg3_deg2(q4, l3)
            hs = check_residue_hits_outside(qs, d2_u ^ d2_x, [l1, l3], qtrap_rref)
            if hs:
                hits.update(hs)
                return False, sorted(hits)

    # Branch 2: (q3 + l3)*(q4 + l4) + l1*(q2 + l2) = f with deg4(q3*q4) == 0
    # Exact deg3 equation: deg3(q4*l3 + q3*l4) == d3_u ^ deg3(q3*q4) (linear in (l3, l4)!)
    for (q3, q4) in deg4_B_zero:
        rhs3_34, d2_34 = qs.prod_deg3_deg2(q3, q4)
        ok, part, ker = gf2_solve_system(
            qs.qlin_cols_deg3(q4) + qs.qlin_cols_deg3(q3), d3_u ^ rhs3_34
        )
        if not ok:
            continue
        if len(ker) > 10:
            return False, []
        for so in span_elements(ker):
            sol = part ^ so
            l3 = sol & mask_d
            l4 = (sol >> d) & mask_d
            _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
            _, d2_4 = qs.qlin_deg3_deg2(q3, l4)
            r0 = d2_u ^ d2_34 ^ d2_3 ^ d2_4 ^ qs.ctx.wedge_qmask(l3, l4)
            hs = check_residue_hits_outside(qs, r0, [l1], qtrap_rref)
            if hs:
                hits.update(hs)
                return False, sorted(hits)

    return True, []


def check_typeL_zerosat(
    qs: QuadSpace, qtrap_basis: Sequence[int], collect_all_hits: bool = False
) -> Tuple[bool, List[int], Dict]:
    """Tier-1 universal Type-L check across ALL profiles of Q*."""
    qtrap_rref = gf2_rref(qtrap_basis)
    qstar_nz = span_elements(qs.qstar_basis)[1:]
    qtrap_nz = span_elements(qtrap_basis)[1:]
    planes_A = planes_in_basis(qs.qstar_basis)
    planes_B = planes_in_basis(qtrap_basis)
    deg4_B: Dict[int, List[Tuple[int, int]]] = {}
    for p in planes_B:
        deg4_B.setdefault(qs.prod_deg4(p[0], p[1]), []).append(p)
    deg4_B_zero = deg4_B.get(0, [])

    hits: Set[int] = set()
    for q2 in qstar_nz:
        ok, hs = _check_typeL_cubic_profile(
            qs, q2, qtrap_basis, qtrap_rref, qtrap_nz, deg4_B_zero, collect_all=collect_all_hits
        )
        if not ok:
            if not hs:
                return False, [], {"error": "large_ker"}
            hits.update(hs)
            if not collect_all_hits:
                return False, sorted(hits), {"n_planes_A": len(planes_A), "n_planes_B": len(planes_B)}

    for pA in planes_A:
        d4_val = qs.prod_deg4(pA[0], pA[1])
        ok, hs = _check_typeL_plane_profile(
            qs, pA, d4_val, qtrap_rref, qtrap_nz, deg4_B.get(d4_val, []), collect_all=collect_all_hits
        )
        if not ok:
            if not hs:
                return False, [], {"error": "large_ker"}
            hits.update(hs)
            if not collect_all_hits:
                return False, sorted(hits), {"n_planes_A": len(planes_A), "n_planes_B": len(planes_B)}

    return (len(hits) == 0), sorted(hits), {"n_planes_A": len(planes_A), "n_planes_B": len(planes_B)}


# =============================================================================
# 5. Case 1 Zero-SAT Certificate Extractor
# =============================================================================

def certify_case1_zerosat(qs: QuadSpace, extract_pfaffians: bool = True) -> Dict:
    d = qs.d
    r1 = qs.r1
    N = 1 << r1

    minors4: List[Tuple[int, int, int, int]] = []
    if extract_pfaffians:
        non_qstar = [m for m in range(1, N) if m not in qs.qstar_set]
        uncovered = set(non_qstar)
        S_map = {m: qs.alt_of_mask(m) for m in non_qstar}
        while uncovered:
            best_q = None
            best_cov: Set[int] = set()
            for quad in qs.ctx.quads4:
                cov = {m for m in uncovered if qs.ctx.eval_pf4(S_map[m], quad)}
                if len(cov) > len(best_cov):
                    best_cov = cov
                    best_q = quad
                    if len(cov) == len(uncovered):
                        break
            assert best_q is not None and best_cov
            minors4.append(best_q)
            uncovered -= best_cov

    rle4_list = [m for m in range(N) if qs.ranks[m] <= 4]
    rle4_rref = gf2_rref(rle4_list)
    dim_rle4 = len(rle4_rref)

    minors6: List[Tuple[int, int, int, int, int, int]] = []
    if extract_pfaffians:
        rk_ge6 = [m for m in range(1, N) if qs.ranks[m] >= 6]
        if rk_ge6:
            unc6 = set(rk_ge6)
            S6 = {m: qs.alt_of_mask(m) for m in rk_ge6}
            all_idx6 = list(itertools.combinations(range(d), 6))
            while unc6:
                best_6 = None
                best_cov6: Set[int] = set()
                for idx6 in all_idx6:
                    cov = {m for m in unc6 if qs.ctx.eval_pf6(S6[m], idx6)}
                    if len(cov) > len(best_cov6):
                        best_cov6 = cov
                        best_6 = idx6
                        if len(cov) == len(unc6):
                            break
                assert best_6 is not None and best_cov6
                minors6.append(best_6)
                unc6 -= best_cov6

    if dim_rle4 < r1:
        ann = gf2_nullspace_of_rows([bv for _, bv in rle4_rref], r1)
        assert ann
        return {
            "case1_ok": True,
            "mode": "universal_lambda",
            "lambda": ann[0],
            "dim_rle4": dim_rle4,
            "n_rle4": len(rle4_list),
            "minors4": [list(q) for q in minors4],
            "minors6": [list(q) for q in minors6],
            "n_ch1": 0,
        }

    rk4_out = [m for m in qs.rk4_list if m not in qs.qstar_set]
    ch1_planes: Set[Tuple[int, int]] = set()
    rk4_alts: List[Tuple[int, List[int]]] = []
    for m in rk4_out:
        Sm = qs.alt_of_mask(m)
        rk4_alts.append((m, Sm))
        b4 = [bv for _, bv in gf2_rref(Sm)]
        for p in planes_in_basis(b4):
            ch1_planes.add(p)

    best_quad_gain = 0
    plane_lambdas: Dict[Tuple[int, int], int] = {}
    for p in sorted(ch1_planes):
        Sg = qs.ctx.qmask_to_alt(qs.ctx.wedge_qmask(p[0], p[1]))
        unlk = [m for (m, Sm) in rk4_alts if gf2_rank([Sm[r] ^ Sg[r] for r in range(d)]) <= 2]
        comb_rref = gf2_rref(qs.qstar_basis + unlk)
        gn = len(comb_rref) - qs.dim_qstar
        if gn > best_quad_gain:
            best_quad_gain = gn
        if len(comb_rref) >= r1:
            return {
                "case1_ok": False,
                "mode": "ch1_fail",
                "dim_rle4": dim_rle4,
                "n_ch1": len(ch1_planes),
                "best_quad_gain": best_quad_gain,
            }
        ann = gf2_nullspace_of_rows([bv for _, bv in comb_rref], r1)
        plane_lambdas[p] = ann[0]

    return {
        "case1_ok": True,
        "mode": "ch1_lambdas",
        "dim_rle4": dim_rle4,
        "n_rle4": len(rle4_list),
        "n_rk4_out": len(rk4_out),
        "n_ch1": len(ch1_planes),
        "best_quad_gain": best_quad_gain,
        "minors4": [list(q) for q in minors4],
        "minors6": [list(q) for q in minors6],
        "distinct_lambdas": len(set(plane_lambdas.values())),
    }


# =============================================================================
# 6. Master 4-Tier Zero-SAT 1-Slack Certifier (Pure ANF + Optional d=6 Exact TT)
# =============================================================================

def _typeL_unlocks_concrete_g(
    qs: QuadSpace, d4_g: int, d3_g: int, d2_g: int, qt_basis: Sequence[int]
) -> Tuple[bool, Set[int]]:
    """Pure-ANF exact Type-L unlocks for ONE fixed concrete escape gate g = (d4_g, d3_g, d2_g)."""
    d = qs.d
    mask_d = (1 << d) - 1
    qt_rref = gf2_rref(qt_basis)
    qt_nz = span_elements(qt_basis)[1:]
    match_B = [p for p in planes_in_basis(qt_basis) if qs.prod_deg4(p[0], p[1]) == d4_g]
    unlocks: Set[int] = set()
    if d4_g == 0:
        for q4 in qt_nz:
            ok, part, ker = gf2_solve_system(qs.qlin_cols_deg3(q4), d3_g)
            if not ok:
                continue
            if len(ker) > 12:
                return False, set()
            for so in span_elements(ker):
                l3 = part ^ so
                if l3 == 0:
                    continue
                _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
                hs = check_residue_hits_outside(qs, d2_g ^ d2_3, [l3], qt_rref)
                if hs:
                    unlocks.update(hs)
    for (q3, q4) in match_B:
        d3_34, d2_34 = qs.prod_deg3_deg2(q3, q4)
        ok, part, ker = gf2_solve_system(
            qs.qlin_cols_deg3(q4) + qs.qlin_cols_deg3(q3), d3_g ^ d3_34
        )
        if not ok:
            continue
        if len(ker) > 12:
            return False, set()
        for so in span_elements(ker):
            sol = part ^ so
            l3 = sol & mask_d
            l4 = (sol >> d) & mask_d
            _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
            _, d2_4 = qs.qlin_deg3_deg2(q3, l4)
            r0 = d2_g ^ d2_34 ^ d2_3 ^ d2_4 ^ qs.ctx.wedge_qmask(l3, l4)
            okq, mf, _ = gf2_solve_system(qs.basis_q, r0)
            if okq and gf2_full_reduce(mf, qt_rref) != 0:
                unlocks.add(mf)
    return True, unlocks


def _close_concrete_g_anf(
    qs: QuadSpace,
    d4_g: int,
    d3_g: int,
    d2_g: int,
    init_qt: Sequence[int],
    profile: Tuple[str, Tuple[int, ...]],
) -> Tuple[bool, int]:
    """Iteratively close Q_trap(g) for ONE concrete escape gate g using pure ANF."""
    r1 = qs.r1
    qt = list(init_qt)
    while len(qt) < r1:
        ok_f, off_f, _ = check_typeF_zerosat(qs, qt, profile=profile)
        if not ok_f:
            if not off_f:
                return False, r1
            qt = [bv for _, bv in gf2_rref(qt + off_f)]
            continue
        ok_b, unlk = _typeL_unlocks_concrete_g(qs, d4_g, d3_g, d2_g, qt)
        if not ok_b:
            return False, r1
        if not unlk:
            return True, len(qt)
        qt = [bv for _, bv in gf2_rref(qt + list(unlk))]
    return False, r1


def _collect_plane_typeL_candidates(
    qs: QuadSpace, pA: Tuple[int, int], qt_basis: Sequence[int]
) -> Tuple[bool, Set[Tuple[int, int]]]:
    """Collect ALL (l1, l2) pairs on 2-plane pA having any Step-1 Type-L unlock outside qt_basis."""
    d = qs.d
    mask_d = (1 << d) - 1
    q1, q2 = pA
    d4_val = qs.prod_deg4(q1, q2)
    d3_12, d2_12 = qs.prod_deg3_deg2(q1, q2)
    qt_rref = gf2_rref(qt_basis)
    qt_nz = span_elements(qt_basis)[1:]
    match_B = [p for p in planes_in_basis(qt_basis) if qs.prod_deg4(p[0], p[1]) == d4_val]
    setA = {q1, q2, q1 ^ q2}
    cands: Set[Tuple[int, int]] = set()

    def add_if_deg3(l1: int, l2: int) -> None:
        if d4_val == 0 and (d3_12 ^ qs.qlin_deg3_deg2(q2, l1)[0] ^ qs.qlin_deg3_deg2(q1, l2)[0]) == 0:
            return
        cands.add((l1, l2))

    if d4_val == 0:
        c2, c1 = qs.qlin_cols_deg3(q2), qs.qlin_cols_deg3(q1)
        for q4 in qt_nz:
            ok, part, ker = gf2_solve_system(c2 + c1 + qs.qlin_cols_deg3(q4), d3_12)
            if not ok:
                continue
            if len(ker) > 14:
                return False, set()
            for so in span_elements(ker):
                sol = part ^ so
                l1 = sol & mask_d
                l2 = (sol >> d) & mask_d
                l3 = (sol >> (2 * d)) & mask_d
                if l3 == 0:
                    continue
                d3_3, d2_3 = qs.qlin_deg3_deg2(q4, l3)
                if d3_3 == 0:
                    continue
                _, d2_1 = qs.qlin_deg3_deg2(q2, l1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, l2)
                r0 = d2_12 ^ d2_1 ^ d2_2 ^ d2_3 ^ qs.ctx.wedge_qmask(l1, l2)
                if check_residue_hits_outside(qs, r0, [l3], qt_rref):
                    add_if_deg3(l1, l2)

    for pB in match_B:
        inter = setA & {pB[0], pB[1], pB[0] ^ pB[1]}
        if len(inter) == 3:
            _, _, ker = gf2_solve_system(qs.qlin_cols_deg3(q2) + qs.qlin_cols_deg3(q1), 0)
            if len(ker) > 12:
                return False, set()
            for sol in span_elements(ker):
                m1 = sol & mask_d
                m2 = (sol >> d) & mask_d
                if m1 == 0 and m2 == 0:
                    continue
                _, d2_1 = qs.qlin_deg3_deg2(q2, m1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, m2)
                r0_base = d2_1 ^ d2_2 ^ qs.ctx.wedge_qmask(m1, m2)
                if not check_residue_hits_outside(qs, r0_base, [m1, m2], qt_rref):
                    continue
                cols = (
                    [qs.ctx.wedge_qmask(m2, 1 << k) for k in range(d)]
                    + [qs.ctx.wedge_qmask(m1, 1 << k) for k in range(d)]
                    + list(qs.basis_q)
                )
                okw, partw, nullw = gf2_solve_system(cols, r0_base)
                if not okw:
                    continue
                if len(nullw) > 14:
                    return False, set()
                for so in span_elements(nullw):
                    w = partw ^ so
                    if gf2_full_reduce(w >> (2 * d), qt_rref) != 0:
                        add_if_deg3(w & mask_d, (w >> d) & mask_d)
        elif len(inter) == 1:
            qa = next(iter(inter))
            qb = q2 if q1 == qa else q1
            qd = pB[1] if pB[0] == qa else pB[0]
            swapped = (qa == q2)
            rhs3_1, d2_ab = qs.prod_deg3_deg2(qa, qb)
            rhs3_2, d2_ad = qs.prod_deg3_deg2(qa, qd)
            ok, part, ker = gf2_solve_system(
                qs.qlin_cols_deg3(qa) + qs.qlin_cols_deg3(qb) + qs.qlin_cols_deg3(qd),
                rhs3_1 ^ rhs3_2,
            )
            if not ok:
                continue
            if len(ker) > 12:
                return False, set()
            for so in span_elements(ker):
                sol = part ^ so
                m2 = sol & mask_d
                la = (sol >> d) & mask_d
                lap = (sol >> (2 * d)) & mask_d
                _, d2_m2 = qs.qlin_deg3_deg2(qa, m2)
                _, d2_la = qs.qlin_deg3_deg2(qb, la)
                _, d2_lap = qs.qlin_deg3_deg2(qd, lap)
                r0_base = d2_ab ^ d2_ad ^ d2_m2 ^ d2_la ^ d2_lap ^ qs.ctx.wedge_qmask(lap, m2)
                m13 = la ^ lap
                if not check_residue_hits_outside(qs, r0_base, [m13], qt_rref):
                    continue
                cols = [qs.ctx.wedge_qmask(m13, 1 << k) for k in range(d)] + list(qs.basis_q)
                okw, partw, nullw = gf2_solve_system(cols, r0_base)
                if not okw:
                    continue
                if len(nullw) > 14:
                    return False, set()
                for so2 in span_elements(nullw):
                    w = partw ^ so2
                    if gf2_full_reduce(w >> d, qt_rref) != 0:
                        lb = w & mask_d
                        add_if_deg3(lb, la) if swapped else add_if_deg3(la, lb)
        else:
            q3, q4 = pB
            rhs3_1, d2_12_p = qs.prod_deg3_deg2(q1, q2)
            rhs3_2, d2_34 = qs.prod_deg3_deg2(q3, q4)
            ok, part, ker = gf2_solve_system(
                qs.qlin_cols_deg3(q2) + qs.qlin_cols_deg3(q1)
                + qs.qlin_cols_deg3(q4) + qs.qlin_cols_deg3(q3),
                rhs3_1 ^ rhs3_2,
            )
            if not ok:
                continue
            if len(ker) > 14:
                return False, set()
            for so in span_elements(ker):
                sol = part ^ so
                l1 = sol & mask_d
                l2 = (sol >> d) & mask_d
                l3 = (sol >> (2 * d)) & mask_d
                l4 = (sol >> (3 * d)) & mask_d
                _, d2_1 = qs.qlin_deg3_deg2(q2, l1)
                _, d2_2 = qs.qlin_deg3_deg2(q1, l2)
                _, d2_3 = qs.qlin_deg3_deg2(q4, l3)
                _, d2_4 = qs.qlin_deg3_deg2(q3, l4)
                r0 = (
                    d2_12_p ^ d2_34 ^ d2_1 ^ d2_2 ^ d2_3 ^ d2_4
                    ^ qs.ctx.wedge_qmask(l1, l2) ^ qs.ctx.wedge_qmask(l3, l4)
                )
                okq, mf, _ = gf2_solve_system(qs.basis_q, r0)
                if okq and gf2_full_reduce(mf, qt_rref) != 0:
                    add_if_deg3(l1, l2)
    return True, cands


def certify_1slack_zerosat(
    d: int,
    basis_qmasks: Sequence[int],
    extract_pfaffians: bool = True,
    allow_tier2: bool = True,
    allow_tier3: bool = True,
    allow_tier4: bool = False,
    max_tier1_dim: int = 0,
) -> Dict:
    t0 = time.time()
    qs = QuadSpace(d, basis_qmasks)
    if qs.miss <= 0:
        return {
            "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": 0,
            "sealed": False, "mode": "0slack_full",
            "time_s": round(time.time() - t0, 4),
        }

    # Step 1: Case 1 (quadratic escape gate)
    c1 = certify_case1_zerosat(qs, extract_pfaffians=extract_pfaffians)
    if not c1["case1_ok"]:
        return {
            "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
            "sealed": False, "mode": "case1_fail", "case1": c1,
            "time_s": round(time.time() - t0, 4),
        }

    # Step 2: TIER 1 — Universal Trap Subspace Q_trap
    qtrap_basis = list(qs.qstar_basis)
    univ_ok = False
    tf_stats: Dict = {}
    tl_stats: Dict = {}
    t1_limit = qs.r1 if max_tier1_dim <= 0 else min(qs.r1, max_tier1_dim + 1)
    while len(qtrap_basis) < t1_limit:
        ok_f, off_f, tf_stats = check_typeF_zerosat(qs, qtrap_basis)
        if not ok_f:
            if not off_f:
                break
            qtrap_basis = [bv for _, bv in gf2_rref(qtrap_basis + off_f)]
            continue
        ok_l, off_l, tl_stats = check_typeL_zerosat(qs, qtrap_basis, collect_all_hits=False)
        if ok_l:
            univ_ok = True
            break
        if not off_l:
            break
        qtrap_basis = [bv for _, bv in gf2_rref(qtrap_basis + off_l)]

    if univ_ok:
        return {
            "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
            "sealed": True, "mode": "universal_qtrap",
            "dim_qtrap": len(qtrap_basis),
            "qstar_basis": qs.qstar_basis,
            "qtrap_basis": qtrap_basis,
            "case1": c1,
            "typeF": tf_stats,
            "typeL": tl_stats,
            "time_s": round(time.time() - t0, 4),
        }

    if not allow_tier2:
        return {
            "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
            "sealed": False, "mode": "tier1_unsealed", "case1": c1,
            "time_s": round(time.time() - t0, 4),
        }

    # Step 3: TIER 2 — Profile-Indexed Zero-SAT Traps Q_trap(Pi_A) (+ Tier 3 l1-refinement + Tier 4 concrete-g!)
    qstar_nz = span_elements(qs.qstar_basis)[1:]
    planes_A = planes_in_basis(qs.qstar_basis)
    profile_traps: Dict[str, List[int]] = {}
    max_dim_qtrap = qs.dim_qstar
    used_tier3 = False
    used_tier4 = False
    tier3_profiles = 0
    tier4_profiles = 0
    deg4_pure_all = True

    # 3a. Cubic profiles (0, q2)
    for q2 in qstar_nz:
        qt = list(qs.qstar_basis)
        closed = False
        prof_c = ("cubic", (q2,))
        while len(qt) < qs.r1:
            ok_f, off_f, tfs = check_typeF_zerosat(qs, qt, profile=prof_c)
            if not ok_f:
                if not off_f:
                    break
                qt = [bv for _, bv in gf2_rref(qt + off_f)]
                continue
            qt_rref = gf2_rref(qt)
            qt_nz = span_elements(qt)[1:]
            pB = planes_in_basis(qt)
            d4_zero = [p for p in pB if qs.prod_deg4(p[0], p[1]) == 0]
            ok_l, off_l = _check_typeL_cubic_profile(qs, q2, qt, qt_rref, qt_nz, d4_zero, collect_all=False)
            if ok_l:
                closed = True
                if not tfs["deg4_pure_ok"]:
                    deg4_pure_all = False
                break
            if not off_l:
                break
            qt = [bv for _, bv in gf2_rref(qt + off_l)]

        if closed:
            profile_traps[f"c:{hex(q2)}"] = qt
            if len(qt) > max_dim_qtrap:
                max_dim_qtrap = len(qt)
            continue

        # Tier 3 fallback on this single cubic profile (0, q2): split by l1 in F_2^d \ ker(c2)!
        if not allow_tier3:
            return {
                "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                "sealed": False, "mode": "tier2_cubic_fail",
                "fail_profile": f"c:{hex(q2)}", "case1": c1,
                "time_s": round(time.time() - t0, 4),
            }
        used_tier3 = True
        tier3_profiles += 1
        qt0_rref = qs.qstar_rref
        qt0_nz = qstar_nz
        pB0 = planes_A
        d4_zero0 = [p for p in pB0 if qs.prod_deg4(p[0], p[1]) == 0]
        l1_max_dim = qs.dim_qstar
        for l1 in range(1, 1 << d):
            d3_u, d2_u = qs.qlin_deg3_deg2(q2, l1)
            if d3_u == 0:
                continue
            qt_l = list(qs.qstar_basis)
            l1_closed = False
            prof_l1 = ("fixed_l1", (q2, l1))
            while len(qt_l) < qs.r1:
                ok_fl, off_fl, tfs = check_typeF_zerosat(qs, qt_l, profile=prof_l1)
                if not ok_fl:
                    if not off_fl:
                        break
                    qt_l = [bv for _, bv in gf2_rref(qt_l + off_fl)]
                    continue
                if len(qt_l) == qs.dim_qstar:
                    qt_rref, qt_nz, d4_zero = qt0_rref, qt0_nz, d4_zero0
                else:
                    qt_rref = gf2_rref(qt_l)
                    qt_nz = span_elements(qt_l)[1:]
                    pB = planes_in_basis(qt_l)
                    d4_zero = [p for p in pB if qs.prod_deg4(p[0], p[1]) == 0]
                ok_ll, off_ll = _check_typeL_fixed_q2_l1(qs, q2, l1, qt_rref, qt_nz, d4_zero)
                if ok_ll:
                    l1_closed = True
                    break
                if not off_ll:
                    break
                qt_l = [bv for _, bv in gf2_rref(qt_l + off_ll)]
            if not l1_closed:
                if not allow_tier4:
                    return {
                        "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                        "sealed": False, "mode": "tier3_l1_fail",
                        "fail_profile": f"c:{hex(q2)},l1={hex(l1)}", "case1": c1,
                        "time_s": round(time.time() - t0, 4),
                    }
                # Tier 4 pure-ANF fallback on concrete l2 in 0..2^d - 1!
                used_tier4 = True
                tier4_profiles += 1
                dim_l2_max = qs.dim_qstar
                for l2 in range(1 << d):
                    d2_g = d2_u ^ qs.ctx.wedge_qmask(l1, l2)
                    ok_g, dim_g = _close_concrete_g_anf(qs, 0, d3_u, d2_g, qs.qstar_basis, prof_l1)
                    if not ok_g:
                        return {
                            "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                            "sealed": False, "mode": "tier4_cubic_fail",
                            "fail_profile": f"c:{hex(q2)},l1={hex(l1)},l2={hex(l2)}", "case1": c1,
                            "time_s": round(time.time() - t0, 4),
                        }
                    if dim_g > dim_l2_max:
                        dim_l2_max = dim_g
                if dim_l2_max > l1_max_dim:
                    l1_max_dim = dim_l2_max
            elif len(qt_l) > l1_max_dim:
                l1_max_dim = len(qt_l)
        if l1_max_dim > max_dim_qtrap:
            max_dim_qtrap = l1_max_dim
        profile_traps[f"c:{hex(q2)}"] = [-l1_max_dim]

    # 3b. 2-plane profiles Pi_A <= Q*
    for pA in planes_A:
        d4_val = qs.prod_deg4(pA[0], pA[1])
        qt = list(qs.qstar_basis)
        closed = False
        prof_p = ("plane", pA)
        while len(qt) < qs.r1:
            ok_f, off_f, tfs = check_typeF_zerosat(qs, qt, profile=prof_p)
            if not ok_f:
                if not off_f:
                    break
                qt = [bv for _, bv in gf2_rref(qt + off_f)]
                continue
            qt_rref = gf2_rref(qt)
            qt_nz = span_elements(qt)[1:]
            pB = planes_in_basis(qt)
            match_B = [p for p in pB if qs.prod_deg4(p[0], p[1]) == d4_val]
            ok_l, off_l = _check_typeL_plane_profile(
                qs, pA, d4_val, qt_rref, qt_nz, match_B, collect_all=False
            )
            if ok_l:
                closed = True
                if not tfs["deg4_pure_ok"]:
                    deg4_pure_all = False
                break
            if not off_l:
                break
            qt = [bv for _, bv in gf2_rref(qt + off_l)]
        if not closed:
            if not allow_tier4:
                return {
                    "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                    "sealed": False, "mode": "tier2_plane_fail",
                    "fail_profile": f"p:{hex(pA[0])},{hex(pA[1])}", "case1": c1,
                    "time_s": round(time.time() - t0, 4),
                }
            # Tier 4 pure-ANF fallback on 2-plane pA: Type-F init + exact Step-1 Type-L candidates!
            qt_init = list(qs.qstar_basis)
            tf_ok = False
            while len(qt_init) < qs.r1:
                ok_f0, off_f0, _ = check_typeF_zerosat(qs, qt_init, profile=prof_p)
                if ok_f0:
                    tf_ok = True
                    break
                if not off_f0:
                    break
                qt_init = [bv for _, bv in gf2_rref(qt_init + off_f0)]
            if not tf_ok:
                return {
                    "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                    "sealed": False, "mode": "tier4_plane_tf_fail",
                    "fail_profile": f"p:{hex(pA[0])},{hex(pA[1])}", "case1": c1,
                    "time_s": round(time.time() - t0, 4),
                }
            ok_b, cands = _collect_plane_typeL_candidates(qs, pA, qt_init)
            if not ok_b:
                return {
                    "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                    "sealed": False, "mode": "tier4_plane_large_ker",
                    "fail_profile": f"p:{hex(pA[0])},{hex(pA[1])}", "case1": c1,
                    "time_s": round(time.time() - t0, 4),
                }
            used_tier4 = True
            tier4_profiles += 1
            q1, q2 = pA
            d3_12, d2_12 = qs.prod_deg3_deg2(q1, q2)
            p_max_dim = len(qt_init)
            for (l1, l2) in cands:
                d3_1, d2_1 = qs.qlin_deg3_deg2(q2, l1)
                d3_2, d2_2 = qs.qlin_deg3_deg2(q1, l2)
                ok_g, dim_g = _close_concrete_g_anf(
                    qs, d4_val, d3_12 ^ d3_1 ^ d3_2,
                    d2_12 ^ d2_1 ^ d2_2 ^ qs.ctx.wedge_qmask(l1, l2),
                    qt_init, prof_p,
                )
                if not ok_g:
                    return {
                        "d": d, "r1": qs.r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                        "sealed": False, "mode": "tier4_plane_fail",
                        "fail_profile": f"p:{hex(q1)},{hex(q2)},l1={hex(l1)},l2={hex(l2)}", "case1": c1,
                        "time_s": round(time.time() - t0, 4),
                    }
                if dim_g > p_max_dim:
                    p_max_dim = dim_g
            profile_traps[f"p:{hex(pA[0])},{hex(pA[1])}"] = [-p_max_dim]
            if p_max_dim > max_dim_qtrap:
                max_dim_qtrap = p_max_dim
            continue
        profile_traps[f"p:{hex(pA[0])},{hex(pA[1])}"] = qt
        if len(qt) > max_dim_qtrap:
            max_dim_qtrap = len(qt)

    mode_out = "tier4_concrete_anf" if used_tier4 else ("l1_refined_qtrap" if used_tier3 else "profile_qtrap")
    return {
        "d": d,
        "r1": qs.r1,
        "dim_qstar": qs.dim_qstar,
        "miss": qs.miss,
        "sealed": True,
        "mode": mode_out,
        "dim_qtrap": max_dim_qtrap,
        "n_profiles": len(profile_traps),
        "tier3_profiles": tier3_profiles,
        "tier4_profiles": tier4_profiles,
        "qstar_basis": qs.qstar_basis,
        "profile_traps": profile_traps,
        "case1": c1,
        "typeF": {"deg4_pure_ok": deg4_pure_all},
        "time_s": round(time.time() - t0, 4),
    }


# =============================================================================
# 7. Exact 64-Bit Truth-Table Tier-4 Verifier for d = 6 (Zero SAT!)
# =============================================================================

def _dual_basis_bits(vecs: Sequence[int], nbits: int) -> List[int]:
    """Return a basis of the orthogonal complement of span(vecs) in F_2^nbits."""
    pivs: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = (x & -x).bit_length() - 1
            b = pivs.get(p)
            if b is None:
                for q, brow in pivs.items():
                    if (x >> q) & 1:
                        x ^= brow
                for q in list(pivs.keys()):
                    if (pivs[q] >> p) & 1:
                        pivs[q] ^= x
                pivs[p] = x
                break
            x ^= b
    free_cols = [c for c in range(nbits) if c not in pivs]
    dual: List[int] = []
    for fc in free_cols:
        dv = 1 << fc
        for p, row in pivs.items():
            if (row >> fc) & 1:
                dv |= 1 << p
        dual.append(dv)
    return dual


def certify_1slack_tier4_d6_tt(d: int, basis_qmasks: Sequence[int]) -> Dict:
    """
    100% EXACT, ZERO-SAT 64-bit truth-table Tier-4 certifier for d = 6 subspaces.
    Prunes all Tier-2/3-closed profiles via pure ANF first, then closes every remaining
    concrete escape gate g = u * v (u, v in Q* + Aff) inside Q_0 + Aff + <g> using
    exact 64-bit Boolean truth tables and dual-annihilator Type-F queries.
    """
    assert d == 6, "certify_1slack_tier4_d6_tt requires d == 6"
    t0 = time.time()
    # First try pure-ANF Tier 1-4 (fast path!)
    r_anf = certify_1slack_zerosat(d, basis_qmasks, extract_pfaffians=False, allow_tier3=True, allow_tier4=True)
    if r_anf["sealed"] or r_anf["mode"] in ("0slack_full", "case1_fail"):
        return r_anf

    qs = QuadSpace(d, basis_qmasks)
    r1 = qs.r1
    qstar_nz = span_elements(qs.qstar_basis)[1:]
    planes_A = planes_in_basis(qs.qstar_basis)
    qt0_rref = qs.qstar_rref
    d4_zero0 = [p for p in planes_A if qs.prod_deg4(p[0], p[1]) == 0]

    fail_cubics_l1: List[Tuple[int, int]] = []
    fail_planes: List[Tuple[int, int]] = []
    for q2 in qstar_nz:
        qt = list(qs.qstar_basis)
        closed = False
        while len(qt) < r1:
            ok_f, off_f, _ = check_typeF_zerosat(qs, qt, profile=("cubic", (q2,)))
            if not ok_f:
                if not off_f:
                    break
                qt = [bv for _, bv in gf2_rref(qt + off_f)]
                continue
            qt_rref = gf2_rref(qt)
            qt_nz = span_elements(qt)[1:]
            d4_zero = [p for p in planes_in_basis(qt) if qs.prod_deg4(p[0], p[1]) == 0]
            ok_l, off_l = _check_typeL_cubic_profile(qs, q2, qt, qt_rref, qt_nz, d4_zero, collect_all=False)
            if ok_l:
                closed = True
                break
            if not off_l:
                break
            qt = [bv for _, bv in gf2_rref(qt + off_l)]
        if closed:
            continue
        for l1 in range(1, 1 << d):
            if qs.qlin_deg3_deg2(q2, l1)[0] == 0:
                continue
            qt_l = list(qs.qstar_basis)
            l1_closed = False
            while len(qt_l) < r1:
                ok_fl, off_fl, _ = check_typeF_zerosat(qs, qt_l, profile=("fixed_l1", (q2, l1)))
                if not ok_fl:
                    if not off_fl:
                        break
                    qt_l = [bv for _, bv in gf2_rref(qt_l + off_fl)]
                    continue
                if len(qt_l) == qs.dim_qstar:
                    qt_rref, qt_nz, d4_zero = qt0_rref, qstar_nz, d4_zero0
                else:
                    qt_rref = gf2_rref(qt_l)
                    qt_nz = span_elements(qt_l)[1:]
                    d4_zero = [p for p in planes_in_basis(qt_l) if qs.prod_deg4(p[0], p[1]) == 0]
                ok_ll, off_ll = _check_typeL_fixed_q2_l1(qs, q2, l1, qt_rref, qt_nz, d4_zero)
                if ok_ll:
                    l1_closed = True
                    break
                if not off_ll:
                    break
                qt_l = [bv for _, bv in gf2_rref(qt_l + off_ll)]
            if not l1_closed:
                fail_cubics_l1.append((q2, l1))

    for pA in planes_A:
        d4_val = qs.prod_deg4(pA[0], pA[1])
        qt = list(qs.qstar_basis)
        closed = False
        while len(qt) < r1:
            ok_f, off_f, _ = check_typeF_zerosat(qs, qt, profile=("plane", pA))
            if not ok_f:
                if not off_f:
                    break
                qt = [bv for _, bv in gf2_rref(qt + off_f)]
                continue
            qt_rref = gf2_rref(qt)
            qt_nz = span_elements(qt)[1:]
            match_B = [p for p in planes_in_basis(qt) if qs.prod_deg4(p[0], p[1]) == d4_val]
            ok_l, off_l = _check_typeL_plane_profile(qs, pA, d4_val, qt_rref, qt_nz, match_B, collect_all=False)
            if ok_l:
                closed = True
                break
            if not off_l:
                break
            qt = [bv for _, bv in gf2_rref(qt + off_l)]
        if not closed:
            fail_planes.append(pA)

    N = 64
    all_ones = (1 << N) - 1
    var_tt = [0] * d
    for x in range(N):
        for i in range(d):
            if (x >> i) & 1:
                var_tt[i] |= 1 << x
    lin_tt = [0] * (1 << d)
    for m in range(1, 1 << d):
        lsb = m & -m
        lin_tt[m] = lin_tt[m ^ lsb] ^ var_tt[lsb.bit_length() - 1]

    def qmask_to_tt(qm: int) -> int:
        tt = 0
        idx = 0
        for i in range(d):
            for j in range(i + 1, d):
                if (qm >> idx) & 1:
                    tt ^= var_tt[i] & var_tt[j]
                idx += 1
        return tt

    q0_basis_tt = [qmask_to_tt(qm) for qm in basis_qmasks]
    q0_tt = [0] * (1 << r1)
    for m in range(1, 1 << r1):
        lsb = m & -m
        q0_tt[m] = q0_tt[m ^ lsb] ^ q0_basis_tt[lsb.bit_length() - 1]

    v0_basis_tt = [all_ones] + var_tt + q0_basis_tt
    v0_rref: Dict[int, Tuple[int, int]] = {}
    for tt_v, qm_v in [(all_ones, 0)] + [(var_tt[i], 0) for i in range(d)] + [(q0_basis_tt[k], 1 << k) for k in range(r1)]:
        x, m = tt_v, qm_v
        while x:
            p = (x & -x).bit_length() - 1
            row = v0_rref.get(p)
            if row is None:
                v0_rref[p] = (x, m)
                break
            x ^= row[0]
            m ^= row[1]
    v0_pivs = sorted(v0_rref.items())

    def reduce_mod_v0(tt: int) -> Tuple[int, int]:
        x, m = tt, 0
        for p, (r_tt, r_m) in v0_pivs:
            if (x >> p) & 1:
                x ^= r_tt
                m ^= r_m
        return x, m

    qstar_rref = qs.qstar_rref
    target_cosets: Dict[Tuple[int, int], int] = {}
    for (q2, l1) in fail_cubics_l1:
        q2_t, l1_t = q0_tt[q2], lin_tt[l1]
        base = l1_t & q2_t
        for l2 in range(1 << d):
            g_tt = base ^ (l1_t & lin_tt[l2])
            rem, qm = reduce_mod_v0(g_tt)
            if rem != 0:
                key = (rem, gf2_full_reduce(qm, qstar_rref))
                if key not in target_cosets:
                    target_cosets[key] = g_tt
    for (q1, q2) in fail_planes:
        q1_t, q2_t = q0_tt[q1], q0_tt[q2]
        for l1 in range(1 << d):
            u_t = q1_t ^ lin_tt[l1]
            for l2 in range(1 << d):
                g_tt = u_t & (q2_t ^ lin_tt[l2])
                rem, qm = reduce_mod_v0(g_tt)
                if rem != 0:
                    key = (rem, gf2_full_reduce(qm, qstar_rref))
                    if key not in target_cosets:
                        target_cosets[key] = g_tt

    def build_typeL_map(qt_basis: Sequence[int]) -> Dict[int, Set[int]]:
        qt_rref = gf2_rref(qt_basis)
        qt_nz = span_elements(qt_basis)[1:]
        qt_pl = planes_in_basis(qt_basis)
        rmap: Dict[int, Set[int]] = {}
        for q2 in qt_nz:
            q2_t = q0_tt[q2]
            for l1 in range(1, 1 << d):
                l1_t = lin_tt[l1]
                base = l1_t & q2_t
                for l2 in range(1 << d):
                    rem, qm = reduce_mod_v0(base ^ (l1_t & lin_tt[l2]))
                    qr = gf2_full_reduce(qm, qt_rref)
                    if rem == 0:
                        assert qr == 0
                        continue
                    s = rmap.get(rem)
                    if s is None:
                        rmap[rem] = {qr}
                    else:
                        s.add(qr)
        for (q1, q2) in qt_pl:
            q1_t, q2_t = q0_tt[q1], q0_tt[q2]
            for l1 in range(1 << d):
                u_t = q1_t ^ lin_tt[l1]
                for l2 in range(1 << d):
                    rem, qm = reduce_mod_v0(u_t & (q2_t ^ lin_tt[l2]))
                    qr = gf2_full_reduce(qm, qt_rref)
                    if rem == 0:
                        assert qr == 0
                        continue
                    s = rmap.get(rem)
                    if s is None:
                        rmap[rem] = {qr}
                    else:
                        s.add(qr)
        return rmap

    def build_typeF_cache(qt_basis: Sequence[int]):
        qt_rref = gf2_rref(qt_basis)
        qt_elems = span_elements(qt_basis)
        B_trap = [all_ones] + var_tt + [q0_tt[b] for b in qt_basis]
        cache = []
        for qy in qt_elems:
            qy_t = q0_tt[qy]
            for ly in range(1 << d):
                base_y = qy_t ^ lin_tt[ly]
                for cy in (0, 1):
                    y0 = base_y ^ (all_ones if cy else 0)
                    if y0 == 0 or y0 == all_ones:
                        continue
                    W_gens = v0_basis_tt + [b & y0 for b in B_trap]
                    dual = _dual_basis_bits(W_gens, N)
                    ann_masks = []
                    seen_a: Set[int] = set()
                    for h in dual:
                        mh = h & y0
                        if mh != 0 and mh not in seen_a:
                            seen_a.add(mh)
                            ann_masks.append(mh)
                    cache.append((y0, ann_masks, None))
        return cache, B_trap, qt_rref

    def query_typeF(g_tt: int, cache_tuple) -> Set[int]:
        cache, B_trap, qt_rref = cache_tuple
        unlocks: Set[int] = set()
        for idx, (y0, ann_masks, piv_info) in enumerate(cache):
            hit = True
            for mh in ann_masks:
                if (g_tt & mh).bit_count() & 1:
                    hit = False
                    break
            if not hit:
                continue
            if piv_info is None:
                pivs: Dict[int, Tuple[int, int]] = {}
                null_qms: Set[int] = set()
                for b_tt in B_trap:
                    rx, rqm = reduce_mod_v0(b_tt & y0)
                    rqm = gf2_full_reduce(rqm, qt_rref)
                    while rx:
                        p = (rx & -rx).bit_length() - 1
                        row = pivs.get(p)
                        if row is None:
                            pivs[p] = (rx, rqm)
                            break
                        rx ^= row[0]
                        rqm ^= row[1]
                    else:
                        if rqm != 0:
                            null_qms.add(rqm)
                piv_info = (pivs, null_qms)
                cache[idx] = (y0, ann_masks, piv_info)
            pivs, null_qms = piv_info
            g_rem, g_qm = reduce_mod_v0(g_tt & y0)
            x = g_rem
            qm_sol = gf2_full_reduce(g_qm, qt_rref)
            while x:
                p = (x & -x).bit_length() - 1
                row = pivs.get(p)
                assert row is not None
                x ^= row[0]
                qm_sol ^= row[1]
            if qm_sol != 0:
                unlocks.add(qm_sol)
            for nq in null_qms:
                v = qm_sol ^ nq
                if v != 0:
                    unlocks.add(v)
        return unlocks

    trap_L_cache = {tuple(qs.qstar_basis): build_typeL_map(qs.qstar_basis)}
    trap_F_cache = {tuple(qs.qstar_basis): build_typeF_cache(qs.qstar_basis)}
    max_dim = qs.dim_qstar
    for (rem, qm_g), g_tt in target_cosets.items():
        qt = list(qs.qstar_basis)
        while len(qt) < r1:
            qt_key = tuple(qt)
            if qt_key not in trap_L_cache:
                trap_L_cache[qt_key] = build_typeL_map(qt)
                trap_F_cache[qt_key] = build_typeF_cache(qt)
            qt_rref = gf2_rref(qt)
            qm_cur = gf2_full_reduce(qm_g, qt_rref)
            new_u: Set[int] = set()
            for qm_o in trap_L_cache[qt_key].get(rem, ()):
                diff = qm_o ^ qm_cur
                if diff != 0:
                    new_u.add(diff)
            new_u |= query_typeF(g_tt, trap_F_cache[qt_key])
            if not new_u:
                break
            qt = [bv for _, bv in gf2_rref(qt + list(new_u))]
        if len(qt) > max_dim:
            max_dim = len(qt)
        if len(qt) == r1:
            return {
                "d": d, "r1": r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
                "sealed": False, "mode": "tier4_d6_tt_cex",
                "time_s": round(time.time() - t0, 4),
            }

    return {
        "d": d, "r1": r1, "dim_qstar": qs.dim_qstar, "miss": qs.miss,
        "sealed": True, "mode": "tier4_d6_exact_tt",
        "dim_qtrap": max_dim, "n_cosets": len(target_cosets),
        "time_s": round(time.time() - t0, 4),
    }
