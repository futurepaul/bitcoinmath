#!/usr/bin/env python3
"""
Independent Python verification suite for Track 40:
  - Exact Unrestricted Binary Multiplicative Complexity (MC) & B2 Nonlinear Count
    for 4D Binary Division Algebras, GF(16), CycMul_5, CycMul_3, Non-Bilinear Bent
    Tightness, 2^k Cyclic-Truncated Equivalence, and det_3 Trace Hyperplanes.

Zero external dependencies (pure Python standard library).
Run under: python3 -W error -B verify_track40.py
"""

from __future__ import annotations

import itertools
import os
import random
import sys
from pathlib import Path


# ---------------------------------------------------------------------------
# Basic GF(2) Linear Algebra & Polar Form Utilities
# ---------------------------------------------------------------------------

def gf2_rank(rows: list[int], width: int) -> int:
    """Rank over GF(2) of a list of row bitmasks."""
    basis: list[int] = []
    for r in rows:
        x = r & ((1 << width) - 1)
        for b in basis:
            # b has highest bit pivot
            piv = b.bit_length() - 1
            if (x >> piv) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def gf2_mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m, k, n = len(A), len(B), len(B[0])
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = 0
            for t in range(k):
                s ^= A[i][t] & B[t][j]
            C[i][j] = s
    return C


def gf2_mat_vec(A: list[list[int]], v: list[int]) -> list[int]:
    out = []
    for row in A:
        s = 0
        for a, b in zip(row, v):
            s ^= a & b
        out.append(s)
    return out


def polar_matrix_rows(func_vals: list[int], n: int) -> list[int]:
    """Compute polar matrix M_{i,j} = f(e_i + e_j) ^ f(e_i) ^ f(e_j) ^ f(0) as bitmask rows."""
    f0 = func_vals[0]
    rows = []
    for i in range(n):
        row = 0
        ei = 1 << i
        fi = func_vals[ei]
        for j in range(n):
            ej = 1 << j
            val = func_vals[ei ^ ej] ^ fi ^ func_vals[ej] ^ f0
            if val:
                row |= 1 << j
        rows.append(row)
    return rows


def bias_sum(func_vals: list[int]) -> int:
    return sum(1 if v == 0 else -1 for v in func_vals)


def unpack_bits(mask: int, n: int) -> list[int]:
    return [(mask >> i) & 1 for i in range(n)]


# ---------------------------------------------------------------------------
# Check 1: Weyl-Squaring & 150-Topology h = 4 Backward-Expansion DP (Track40Core)
# ---------------------------------------------------------------------------

def verify_core_dp_and_weyl() -> None:
    print("[1/7] Verifying Weyl-squaring identity & 150-topology h=4 DP classification...")
    rng = random.Random(40_2026)

    # 1a. Weyl-squaring on random quadratic functions on GF(2)^8
    for _ in range(40):
        # random upper-triangular quadratic form + random affine part
        upper = [[rng.randint(0, 1) if i < j else 0 for j in range(8)] for i in range(8)]
        lin = [rng.randint(0, 1) for _ in range(8)]
        const = rng.randint(0, 1)
        vals = []
        for x in range(256):
            bits = unpack_bits(x, 8)
            v = const
            for i in range(8):
                if lin[i] and bits[i]:
                    v ^= 1
                if bits[i]:
                    for j in range(i + 1, 8):
                        if upper[i][j] and bits[j]:
                            v ^= 1
            vals.append(v)
        pm = polar_matrix_rows(vals, 8)
        rk = gf2_rank(pm, 8)
        bs = bias_sum(vals)
        if rk == 8:
            assert bs * bs == 256, f"Full-rank Weyl-squaring failed: {bs}^2 != 256"
        else:
            assert bs * bs in (0, 1 << (16 - rk)), f"Weyl-squaring dichotomy failed: {bs}^2 not in {{0, 2^(16-{rk})}}"

    # 1b. Exact canonical helper topologies at h = 4 (1 x 2 x 5 x 15 = 150)
    def canon_pair(u: int, v: int) -> tuple[int, int]:
        a, b, c = u, v, u ^ v
        nz = sorted({x for x in (a, b, c) if x != 0})
        if not nz:
            return (0, 0)
        if len(nz) == 1:
            return (nz[0], 0)
        return (nz[0], nz[1])

    c1 = sorted({canon_pair(u, v) for u in range(2) for v in range(2)})
    c2 = sorted({canon_pair(u, v) for u in range(4) for v in range(4)})
    c3 = sorted({canon_pair(u, v) for u in range(8) for v in range(8)})
    assert len(c1) == 2 and len(c2) == 5 and len(c3) == 15
    assert len(c1) * len(c2) * len(c3) == 150

    def dp_step(j: int, u: int, v: int, prev: list[int]) -> list[int]:
        out = [0] * (1 << (j + 1))
        mask = (1 << j) - 1
        for s in range(1 << (j + 1)):
            lo = s & mask
            if ((s >> j) & 1) == 0:
                out[s] = 2 * prev[lo]
            else:
                out[s] = prev[lo] + prev[lo ^ u] + prev[lo ^ v] + prev[lo ^ u ^ v]
        return out

    # Check exact h=3 uniqueness and the full 150-topology h=4 (t1 >= 512, t2 >= 1024)
    # triangle classification from Track40Core.lean (134 triangle-free + 11 dim-1 + 4 dim-2 + 1 dim-0).
    d0 = [1]
    d1 = dp_step(0, 0, 0, d0)
    assert d1 == [2, 4]

    # Check exact h=3 uniqueness: 256 <= d3[c] + d3[c^u] + d3[c^v] + d3[c^u^v] iff depth-1 & c=7, u=v=0
    h3_hits = []
    for u1, v1 in c1:
        d2 = dp_step(1, u1, v1, d1)
        for u2, v2 in c2:
            d3 = dp_step(2, u2, v2, d2)
            for c in range(8):
                for uT in range(8):
                    for vT in range(8):
                        s = d3[c] + d3[c ^ uT] + d3[c ^ vT] + d3[c ^ uT ^ vT]
                        if s >= 256:
                            h3_hits.append(((u1, v1), (u2, v2), c, uT, vT))
    assert h3_hits == [((0, 0), (0, 0), 7, 0, 0)], f"Unexpected h=3 hits: {h3_hits}"

    # Check exact h=4 150-topology triangle classification:
    # Build all 51 canonical subgroups of GF(2)^4 (1 dim-0, 15 dim-1, 35 dim-2)
    subgroups4 = [(0, 0)] + [(i, 0) for i in range(1, 16)]
    for a in range(1, 16):
        for b in range(a + 1, 16):
            c = a ^ b
            if b < c:
                subgroups4.append((a, b))
    assert len(subgroups4) == 51

    def analyze_h4_topo(d4: list[int]) -> list[tuple[int, int, int, int]]:
        """Return all cosets participating in at least one (t1>=512, t2>=1024) triangle."""
        if max(d4) < 128:
            return []
        cosets = []
        for c in range(16):
            for u, v in subgroups4:
                tup = (c, c ^ u, c ^ v, c ^ u ^ v)
                if d4[tup[0]] + d4[tup[1]] + d4[tup[2]] + d4[tup[3]] >= 512:
                    cosets.append(tup)

        def t2_ok(A: tuple[int, int, int, int], B: tuple[int, int, int, int]) -> bool:
            return sum(d4[a ^ b] for a in A for b in B) >= 1024

        tri_cosets = []
        for A in cosets:
            nbrs = [B for B in cosets if t2_ok(A, B)]
            if any(t2_ok(B, C) for B in nbrs for C in nbrs):
                tri_cosets.append(A)
        return tri_cosets

    triangle_topos = []
    dim1_survivors = []
    dim2_survivors = []
    for u1, v1 in c1:
        d2 = dp_step(1, u1, v1, d1)
        for u2, v2 in c2:
            d3 = dp_step(2, u2, v2, d2)
            for u3, v3 in c3:
                d4 = dp_step(3, u3, v3, d3)
                if (u1, v1, u2, v2, u3, v3) == (0, 0, 0, 0, 0, 0):
                    assert d4 == [1 << (4 + bin(s).count("1")) for s in range(16)]
                tri = analyze_h4_topo(d4)
                if tri:
                    topo = ((u1, v1), (u2, v2), (u3, v3))
                    triangle_topos.append(topo)
                    if topo != ((0, 0), (0, 0), (0, 0)):
                        # Must have exactly ONE nonlinear helper index k in {1, 2, 3}
                        nz = [(k, pair) for k, pair in ((1, (u1, v1)), (2, (u2, v2)), (3, (u3, v3))) if pair != (0, 0)]
                        assert len(nz) == 1, f"Non-depth-1 survivor with !=1 nonlinear helper: {topo}"
                        k, (uk, vk) = nz[0]
                        if vk == 0:
                            dim1_survivors.append((k, uk))
                        else:
                            dim2_survivors.append((k, uk, vk))
                            # Verify allTriCosetsDepth1(d4, k) holds for EVERY triangle-participating coset
                            for a0, a1, a2, a3 in tri:
                                assert a0 == a1 == a2 == a3, f"Non-depth-1 terminal coset in dim-2 {topo}"
                                assert a0 == (15 ^ (1 << k)) or ((a0 >> k) & 1) == 1, f"Bit-{k} constraint failed in {topo}"
    assert len(triangle_topos) == 16, f"Expected 16 surviving topologies (134 killed), got {len(triangle_topos)}"
    assert len(dim1_survivors) == 11 and len(dim2_survivors) == 4
    assert sorted(dim2_survivors) == [(2, 1, 2), (3, 1, 2), (3, 1, 4), (3, 2, 4)]
    print("      PASS: Weyl-squaring (40 forms), h=3 uniqueness, & exact 150-topology h=4 classification (134 triangle-free + 11 dim-1 + 4 dim-2 pinned-terminals + 1 dim-0).")


# ---------------------------------------------------------------------------
# Check 2: All 3 Irreducible Quartics over GF(2), IsDivAlg4, and 9-AND Karatsuba
# ---------------------------------------------------------------------------

def poly_pow4(p: tuple[int, int, int, int], exp: int) -> list[int]:
    """Compute x^exp mod (x^4 + p0 + p1 x + p2 x^2 + p3 x^3) over GF(2)."""
    vec = [1, 0, 0, 0]
    for _ in range(exp):
        top = vec[3]
        vec = [
            top & p[0],
            vec[0] ^ (top & p[1]),
            vec[1] ^ (top & p[2]),
            vec[2] ^ (top & p[3]),
        ]
    return vec


def poly_mul4_eval(p: tuple[int, int, int, int], a: list[int], b: list[int]) -> list[int]:
    out = [0, 0, 0, 0]
    for i in range(4):
        for j in range(4):
            if a[i] and b[j]:
                pw = poly_pow4(p, i + j)
                for k in range(4):
                    out[k] ^= pw[k]
    return out


def poly_mul4_matrices(p: tuple[int, int, int, int]) -> list[list[list[int]]]:
    mats = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            pw = poly_pow4(p, i + j)
            for k in range(4):
                mats[k][i][j] = pw[k]
    return mats


def mat4_to_rows(M: list[list[int]]) -> list[int]:
    rows = []
    for i in range(4):
        r = 0
        for j in range(4):
            if M[i][j]:
                r |= 1 << j
        rows.append(r)
    return rows


def verify_divalg4_and_gf16() -> None:
    print("[2/7] Verifying all 16 quartics, 3 irreducible GF(16) fields, IsDivAlg4, & 9-AND circuits...")

    # Check irreducibility over GF(2) directly by testing roots & quadratic factors
    def is_irred4(p: tuple[int, int, int, int]) -> bool:
        p0, p1, p2, p3 = p
        # No root at 0 or 1
        if p0 == 0:
            return False
        if (1 ^ p3 ^ p2 ^ p1 ^ p0) == 0:
            return False
        # Not divisible by the unique irreducible quadratic x^2 + x + 1
        # (x^2 + x + 1)^2 = x^4 + x^2 + 1
        if p == (1, 0, 1, 0):
            return False
        return True

    irreds = [p for p in itertools.product((0, 1), repeat=4) if is_irred4(p)]
    expected_irreds = [(1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 1, 1)]
    assert sorted(irreds) == expected_irreds, f"Unexpected irreducibles: {irreds}"

    # Verify IsDivAlg4 for all 3 irreducibles (all 15 nonzero linear combinations of M_0..M_3 have rank 4)
    # and failure for all 13 reducible quartics!
    for p in itertools.product((0, 1), repeat=4):
        mats = poly_mul4_matrices(p)
        all_inv = True
        for cm in range(1, 16):
            comb = [[0] * 4 for _ in range(4)]
            for k in range(4):
                if (cm >> k) & 1:
                    for i in range(4):
                        for j in range(4):
                            comb[i][j] ^= mats[k][i][j]
            if gf2_rank(mat4_to_rows(comb), 4) < 4:
                all_inv = False
                break
        assert all_inv == is_irred4(p), f"IsDivAlg4 mismatch for p={p}"

    # Verify 9-AND depth-1 Karatsuba circuit computes polyMul4(p) on ALL 256 inputs for ALL 3 irreducibles
    # 9 separated bilinear Karatsuba gates from Track40DivAlg.lean (mc_gf16_poly_le_9):
    u_gates = [
        (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0),
        (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1),
        (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1),
    ]
    # Product polynomial coefficients c_0..c_6 expressed in the 9 gates:
    # g0=a0b0, g1=a1b1, g2=(a0+a1)(b0+b1), g3=a2b2, g4=a3b3, g5=(a2+a3)(b2+b3),
    # g6=(a0+a2)(b0+b2), g7=(a1+a3)(b1+b3), g8=(a0+a1+a2+a3)(b0+b1+b2+b3)
    def mul4_9and_coeffs(a: list[int], b: list[int]) -> list[int]:
        g = []
        for u in u_gates:
            la = sum(u[i] * a[i] for i in range(4)) & 1
            rb = sum(u[i] * b[i] for i in range(4)) & 1
            g.append(la & rb)
        c0 = g[0]
        c1 = g[0] ^ g[1] ^ g[2]
        c2 = g[0] ^ g[1] ^ g[3] ^ g[6]
        c3 = g[0] ^ g[1] ^ g[2] ^ g[3] ^ g[4] ^ g[5] ^ g[6] ^ g[7] ^ g[8]
        c4 = g[1] ^ g[3] ^ g[4] ^ g[7]
        c5 = g[3] ^ g[4] ^ g[5]
        c6 = g[4]
        return [c0, c1, c2, c3, c4, c5, c6]

    for p in expected_irreds:
        pows = [poly_pow4(p, d) for d in range(7)]
        for x in range(256):
            a = unpack_bits(x & 15, 4)
            b = unpack_bits(x >> 4, 4)
            c = mul4_9and_coeffs(a, b)
            reduced = [0, 0, 0, 0]
            for d in range(7):
                if c[d]:
                    for k in range(4):
                        reduced[k] ^= pows[d][k]
            assert reduced == poly_mul4_eval(p, a, b), f"9-AND mismatch for p={p}, x={x}"

    # Verify H8 ([8, 4, 4] extended Hamming code) weight distribution & Type I x Type I 3-plane kill
    h8_gen = [0xFF, 0xAA, 0xCC, 0xF0]
    h8_words = []
    for m in range(16):
        w = 0
        for k in range(4):
            if (m >> k) & 1:
                w ^= h8_gen[k]
        h8_words.append(w)
    wts = sorted(bin(w).count("1") for w in h8_words)
    assert wts == [0] + [4] * 14 + [8], f"Bad H8 weight spectrum: {wts}"

    # Verify |GL_4(GF(2))| = 20,160 and singular 4x4 count = 45,376, building a fast invertibility table
    inv4 = bytearray(65536)
    gl4 = 0
    for bits in range(65536):
        rows = [(bits >> (4 * i)) & 15 for i in range(4)]
        if gf2_rank(rows, 4) == 4:
            inv4[bits] = 1
            gl4 += 1
    assert gl4 == 20160
    assert 65536 - gl4 == 45376

    # Exhaustive verification of type1_diff_zero_3planes_kill (Track40DivAlg.lean):
    # All 2^14 = 16,384 parameter assignments satisfying p1_2 = p1_3 = 0 and the three plane-lemma
    # parity equations (b4^b5^b6^b7=1, c4^c5^c6^c7=1, a2^b3^b6^b7^c3^c6^c7=1) must fail to make
    # P0, P1, P2 simultaneously invertible (rank 4).
    def type1_block_packed(a: int, b: int, c: int, d: int, w: tuple[int, int, int], r: tuple[int, int, int]) -> int:
        r0 = a | ((b & r[0]) << 1) | ((b & r[1]) << 2) | ((b & r[2]) << 3)
        r1 = (c & w[0]) | ((d & w[0] & r[0]) << 1) | ((d & w[0] & r[1]) << 2) | ((d & w[0] & r[2]) << 3)
        r2 = (c & w[1]) | ((d & w[1] & r[0]) << 1) | ((d & w[1] & r[1]) << 2) | ((d & w[1] & r[2]) << 3)
        r3 = (c & w[2]) | ((d & w[2] & r[0]) << 1) | ((d & w[2] & r[1]) << 2) | ((d & w[2] & r[2]) << 3)
        return r0 | (r1 << 4) | (r2 << 8) | (r3 << 12)

    checked_3plane = 0
    surviving_3plane = 0
    for b3, b4, b5, b6, c3, c4, c5, c6 in itertools.product((0, 1), repeat=8):
        b7 = 1 ^ b4 ^ b5 ^ b6
        c7 = 1 ^ c4 ^ c5 ^ c6
        a2 = 1 ^ b3 ^ b6 ^ b7 ^ c3 ^ c6 ^ c7
        Y2 = type1_block_packed(a2, 1, 1, 0, (0, 1, 0), (1, 1, 0))
        Y3 = type1_block_packed((b3 & c3) ^ 1, b3, c3, 1, (1, 1, 0), (0, 1, 0))
        Y4 = type1_block_packed((b4 & c4) ^ 1, b4, c4, 1, (0, 0, 1), (1, 0, 1))
        Y5 = type1_block_packed((b5 & c5) ^ 1, b5, c5, 1, (1, 0, 1), (0, 0, 1))
        Y6 = type1_block_packed((b6 & c6) ^ 1, b6, c6, 1, (0, 1, 1), (1, 1, 1))
        Y7 = type1_block_packed((b7 & c7) ^ 1, b7, c7, 1, (1, 1, 1), (0, 1, 1))
        base0 = Y3 ^ Y5 ^ Y7
        base1 = Y3 ^ Y4 ^ Y6
        base2 = Y2 ^ Y5 ^ Y6
        for p0 in (0, 1):
            for p1_1 in (0, 1):
                for qmask in range(16):
                    checked_3plane += 1
                    Y1 = (qmask if p0 else 0) | ((qmask if p1_1 else 0) << 4)
                    if inv4[Y1 ^ base0] and inv4[Y1 ^ base1] and inv4[Y1 ^ base2]:
                        surviving_3plane += 1
    assert checked_3plane == 16384, f"Expected 16384 assignments, checked {checked_3plane}"
    assert surviving_3plane == 0, f"Unexpected 3-plane survivor count: {surviving_3plane}"
    print("      PASS: 3 irreducible quartics, IsDivAlg4, 9-AND circuits (all 256 inputs), H8, GL_4, & Type I x Type I 3-plane kill (0/16,384 survivors) verified.")


# ---------------------------------------------------------------------------
# Check 3: Sharp Non-Bilinear Bent Tightness Witness (nonbilin_bent4)
# ---------------------------------------------------------------------------

def verify_nonbilin_bent4() -> None:
    print("[3/7] Verifying nonbilin_bent4 (all 15 combos rank 8, 8-AND circuit, ZERO common 4D Lagrangians)...")
    U = [1, 4, 16, 64, 223, 173, 178, 147]
    V = [2, 8, 32, 128, 148, 21, 69, 234]
    H8 = [255, 170, 204, 240]

    def parity(x: int) -> int:
        return bin(x).count("1") & 1

    # Evaluate all 4 outputs on all 256 inputs
    outs = [[0] * 256 for _ in range(4)]
    for x in range(256):
        gates = [parity(U[t] & x) & parity(V[t] & x) for t in range(8)]
        for j in range(4):
            val = 0
            for t in range(8):
                if (H8[j] >> t) & 1:
                    val ^= gates[t]
            outs[j][x] = val

    # Verify polar matrices match nonbilinMatRows in Track40DivAlg.lean verbatim
    expected_rows = [
        [118, 169, 73, 22, 105, 211, 53, 34],
        [82, 121, 176, 130, 71, 134, 19, 44],
        [88, 60, 178, 147, 143, 198, 161, 124],
        [116, 168, 65, 18, 73, 195, 181, 98],
    ]
    pms = [polar_matrix_rows(outs[j], 8) for j in range(4)]
    assert pms == expected_rows, "Polar matrix mismatch against Track40DivAlg.nonbilinMatRows!"

    # Check ALL 15 nonzero linear combinations have full polar rank 8 (and |biasSum| = 16)
    for cm in range(1, 16):
        comb_rows = [0] * 8
        comb_vals = [0] * 256
        for j in range(4):
            if (cm >> j) & 1:
                for r in range(8):
                    comb_rows[r] ^= pms[j][r]
                for x in range(256):
                    comb_vals[x] ^= outs[j][x]
        assert gf2_rank(comb_rows, 8) == 8, f"Combo {cm} not rank 8!"
        assert abs(bias_sum(comb_vals)) == 16, f"Combo {cm} not bent!"

    # Exhaustive search for maximum dimension of a common totally-isotropic subspace across all 4 polar forms!
    # Build adjacency bitmask adj[v] = bitset of vectors w orthogonal to v under ALL 4 polar forms
    def is_common_orth(u: int, v: int) -> bool:
        for j in range(4):
            # u^T M_j v
            mv = 0
            for r in range(8):
                if parity(pms[j][r] & v):
                    mv |= 1 << r
            if parity(u & mv):
                return False
        return True

    orth_sets: list[set[int]] = [set() for _ in range(256)]
    for u in range(1, 256):
        for v in range(u, 256):
            if is_common_orth(u, v):
                orth_sets[u].add(v)
                orth_sets[v].add(u)

    # Search for any 4D common isotropic subspace by extending linearly independent basis vectors
    max_iso_dim = 0

    def dfs(basis: list[int], span: set[int], cands: list[int]) -> None:
        nonlocal max_iso_dim
        if len(basis) > max_iso_dim:
            max_iso_dim = len(basis)
        if len(basis) + (len(cands).bit_length()) <= max_iso_dim and len(cands) == 0:
            return
        for idx, v in enumerate(cands):
            if v in span:
                continue
            new_span = span | {s ^ v for s in span}
            new_cands = [w for w in cands[idx + 1:] if w not in new_span and w in orth_sets[v]]
            dfs(basis + [v], new_span, new_cands)

    dfs([], {0}, list(range(1, 256)))
    assert max_iso_dim < 4, f"Unexpected 4D common Lagrangian found (max_iso_dim={max_iso_dim})!"
    print(f"      PASS: nonbilin_bent4 verified (all 15 combos rank 8, 8-AND depth-1, max common isotropic dim = {max_iso_dim} < 4).")


# ---------------------------------------------------------------------------
# Check 4: Odd-n CRT Splitting, Exact 10-AND CycMul_5 & 4-AND CycMul_3
# ---------------------------------------------------------------------------

def cyc_mul(n: int, a: list[int], b: list[int]) -> list[int]:
    c = [0] * n
    for i in range(n):
        for j in range(n):
            c[(i + j) % n] ^= a[i] & b[j]
    return c


def cyc_quot_mul(m: int, a: list[int], b: list[int]) -> list[int]:
    n = m + 1
    c = [0] * m
    for i in range(m):
        for j in range(m):
            r = (i + j) % n
            if r == m:
                for k in range(m):
                    c[k] ^= a[i] & b[j]
            else:
                c[r] ^= a[i] & b[j]
    return c


def crt_mats(k: int):
    m = 2 * k
    n = m + 1
    # crtLiftMat: (2n) x (2m+2)
    M_lift = [[0] * (2 * m + 2) for _ in range(2 * n)]
    for r in range(2 * n):
        for c in range(2 * m + 2):
            if r < n:
                if r == m:
                    val = 1 if (c == 0 or (2 <= c < 2 + m)) else 0
                else:
                    val = 1 if (c == 0 or (2 <= c < 2 + m and c != 2 + r)) else 0
            else:
                r2 = r - n
                if r2 == m:
                    val = 1 if (c == 1 or (2 + m <= c < 2 + 2 * m)) else 0
                else:
                    val = 1 if (c == 1 or (2 + m <= c < 2 + 2 * m and c != 2 + m + r2)) else 0
            M_lift[r][c] = val

    # crtProjOutMat: n x n
    O_proj = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if r == 0:
                O_proj[r][c] = 1
            elif c == r - 1 or c == m:
                O_proj[r][c] = 1

    # crtProjInMat: (2m+2) x (2n)
    M_proj = [[0] * (2 * n) for _ in range(2 * m + 2)]
    for r in range(2 * m + 2):
        for c in range(2 * n):
            if r == 0:
                val = 1 if c < n else 0
            elif r == 1:
                val = 1 if n <= c else 0
            elif r < 2 + m:
                i = r - 2
                val = 1 if (c == i or c == m) else 0
            else:
                j = r - (2 + m)
                val = 1 if (c == n + j or c == n + m) else 0
            M_proj[r][c] = val

    # crtLiftOutMat: n x n
    O_lift = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            if r == m:
                O_lift[r][c] = 1
            else:
                O_lift[r][c] = 0 if c == r + 1 else 1
    return M_lift, O_proj, M_proj, O_lift


def verify_odd_crt_and_cycmul() -> None:
    print("[4/7] Verifying odd-n CRT ring isomorphisms (n=3,5,7), 4-AND CycMul_3 & 10-AND CycMul_5...")
    rng = random.Random(40_555)

    for k in (1, 2, 3):
        m = 2 * k
        n = m + 1
        M_lift, O_proj, M_proj, O_lift = crt_mats(k)
        # Check exact inverses over GF(2)
        eye_2n = [[1 if i == j else 0 for j in range(2 * n)] for i in range(2 * n)]
        eye_n = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        assert gf2_mat_mul(M_lift, M_proj) == eye_2n
        assert gf2_mat_mul(M_proj, M_lift) == eye_2n
        assert gf2_mat_mul(O_lift, O_proj) == eye_n
        assert gf2_mat_mul(O_proj, O_lift) == eye_n

        # Test CRT ring isomorphism on all inputs for n=3,5 and 500 random inputs for n=7
        if n <= 5:
            inputs = [unpack_bits(x, 2 * n) for x in range(1 << (2 * n))]
        else:
            inputs = [[rng.randint(0, 1) for _ in range(2 * n)] for _ in range(500)]
        for z in inputs:
            # Forward: O_proj * CycMul(M_lift * z) == AND(z0, z1) ++ CycQuotMul(z[2:])
            w = gf2_mat_vec(M_lift, z)
            cyc_out = cyc_mul(n, w[:n], w[n:])
            lhs = gf2_mat_vec(O_proj, cyc_out)
            rhs = [z[0] & z[1]] + cyc_quot_mul(m, z[2:2 + m], z[2 + m:])
            assert lhs == rhs, f"Forward CRT failed for k={k}"
            # Backward: O_lift * (AND ++ CycQuotMul)(M_proj * z) == CycMul(z)
            u = gf2_mat_vec(M_proj, z)
            ds = [u[0] & u[1]] + cyc_quot_mul(m, u[2:2 + m], u[2 + m:])
            assert gf2_mat_vec(O_lift, ds) == cyc_mul(n, z[:n], z[n:]), f"Backward CRT failed for k={k}"

    # Verify cycQuotMul 4 == polyMul4 (1,1,1,1) on all 256 inputs
    for x in range(256):
        a = unpack_bits(x & 15, 4)
        b = unpack_bits(x >> 4, 4)
        assert cyc_quot_mul(4, a, b) == poly_mul4_eval((1, 1, 1, 1), a, b)

    # Verify explicit 3-AND GF(4) circuit (all 16 inputs) and 4-AND CycMul_3 circuit (all 64 inputs)
    for x in range(16):
        a0, a1, b0, b1 = unpack_bits(x, 4)
        g0 = a0 & b0
        g1 = a1 & b1
        g2 = (a0 ^ a1) & (b0 ^ b1)
        assert [g0 ^ g1, g0 ^ g2] == cyc_quot_mul(2, [a0, a1], [b0, b1])

    _, _, M_proj1, O_lift1 = crt_mats(1)
    for x in range(64):
        z = unpack_bits(x, 6)
        u = gf2_mat_vec(M_proj1, z)
        # 4 depth-1 AND gates:
        g_and = u[0] & u[1]
        g0 = u[2] & u[4]
        g1 = u[3] & u[5]
        g2 = (u[2] ^ u[3]) & (u[4] ^ u[5])
        ds = [g_and, g0 ^ g1, g0 ^ g2]
        assert gf2_mat_vec(O_lift1, ds) == cyc_mul(3, z[:3], z[3:])

    # Verify explicit 10-AND depth-1 CycMul_5 circuit on ALL 1024 inputs!
    _, _, M_proj2, O_lift2 = crt_mats(2)
    u_gates = [
        (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0),
        (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1),
        (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1),
    ]
    pows = [poly_pow4((1, 1, 1, 1), d) for d in range(7)]
    for x in range(1024):
        z = unpack_bits(x, 10)
        u = gf2_mat_vec(M_proj2, z)
        # Gate 0: isolated GF(2) factor
        g_and = u[0] & u[1]
        # Gates 1..9: Karatsuba GF(16) factor
        va, vb = u[2:6], u[6:10]
        g = [(sum(ug[i] * va[i] for i in range(4)) & 1) & (sum(ug[i] * vb[i] for i in range(4)) & 1)
             for ug in u_gates]
        c = [
            g[0],
            g[0] ^ g[1] ^ g[2],
            g[0] ^ g[1] ^ g[3] ^ g[6],
            g[0] ^ g[1] ^ g[2] ^ g[3] ^ g[4] ^ g[5] ^ g[6] ^ g[7] ^ g[8],
            g[1] ^ g[3] ^ g[4] ^ g[7],
            g[3] ^ g[4] ^ g[5],
            g[4],
        ]
        q4 = [0, 0, 0, 0]
        for d in range(7):
            if c[d]:
                for r in range(4):
                    q4[r] ^= pows[d][r]
        ds = [g_and] + q4
        assert gf2_mat_vec(O_lift2, ds) == cyc_mul(5, z[:5], z[5:])

    print("      PASS: CRT (n=3,5,7), 3-AND GF(4), 4-AND CycMul_3 (all 64), & 10-AND CycMul_5 (all 1024) verified.")


# ---------------------------------------------------------------------------
# Check 5: General 2^k Cyclic-Truncated Ring Isomorphism (Pascal Matrix)
# ---------------------------------------------------------------------------

def trunc_mul(n: int, a: list[int], b: list[int]) -> list[int]:
    c = [0] * n
    for i in range(n):
        for j in range(n):
            if i + j < n:
                c[i + j] ^= a[i] & b[j]
    return c


def pascal_mat(k: int) -> list[list[int]]:
    N = 1 << k
    # Lucas' theorem / bitmask: C(j, i) mod 2 == 1 iff (i & j) == i
    return [[1 if (i & j) == i else 0 for j in range(N)] for i in range(N)]


def verify_pascal_pow2() -> None:
    print("[5/7] Verifying involutive Pascal matrix P_k^2 = I & CycMul_{2^k} ~= TruncMul_{2^k} (k=0..5)...")
    rng = random.Random(40_2048)

    for k in range(6):
        N = 1 << k
        P = pascal_mat(k)
        eye = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
        assert gf2_mat_mul(P, P) == eye, f"P_{k}^2 != I"

        if k <= 2:
            pairs = [
                (unpack_bits(x & ((1 << N) - 1), N), unpack_bits(x >> N, N))
                for x in range(1 << (2 * N))
            ]
        else:
            pairs = [
                ([rng.randint(0, 1) for _ in range(N)], [rng.randint(0, 1) for _ in range(N)])
                for _ in range(300)
            ]
        for a, b in pairs:
            pa = gf2_mat_vec(P, a)
            pb = gf2_mat_vec(P, b)
            # P * CycMul(P a, P b) == TruncMul(a, b)
            assert gf2_mat_vec(P, cyc_mul(N, pa, pb)) == trunc_mul(N, a, b)
            # P * TruncMul(P a, P b) == CycMul(a, b)
            assert gf2_mat_vec(P, trunc_mul(N, pa, pb)) == cyc_mul(N, a, b)

    print("      PASS: Pascal involution & CycMul_{2^k} ~= TruncMul_{2^k} verified for k=0..5 (N=1..32).")


# ---------------------------------------------------------------------------
# Check 6: Explicit 7-AND Circuits for det_3|_{tr=1} and det_3|_{tr=0}
# ---------------------------------------------------------------------------

def verify_det3_trace_circuits() -> None:
    print("[6/7] Verifying explicit 7-AND circuits for det_3|_{tr=1} and det_3|_{tr=0} on all 256 inputs...")

    for x in range(256):
        a, b, c, d, e, f, g, h = unpack_bits(x, 8)
        # Common 6 gates g0..g5:
        g0 = b & d
        g1 = c & (d ^ e ^ f)
        g2 = (b ^ c) & (d ^ f)
        g3 = (a ^ b ^ c) & f
        g4 = g & (g0 ^ g1 ^ g2)
        g5 = h & (g0 ^ g2 ^ g3)

        # tr = 1: i = a ^ e ^ 1, g6 = (a ^ e ^ 1) & (g0 ^ a)
        i1 = a ^ e ^ 1
        det_tr1 = (a & ((e & i1) ^ (f & h))) ^ (b & ((d & i1) ^ (f & g))) ^ (c & ((d & h) ^ (e & g)))
        g6_tr1 = (a ^ e ^ 1) & (g0 ^ a)
        assert (g4 ^ g5 ^ g6_tr1) == det_tr1, f"det3Tr1Circuit mismatch at x={x}"

        # tr = 0: i = a ^ e, g6 = (a ^ e) & g0
        i0 = a ^ e
        det_tr0 = (a & ((e & i0) ^ (f & h))) ^ (b & ((d & i0) ^ (f & g))) ^ (c & ((d & h) ^ (e & g)))
        g6_tr0 = (a ^ e) & g0
        assert (g4 ^ g5 ^ g6_tr0) == det_tr0, f"det3Tr0Circuit mismatch at x={x}"

    print("      PASS: Both 7-AND circuits match det_3|_{tr=1} and det_3|_{tr=0} on all 256 inputs.")


# ---------------------------------------------------------------------------
# Check 7: Static Audit of Track 40 Lean Files (Line Limits & Forbidden Strings)
# ---------------------------------------------------------------------------

def verify_lean_hygiene() -> None:
    print("[7/7] Running static hygiene audit on Track 40 Lean modules...")
    repo_rhofloor = Path(__file__).resolve().parents[3]
    lean_files = [
        repo_rhofloor / "RhoFloor" / "Frontier" / "Track40Core.lean",
        repo_rhofloor / "RhoFloor" / "Frontier" / "Track40DivAlg.lean",
        repo_rhofloor / "RhoFloor" / "Frontier" / "Track40.lean",
    ]
    forbidden = [
        "sor" + "ry",
        "adm" + "it",
        "axi" + "om",
        "native_" + "decide",
        "uns" + "afe",
        "implemented_" + "by",
        "ext" + "ern",
        "maxRec" + "Depth",
        "maxHeart" + "beats",
        "lint" + "er.",
        "file" + "://",
    ]
    for lf in lean_files:
        assert lf.exists(), f"Missing Lean file: {lf}"
        lines = lf.read_text(encoding="utf-8").splitlines()
        assert len(lines) < 6000, f"{lf.name} has {len(lines)} lines (>= 6000)!"
        text_low = "\n".join(lines).lower()
        for pat in forbidden:
            assert pat.lower() not in text_low, f"Forbidden token {pat!r} found in {lf.name}!"
        print(f"      OK: {lf.name}: {len(lines)} lines (< 6000), 0 forbidden tokens.")


def main() -> int:
    verify_core_dp_and_weyl()
    verify_divalg4_and_gf16()
    verify_nonbilin_bent4()
    verify_odd_crt_and_cycmul()
    verify_pascal_pow2()
    verify_det3_trace_circuits()
    verify_lean_hygiene()
    print("\nALL 7 TRACK 40 INDEPENDENT VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
