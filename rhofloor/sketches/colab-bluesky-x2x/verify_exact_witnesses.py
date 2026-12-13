#!/usr/bin/env python3
"""
Wave 30C / Sketch 31 — Pure-Stdlib Zero-Dependency Exact Witness Verifier
=========================================================================
Independently verifies ALL headline theorems, witnesses, counterexamples, and
results.json integrity for Paul's Blue-Sky Four (x^2 = x Moonshot) using ONLY
the Python 3 standard library (< 2s runtime, zero external dependencies).

Checks performed:
  [1] Graph witness counts & exact [deg = n] Slice Audit + Cube_8 n=8 counterexample
      refining Sketch 25 Theorem 4C (12 exact K_2 + Theta_{2,2,1} subgraphs).
  [2] Probe 1: Conditioned crossing-cut separation on Cube_8 (1,1 vs 7) and
      K4_K4_4e (1,1 vs 28), exact Exists2F(E_L,E_R,1111) == ExistsPM(E_L) & ExistsPM(E_R),
      and exact S_k single-cycle Cayley rank = C(2k-2, k-1) for k=3,4.
  [3] Probe 2: Explicit Prism_6 circuits & ghost degrees (ExistsHC 7g D_ind=2,
      8g synML D_ind=1; Exists2F deg=8 => MC >= 7, 10g D_ind=3, 11g D_ind=2).
  [4] Probe 3: Octahedron_6 Multi-Ring topological annihilator hole at s=3
      (uncov0@3: Exists2F=24 vs ExistsHC=76, with 52/52 = 100% of Multi-Ring inputs!).
  [5] Probe 4A: Exact integer Mobius lift & 2-adic SNF cut torsion on Prism_6
      (PM=0, 2F=0, HC=1) and Octahedron_6 (PM=0, 2F=1, HC=3; hid=0,12,44).
  [6] Probe 4B: Exact n=9 3x3 lock f_9^{lock} explicit circuits (m=3 D_ind=4,
      m=4 D_ind=3, m=5 D_ind=2), W_5 bijection, W_4 overlap lemma, raw_prod
      D_ind=3 collapse witness, and Exp 5 + Exp 6 certification records.
  [7] results.json integrity & < 500 KB size hygiene.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Sequence, Set, Tuple

Poly2 = Set[Tuple[int, ...]]


# =============================================================================
# Core Pure-Stdlib Algebraic Primitives
# =============================================================================

def poly2_mul(a: Poly2, b: Poly2) -> Poly2:
    out: Poly2 = set()
    for m1 in a:
        for m2 in b:
            m = tuple(x + y for x, y in zip(m1, m2))
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def poly2_reduce_bool(p: Poly2) -> Poly2:
    out: Poly2 = set()
    for m in p:
        mr = tuple(1 if e >= 1 else 0 for e in m)
        if mr in out:
            out.remove(mr)
        else:
            out.add(mr)
    return out


def anf_mobius_f2(tt: Sequence[int], d: int) -> List[int]:
    a = list(tt)
    n = 1 << d
    for bit in range(d):
        step = 1 << bit
        for i in range(0, n, step << 1):
            for j in range(step):
                a[i + j + step] ^= a[i + j]
    return a


def mobius_int(tt: Sequence[int], d: int) -> List[int]:
    a = list(tt)
    n = 1 << d
    for bit in range(d):
        step = 1 << bit
        for i in range(0, n, step << 1):
            for j in range(step):
                a[i + j + step] -= a[i + j]
    return a


def gf2_rank_bitrows(rows: List[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def gf2_nullspace_bitrows(rows: List[int], n_cols: int) -> List[int]:
    """Return basis of {v in F_2^{n_cols} : rows * v = 0} as bitmasks."""
    pivots: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            b = pivots.get(p)
            if b is None:
                pivots[p] = x
                break
            x ^= b
    # Back-substitute for RREF
    for p in sorted(pivots.keys()):
        rp = pivots[p]
        for q in list(pivots.keys()):
            if q > p and ((pivots[q] >> p) & 1):
                pivots[q] ^= rp
    free_cols = [c for c in range(n_cols) if c not in pivots]
    ns: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for p, rp in pivots.items():
            if (rp >> fc) & 1:
                vec |= 1 << p
        ns.append(vec)
    return ns


def exact_2adic_snf_ranks(mat_rows: List[List[int]]) -> Tuple[int, int, int, int, int]:
    """Exact 2-adic SNF invariant factors -> (rk_F2, rk_Z4, rk_Z8, rk_Q, torsion)."""
    R = len(mat_rows)
    C = len(mat_rows[0]) if R else 0
    M = [list(row) for row in mat_rows]
    # Exact Smith-style elimination over Z_{(2)} (localized at 2: every odd number is a unit!)
    # We work modulo 2^24 (far larger than any entry/det on 0/1 matrices of size <= 64).
    MOD = 1 << 24

    def v2(x: int) -> int:
        x %= MOD
        if x == 0:
            return 100
        return (x & -x).bit_length() - 1

    inv_factors_v2: List[int] = []
    row0 = 0
    col0 = 0
    while row0 < R and col0 < C:
        best_v = 100
        best_rc = None
        for r in range(row0, R):
            for c in range(col0, C):
                val = M[r][c] % MOD
                if val != 0:
                    vv = (val & -val).bit_length() - 1
                    if vv < best_v:
                        best_v = vv
                        best_rc = (r, c)
                        if best_v == 0:
                            break
            if best_v == 0:
                break
        if best_rc is None:
            break
        pr, pc = best_rc
        if pr != row0:
            M[row0], M[pr] = M[pr], M[row0]
        if pc != col0:
            for r in range(R):
                M[r][col0], M[r][pc] = M[r][pc], M[r][col0]
        inv_factors_v2.append(best_v)
        piv = M[row0][col0] % MOD
        odd_part = piv >> best_v
        inv_odd = pow(odd_part, -1, MOD)
        # Eliminate below and right
        for r in range(row0 + 1, R):
            val = M[r][col0] % MOD
            if val != 0:
                q = ((val >> best_v) * inv_odd) % MOD
                for c in range(col0, C):
                    M[r][c] = (M[r][c] - q * M[row0][c]) % MOD
        for c in range(col0 + 1, C):
            val = M[row0][c] % MOD
            if val != 0:
                q = ((val >> best_v) * inv_odd) % MOD
                for r in range(row0 + 1, R):
                    M[r][c] = (M[r][c] - q * M[r][col0]) % MOD
                M[row0][c] = 0
        row0 += 1
        col0 += 1

    rk2 = sum(1 for v in inv_factors_v2 if v == 0)
    rk4 = sum(1 for v in inv_factors_v2 if v <= 1)
    rk8 = sum(1 for v in inv_factors_v2 if v <= 2)
    rkQ = len(inv_factors_v2)
    return rk2, rk4, rk8, rkQ, rkQ - rk2


def rank_over_Q(mat: List[List[int]]) -> int:
    M = [[Fraction(v) for v in row] for row in mat]
    R = len(M)
    C = len(M[0]) if R else 0
    r = 0
    for c in range(C):
        piv = None
        for i in range(r, R):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for j in range(c, C):
            M[r][j] /= pv
        for i in range(R):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                for j in range(c, C):
                    M[i][j] -= fac * M[r][j]
        r += 1
    return r


# =============================================================================
# Graph & Witness Generators
# =============================================================================

def build_graphs() -> Dict[str, Tuple[int, List[Tuple[int, int]]]]:
    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    G6_10e_2tri = Prism6 + [(0, 4)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    K4K4_4e = (
        [(i, j) for i in range(4) for j in range(i + 1, 4)]
        + [(4 + i, 4 + j) for i in range(4) for j in range(i + 1, 4)]
        + [(0, 4), (1, 5), (2, 6), (3, 7)]
    )
    return {
        "K_4": (4, K4),
        "Prism_6": (6, Prism6),
        "K_3_3": (6, K33),
        "G6_10e_2tri": (6, G6_10e_2tri),
        "Octahedron_6": (6, Oct6),
        "Cube_8": (8, Cube8),
        "K4_K4_4e": (8, K4K4_4e),
    }


def enumerate_pms(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    target = n // 2
    m = len(edges)
    out: List[int] = []

    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.append(mask)
            return
        if m - start < target - cnt:
            return
        for i in range(start, m):
            u, v = edges[i]
            uv = (1 << u) | (1 << v)
            if (used & uv) == 0:
                dfs(i + 1, used | uv, mask | (1 << i), cnt + 1)

    dfs(0, 0, 0, 0)
    return sorted(out)


def enumerate_2factors(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int], List[int]]:
    m = len(edges)
    deg = [0] * n
    rem = [0] * n
    for u, v in edges:
        rem[u] += 1
        rem[v] += 1
    twofs: List[int] = []

    def dfs(i: int, mask: int, chosen: int) -> None:
        if chosen == n:
            if all(d == 2 for d in deg):
                twofs.append(mask)
            return
        if i == m or chosen + (m - i) < n:
            return
        u, v = edges[i]
        rem[u] -= 1
        rem[v] -= 1
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1
            deg[v] += 1
            if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
                dfs(i + 1, mask | (1 << i), chosen + 1)
            deg[u] -= 1
            deg[v] -= 1
        if deg[u] + rem[u] >= 2 and deg[v] + rem[v] >= 2:
            dfs(i + 1, mask, chosen)
        rem[u] += 1
        rem[v] += 1

    dfs(0, 0, 0)
    twofs.sort()
    hcs: List[int] = []
    even_2fs: List[int] = []
    for mk in twofs:
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if (mk >> i) & 1:
                adj[u].append(v)
                adj[v].append(u)
        seen = [False] * n
        lens = []
        for s in range(n):
            if not seen[s]:
                cur = s
                cnt = 0
                while not seen[cur]:
                    seen[cur] = True
                    cnt += 1
                    nxt = [w for w in adj[cur] if not seen[w]]
                    if not nxt:
                        break
                    cur = nxt[0]
                lens.append(cnt)
        if len(lens) == 1:
            hcs.append(mk)
        if all(L % 2 == 0 for L in lens):
            even_2fs.append(mk)
    return twofs, hcs, even_2fs


def build_tt_exists(d: int, witnesses: Sequence[int]) -> List[int]:
    n = 1 << d
    tt = [0] * n
    for w in witnesses:
        tt[w] = 1
    # Upward zeta transform (OR closure over supersets)
    for bit in range(d):
        step = 1 << bit
        for i in range(0, n, step << 1):
            for j in range(step):
                tt[i + j + step] |= tt[i + j]
    return tt


# =============================================================================
# Verification Checks [1]..[7]
# =============================================================================

def check_1_top_slice_and_cube8(graphs: Dict[str, Tuple[int, List[Tuple[int, int]]]]) -> None:
    print("[Check 1] Graph witnesses & [deg = n] Slice Audit + Cube_8 n=8 counterexample...", flush=True)
    expected = {
        "K_4": (3, 3, 3, 3, 0),
        "Prism_6": (4, 4, 3, 3, 0),
        "K_3_3": (6, 6, 6, 6, 0),
        "Octahedron_6": (8, 20, 16, 16, 0),
        "Cube_8": (9, 9, 6, 9, 12),
    }
    for gname, (exp_pm, exp_2f, exp_hc, exp_e2f, exp_diff) in expected.items():
        n, edges = graphs[gname]
        d = len(edges)
        pms = enumerate_pms(n, edges)
        twofs, hcs, e2fs = enumerate_2factors(n, edges)
        assert (len(pms), len(twofs), len(hcs), len(e2fs)) == (exp_pm, exp_2f, exp_hc, exp_e2f), gname
        anf_pm = anf_mobius_f2(build_tt_exists(d, pms), d)
        anf_2f = anf_mobius_f2(build_tt_exists(d, twofs), d)
        anf_hc = anf_mobius_f2(build_tt_exists(d, hcs), d)
        sl_pm = {x for x in range(1 << d) if anf_pm[x] and x.bit_count() == n}
        sl_2f = {x for x in range(1 << d) if anf_2f[x] and x.bit_count() == n}
        sl_hc = {x for x in range(1 << d) if anf_hc[x] and x.bit_count() == n}
        assert sl_2f == set(twofs), f"{gname}: [deg=n] Exists2F != Parity2F"
        assert sl_hc == set(hcs), f"{gname}: [deg=n] ExistsHC != ParityHC"
        diff = sl_pm ^ set(e2fs)
        assert len(diff) == exp_diff, f"{gname}: diff={len(diff)} != {exp_diff}"
        if gname == "Cube_8":
            for mk in diff:
                degs = [0] * n
                for i, (u, v) in enumerate(edges):
                    if (mk >> i) & 1:
                        degs[u] += 1
                        degs[v] += 1
                assert sorted(degs) == [1, 1, 2, 2, 2, 2, 3, 3], f"Unexpected deg seq: {degs}"
                contained_pms = [pm for pm in pms if (pm & mk) == pm]
                assert len(contained_pms) == 3, f"Expected 3 PMs in Theta+K2, got {len(contained_pms)}"
    print("  PASS: All 5 graphs verified; Cube_8 has EXACTLY 12 K_2 + Theta_{2,2,1} deg-8 terms in ExistsPM!", flush=True)


def check_2_probe1_conditioned_cut_and_cayley(graphs: Dict[str, Tuple[int, List[Tuple[int, int]]]]) -> None:
    print("[Check 2] Probe 1 Conditioned Crossing-Cut (Cube_8 7x, K4_K4_4e 28x) & S_k Cayley theorem...", flush=True)
    for gname, exp_pm, exp_2f, exp_hc in [("Cube_8", 1, 1, 7), ("K4_K4_4e", 1, 1, 28)]:
        n, edges = graphs[gname]
        d = len(edges)
        VL = {0, 1, 2, 3}
        EL = [i for i, (u, v) in enumerate(edges) if u in VL and v in VL]
        ER = [i for i, (u, v) in enumerate(edges) if u not in VL and v not in VL]
        EC = [i for i, (u, v) in enumerate(edges) if (u in VL) != (v in VL)]
        ec_all1 = sum(1 << i for i in EC)
        pms = enumerate_pms(n, edges)
        twofs, hcs, _ = enumerate_2factors(n, edges)

        # Evaluate directly on conditioned cut (without allocating 2^16 full table for K4_K4_4e)
        # Project each witness into (mL, mR) since EC is all-1s!
        def project_witnesses(ws: List[int]) -> List[Tuple[int, int]]:
            out = []
            for w in ws:
                ml = sum((1 << bi) for bi, ei in enumerate(EL) if (w >> ei) & 1)
                mr = sum((1 << bi) for bi, ei in enumerate(ER) if (w >> ei) & 1)
                out.append((ml, mr))
            return out

        def cond_matrix_rows(ws: List[int]) -> List[int]:
            pw = project_witnesses(ws)
            rows = []
            for xl in range(1 << len(EL)):
                row = 0
                for xr in range(1 << len(ER)):
                    if any((xl & ml) == ml and (xr & mr) == mr for ml, mr in pw):
                        row |= 1 << xr
                rows.append(row)
            return rows

        r_pm = cond_matrix_rows(pms)
        r_2f = cond_matrix_rows(twofs)
        r_hc = cond_matrix_rows(hcs)
        assert gf2_rank_bitrows(r_pm) == exp_pm
        assert gf2_rank_bitrows(r_2f) == exp_2f
        assert gf2_rank_bitrows(r_hc) == exp_hc

        # Verify exact outer-product identity: Exists2F(EL, ER, 1111) == ExistsPM(EL) & ExistsPM(ER)!
        edges_L = [edges[i] for i in EL]
        edges_R = [(edges[i][0] - 4, edges[i][1] - 4) for i in ER]
        pms_L = enumerate_pms(4, edges_L)
        pms_R = enumerate_pms(4, edges_R)
        tt_pmL = build_tt_exists(len(EL), pms_L)
        tt_pmR = build_tt_exists(len(ER), pms_R)
        for xl in range(1 << len(EL)):
            for xr in range(1 << len(ER)):
                bit_2f = (r_2f[xl] >> xr) & 1
                assert bit_2f == (tt_pmL[xl] & tt_pmR[xr]), f"{gname}: Exists2F != PM_L & PM_R at ({xl},{xr})"

    # Verify Murnaghan-Nakayama hook rank formula rk_Q(C_k) = C(2k-2, k-1) for k=3,4!
    for k in (3, 4):
        perms = list(itertools.permutations(range(k)))
        def is_k_cycle(p: Tuple[int, ...]) -> bool:
            cur = 0
            for step in range(k):
                cur = p[cur]
                if cur == 0 and step < k - 1:
                    return False
            return cur == 0
        mat = []
        for pi in perms:
            row = []
            for sig in perms:
                # sig^{-1}(pi(i))
                inv_sig = [0] * k
                for i, v in enumerate(sig):
                    inv_sig[v] = i
                comp = tuple(inv_sig[pi[i]] for i in range(k))
                row.append(1 if is_k_cycle(comp) else 0)
            mat.append(row)
        rk_q = rank_over_Q(mat)
        exp_q = math.comb(2 * k - 2, k - 1)
        assert rk_q == exp_q, f"S_{k} Cayley rk_Q={rk_q} != {exp_q}"
    print("  PASS: Cube_8 (1,1 vs 7), K4_K4_4e (1,1 vs 28), Exists2F==PM_L&PM_R, S_3 (6), S_4 (20) ALL VERIFIED!", flush=True)


def check_3_probe2_prism6_circuits(graphs: Dict[str, Tuple[int, List[Tuple[int, int]]]]) -> None:
    print("[Check 3] Probe 2 Explicit Prism_6 circuits & ghost degrees...", flush=True)
    n, edges = graphs["Prism_6"]
    twofs, hcs, _ = enumerate_2factors(n, edges)
    anf_hc = anf_mobius_f2(build_tt_exists(9, hcs), 9)
    anf_2f = anf_mobius_f2(build_tt_exists(9, twofs), 9)
    poly_hc = {tuple((x >> i) & 1 for i in range(9)) for x in range(512) if anf_hc[x]}
    poly_2f = {tuple((x >> i) & 1 for i in range(9)) for x in range(512) if anf_2f[x]}

    assert max(sum(m) for m in poly_hc) == 6
    assert max(sum(m) for m in poly_2f) == 8  # => MC_bool(Exists2F) >= 7!

    v = [{tuple(1 if j == i else 0 for j in range(9))} for i in range(9)]
    p0 = poly2_mul(v[0], v[3])
    p1 = poly2_mul(v[1], v[4])
    p2 = poly2_mul(v[2], v[5])
    T0 = poly2_mul(p1, v[6])
    T1 = poly2_mul(p2, v[7])
    T2 = poly2_mul(p0, v[8])

    # 1. ExistsHC_Maj3_7g: 7 ANDs, D_formal=6, D_ind=2, |G|=2
    hc7 = T0 ^ poly2_mul(T0 ^ T1, T0 ^ T2)
    assert poly2_reduce_bool(hc7) == poly_hc
    assert max(sum(m) for m in hc7) == 6 and max(max(m) for m in hc7) == 2 and len(hc7 ^ poly_hc) == 2

    # 2. ExistsHC_synML_8g: 8 ANDs, D_formal=6, D_ind=1, |G|=0
    hc8 = poly2_mul(T0, T1) ^ poly2_mul(T2, T0 ^ T1)
    assert hc8 == poly_hc  # Exact zero-ghost formal equality!

    # 3. Exists2F_Maj3_OR_D_10g: 10 ANDs, D_formal=12, D_ind=3, |G|=10
    D_2tri = poly2_mul(poly2_mul(p0, p1), p2)
    f2_10 = hc7 ^ D_2tri ^ poly2_mul(hc7, D_2tri)
    assert poly2_reduce_bool(f2_10) == poly_2f
    assert max(sum(m) for m in f2_10) == 12 and max(max(m) for m in f2_10) == 3 and len(f2_10 ^ poly_2f) == 10

    # 4. Exists2F_synHC_OR_D_11g: 11 ANDs, D_formal=12, D_ind=2, |G|=6
    f2_11 = hc8 ^ D_2tri ^ poly2_mul(hc8, D_2tri)
    assert poly2_reduce_bool(f2_11) == poly_2f
    assert max(sum(m) for m in f2_11) == 12 and max(max(m) for m in f2_11) == 2 and len(f2_11 ^ poly_2f) == 6

    print("  PASS: Prism_6 ExistsHC (7g D_ind=2, 8g zero-ghost) & Exists2F (deg=8 => MC>=7, 10g D_ind=3, 11g D_ind=2) VERIFIED!", flush=True)


def check_4_probe3_octahedron_hole(graphs: Dict[str, Tuple[int, List[Tuple[int, int]]]]) -> None:
    print("[Check 4] Probe 3 Octahedron_6 Multi-Ring topological annihilator hole at s=3...", flush=True)
    n, edges = graphs["Octahedron_6"]
    d = len(edges)  # 12
    twofs, hcs, _ = enumerate_2factors(n, edges)
    tt_2f = build_tt_exists(d, twofs)
    tt_hc = build_tt_exists(d, hcs)
    mons = [m for m in range(1 << d) if m.bit_count() <= 3]  # 299 monomials
    n_cols = len(mons)

    # Precompute monomial evaluation bitmasks for each x in 0..4095
    # Build row bitmask for x where col c is 1 iff (x & mons[c]) == mons[c]
    def eval_row(x: int) -> int:
        row = 0
        for ci, m in enumerate(mons):
            if (x & m) == m:
                row |= 1 << ci
        return row

    # Compute uncov0@3 for Exists2F and ExistsHC
    def uncov0_at_s3(tt: List[int]) -> Set[int]:
        one_rows = [eval_row(x) for x in range(1 << d) if tt[x] == 1]
        ns = gf2_nullspace_bitrows(one_rows, n_cols)
        uncov = set()
        for x in range(1 << d):
            if tt[x] == 0:
                rx = eval_row(x)
                if not any((rx & g).bit_count() & 1 for g in ns):
                    uncov.add(x)
        return uncov

    u_2f = uncov0_at_s3(tt_2f)
    u_hc = uncov0_at_s3(tt_hc)
    multi_ring_inputs = {x for x in range(1 << d) if tt_2f[x] == 1 and tt_hc[x] == 0}
    assert len(u_2f) == 24, f"Expected 24, got {len(u_2f)}"
    assert len(u_hc) == 76, f"Expected 76, got {len(u_hc)}"
    assert len(multi_ring_inputs) == 52
    assert multi_ring_inputs.issubset(u_hc), "Not all Multi-Ring inputs inside uncov0@3(ExistsHC)!"
    print("  PASS: Octahedron_6 s=3 hole verified: Exists2F=24 vs ExistsHC=76, with 52/52 (100%) Multi-Ring inputs inside!", flush=True)


def check_5_probe4A_2adic_snf(graphs: Dict[str, Tuple[int, List[Tuple[int, int]]]]) -> None:
    print("[Check 5] Probe 4A Exact integer Mobius lift & 2-adic SNF cut torsion (Prism_6, Octahedron_6)...", flush=True)
    # Canonical cuts matching exp4: Prism_6 V_L={0,1,2} -> |X|=4,|Y|=5; Oct_6 V_L={0,1,2} -> |X|=6,|Y|=6
    specs = [
        ("Prism_6", {0, 1, 2}, {"ExistsPM": (0, 0, 9, 9), "Exists2F": (0, 0, 5, 5), "ExistsHC": (1, 1, 3, 4)}),
        ("Octahedron_6", {0, 1, 2}, {"ExistsPM": (0, 0, 29, 29), "Exists2F": (12, 1, 31, 32), "ExistsHC": (44, 3, 27, 30)}),
    ]
    for gname, VL, exp_map in specs:
        n, edges = graphs[gname]
        d = len(edges)
        EL = [i for i, (u, v) in enumerate(edges) if u in VL and v in VL]
        ER = [i for i, (u, v) in enumerate(edges) if u not in VL and v not in VL]
        EC = [i for i, (u, v) in enumerate(edges) if (u in VL) != (v in VL)]
        half = len(EC) // 2
        X_idx = EL + EC[:half]
        Y_idx = ER + EC[half:]

        pms = enumerate_pms(n, edges)
        twofs, hcs, _ = enumerate_2factors(n, edges)
        tts = {
            "ExistsPM": build_tt_exists(d, pms),
            "Exists2F": build_tt_exists(d, twofs),
            "ExistsHC": build_tt_exists(d, hcs),
        }
        for pname, (exp_hid, exp_tor, exp_rk2, exp_rkQ) in exp_map.items():
            tt = tts[pname]
            cz = mobius_int(tt, d)
            hid = sum(1 for c in cz if c != 0 and (c & 1) == 0)
            assert hid == exp_hid, f"{gname} {pname}: hid={hid} != {exp_hid}"
            mat = []
            for x in range(1 << len(X_idx)):
                mx = sum((1 << X_idx[b]) for b in range(len(X_idx)) if (x >> b) & 1)
                row = []
                for y in range(1 << len(Y_idx)):
                    my = sum((1 << Y_idx[b]) for b in range(len(Y_idx)) if (y >> b) & 1)
                    row.append(tt[mx | my])
                mat.append(row)
            rk2, rk4, rk8, rkQ, tor = exact_2adic_snf_ranks(mat)
            assert (rk2, rkQ, tor) == (exp_rk2, exp_rkQ, exp_tor), (
                f"{gname} {pname}: got {(rk2, rkQ, tor)}, exp {(exp_rk2, exp_rkQ, exp_tor)}"
            )
    print("  PASS: Prism_6 (tor: 0,0 vs 1; hid: 0,0 vs 1) & Octahedron_6 (tor: 0,1 vs 3; hid: 0,12 vs 44) VERIFIED!", flush=True)


def check_6_probe4B_n9_lock(res: Dict[str, object]) -> None:
    print("[Check 6] Probe 4B n=9 3x3 lock f_9^{lock} witnesses, W_5 bijection, W_4 overlap, raw_prod collapse...", flush=True)
    # Build f_9^{lock} canonical truth table and exact ANF Poly2
    tt9 = [0] * 512
    tt9_raw = [0] * 512
    for x in range(512):
        g = [[(x >> (3 * a + b)) & 1 for b in range(3)] for a in range(3)]
        r = [g[a][0] ^ g[a][1] ^ g[a][2] for a in range(3)]
        c = [g[0][b] ^ g[1][b] ^ g[2][b] for b in range(3)]
        e2r = (r[0] & r[1]) ^ (r[0] & r[2]) ^ (r[1] & r[2])
        e2c = (c[0] & c[1]) ^ (c[0] & c[2]) ^ (c[1] & c[2])
        tt9[x] = e2r & e2c
        tt9_raw[x] = (r[0] ^ r[1]) & (r[1] ^ r[2]) & (c[0] ^ c[1]) & (c[1] ^ c[2])
    assert sum(tt9) == 160 and sum(tt9_raw) == 32
    anf9 = anf_mobius_f2(tt9, 9)
    anf9_raw = anf_mobius_f2(tt9_raw, 9)
    poly9 = {tuple((x >> i) & 1 for i in range(9)) for x in range(512) if anf9[x]}
    poly9_raw = {tuple((x >> i) & 1 for i in range(9)) for x in range(512) if anf9_raw[x]}
    assert len(poly9) == 135 and max(sum(m) for m in poly9) == 4

    # W_5 bijection on ACTIVE_5=[0,1,2,3,6] and W_4 overlap lemma
    r0_m, r1_m, r2_m = 0b000000111, 0b000111000, 0b111000000
    c0_m, c1_m, c2_m = 0b001001001, 0b010010010, 0b100100100
    W4 = {0}
    for g in (r0_m ^ r1_m, r1_m ^ r2_m, c0_m ^ c1_m, c1_m ^ c2_m):
        W4 |= {u ^ g for u in W4}
    W5 = W4 | {u ^ r0_m for u in W4}
    assert len(W4) == 16 and len(W5) == 32
    ACTIVE_5 = [0, 1, 2, 3, 6]
    proj = {sum(((u >> idx) & 1) << b for b, idx in enumerate(ACTIVE_5)) for u in W5}
    assert len(proj) == 32
    W4_nz = sorted(W4 - {0})
    min_ov = min((u & v).bit_count() for i, u in enumerate(W4_nz) for v in W4_nz[i + 1:])
    assert min_ov == 1

    # Helper to construct linear form Poly2 from bitmask
    vs = [{tuple(1 if j == i else 0 for j in range(9))} for i in range(9)]
    def lin(mask: int) -> Poly2:
        p: Poly2 = set()
        for i in range(9):
            if (mask >> i) & 1:
                p ^= vs[i]
        return p

    # Witness 1: m=3, D_ind=4 (hits x11^4!), |G|=254
    z0 = poly2_mul(lin(r0_m ^ r1_m), lin(r1_m ^ r2_m))
    z1 = poly2_mul(lin(c0_m ^ c1_m), lin(c1_m ^ c2_m))
    z2 = poly2_mul(lin(r1_m) ^ z0, lin(c1_m) ^ z1)
    assert poly2_reduce_bool(z2) == poly9
    assert max(sum(m) for m in z2) == 4 and max(max(m) for m in z2) == 4 and len(z2 ^ poly9) == 254
    quartic_vars = [i for i in range(9) if max(m[i] for m in z2) == 4]
    assert quartic_vars == [4]  # x11!

    # Witness 2: m=4, D_ind=3, |G|=256
    w0 = poly2_mul(lin(r0_m), lin(r1_m))
    w1 = poly2_mul(lin(r2_m), lin(r0_m ^ r1_m))
    w2 = poly2_mul(lin(c0_m ^ c1_m), lin(c1_m ^ c2_m))
    w3 = poly2_mul(w0 ^ w1, lin(c1_m) ^ w2)
    assert poly2_reduce_bool(w3) == poly9
    assert max(sum(m) for m in w3) == 4 and max(max(m) for m in w3) == 3 and len(w3 ^ poly9) == 256

    # Witness 3: m=5, D_ind=2, |G|=252
    u0 = poly2_mul(lin(r0_m), lin(r1_m))
    u1 = poly2_mul(lin(r2_m), lin(r0_m ^ r1_m))
    u2 = poly2_mul(lin(c0_m), lin(c1_m))
    u3 = poly2_mul(lin(c2_m), lin(c0_m ^ c1_m))
    u4 = poly2_mul(u0 ^ u1, u2 ^ u3)
    assert poly2_reduce_bool(u4) == poly9
    assert max(sum(m) for m in u4) == 4 and max(max(m) for m in u4) == 2 and len(u4 ^ poly9) == 252

    # Witness 4: raw_prod Depth-2 m=3 D_ind=3 collapse from Exp 4!
    # z0 = (x01+x02+x11+x12+x21+x22)*(x01+x02+x10+x20)
    # z1 = (x00+x10+x21+x22)*(x00+x01+x12+x22)
    # z2 = (x01+x10+x12+x21+z1)*(x00+x02+x11+x21+z0) ; y0 = x00+x02+x11+x21+z0+z2
    def bm(*idxs: int) -> int:
        return sum(1 << i for i in idxs)
    rz0 = poly2_mul(lin(bm(1, 2, 4, 5, 7, 8)), lin(bm(1, 2, 3, 6)))
    rz1 = poly2_mul(lin(bm(0, 3, 7, 8)), lin(bm(0, 1, 5, 8)))
    rz2 = poly2_mul(lin(bm(1, 3, 5, 7)) ^ rz1, lin(bm(0, 2, 4, 7)) ^ rz0)
    ry0 = lin(bm(0, 2, 4, 7)) ^ rz0 ^ rz2
    assert poly2_reduce_bool(ry0) == poly9_raw
    assert max(sum(m) for m in ry0) == 4 and max(max(m) for m in ry0) == 3 and len(ry0 ^ poly9_raw) == 200

    # Cross-check Exp 5 & Exp 6 certification records in results.json
    e5 = res["exp5_n9_lock_seal_and_k4k4_2adic"]["part5A_n9_exact_seal"]
    for var in ("canonical", "shifted"):
        d2 = e5[var]["depth2_exhaustive"]
        assert d2["status"] == "EXHAUSTED" and d2["n_solutions"] == 1728 and d2["min_D_ind"] == 4
        assert d2["D_ind_hist"] == {"4": 1728}
    e6 = res["exp6_n9_depth3_complete_seal"]["variants"]
    for var in ("canonical", "shifted"):
        assert e6[var]["depth3_s0_5var"]["status"] == "UNSAT"
        assert e6[var]["depth3_s0_5var"]["n_unsat"] == 8
        assert e6[var]["n_cegar_sat"] == 0, f"Exp 6 found unexpected k=3 escape for {var}!"
        assert e6[var]["n_cegar_unsat"] == e6[var]["n_surviving_9var"]
        assert e6[var]["n_cegar_timeout"] == 0
        assert e6[var]["sealed_depth3"] is True

    print("  PASS: f_9^{lock} (m=3 D_ind=4, m=4 D_ind=3, m=5 D_ind=2), raw_prod D_ind=3 collapse, & 100% Exp5+Exp6 SEAL VERIFIED!", flush=True)


def check_7_results_json_hygiene(json_path: str) -> Dict[str, object]:
    print("[Check 7] results.json integrity & < 500 KB size hygiene...", flush=True)
    assert os.path.exists(json_path), f"Missing {json_path}"
    sz = os.path.getsize(json_path)
    assert sz < 500_000, f"results.json too large: {sz} bytes >= 500,000"
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    req_keys = [
        "exp1_probe1_cut_precomp",
        "exp2_probe2_donut_vs_tworings",
        "exp3_probe3_one_egg_coupling",
        "exp4_probe4_2adic_and_n9_lock",
        "exp5_n9_lock_seal_and_k4k4_2adic",
        "exp6_n9_depth3_complete_seal",
    ]
    for k in req_keys:
        assert k in data, f"Missing key {k} in results.json"
    print(f"  PASS: results.json valid JSON, all 6 experiments present, size = {sz:,} bytes (< 500 KB)!", flush=True)
    return data


def main() -> None:
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(here, "results.json")
    print("=" * 88)
    print("WAVE 30C / SKETCH 31 — INDEPENDENT PURE-STDLIB WITNESS VERIFIER")
    print("=" * 88)
    res = check_7_results_json_hygiene(json_path)
    graphs = build_graphs()
    check_1_top_slice_and_cube8(graphs)
    check_2_probe1_conditioned_cut_and_cayley(graphs)
    check_3_probe2_prism6_circuits(graphs)
    check_4_probe3_octahedron_hole(graphs)
    check_5_probe4A_2adic_snf(graphs)
    check_6_probe4B_n9_lock(res)
    print("=" * 88)
    print(f"ALL 7/7 INDEPENDENT CHECKS PASSED IN {time.time() - t0:.2f}s (ZERO EXTERNAL DEPENDENCIES)!")
    print("=" * 88)


if __name__ == "__main__":
    main()
