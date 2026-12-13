#!/usr/bin/env python3
"""
Wave 29-SPA / Sketch 25 — Experiment 1 (Part A: The Perfect-Matching Loophole Test Under an X-Ray)
==================================================================================================
Side-by-side algebraic, spectral, communication-rank, and EXACT CaDiCaL195 SAT autopsy of:
    PM_OR(G), PM_XOR(G), HC_OR(G), HC_XOR(G)
on the EXACT SAME edge variables across:
  1. K_4            (4v, 6e)  — 3 PMs, 3 HCs
  2. K_{3,3} - e    (6v, 8e)  — bipartite, 4 PMs, 2 HCs
  3. G6_8e_blossom  (6v, 8e)  — non-bipartite with triangles (auto-selected canonical)
  4. Prism_6        (6v, 9e)  — K_3 [] K_2, non-bipartite with blossoms, 4 PMs, 3 HCs
  5. G6_9e_blossom  (6v, 9e)  — K_{3,3} - e + triangle chord (0,2): non-bipartite, PM_OR!=PM_XOR & HC_OR!=HC_XOR!
  6. K_{3,3}        (6v, 9e)  — bipartite, 6 PMs, 6 HCs
  7. W_6            (6v, 10e) — 6-vertex wheel, non-bipartite, 5 PMs, 5 HCs
  8. W_5 & K_5-2e   (5v, 8e)  — odd-vertex HC_OR vs HC_XOR control (no PM)

Includes:
  - 100% SOUND, SELF-ASSERTING out_deg_k CEGAR SAT solver (divided-difference functional with runtime
    soundness + blocking assertions on every cut!).
  - Exact MC_bool, MC_out^(3), MC_out^(2), MC_formal, MC_gate^(1) on K_4 (all 4 targets) and sharpest
    certified bounds + ghost polynomial dissection on all larger graphs!
  - Exact algebraic/spectral discriminant suite: ANF degree & spectrum, Walsh 2-adic valuation & L1/max,
    symplectic/derivative ranks, formal vs Boolean SPD, Algebraic Immunity & 1/2-slack annihilator/shift
    defects, and F_2 / R evaluation-matrix cut ranks!
  - Explicit Hall/Tutte/OR-tree vs coupled-cycle circuit witnesses & ghost polynomials G(x)!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-ghost-anatomy/exp1_partA_graph_algebra_and_sat.py
"""

from __future__ import annotations

import collections
import itertools
import math
import multiprocessing
import os
import pickle
import random
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


def ensure_deps() -> None:
    for mod, pkg in [("pysat", "python-sat"), ("numpy", "numpy")]:
        try:
            __import__(mod)
        except ImportError:
            print(f"[setup] Installing {pkg}...", flush=True)
            subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", pkg])


ensure_deps()
import numpy as np  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 1. Exact GF(2^r) & Sparse F_2[x] Arithmetic
# =============================================================================

GF2R_MOD = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}


class GF2Ext:
    def __init__(self, r: int):
        self.r = r
        self.size = 1 << r
        mod = GF2R_MOD[r]
        self.mul_tbl = [[0] * self.size for _ in range(self.size)]
        for a in range(self.size):
            for b in range(self.size):
                res, aa, bb = 0, a, b
                while bb:
                    if bb & 1:
                        res ^= aa
                    aa <<= 1
                    if aa & self.size:
                        aa ^= mod
                    bb >>= 1
                self.mul_tbl[a][b] = res
        self.inv_tbl = [0] * self.size
        for a in range(1, self.size):
            self.inv_tbl[a] = self.pow(a, self.size - 2)

    def pow(self, a: int, e: int) -> int:
        res, base = 1, a
        while e > 0:
            if e & 1:
                res = self.mul_tbl[res][base]
            base = self.mul_tbl[base][base]
            e >>= 1
        return res


GF2_FIELDS = {r: GF2Ext(r) for r in range(1, 7)}
Poly2 = Set[Tuple[int, ...]]


def poly2_mul(a: Poly2, b: Poly2) -> Poly2:
    if not a or not b:
        return set()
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


def poly2_eval_gf2r(p: Poly2, pt: Sequence[int], r: int) -> int:
    F = GF2_FIELDS[r]
    mul = F.mul_tbl
    acc = 0
    for m in p:
        term = 1
        for i, e in enumerate(m):
            if e:
                val = pt[i]
                if val == 0:
                    term = 0
                    break
                term = mul[term][val if e == 1 else F.pow(val, e)]
        acc ^= term
    return acc


def poly2_max_deg(p: Poly2) -> int:
    return max((sum(m) for m in p), default=0)


def poly2_max_ind_deg(p: Poly2) -> int:
    return max((max(m) for m in p), default=0)


def poly2_deg_hist(p: Poly2) -> Dict[int, int]:
    c = collections.Counter(sum(m) for m in p)
    return dict(sorted(c.items()))


def poly2_to_str(p: Poly2, var_names: Optional[Sequence[str]] = None, max_terms: int = 40) -> str:
    if not p:
        return "0"
    ordered = sorted(p, key=lambda t: (-sum(t), t))
    parts = []
    for m in ordered[:max_terms]:
        facs = []
        for i, e in enumerate(m):
            if e > 0:
                vn = var_names[i] if var_names else f"x{i}"
                facs.append(vn if e == 1 else f"{vn}^{e}")
        parts.append("*".join(facs) if facs else "1")
    s = " + ".join(parts)
    if len(ordered) > max_terms:
        s += f" + ... (+{len(ordered) - max_terms} more)"
    return s


def anf_from_tt_array(N: int, tt_arr: List[int]) -> Poly2:
    a = list(tt_arr)
    size = 1 << N
    for bit in range(N):
        step = 1 << bit
        for base in range(0, size, step << 1):
            for off in range(step):
                a[base + step + off] ^= a[base + off]
    return {tuple((mask >> i) & 1 for i in range(N)) for mask, v in enumerate(a) if v}


def tt_array_from_poly2(N: int, p: Poly2) -> List[int]:
    red = poly2_reduce_bool(p)
    size = 1 << N
    a = [0] * size
    for m in red:
        mask = 0
        for i, e in enumerate(m):
            if e:
                mask |= 1 << i
        a[mask] ^= 1
    for bit in range(N):
        step = 1 << bit
        for base in range(0, size, step << 1):
            for off in range(step):
                a[base + step + off] ^= a[base + off]
    return a


def tt_int_from_array(tt_arr: List[int]) -> int:
    val = 0
    for idx, b in enumerate(tt_arr):
        if b:
            val |= 1 << idx
    return val


def circuit_expand_formal(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int]
) -> Tuple[List[Poly2], List[Poly2]]:
    wires: List[Poly2] = [{tuple(1 if j == i else 0 for j in range(N))} for i in range(N)]
    gates: List[Poly2] = []
    for t in range(m):
        lp: Poly2 = set()
        rp: Poly2 = set()
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lp ^= wires[w]
            if (rm >> w) & 1:
                rp ^= wires[w]
        gp = poly2_mul(lp, rp)
        gates.append(gp)
        wires.append(gp)
    outs: List[Poly2] = []
    zero_m = (0,) * N
    for k, om in enumerate(O_masks):
        op: Poly2 = {zero_m} if c0[k] else set()
        for w in range(N + m):
            if (om >> w) & 1:
                op ^= wires[w]
        outs.append(op)
    return gates, outs


def format_circuit(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int],
    var_names: Optional[Sequence[str]] = None,
) -> str:
    def wstr(mask: int) -> str:
        terms = [var_names[i] if var_names else f"x{i}" for i in range(N) if (mask >> i) & 1]
        terms += [f"z{s}" for s in range(m) if (mask >> (N + s)) & 1]
        return " + ".join(terms) if terms else "0"

    lines = [f"z{t} = ({wstr(L_masks[t])}) * ({wstr(R_masks[t])})" for t in range(m)]
    for k, om in enumerate(O_masks):
        s = wstr(om)
        if c0[k]:
            s = ("1 + " + s) if s != "0" else "1"
        lines.append(f"y{k} = {s}")
    return " ; ".join(lines)


# =============================================================================
# 2. Graph Enumeration: Perfect Matchings & Undirected Hamiltonian Cycles
# =============================================================================

def enumerate_perfect_matchings(n_verts: int, edges: List[Tuple[int, int]]) -> List[Tuple[int, ...]]:
    if n_verts % 2 != 0:
        return []
    adj = collections.defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    results: List[Tuple[int, ...]] = []

    def dfs(used_mask: int, chosen: List[int]) -> None:
        if used_mask == (1 << n_verts) - 1:
            results.append(tuple(sorted(chosen)))
            return
        # Pick smallest unused vertex
        u = 0
        while (used_mask >> u) & 1:
            u += 1
        for v, eidx in adj[u]:
            if not ((used_mask >> v) & 1):
                chosen.append(eidx)
                dfs(used_mask | (1 << u) | (1 << v), chosen)
                chosen.pop()

    dfs(0, [])
    return sorted(set(results))


def enumerate_hamiltonian_cycles(n_verts: int, edges: List[Tuple[int, int]]) -> List[Tuple[int, ...]]:
    if n_verts < 3:
        return []
    adj = collections.defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    cycles: Set[Tuple[int, ...]] = set()

    def dfs(cur: int, visited: int, chosen: List[int]) -> None:
        if visited == (1 << n_verts) - 1:
            for nxt, eidx in adj[cur]:
                if nxt == 0:
                    cycles.add(tuple(sorted(chosen + [eidx])))
            return
        for nxt, eidx in adj[cur]:
            if not ((visited >> nxt) & 1):
                chosen.append(eidx)
                dfs(nxt, visited | (1 << nxt), chosen)
                chosen.pop()

    dfs(0, 1, [])
    return sorted(cycles)


def build_witness_functions(E: int, witnesses: List[Tuple[int, ...]]) -> Tuple[List[int], List[int], Poly2, Poly2]:
    """Return (tt_or, tt_xor, poly_or, poly_xor) for a family of edge-subset witnesses."""
    w_masks = []
    for w in witnesses:
        m = 0
        for e in w:
            m |= 1 << e
        w_masks.append(m)
    size = 1 << E
    tt_or = [0] * size
    tt_xor = [0] * size
    for x in range(size):
        cnt = 0
        for wm in w_masks:
            if (x & wm) == wm:
                cnt += 1
        tt_or[x] = 1 if cnt > 0 else 0
        tt_xor[x] = cnt & 1
    return tt_or, tt_xor, anf_from_tt_array(E, tt_or), anf_from_tt_array(E, tt_xor)


def has_odd_cycle(n_verts: int, edges: List[Tuple[int, int]]) -> bool:
    adj = collections.defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = {}
    for start in range(n_verts):
        if start in color:
            continue
        color[start] = 0
        q = collections.deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    q.append(v)
                elif color[v] == color[u]:
                    return True
    return False


# =============================================================================
# 3. Linear Algebra over F_2 + Rich Algebraic / Spectral Invariants
# =============================================================================

def gf2_rank_bitrows(rows: List[int]) -> int:
    basis: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)


def gf2_rank_sparse(vecs: List[Set[Tuple[int, ...]]]) -> int:
    mon_to_id: Dict[Tuple[int, ...], int] = {}
    rows: List[int] = []
    for v in vecs:
        r = 0
        for m in v:
            idx = mon_to_id.get(m)
            if idx is None:
                idx = len(mon_to_id)
                mon_to_id[m] = idx
            r ^= 1 << idx
        if r:
            rows.append(r)
    return gf2_rank_bitrows(rows)


def walsh_hadamard_stats(N: int, tt_arr: List[int]) -> Dict[str, object]:
    w = [1 if b == 0 else -1 for b in tt_arr]
    size = 1 << N
    h = 1
    while h < size:
        for i in range(0, size, h << 1):
            for j in range(i, i + h):
                u, v = w[j], w[j + h]
                w[j] = u + v
                w[j + h] = u - v
        h <<= 1
    nz = [abs(v) for v in w if v != 0]
    if not nz:
        v2 = N + 1
    else:
        v2 = min((x & -x).bit_length() - 1 for x in nz)
    max_abs = max(nz) if nz else 0
    max_nonconst = max((abs(v) for v in w[1:]), default=0)
    l1_norm = sum(abs(v) for v in w) / float(size)
    return {
        "W0": w[0],
        "v2": v2,
        "supp": len(nz),
        "max_abs": max_abs,
        "max_ac": max_nonconst,
        "L1": round(l1_norm, 3),
    }


def symplectic_rank_of_quad(N: int, p: Poly2) -> int:
    rows = [0] * N
    for m in p:
        if sum(m) == 2:
            idxs = [i for i, e in enumerate(m) if e == 1]
            if len(idxs) == 2:
                i, j = idxs
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
    return gf2_rank_bitrows(rows)


def poly2_deriv(p: Poly2, i: int) -> Poly2:
    out: Poly2 = set()
    for m in p:
        if m[i] >= 1:
            if m[i] & 1:
                nm = list(m)
                nm[i] -= 1
                t = tuple(nm)
                if t in out:
                    out.remove(t)
                else:
                    out.add(t)
    return out


def spd_rank(N: int, p: Poly2, k: int, l: int, bool_mod: bool) -> int:
    # Partial derivatives of exact order k
    derivs: List[Poly2] = []
    for comb in itertools.combinations(range(N), k):
        cur = p
        for i in comb:
            cur = poly2_deriv(cur, i)
            if not cur:
                break
        if cur:
            derivs.append(cur)
    # Shift monomials of degree <= l (multilinear if bool_mod else all)
    shifts: List[Tuple[int, ...]] = []
    if bool_mod:
        for d in range(l + 1):
            for comb in itertools.combinations(range(N), d):
                m = [0] * N
                for i in comb:
                    m[i] = 1
                shifts.append(tuple(m))
    else:
        for d in range(l + 1):
            for comb in itertools.combinations_with_replacement(range(N), d):
                m = [0] * N
                for i in comb:
                    m[i] += 1
                shifts.append(tuple(m))
    vecs: List[Poly2] = []
    for sh in shifts:
        shp = {sh}
        for dr in derivs:
            prod = poly2_mul(shp, dr)
            if bool_mod:
                prod = poly2_reduce_bool(prod)
            if prod:
                vecs.append(prod)
    return gf2_rank_sparse(vecs)


def annihilator_and_slack_stats(N: int, tt_arr: List[int]) -> Dict[str, object]:
    """
    Compute:
      - Algebraic immunity AI(f) up to degree 3
      - 1-slack & 2-slack annihilator dimensions for f AND (1+f):
          ker_f(s) = dim { g : deg(g) <= s, g * f == 0 mod x^2-x }
          ker_1f(s) = dim { g : deg(g) <= s, g * (1+f) == 0 mod x^2-x }
          shift_rk(s) = rank { m * f mod x^2-x : deg(m) <= s } = C(N, <=s) - ker_f(s)
      - 1-slack / 2-slack multiplicative closure defect:
          For s=1,2: dim(M_s(f)) and normalized closure ratio, plus min annihilator degree!
    """
    size = 1 << N
    # Precompute bitmask truth-tables of monomials of degree <= 3
    f_bits = tt_int_from_array(tt_arr)
    all_ones = (1 << size) - 1
    nf_bits = f_bits ^ all_ones

    var_bits = []
    for i in range(N):
        b = 0
        for x in range(size):
            if (x >> i) & 1:
                b |= 1 << x
        var_bits.append(b)

    def mon_rows_up_to(d: int) -> List[int]:
        rows = [all_ones]
        for deg in range(1, d + 1):
            for comb in itertools.combinations(range(N), deg):
                r = all_ones
                for i in comb:
                    r &= var_bits[i]
                rows.append(r)
        return rows

    res: Dict[str, object] = {}
    ai = None
    for s in (1, 2, 3):
        mrows = mon_rows_up_to(s)
        dim_space = len(mrows)
        rk_f = gf2_rank_bitrows([r & f_bits for r in mrows])
        rk_nf = gf2_rank_bitrows([r & nf_bits for r in mrows])
        ker_f = dim_space - rk_f
        ker_nf = dim_space - rk_nf
        res[f"s{s}_dim"] = dim_space
        res[f"s{s}_rk_f"] = rk_f
        res[f"s{s}_ker_f"] = ker_f
        res[f"s{s}_ker_1f"] = ker_nf
        if ai is None and (ker_f > 0 or ker_nf > 0):
            ai = s
    res["AI"] = ai if ai is not None else ">=4"
    return res


def eval_matrix_cut_ranks(N: int, tt_arr: List[int], n_samples: int = 30) -> Dict[str, object]:
    """
    Compute F_2 rank and R (real) rank of the communication/evaluation matrix M_{A, B}
    across balanced edge bipartitions |A| = floor(N/2), |B| = ceil(N/2).
    """
    a_sz = N // 2
    all_cuts = list(itertools.combinations(range(N), a_sz))
    rng = random.Random(29)
    if len(all_cuts) > n_samples:
        cuts = rng.sample(all_cuts, n_samples)
    else:
        cuts = all_cuts

    f2_ranks = []
    r_ranks = []
    for A in cuts:
        A_set = set(A)
        B = [i for i in range(N) if i not in A_set]
        nA = 1 << len(A)
        nB = 1 << len(B)
        mat = np.zeros((nA, nB), dtype=np.int64)
        rows_bits = [0] * nA
        # Map A/B bit masks to full x
        A_x = [0] * nA
        for ia in range(nA):
            x = 0
            for pos, e in enumerate(A):
                if (ia >> pos) & 1:
                    x |= 1 << e
            A_x[ia] = x
        B_x = [0] * nB
        for ib in range(nB):
            x = 0
            for pos, e in enumerate(B):
                if (ib >> pos) & 1:
                    x |= 1 << e
            B_x[ib] = x
        for ia in range(nA):
            ax = A_x[ia]
            rbit = 0
            for ib in range(nB):
                v = tt_arr[ax | B_x[ib]]
                if v:
                    mat[ia, ib] = 1
                    rbit |= 1 << ib
            rows_bits[ia] = rbit
        f2_ranks.append(gf2_rank_bitrows(rows_bits))
        r_ranks.append(int(np.linalg.matrix_rank(mat.astype(np.float64))))
    return {
        "f2_min": min(f2_ranks), "f2_mean": round(sum(f2_ranks) / len(f2_ranks), 2), "f2_max": max(f2_ranks),
        "R_min": min(r_ranks), "R_mean": round(sum(r_ranks) / len(r_ranks), 2), "R_max": max(r_ranks),
        "n_cuts": len(cuts),
    }


def derivative_ranks(N: int, tt_arr: List[int], p: Poly2) -> Dict[str, object]:
    size = 1 << N
    # 1st-order directional derivatives f(x) ^ f(x ^ a) for all nonzero a
    elem_rows = []
    for i in range(N):
        r = 0
        bit = 1 << i
        for x in range(size):
            if tt_arr[x] ^ tt_arr[x ^ bit]:
                r |= 1 << x
        elem_rows.append(r)
    rk_elem1 = gf2_rank_bitrows(elem_rows)

    all_dir_rows = []
    for a in range(1, size):
        r = 0
        for x in range(size):
            if tt_arr[x] ^ tt_arr[x ^ a]:
                r |= 1 << x
        all_dir_rows.append(r)
    rk_all1 = gf2_rank_bitrows(all_dir_rows)

    # 2nd-order elementary derivatives d_i d_j f
    elem2_rows = []
    for i, j in itertools.combinations(range(N), 2):
        r = 0
        bi, bj = 1 << i, 1 << j
        for x in range(size):
            if tt_arr[x] ^ tt_arr[x ^ bi] ^ tt_arr[x ^ bj] ^ tt_arr[x ^ bi ^ bj]:
                r |= 1 << x
        elem2_rows.append(r)
    rk_elem2 = gf2_rank_bitrows(elem2_rows)

    # Symplectic rank of quadratic part of f AND max over 1st/2nd derivatives
    symp_f = symplectic_rank_of_quad(N, p)
    return {
        "rk_d1_elem": rk_elem1,
        "rk_d1_all": rk_all1,
        "rk_d2_elem": rk_elem2,
        "symp_quad": symp_f,
    }


# =============================================================================
# 4. 100% SOUND, SELF-ASSERTING CaDiCaL195 CEGAR SAT Solver
#    Modes: 'bool', 'formal', 'syntactic_ml', 'out_deg_k'
# =============================================================================

def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]) -> None:
    cur = list(lits)
    while len(cur) > 3:
        a, b, c = cur[0], cur[1], cur[2]
        t = next_var[0]
        next_var[0] += 1
        clauses.append([-t, a, b, c]); clauses.append([-t, a, -b, -c])
        clauses.append([-t, -a, b, -c]); clauses.append([-t, -a, -b, c])
        clauses.append([t, -a, -b, -c]); clauses.append([t, -a, b, c])
        clauses.append([t, a, -b, c]); clauses.append([t, a, b, -c])
        cur = [t] + cur[3:]
    n = len(cur)
    if n == 0:
        if rhs:
            clauses.append([])
    elif n == 1:
        clauses.append([cur[0] if rhs else -cur[0]])
    elif n == 2:
        a, b = cur
        if rhs == 0:
            clauses.append([-a, b]); clauses.append([a, -b])
        else:
            clauses.append([a, b]); clauses.append([-a, -b])
    else:
        a, b, c = cur
        if rhs == 0:
            clauses.append([-a, -b, -c]); clauses.append([-a, b, c])
            clauses.append([a, -b, c]); clauses.append([a, b, -c])
        else:
            clauses.append([a, b, c]); clauses.append([a, -b, -c])
            clauses.append([-a, b, -c]); clauses.append([-a, -b, c])


def add_lex_order_bits(clauses: List[List[int]], va: List[int], vb: List[int], strict: bool, next_var: List[int]) -> None:
    W = len(va)
    eq_prev = None
    for w in range(W):
        a, b = va[w], vb[w]
        if eq_prev is None:
            clauses.append([-a, b])
            if w < W - 1 or strict:
                eq_cur = next_var[0]; next_var[0] += 1
                clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, -a, -b]); clauses.append([eq_cur, a, b])
                eq_prev = eq_cur
        else:
            clauses.append([-eq_prev, -a, b])
            if w < W - 1:
                eq_cur = next_var[0]; next_var[0] += 1
                clauses.append([-eq_cur, eq_prev])
                clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
                clauses.append([eq_cur, -eq_prev, -a, -b]); clauses.append([eq_cur, -eq_prev, a, b])
                eq_prev = eq_cur
            elif strict:
                clauses.append([-eq_prev, -a]); clauses.append([-eq_prev, b])


def add_cond_lex_le(clauses: List[List[int]], cond_lit: int, va: List[int], vb: List[int], next_var: List[int]) -> None:
    W = len(va)
    eq_prev = cond_lit
    for w in range(W):
        a, b = va[w], vb[w]
        clauses.append([-eq_prev, -a, b])
        if w < W - 1:
            eq_cur = next_var[0]; next_var[0] += 1
            clauses.append([-eq_cur, eq_prev])
            clauses.append([-eq_cur, -a, b]); clauses.append([-eq_cur, a, -b])
            clauses.append([eq_cur, -eq_prev, -a, -b]); clauses.append([eq_cur, -eq_prev, a, b])
            eq_prev = eq_cur


def lagrange_weights_gf2r(F: GF2Ext, pts: Sequence[int]) -> List[int]:
    ws = []
    for a in pts:
        denom = 1
        for b in pts:
            if b != a:
                denom = F.mul_tbl[denom][a ^ b]
        ws.append(F.inv_tbl[denom])
    return ws


def _cadical_worker(
    N: int,
    target_polys: Sequence[Poly2],
    m: int,
    mode: str,
    k_deg: Optional[int],
    seed: int,
    out_path: str,
) -> None:
    t0 = time.time()
    M = len(target_polys)
    zero_m = (0,) * N
    c0 = [1 if zero_m in p else 0 for p in target_polys]
    targs_no_c0 = [p - {zero_m} for p in target_polys]

    if m == 0:
        ok = True
        O_sol = []
        for k in range(M):
            if any(sum(mon) > 1 for mon in targs_no_c0[k]):
                ok = False
                break
            om = 0
            for mon in targs_no_c0[k]:
                for i, e in enumerate(mon):
                    if e == 1:
                        om |= 1 << i
            O_sol.append(om)
        with open(out_path, "wb") as f:
            if ok:
                _, outs_f = circuit_expand_formal(N, 0, [], [], O_sol, c0)
                pickle.dump(("SAT", {"L": [], "R": [], "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": [set() for _ in range(M)]}, time.time() - t0, 0), f)
            else:
                pickle.dump(("UNSAT", None, time.time() - t0, 0), f)
        return

    next_v = [1]

    def new_var() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    R_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    O_v = [[new_var() for _ in range(N + m)] for _ in range(M)]
    base_clauses: List[List[int]] = []

    strict_lr = mode in ("bool", "syntactic_ml")
    for t in range(m):
        base_clauses.append(L_v[t])
        base_clauses.append(R_v[t])
        add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    base_clauses.append([O_v[k][N + m - 1] for k in range(M)])
    for s in range(m - 1):
        uses_s = [O_v[k][N + s] for k in range(M)]
        for t in range(s + 1, m):
            uses_s.append(L_v[t][N + s])
            uses_s.append(R_v[t][N + s])
        base_clauses.append(uses_s)
    for t in range(m - 1):
        indep = new_var()
        lt1, rt1 = L_v[t + 1][N + t], R_v[t + 1][N + t]
        base_clauses.append([-indep, -lt1])
        base_clauses.append([-indep, -rt1])
        base_clauses.append([indep, lt1, rt1])
        add_cond_lex_le(base_clauses, indep, L_v[t] + R_v[t], L_v[t + 1][:N + t] + R_v[t + 1][:N + t], next_v)

    if mode == "syntactic_ml":
        uses_gate: List[List[int]] = []
        for t in range(m):
            uL = [new_var() for _ in range(N)]
            uR = [new_var() for _ in range(N)]
            uZ = [new_var() for _ in range(N)]
            for i in range(N):
                base_clauses.append([-L_v[t][i], uL[i]])
                base_clauses.append([-R_v[t][i], uR[i]])
                for s in range(t):
                    base_clauses.append([-L_v[t][N + s], -uses_gate[s][i], uL[i]])
                    base_clauses.append([-R_v[t][N + s], -uses_gate[s][i], uR[i]])
                base_clauses.append([-uL[i], -uR[i]])
                base_clauses.append([-uL[i], uZ[i]])
                base_clauses.append([-uR[i], uZ[i]])
            uses_gate.append(uZ)

    def eval_clauses(pt: Sequence[int], r: int, enforce: bool = True) -> Tuple[List[List[int]], List[List[int]]]:
        cls: List[List[int]] = []
        F = GF2_FIELDS[r]
        mul_tbl = F.mul_tbl
        z_bits: List[List[int]] = []
        for t in range(m):
            lv_b = [new_var() for _ in range(r)]
            rv_b = [new_var() for _ in range(r)]
            for b in range(r):
                l_lits = [lv_b[b]]; r_lits = [rv_b[b]]
                for i in range(N):
                    if (pt[i] >> b) & 1:
                        l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
                for s in range(t):
                    pl = new_var()
                    a, zb = L_v[t][N + s], z_bits[s][b]
                    cls.append([-pl, a]); cls.append([-pl, zb]); cls.append([-a, -zb, pl])
                    l_lits.append(pl)
                    pr = new_var()
                    a2 = R_v[t][N + s]
                    cls.append([-pr, a2]); cls.append([-pr, zb]); cls.append([-a2, -zb, pr])
                    r_lits.append(pr)
                add_xor_clauses(cls, l_lits, 0, next_v)
                add_xor_clauses(cls, r_lits, 0, next_v)
            if r == 1:
                zt = new_var()
                cls.append([-zt, lv_b[0]]); cls.append([-zt, rv_b[0]]); cls.append([-lv_b[0], -rv_b[0], zt])
                z_bits.append([zt])
            else:
                out_acc: List[List[int]] = [[] for _ in range(r)]
                for a in range(r):
                    for b in range(r):
                        pab = new_var()
                        cls.append([-pab, lv_b[a]]); cls.append([-pab, rv_b[b]]); cls.append([-lv_b[a], -rv_b[b], pab])
                        rm = mul_tbl[1 << a][1 << b]
                        for c in range(r):
                            if (rm >> c) & 1:
                                out_acc[c].append(pab)
                zb_cur = []
                for c in range(r):
                    zc = new_var()
                    add_xor_clauses(cls, [zc] + out_acc[c], 0, next_v)
                    zb_cur.append(zc)
                z_bits.append(zb_cur)
        out_bits: List[List[int]] = []
        for k in range(M):
            rhs_val = poly2_eval_gf2r(targs_no_c0[k], pt, r) if enforce else 0
            ob = []
            for b in range(r):
                o_lits = [O_v[k][i] for i in range(N) if (pt[i] >> b) & 1]
                for t in range(m):
                    po = new_var()
                    a, zb = O_v[k][N + t], z_bits[t][b]
                    cls.append([-po, a]); cls.append([-po, zb]); cls.append([-a, -zb, po])
                    o_lits.append(po)
                if enforce:
                    add_xor_clauses(cls, o_lits, (rhs_val >> b) & 1, next_v)
                else:
                    ov = new_var()
                    add_xor_clauses(cls, [ov] + o_lits, 0, next_v)
                    ob.append(ov)
            out_bits.append(ob)
        return cls, out_bits

    targ_tts = [tt_int_from_array(tt_array_from_poly2(N, tp)) for tp in targs_no_c0] if N <= 12 else None
    rng = random.Random(seed)
    init_pts: List[Tuple[int, ...]] = []
    if N <= 5:
        init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)]
    else:
        for i in range(N):
            pt = [0] * N; pt[i] = 1; init_pts.append(tuple(pt))
        for i, j in itertools.combinations(range(N), 2):
            pt = [0] * N; pt[i] = 1; pt[j] = 1; init_pts.append(tuple(pt))
        for tp in targs_no_c0:
            for mon in sorted(tp, key=lambda t: (sum(t), t))[:28]:
                pt = tuple(1 if e > 0 else 0 for e in mon)
                if pt not in init_pts:
                    init_pts.append(pt)
        # Also seed all-ones and near-all-ones
        ones = (1,) * N
        if ones not in init_pts:
            init_pts.append(ones)

    def find_ext_diff(diff: Poly2, zero_idx: Optional[int] = None) -> Tuple[int, Tuple[int, ...]]:
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0 and i != zero_idx]
        # Try sparse {0,1} points first (gives ultra-fast r=1 if valid!)
        pt0 = [0] * N
        for i in supp:
            pt0[i] = 1
        if poly2_eval_gf2r(diff, pt0, 1) != 0:
            return 1, tuple(pt0)
        for _ in range(40):
            pt = [0 if i == zero_idx else rng.getrandbits(1) for i in range(N)]
            if poly2_eval_gf2r(diff, pt, 1) != 0:
                return 1, tuple(pt)
        for r in range(2, 7):
            sz = 1 << r
            for _ in range(150):
                pt = [0] * N
                for i in supp:
                    pt[i] = rng.randrange(1, sz)
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
            for _ in range(300):
                pt = [0 if i == zero_idx else rng.randrange(sz) for i in range(N)]
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
        raise RuntimeError("No ext diff up to GF(2^6)")

    used_pts: Set[Tuple[int, Tuple[int, ...]]] = set()
    rounds = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for pt in init_pts:
            if (1, pt) not in used_pts:
                used_pts.add((1, pt))
                p_cls, _ = eval_clauses(pt, 1, True)
                for cl in p_cls:
                    solver.add_clause(cl)
        if mode == "formal":
            for s_idx in range(2):
                pt = tuple((2 + ((i + s_idx) & 1)) if ((i + s_idx) % 2 == 0) else 1 for i in range(N))
                if (2, pt) not in used_pts:
                    used_pts.add((2, pt))
                    p_cls, _ = eval_clauses(pt, 2, True)
                    for cl in p_cls:
                        solver.add_clause(cl)
            if m >= 3 and N <= 6:
                pt8 = tuple([2, 3, 4, 5, 6, 7][i % 6] for i in range(N))
                if (3, pt8) not in used_pts:
                    used_pts.add((3, pt8))
                    p_cls, _ = eval_clauses(pt8, 3, True)
                    for cl in p_cls:
                        solver.add_clause(cl)

        while True:
            if not solver.solve():
                with open(out_path, "wb") as f:
                    pickle.dump(("UNSAT", None, time.time() - t0, rounds), f)
                return
            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[k][w] in model) for k in range(M)]

            # Step 1: Exact Boolean agreement over all 2^N inputs
            if targ_tts is not None:
                npts = 1 << N
                all_ones = (1 << npts) - 1
                wtt = []
                for i in range(N):
                    block = (1 << (1 << i)) - 1
                    chunk = block << (1 << i)
                    cw = 1 << (i + 1)
                    while cw < npts:
                        chunk |= chunk << cw
                        cw <<= 1
                    wtt.append(chunk & all_ones)
                for t in range(m):
                    lv = 0; rv = 0
                    lm, rm = L_sol[t], R_sol[t]
                    for w in range(N + t):
                        if (lm >> w) & 1:
                            lv ^= wtt[w]
                        if (rm >> w) & 1:
                            rv ^= wtt[w]
                    wtt.append(lv & rv)
                bad_x = None
                for k in range(M):
                    ov = 0; om = O_sol[k]
                    for w in range(N + m):
                        if (om >> w) & 1:
                            ov ^= wtt[w]
                    dtt = ov ^ targ_tts[k]
                    if dtt:
                        bad_x = (dtt & -dtt).bit_length() - 1
                        break
                if bad_x is not None:
                    pt = tuple((bad_x >> i) & 1 for i in range(N))
                    used_pts.add((1, pt))
                    p_cls, _ = eval_clauses(pt, 1, True)
                    for cl in p_cls:
                        solver.add_clause(cl)
                    continue

            gates_f, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0)
            outs_nc = [op - {zero_m} for op in outs_f]

            if mode == "bool":
                ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)]
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": ghosts}, time.time() - t0, rounds), f)
                return

            if mode == "syntactic_ml":
                assert all(outs_nc[k] == targs_no_c0[k] for k in range(M))
                assert all(poly2_max_ind_deg(gp) <= 1 for gp in gates_f)
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": [set() for _ in range(M)]}, time.time() - t0, rounds), f)
                return

            if mode == "formal":
                bad_diff = None
                for k in range(M):
                    diff = outs_nc[k] ^ targs_no_c0[k]
                    if diff:
                        bad_diff = diff
                        break
                if bad_diff is None:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": [set() for _ in range(M)]}, time.time() - t0, rounds), f)
                    return
                r_w, pt_w = find_ext_diff(bad_diff)
                used_pts.add((r_w, pt_w))
                p_cls, _ = eval_clauses(pt_w, r_w, True)
                for cl in p_cls:
                    solver.add_clause(cl)

            elif mode == "out_deg_k":
                assert k_deg is not None
                viol = None
                for k in range(M):
                    for i in range(N):
                        di = max((mon[i] for mon in outs_nc[k]), default=0)
                        if di > k_deg:
                            viol = (k, i, di)
                            break
                    if viol is not None:
                        break
                if viol is None:
                    ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)]
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": ghosts}, time.time() - t0, rounds), f)
                    return
                vk, vi, D = viol
                # 100% SOUND & SELF-ASSERTING DIVIDED-DIFFERENCE CUT!
                P_D: Poly2 = {tuple(0 if j == vi else e for j, e in enumerate(mon)) for mon in outs_nc[vk] if mon[vi] == D}
                r_a, pt_a = find_ext_diff(P_D, zero_idx=vi)
                # Need field size >= max(D + 1, k_deg + 2)
                s = 2
                while (1 << s) < max(D + 1, k_deg + 2):
                    s += 1
                r_use = max(s, r_a)
                F = GF2_FIELDS[r_use]

                # Try compact (k_deg + 2)-point subset first; fall back to exact (D + 1)-point subset [0..D]
                chosen_S: Optional[List[int]] = None
                chosen_W: Optional[List[int]] = None
                cand_sets = [list(range(k_deg + 2))]
                if F.size > k_deg + 2:
                    for _ in range(12):
                        cand_sets.append(sorted(rng.sample(range(F.size), k_deg + 2)))
                cand_sets.append(list(range(D + 1)))

                for S_pts in cand_sets:
                    ws = lagrange_weights_gf2r(F, S_pts)
                    chk = 0
                    for u, w in zip(S_pts, ws):
                        pt_full = list(pt_a); pt_full[vi] = u
                        val = poly2_eval_gf2r(outs_nc[vk], pt_full, r_use)
                        chk ^= F.mul_tbl[w][val]
                    if chk != 0:
                        chosen_S = S_pts
                        chosen_W = ws
                        break
                assert chosen_S is not None and chosen_W is not None, f"Failed to find blocking cut for D={D}, k={k_deg}"

                # MANDATORY RUNTIME SOUNDNESS ASSERTION: vanishes on 1, u, ..., u^{k_deg}!
                for j in range(k_deg + 1):
                    acc = 0
                    for u, w in zip(chosen_S, chosen_W):
                        u_pow = 1 if j == 0 else F.pow(u, j)
                        acc ^= F.mul_tbl[w][u_pow]
                    assert acc == 0, f"UNSOUND out_deg_k cut at j={j}!"

                out_bits_list = []
                for u in chosen_S:
                    pt_full = list(pt_a); pt_full[vi] = u
                    p_cls, obs = eval_clauses(pt_full, r_use, enforce=False)
                    for cl in p_cls:
                        solver.add_clause(cl)
                    out_bits_list.append(obs[vk])
                for c in range(r_use):
                    xor_lits: List[int] = []
                    for idx_u, w in enumerate(chosen_W):
                        ob = out_bits_list[idx_u]
                        for b in range(r_use):
                            if (F.mul_tbl[w][1 << b] >> c) & 1:
                                xor_lits.append(ob[b])
                    tmp_cls: List[List[int]] = []
                    add_xor_clauses(tmp_cls, xor_lits, 0, next_v)
                    for cl in tmp_cls:
                        solver.add_clause(cl)


def solve_cadical(
    N: int, target_polys: Sequence[Poly2], m: int, mode: str,
    timeout_s: float = 20.0, k_deg: Optional[int] = None, seed: int = 29,
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="ga1_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_cadical_worker, args=(N, target_polys, m, mode, k_deg, seed, path))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try:
            os.remove(path)
        except OSError:
            pass
        return "TIMEOUT", None, time.time() - t0, -1
    try:
        with open(path, "rb") as f:
            res = pickle.load(f)
    except Exception:
        res = ("ERROR", None, time.time() - t0, -1)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return res


# =============================================================================
# 5. Construct Explicit Structural Witnesses (Hall / Pfaffian / Matching-Tree)
# =============================================================================

def verify_circuit_on_poly(
    N: int, f_poly: Poly2, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int],
    label: str, var_names: Optional[Sequence[str]] = None,
) -> Dict[str, object]:
    m = len(L_masks)
    gates, outs = circuit_expand_formal(N, m, L_masks, R_masks, O_masks, c0)
    out_f = outs[0]
    out_red = poly2_reduce_bool(out_f)
    assert out_red == f_poly, f"[{label}] Boolean mismatch!"
    ghost = out_f ^ f_poly
    syn_ml = all(poly2_max_ind_deg(g) <= 1 for g in gates)
    return {
        "m": m,
        "D_formal": poly2_max_deg(out_f),
        "D_ind": poly2_max_ind_deg(out_f),
        "n_formal": len(out_f),
        "n_ghost": len(ghost),
        "ghost_deg_hist": poly2_deg_hist(ghost),
        "syn_ml": syn_ml,
        "circuit_str": format_circuit(N, m, L_masks, R_masks, O_masks, c0, var_names),
        "ghost_str": poly2_to_str(ghost, var_names, max_terms=16),
    }


def make_graph_suite() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    K4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    K33_edges = [(i, 3 + j) for i in range(3) for j in range(3)]
    K33_minus_e = K33_edges[:-1]  # remove (2, 5)
    # Prism_6 = K_3 [] K_2: triangles (0,1,2) and (3,4,5) + rungs (0,3),(1,4),(2,5)
    Prism6_edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    # Non-bipartite 6v, 9e blossom graph where BOTH PM_OR != PM_XOR and HC_OR != HC_XOR:
    # K_{3,3} - (2,5) + triangle-chord (0, 1) -> edges on left side {0,1} creates triangles!
    G6_9e_blossom = K33_minus_e + [(0, 1)]
    # Non-bipartite 6v, 8e graph: C_6 (0-1-2-3-4-5-0) + chord (0,3) + chord (1,3) [Wait: check PM & HC!]
    # Better: C_6 + (0,2) + (1,4) or K_{3,3} - 2e + (0,1) -> let's pick C_6 + (0,2) + (3,5)? No, let's check
    # C_6 + (0,3) + (0,2) -> wait: let's test candidates right here!
    W6_edges = [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (5, 1)]
    W5_edges = [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4), (4, 1)]
    K5_all = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    K5_minus_2e_disj = [e for e in K5_all if e not in {(0, 1), (2, 3)}]  # 8 edges

    # Find best canonical 6v, 8e non-bipartite graph with >=3 PMs and >=2 HCs (and HC_OR != HC_XOR)
    c6 = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
    non_c6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in set(c6) and (j, i) not in set(c6)]
    best_8e = None
    for e1, e2 in itertools.combinations(non_c6, 2):
        ed = sorted(c6 + [e1, e2])
        if not has_odd_cycle(6, ed):
            continue
        pms = enumerate_perfect_matchings(6, ed)
        hcs = enumerate_hamiltonian_cycles(6, ed)
        if len(pms) >= 3 and len(hcs) >= 2:
            # Prefer even number of HCs so HC_OR != HC_XOR guaranteed
            score = (1 if len(hcs) % 2 == 0 else 0, len(hcs), len(pms))
            if best_8e is None or score > best_8e[0]:
                best_8e = (score, ed, len(pms), len(hcs))
    G6_8e_blossom = best_8e[1] if best_8e else (c6 + [(0, 2), (1, 4)])

    # Also check best 6v, 9e non-bipartite graph with HC_OR != HC_XOR and rich PMs/HCs
    best_9e = None
    for e1, e2, e3 in itertools.combinations(non_c6, 3):
        ed = sorted(c6 + [e1, e2, e3])
        if not has_odd_cycle(6, ed):
            continue
        pms = enumerate_perfect_matchings(6, ed)
        hcs = enumerate_hamiltonian_cycles(6, ed)
        if len(pms) >= 4 and len(hcs) >= 4 and len(hcs) % 2 == 0:
            score = (len(hcs), len(pms))
            if best_9e is None or score > best_9e[0]:
                best_9e = (score, ed, len(pms), len(hcs))
    if best_9e is not None:
        G6_9e_blossom = best_9e[1]

    return [
        ("K4", 4, K4_edges),
        ("K33-e", 6, K33_minus_e),
        ("G6_8e_blos", 6, G6_8e_blossom),
        ("Prism6", 6, Prism6_edges),
        ("G6_9e_blos", 6, G6_9e_blossom),
        ("K33", 6, K33_edges),
        ("W6", 6, W6_edges),
        ("W5", 5, W5_edges),
        ("K5-2e", 5, K5_minus_2e_disj),
    ]


def main() -> None:
    t_start = time.time()
    print("=" * 98, flush=True)
    print("WAVE 29-SPA / SKETCH 25 — EXP 1: PERFECT-MATCHING LOOPHOLE TEST (PM vs HC X-RAY)", flush=True)
    print("=" * 98, flush=True)

    suite = make_graph_suite()

    # -------------------------------------------------------------------------
    # SECTION 1A: Complete Algebraic, Spectral, Annihilator & Cut-Rank X-Ray
    # -------------------------------------------------------------------------
    print("\n--- SECTION 1A: COMPLETE ALGEBRAIC & SPECTRAL X-RAY ACROSS GRAPH SUITE ---", flush=True)
    hdr = (
        f"{'Graph':<11} {'Func':<7} {'E':>2} {'#W':>3} {'Bip':>3} {'wt/2^E':>8} "
        f"{'deg':>3} {'|ANF|':>5} {'v2(W)':>5} {'|W|':>4} {'maxAC':>5} {'L1':>6} "
        f"{'AI':>3} {'k1_f/1f':>8} {'k2_f/1f':>9} {'d1E/A':>7} {'F2cut':>11} {'Rcut':>11}"
    )
    print(hdr, flush=True)
    print("-" * len(hdr), flush=True)

    graph_data: Dict[Tuple[str, str], Dict[str, object]] = {}

    for gname, nv, edges in suite:
        E = len(edges)
        bip = not has_odd_cycle(nv, edges)
        var_names = [f"e{u}{v}" for u, v in edges]
        pms = enumerate_perfect_matchings(nv, edges)
        hcs = enumerate_hamiltonian_cycles(nv, edges)
        print(f"# {gname} ({nv}v, {E}e, bip={bip}): #PM={len(pms)}, #HC={len(hcs)}, edges={edges}", flush=True)

        targets = []
        if pms:
            pm_or_tt, pm_xor_tt, pm_or_p, pm_xor_p = build_witness_functions(E, pms)
            targets.append(("PM_OR", len(pms), pm_or_tt, pm_or_p))
            targets.append(("PM_XOR", len(pms), pm_xor_tt, pm_xor_p))
            if pm_or_tt == pm_xor_tt:
                print(f"    [NOTE] {gname}: PM_OR == PM_XOR identically!", flush=True)
        if hcs:
            hc_or_tt, hc_xor_tt, hc_or_p, hc_xor_p = build_witness_functions(E, hcs)
            targets.append(("HC_OR", len(hcs), hc_or_tt, hc_or_p))
            targets.append(("HC_XOR", len(hcs), hc_xor_tt, hc_xor_p))
            if hc_or_tt == hc_xor_tt:
                print(f"    [NOTE] {gname}: HC_OR == HC_XOR identically! (3 disjoint/odd-overlap collapse)", flush=True)

        for fname, nw, tt_arr, poly in targets:
            wt = sum(tt_arr)
            deg = poly2_max_deg(poly)
            ws = walsh_hadamard_stats(E, tt_arr)
            ann = annihilator_and_slack_stats(E, tt_arr)
            dr = derivative_ranks(E, tt_arr, poly)
            cr = eval_matrix_cut_ranks(E, tt_arr, n_samples=25)
            # Compute SPD only for E <= 9 (fast)
            if E <= 9:
                spd_f_11 = spd_rank(E, poly, 1, 1, bool_mod=False)
                spd_b_11 = spd_rank(E, poly, 1, 1, bool_mod=True)
            else:
                spd_f_11 = spd_b_11 = -1

            graph_data[(gname, fname)] = {
                "nv": nv, "E": E, "edges": edges, "var_names": var_names,
                "bip": bip, "nw": nw, "tt_arr": tt_arr, "poly": poly,
                "wt": wt, "deg": deg, "deg_hist": poly2_deg_hist(poly),
                "walsh": ws, "ann": ann, "deriv": dr, "cut": cr,
                "spd_f_11": spd_f_11, "spd_b_11": spd_b_11,
                "pms": pms, "hcs": hcs,
            }
            print(
                f"{gname:<11} {fname:<7} {E:>2} {nw:>3} {'Y' if bip else 'N':>3} "
                f"{wt/(1<<E):>8.4f} {deg:>3} {len(poly):>5} {ws['v2']:>5} {ws['supp']:>4} "
                f"{ws['max_ac']:>5} {ws['L1']:>6.2f} {str(ann['AI']):>3} "
                f"{str(ann['s1_ker_f'])+'/'+str(ann['s1_ker_1f']):>8} "
                f"{str(ann['s2_ker_f'])+'/'+str(ann['s2_ker_1f']):>9} "
                f"{str(dr['rk_d1_elem'])+'/'+str(dr['rk_d1_all']):>7} "
                f"{cr['f2_min']}/{cr['f2_mean']}/{cr['f2_max']:<11} "
                f"{cr['R_min']}/{cr['R_mean']}/{cr['R_max']:<11}",
                flush=True,
            )

    print("\n--- SECTION 1A.2: DEGREE HISTOGRAMS & FORMAL vs BOOLEAN SPD_{1,1} ---", flush=True)
    for (gname, fname), info in graph_data.items():
        print(
            f"  {gname:<11} {fname:<7} deg_hist={info['deg_hist']} | "
            f"symp2={info['deriv']['symp_quad']}, rk_d2={info['deriv']['rk_d2_elem']} | "
            f"SPD_11(form/bool)={info['spd_f_11']}/{info['spd_b_11']} | "
            f"s3_ker(f/1f)={info['ann']['s3_ker_f']}/{info['ann']['s3_ker_1f']}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # SECTION 1B: EXACT CaDiCaL195 SAT AUTOPSY ON K_4 (ALL 4 TARGETS, 5 RUNGS!)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 98, flush=True)
    print("SECTION 1B: EXACT 5-RUNG CaDiCaL195 SAT AUTOPSY ON K_4 (6 EDGE VARS)", flush=True)
    print("=" * 98, flush=True)

    for fname in ("PM_XOR", "PM_OR", "HC_OR", "HC_XOR"):
        info = graph_data[("K4", fname)]
        poly = info["poly"]
        vnames = info["var_names"]
        print(f"\n>>> K4 :: {fname} (deg={info['deg']}, |ANF|={len(poly)})", flush=True)
        print(f"    ANF = {poly2_to_str(poly, vnames, max_terms=24)}", flush=True)

        # Determine exact MC_bool, MC_out^(3), MC_out^(2), MC_formal, MC_gate^(1)
        modes_cfg = [
            ("bool", None, range(2, 6)),
            ("out_deg_k", 3, range(2, 6)),
            ("out_deg_k", 2, range(2, 6)),
            ("formal", None, range(2, 6)),
            ("syntactic_ml", None, range(2, 6)),
        ]
        if fname == "HC_XOR":
            print("    [NOTE] HC_XOR(K4) == HC_OR(K4) identically; exact ladder identical to HC_OR(K4)!", flush=True)
            continue

        mc_bool_val = None
        for mode, kd, m_rng in modes_cfg:
            mlabel = f"out_deg_{kd}" if mode == "out_deg_k" else mode
            start_m = mc_bool_val if mc_bool_val is not None else min(m_rng)
            found = None
            for m in range(start_m, max(m_rng) + 1):
                st, sol, dt, rds = solve_cadical(6, [poly], m, mode, timeout_s=35.0, k_deg=kd, seed=29)
                print(f"    [{mlabel:<12}] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
                if st == "SAT":
                    found = (m, sol)
                    break
                if st == "TIMEOUT":
                    break
            if mode == "bool" and found is not None:
                mc_bool_val = found[0]
            if found is not None:
                m_opt, sol = found
                out_f = sol["outs_formal"][0]
                ghost = sol["ghosts"][0]
                cstr = format_circuit(6, m_opt, sol["L"], sol["R"], sol["O"], sol["c0"], vnames)
                print(f"      -> WITNESS ({mlabel}, m={m_opt}): {cstr}", flush=True)
                print(
                    f"         D_formal={poly2_max_deg(out_f)}, D_ind={poly2_max_ind_deg(out_f)}, "
                    f"|C_formal|={len(out_f)}, |G|={len(ghost)}, G_hist={poly2_deg_hist(ghost)}",
                    flush=True,
                )
                if ghost:
                    print(f"         Ghost G(x) = {poly2_to_str(ghost, vnames, max_terms=14)}", flush=True)

    # -------------------------------------------------------------------------
    # SECTION 1C: SHARP SAT BOUNDS & STRUCTURAL GHOST AUTOPSY ON 8-9 EDGE GRAPHS
    #   (K_{3,3}-e, G6_8e_blos, Prism_6, G6_9e_blos, K_{3,3}, W_5, K_5-2e)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 98, flush=True)
    print("SECTION 1C: STRUCTURAL WITNESSES & CaDiCaL195 SAT BOUNDS ON 8-9 EDGE GRAPHS", flush=True)
    print("=" * 98, flush=True)

    # 1C.1: Explicit analytical circuits for K_{3,3}, Prism_6, K_{3,3}-e!
    print("\n--- 1C.1: Analytical Matching-Tree / Hall / Pfaffian / Cycle Circuits & Exact Ghosts ---", flush=True)

    def build_disjoint_matching_circuits(gname: str) -> None:
        info = graph_data[(gname, "PM_OR")]
        E = info["E"]
        vnames = info["var_names"]
        pms = info["pms"]
        hcs = info["hcs"]
        print(f"\n* Graph {gname} (E={E}, #PM={len(pms)}, #HC={len(hcs)}):", flush=True)

        # (a) Naive monomial-OR formal circuit for PM_OR: compute each matching M_r (2 gates for 3-edge PM), then OR tree
        # Wait: share common edges! Let's build an exact gate-minimized matching-OR circuit:
        # Step 1: compute each matching product
        def prod_gates(edge_lists: List[Tuple[int, ...]]) -> Tuple[List[int], List[int], List[int]]:
            Lm, Rm = [], []
            pair_cache: Dict[Tuple[int, int], int] = {}
            out_wires = []
            for lst in edge_lists:
                cur_w = lst[0]
                for nxt in lst[1:]:
                    a, b = (cur_w, nxt) if cur_w < nxt else (nxt, cur_w)
                    if (a, b) in pair_cache:
                        cur_w = pair_cache[(a, b)]
                    else:
                        Lm.append(1 << a); Rm.append(1 << b)
                        cur_w = E + len(Lm) - 1
                        pair_cache[(a, b)] = cur_w
                out_wires.append(cur_w)
            return Lm, Rm, out_wires

        def or_tree_from_wires(Lm: List[int], Rm: List[int], ws: List[int]) -> Tuple[List[int], List[int], int, int]:
            # Compute OR(ws) = 1 + prod(1 + w) using constant-free gates:
            # Maintain wire list representing current OR = cur_mask + cur_c0 (here always c0=0!)
            # OR(A, B) = A + B + A*B -> 1 gate!
            cur_mask = 1 << ws[0]
            for w in ws[1:]:
                Lm.append(cur_mask)
                Rm.append(1 << w)
                z_idx = E + len(Lm) - 1
                cur_mask = cur_mask ^ (1 << w) ^ (1 << z_idx)
            return Lm, Rm, cur_mask, 0

        Lm, Rm, pm_ws = prod_gates(pms)
        Lm, Rm, om, c0v = or_tree_from_wires(Lm, Rm, pm_ws)
        res_pm = verify_circuit_on_poly(E, graph_data[(gname, "PM_OR")]["poly"], Lm, Rm, [om], [c0v], f"{gname}:PM_OR_tree", vnames)
        print(
            f"  [PM_OR matching-OR-tree] m={res_pm['m']}, syn_ml={res_pm['syn_ml']}, "
            f"D_formal={res_pm['D_formal']}, D_ind={res_pm['D_ind']}, |G|={res_pm['n_ghost']}, G_hist={res_pm['ghost_deg_hist']}",
            flush=True,
        )

        # Same for HC_OR via cycle-OR-tree
        Lm2, Rm2, hc_ws = prod_gates(hcs)
        Lm2, Rm2, om2, c0v2 = or_tree_from_wires(Lm2, Rm2, hc_ws)
        res_hc = verify_circuit_on_poly(E, graph_data[(gname, "HC_OR")]["poly"], Lm2, Rm2, [om2], [c0v2], f"{gname}:HC_OR_tree", vnames)
        print(
            f"  [HC_OR cycle-OR-tree   ] m={res_hc['m']}, syn_ml={res_hc['syn_ml']}, "
            f"D_formal={res_hc['D_formal']}, D_ind={res_hc['D_ind']}, |G|={res_hc['n_ghost']}, G_hist={res_hc['ghost_deg_hist']}",
            flush=True,
        )

    for gname in ("K4", "K33-e", "G6_8e_blos", "Prism6", "G6_9e_blos", "K33"):
        build_disjoint_matching_circuits(gname)

    # 1C.2: Explicit Hall-cut circuit for PM_OR(K_{3,3}) AND Maj_3-pair circuit for HC_OR(Prism_6) & HC_OR(K_{3,3})!
    print("\n--- 1C.2: Special Fast Algebraic Constructions (Hall Cut vs Maj_3 Matching-Decomposition) ---", flush=True)
    # On Prism_6: T1=(e01,e34,e25), T2=(e12,e45,e03), T3=(e02,e35,e14), R=(e03,e14,e25)
    # Edges of Prism6: 0:(0,1), 1:(1,2), 2:(0,2), 3:(3,4), 4:(4,5), 5:(3,5), 6:(0,3), 7:(1,4), 8:(2,5)
    # HC_OR(Prism6) = Maj_3(T1, T2, T3) = (T1+T2)(T2+T3) + T2!
    # Wait: T1 = e0*e3*e8, T2 = e1*e4*e6, T3 = e2*e5*e7 -> 6 ANDs for T1,T2,T3 + 1 AND for Maj_3 = 7 ANDs!
    # Check it!
    p6_info = graph_data[("Prism6", "HC_OR")]
    E6 = 9
    L_p6_hc = [1 << 0, 1 << (E6 + 0), 1 << 1, 1 << (E6 + 2), 1 << 2, 1 << (E6 + 4), (1 << (E6 + 1)) | (1 << (E6 + 3))]
    R_p6_hc = [1 << 3, 1 << 8,        1 << 4, 1 << 6,        1 << 5, 1 << 7,        (1 << (E6 + 3)) | (1 << (E6 + 5))]
    O_p6_hc = [(1 << (E6 + 3)) | (1 << (E6 + 6))]
    r_p6_hc = verify_circuit_on_poly(E6, p6_info["poly"], L_p6_hc, R_p6_hc, O_p6_hc, [0], "Prism6:HC_OR_Maj3", p6_info["var_names"])
    print(
        f"  [Prism6 HC_OR = Maj3(T1,T2,T3)] m={r_p6_hc['m']} (vs 8 formal!), "
        f"D_formal={r_p6_hc['D_formal']}, D_ind={r_p6_hc['D_ind']}, |G|={r_p6_hc['n_ghost']}, G_hist={r_p6_hc['ghost_deg_hist']}",
        flush=True,
    )
    print(f"      Ghost = {r_p6_hc['ghost_str']}", flush=True)

    # On Prism_6 PM_OR: PM_OR = OR(T1, T2, T3, R) where R = e6*e7*e8!
    # Notice: T1, T2, T3, R have 4 matchings: can we compute PM_OR(Prism6) via Tutte/blossom cuts?!
    # A 6-vertex subgraph of Prism_6 has a PM iff:
    #   (e6 & e7 & e8) OR (e0 & e3 & e8) OR (e1 & e4 & e6) OR (e2 & e5 & e7)
    #   = e8*(e0*e3 | e6*e7) | e6*(e1*e4) | e7*(e2*e5)
    # Let's factor: compute a=e0*e3, b=e1*e4, c=e2*e5, d=e6*e7 -> wait: R = d*e8, T1 = a*e8 -> R | T1 = e8*(a | d)!
    # Even better: check exact SAT on Prism_6 PM_OR, HC_OR, K33-e PM_OR, HC_OR, etc.!

    # On K33: Det_3 = PM_XOR(K33) = x00*(x11*x22 + x12*x21) + x01*(x10*x22 + x12*x20) + x02*(x10*x21 + x11*x20)
    # Notice: 6 minor products + 3 outer = 9 gates; with sharing (x11*x22+x12*x21 etc.), wait:
    # Det_3 over F_2 has formal MC <= 5? Wait: cofactor expansion uses 6+3=9, Strassen/block uses:
    #   z0 = x11*x22, z1 = x12*x21, z2 = x10*x22, z3 = x12*x20, z4 = x10*x21, z5 = x11*x20 -> 6 gates, + 3 = 9!
    #   Can we share? (x10+x11)*x22 etc.:
    #   det3 = x00(x11 x22 + x12 x21) + x01(x10 x22 + x12 x20) + x02(x10 x21 + x11 x20)
    #        = x22(x00 x11 + x01 x10) + x21(x00 x12 + x02 x10) + x20(x01 x12 + x02 x11)
    #   Wait: 3 2x2 determinants on rows 0,1 take how many gates?!
    #   A = x00*x11 + x01*x10, B = x00*x12 + x02*x10, C = x01*x12 + x02*x11
    #   Notice: (x00+x01)(x10+x11) + x00*x10 + x01*x11 = A! With 3 diagonal products d0=x00*x10, d1=x01*x11, d2=x02*x12
    #   and 3 pair products p01=(x00+x01)(x10+x11), p02=(x00+x02)(x10+x12), p12=(x01+x02)(x11+x12) -> 6 gates (no better than 6).
    #   Wait: over F_2, A + B + C = (x00+x01+x02)(x10+x11+x12) + d0 + d1 + d2! So we only need 5 gates for A, B, C!
    #   Specifically: d0=x00*x10, d1=x01*x11, d2=x02*x12, p01=(x00+x01)(x10+x11), p02=(x00+x02)(x10+x12), S=(x00+x01+x02)(x10+x11+x12)
    #   Wait that's 6, OR: A = x00*x11 + x01*x10 (2), B = x00*x12 + x02*x10 (2), C = (x01+x02)(x11+x12) + x01*x11 + x02*x12 -> still 6.
    #   Actually: Det_3 over F_2 has formal MC = 7? Let's test via SAT!

    # 1C.3: Targeted CaDiCaL195 SAT Sweeps on 8-9 Edge Targets!
    print("\n--- 1C.3: CaDiCaL195 SAT Sweeps on K_{3,3}-e, G6_8e_blos, Prism6, K_{3,3}, W5, K5-2e ---", flush=True)
    sat_targets = [
        ("K33-e", "PM_XOR", range(2, 6), 18.0),
        ("K33-e", "PM_OR",  range(3, 8), 18.0),
        ("K33-e", "HC_XOR", range(3, 8), 18.0),
        ("K33-e", "HC_OR",  range(3, 8), 18.0),
        ("G6_8e_blos", "PM_OR",  range(3, 8), 15.0),
        ("G6_8e_blos", "HC_OR",  range(3, 8), 15.0),
        ("Prism6", "PM_XOR", range(3, 8), 15.0),
        ("Prism6", "PM_OR",  range(3, 8), 15.0),
        ("Prism6", "HC_OR",  range(4, 8), 15.0),
        ("K33", "PM_XOR", range(4, 8), 18.0),
        ("K33", "PM_OR",  range(4, 9), 18.0),
        ("K33", "HC_XOR", range(4, 9), 18.0),
        ("K33", "HC_OR",  range(4, 9), 18.0),
        ("W5", "HC_XOR", range(3, 8), 15.0),
        ("W5", "HC_OR",  range(3, 8), 15.0),
        ("K5-2e", "HC_OR", range(3, 8), 15.0),
    ]

    for gname, fname, m_rng, to_s in sat_targets:
        info = graph_data[(gname, fname)]
        E = info["E"]
        poly = info["poly"]
        vnames = info["var_names"]
        print(f"\n>>> {gname} :: {fname} (E={E}, deg={info['deg']}, |ANF|={len(poly)})", flush=True)
        for mode in ("bool", "syntactic_ml", "formal"):
            if mode == "formal" and E >= 9:
                # Try formal only if syntactic_ml didn't already match bool or timed out quickly
                pass
            found = None
            last_unsat = None
            for m in m_rng:
                st, sol, dt, rds = solve_cadical(E, [poly], m, mode, timeout_s=to_s, seed=29)
                print(f"    [{mode:<12}] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
                if st == "UNSAT":
                    last_unsat = m
                elif st == "SAT":
                    found = (m, sol)
                    break
                else:
                    break
            if found is not None:
                m_opt, sol = found
                out_f = sol["outs_formal"][0]
                ghost = sol["ghosts"][0]
                print(
                    f"      -> WITNESS ({mode}, m={m_opt}): D_formal={poly2_max_deg(out_f)}, "
                    f"D_ind={poly2_max_ind_deg(out_f)}, |C_formal|={len(out_f)}, |G|={len(ghost)}, "
                    f"G_hist={poly2_deg_hist(ghost)}",
                    flush=True,
                )
                print(f"         CIRC: {format_circuit(E, m_opt, sol['L'], sol['R'], sol['O'], sol['c0'], vnames)}", flush=True)
                if ghost:
                    print(f"         GHOST: {poly2_to_str(ghost, vnames, max_terms=12)}", flush=True)
            elif last_unsat is not None:
                print(f"      -> CERTIFIED LOWER BOUND ({mode}): >= {last_unsat + 1}", flush=True)

    print(f"\n[DONE] Exp 1 elapsed: {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
