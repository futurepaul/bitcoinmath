#!/usr/bin/env python3
"""
Wave 30C / Sketch 31 — Experiment 2 (Probe 2: "Donut vs. Two-Rings / Kinked Cylinder")
======================================================================================
Exact Ghost, Circuit, & Algebraic X-Ray of:
    Exists2Factor(G)  [in P, exact local degree-2 condition, allows >= 2 disjoint rings]
        vs.
    ExistsHC(G)       [NP-complete, exact same local degree-2 + global 1-cycle donut!]
        vs.
    ExistsPM(G)       [in P, Edmonds Blossom]
        vs.
    LocalDeg2(G)      [purely local: every vertex has degree >= 2]
        vs.
    Delta_2F_HC(G)    [= Exists2Factor XOR ExistsHC: graphs with ONLY multi-ring 2-factors!]

Sections:
  - Section 2A: Complete ANF, top [deg=n] slice audit, Algebraic Immunity AI, annihilators
                ker_s(f) & ker_s(1+f), Walsh stats, VCut (F2 & R), and SPD_{k,l} (Bool & Formal)
                across K_4, Prism_6, K_{3,3}, G6_9e_blos, G6_10e_2tri, W_6, Octahedron_6, Cube_8, K_6
                PLUS Random Controls (Rand_Unif, Rand_DensHC, Rand_MonoHC)!
  - Section 2B: Exact 100%-SOUND, SELF-ASSERTING Lazy-CEGAR CaDiCaL195 SAT Circuit & Ghost Ladder
                on Prism_6 (9 edges, 512 inputs) for ExistsHC, Exists2Factor, ExistsPM,
                LocalDeg2, ParityHC, Parity2Factor, ParityPM!
  - Section 2C: Explicit Verified Circuits & Ghost Polynomial Dissection (m, D_formal, D_ind, |G|)
                for ExistsPM, Exists2Factor, ExistsHC, and LocalDeg2 on Prism_6, G6_10e_2tri,
                Octahedron_6, and Cube_8 (even-cycle two-rings C_4+C_4 vs C_8)!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-bluesky-x2x/exp2_probe2_donut_vs_tworings.py
"""

from __future__ import annotations

import collections
import itertools
import json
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
    for mod, pkg in [("numpy", "numpy"), ("pysat", "python-sat")]:
        try:
            __import__(mod)
        except ImportError:
            print(f"[setup] Installing {pkg}...", flush=True)
            subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", pkg])


ensure_deps()
import numpy as np  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 1. Exact GF(2^r) & Sparse F_2[x] Polynomial Algebra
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
    return dict(sorted(collections.Counter(sum(m) for m in p).items()))


def poly2_from_anf_np(anf: np.ndarray, d: int) -> Poly2:
    nz = np.nonzero(anf)[0]
    return {tuple((int(mk) >> i) & 1 for i in range(d)) for mk in nz}


def anf_mobius_np(tt: np.ndarray, d: int) -> np.ndarray:
    a = tt.astype(np.uint8).copy()
    for bit in range(d):
        a = a.reshape(-1, 2, 1 << bit)
        a[:, 1, :] ^= a[:, 0, :]
    return a.reshape(-1)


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


def eval_circuit_bool_bitmask(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_mask: int, c0: int, var_tt_bits: Sequence[int]
) -> int:
    """Evaluate Boolean circuit on ALL 2^N inputs simultaneously using 2^N-bit Python ints."""
    all_ones = (1 << (1 << N)) - 1
    wires = list(var_tt_bits)
    for t in range(m):
        lv = 0
        rv = 0
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lv ^= wires[w]
            if (rm >> w) & 1:
                rv ^= wires[w]
        wires.append(lv & rv)
    out = all_ones if c0 else 0
    for w in range(N + m):
        if (O_mask >> w) & 1:
            out ^= wires[w]
    return out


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
# 2. Graphs & Predicates (PM, 2Factor, Even2Factor, HC, LocalDeg2)
# =============================================================================

def build_graphs() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    K4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    Prism6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    G6_9e_blos = K33[:-1] + [(0, 1)]
    G6_10e_2tri = Prism6 + [(0, 4)]
    W6 = [(0, i) for i in range(1, 6)] + [(1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]
    Oct6 = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in {(0, 3), (1, 4), (2, 5)}]
    Cube8 = [(u, v) for u in range(8) for v in range(u + 1, 8) if (u ^ v).bit_count() == 1]
    K6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    return [
        ("K_4", 4, K4),
        ("Prism_6", 6, Prism6),
        ("K_3_3", 6, K33),
        ("G6_9e_blos", 6, G6_9e_blos),
        ("G6_10e_2tri", 6, G6_10e_2tri),
        ("W_6", 6, W6),
        ("Octahedron_6", 6, Oct6),
        ("Cube_8", 8, Cube8),
        ("K_6", 6, K6),
    ]


def enumerate_pm_masks(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    target = n // 2
    m = len(edges)
    out: Set[int] = set()

    def dfs(start: int, used: int, mask: int, cnt: int) -> None:
        if cnt == target:
            out.add(mask)
            return
        if m - start < target - cnt:
            return
        for idx in range(start, m):
            u, v = edges[idx]
            uv = (1 << u) | (1 << v)
            if (used & uv) == 0:
                dfs(idx + 1, used | uv, mask | (1 << idx), cnt + 1)

    dfs(0, 0, 0, 0)
    return sorted(out)


def enumerate_2factors_classified(n: int, edges: List[Tuple[int, int]]) -> Tuple[List[int], List[int], List[int]]:
    """Return (all_2factors, hcs, even_cycle_2factors)."""
    m = len(edges)
    adj_inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj_inc[u].append((v, idx))
        adj_inc[v].append((u, idx))

    two_factors: Set[int] = set()
    deg = [0] * n
    rem_deg = [len(adj_inc[u]) for u in range(n)]

    def dfs(eidx: int, mask: int, chosen: int) -> None:
        if chosen == n:
            if all(d == 2 for d in deg):
                two_factors.add(mask)
            return
        if eidx == m or chosen + (m - eidx) < n:
            return
        u, v = edges[eidx]
        rem_deg[u] -= 1
        rem_deg[v] -= 1
        if deg[u] < 2 and deg[v] < 2:
            deg[u] += 1
            deg[v] += 1
            if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
                dfs(eidx + 1, mask | (1 << eidx), chosen + 1)
            deg[u] -= 1
            deg[v] -= 1
        if deg[u] + rem_deg[u] >= 2 and deg[v] + rem_deg[v] >= 2:
            dfs(eidx + 1, mask, chosen)
        rem_deg[u] += 1
        rem_deg[v] += 1

    dfs(0, 0, 0)

    def cycle_lengths(mask: int) -> List[int]:
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u].append(v)
                adj[v].append(u)
        vis = 0
        lens = []
        for s in range(n):
            if not ((vis >> s) & 1):
                cnt = 0
                st = [s]
                vis |= 1 << s
                while st:
                    cur = st.pop()
                    cnt += 1
                    for nb in adj[cur]:
                        if not ((vis >> nb) & 1):
                            vis |= 1 << nb
                            st.append(nb)
                lens.append(cnt)
        return sorted(lens)

    all_2f = sorted(two_factors)
    hcs = []
    even_2f = []
    for mk in all_2f:
        cl = cycle_lengths(mk)
        if len(cl) == 1:
            hcs.append(mk)
        if all(c % 2 == 0 for c in cl):
            even_2f.append(mk)
    return all_2f, hcs, even_2f


def build_tt_from_witnesses(d: int, masks: Sequence[int], mode: str) -> np.ndarray:
    npts = 1 << d
    if mode == "parity":
        anf = np.zeros(npts, dtype=np.uint8)
        for mk in masks:
            anf[mk] ^= 1
        return anf_mobius_np(anf, d)
    else:
        tt = np.zeros(npts, dtype=np.uint8)
        for mk in masks:
            tt[mk] = 1
        for bit in range(d):
            v = tt.reshape(-1, 2, 1 << bit)
            v[:, 1, :] |= v[:, 0, :]
        return tt


def build_local_deg2_tt(n: int, edges: List[Tuple[int, int]]) -> np.ndarray:
    """Purely local predicate: 1 iff EVERY vertex has degree >= 2 in subgraph x."""
    d = len(edges)
    npts = 1 << d
    xs = np.arange(npts, dtype=np.int32)
    ok = np.ones(npts, dtype=np.uint8)
    for v in range(n):
        inc = [idx for idx, (a, b) in enumerate(edges) if a == v or b == v]
        deg_v = np.zeros(npts, dtype=np.uint8)
        for ei in inc:
            deg_v += ((xs >> ei) & 1).astype(np.uint8)
        ok &= (deg_v >= 2).astype(np.uint8)
    return ok


# =============================================================================
# 3. Algebraic Invariants: AI, Annihilators, VCut, SPD, Walsh
# =============================================================================

def gf2_rank_int(rows: Sequence[int]) -> int:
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


def annihilator_stats(d: int, tt: np.ndarray, max_s: int = 3) -> Dict[str, object]:
    """Exact ker_s(f), ker_s(1+f) for s=1..max_s and Algebraic Immunity AI (up to max_s+1)."""
    npts = 1 << d
    # Represent truth table of each monomial as a Python int of length 2^d
    f_bits = 0
    for x in np.nonzero(tt)[0]:
        f_bits |= 1 << int(x)
    all_ones = (1 << npts) - 1
    nf_bits = f_bits ^ all_ones

    var_bits = []
    for i in range(d):
        # Fast vectorized construction via bit-doubling pattern!
        # bit i alternates every 2^i positions
        blk = ((1 << (1 << i)) - 1) << (1 << i)
        # Repeat blk across npts
        v = blk
        step = 1 << (i + 1)
        while step < npts:
            v |= v << step
            step <<= 1
        var_bits.append(v)

    ker_f = {}
    ker_1f = {}
    ai = None
    for s in range(1, max_s + 1):
        rows_f = [f_bits]
        rows_1f = [nf_bits]
        total_m = 1
        for deg in range(1, s + 1):
            for comb in itertools.combinations(range(d), deg):
                r = all_ones
                for i in comb:
                    r &= var_bits[i]
                rows_f.append(r & f_bits)
                rows_1f.append(r & nf_bits)
                total_m += 1
        kf = total_m - gf2_rank_int(rows_f)
        k1f = total_m - gf2_rank_int(rows_1f)
        ker_f[s] = kf
        ker_1f[s] = k1f
        if ai is None and (kf > 0 or k1f > 0):
            ai = s
    return {
        "AI_le": ai if ai is not None else (max_s + 1),
        "ker_f": ker_f,
        "ker_1f": ker_1f,
    }


def spd_bool_rank(d: int, anf: np.ndarray, k: int, l: int) -> int:
    """
    Exact Boolean mod (x_i^2 - x_i) Shifted Partial Derivative rank SPD_{k, l}(f):
    dim_{F_2} span { x^S * partial_T(f) mod (x^2 - x) : |T| = k, |S| <= l }.
    Fast bitmask implementation on ANF support!
    """
    supp = [int(m) for m in np.nonzero(anf)[0]]
    if not supp:
        return 0
    # Compute all nonzero order-k derivatives (each represented as a frozenset / bitset of monomials)
    derivs: List[List[int]] = []
    for comb in itertools.combinations(range(d), k):
        cm = 0
        for i in comb:
            cm |= 1 << i
        dr = [m ^ cm for m in supp if (m & cm) == cm]
        if dr:
            derivs.append(dr)
    if not derivs:
        return 0
    # Shift masks of degree <= l
    shifts = [0]
    for deg in range(1, l + 1):
        for comb in itertools.combinations(range(d), deg):
            sm = 0
            for i in comb:
                sm |= 1 << i
            shifts.append(sm)
    # Build sparse rows in GF(2): x^S * x^M mod (x^2-x) == x^{S | M}!
    mon_id: Dict[int, int] = {}
    rows: List[int] = []
    for sm in shifts:
        for dr in derivs:
            r = 0
            for m in dr:
                nm = m | sm
                idx = mon_id.get(nm)
                if idx is None:
                    idx = len(mon_id)
                    mon_id[nm] = idx
                r ^= 1 << idx
            if r:
                rows.append(r)
    return gf2_rank_int(rows)


def spd_formal_rank(d: int, anf: np.ndarray, k: int, l: int) -> int:
    """Formal F_2[x] (NO x^2=x reduction!) Shifted Partial Derivative rank SPD_{k, l}^{formal}(f)."""
    supp = [int(m) for m in np.nonzero(anf)[0]]
    if not supp:
        return 0
    derivs: List[List[Tuple[int, ...]]] = []
    for comb in itertools.combinations(range(d), k):
        cm = 0
        for i in comb:
            cm |= 1 << i
        dr = [tuple((m >> i) & 1 if not ((cm >> i) & 1) else 0 for i in range(d)) for m in supp if (m & cm) == cm]
        if dr:
            derivs.append(dr)
    if not derivs:
        return 0
    # Formal shifts of degree <= l (combinations with replacement)
    shifts: List[Tuple[int, ...]] = []
    for deg in range(l + 1):
        for comb in itertools.combinations_with_replacement(range(d), deg):
            arr = [0] * d
            for i in comb:
                arr[i] += 1
            shifts.append(tuple(arr))
    mon_id: Dict[Tuple[int, ...], int] = {}
    rows: List[int] = []
    for sh in shifts:
        for dr in derivs:
            r = 0
            for m in dr:
                nm = tuple(a + b for a, b in zip(m, sh))
                idx = mon_id.get(nm)
                if idx is None:
                    idx = len(mon_id)
                    mon_id[nm] = idx
                r ^= 1 << idx
            if r:
                rows.append(r)
    return gf2_rank_int(rows)


def walsh_stats(d: int, tt: np.ndarray) -> Dict[str, object]:
    w = (1 - 2 * tt.astype(np.int64)).copy()
    for bit in range(d):
        v = w.reshape(-1, 2, 1 << bit)
        a = v[:, 0, :].copy()
        b = v[:, 1, :].copy()
        v[:, 0, :] = a + b
        v[:, 1, :] = a - b
    w = w.reshape(-1)
    nz = np.abs(w[w != 0])
    v2 = int(min((int(x) & -int(x)).bit_length() - 1 for x in nz)) if len(nz) > 0 else d + 1
    max_ac = int(np.max(np.abs(w[1:]))) if len(w) > 1 else 0
    l1 = float(np.sum(np.abs(w))) / float(1 << d)
    return {"v2": v2, "max_ac": max_ac, "L1": round(l1, 3), "supp": int(len(nz))}


def vcut_mean_max_f2(n: int, edges: List[Tuple[int, int]], tt: np.ndarray) -> Tuple[float, int]:
    d = len(edges)
    tx = d // 2
    rks = []
    vcuts = list(itertools.combinations(range(1, n), n // 2 - 1))
    if len(vcuts) > 10:
        vcuts = vcuts[:10]
    for rest in vcuts:
        VL = {0} | set(rest)
        EL, ER, EC = [], [], []
        for idx, (u, v) in enumerate(edges):
            if u in VL and v in VL:
                EL.append(idx)
            elif u not in VL and v not in VL:
                ER.append(idx)
            else:
                EC.append(idx)
        need = max(0, min(len(EC), tx - len(EL)))
        X = EL + EC[:need]
        Y = ER + EC[need:]
        if len(X) > tx:
            Y = X[tx:] + Y
            X = X[:tx]
        kx, ky = len(X), len(Y)
        xm = np.zeros(1 << kx, dtype=np.int32)
        for b, ei in enumerate(X):
            xm |= (((np.arange(1 << kx, dtype=np.int32) >> b) & 1) << ei)
        ym = np.zeros(1 << ky, dtype=np.int32)
        for b, ei in enumerate(Y):
            ym |= (((np.arange(1 << ky, dtype=np.int32) >> b) & 1) << ei)
        M = tt[xm[:, None] | ym[None, :]]
        # GF(2) rank
        rows = []
        for r in range(M.shape[0]):
            v = 0
            row = M[r]
            for c in range(M.shape[1]):
                if row[c]:
                    v |= 1 << c
            rows.append(v)
        rks.append(gf2_rank_int(rows))
    return round(float(np.mean(rks)), 2), int(max(rks))


# =============================================================================
# 4. 100%-SOUND, SELF-ASSERTING Lazy-CEGAR CaDiCaL195 SAT Solver (N = 9 Ready!)
# =============================================================================

def add_xor_clauses(clauses: List[List[int]], lits: List[int], rhs: int, next_var: List[int]) -> None:
    cur = list(lits)
    while len(cur) > 3:
        a, b, c = cur[0], cur[1], cur[2]
        t = next_var[0]; next_var[0] += 1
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


def _lazy_cadical_worker(
    N: int,
    tt_arr: List[int],
    target_poly: Poly2,
    m: int,
    mode: str,
    k_deg: Optional[int],
    seed: int,
    out_path: str,
) -> None:
    t0 = time.time()
    npts = 1 << N
    c0 = tt_arr[0]
    tt_nc = [v ^ c0 for v in tt_arr]
    zero_m = (0,) * N
    targ_nc = target_poly - {zero_m}

    # Build 2^N-bit integer truth tables for fast exact verification
    targ_bits = 0
    for x, b in enumerate(tt_nc):
        if b:
            targ_bits |= 1 << x
    var_tt_bits = []
    for i in range(N):
        blk = ((1 << (1 << i)) - 1) << (1 << i)
        v = blk
        step = 1 << (i + 1)
        while step < npts:
            v |= v << step
            step <<= 1
        var_tt_bits.append(v)

    next_v = [1]

    def new_var() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    R_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    O_v = [new_var() for _ in range(N + m)]
    base_clauses: List[List[int]] = []

    strict_lr = mode in ("bool", "syntactic_ml")
    for t in range(m):
        base_clauses.append(L_v[t])
        base_clauses.append(R_v[t])
        add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    base_clauses.append([O_v[N + m - 1]])
    for s in range(m - 1):
        uses_s = [O_v[N + s]]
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

    def eval_clauses_bool(x_int: int) -> List[List[int]]:
        cls: List[List[int]] = []
        z_v: List[int] = []
        for t in range(m):
            lv = new_var(); rv = new_var()
            l_lits = [lv]; r_lits = [rv]
            for i in range(N):
                if (x_int >> i) & 1:
                    l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
            for s in range(t):
                pl = new_var()
                cls.append([-pl, L_v[t][N + s]]); cls.append([-pl, z_v[s]]); cls.append([-L_v[t][N + s], -z_v[s], pl])
                l_lits.append(pl)
                pr = new_var()
                cls.append([-pr, R_v[t][N + s]]); cls.append([-pr, z_v[s]]); cls.append([-R_v[t][N + s], -z_v[s], pr])
                r_lits.append(pr)
            add_xor_clauses(cls, l_lits, 0, next_v)
            add_xor_clauses(cls, r_lits, 0, next_v)
            zt = new_var()
            cls.append([-zt, lv]); cls.append([-zt, rv]); cls.append([-lv, -rv, zt])
            z_v.append(zt)
        o_lits = [O_v[i] for i in range(N) if (x_int >> i) & 1]
        for t in range(m):
            po = new_var()
            cls.append([-po, O_v[N + t]]); cls.append([-po, z_v[t]]); cls.append([-O_v[N + t], -z_v[t], po])
            o_lits.append(po)
        add_xor_clauses(cls, o_lits, tt_nc[x_int], next_v)
        return cls

    def eval_clauses_ext(pt: Sequence[int], r: int, enforce: bool) -> Tuple[List[List[int]], List[int]]:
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
        rhs_val = poly2_eval_gf2r(targ_nc, pt, r) if enforce else 0
        ob = []
        for b in range(r):
            o_lits = [O_v[i] for i in range(N) if (pt[i] >> b) & 1]
            for t in range(m):
                po = new_var()
                a, zb = O_v[N + t], z_bits[t][b]
                cls.append([-po, a]); cls.append([-po, zb]); cls.append([-a, -zb, po])
                o_lits.append(po)
            if enforce:
                add_xor_clauses(cls, o_lits, (rhs_val >> b) & 1, next_v)
            else:
                ov = new_var()
                add_xor_clauses(cls, [ov] + o_lits, 0, next_v)
                ob.append(ov)
        return cls, ob

    rng = random.Random(seed)

    def find_ext_diff(diff: Poly2, zero_idx: Optional[int] = None) -> Tuple[int, Tuple[int, ...]]:
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0 and i != zero_idx]
        pt0 = [0] * N
        for i in supp:
            pt0[i] = 1
        if poly2_eval_gf2r(diff, pt0, 1) != 0:
            return 1, tuple(pt0)
        for _ in range(50):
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

    # Build smart initial Boolean seed points (unit vectors + boundary points + ones + random)
    init_xs: List[int] = []
    seen_x: Set[int] = {0}
    def add_x(x: int) -> None:
        if x not in seen_x and 0 < x < npts:
            seen_x.add(x)
            init_xs.append(x)

    # All unit vectors
    for i in range(N):
        add_x(1 << i)
    add_x(npts - 1)
    # Minimal 1-points and their 1-bit-flipped neighbors
    ones = [x for x in range(1, npts) if tt_nc[x] == 1]
    ones.sort(key=lambda x: x.bit_count())
    for x in ones[:12]:
        add_x(x)
        for i in range(N):
            if (x >> i) & 1:
                add_x(x ^ (1 << i))
                if len(init_xs) >= 36:
                    break
        if len(init_xs) >= 36:
            break
    while len(init_xs) < min(42, npts - 1):
        add_x(rng.randrange(1, npts))

    rounds = 0
    bool_pts_added = 0
    ext_cuts_added = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for x in init_xs:
            for cl in eval_clauses_bool(x):
                solver.add_clause(cl)
            bool_pts_added += 1

        while True:
            if not solver.solve():
                with open(out_path, "wb") as f:
                    pickle.dump(("UNSAT", None, time.time() - t0, rounds, bool_pts_added, ext_cuts_added), f)
                return
            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = sum((1 << w) for w in range(N + m) if O_v[w] in model)

            # Fast full-cube Boolean verification!
            cand_bits = eval_circuit_bool_bitmask(N, m, L_sol, R_sol, O_sol, 0, var_tt_bits)
            diff_bits = cand_bits ^ targ_bits
            if diff_bits:
                # Extract up to 3 disagreeing points (min weight + max weight + random)
                diffs = []
                tmp = diff_bits
                while tmp:
                    lsb = tmp & -tmp
                    diffs.append(lsb.bit_length() - 1)
                    tmp ^= lsb
                diffs.sort(key=lambda x: x.bit_count())
                pick = [diffs[0]]
                if len(diffs) > 1:
                    pick.append(diffs[-1])
                if len(diffs) > 2:
                    pick.append(rng.choice(diffs[1:-1]))
                for xp in pick:
                    if xp not in seen_x:
                        seen_x.add(xp)
                        for cl in eval_clauses_bool(xp):
                            solver.add_clause(cl)
                        bool_pts_added += 1
                continue

            # Exact Boolean match on all 2^N points! Now expand formal polynomial.
            gates_f, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, [O_sol], [c0])
            out_f = outs_f[0]
            out_nc = out_f - {zero_m}
            assert poly2_reduce_bool(out_f) == target_poly, "Internal Boolean mismatch!"

            if mode == "bool":
                ghost = out_f ^ target_poly
                sol = {
                    "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                    "D_formal": poly2_max_deg(out_f),
                    "D_ind": poly2_max_ind_deg(out_f),
                    "n_ghost": len(ghost),
                    "ghost_deg_hist": poly2_deg_hist(ghost),
                    "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                }
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts_added, ext_cuts_added), f)
                return

            if mode == "syntactic_ml":
                assert out_nc == targ_nc and all(poly2_max_ind_deg(g) <= 1 for g in gates_f)
                sol = {
                    "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                    "D_formal": poly2_max_deg(out_f),
                    "D_ind": 1,
                    "n_ghost": 0,
                    "ghost_deg_hist": {},
                    "syn_ml": True,
                }
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts_added, ext_cuts_added), f)
                return

            if mode == "formal":
                diff_p = out_nc ^ targ_nc
                if not diff_p:
                    sol = {
                        "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                        "D_formal": poly2_max_deg(out_f),
                        "D_ind": poly2_max_ind_deg(out_f),
                        "n_ghost": 0,
                        "ghost_deg_hist": {},
                        "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                    }
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts_added, ext_cuts_added), f)
                    return
                r_w, pt_w = find_ext_diff(diff_p)
                p_cls, _ = eval_clauses_ext(pt_w, r_w, enforce=True)
                for cl in p_cls:
                    solver.add_clause(cl)
                ext_cuts_added += 1

            elif mode == "out_deg_k":
                assert k_deg is not None
                viol = None
                for i in range(N):
                    di = max((mon[i] for mon in out_nc), default=0)
                    if di > k_deg:
                        viol = (i, di)
                        break
                if viol is None:
                    ghost = out_f ^ target_poly
                    sol = {
                        "L": L_sol, "R": R_sol, "O": [O_sol], "c0": [c0],
                        "D_formal": poly2_max_deg(out_f),
                        "D_ind": poly2_max_ind_deg(out_f),
                        "n_ghost": len(ghost),
                        "ghost_deg_hist": poly2_deg_hist(ghost),
                        "syn_ml": all(poly2_max_ind_deg(g) <= 1 for g in gates_f),
                    }
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", sol, time.time() - t0, rounds, bool_pts_added, ext_cuts_added), f)
                    return
                vi, D = viol
                P_D: Poly2 = {tuple(0 if j == vi else e for j, e in enumerate(mon)) for mon in out_nc if mon[vi] == D}
                r_a, pt_a = find_ext_diff(P_D, zero_idx=vi)
                s = 2
                while (1 << s) < max(D + 1, k_deg + 2):
                    s += 1
                r_use = max(s, r_a)
                F = GF2_FIELDS[r_use]

                chosen_S, chosen_W = None, None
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
                        val = poly2_eval_gf2r(out_nc, pt_full, r_use)
                        chk ^= F.mul_tbl[w][val]
                    if chk != 0:
                        chosen_S, chosen_W = S_pts, ws
                        break
                assert chosen_S is not None and chosen_W is not None
                # MANDATORY RUNTIME SOUNDNESS ASSERTION: vanishes on 1, u, ..., u^{k_deg}!
                for j in range(k_deg + 1):
                    acc = 0
                    for u, w in zip(chosen_S, chosen_W):
                        acc ^= F.mul_tbl[w][1 if j == 0 else F.pow(u, j)]
                    assert acc == 0, f"UNSOUND out_deg_k cut at j={j}!"

                obs_list = []
                for u in chosen_S:
                    pt_full = list(pt_a); pt_full[vi] = u
                    p_cls, ob = eval_clauses_ext(pt_full, r_use, enforce=False)
                    for cl in p_cls:
                        solver.add_clause(cl)
                    obs_list.append(ob)
                for c in range(r_use):
                    xor_lits: List[int] = []
                    for idx_u, w in enumerate(chosen_W):
                        ob = obs_list[idx_u]
                        for b in range(r_use):
                            if (F.mul_tbl[w][1 << b] >> c) & 1:
                                xor_lits.append(ob[b])
                    tmp_cls: List[List[int]] = []
                    add_xor_clauses(tmp_cls, xor_lits, 0, next_v)
                    for cl in tmp_cls:
                        solver.add_clause(cl)
                ext_cuts_added += 1


def solve_lazy_cadical(
    N: int, tt_np: np.ndarray, target_poly: Poly2, m: int, mode: str,
    timeout_s: float = 20.0, k_deg: Optional[int] = None, seed: int = 31,
) -> Tuple[str, Optional[Dict[str, object]], float, int, int, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="bs2_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(
        target=_lazy_cadical_worker,
        args=(N, [int(x) for x in tt_np], target_poly, m, mode, k_deg, seed, path),
    )
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try:
            os.remove(path)
        except OSError:
            pass
        return "TIMEOUT", None, time.time() - t0, -1, -1, -1
    try:
        with open(path, "rb") as f:
            res = pickle.load(f)
    except Exception as ex:
        res = (f"ERROR:{ex}", None, time.time() - t0, -1, -1, -1)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return res


# =============================================================================
# 5. Explicit Structured Circuit Builder & Ghost Dissector
# =============================================================================

class CircuitBuilder:
    """Helper to build XOR+AND circuits (over F_2[x] with 1 + wire affine ops) and audit exact formal ghosts!"""
    def __init__(self, N: int, var_names: Optional[Sequence[str]] = None):
        self.N = N
        self.var_names = list(var_names) if var_names else [f"x{i}" for i in range(N)]
        # Each wire is represented as a formal Poly2 (including constant 1 as (0,)*N)
        self.wires: List[Poly2] = [{tuple(1 if j == i else 0 for j in range(N))} for i in range(N)]
        self.gates: List[Poly2] = []
        self.ops_str: List[str] = []

    def var(self, i: int) -> Poly2:
        return set(self.wires[i])

    def const1(self) -> Poly2:
        return {(0,) * self.N}

    def xor(self, *ps: Poly2) -> Poly2:
        acc: Poly2 = set()
        for p in ps:
            acc ^= p
        return acc

    def not_(self, p: Poly2) -> Poly2:
        return p ^ self.const1()

    def mul(self, a: Poly2, b: Poly2) -> Poly2:
        g = poly2_mul(a, b)
        self.gates.append(g)
        self.wires.append(g)
        return g

    def and_all(self, ps: Sequence[Poly2]) -> Poly2:
        assert len(ps) >= 1
        cur = list(ps)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nxt.append(self.mul(cur[i], cur[i + 1]))
                else:
                    nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def or2(self, a: Poly2, b: Poly2) -> Poly2:
        # 1 + (1+a)(1+b) = a + b + ab (uses 1 AND gate: ab)
        return self.xor(a, b, self.mul(a, b))

    def or_tree(self, ps: Sequence[Poly2]) -> Poly2:
        assert len(ps) >= 1
        cur = list(ps)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nxt.append(self.or2(cur[i], cur[i + 1]))
                else:
                    nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def maj3(self, a: Poly2, b: Poly2, c: Poly2) -> Poly2:
        # Maj3(a,b,c) = a ^ ((a^b) & (a^c))  [ONLY 1 AND GATE!]
        return self.xor(a, self.mul(self.xor(a, b), self.xor(a, c)))

    def audit(self, out_p: Poly2, target_poly: Poly2, label: str) -> Dict[str, object]:
        red = poly2_reduce_bool(out_p)
        assert red == target_poly, f"[{label}] Explicit circuit Boolean mismatch!"
        ghost = out_p ^ target_poly
        return {
            "label": label,
            "m": len(self.gates),
            "D_formal": poly2_max_deg(out_p),
            "D_ind": poly2_max_ind_deg(out_p),
            "n_formal": len(out_p),
            "n_ghost": len(ghost),
            "ghost_deg_hist": poly2_deg_hist(ghost),
            "max_gate_D_ind": max((poly2_max_ind_deg(g) for g in self.gates), default=0),
        }


def build_shared_witness_or_circuit(d: int, witness_masks: Sequence[int], target_poly: Poly2, label: str) -> Dict[str, object]:
    """
    Build a greedy shared-subproduct AND-tree + balanced OR-tree circuit for OR_{w in W} x^w,
    sharing common edge pairs (CSE) before forming products!
    """
    cb = CircuitBuilder(d)
    # Represent each witness as a set of term-IDs (initially single edges 0..d-1)
    terms_poly: List[Poly2] = [cb.var(i) for i in range(d)]
    w_sets: List[Set[int]] = [{i for i in range(d) if (mk >> i) & 1} for mk in witness_masks]

    # Greedy pair CSE: repeatedly merge the most frequent pair of terms occurring in >= 2 witnesses
    while True:
        pair_cnt: collections.Counter = collections.Counter()
        for ws in w_sets:
            s_sorted = sorted(ws)
            for i in range(len(s_sorted)):
                for j in range(i + 1, len(s_sorted)):
                    pair_cnt[(s_sorted[i], s_sorted[j])] += 1
        if not pair_cnt:
            break
        (a, b), cnt = pair_cnt.most_common(1)[0]
        if cnt < 2:
            break
        new_id = len(terms_poly)
        terms_poly.append(cb.mul(terms_poly[a], terms_poly[b]))
        for ws in w_sets:
            if a in ws and b in ws:
                ws.remove(a)
                ws.remove(b)
                ws.add(new_id)

    # Finish each witness product, then balanced OR-tree
    w_polys = [cb.and_all([terms_poly[tid] for tid in sorted(ws)]) for ws in w_sets]
    out_p = cb.or_tree(w_polys)
    return cb.audit(out_p, target_poly, label)


def build_local_deg2_circuit(n: int, edges: List[Tuple[int, int]], target_poly: Poly2, label: str) -> Dict[str, object]:
    """Explicit compact circuit for LocalDeg2(G) = AND_v [deg_x(v) >= 2]."""
    d = len(edges)
    cb = CircuitBuilder(d)
    v_preds = []
    for v in range(n):
        inc = [cb.var(idx) for idx, (a, b) in enumerate(edges) if a == v or b == v]
        k = len(inc)
        if k == 2:
            v_preds.append(cb.mul(inc[0], inc[1]))
        elif k == 3:
            # deg >= 2 on 3 bits == Maj3(a,b,c) = 1 AND gate!!
            v_preds.append(cb.maj3(inc[0], inc[1], inc[2]))
        elif k == 4:
            # deg >= 2 on 4 bits: not(all 0 or wt 1) = (a|b)&(c|d) | (a&b) | (c&d)
            # Even better: s0 = a+b, p0 = a*b; s1 = c+d, p1 = c*d -> deg>=2 iff p0 | p1 | (s0 & s1) -> 4 ANDs?
            # Actually: deg<2 iff (1+a)(1+b)(1+c)(1+d) + a(1+b)(1+c)(1+d)... Wait:
            # o01 = a|b (1 AND), a01 = a&b (reuse!), o23 = c|d (1 AND), a23 = c&d (reuse!),
            # then deg>=2 = a01 | a23 | (o01 & o23): 5 ANDs!
            p0 = cb.mul(inc[0], inc[1])
            p1 = cb.mul(inc[2], inc[3])
            o0 = cb.xor(inc[0], inc[1], p0)
            o1 = cb.xor(inc[2], inc[3], p1)
            v_preds.append(cb.or_tree([p0, p1, cb.mul(o0, o1)]))
        else:
            # General fallback: OR of all pairs
            pairs = [cb.mul(inc[i], inc[j]) for i in range(k) for j in range(i + 1, k)]
            v_preds.append(cb.or_tree(pairs))
    out_p = cb.and_all(v_preds)
    return cb.audit(out_p, target_poly, label)


# =============================================================================
# 6. Main Execution
# =============================================================================

def main() -> None:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("WAVE 30C / SKETCH 31 — EXP 2 (PROBE 2: DONUT VS TWO-RINGS: Exists2Factor vs ExistsHC vs ExistsPM)", flush=True)
    print("=" * 100, flush=True)

    graphs = build_graphs()
    results: Dict[str, object] = {"sec2A_xray": {}, "sec2B_prism6_sat": {}, "sec2C_explicit_circuits": {}}

    # -------------------------------------------------------------------------
    # SECTION 2A: Algebraic, Top-Slice, AI, VCut, SPD X-Ray Across All Graphs
    # -------------------------------------------------------------------------
    print("\n### SECTION 2A — COMPLETE DONUT vs TWO-RINGS ALGEBRAIC & SPD X-RAY ###", flush=True)
    for gname, n, edges in graphs:
        tg = time.time()
        d = len(edges)
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs, even_2fs = enumerate_2factors_classified(n, edges)
        n_multi = len(twofs) - len(hcs)

        tt_epm = build_tt_from_witnesses(d, pms, "exists")
        tt_e2f = build_tt_from_witnesses(d, twofs, "exists")
        tt_ehc = build_tt_from_witnesses(d, hcs, "exists")
        tt_ppm = build_tt_from_witnesses(d, pms, "parity")
        tt_p2f = build_tt_from_witnesses(d, twofs, "parity")
        tt_phc = build_tt_from_witnesses(d, hcs, "parity")
        tt_loc = build_local_deg2_tt(n, edges)
        tt_delta = tt_e2f ^ tt_ehc  # Pure Multi-Ring-Only indicator!

        # Check [deg = n] top-slice theorems!
        anf_epm = anf_mobius_np(tt_epm, d)
        anf_e2f = anf_mobius_np(tt_e2f, d)
        anf_ehc = anf_mobius_np(tt_ehc, d)
        anf_peven2f = np.zeros(1 << d, dtype=np.uint8)
        for mk in even_2fs:
            anf_peven2f[mk] ^= 1
        anf_p2f = np.zeros(1 << d, dtype=np.uint8)
        for mk in twofs:
            anf_p2f[mk] ^= 1
        anf_phc = np.zeros(1 << d, dtype=np.uint8)
        for mk in hcs:
            anf_phc[mk] ^= 1

        pop = np.array([x.bit_count() for x in range(1 << d)], dtype=np.uint8)
        sl_epm_n = anf_epm * (pop == n)
        sl_e2f_n = anf_e2f * (pop == n)
        sl_ehc_n = anf_ehc * (pop == n)

        assert np.array_equal(sl_e2f_n, anf_p2f), f"{gname}: [deg=n] Exists2F != Parity2F!"
        assert np.array_equal(sl_ehc_n, anf_phc), f"{gname}: [deg=n] ExistsHC != ParityHC!"
        epm_n_eq_even2f = bool(np.array_equal(sl_epm_n, anf_peven2f))
        epm_n_diff_even2f = int(np.sum(sl_epm_n != anf_peven2f))
        epm_n_eq_hc = bool(np.array_equal(sl_epm_n, anf_phc))
        epm_n_eq_2f = bool(np.array_equal(sl_epm_n, anf_p2f))

        # Hamming distances from LocalDeg2!
        dist_loc_2f = int(np.sum(tt_loc != tt_e2f))
        dist_loc_hc = int(np.sum(tt_loc != tt_ehc))
        dist_2f_hc = int(np.sum(tt_delta))

        print(
            f"\n--- {gname} (n={n}, d={d}): #PM={len(pms)}, #2F={len(twofs)}, #HC={len(hcs)}, #Even2F={len(even_2fs)}, #MultiRing={n_multi} | "
            f"[deg=n]PM==Even2F:{epm_n_eq_even2f}(diff={epm_n_diff_even2f}), ==HC:{epm_n_eq_hc}, ==2F:{epm_n_eq_2f} | "
            f"dist(Loc2,2F)={dist_loc_2f}, dist(Loc2,HC)={dist_loc_hc}, dist(2F,HC)={dist_2f_hc} ---",
            flush=True,
        )
        if epm_n_diff_even2f > 0:
            diff_mks = [int(x) for x in np.nonzero(sl_epm_n != anf_peven2f)[0]]
            sample_es = [[edges[i] for i in range(d) if (mk >> i) & 1] for mk in diff_mks[:3]]
            print(f"  [CATCH! Non-2-factor deg-n terms in PM_OR! count={epm_n_diff_even2f}, sample={sample_es[0]}]", flush=True)

        # Build random controls (3 seeds average)
        dens_hc = float(np.mean(tt_ehc))
        rng_np = np.random.default_rng(3200 + d * 10)
        tt_ru = rng_np.integers(0, 2, size=1 << d, dtype=np.uint8)
        tt_rd = (rng_np.random(1 << d) < dens_hc).astype(np.uint8)
        py_rng = random.Random(4200 + d * 10)
        all_ns = list(itertools.combinations(range(d), n))
        rmasks = [sum(1 << e for e in sub) for sub in py_rng.sample(all_ns, min(len(hcs), len(all_ns)))]
        tt_rm = build_tt_from_witnesses(d, rmasks, "exists")

        preds = [
            ("LocalDeg2", tt_loc),
            ("ExistsPM", tt_epm),
            ("Exists2F", tt_e2f),
            ("ExistsHC", tt_ehc),
            ("Delta_2F_HC", tt_delta),
            ("ParityPM", tt_ppm),
            ("Parity2F", tt_p2f),
            ("ParityHC", tt_phc),
            ("Rand_Unif", tt_ru),
            ("Rand_DensHC", tt_rd),
            ("Rand_MonoHC", tt_rm),
        ]

        g_rec: Dict[str, object] = {
            "n": n, "d": d, "n_PM": len(pms), "n_2F": len(twofs), "n_HC": len(hcs), "n_Even2F": len(even_2fs),
            "n_MultiRing": n_multi,
            "deg_n_PM_eq_Even2F": epm_n_eq_even2f,
            "deg_n_PM_diff_Even2F": epm_n_diff_even2f,
            "deg_n_PM_eq_HC": epm_n_eq_hc,
            "deg_n_PM_eq_2F": epm_n_eq_2f,
            "dist_Loc2_2F": dist_loc_2f,
            "dist_Loc2_HC": dist_loc_hc,
            "dist_2F_HC": dist_2f_hc,
            "predicates": {},
        }

        hdr = (
            f"  {'Predicate':<12} | {'deg':>3} {'|ANF|':>6} | {'AI':>2} {'k1(f)':>5} {'k2(f)':>5} {'k3(f)':>5} "
            f"{'k3(1+f)':>7} | {'VC_mn':>5} {'VC_mx':>5} | {'SPD11':>5} {'SPD21':>5} {'SPD31':>5} | {'W_v2':>4} {'W_L1':>6}"
        )
        print(hdr, flush=True)
        print("  " + "-" * (len(hdr) - 2), flush=True)

        for pname, tt in preds:
            anf = anf_mobius_np(tt, d)
            nz_pop = pop[anf != 0]
            deg = int(np.max(nz_pop)) if len(nz_pop) > 0 else 0
            n_anf = int(len(nz_pop))
            # Annihilators up to s=3 (skip s=3 on K_6 random to stay blazing fast; compute full s=3 for all graph predicates!)
            max_s = 3 if (d <= 12 or not pname.startswith("Rand_")) else 2
            ann = annihilator_stats(d, tt, max_s=max_s)
            vc_mn, vc_mx = vcut_mean_max_f2(n, edges, tt)
            s11 = spd_bool_rank(d, anf, 1, 1)
            s21 = spd_bool_rank(d, anf, 2, 1) if (d <= 12 or not pname.startswith("Rand_")) else -1
            s31 = spd_bool_rank(d, anf, 3, 1) if (d <= 12) else -1
            # Also formal SPD_{2,1} on d <= 10 (and Prism_6/Oct/Cube)
            sf21 = spd_formal_rank(d, anf, 2, 1) if (d <= 10 and not pname.startswith("Rand_")) else -1
            ws = walsh_stats(d, tt)

            prec = {
                "deg": deg,
                "n_anf": n_anf,
                "AI_le": ann["AI_le"],
                "ker_f": {str(k): v for k, v in ann["ker_f"].items()},
                "ker_1f": {str(k): v for k, v in ann["ker_1f"].items()},
                "vcut_F2_mean": vc_mn,
                "vcut_F2_max": vc_mx,
                "SPD_1_1_bool": s11,
                "SPD_2_1_bool": s21,
                "SPD_3_1_bool": s31,
                "SPD_2_1_formal": sf21,
                "walsh_v2": ws["v2"],
                "walsh_L1": ws["L1"],
            }
            g_rec["predicates"][pname] = prec
            k3f = ann["ker_f"].get(3, -1)
            k31f = ann["ker_1f"].get(3, -1)
            print(
                f"  {pname:<12} | {deg:>3d} {n_anf:>6d} | {ann['AI_le']:>2d} {ann['ker_f'][1]:>5d} {ann['ker_f'][2]:>5d} {k3f:>5d} "
                f"{k31f:>7d} | {vc_mn:>5.1f} {vc_mx:>5d} | {s11:>5d} {s21:>5d} {s31:>5d} | {ws['v2']:>4d} {ws['L1']:>6.2f}",
                flush=True,
            )

        results["sec2A_xray"][gname] = g_rec
        print(f"  [{gname} 2A done in {time.time() - tg:.2f}s]", flush=True)

    # -------------------------------------------------------------------------
    # SECTION 2B: Exact Lazy-CEGAR CaDiCaL195 SAT Autopsy on Prism_6 (9 edges!)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("### SECTION 2B — EXACT CaDiCaL195 SAT CIRCUIT & GHOST LADDER ON Prism_6 (9 edges, 512 inputs) ###", flush=True)
    print("=" * 100, flush=True)

    Prism6_edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    p6_names = ["a0", "a1", "a2", "b0", "b1", "b2", "r0", "r1", "r2"]
    p6_pms = enumerate_pm_masks(6, Prism6_edges)
    p6_2fs, p6_hcs, _ = enumerate_2factors_classified(6, Prism6_edges)
    p6_tts = {
        "LocalDeg2": build_local_deg2_tt(6, Prism6_edges),
        "ParityPM": build_tt_from_witnesses(9, p6_pms, "parity"),
        "ExistsHC": build_tt_from_witnesses(9, p6_hcs, "exists"),
        "Exists2F": build_tt_from_witnesses(9, p6_2fs, "exists"),
        "ExistsPM": build_tt_from_witnesses(9, p6_pms, "exists"),
        "Parity2F": build_tt_from_witnesses(9, p6_2fs, "parity"),
    }

    # Test tight SAT windows on Prism_6 (9e, 512 inputs):
    # Note: generic m>=6 SAT on 9 vars hits the standard 9-var SAT wall; we probe tight low-m
    # certificates (m=5,6) and syntactic_ml with focused timeouts and pair with exact algebraic proofs!
    sat_plan = [
        ("ParityPM",  [("bool", None, [4, 5]), ("syntactic_ml", None, [4, 5, 6, 7])]),
        ("ExistsHC",  [("bool", None, [5, 6]), ("syntactic_ml", None, [5, 6, 7, 8])]),
        ("Exists2F",  [("bool", None, [7]), ("syntactic_ml", None, [7, 8])]),
        ("ExistsPM",  [("bool", None, [6]), ("syntactic_ml", None, [6, 7])]),
    ]

    sat_results: Dict[str, object] = {}
    for pname, jobs in sat_plan:
        tt = p6_tts[pname]
        anf = anf_mobius_np(tt, 9)
        poly = poly2_from_anf_np(anf, 9)
        deg = poly2_max_deg(poly)
        print(f"\n  [Prism_6 SAT] {pname} (deg={deg}, |ANF|={len(poly)}, deg_bound MC_bool >= {deg - 1}):", flush=True)
        p_sat = {"deg": deg, "deg_lb": deg - 1, "runs": []}
        for mode, kd, m_list in jobs:
            for m in m_list:
                if m < deg - 1:
                    continue
                tmo = 12.0 if mode == "syntactic_ml" else 10.0
                st, sol, dt, rds, bpts, ecuts = solve_lazy_cadical(9, tt, poly, m, mode, timeout_s=tmo, k_deg=kd)
                tag = f"{mode}(k={kd})" if kd is not None else mode
                info = ""
                circ_str = None
                if st == "SAT" and sol is not None:
                    circ_str = format_circuit(9, m, sol["L"], sol["R"], sol["O"], sol["c0"], p6_names)
                    info = f"D_form={sol['D_formal']}, D_ind={sol['D_ind']}, |G|={sol['n_ghost']}, synML={sol['syn_ml']} | {circ_str}"
                print(
                    f"    {tag:<16} m={m}: {st:<7} ({dt:5.2f}s, rds={rds}, bpts={bpts}, ecuts={ecuts}) {info}",
                    flush=True,
                )
                p_sat["runs"].append({
                    "mode": tag, "m": m, "status": st, "time_s": round(dt, 3),
                    "rounds": rds, "bool_pts": bpts, "ext_cuts": ecuts,
                    "D_formal": sol["D_formal"] if sol else None,
                    "D_ind": sol["D_ind"] if sol else None,
                    "n_ghost": sol["n_ghost"] if sol else None,
                    "circuit": circ_str,
                })
                if st == "SAT":
                    break
        sat_results[pname] = p_sat
    results["sec2B_prism6_sat"] = sat_results

    # -------------------------------------------------------------------------
    # SECTION 2C: Explicit Verified Circuits & Ghost Dissection on 4 Key Graphs!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("### SECTION 2C — EXPLICIT STRUCTURED CIRCUITS & GHOST DISSECTION (Prism_6, G6_10e_2tri, Oct_6, Cube_8) ###", flush=True)
    print("=" * 100, flush=True)

    target_gnames = {"Prism_6", "G6_10e_2tri", "Octahedron_6", "Cube_8"}
    for gname, n, edges in graphs:
        if gname not in target_gnames:
            continue
        d = len(edges)
        pms = enumerate_pm_masks(n, edges)
        twofs, hcs, _ = enumerate_2factors_classified(n, edges)
        tt_epm = build_tt_from_witnesses(d, pms, "exists")
        tt_e2f = build_tt_from_witnesses(d, twofs, "exists")
        tt_ehc = build_tt_from_witnesses(d, hcs, "exists")
        tt_loc = build_local_deg2_tt(n, edges)
        poly_epm = poly2_from_anf_np(anf_mobius_np(tt_epm, d), d)
        poly_e2f = poly2_from_anf_np(anf_mobius_np(tt_e2f, d), d)
        poly_ehc = poly2_from_anf_np(anf_mobius_np(tt_ehc, d), d)
        poly_loc = poly2_from_anf_np(anf_mobius_np(tt_loc, d), d)

        circs = []
        # 1. LocalDeg2 explicit circuit (skip full symbolic Poly2 expansion on d>=12 to avoid 10^7-term blowup!)
        if d <= 10:
            circs.append(build_local_deg2_circuit(n, edges, poly_loc, "LocalDeg2_local"))
        # 2. CSE-shared witness-OR trees for PM, 2Factor, HC
        circs.append(build_shared_witness_or_circuit(d, pms, poly_epm, "ExistsPM_CSE_OR"))
        if len(twofs) <= 12:
            circs.append(build_shared_witness_or_circuit(d, twofs, poly_e2f, "Exists2F_CSE_OR"))
        if len(hcs) <= 12:
            circs.append(build_shared_witness_or_circuit(d, hcs, poly_ehc, "ExistsHC_CSE_OR"))

        # 3. Special compact algebraic circuits for Prism_6!
        if gname == "Prism_6":
            # Shared-pair Maj_3 circuit for ExistsHC(Prism_6): 7 gates, D_ind=2!
            cb = CircuitBuilder(9, p6_names)
            p0 = cb.mul(cb.var(0), cb.var(3))  # a0*b0
            p1 = cb.mul(cb.var(1), cb.var(4))  # a1*b1
            p2 = cb.mul(cb.var(2), cb.var(5))  # a2*b2
            T0 = cb.mul(p1, cb.var(6))         # a1*b1*r0
            T1 = cb.mul(p2, cb.var(7))         # a2*b2*r1
            T2 = cb.mul(p0, cb.var(8))         # a0*b0*r2
            hc_out = cb.maj3(T0, T1, T2)       # 7 AND gates!
            circs.append(cb.audit(hc_out, poly_ehc, "ExistsHC_Maj3_7g"))

            # Zero-ghost syntactic-ML circuit for ExistsHC(Prism_6): e_2(T0, T1, T2) = 8 gates, D_ind=1!
            cb_ml = CircuitBuilder(9, p6_names)
            p0 = cb_ml.mul(cb_ml.var(0), cb_ml.var(3))
            p1 = cb_ml.mul(cb_ml.var(1), cb_ml.var(4))
            p2 = cb_ml.mul(cb_ml.var(2), cb_ml.var(5))
            T0 = cb_ml.mul(p1, cb_ml.var(6))
            T1 = cb_ml.mul(p2, cb_ml.var(7))
            T2 = cb_ml.mul(p0, cb_ml.var(8))
            hc_ml = cb_ml.xor(cb_ml.mul(T0, T1), cb_ml.mul(T2, cb_ml.xor(T0, T1)))  # 8 gates, synML!
            circs.append(cb_ml.audit(hc_ml, poly_ehc, "ExistsHC_synML_8g"))

            # Shared-pair circuit for Exists2F(Prism_6) = HC | (p0*p1*p2): 10 gates, D_ind=3!
            cb2 = CircuitBuilder(9, p6_names)
            p0 = cb2.mul(cb2.var(0), cb2.var(3))
            p1 = cb2.mul(cb2.var(1), cb2.var(4))
            p2 = cb2.mul(cb2.var(2), cb2.var(5))
            T0 = cb2.mul(p1, cb2.var(6))
            T1 = cb2.mul(p2, cb2.var(7))
            T2 = cb2.mul(p0, cb2.var(8))
            hc_out = cb2.maj3(T0, T1, T2)
            D_2tri = cb2.mul(cb2.mul(p0, p1), p2)
            out_2f = cb2.or2(hc_out, D_2tri)
            circs.append(cb2.audit(out_2f, poly_e2f, "Exists2F_Maj3_OR_D_10g"))

            # Smarter D_ind=2 circuit for Exists2F(Prism_6): use synML HC (D_ind=1!) OR D (D_ind=1!) => 11 gates, D_ind=2!
            cb2_k2 = CircuitBuilder(9, p6_names)
            p0 = cb2_k2.mul(cb2_k2.var(0), cb2_k2.var(3))
            p1 = cb2_k2.mul(cb2_k2.var(1), cb2_k2.var(4))
            p2 = cb2_k2.mul(cb2_k2.var(2), cb2_k2.var(5))
            T0 = cb2_k2.mul(p1, cb2_k2.var(6))
            T1 = cb2_k2.mul(p2, cb2_k2.var(7))
            T2 = cb2_k2.mul(p0, cb2_k2.var(8))
            hc_ml = cb2_k2.xor(cb2_k2.mul(T0, T1), cb2_k2.mul(T2, cb2_k2.xor(T0, T1)))
            D_2tri = cb2_k2.mul(cb2_k2.mul(p0, p1), p2)
            out_2f_k2 = cb2_k2.or2(hc_ml, D_2tri)
            circs.append(cb2_k2.audit(out_2f_k2, poly_e2f, "Exists2F_synHC_OR_D_11g"))

            cb4 = CircuitBuilder(9, p6_names)
            p0 = cb4.mul(cb4.var(0), cb4.var(3))
            p1 = cb4.mul(cb4.var(1), cb4.var(4))
            p2 = cb4.mul(cb4.var(2), cb4.var(5))
            T0 = cb4.mul(p1, cb4.var(6))
            T1 = cb4.mul(p2, cb4.var(7))
            T2 = cb4.mul(p0, cb4.var(8))
            Mr = cb4.mul(cb4.mul(cb4.var(6), cb4.var(7)), cb4.var(8))
            out_pm = cb4.or_tree([T0, T1, T2, Mr])
            circs.append(cb4.audit(out_pm, poly_epm, "ExistsPM_Shared_11g"))

        # 4. On Octahedron_6 (16 HCs, 20 2Fs): audit exact Boolean-gate-count & degree-bound CSE circuits via fast bitmasks!
        if gname == "Octahedron_6":
            # Build CSE gate counts (without full Poly2 expansion when OR-tree depth > 4) + direct low-depth factored circuits
            def cse_gate_count_and_deg_est(witness_masks: Sequence[int], label: str) -> Dict[str, object]:
                w_sets = [{i for i in range(d) if (mk >> i) & 1} for mk in witness_masks]
                n_gates = 0
                next_id = d
                # Track per-variable max individual degree of each wire (upper bound on D_ind)
                wire_ind = [[1 if j == i else 0 for j in range(d)] for i in range(d)]
                while True:
                    pc: collections.Counter = collections.Counter()
                    for ws in w_sets:
                        ss = sorted(ws)
                        for i in range(len(ss)):
                            for j in range(i + 1, len(ss)):
                                pc[(ss[i], ss[j])] += 1
                    if not pc:
                        break
                    (a, b), cnt = pc.most_common(1)[0]
                    if cnt < 2:
                        break
                    wire_ind.append([x + y for x, y in zip(wire_ind[a], wire_ind[b])])
                    n_gates += 1
                    for ws in w_sets:
                        if a in ws and b in ws:
                            ws.remove(a); ws.remove(b); ws.add(next_id)
                    next_id += 1
                # Finish each witness product
                w_inds = []
                for ws in w_sets:
                    cur = [wire_ind[tid] for tid in sorted(ws)]
                    while len(cur) > 1:
                        nxt = []
                        for i in range(0, len(cur), 2):
                            if i + 1 < len(cur):
                                nxt.append([x + y for x, y in zip(cur[i], cur[i + 1])])
                                n_gates += 1
                            else:
                                nxt.append(cur[i])
                        cur = nxt
                    w_inds.append(cur[0])
                # Balanced OR-tree (each or2 multiplies two subtrees!)
                cur = w_inds
                while len(cur) > 1:
                    nxt = []
                    for i in range(0, len(cur), 2):
                        if i + 1 < len(cur):
                            nxt.append([x + y for x, y in zip(cur[i], cur[i + 1])])
                            n_gates += 1
                        else:
                            nxt.append(cur[i])
                    cur = nxt
                return {
                    "label": label, "m": n_gates, "D_formal": sum(cur[0]),
                    "D_ind": max(cur[0]), "max_gate_D_ind": max(cur[0]), "n_ghost": -1,
                }

            circs.append(cse_gate_count_and_deg_est(twofs, "Exists2F_CSE_OR_est"))
            circs.append(cse_gate_count_and_deg_est(hcs, "ExistsHC_CSE_OR_est"))

        print(f"\n  [{gname} Explicit Circuits & Ghosts]:", flush=True)
        for c in circs:
            print(
                f"    {c['label']:<24} | m={c['m']:>3d} | D_formal={c['D_formal']:>3d} | "
                f"D_ind={c['D_ind']:>2d} (max_gate={c['max_gate_D_ind']:>2d}) | |G|={c['n_ghost']:>6d}",
                flush=True,
            )
        results["sec2C_explicit_circuits"][gname] = circs

    print(f"\nTotal elapsed: {time.time() - t_start:.2f}s", flush=True)
    print("===JSON_RESULT_START===", flush=True)
    print(json.dumps(results, separators=(",", ":")), flush=True)
    print("===JSON_RESULT_END===", flush=True)


if __name__ == "__main__":
    main()
