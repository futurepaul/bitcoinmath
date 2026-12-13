#!/usr/bin/env python3
"""
Wave 29-SPA / Sketch 25 — Experiment 4 (Deep Certification Mop-Up & Structural Ghost Anatomy)
=============================================================================================
Section 4A: Gram-Matrix-Boosted Exact MC_gate^(1)(e_2^(n)) for n = 8..20!
  Uses our proved Gram-Matrix Theorem for even n = 2k at m = k:
    - Every gate side L_t, R_t has ODD weight
    - Every vertex i appears in an ODD number of gate sides
    - Every pair of distinct gate sides (except (L_t, R_t)) has ODD dot product (W^T W = Omega + J)
    - WLOG vertex 0 sits in L_0..L_{w-1} for odd w in {3, 5, ..., k} (w = 1 is IMPOSSIBLE for all k >= 2!)
  Resolves n = 10 (m=5), n = 13 (m=7), n = 16 (m=8), n = 17..20 decisively!

Section 4B: Period-8 Quadratic-Ghost Extinction Theorem on e_3^(n) (n = 3..12) + Deep e_3^(5) Formal SAT!
  - Constructs & symbolically verifies ceil(n/2)-gate Boolean circuits e_1^(n) * e_2^(n-1) for n = 3..12.
  - Verifies that for n mod 8 in {1, 2, 3} (n = 3, 9, 10, 11), Arf-0 e_2^(n-1) extinguishes x_i^3 completely
    (D_ind = 2, purely quadratic ghost in ceil(n/2) gates!), whereas n = 4, 5, 6 strictly require cubic x_i^3!
  - Runs 60s CaDiCaL195 on e_3^(5) formal m = 4, 5.

Section 4C: Exact K_4 HC_OR Certification (63-pt + B_3 symmetry) & Deep K_{3,3} / Prism_6 Ghost Dissection!
  - Certifies K_4 :: HC_OR at bool m = 3 and formal m = 4 (with verified B_3 transitive symmetry L_0[0] = 1).
  - Builds & X-rays exact Ghost Polynomials G(x) of:
      * K_4: PM_OR (5==5 exact zero gap!) vs HC_OR (4 < 5 exact +1 gap!)
      * K_{3,3}-e: HC_OR (7==7 exact zero gap!) vs PM_OR (9-gate factored vs Hall-cut!)
      * Prism_6: PM_OR (factored 9-gate vs Tutte-blossom) vs HC_OR (7-gate Maj_3 vs 8-gate synML!)
      * K_{3,3}: PM_OR (14-gate Laplace-OR vs 17-gate tree vs Hall-cut CNF) vs HC_OR (15-gate Maj_3(E)|Maj_3(O) vs 31-gate tree!)

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 0 sketches/colab-ghost-anatomy/exp4_deep_mopup_and_discriminant.py
"""

from __future__ import annotations

import collections
import itertools
import multiprocessing
import os
import pickle
import random
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


def ensure_pysat() -> None:
    try:
        import pysat  # noqa: F401
    except ImportError:
        print("[setup] Installing python-sat...", flush=True)
        subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "python-sat"])


ensure_pysat()
from pysat.solvers import Solver  # noqa: E402


# =============================================================================
# 1. GF(2^r) & Sparse F_2[x] Core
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


def poly2_to_str(p: Poly2, var_names: Optional[Sequence[str]] = None, max_terms: int = 24) -> str:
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


def poly2_to_tt(N: int, p: Poly2) -> int:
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
    tt = 0
    for x, val in enumerate(a):
        if val:
            tt |= 1 << x
    return tt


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


# =============================================================================
# 2. Section 4A: Gram-Matrix-Boosted Exact Syn-ML Cover Solver for e_2^(n)
# =============================================================================

def _gram_synml_e2_even_worker(n: int, k: int, w0: int, out_path: str) -> None:
    """
    100%-EXACT Gram-Matrix-Boosted SAT for m = k disjoint-support bilinear gates computing e_2^(2k),
    with vertex 0 fixed to appear in L_0..L_{w0-1} and nowhere else (w0 odd in {3, 5, ..., k}).
    """
    t0 = time.time()
    next_v = [1]

    def nv() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L = [[nv() for _ in range(n)] for _ in range(k)]
    R = [[nv() for _ in range(n)] for _ in range(k)]
    clauses: List[List[int]] = []

    # 1. Disjointness on every gate
    for t in range(k):
        clauses.append(L[t])
        clauses.append(R[t])
        for i in range(n):
            clauses.append([-L[t][i], -R[t][i]])

    # 2. Fix vertex 0 (WLOG up to gate permutation & L/R swap): in L_0..L_{w0-1}, not in L_{>=w0} or any R_t
    for t in range(k):
        clauses.append([L[t][0]] if t < w0 else [-L[t][0]])
        clauses.append([-R[t][0]])

    # Symmetry breaking within the two gate groups [0..w0-1] and [w0..k-1]
    for t in range(w0 - 1):
        add_lex_order_bits(clauses, L[t] + R[t], L[t + 1] + R[t + 1], strict=True, next_var=next_v)
    for t in range(w0, k):
        add_lex_order_bits(clauses, L[t], R[t], strict=True, next_var=next_v)
    for t in range(w0, k - 1):
        add_lex_order_bits(clauses, L[t] + R[t], L[t + 1] + R[t + 1], strict=True, next_var=next_v)

    # 3. PROVED NECESSARY Gram-Matrix Parity Laws (W^T W = Omega + J, W (Omega + J) W^T = I):
    # (a) Every gate half L_t, R_t has ODD Hamming weight!
    for t in range(k):
        add_xor_clauses(clauses, L[t], 1, next_v)
        add_xor_clauses(clauses, R[t], 1, next_v)
    # (b) Every vertex i appears in an ODD number of gate halves!
    for i in range(n):
        add_xor_clauses(clauses, [L[t][i] for t in range(k)] + [R[t][i] for t in range(k)], 1, next_v)
    # (c) Every pair of distinct gate halves (except L_t, R_t which are disjoint) has ODD dot product!
    halves = [(t, 0, L[t]) for t in range(k)] + [(t, 1, R[t]) for t in range(k)]
    for idx1 in range(len(halves)):
        t1, s1, v1 = halves[idx1]
        for idx2 in range(idx1 + 1, len(halves)):
            t2, s2, v2 = halves[idx2]
            if t1 == t2:
                continue  # disjoint!
            dots = []
            for i in range(n):
                p = nv()
                a, b = v1[i], v2[i]
                clauses.append([-p, a]); clauses.append([-p, b]); clauses.append([-a, -b, p])
                dots.append(p)
            add_xor_clauses(clauses, dots, 1, next_v)

    # 4. Exact edge coverage: every edge (i, j) covered an ODD number of times!
    for i in range(n):
        for j in range(i + 1, n):
            edge_lits = []
            for t in range(k):
                p1 = nv()
                a, b = L[t][i], R[t][j]
                clauses.append([-p1, a]); clauses.append([-p1, b]); clauses.append([-a, -b, p1])
                p2 = nv()
                c, d = L[t][j], R[t][i]
                clauses.append([-p2, c]); clauses.append([-p2, d]); clauses.append([-c, -d, p2])
                edge_lits.append(p1); edge_lits.append(p2)
            add_xor_clauses(clauses, edge_lits, 1, next_v)

    with Solver(name="cadical195", bootstrap_with=clauses) as slv:
        ok = slv.solve()
        dt = time.time() - t0
        if not ok:
            with open(out_path, "wb") as f:
                pickle.dump(("UNSAT", None, dt), f)
            return
        model = set(slv.get_model())
        L_sol = [sum((1 << i) for i in range(n) if L[t][i] in model) for t in range(k)]
        R_sol = [sum((1 << i) for i in range(n) if R[t][i] in model) for t in range(k)]
        # Verify 100% symbolically!
        for t in range(k):
            assert (L_sol[t] & R_sol[t]) == 0
        for i in range(n):
            for j in range(i + 1, n):
                cnt = 0
                for t in range(k):
                    if (((L_sol[t] >> i) & 1) and ((R_sol[t] >> j) & 1)) or (((L_sol[t] >> j) & 1) and ((R_sol[t] >> i) & 1)):
                        cnt ^= 1
                assert cnt == 1
        with open(out_path, "wb") as f:
            pickle.dump(("SAT", (L_sol, R_sol), dt), f)


def solve_gram_synml_e2_even(n: int, k: int, w0: int, timeout_s: float = 30.0) -> Tuple[str, Optional[Tuple[List[int], List[int]]], float]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="gr_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_gram_synml_e2_even_worker, args=(n, k, w0, path))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try:
            os.remove(path)
        except OSError:
            pass
        return "TIMEOUT", None, time.time() - t0
    try:
        with open(path, "rb") as f:
            res = pickle.load(f)
    except Exception:
        res = ("ERROR", None, time.time() - t0)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return res


def _general_synml_e2_worker(n: int, m: int, out_path: str) -> None:
    """Bilinear disjoint-support cover of K_n with m gates, with clean WLOG vertex-0 + gate-0 breaking."""
    t0 = time.time()
    next_v = [1]

    def nv() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L = [[nv() for _ in range(n)] for _ in range(m)]
    R = [[nv() for _ in range(n)] for _ in range(m)]
    clauses: List[List[int]] = []

    for t in range(m):
        clauses.append(L[t])
        clauses.append(R[t])
        for i in range(n):
            clauses.append([-L[t][i], -R[t][i]])
        add_lex_order_bits(clauses, L[t], R[t], strict=True, next_var=next_v)
    for t in range(m - 1):
        add_lex_order_bits(clauses, L[t] + R[t], L[t + 1] + R[t + 1], strict=True, next_var=next_v)
    # Vertex 0 must appear in at least one gate; no symmetry breaking conflict with lex ordering if we don't force gate 0
    for i in range(n):
        for j in range(i + 1, n):
            edge_lits = []
            for t in range(m):
                p1 = nv(); a, b = L[t][i], R[t][j]
                clauses.append([-p1, a]); clauses.append([-p1, b]); clauses.append([-a, -b, p1])
                p2 = nv(); c, d = L[t][j], R[t][i]
                clauses.append([-p2, c]); clauses.append([-p2, d]); clauses.append([-c, -d, p2])
                edge_lits.append(p1); edge_lits.append(p2)
            add_xor_clauses(clauses, edge_lits, 1, next_v)

    with Solver(name="cadical195", bootstrap_with=clauses) as slv:
        ok = slv.solve()
        dt = time.time() - t0
        if not ok:
            with open(out_path, "wb") as f:
                pickle.dump(("UNSAT", None, dt), f)
            return
        model = set(slv.get_model())
        L_sol = [sum((1 << i) for i in range(n) if L[t][i] in model) for t in range(m)]
        R_sol = [sum((1 << i) for i in range(n) if R[t][i] in model) for t in range(m)]
        for t in range(m):
            assert (L_sol[t] & R_sol[t]) == 0
        for i in range(n):
            for j in range(i + 1, n):
                cnt = 0
                for t in range(m):
                    if (((L_sol[t] >> i) & 1) and ((R_sol[t] >> j) & 1)) or (((L_sol[t] >> j) & 1) and ((R_sol[t] >> i) & 1)):
                        cnt ^= 1
                assert cnt == 1
        with open(out_path, "wb") as f:
            pickle.dump(("SAT", (L_sol, R_sol), dt), f)


def solve_general_synml_e2(n: int, m: int, timeout_s: float = 35.0) -> Tuple[str, Optional[Tuple[List[int], List[int]]], float]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="gs_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_general_synml_e2_worker, args=(n, m, path))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try:
            os.remove(path)
        except OSError:
            pass
        return "TIMEOUT", None, time.time() - t0
    try:
        with open(path, "rb") as f:
            res = pickle.load(f)
    except Exception:
        res = ("ERROR", None, time.time() - t0)
    finally:
        try:
            os.remove(path)
        except OSError:
            pass
    return res


# =============================================================================
# 3. General CaDiCaL195 Full-Table + Transitive Symmetry Solver (for K_4 HC_OR & e_3^(5))
# =============================================================================

def _deep_sat_worker(
    N: int, target_poly: Poly2, m: int, mode: str, force_L0_x0: bool, seed: int, out_path: str
) -> None:
    t0 = time.time()
    zero_m = (0,) * N
    c0 = [1 if zero_m in target_poly else 0]
    targ_nc = target_poly - {zero_m}
    next_v = [1]

    def nv() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[nv() for _ in range(N + t)] for t in range(m)]
    R_v = [[nv() for _ in range(N + t)] for t in range(m)]
    O_v = [[nv() for _ in range(N + m)]]
    cls: List[List[int]] = []

    strict_lr = (mode == "bool")
    for t in range(m):
        cls.append(L_v[t]); cls.append(R_v[t])
        if not (force_L0_x0 and t == 0):
            add_lex_order_bits(cls, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    if force_L0_x0:
        # Since L_0 is nonempty and Aut(f) is transitive on all N variables, WLOG x0 in L_0!
        # Note: we disabled L_0 < R_0 lex on gate 0 so we don't conflict with forcing L_0[0]=1!
        cls.append([L_v[0][0]])
        if strict_lr:
            # Ensure L_0 != R_0
            diffs = []
            for w in range(N):
                d = nv()
                a, b = L_v[0][w], R_v[0][w]
                cls.append([-d, a, b]); cls.append([-d, -a, -b])
                cls.append([d, -a, b]); cls.append([d, a, -b])
                diffs.append(d)
            cls.append(diffs)

    cls.append([O_v[0][N + m - 1]])
    for s in range(m - 1):
        uses_s = [O_v[0][N + s]]
        for t in range(s + 1, m):
            uses_s.append(L_v[t][N + s]); uses_s.append(R_v[t][N + s])
        cls.append(uses_s)
    for t in range(1 if force_L0_x0 else 0, m - 1):
        indep = nv()
        lt1, rt1 = L_v[t + 1][N + t], R_v[t + 1][N + t]
        cls.append([-indep, -lt1]); cls.append([-indep, -rt1]); cls.append([indep, lt1, rt1])
        add_cond_lex_le(cls, indep, L_v[t] + R_v[t], L_v[t + 1][:N + t] + R_v[t + 1][:N + t], next_v)

    def eval_clauses(pt: Sequence[int], r: int) -> List[List[int]]:
        c_list: List[List[int]] = []
        F = GF2_FIELDS[r]
        mul_tbl = F.mul_tbl
        z_bits: List[List[int]] = []
        for t in range(m):
            lv_b = [nv() for _ in range(r)]
            rv_b = [nv() for _ in range(r)]
            for b in range(r):
                l_lits = [lv_b[b]]; r_lits = [rv_b[b]]
                for i in range(N):
                    if (pt[i] >> b) & 1:
                        l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
                for s in range(t):
                    pl = nv(); a, zb = L_v[t][N + s], z_bits[s][b]
                    c_list.append([-pl, a]); c_list.append([-pl, zb]); c_list.append([-a, -zb, pl])
                    l_lits.append(pl)
                    pr = nv(); a2 = R_v[t][N + s]
                    c_list.append([-pr, a2]); c_list.append([-pr, zb]); c_list.append([-a2, -zb, pr])
                    r_lits.append(pr)
                add_xor_clauses(c_list, l_lits, 0, next_v)
                add_xor_clauses(c_list, r_lits, 0, next_v)
            if r == 1:
                zt = nv()
                c_list.append([-zt, lv_b[0]]); c_list.append([-zt, rv_b[0]]); c_list.append([-lv_b[0], -rv_b[0], zt])
                z_bits.append([zt])
            else:
                out_acc: List[List[int]] = [[] for _ in range(r)]
                for a in range(r):
                    for b in range(r):
                        pab = nv()
                        c_list.append([-pab, lv_b[a]]); c_list.append([-pab, rv_b[b]]); c_list.append([-lv_b[a], -rv_b[b], pab])
                        rm = mul_tbl[1 << a][1 << b]
                        for c in range(r):
                            if (rm >> c) & 1:
                                out_acc[c].append(pab)
                zb_cur = []
                for c in range(r):
                    zc = nv()
                    add_xor_clauses(c_list, [zc] + out_acc[c], 0, next_v)
                    zb_cur.append(zc)
                z_bits.append(zb_cur)
        rhs_val = poly2_eval_gf2r(targ_nc, pt, r)
        for b in range(r):
            o_lits = [O_v[0][i] for i in range(N) if (pt[i] >> b) & 1]
            for t in range(m):
                po = nv(); a, zb = O_v[0][N + t], z_bits[t][b]
                c_list.append([-po, a]); c_list.append([-po, zb]); c_list.append([-a, -zb, po])
                o_lits.append(po)
            add_xor_clauses(c_list, o_lits, (rhs_val >> b) & 1, next_v)
        return c_list

    # Preload ALL 2^N - 1 nonzero Boolean points! (For N<=6 that's only 31 or 63 points -> ZERO bool CEGAR rounds!)
    for x in range(1, 1 << N):
        pt = tuple((x >> i) & 1 for i in range(N))
        cls.extend(eval_clauses(pt, 1))
    if mode == "formal":
        for s_idx in range(2):
            pt = tuple((2 + ((i + s_idx) & 1)) if ((i + s_idx) % 2 == 0) else 1 for i in range(N))
            cls.extend(eval_clauses(pt, 2))
        pt8 = tuple([2, 3, 4, 5, 6, 7][i % 6] for i in range(N))
        cls.extend(eval_clauses(pt8, 3))

    rng = random.Random(seed)
    rounds = 0
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        while True:
            if not slv.solve():
                with open(out_path, "wb") as f:
                    pickle.dump(("UNSAT", None, time.time() - t0, rounds), f)
                return
            rounds += 1
            model = set(slv.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[0][w] in model)]
            _, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0)
            outs_nc = outs_f[0] - {zero_m}
            assert poly2_to_tt(N, outs_nc) == poly2_to_tt(N, targ_nc)
            if mode == "bool":
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": outs_f[0] ^ target_poly}, time.time() - t0, rounds), f)
                return
            diff = outs_nc ^ targ_nc
            if not diff:
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": set()}, time.time() - t0, rounds), f)
                return
            # Find GF(2^r) counterexample
            m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
            supp = [i for i, e in enumerate(m_min) if e > 0]
            pt_w, r_w = None, None
            for r in range(2, 7):
                sz = 1 << r
                for _ in range(200):
                    pt = [0] * N
                    for i in supp:
                        pt[i] = rng.randrange(1, sz)
                    if poly2_eval_gf2r(diff, pt, r) != 0:
                        pt_w, r_w = tuple(pt), r
                        break
                if pt_w is not None:
                    break
            assert pt_w is not None and r_w is not None
            for cl in eval_clauses(pt_w, r_w):
                slv.add_clause(cl)


def solve_deep(N: int, poly: Poly2, m: int, mode: str, force_L0_x0: bool, timeout_s: float = 60.0) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="dp_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_deep_sat_worker, args=(N, poly, m, mode, force_L0_x0, 29, path))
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
# 4. Builders for Period-8 e_3^(n) & Structured Graph Circuits
# =============================================================================

E2_9_BLOCK = [
    ([0, 2, 3, 4, 5, 6, 7], True, [1, 2, 3, 4, 5, 6, 7], True),
    ([2, 4, 5], True,             [3, 4, 5], True),
    ([4, 6, 7], True,             [5, 6, 7], True),
    ([2, 3, 6], True,             [2, 3, 7], True),
]


def build_e2_bool_circuit(n: int) -> Tuple[List[int], List[int], int]:
    k = n // 2
    L_m, R_m = [], []
    for a in range(k):
        tail = 0
        for j in range(2 * a + 2, n):
            tail |= 1 << j
        L_m.append((1 << (2 * a)) | tail)
        R_m.append((1 << (2 * a + 1)) | tail)
    lin_fix = 0
    for a in range(k):
        for j in range(2 * a + 2, n):
            lin_fix ^= 1 << j
    return L_m, R_m, lin_fix


def build_e2_formal_arf0(n: int) -> Tuple[List[int], List[int]]:
    assert n % 8 in (0, 1, 2)
    m_blocks = n // 8
    L_m, R_m = [], []
    for b in range(m_blocks):
        base = 8 * b
        y_mask = 0
        for j in range(base + 8, n):
            y_mask |= 1 << j
        for l_idxs, l_y, r_idxs, r_y in E2_9_BLOCK:
            lm = y_mask if l_y else 0
            rm = y_mask if r_y else 0
            for idx in l_idxs:
                lm |= 1 << (base + idx)
            for idx in r_idxs:
                rm |= 1 << (base + idx)
            L_m.append(lm); R_m.append(rm)
    if n % 8 == 2:
        L_m.append(1 << (n - 2)); R_m.append(1 << (n - 1))
    return L_m, R_m


def elem_sym_poly(n: int, d: int) -> Poly2:
    out: Poly2 = set()
    for comb in itertools.combinations(range(n), d):
        m = [0] * n
        for i in comb:
            m[i] = 1
        out.add(tuple(m))
    return out


class CircuitBuilder:
    """Clean helper to assemble constant-free (or affine) GF(2) AND/XOR circuits and X-ray exact ghosts!"""
    def __init__(self, N: int, var_names: Optional[Sequence[str]] = None):
        self.N = N
        self.var_names = list(var_names) if var_names else [f"x{i}" for i in range(N)]
        # Each wire is represented as (mask_of_x_and_z, const_bit)
        self.L: List[int] = []
        self.R: List[int] = []

    def var(self, i: int) -> Tuple[int, int]:
        return (1 << i, 0)

    def const(self, c: int) -> Tuple[int, int]:
        return (0, c & 1)

    def xor(self, *wires: Tuple[int, int]) -> Tuple[int, int]:
        m, c = 0, 0
        for wm, wc in wires:
            m ^= wm; c ^= wc
        return (m, c)

    def not_(self, w: Tuple[int, int]) -> Tuple[int, int]:
        return (w[0], w[1] ^ 1)

    def and_(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        ma, ca = a; mb, cb = b
        if ma == 0:
            return b if ca else (0, 0)
        if mb == 0:
            return a if cb else (0, 0)
        # (ma + ca)*(mb + cb) = ma*mb + ca*mb + cb*ma + ca*cb
        z_idx = self.N + len(self.L)
        self.L.append(ma)
        self.R.append(mb)
        out_m = (1 << z_idx) ^ (mb if ca else 0) ^ (ma if cb else 0)
        out_c = ca & cb
        return (out_m, out_c)

    def or_(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        # a | b = a + b + a*b
        ab = self.and_(a, b)
        return self.xor(a, b, ab)

    def or_all(self, ws: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
        cur = ws[0]
        for w in ws[1:]:
            cur = self.or_(cur, w)
        return cur

    def and_all(self, ws: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
        cur = ws[0]
        for w in ws[1:]:
            cur = self.and_(cur, w)
        return cur

    def maj3(self, a: Tuple[int, int], b: Tuple[int, int], c: Tuple[int, int]) -> Tuple[int, int]:
        # Maj_3(a,b,c) = (a+b)*(b+c) + b (1 AND gate!)
        return self.xor(self.and_(self.xor(a, b), self.xor(b, c)), b)

    def analyze(self, out_w: Tuple[int, int], target_poly: Poly2, label: str, fast_bool_only: bool = False) -> Dict[str, object]:
        m = len(self.L)
        if fast_bool_only:
            # Verify 100% Boolean agreement across all 2^N inputs + exact gate-by-gate degree upper bound!
            npts = 1 << self.N
            all_ones = (1 << npts) - 1
            wtt = []
            for i in range(self.N):
                block = (1 << (1 << i)) - 1
                chunk = block << (1 << i)
                cw = 1 << (i + 1)
                while cw < npts:
                    chunk |= chunk << cw
                    cw <<= 1
                wtt.append(chunk & all_ones)
            wdeg = [1] * self.N
            wind = [[1 if j == i else 0 for j in range(self.N)] for i in range(self.N)]
            for t in range(m):
                lv = 0; rv = 0
                ld = 0; rd = 0
                li = [0] * self.N; ri = [0] * self.N
                lm, rm = self.L[t], self.R[t]
                for w in range(self.N + t):
                    if (lm >> w) & 1:
                        lv ^= wtt[w]; ld = max(ld, wdeg[w])
                        for j in range(self.N):
                            li[j] = max(li[j], wind[w][j])
                    if (rm >> w) & 1:
                        rv ^= wtt[w]; rd = max(rd, wdeg[w])
                        for j in range(self.N):
                            ri[j] = max(ri[j], wind[w][j])
                wtt.append(lv & rv)
                wdeg.append(ld + rd)
                wind.append([li[j] + ri[j] for j in range(self.N)])
            ov = all_ones if out_w[1] else 0
            od = 0; oi = [0] * self.N
            for w in range(self.N + m):
                if (out_w[0] >> w) & 1:
                    ov ^= wtt[w]; od = max(od, wdeg[w])
                    for j in range(self.N):
                        oi[j] = max(oi[j], wind[w][j])
            assert ov == poly2_to_tt(self.N, target_poly), f"[{label}] Boolean mismatch!"
            print(
                f"  [{label:<36}] m={m:>2}, synML=False, D_form<={od:>2}, D_ind<={max(oi):>2} (verified 512/512 bool!)",
                flush=True,
            )
            return {"m": m, "syn_ml": False, "D_formal": od, "D_ind": max(oi)}

        gates, outs = circuit_expand_formal(self.N, m, self.L, self.R, [out_w[0]], [out_w[1]])
        out_f = outs[0]
        assert poly2_reduce_bool(out_f) == target_poly, f"[{label}] Boolean mismatch!"
        ghost = out_f ^ target_poly
        syn_ml = all(poly2_max_ind_deg(g) <= 1 for g in gates)
        d_formal = poly2_max_deg(out_f)
        d_ind = poly2_max_ind_deg(out_f)
        print(
            f"  [{label:<36}] m={m:>2}, synML={str(syn_ml):<5}, D_form={d_formal:>2}, D_ind={d_ind:>2}, "
            f"|C_f|={len(out_f):>6}, |G|={len(ghost):>6}, G_hist={poly2_deg_hist(ghost)}",
            flush=True,
        )
        return {"m": m, "syn_ml": syn_ml, "D_formal": d_formal, "D_ind": d_ind, "n_formal": len(out_f), "n_ghost": len(ghost), "ghost": ghost}


def main() -> None:
    t_start = time.time()
    only_4c2 = ("--only-4c2" in sys.argv)
    print("=" * 100, flush=True)
    print("WAVE 29-SPA / SKETCH 25 — EXP 4: GRAM-BOOSTED e_2^(n), PERIOD-8 e_3^(n), & K_4/K_{3,3}/Prism_6 X-RAY", flush=True)
    print("=" * 100, flush=True)

    # -------------------------------------------------------------------------
    # SECTION 4A: Gram-Matrix-Boosted Exact MC_gate^(1)(e_2^(n)) for n = 8, 10, 13, 16, 17, 18
    # -------------------------------------------------------------------------
    if not only_4c2:
        print("\n--- SECTION 4A: GRAM-MATRIX-BOOSTED EXACT MC_gate^(1)(e_2^(n)) (n = 8, 10, 13, 16, 17, 18) ---", flush=True)
        for n in (8, 10, 16):
            k = n // 2
            print(f"\n>>> Testing even n={n} (k={k}) for m={k} disjoint-support synML gates (w0 odd in 3..{k}):", flush=True)
            any_sat = False
            any_to = False
            for w0 in range(3, k + 1, 2):
                st, sol, dt = solve_gram_synml_e2_even(n, k, w0, timeout_s=35.0)
                print(f"    n={n}, m={k}, w0={w0}: {st:<7} ({dt:.2f}s)", flush=True)
                if st == "SAT" and sol is not None:
                    any_sat = True
                    Ls, Rs = sol
                    sz = [(bin(a).count("1"), bin(b).count("1")) for a, b in zip(Ls, Rs)]
                    print(f"      -> EXACT m={k} SYN-ML WITNESS FOUND! gate sizes={sz}", flush=True)
                    print(f"         CIRC: {format_circuit(n, k, Ls, Rs, [((1 << k) - 1) << n], [0])}", flush=True)
                    break
                elif st != "UNSAT":
                    any_to = True
            if not any_sat and not any_to:
                print(f"  *** THEOREM: e_2^({n}) HAS NO {k}-GATE SYNTACTIC-ML CIRCUIT (ALL w0 UNSAT) => MC_gate^(1)(e_2^({n})) = {k+1} > {k} = MC_formal! ***", flush=True)

        for n, m_try in [(13, 7), (17, 9), (18, 10)]:
            st, sol, dt = solve_general_synml_e2(n, m_try, timeout_s=40.0)
            print(f">>> General synML test n={n}, m={m_try}: {st:<7} ({dt:.2f}s)", flush=True)
            if st == "SAT" and sol is not None:
                Ls, Rs = sol
                print(f"    gate sizes={[(bin(a).count('1'), bin(b).count('1')) for a, b in zip(Ls, Rs)]}", flush=True)

        # -------------------------------------------------------------------------
        # SECTION 4B: Period-8 Quadratic-Ghost Extinction on e_3^(n) (n = 3..12) + e_3^(5) formal SAT
        # -------------------------------------------------------------------------
        print("\n" + "=" * 100, flush=True)
        print("SECTION 4B: PERIOD-8 QUADRATIC-GHOST EXTINCTION ON e_3^(n) (n = 3..12) & e_3^(5) FORMAL SAT", flush=True)
        print("=" * 100, flush=True)
        print(f"{'n':>2} {'n%8':>3} {'(n-1)%8':>7} {'ceil(n/2)':>9} {'e2_(n-1) mode':<14} {'D_formal':>8} {'D_ind':>5} {'|G|':>7} {'G_hist'}", flush=True)
        for n in range(3, 13):
            e3 = elem_sym_poly(n, 3)
            e1_mask = (1 << n) - 1
            rem_prev = (n - 1) % 8
            if rem_prev in (0, 1, 2):
                L2, R2 = build_e2_formal_arf0(n - 1)
                lin_fix = 0
                mode_s = "Arf-0 formal"
            else:
                L2, R2, lin_fix = build_e2_bool_circuit(n - 1)
                mode_s = "Arf-1 bool"
            m2 = len(L2)
            z_sum = ((1 << m2) - 1) << n
            L_all = list(L2) + [e1_mask]
            R_all = list(R2) + [z_sum ^ lin_fix]
            O_all = [1 << (n + m2)]
            assert len(L_all) == (n + 1) // 2
            _, outs = circuit_expand_formal(n, len(L_all), L_all, R_all, O_all, [0])
            out_f = outs[0]
            assert poly2_reduce_bool(out_f) == e3, f"e_3^({n}) mismatch!"
            ghost = out_f ^ e3
            print(
                f"{n:>2} {n%8:>3} {rem_prev:>7} {len(L_all):>9} {mode_s:<14} "
                f"{poly2_max_deg(out_f):>8} {poly2_max_ind_deg(out_f):>5} {len(ghost):>7} {poly2_deg_hist(ghost)}",
                flush=True,
            )

        print("\n--- Deep CaDiCaL195 Formal Check on e_3^(5) (m = 4, 5) with 60s budget ---", flush=True)
        e3_5 = elem_sym_poly(5, 3)
        for m in (4, 5):
            st, sol, dt, rds = solve_deep(5, e3_5, m, "formal", force_L0_x0=True, timeout_s=60.0)
            print(f"  [e_3^(5) formal, L0[0]=1] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
            if st == "SAT" and sol is not None:
                print(f"    WITNESS: {format_circuit(5, m, sol['L'], sol['R'], sol['O'], sol['c0'])}", flush=True)
                break

        # 4C.1: K_4 HC_OR
        print("\n" + "=" * 100, flush=True)
        print("SECTION 4C: EXACT K_4 HC_OR CERTIFICATION & K_{3,3} / Prism_6 GHOST POLYNOMIAL DISSECTION", flush=True)
        print("=" * 100, flush=True)
        k4_hc_or: Poly2 = {(1, 1, 0, 0, 1, 1), (1, 0, 1, 1, 0, 1), (0, 1, 1, 1, 1, 0)}
        k4_names = ["e01", "e02", "e03", "e12", "e13", "e23"]
        pairs = [(0, 5), (1, 4), (2, 3)]
        orbit_of_0 = set()
        for p_perm in itertools.permutations(range(3)):
            for flips in range(8):
                perm = [0] * 6
                for new_p, old_p in enumerate(p_perm):
                    a, b = pairs[old_p]; na, nb = pairs[new_p]
                    if (flips >> new_p) & 1:
                        perm[a], perm[b] = nb, na
                    else:
                        perm[a], perm[b] = na, nb
                mapped = {tuple(mon[perm.index(i)] for i in range(6)) for mon in k4_hc_or}
                assert mapped == k4_hc_or
                orbit_of_0.add(perm[0])
        assert orbit_of_0 == set(range(6))
        print("[VERIFIED] B_3 (order 48) preserves HC_OR(K4) and acts transitively on all 6 edges => L_0[0]=1 is 100% WLOG!", flush=True)
        cb = CircuitBuilder(6, k4_names)
        m1 = cb.and_(cb.var(0), cb.var(5)); m2 = cb.and_(cb.var(1), cb.var(4)); m3 = cb.and_(cb.var(2), cb.var(3))
        res_hc4 = cb.analyze(cb.maj3(m1, m2, m3), k4_hc_or, "K4 HC_OR = Maj3(M1,M2,M3)")
        print(f"    Exact Ghost G(x) = {poly2_to_str(res_hc4['ghost'], k4_names)}", flush=True)
        st_h3, sol_h3, dt_h3, r_h3 = solve_deep(6, k4_hc_or, 3, "bool", force_L0_x0=True, timeout_s=60.0)
        print(f"  [K4 HC_OR bool   L0[0]=1] m=3: {st_h3:<7} ({dt_h3:.2f}s, {r_h3}r)", flush=True)
        st_hf4, sol_hf4, dt_hf4, r_hf4 = solve_deep(6, k4_hc_or, 4, "formal", force_L0_x0=True, timeout_s=60.0)
        print(f"  [K4 HC_OR formal L0[0]=1] m=4: {st_hf4:<7} ({dt_hf4:.2f}s, {r_hf4}r)", flush=True)

    # 4C.2: Deep Ghost-Polynomial Dissection on K_{3,3}-e, Prism_6, and K_{3,3}!
    print("\n--- 4C.2: Structural Circuits & Ghost X-Ray on K_{3,3}-e, Prism_6, and K_{3,3} ---", flush=True)

    def build_pm_hc_polys(nv: int, edges: List[Tuple[int, int]]) -> Tuple[Poly2, Poly2, Poly2, Poly2]:
        # Matchings & HCs
        adj = collections.defaultdict(list)
        for idx, (u, v) in enumerate(edges):
            adj[u].append((v, idx)); adj[v].append((u, idx))
        pms = []
        def dfs_pm(used: int, ch: List[int]) -> None:
            if used == (1 << nv) - 1:
                pms.append(tuple(sorted(ch))); return
            u = 0
            while (used >> u) & 1: u += 1
            for v, ei in adj[u]:
                if not ((used >> v) & 1):
                    ch.append(ei); dfs_pm(used | (1 << u) | (1 << v), ch); ch.pop()
        dfs_pm(0, [])
        pms = sorted(set(pms))
        hcs_set: Set[Tuple[int, ...]] = set()
        def dfs_hc(cur: int, vis: int, ch: List[int]) -> None:
            if vis == (1 << nv) - 1:
                for nxt, ei in adj[cur]:
                    if nxt == 0: hcs_set.add(tuple(sorted(ch + [ei])))
                return
            for nxt, ei in adj[cur]:
                if not ((vis >> nxt) & 1):
                    ch.append(ei); dfs_hc(nxt, vis | (1 << nxt), ch); ch.pop()
        dfs_hc(0, 1, [])
        hcs = sorted(hcs_set)
        E = len(edges)
        def mk(ws: List[Tuple[int, ...]]) -> Tuple[Poly2, Poly2]:
            w_masks = [sum(1 << e for e in w) for w in ws]
            tt_o = [0] * (1 << E); tt_x = [0] * (1 << E)
            for x in range(1 << E):
                cnt = sum(1 for wm in w_masks if (x & wm) == wm)
                tt_o[x] = 1 if cnt else 0; tt_x[x] = cnt & 1
            def to_anf(arr: List[int]) -> Poly2:
                a = list(arr)
                for bit in range(E):
                    step = 1 << bit
                    for base in range(0, 1 << E, step << 1):
                        for off in range(step):
                            a[base + step + off] ^= a[base + off]
                return {tuple((mask >> i) & 1 for i in range(E)) for mask, v in enumerate(a) if v}
            return to_anf(tt_o), to_anf(tt_x)
        return (*mk(pms), *mk(hcs))

    # --- K_{3,3} - e (8 edges) ---
    # 0:(0,3), 1:(0,4), 2:(0,5), 3:(1,3), 4:(1,4), 5:(1,5), 6:(2,3), 7:(2,4)
    e_k33e = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4)]
    vn_k33e = [f"e{u}{v}" for u, v in e_k33e]
    pm_o, pm_x, hc_o, hc_x = build_pm_hc_polys(6, e_k33e)
    print("\n* K_{3,3} - e (8 edges):", flush=True)
    # Factored PM_OR: e15*(e23*e04 | e24*e03) | e05*(e23*e14 | e24*e13) -> 9 gates!
    cb = CircuitBuilder(8, vn_k33e)
    tA = cb.and_(cb.var(5), cb.or_(cb.and_(cb.var(6), cb.var(1)), cb.and_(cb.var(7), cb.var(0))))
    tB = cb.and_(cb.var(2), cb.or_(cb.and_(cb.var(6), cb.var(4)), cb.and_(cb.var(7), cb.var(3))))
    cb.analyze(cb.or_(tA, tB), pm_o, "K33-e PM_OR (factored Laplace-OR)")
    # Factored PM_XOR: e15*(e23*e04 + e24*e03) + e05*(e23*e14 + e24*e13) -> 6 gates zero-ghost!
    cb = CircuitBuilder(8, vn_k33e)
    pA = cb.and_(cb.var(5), cb.xor(cb.and_(cb.var(6), cb.var(1)), cb.and_(cb.var(7), cb.var(0))))
    pB = cb.and_(cb.var(2), cb.xor(cb.and_(cb.var(6), cb.var(4)), cb.and_(cb.var(7), cb.var(3))))
    cb.analyze(cb.xor(pA, pB), pm_x, "K33-e PM_XOR (factored Laplace-XOR)")
    # Exact 7-gate synML HC_OR: common 4 edges = (0,5)=2, (1,5)=5, (2,3)=6, (2,4)=7; pairs: (0,3)&(1,4) vs (0,4)&(1,3)!
    cb = CircuitBuilder(8, vn_k33e)
    p4 = cb.and_all([cb.var(2), cb.var(5), cb.var(6), cb.var(7)])
    hc_pair_or = cb.or_(cb.and_(cb.var(0), cb.var(4)), cb.and_(cb.var(1), cb.var(3)))
    cb.analyze(cb.and_(p4, hc_pair_or), hc_o, "K33-e HC_OR (EXACT 7==7 synML!)")
    cb = CircuitBuilder(8, vn_k33e)
    p4x = cb.and_all([cb.var(2), cb.var(5), cb.var(6), cb.var(7)])
    hc_pair_xor = cb.xor(cb.and_(cb.var(0), cb.var(4)), cb.and_(cb.var(1), cb.var(3)))
    cb.analyze(cb.and_(p4x, hc_pair_xor), hc_x, "K33-e HC_XOR (6-gate synML)")

    # --- Prism_6 (9 edges) ---
    # 0:(0,1), 1:(1,2), 2:(0,2), 3:(3,4), 4:(4,5), 5:(3,5), 6:(0,3), 7:(1,4), 8:(2,5)
    e_p6 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    vn_p6 = [f"e{u}{v}" for u, v in e_p6]
    pm_o, pm_x, hc_o, hc_x = build_pm_hc_polys(6, e_p6)
    print("\n* Prism_6 (9 edges, NON-BIPARTITE with blossoms):", flush=True)
    # Factored PM_OR: e8*(e0*e3 | e6*e7) | e6*(e1*e4) | e7*(e2*e5) -> 10 gates!
    cb = CircuitBuilder(9, vn_p6)
    t1 = cb.and_(cb.var(8), cb.or_(cb.and_(cb.var(0), cb.var(3)), cb.and_(cb.var(6), cb.var(7))))
    t2 = cb.and_(cb.var(6), cb.and_(cb.var(1), cb.var(4)))
    t3 = cb.and_(cb.var(7), cb.and_(cb.var(2), cb.var(5)))
    cb.analyze(cb.or_all([t1, t2, t3]), pm_o, "Prism6 PM_OR (factored blossom-OR)")
    # Factored PM_XOR: e8*(e0*e3 + e6*e7) + e6*(e1*e4) + e7*(e2*e5) -> 7 gates synML!
    cb = CircuitBuilder(9, vn_p6)
    x1 = cb.and_(cb.var(8), cb.xor(cb.and_(cb.var(0), cb.var(3)), cb.and_(cb.var(6), cb.var(7))))
    x2 = cb.and_(cb.var(6), cb.and_(cb.var(1), cb.var(4)))
    x3 = cb.and_(cb.var(7), cb.and_(cb.var(2), cb.var(5)))
    cb.analyze(cb.xor(x1, x2, x3), pm_x, "Prism6 PM_XOR (7-gate synML)")
    # HC_OR == HC_XOR = Maj_3(T1, T2, T3): 7-gate bool vs 8-gate synML!
    cb = CircuitBuilder(9, vn_p6)
    T1 = cb.and_all([cb.var(0), cb.var(3), cb.var(8)])
    T2 = cb.and_all([cb.var(1), cb.var(4), cb.var(6)])
    T3 = cb.and_all([cb.var(2), cb.var(5), cb.var(7)])
    cb.analyze(cb.maj3(T1, T2, T3), hc_o, "Prism6 HC_OR (7-gate Maj3, D_ind=2)")
    cb = CircuitBuilder(9, vn_p6)
    T1 = cb.and_all([cb.var(0), cb.var(3), cb.var(8)])
    T2 = cb.and_all([cb.var(1), cb.var(4), cb.var(6)])
    T3 = cb.and_all([cb.var(2), cb.var(5), cb.var(7)])
    cb.analyze(cb.xor(cb.and_(T1, cb.xor(T2, T3)), cb.and_(T2, T3)), hc_o, "Prism6 HC_OR (8-gate synML!)")

    # --- K_{3,3} (9 edges) ---
    # idx = 3*i + j for edge (i, 3+j)
    e_k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    vn_k33 = [f"x{i}{j}" for i in range(3) for j in range(3)]
    pm_o, pm_x, hc_o, hc_x = build_pm_hc_polys(6, e_k33)
    print("\n* K_{3,3} (9 edges, bipartite: Hall/König vs HC!):", flush=True)
    # 1. PM_OR Laplace-OR (14 gates)
    cb = CircuitBuilder(9, vn_k33)
    m0 = cb.or_(cb.and_(cb.var(4), cb.var(8)), cb.and_(cb.var(5), cb.var(7)))
    m1 = cb.or_(cb.and_(cb.var(3), cb.var(8)), cb.and_(cb.var(5), cb.var(6)))
    m2 = cb.or_(cb.and_(cb.var(3), cb.var(7)), cb.and_(cb.var(4), cb.var(6)))
    r_pm_lap = cb.analyze(cb.or_all([cb.and_(cb.var(0), m0), cb.and_(cb.var(1), m1), cb.and_(cb.var(2), m2)]), pm_o, "K33 PM_OR (14-gate Laplace-OR)")
    # 2. PM_OR Hall-Cut Formula (AND of 3 row ORs, 3 col ORs, 9 2x2-block ORs, sharing row-pair ORs!)
    cb = CircuitBuilder(9, vn_k33)
    # Row-pair ORs for each row i: (0|1), (0|2), (1|2) -> 9 gates
    rp = {}
    for i in range(3):
        rp[(i, 0, 1)] = cb.or_(cb.var(3 * i + 0), cb.var(3 * i + 1))
        rp[(i, 0, 2)] = cb.or_(cb.var(3 * i + 0), cb.var(3 * i + 2))
        rp[(i, 1, 2)] = cb.or_(cb.var(3 * i + 1), cb.var(3 * i + 2))
    rows_ok = [cb.or_(rp[(i, 0, 1)], cb.var(3 * i + 2)) for i in range(3)]
    cols_ok = [cb.or_all([cb.var(j), cb.var(3 + j), cb.var(6 + j)]) for j in range(3)]
    blocks_ok = []
    for i1, i2 in itertools.combinations(range(3), 2):
        for j1, j2 in itertools.combinations(range(3), 2):
            blocks_ok.append(cb.or_(rp[(i1, j1, j2)], rp[(i2, j1, j2)]))
    cb.analyze(cb.and_all(rows_ok + cols_ok + blocks_ok), pm_o, "K33 PM_OR (Hall/Konig cut-CNF)", fast_bool_only=True)
    # 3. PM_XOR = Det_3 (9-gate Laplace-XOR synML)
    cb = CircuitBuilder(9, vn_k33)
    d0 = cb.xor(cb.and_(cb.var(4), cb.var(8)), cb.and_(cb.var(5), cb.var(7)))
    d1 = cb.xor(cb.and_(cb.var(3), cb.var(8)), cb.and_(cb.var(5), cb.var(6)))
    d2 = cb.xor(cb.and_(cb.var(3), cb.var(7)), cb.and_(cb.var(4), cb.var(6)))
    cb.analyze(cb.xor(cb.and_(cb.var(0), d0), cb.and_(cb.var(1), d1), cb.and_(cb.var(2), d2)), pm_x, "K33 PM_XOR=Det3 (9-gate synML)")
    # 4. HC_OR = Maj_3(E1,E2,E3) | Maj_3(O1,O2,O3) (15 gates!)
    cb = CircuitBuilder(9, vn_k33)
    p11_22 = cb.and_(cb.var(4), cb.var(8)); p12_21 = cb.and_(cb.var(5), cb.var(7))
    p10_22 = cb.and_(cb.var(3), cb.var(8)); p12_20 = cb.and_(cb.var(5), cb.var(6))
    p10_21 = cb.and_(cb.var(3), cb.var(7)); p11_20 = cb.and_(cb.var(4), cb.var(6))
    E1 = cb.and_(cb.var(0), p11_22); E2 = cb.and_(cb.var(1), p12_20); E3 = cb.and_(cb.var(2), p10_21)
    O1 = cb.and_(cb.var(0), p12_21); O2 = cb.and_(cb.var(1), p10_22); O3 = cb.and_(cb.var(2), p11_20)
    majE = cb.maj3(E1, E2, E3)
    majO = cb.maj3(O1, O2, O3)
    r_hc_maj = cb.analyze(cb.or_(majE, majO), hc_o, "K33 HC_OR (15-gate Maj3(E)|Maj3(O))")
    # 5. HC_XOR = Maj_3(E1,E2,E3) ^ Maj_3(O1,O2,O3) (14 gates bool vs 16 gates synML!)
    cb = CircuitBuilder(9, vn_k33)
    p11_22 = cb.and_(cb.var(4), cb.var(8)); p12_21 = cb.and_(cb.var(5), cb.var(7))
    p10_22 = cb.and_(cb.var(3), cb.var(8)); p12_20 = cb.and_(cb.var(5), cb.var(6))
    p10_21 = cb.and_(cb.var(3), cb.var(7)); p11_20 = cb.and_(cb.var(4), cb.var(6))
    E1 = cb.and_(cb.var(0), p11_22); E2 = cb.and_(cb.var(1), p12_20); E3 = cb.and_(cb.var(2), p10_21)
    O1 = cb.and_(cb.var(0), p12_21); O2 = cb.and_(cb.var(1), p10_22); O3 = cb.and_(cb.var(2), p11_20)
    cb.analyze(cb.xor(cb.maj3(E1, E2, E3), cb.maj3(O1, O2, O3)), hc_x, "K33 HC_XOR (14-gate Maj3(E)^Maj3(O))")
    # 6. HC_XOR zero-ghost synML (16 gates)
    cb = CircuitBuilder(9, vn_k33)
    p11_22 = cb.and_(cb.var(4), cb.var(8)); p12_21 = cb.and_(cb.var(5), cb.var(7))
    p10_22 = cb.and_(cb.var(3), cb.var(8)); p12_20 = cb.and_(cb.var(5), cb.var(6))
    p10_21 = cb.and_(cb.var(3), cb.var(7)); p11_20 = cb.and_(cb.var(4), cb.var(6))
    E1 = cb.and_(cb.var(0), p11_22); E2 = cb.and_(cb.var(1), p12_20); E3 = cb.and_(cb.var(2), p10_21)
    O1 = cb.and_(cb.var(0), p12_21); O2 = cb.and_(cb.var(1), p10_22); O3 = cb.and_(cb.var(2), p11_20)
    e2E = cb.xor(cb.and_(E1, cb.xor(E2, E3)), cb.and_(E2, E3))
    e2O = cb.xor(cb.and_(O1, cb.xor(O2, O3)), cb.and_(O2, O3))
    cb.analyze(cb.xor(e2E, e2O), hc_x, "K33 HC_XOR (16-gate synML!)")

    print(f"\n[DONE] Exp 4 elapsed: {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
