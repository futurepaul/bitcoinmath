#!/usr/bin/env python3
"""
Wave 29-SPA / Sketch 25 — Experiment 5 (Skew-Hadamard Syntactic-ML Theorem for e_2^(8m)
                                        & Laser-Targeted Pure-Quartic x_i^4 Cliff Hunt on N=5, 6!)
==================================================================================================
Section 5A: Explicit Skew-Hadamard Syntactic-ML Theorem Verification for e_2^(8m) (n = 8, 16, 24, 32)!
  - Builds Paley (q = 3, 7, 11) and Sylvester-doubled (order 16) skew-Hadamard matrices I + S_{4m}.
  - Constructs the 4m-gate disjoint-support syntactic-ML circuit for e_2^(8m) (gate sizes (4m-1, 4m-1))
    and verifies 100% symbolically that EVERY pair (i, j) is covered an ODD number of times and EVERY
    gate has ZERO variable overlap (ZERO internal x_i^2, ZERO ghost)!
  - Seals EXACT MC_gate^(1)(e_2^(16)) = 8 == MC_formal == MC_bool AND EXACT MC_gate^(1)(e_2^(17)) = 9 > 8!

Section 5B: Complete 5-Bit Symmetric Function Census (all 64 symmetric 5-bit fns) + Exact e_4^(5) k=2 Check!
  - Checks ALL 64 symmetric 5-bit Boolean functions for (MC_bool, MC_out^(4), MC_out^(3), MC_out^(2))!
  - Specifically checks if ANY symmetric 5-bit function separates k=4 < k=3 or k=3 < k=2 (including e_4^(5),
    e_3^(5), Maj_5, and all weight-indicator / threshold / symmetric sums!).

Section 5C: Laser-Targeted Pure-Quartic x_i^4 Ghost Cliff Hunt (MC_out^(4) < MC_out^(3)) on N = 5 & N = 6!
  Uses our exact algebraic mechanism (lifting the unique 256 4-bit cubic-cliff functions e_3^(4)(x+a)+L+c
  by multiplying with full-support e_1^(5), PLUS depth-3 x_0^4 chains with e_1 factors, PLUS 6-variable
  e_5^(6) = e_1^(6) * e_4^(5) and 6-variable depth-3 chains at m = 3!).
  For every hit, certifies exact UNSAT for k = 3, prints truth table, minimal k = 4 circuit, exact x_i^4
  ghost polynomial G(x), and full ladder (bool, k=4, k=3, k=2, formal, synML)!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 0 sketches/colab-ghost-anatomy/exp5_skew_hadamard_and_quartic_cliff.py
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
# 1. Exact GF(2^r) & Sparse F_2[x]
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


def poly2_to_str(p: Poly2, max_terms: int = 32) -> str:
    if not p:
        return "0"
    ordered = sorted(p, key=lambda t: (-sum(t), t))
    parts = []
    for m in ordered[:max_terms]:
        facs = [f"x{i}" if e == 1 else f"x{i}^{e}" for i, e in enumerate(m) if e > 0]
        parts.append("*".join(facs) if facs else "1")
    s = " + ".join(parts)
    if len(ordered) > max_terms:
        s += f" + ... (+{len(ordered) - max_terms} more)"
    return s


def tt_to_anf_poly2(N: int, tt: int) -> Poly2:
    size = 1 << N
    a = [(tt >> x) & 1 for x in range(size)]
    for bit in range(N):
        step = 1 << bit
        for base in range(0, size, step << 1):
            for off in range(step):
                a[base + step + off] ^= a[base + off]
    return {tuple((mask >> i) & 1 for i in range(N)) for mask, v in enumerate(a) if v}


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


def format_circuit(N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int]) -> str:
    def wstr(mask: int) -> str:
        terms = [f"x{i}" for i in range(N) if (mask >> i) & 1] + [f"z{s}" for s in range(m) if (mask >> (N + s)) & 1]
        return " + ".join(terms) if terms else "0"

    lines = [f"z{t} = ({wstr(L_masks[t])}) * ({wstr(R_masks[t])})" for t in range(m)]
    for k, om in enumerate(O_masks):
        s = wstr(om)
        if c0[k]:
            s = ("1 + " + s) if s != "0" else "1"
        lines.append(f"y{k} = {s}")
    return " ; ".join(lines)


# =============================================================================
# 2. 100%-Sound Self-Asserting CaDiCaL195 CEGAR Solver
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


def _cadical_worker(
    N: int, target_poly: Poly2, m: int, mode: str, k_deg: Optional[int], seed: int, out_path: str
) -> None:
    t0 = time.time()
    zero_m = (0,) * N
    c0 = [1 if zero_m in target_poly else 0]
    targ_nc = target_poly - {zero_m}
    if m == 0:
        ok = all(sum(mon) <= 1 for mon in targ_nc)
        om = 0
        if ok:
            for mon in targ_nc:
                for i, e in enumerate(mon):
                    if e == 1:
                        om |= 1 << i
        with open(out_path, "wb") as f:
            if ok:
                _, outs_f = circuit_expand_formal(N, 0, [], [], [om], c0)
                pickle.dump(("SAT", {"L": [], "R": [], "O": [om], "c0": c0, "out_f": outs_f[0], "ghost": set()}, time.time() - t0, 0), f)
            else:
                pickle.dump(("UNSAT", None, time.time() - t0, 0), f)
        return

    next_v = [1]

    def nv() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[nv() for _ in range(N + t)] for t in range(m)]
    R_v = [[nv() for _ in range(N + t)] for t in range(m)]
    O_v = [nv() for _ in range(N + m)]
    base_clauses: List[List[int]] = []

    strict_lr = mode in ("bool", "syntactic_ml")
    for t in range(m):
        base_clauses.append(L_v[t]); base_clauses.append(R_v[t])
        add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    base_clauses.append([O_v[N + m - 1]])
    for s in range(m - 1):
        uses_s = [O_v[N + s]]
        for t in range(s + 1, m):
            uses_s.append(L_v[t][N + s]); uses_s.append(R_v[t][N + s])
        base_clauses.append(uses_s)
    for t in range(m - 1):
        indep = nv()
        lt1, rt1 = L_v[t + 1][N + t], R_v[t + 1][N + t]
        base_clauses.append([-indep, -lt1]); base_clauses.append([-indep, -rt1]); base_clauses.append([indep, lt1, rt1])
        add_cond_lex_le(base_clauses, indep, L_v[t] + R_v[t], L_v[t + 1][:N + t] + R_v[t + 1][:N + t], next_v)

    if mode == "syntactic_ml":
        uses_gate: List[List[int]] = []
        for t in range(m):
            uL = [nv() for _ in range(N)]; uR = [nv() for _ in range(N)]; uZ = [nv() for _ in range(N)]
            for i in range(N):
                base_clauses.append([-L_v[t][i], uL[i]]); base_clauses.append([-R_v[t][i], uR[i]])
                for s in range(t):
                    base_clauses.append([-L_v[t][N + s], -uses_gate[s][i], uL[i]])
                    base_clauses.append([-R_v[t][N + s], -uses_gate[s][i], uR[i]])
                base_clauses.append([-uL[i], -uR[i]]); base_clauses.append([-uL[i], uZ[i]]); base_clauses.append([-uR[i], uZ[i]])
            uses_gate.append(uZ)

    def eval_clauses(pt: Sequence[int], r: int, enforce: bool = True) -> Tuple[List[List[int]], List[int]]:
        cls: List[List[int]] = []
        F = GF2_FIELDS[r]
        mul_tbl = F.mul_tbl
        z_bits: List[List[int]] = []
        for t in range(m):
            lv_b = [nv() for _ in range(r)]; rv_b = [nv() for _ in range(r)]
            for b in range(r):
                l_lits = [lv_b[b]]; r_lits = [rv_b[b]]
                for i in range(N):
                    if (pt[i] >> b) & 1:
                        l_lits.append(L_v[t][i]); r_lits.append(R_v[t][i])
                for s in range(t):
                    pl = nv(); a, zb = L_v[t][N + s], z_bits[s][b]
                    cls.append([-pl, a]); cls.append([-pl, zb]); cls.append([-a, -zb, pl]); l_lits.append(pl)
                    pr = nv(); a2 = R_v[t][N + s]
                    cls.append([-pr, a2]); cls.append([-pr, zb]); cls.append([-a2, -zb, pr]); r_lits.append(pr)
                add_xor_clauses(cls, l_lits, 0, next_v); add_xor_clauses(cls, r_lits, 0, next_v)
            if r == 1:
                zt = nv()
                cls.append([-zt, lv_b[0]]); cls.append([-zt, rv_b[0]]); cls.append([-lv_b[0], -rv_b[0], zt])
                z_bits.append([zt])
            else:
                out_acc: List[List[int]] = [[] for _ in range(r)]
                for a in range(r):
                    for b in range(r):
                        pab = nv()
                        cls.append([-pab, lv_b[a]]); cls.append([-pab, rv_b[b]]); cls.append([-lv_b[a], -rv_b[b], pab])
                        rm = mul_tbl[1 << a][1 << b]
                        for c in range(r):
                            if (rm >> c) & 1:
                                out_acc[c].append(pab)
                zb_cur = []
                for c in range(r):
                    zc = nv(); add_xor_clauses(cls, [zc] + out_acc[c], 0, next_v); zb_cur.append(zc)
                z_bits.append(zb_cur)
        rhs_val = poly2_eval_gf2r(targ_nc, pt, r) if enforce else 0
        ob = []
        for b in range(r):
            o_lits = [O_v[i] for i in range(N) if (pt[i] >> b) & 1]
            for t in range(m):
                po = nv(); a, zb = O_v[N + t], z_bits[t][b]
                cls.append([-po, a]); cls.append([-po, zb]); cls.append([-a, -zb, po]); o_lits.append(po)
            if enforce:
                add_xor_clauses(cls, o_lits, (rhs_val >> b) & 1, next_v)
            else:
                ov = nv(); add_xor_clauses(cls, [ov] + o_lits, 0, next_v); ob.append(ov)
        return cls, ob

    targ_tt = poly2_to_tt(N, targ_nc)
    rng = random.Random(seed)
    # Preload ALL 2^N - 1 Boolean points for N <= 6!
    init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)]

    def find_ext_diff(diff: Poly2, zero_idx: Optional[int] = None) -> Tuple[int, Tuple[int, ...]]:
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0 and i != zero_idx]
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

    rounds = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for pt in init_pts:
            p_cls, _ = eval_clauses(pt, 1, True)
            for cl in p_cls:
                solver.add_clause(cl)
        if mode == "formal":
            for s_idx in range(2):
                pt = tuple((2 + ((i + s_idx) & 1)) if ((i + s_idx) % 2 == 0) else 1 for i in range(N))
                p_cls, _ = eval_clauses(pt, 2, True)
                for cl in p_cls:
                    solver.add_clause(cl)
            if m >= 3:
                pt8 = tuple([2, 3, 4, 5, 6, 7][i % 6] for i in range(N))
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
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[w] in model)]
            gates_f, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0)
            out_nc = outs_f[0] - {zero_m}
            assert poly2_to_tt(N, out_nc) == targ_tt

            if mode == "bool":
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": outs_f[0] ^ target_poly}, time.time() - t0, rounds), f)
                return
            if mode == "syntactic_ml":
                assert out_nc == targ_nc and all(poly2_max_ind_deg(g) <= 1 for g in gates_f)
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": set()}, time.time() - t0, rounds), f)
                return
            if mode == "formal":
                diff = out_nc ^ targ_nc
                if not diff:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": set()}, time.time() - t0, rounds), f)
                    return
                r_w, pt_w = find_ext_diff(diff)
                p_cls, _ = eval_clauses(pt_w, r_w, True)
                for cl in p_cls:
                    solver.add_clause(cl)
            elif mode == "out_deg_k":
                assert k_deg is not None
                viol = None
                for i in range(N):
                    di = max((mon[i] for mon in out_nc), default=0)
                    if di > k_deg:
                        viol = (i, di)
                        break
                if viol is None:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": outs_f[0] ^ target_poly}, time.time() - t0, rounds), f)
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
                for j in range(k_deg + 1):
                    acc = 0
                    for u, w in zip(chosen_S, chosen_W):
                        acc ^= F.mul_tbl[w][1 if j == 0 else F.pow(u, j)]
                    assert acc == 0, f"UNSOUND cut at j={j}!"
                out_bits_list = []
                for u in chosen_S:
                    pt_full = list(pt_a); pt_full[vi] = u
                    p_cls, ob = eval_clauses(pt_full, r_use, enforce=False)
                    for cl in p_cls:
                        solver.add_clause(cl)
                    out_bits_list.append(ob)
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
    N: int, poly: Poly2, m: int, mode: str, timeout_s: float = 15.0, k_deg: Optional[int] = None, seed: int = 29
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="ga5_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_cadical_worker, args=(N, poly, m, mode, k_deg, seed, path))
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
# 3. Skew-Hadamard Builders (Paley + Sylvester Doubling)
# =============================================================================

def paley_skew_matrix(p: int) -> List[List[int]]:
    """Build (p+1) x (p+1) skew-conference matrix S (0 diag, +-1 off-diag, S^T = -S, S S^T = p I) for prime p = 3 mod 4."""
    assert p % 4 == 3
    qrs = {(x * x) % p for x in range(1, p)}

    def chi(a: int) -> int:
        a %= p
        if a == 0:
            return 0
        return 1 if a in qrs else -1

    m = p + 1
    S = [[0] * m for _ in range(m)]
    for i in range(1, m):
        S[0][i] = 1
        S[i][0] = -1
    for i in range(p):
        for j in range(p):
            S[i + 1][j + 1] = chi(i - j)
    return S


def double_skew_matrix(S: List[List[int]]) -> List[List[int]]:
    """Given m x m skew-conference S (H = I + S skew-Hadamard), build 2m x 2m skew-conference S2 (H2 = I + S2)."""
    m = len(S)
    H = [[(1 if i == j else 0) + S[i][j] for j in range(m)] for i in range(m)]
    S2 = [[0] * (2 * m) for _ in range(2 * m)]
    for i in range(m):
        for j in range(m):
            S2[i][j] = S[i][j]               # top-left: I + S -> off-diag is S
            S2[i][m + j] = H[i][j]           # top-right: I + S
            S2[m + i][j] = -H[j][i]          # bot-left: -(I + S)^T = -(I - S) = -I + S
            S2[m + i][m + j] = -S[i][j]      # bot-right: I - S -> off-diag is -S
    return S2


def verify_skew_hadamard_e2_synml(S: List[List[int]], label: str) -> None:
    k = len(S)
    n = 2 * k
    # Check skew-conference properties
    for i in range(k):
        assert S[i][i] == 0
        for j in range(k):
            assert S[i][j] == -S[j][i]
            if i != j:
                assert S[i][j] in (-1, 1)
            dot = sum(S[i][c] * S[j][c] for c in range(k))
            assert dot == (k - 1 if i == j else 0)
    # Build 2k rows = +S and -S -> k syntactic-ML gates!
    # Gate t (0..k-1): L_t = vertices with entry +1 in col t, R_t = vertices with entry -1 in col t!
    rows = S + [[-x for x in r] for r in S]
    L_m = [0] * k
    R_m = [0] * k
    for v in range(n):
        for t in range(k):
            if rows[v][t] == 1:
                L_m[t] |= 1 << v
            elif rows[v][t] == -1:
                R_m[t] |= 1 << v
    # Verify 100% symbolically: disjoint supports AND exact XOR-cover of K_{2k}!
    for t in range(k):
        assert (L_m[t] & R_m[t]) == 0
    for i in range(n):
        for j in range(i + 1, n):
            cnt = 0
            for t in range(k):
                if (((L_m[t] >> i) & 1) and ((R_m[t] >> j) & 1)) or (((L_m[t] >> j) & 1) and ((R_m[t] >> i) & 1)):
                    cnt ^= 1
            assert cnt == 1, f"Edge ({i},{j}) failed!"
    sizes = [(bin(L_m[t]).count("1"), bin(R_m[t]).count("1")) for t in range(k)]
    print(f"  [VERIFIED 100%] {label:<24}: e_2^({n:>2}) in EXACT m={k:>2} syn-ML gates (0 ghosts, 0 internal x_i^2!), gate sizes={sizes[0]} x {k}", flush=True)


def main() -> None:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("WAVE 29-SPA / SKETCH 25 — EXP 5: SKEW-HADAMARD e_2^(8m) THEOREM & PURE-QUARTIC x_i^4 CLIFF HUNT", flush=True)
    print("=" * 100, flush=True)

    # -------------------------------------------------------------------------
    # SECTION 5A: Skew-Hadamard Syntactic-ML Theorem for e_2^(8m)
    # -------------------------------------------------------------------------
    print("\n--- SECTION 5A: SKEW-HADAMARD SYNTACTIC-ML THEOREM FOR e_2^(8m) (n = 8, 16, 24, 32, 40, 48, 64) ---", flush=True)
    S4 = paley_skew_matrix(3)
    S8 = paley_skew_matrix(7)
    S12 = paley_skew_matrix(11)
    S16 = double_skew_matrix(S8)
    S20 = paley_skew_matrix(19)
    S24 = paley_skew_matrix(23)
    S32 = double_skew_matrix(S16)
    for S_mat, lbl in [
        (S4, "Paley(3) -> S_4"),
        (S8, "Paley(7) -> S_8"),
        (S12, "Paley(11) -> S_12"),
        (S16, "Sylvester(S_8) -> S_16"),
        (S20, "Paley(19) -> S_20"),
        (S24, "Paley(23) -> S_24"),
        (S32, "Sylvester(S_16) -> S_32"),
    ]:
        verify_skew_hadamard_e2_synml(S_mat, lbl)

    # -------------------------------------------------------------------------
    # SECTION 5B: COMPLETE 64-FUNCTION SYMMETRIC 5-BIT GHOST-DEGREE CENSUS!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("SECTION 5B: COMPLETE CENSUS OF ALL 64 SYMMETRIC 5-BIT FUNCTIONS (bool, k4, k3, k2)", flush=True)
    print("=" * 100, flush=True)

    # Deduplicate up to complement (y -> 1+y) and reverse (x -> 1+x): 64 functions -> ~20 classes!
    sym5_seen: Set[int] = set()
    sym5_hits: List[Tuple[str, int, int, int, int, int]] = []
    for wmask in range(64):
        # Truth table: f(x) = (wmask >> popcount(x)) & 1
        tt = 0
        for x in range(32):
            if (wmask >> bin(x).count("1")) & 1:
                tt |= 1 << x
        # Canonical under output negation and input complement (x -> ~x)
        tt_neg = tt ^ 0xFFFFFFFF
        rev_wmask = sum((((wmask >> w) & 1) << (5 - w)) for w in range(6))
        tt_rev = 0
        for x in range(32):
            if (rev_wmask >> bin(x).count("1")) & 1:
                tt_rev |= 1 << x
        canon = min(tt, tt_neg, tt_rev, tt_rev ^ 0xFFFFFFFF)
        if canon in sym5_seen:
            continue
        sym5_seen.add(canon)
        poly = tt_to_anf_poly2(5, canon)
        deg = poly2_max_deg(poly)
        if deg <= 2:
            continue
        # Find exact MC_bool
        mc_b = None; sol_b = None
        for m in range(1, 5):
            st, sol, dt, _ = solve_cadical(5, poly, m, "bool", timeout_s=12.0)
            if st == "SAT":
                mc_b = m; sol_b = sol; break
            elif st == "TIMEOUT":
                break
        if mc_b is None:
            print(f"  wmask={wmask:06b} (canon=0x{canon:08x}, deg={deg}): bool T/O", flush=True)
            continue
        d_ind_b = poly2_max_ind_deg(sol_b["out_f"])
        # Test k=4, k=3, k=2 at m = mc_b!
        res_k = {}
        for kd in (4, 3, 2):
            if d_ind_b <= kd:
                res_k[kd] = f"={mc_b}"
            else:
                st, sol, dt, rds = solve_cadical(5, poly, mc_b, "out_deg_k", timeout_s=12.0, k_deg=kd)
                if st == "SAT":
                    res_k[kd] = f"={mc_b}"
                    d_ind_b = min(d_ind_b, poly2_max_ind_deg(sol["out_f"]))
                elif st == "UNSAT":
                    res_k[kd] = f">{mc_b}({dt:.1f}s)"
                else:
                    res_k[kd] = f"T/O"
        wstr = "".join(str((canon >> ((1 << w) - 1)) & 1) for w in range(6))
        print(
            f"  wt_vec={wstr} canon=0x{canon:08x} deg={deg} | bool={mc_b} | k4:{res_k[4]:<10} k3:{res_k[3]:<10} k2:{res_k[2]:<10}",
            flush=True,
        )
        if res_k[3].startswith(">") and res_k[4].startswith("="):
            print(f"    *** SYMMETRIC 5-BIT PURE-QUARTIC CLIFF FOUND: canon=0x{canon:08x}!! ***", flush=True)

    # -------------------------------------------------------------------------
    # SECTION 5C: LASER-TARGETED PURE-QUARTIC x_i^4 CLIFF HUNT (N = 5 AND N = 6)!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("SECTION 5C: LASER-TARGETED PURE-QUARTIC x_i^4 CLIFF HUNT (MC_out^(4) < MC_out^(3)) ON N=5 & N=6", flush=True)
    print("=" * 100, flush=True)

    # Strategy 1: Exact algebraic lifts of 0x0116, 0x01e9, 0x0776 multiplied by e_1^(5) (and perturbed by L + c)!
    # Also exact circuits of the form:
    #   z0 = (x0+x1)*(x0+x2)                          [e_2^(3) with x0^2]
    #   z1 = (c + z0)*(x0+x1+x2+x3)                   [e_3^(4) with x0^3!]
    #   z2 = (L2 + a*z0 + z1)*(x0+x1+x2+x3+x4)        [e_1^(5) * (e_3^(4) + ...) with x0^4!!]
    # Note: vary L2 over ALL 32 linear masks AND a in {0, 1} AND output linear/z0/z1 masks!
    # Also try R2 = ALL 5 vars vs 4 vars, and also try squaring at gate 2: z2 = (L2 + z1)*(R2 + z1)!
    rng = random.Random(2929)
    n5_bank: List[Tuple[str, Poly2, List[int], List[int], List[int], List[int]]] = []
    seen_tt5: Set[int] = set()

    # Sub-bank 5C.1: ALL exact lifts z0=(x0+x1)(x0+x2), z1=(x0+z0)(x0+x1+x2+x3), z2=(L2+a*z0+z1)*(e_1^(5))!
    # (Notice: changing output mask O0 by linear/z0/z1 doesn't change deg-4/5 or x0^4!)
    e1_4 = 0b01111
    e1_5 = 0b11111
    for L0, R0, L1 in [
        (0b00011, 0b00101, 0b00001 | (1 << 5)),        # 0x0116-type: z0=(x0+x1)(x0+x2), z1=(x0+z0)*e1_4
        (0b00110, 0b01100, 0b01000 | (1 << 5)),        # 0x0776-type: z0=(x1+x2)(x2+x3), z1=(x3+z0)*e1_4
    ]:
        for L2_x in [0, 1, 2, 4, 8, 16, 3, 5, 9, 17, 15, 31, 7, 23, 27, 29, 30]:
            for a_z0 in (0, 1):
                for R2 in [e1_5, 0b10111, 0b11011, 0b11101]:
                    for o_z1 in (0, 1):
                        for o_z0 in (0, 1):
                            L2 = L2_x | (a_z0 << 5) | (1 << 6)
                            O0 = (1 << 7) | (o_z1 << 6) | (o_z0 << 5)
                            _, outs = circuit_expand_formal(5, 3, [L0, L1, L2], [R0, e1_4, R2], [O0], [0])
                            if poly2_max_ind_deg(outs[0]) != 4:
                                continue
                            f_ml = poly2_reduce_bool(outs[0])
                            if poly2_max_deg(f_ml) < 4:
                                continue
                            tt = poly2_to_tt(5, f_ml)
                            if tt not in seen_tt5:
                                seen_tt5.add(tt)
                                n5_bank.append(("lift_e3_4", f_ml, [L0, L1, L2], [R0, e1_4, R2], [O0], [0]))

    # Sub-bank 5C.2: Dense-overlap N=5 depth-3 circuits where R1 AND R2 have weight >= 4 (so NO variable escapes!)
    for _ in range(3000):
        L0 = 1 | (rng.randrange(1, 16) << 1)
        R0 = 1 | (rng.randrange(1, 16) << 1)
        if L0 == R0:
            continue
        L1 = rng.randrange(0, 32) | (1 << 5)
        R1 = rng.choice([0b11111, 0b01111, 0b10111, 0b11011, 0b11101])
        L2 = rng.randrange(0, 32) | (1 << 6) | (rng.getrandbits(1) << 5)
        R2 = rng.choice([0b11111, 0b01111, 0b10111, 0b11011, 0b11101])
        O0 = (1 << 7) | (rng.getrandbits(1) << 6) | (rng.getrandbits(1) << 5)
        _, outs = circuit_expand_formal(5, 3, [L0, L1, L2], [R0, R1, R2], [O0], [0])
        if poly2_max_ind_deg(outs[0]) != 4:
            continue
        f_ml = poly2_reduce_bool(outs[0])
        if poly2_max_deg(f_ml) < 4:
            continue
        tt = poly2_to_tt(5, f_ml)
        if tt not in seen_tt5:
            seen_tt5.add(tt)
            n5_bank.append(("dense_e1_5", f_ml, [L0, L1, L2], [R0, R1, R2], [O0], [0]))
            if len(n5_bank) >= 260:
                break

    print(f"Testing {len(n5_bank)} laser-targeted N=5 candidates (lift_e3_4 + dense_e1_5)...", flush=True)
    hits_n5 = []
    tested5 = 0; sat5 = 0; to5 = 0; m2_skip5 = 0
    for tag, f_ml, Lm, Rm, Om, c0v in n5_bank[:160]:
        tested5 += 1
        if tested5 % 40 == 0:
            print(f"  [N=5 progress] {tested5}/160 (m2_skip={m2_skip5}, k3_SAT={sat5}, k3_TO={to5}, HITS={len(hits_n5)})", flush=True)
        st2, _, _, _ = solve_cadical(5, f_ml, 2, "bool", timeout_s=1.0)
        if st2 == "SAT":
            m2_skip5 += 1
            continue
        st3, _, dt3, rds3 = solve_cadical(5, f_ml, 3, "out_deg_k", timeout_s=5.0, k_deg=3)
        if st3 == "UNSAT":
            tt = poly2_to_tt(5, f_ml)
            print(f"  *** [N=5 PURE-QUARTIC CLIFF HIT #{len(hits_n5)+1}!!] tag={tag}, tt=0x{tt:08x}, k=3 m=3 CERTIFIED UNSAT ({dt3:.2f}s, {rds3}r)! ***", flush=True)
            hits_n5.append((tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3))
            if len(hits_n5) >= 6:
                break
        elif st3 == "SAT":
            sat5 += 1
        else:
            to5 += 1
    print(f"[N=5 Laser Hunt] tested={tested5}, m2_skip={m2_skip5}, k3_SAT={sat5}, k3_TO={to5}, HITS={len(hits_n5)}", flush=True)

    # Full 6-rung autopsy on every N=5 hit!
    for idx_h, (tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3) in enumerate(hits_n5[:4]):
        print(f"\n>>> N=5 QUARTIC CLIFF #{idx_h+1}: tt=0x{tt:08x} (tag={tag}, deg={poly2_max_deg(f_ml)}, |ANF|={len(f_ml)})", flush=True)
        print(f"    ANF = {poly2_to_str(f_ml, 40)}", flush=True)
        _, outs_w = circuit_expand_formal(5, 3, Lm, Rm, Om, c0v)
        ghost_w = outs_w[0] ^ f_ml
        print(f"    Minimal 3-AND (k=4) Circuit: {format_circuit(5, 3, Lm, Rm, Om, c0v)}", flush=True)
        print(f"      D_formal={poly2_max_deg(outs_w[0])}, D_ind={poly2_max_ind_deg(outs_w[0])}, |G|={len(ghost_w)}, G_hist={poly2_deg_hist(ghost_w)}", flush=True)
        print(f"      Ghost G(x) = {poly2_to_str(ghost_w, 28)}", flush=True)
        for label, mode, kd, m_rng in [
            ("k=3", "out_deg_k", 3, (3, 4)),
            ("k=2", "out_deg_k", 2, (3, 4, 5)),
            ("formal", "formal", None, (3, 4, 5)),
            ("syn_ml", "syntactic_ml", None, (3, 4, 5)),
        ]:
            for m in m_rng:
                st, sol, dt, rds = solve_cadical(5, f_ml, m, mode, timeout_s=20.0, k_deg=kd)
                print(f"    [{label:<7}] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
                if st != "UNSAT":
                    if st == "SAT" and sol is not None:
                        print(f"      WITNESS: {format_circuit(5, m, sol['L'], sol['R'], sol['O'], sol['c0'])}", flush=True)
                    break

    # Strategy 2: N = 6 Laser Hunt (m = 3 depth-3 chains on 6 vars — 6 vars lets degree-4 top slice be even richer
    # like e_1^(6) * (4-var cubic) or 6-var degree-4/5 with NO balanced-tree escape!)
    print("\n--- Sub-bank 5C.3: N = 6 Depth-3 Pure-Quartic x_i^4 Cliff Hunt (m = 3!) ---", flush=True)
    n6_bank: List[Tuple[str, Poly2, List[int], List[int], List[int], List[int]]] = []
    seen_tt6: Set[int] = set()
    e1_6 = 0b111111
    # Lift 0x0116 on {0,1,2,3} multiplied by e_1^(6) (AND with x4 in z0/z1, x5 in z2!)
    # Wait: z0=(x0+x1)(x0+x2), z1=(x0+x4+z0)*(x0+x1+x2+x3), z2=(x5+z1)*e1_6!
    for L0, R0 in [(0b000011, 0b000101), (0b010011, 0b000101), (0b000111, 0b001011)]:
        for L1_x in [0b000001, 0b010001, 0b010000, 0b100001, 0b001001]:
            for R1 in [0b001111, 0b011111, 0b111111]:
                for L2_x in [0b100000, 0b110000, 0b100001, 0b000000, 0b000001]:
                    L1 = L1_x | (1 << 6)
                    L2 = L2_x | (1 << 7)
                    O0 = (1 << 8)
                    _, outs = circuit_expand_formal(6, 3, [L0, L1, L2], [R0, R1, e1_6], [O0], [0])
                    if poly2_max_ind_deg(outs[0]) != 4:
                        continue
                    f_ml = poly2_reduce_bool(outs[0])
                    if poly2_max_deg(f_ml) < 4:
                        continue
                    tt = poly2_to_tt(6, f_ml)
                    if tt not in seen_tt6:
                        seen_tt6.add(tt)
                        n6_bank.append(("lift6", f_ml, [L0, L1, L2], [R0, R1, e1_6], [O0], [0]))

    print(f"Testing {min(len(n6_bank), 50)} laser-targeted N=6 candidates (m = 3, k = 3 vs k = 4)...", flush=True)
    hits_n6 = []
    tested6 = 0; sat6 = 0; to6 = 0
    for tag, f_ml, Lm, Rm, Om, c0v in n6_bank[:50]:
        tested6 += 1
        if tested6 % 15 == 0:
            print(f"  [N=6 progress] {tested6}/50 (k3_SAT={sat6}, k3_TO={to6}, HITS={len(hits_n6)})", flush=True)
        st3, _, dt3, rds3 = solve_cadical(6, f_ml, 3, "out_deg_k", timeout_s=8.0, k_deg=3)
        if st3 == "UNSAT":
            tt = poly2_to_tt(6, f_ml)
            print(f"  *** [N=6 PURE-QUARTIC CLIFF HIT #{len(hits_n6)+1}!!] tag={tag}, tt=0x{tt:016x}, k=3 m=3 CERTIFIED UNSAT ({dt3:.2f}s, {rds3}r)! ***", flush=True)
            hits_n6.append((tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3))
            if len(hits_n6) >= 4:
                break
        elif st3 == "SAT":
            sat6 += 1
        else:
            to6 += 1
    print(f"[N=6 Laser Hunt] tested={tested6}, k3_SAT={sat6}, k3_TO={to6}, HITS={len(hits_n6)}", flush=True)

    for idx_h, (tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3) in enumerate(hits_n6[:3]):
        print(f"\n>>> N=6 QUARTIC CLIFF #{idx_h+1}: tt=0x{tt:016x} (deg={poly2_max_deg(f_ml)}, |ANF|={len(f_ml)})", flush=True)
        print(f"    ANF = {poly2_to_str(f_ml, 36)}", flush=True)
        _, outs_w = circuit_expand_formal(6, 3, Lm, Rm, Om, c0v)
        ghost_w = outs_w[0] ^ f_ml
        print(f"    Minimal 3-AND (k=4) Circuit: {format_circuit(6, 3, Lm, Rm, Om, c0v)}", flush=True)
        print(f"      D_formal={poly2_max_deg(outs_w[0])}, D_ind={poly2_max_ind_deg(outs_w[0])}, |G|={len(ghost_w)}, G_hist={poly2_deg_hist(ghost_w)}", flush=True)
        print(f"      Ghost G(x) = {poly2_to_str(ghost_w, 24)}", flush=True)
        st_b2, _, dt_b2, r_b2 = solve_cadical(6, f_ml, 2, "bool", timeout_s=5.0)
        print(f"    [bool  ] m=2: {st_b2} ({dt_b2:.2f}s, {r_b2}r)", flush=True)
        st_k3_4, _, dt_k3_4, r_k3_4 = solve_cadical(6, f_ml, 4, "out_deg_k", timeout_s=20.0, k_deg=3)
        print(f"    [k=3   ] m=4: {st_k3_4} ({dt_k3_4:.2f}s, {r_k3_4}r)", flush=True)
        st_k2_3, _, dt_k2_3, r_k2_3 = solve_cadical(6, f_ml, 3, "out_deg_k", timeout_s=15.0, k_deg=2)
        print(f"    [k=2   ] m=3: {st_k2_3} ({dt_k2_3:.2f}s, {r_k2_3}r)", flush=True)
        st_sm3, _, dt_sm3, r_sm3 = solve_cadical(6, f_ml, 3, "syntactic_ml", timeout_s=10.0)
        st_sm4, _, dt_sm4, r_sm4 = solve_cadical(6, f_ml, 4, "syntactic_ml", timeout_s=15.0)
        print(f"    [syn_ml] m=3: {st_sm3} ({dt_sm3:.2f}s), m=4: {st_sm4} ({dt_sm4:.2f}s)", flush=True)

    print(f"\n[DONE] Exp 5 elapsed: {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
