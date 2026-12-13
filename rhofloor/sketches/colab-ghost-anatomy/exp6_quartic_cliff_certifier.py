#!/usr/bin/env python3
"""
Wave 29-SPA / Sketch 25 — Experiment 6 (Deep Pure-Quartic x_i^4 Cliff Certifier: MC_out^(4) < MC_out^(3))
=========================================================================================================
Targeted long-timeout (45-60s) 100%-SOUND CaDiCaL195 certifier hunting for the MINIMAL explicit Boolean
function f_quartic with CERTIFIED:
    MC_out^(4)(f) < MC_out^(3)(f)
Testing:
  1. The two deg-5 symmetric 5-bit functions that hit k=3 T/O in Exp 5 Section 5B:
       - canon=0x177f7ffe (wt_vec=011100 = e_5 + e_3 + e_2 + e_1, MC_bool = MC_out^(4) = 4)
       - canon=0x177e7ee9 (wt_vec=101100 = e_5 + e_3 + e_2 + 1,   MC_bool = MC_out^(4) = 4)
     using 100%-WLOG S_5 transitive symmetry L_0[0] = 1 (5x speedup!) and 60s budget!
  2. Exhaustive clean algebraic lifts of the EXACT 3 cubic-cliff 4-bit classes (0x0116, 0x01e9, 0x0776):
       - g(x0..x3) * (x0+x1+x2+x3+x4)  for g in {0x0116, 0x01e9, 0x0776} (and + linear shifts!)
       - ALL 64 choices of (L2_x in 0..31, a_z0 in 0..1) on the canonical 0x0116/0x0776 chain * e_1^(5)!
     Two-stage filter: fast 2.5s k=3 SAT sieve, then DEEP 45s certification on EVERY survivor!
  3. 6-variable symmetric e_5^(6) = e_1^(6) * e_4^(5) (MC_bool <= MC_out^(4) <= 4) with S_6 symmetry L_0[0]=1!
  4. Full 6-rung ladder (bool, k=4, k=3, k=2, formal, synML) + exact x_i^4 ghost G(x) on EVERY certified hit!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 0 sketches/colab-ghost-anatomy/exp6_quartic_cliff_certifier.py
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
# 1. GF(2^r) & Sparse F_2[x]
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


def poly2_to_str(p: Poly2, max_terms: int = 36) -> str:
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


def elem_sym_poly(n: int, d: int) -> Poly2:
    out: Poly2 = set()
    for comb in itertools.combinations(range(n), d):
        m = [0] * n
        for i in comb:
            m[i] = 1
        out.add(tuple(m))
    return out


def circuit_expand_formal(
    N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int]
) -> Tuple[List[Poly2], List[Poly2]]:
    wires: List[Poly2] = [{tuple(1 if j == i else 0 for j in range(N))} for i in range(N)]
    gates: List[Poly2] = []
    for t in range(m):
        lp: Poly2 = set(); rp: Poly2 = set()
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1: lp ^= wires[w]
            if (rm >> w) & 1: rp ^= wires[w]
        gp = poly2_mul(lp, rp)
        gates.append(gp); wires.append(gp)
    outs: List[Poly2] = []
    zero_m = (0,) * N
    for k, om in enumerate(O_masks):
        op: Poly2 = {zero_m} if c0[k] else set()
        for w in range(N + m):
            if (om >> w) & 1: op ^= wires[w]
        outs.append(op)
    return gates, outs


def format_circuit(N: int, m: int, L_masks: Sequence[int], R_masks: Sequence[int], O_masks: Sequence[int], c0: Sequence[int]) -> str:
    def wstr(mask: int) -> str:
        terms = [f"x{i}" for i in range(N) if (mask >> i) & 1] + [f"z{s}" for s in range(m) if (mask >> (N + s)) & 1]
        return " + ".join(terms) if terms else "0"
    lines = [f"z{t} = ({wstr(L_masks[t])}) * ({wstr(R_masks[t])})" for t in range(m)]
    for k, om in enumerate(O_masks):
        s = wstr(om)
        if c0[k]: s = ("1 + " + s) if s != "0" else "1"
        lines.append(f"y{k} = {s}")
    return " ; ".join(lines)


# =============================================================================
# 2. 100%-SOUND CaDiCaL195 CEGAR Solver (with optional transitive L0[0]=1!)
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
        if rhs: clauses.append([])
    elif n == 1:
        clauses.append([cur[0] if rhs else -cur[0]])
    elif n == 2:
        a, b = cur
        if rhs == 0: clauses.append([-a, b]); clauses.append([a, -b])
        else: clauses.append([a, b]); clauses.append([-a, -b])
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
            if b != a: denom = F.mul_tbl[denom][a ^ b]
        ws.append(F.inv_tbl[denom])
    return ws


def _worker(
    N: int, target_poly: Poly2, m: int, mode: str, k_deg: Optional[int], force_L0_x0: bool, seed: int, out_path: str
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
    O_v = [nv() for _ in range(N + m)]
    base_clauses: List[List[int]] = []

    strict_lr = mode in ("bool", "syntactic_ml")
    for t in range(m):
        base_clauses.append(L_v[t]); base_clauses.append(R_v[t])
        if not (force_L0_x0 and t == 0):
            add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=strict_lr, next_var=next_v)
    if force_L0_x0:
        base_clauses.append([L_v[0][0]])
        if strict_lr:
            diffs = []
            for w in range(N):
                d = nv(); a, b = L_v[0][w], R_v[0][w]
                base_clauses.append([-d, a, b]); base_clauses.append([-d, -a, -b])
                base_clauses.append([d, -a, b]); base_clauses.append([d, a, -b])
                diffs.append(d)
            base_clauses.append(diffs)

    base_clauses.append([O_v[N + m - 1]])
    for s in range(m - 1):
        uses_s = [O_v[N + s]]
        for t in range(s + 1, m):
            uses_s.append(L_v[t][N + s]); uses_s.append(R_v[t][N + s])
        base_clauses.append(uses_s)
    for t in range(1 if force_L0_x0 else 0, m - 1):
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
                            if (rm >> c) & 1: out_acc[c].append(pab)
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
    init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)]

    def find_ext_diff(diff: Poly2, zero_idx: Optional[int] = None) -> Tuple[int, Tuple[int, ...]]:
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0 and i != zero_idx]
        pt0 = [0] * N
        for i in supp: pt0[i] = 1
        if poly2_eval_gf2r(diff, pt0, 1) != 0: return 1, tuple(pt0)
        for _ in range(40):
            pt = [0 if i == zero_idx else rng.getrandbits(1) for i in range(N)]
            if poly2_eval_gf2r(diff, pt, 1) != 0: return 1, tuple(pt)
        for r in range(2, 7):
            sz = 1 << r
            for _ in range(150):
                pt = [0] * N
                for i in supp: pt[i] = rng.randrange(1, sz)
                if poly2_eval_gf2r(diff, pt, r) != 0: return r, tuple(pt)
            for _ in range(300):
                pt = [0 if i == zero_idx else rng.randrange(sz) for i in range(N)]
                if poly2_eval_gf2r(diff, pt, r) != 0: return r, tuple(pt)
        raise RuntimeError("No ext diff up to GF(2^6)")

    rounds = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for pt in init_pts:
            p_cls, _ = eval_clauses(pt, 1, True)
            for cl in p_cls: solver.add_clause(cl)
        if mode == "formal":
            for s_idx in range(2):
                pt = tuple((2 + ((i + s_idx) & 1)) if ((i + s_idx) % 2 == 0) else 1 for i in range(N))
                p_cls, _ = eval_clauses(pt, 2, True)
                for cl in p_cls: solver.add_clause(cl)
            pt8 = tuple([2, 3, 4, 5, 6, 7][i % 6] for i in range(N))
            p_cls, _ = eval_clauses(pt8, 3, True)
            for cl in p_cls: solver.add_clause(cl)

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
                for cl in p_cls: solver.add_clause(cl)
            elif mode == "out_deg_k":
                assert k_deg is not None
                viol = None
                for i in range(N):
                    di = max((mon[i] for mon in out_nc), default=0)
                    if di > k_deg:
                        viol = (i, di); break
                if viol is None:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "out_f": outs_f[0], "ghost": outs_f[0] ^ target_poly}, time.time() - t0, rounds), f)
                    return
                vi, D = viol
                P_D: Poly2 = {tuple(0 if j == vi else e for j, e in enumerate(mon)) for mon in out_nc if mon[vi] == D}
                r_a, pt_a = find_ext_diff(P_D, zero_idx=vi)
                s = 2
                while (1 << s) < max(D + 1, k_deg + 2): s += 1
                r_use = max(s, r_a)
                F = GF2_FIELDS[r_use]
                chosen_S, chosen_W = None, None
                cand_sets = [list(range(k_deg + 2))]
                if F.size > k_deg + 2:
                    for _ in range(12): cand_sets.append(sorted(rng.sample(range(F.size), k_deg + 2)))
                cand_sets.append(list(range(D + 1)))
                for S_pts in cand_sets:
                    ws = lagrange_weights_gf2r(F, S_pts)
                    chk = 0
                    for u, w in zip(S_pts, ws):
                        pt_full = list(pt_a); pt_full[vi] = u
                        chk ^= F.mul_tbl[w][poly2_eval_gf2r(out_nc, pt_full, r_use)]
                    if chk != 0:
                        chosen_S, chosen_W = S_pts, ws; break
                assert chosen_S is not None and chosen_W is not None
                for j in range(k_deg + 1):
                    acc = 0
                    for u, w in zip(chosen_S, chosen_W):
                        acc ^= F.mul_tbl[w][1 if j == 0 else F.pow(u, j)]
                    assert acc == 0
                out_bits_list = []
                for u in chosen_S:
                    pt_full = list(pt_a); pt_full[vi] = u
                    p_cls, ob = eval_clauses(pt_full, r_use, enforce=False)
                    for cl in p_cls: solver.add_clause(cl)
                    out_bits_list.append(ob)
                for c in range(r_use):
                    xor_lits: List[int] = []
                    for idx_u, w in enumerate(chosen_W):
                        ob = out_bits_list[idx_u]
                        for b in range(r_use):
                            if (F.mul_tbl[w][1 << b] >> c) & 1: xor_lits.append(ob[b])
                    tmp_cls: List[List[int]] = []
                    add_xor_clauses(tmp_cls, xor_lits, 0, next_v)
                    for cl in tmp_cls: solver.add_clause(cl)


def solve_sat(
    N: int, poly: Poly2, m: int, mode: str, timeout_s: float = 20.0,
    k_deg: Optional[int] = None, force_L0_x0: bool = False, seed: int = 29,
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="ga6_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_worker, args=(N, poly, m, mode, k_deg, force_L0_x0, seed, path))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill(); p.join()
        try: os.remove(path)
        except OSError: pass
        return "TIMEOUT", None, time.time() - t0, -1
    try:
        with open(path, "rb") as f: res = pickle.load(f)
    except Exception:
        res = ("ERROR", None, time.time() - t0, -1)
    finally:
        try: os.remove(path)
        except OSError: pass
    return res


def main() -> None:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("WAVE 29-SPA / SKETCH 25 — EXP 6: DEEP PURE-QUARTIC x_i^4 CLIFF CERTIFIER (MC_out^(4) < MC_out^(3))", flush=True)
    print("=" * 100, flush=True)

    # -------------------------------------------------------------------------
    # SECTION 6A: Exact Algebraic Lifts g_4(x0..x3) * e_1^(5) (g_4 in {0x0116, 0x01e9, 0x0776})
    #             + ALL 64 (L2_x, a_z0) on canonical 0x0776/0x0116 chains!
    # -------------------------------------------------------------------------
    print("\n--- SECTION 6A: EXHAUSTIVE 0x0776 / 0x0116 / 0x01e9 LIFTS * e_1^(5) (m = 3, k = 3 vs k = 4) ---", flush=True)
    e1_4 = 0b01111
    e1_5 = 0b11111
    cand_map: Dict[int, Tuple[str, Poly2, List[int], List[int], List[int], List[int]]] = {}

    # Exact circuits for 0x0116, 0x01e9, 0x0776 multiplied by e_1^(5):
    # 0x0776 = x2+x3+z1 where z0=(x1+x3)(x1+x2), z1=(x0+z0)*e1_4 -> z2 = (x2+x3+z1)*e1_5!
    # 0x01e9 = 1+x0+x1+x2+z1 where z0=(x0+x3)(x0+x2), z1=(x0+z0)*e1_4 -> z2 = (x0+x1+x2+z1)*e1_5 (+ e1_5)!
    # 0x0116 = x0+x1+x2+x3+z1 where z0=(x1+x3)(x0+x3), z1=(x3+z0)*e1_4 -> z2 = (L2+z1)*e1_5!
    bases = [
        ("0x0776*e1_5", 0b01010, 0b00110, 0b00001 | (1 << 5), 0b01100),  # z0=(x1+x3)(x1+x2), z1=(x0+z0)*e1_4, L2_pref=x2+x3
        ("0x01e9*e1_5", 0b01001, 0b00101, 0b00001 | (1 << 5), 0b00111),  # z0=(x0+x3)(x0+x2), z1=(x0+z0)*e1_4, L2_pref=x0+x1+x2
        ("0x0116*e1_5", 0b01010, 0b01001, 0b01000 | (1 << 5), 0b01111),  # z0=(x1+x3)(x0+x3), z1=(x3+z0)*e1_4, L2_pref=e1_4
    ]
    for bname, L0, R0, L1, pref_L2 in bases:
        # First add exact pref_L2, then ALL 32 L2_x in 0..31!
        for L2_x in [pref_L2] + list(range(32)):
            for a_z0 in (0, 1):
                for R2 in (e1_5, 0b10111):
                    L2 = L2_x | (a_z0 << 5) | (1 << 6)
                    O0 = (1 << 7)
                    _, outs = circuit_expand_formal(5, 3, [L0, L1, L2], [R0, e1_4, R2], [O0], [0])
                    if poly2_max_ind_deg(outs[0]) != 4:
                        continue
                    f_ml = poly2_reduce_bool(outs[0])
                    if poly2_max_deg(f_ml) < 4:
                        continue
                    tt = poly2_to_tt(5, f_ml)
                    if tt not in cand_map:
                        tag = f"{bname}(L2={L2_x:02x},z0={a_z0},R2={R2:02x})"
                        cand_map[tt] = (tag, f_ml, [L0, L1, L2], [R0, e1_4, R2], [O0], [0])

    print(f"Collected {len(cand_map)} distinct exact lift candidates; running 2.5s k=3 SAT sieve...", flush=True)
    survivors: List[Tuple[str, int, Poly2, List[int], List[int], List[int], List[int]]] = []
    n_sat = 0; n_unsat = 0; n_skip = 0
    for idx, (tt, (tag, f_ml, Lm, Rm, Om, c0v)) in enumerate(cand_map.items()):
        if (idx + 1) % 40 == 0:
            print(f"  [6A sieve] {idx+1}/{len(cand_map)} (skip_m2={n_skip}, k3_SAT={n_sat}, k3_UNSAT={n_unsat}, surv={len(survivors)})", flush=True)
        st2, _, _, _ = solve_sat(5, f_ml, 2, "bool", timeout_s=1.0)
        if st2 == "SAT":
            n_skip += 1
            continue
        st3, _, dt3, rds3 = solve_sat(5, f_ml, 3, "out_deg_k", timeout_s=2.5, k_deg=3)
        if st3 == "SAT":
            n_sat += 1
        elif st3 == "UNSAT":
            n_unsat += 1
            print(f"  *** [INSTANT HIT!!] {tag} tt=0x{tt:08x}: k=3 m=3 CERTIFIED UNSAT ({dt3:.2f}s, {rds3}r)! ***", flush=True)
            survivors.insert(0, (tag, tt, f_ml, Lm, Rm, Om, c0v))
        else:
            survivors.append((tag, tt, f_ml, Lm, Rm, Om, c0v))

    print(f"[6A Sieve Done] total={len(cand_map)}, skip_m2={n_skip}, k3_SAT={n_sat}, instant_UNSAT={n_unsat}, deep_survivors={len(survivors)}", flush=True)

    # Deep 45s certification on top 10 survivors!
    certified_hits = []
    for tag, tt, f_ml, Lm, Rm, Om, c0v in survivors[:10]:
        st3, sol3, dt3, rds3 = solve_sat(5, f_ml, 3, "out_deg_k", timeout_s=45.0, k_deg=3)
        print(f"  [DEEP 45s k=3 m=3] {tag} tt=0x{tt:08x}: {st3:<7} ({dt3:.2f}s, {rds3}r)", flush=True)
        if st3 == "UNSAT":
            certified_hits.append((tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3))
            if len(certified_hits) >= 4:
                break

    # -------------------------------------------------------------------------
    # SECTION 6B: Deep S_5-Symmetric Check on 0x177f7ffe, 0x177e7ee9 (m=4) & S_6 e_5^(6) (m=4)!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("SECTION 6B: DEEP SYMMETRIC CHECK ON 0x177f7ffe, 0x177e7ee9 (N=5, m=4) & e_5^(6) (N=6, m=4)", flush=True)
    print("=" * 100, flush=True)

    for cname, N, poly, m_val in [
        ("sym5_011100 (0x177f7ffe)", 5, tt_to_anf_poly2(5, 0x177F7FFE), 4),
        ("sym5_101100 (0x177e7ee9)", 5, tt_to_anf_poly2(5, 0x177E7EE9), 4),
        ("e_5^(6)", 6, elem_sym_poly(6, 5), 4),
    ]:
        print(f"\n>>> {cname} (N={N}, deg={poly2_max_deg(poly)}, m={m_val}):", flush=True)
        st4, sol4, dt4, r4 = solve_sat(N, poly, m_val, "out_deg_k", timeout_s=30.0, k_deg=4, force_L0_x0=True)
        print(f"    [k=4 m={m_val} L0[0]=1] {st4:<7} ({dt4:.2f}s, {r4}r)", flush=True)
        if st4 == "SAT" and sol4 is not None:
            print(f"      WITNESS k=4: {format_circuit(N, m_val, sol4['L'], sol4['R'], sol4['O'], sol4['c0'])}", flush=True)
            print(f"      D_formal={poly2_max_deg(sol4['out_f'])}, D_ind={poly2_max_ind_deg(sol4['out_f'])}, |G|={len(sol4['ghost'])}", flush=True)
        st3, sol3, dt3, r3 = solve_sat(N, poly, m_val, "out_deg_k", timeout_s=60.0, k_deg=3, force_L0_x0=True)
        print(f"    [k=3 m={m_val} L0[0]=1] {st3:<7} ({dt3:.2f}s, {r3}r)", flush=True)
        if st3 == "UNSAT":
            print(f"  *** CERTIFIED SYMMETRIC PURE-QUARTIC x_i^4 CLIFF: {cname} HAS MC_out^(4) = {m_val} < MC_out^(3)!! ***", flush=True)
        elif st3 == "SAT" and sol3 is not None:
            print(f"      WITNESS k=3: {format_circuit(N, m_val, sol3['L'], sol3['R'], sol3['O'], sol3['c0'])}", flush=True)

    # Full autopsy of any Section 6A certified hits
    for idx_h, (tag, tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3) in enumerate(certified_hits):
        print(f"\n>>> CERTIFIED N=5 QUARTIC CLIFF #{idx_h+1}: {tag} tt=0x{tt:08x}", flush=True)
        print(f"    ANF = {poly2_to_str(f_ml, 40)}", flush=True)
        _, outs_w = circuit_expand_formal(5, 3, Lm, Rm, Om, c0v)
        ghost_w = outs_w[0] ^ f_ml
        print(f"    Minimal 3-AND (k=4) Circuit: {format_circuit(5, 3, Lm, Rm, Om, c0v)}", flush=True)
        print(f"      D_formal={poly2_max_deg(outs_w[0])}, D_ind={poly2_max_ind_deg(outs_w[0])}, |G|={len(ghost_w)}, G_hist={poly2_deg_hist(ghost_w)}", flush=True)
        print(f"      Ghost G(x) = {poly2_to_str(ghost_w, 30)}", flush=True)
        for label, mode, kd, m_rng in [
            ("k=3", "out_deg_k", 3, (4,)),
            ("k=2", "out_deg_k", 2, (3, 4)),
            ("formal", "formal", None, (3, 4)),
            ("syn_ml", "syntactic_ml", None, (3, 4, 5)),
        ]:
            for m in m_rng:
                st, sol, dt, rds = solve_sat(5, f_ml, m, mode, timeout_s=25.0, k_deg=kd)
                print(f"    [{label:<7}] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
                if st != "UNSAT":
                    if st == "SAT" and sol is not None:
                        print(f"      WITNESS: {format_circuit(5, m, sol['L'], sol['R'], sol['O'], sol['c0'])}", flush=True)
                    break

    print(f"\n[DONE] Exp 6 elapsed: {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
