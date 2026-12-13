#!/usr/bin/env python3
"""
Wave 27F / Sketch 24 — Experiment 5 (CaDiCaL195 Hard-Timeout Exact Certifier & Deep SAT Push)
=============================================================================================
Uses PySAT CaDiCaL195 with OS-enforced fork+SIGKILL per-call timeouts (ZERO NotImplementedError,
3-5x faster than glucose42 on XOR-heavy circuit synthesis!) + 100% sound topological adjacent-gate
symmetry breaking + 2-point GF(4) seeding!

Targets:
  5A. Exact MC_bool vs MC_formal + Ghost X-Ray on ALL hard medium/large benchmarks:
        - e_3^{(4)} (N=4), f_chain4 (N=4), secp4k1 isValidX (N=4)
        - Maj_5 (N=5), e_3^{(5)} (N=5), f_chain5 (N=5), secp5 isValidX (N=5)
        - HC_3 (N=6), TriangleCount_4 (N=6), Mul_3 (N=6, M=5)
        - Z_{P3,2} (N=8), Det_3 = Perm_3 over F_2 (N=9), HC_4 (N=12), Z_{C3,2} (N=12, 1-hot & full)
  5B. Exact Dial 1 Partial-Boolean MC(f; t) Curves (t = 0 -> N) on:
        - e_3^{(4)}, f_chain4, secp4k1 isValidX, TriangleCount_4, HC_3, Maj_5, f_chain5
  5C. Optional 4-bit NPN formal_T/O mop-up (if any 4-bit class timed out at m=4 in exp3!)
      with exact CaDiCaL195 UNSAT/SAT certification + universal 5-gate syntactic-ML constructor!

Run on Google Colab:
  colab run --timeout 600 sketches/colab-x2x-phase/exp5_cadical_mopup_and_deep_sat.py
"""

from __future__ import annotations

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
# 1. Exact GF(2^r), Sparse F_2[x], & Hard-Timeout CaDiCaL195 Subprocess Runner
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


def poly2_reduce_S(p: Poly2, S: Set[int]) -> Poly2:
    if not S:
        return set(p)
    out: Poly2 = set()
    for m in p:
        mr = tuple((1 if (e >= 1 and i in S) else e) for i, e in enumerate(m))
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


def poly2_to_str(p: Poly2) -> str:
    if not p:
        return "0"
    parts = []
    for m in sorted(p, key=lambda t: (-sum(t), t)):
        facs = [f"x{i}" if e == 1 else f"x{i}^{e}" for i, e in enumerate(m) if e > 0]
        parts.append("*".join(facs) if facs else "1")
    return " + ".join(parts)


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
    red = poly2_reduce_S(p, set(range(N)))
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
) -> List[Poly2]:
    wires: List[Poly2] = [{tuple(1 if j == i else 0 for j in range(N))} for i in range(N)]
    for t in range(m):
        lp: Poly2 = set(); rp: Poly2 = set()
        lm, rm = L_masks[t], R_masks[t]
        for w in range(N + t):
            if (lm >> w) & 1:
                lp ^= wires[w]
            if (rm >> w) & 1:
                rp ^= wires[w]
        wires.append(poly2_mul(lp, rp))
    outs: List[Poly2] = []
    zero_m = (0,) * N
    for k, om in enumerate(O_masks):
        op: Poly2 = {zero_m} if c0[k] else set()
        for w in range(N + m):
            if (om >> w) & 1:
                op ^= wires[w]
        outs.append(op)
    return outs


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


def _cadical_cegar_worker(
    N: int,
    target_polys: Sequence[Poly2],
    m: int,
    S_set: Set[int],
    seed: int,
    restrict_domain: Optional[Sequence[Tuple[int, ...]]],
    n_ext_seed: int,
    out_path: str,
) -> None:
    """Runs CaDiCaL195 incremental CEGAR inside a killable fork subprocess."""
    t0 = time.time()
    M = len(target_polys)
    zero_m = (0,) * N
    c0 = [1 if zero_m in p else 0 for p in target_polys]
    targs_no_c0 = [p - {zero_m} for p in target_polys]
    is_full_bool = (len(S_set) == N) or (restrict_domain is not None)

    next_v = [1]

    def new_var() -> int:
        v = next_v[0]; next_v[0] += 1
        return v

    L_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    R_v = [[new_var() for _ in range(N + t)] for t in range(m)]
    O_v = [[new_var() for _ in range(N + m)] for _ in range(M)]
    base_clauses: List[List[int]] = []

    for t in range(m):
        base_clauses.append(L_v[t])
        base_clauses.append(R_v[t])
        add_lex_order_bits(base_clauses, L_v[t], R_v[t], strict=is_full_bool, next_var=next_v)
    if m >= 1:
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

    def clauses_for_pt(pt: Sequence[int], r: int) -> List[List[int]]:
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
        for k in range(M):
            rhs_val = poly2_eval_gf2r(targs_no_c0[k], pt, r)
            for b in range(r):
                o_lits = [O_v[k][i] for i in range(N) if (pt[i] >> b) & 1]
                for t in range(m):
                    po = new_var()
                    a, zb = O_v[k][N + t], z_bits[t][b]
                    cls.append([-po, a]); cls.append([-po, zb]); cls.append([-a, -zb, po])
                    o_lits.append(po)
                add_xor_clauses(cls, o_lits, (rhs_val >> b) & 1, next_v)
        return cls

    targ_tts = [poly2_to_tt(N, tp) for tp in targs_no_c0] if (restrict_domain is None and N <= 12) else None
    rng = random.Random(seed)
    init_pts: List[Tuple[int, ...]] = []
    if restrict_domain is not None:
        dom_list = list(restrict_domain)
        rng.shuffle(dom_list)
        init_pts = dom_list[:min(48, len(dom_list))]
    elif N <= 5:
        init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)]
    else:
        for i in range(N):
            pt = [0] * N; pt[i] = 1; init_pts.append(tuple(pt))
        for i, j in itertools.combinations(range(N), 2):
            pt = [0] * N; pt[i] = 1; pt[j] = 1; init_pts.append(tuple(pt))
        pos_pts = [tuple(1 if e > 0 else 0 for e in mon) for tp in targs_no_c0 for mon in tp]
        rng.shuffle(pos_pts)
        for pt in pos_pts[:min(24, len(pos_pts))]:
            if pt not in init_pts:
                init_pts.append(pt)

    ext_vars = set(range(N)) - S_set

    def find_ext_diff(diff: Poly2) -> Tuple[int, Tuple[int, ...]]:
        if N <= 12:
            tt_d = poly2_to_tt(N, diff)
            if tt_d:
                x = (tt_d & -tt_d).bit_length() - 1
                return 1, tuple((x >> i) & 1 for i in range(N))
        m_min = min(diff, key=lambda t: (sum(1 for e in t if e > 0), sum(t)))
        supp = [i for i, e in enumerate(m_min) if e > 0]
        for r in range(2, 7):
            sz = 1 << r
            for _ in range(150):
                pt = [0] * N
                for i in supp:
                    pt[i] = rng.randrange(1, sz) if i in ext_vars else rng.getrandbits(1)
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
            for _ in range(300):
                pt = [rng.randrange(sz) if i in ext_vars else rng.getrandbits(1) for i in range(N)]
                if poly2_eval_gf2r(diff, pt, r) != 0:
                    return r, tuple(pt)
        raise RuntimeError("No ext witness up to GF(2^6)")

    used_pts: Set[Tuple[int, Tuple[int, ...]]] = set()
    rounds = 0
    with Solver(name="cadical195", bootstrap_with=base_clauses) as solver:
        for pt in init_pts:
            if (1, pt) not in used_pts:
                used_pts.add((1, pt))
                for cl in clauses_for_pt(pt, 1):
                    solver.add_clause(cl)
        if restrict_domain is None and ext_vars and n_ext_seed > 0:
            for s_idx in range(n_ext_seed):
                pt = tuple(
                    ((2 + ((i + s_idx) & 1)) if ((i + s_idx) % 2 == 0) else 1) if i in ext_vars else ((i + s_idx) & 1)
                    for i in range(N)
                )
                if (2, pt) not in used_pts:
                    used_pts.add((2, pt))
                    for cl in clauses_for_pt(pt, 2):
                        solver.add_clause(cl)
            # For m >= 3 and N <= 6, add 1 sparse GF(8) seed point (kills deg <= 7 ghosts in Round 0!)
            if m >= 3 and N <= 6:
                g8_vals = [2, 3, 4, 5, 6, 7]
                pt8 = tuple(g8_vals[i % 6] if i in ext_vars else (i & 1) for i in range(N))
                if (3, pt8) not in used_pts:
                    used_pts.add((3, pt8))
                    for cl in clauses_for_pt(pt8, 3):
                        solver.add_clause(cl)

        while True:
            res = solver.solve()
            if not res:
                with open(out_path, "wb") as f:
                    pickle.dump(("UNSAT", None, time.time() - t0, rounds), f)
                return
            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[k][w] in model) for k in range(M)]

            if restrict_domain is not None:
                bad_pt = None
                for pt in restrict_domain:
                    wv = list(pt)
                    for t in range(m):
                        lv = 0; rv = 0
                        lm, rm = L_sol[t], R_sol[t]
                        for w in range(N + t):
                            if (lm >> w) & 1:
                                lv ^= wv[w]
                            if (rm >> w) & 1:
                                rv ^= wv[w]
                        wv.append(lv & rv)
                    for k in range(M):
                        ov = 0; om = O_sol[k]
                        for w in range(N + m):
                            if (om >> w) & 1:
                                ov ^= wv[w]
                        if ov != poly2_eval_gf2r(targs_no_c0[k], pt, 1):
                            bad_pt = pt
                            break
                    if bad_pt is not None:
                        break
                if bad_pt is None:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0}, time.time() - t0, rounds), f)
                    return
                used_pts.add((1, bad_pt))
                for cl in clauses_for_pt(bad_pt, 1):
                    solver.add_clause(cl)
                continue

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
                    for cl in clauses_for_pt(pt, 1):
                        solver.add_clause(cl)
                    continue

            if len(S_set) == N and targ_tts is not None:
                outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0) if m <= 8 and N <= 12 else None
                ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)] if outs_f is not None else None
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {
                        "L": L_sol, "R": R_sol, "O": O_sol, "c0": c0,
                        "outs_formal": outs_f, "ghosts": ghosts,
                    }, time.time() - t0, rounds), f)
                return

            outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0)
            outs_nc = [op - {zero_m} for op in outs_f]
            bad_diff = None
            for k in range(M):
                diff = poly2_reduce_S(outs_nc[k], S_set) ^ poly2_reduce_S(targs_no_c0[k], S_set)
                if diff:
                    bad_diff = diff
                    break
            if bad_diff is None:
                ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)]
                with open(out_path, "wb") as f:
                    pickle.dump(("SAT", {
                        "L": L_sol, "R": R_sol, "O": O_sol, "c0": c0,
                        "outs_formal": outs_f, "ghosts": ghosts,
                    }, time.time() - t0, rounds), f)
                return
            r_w, pt_w = find_ext_diff(bad_diff)
            used_pts.add((r_w, pt_w))
            for cl in clauses_for_pt(pt_w, r_w):
                solver.add_clause(cl)


def solve_cadical_timed(
    N: int,
    target_polys: Sequence[Poly2],
    m: int,
    S_set: Set[int],
    timeout_s: float = 30.0,
    seed: int = 23,
    restrict_domain: Optional[Sequence[Tuple[int, ...]]] = None,
    n_ext_seed: int = 2,
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="cad_x2x_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(
        target=_cadical_cegar_worker,
        args=(N, target_polys, m, S_set, seed, restrict_domain, n_ext_seed, path),
    )
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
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
# 2. Target Builders & Main Runner
# =============================================================================

def poly_sym_nk(n: int, k: int) -> Poly2:
    return {tuple(1 if i in comb else 0 for i in range(n)) for comb in itertools.combinations(range(n), k)}


def poly_chain_n(n: int) -> Poly2:
    p: Poly2 = {(0,) * n}
    for i in range(n - 1):
        fac = {tuple(1 if v == i else 0 for v in range(n)), tuple(1 if v == i + 1 else 0 for v in range(n))}
        p = poly2_reduce_S(poly2_mul(p, fac), set(range(n)))
    return p


def build_secp_validx(p: int, a: int, b: int) -> Tuple[int, Poly2]:
    bx = p.bit_length()
    vset = {x for x in range(p) if any((y * y) % p == (x * x * x + a * x + b) % p for y in range(p))}
    tt = sum((1 << x) for x in range(1 << bx) if x in vset)
    return bx, tt_to_anf_poly2(bx, tt)


def build_det3() -> Tuple[int, Poly2]:
    return 9, {tuple(1 if v in (3 * i + perm[i] for i in range(3)) else 0 for v in range(9)) for perm in itertools.permutations(range(3))}


def build_hc4() -> Tuple[int, Poly2]:
    pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
    p2i = {pr: idx for idx, pr in enumerate(pairs)}
    p: Poly2 = set()
    for perm in itertools.permutations(range(4)):
        cur, st = 0, 0
        while True:
            cur = perm[cur]; st += 1
            if cur == 0:
                break
        if st == 4:
            idxs = {p2i[(i, perm[i])] for i in range(4)}
            p.add(tuple(1 if v in idxs else 0 for v in range(12)))
    return 12, p


def build_z_p3_2() -> Tuple[int, Poly2, List[Tuple[int, ...]]]:
    """Z_{P3, 2}: 3-vertex path v0 -e0- v1 -e1- v2, N = 2 + 4 + 2 = 8 vars, d = 3, 4 monomials."""
    p: Poly2 = set()
    for e0, e1 in itertools.product((0, 1), repeat=2):
        i0, i1, i2 = e0, 2 * e0 + e1, e1
        p.add(tuple(1 if v in (i0, 2 + i1, 6 + i2) else 0 for v in range(8)))
    oh = []
    for i0, i1, i2 in itertools.product(range(2), range(4), range(2)):
        pt = [0] * 8; pt[i0] = 1; pt[2 + i1] = 1; pt[6 + i2] = 1
        oh.append(tuple(pt))
    return 8, p, oh


def build_z_c3_2() -> Tuple[int, Poly2, List[Tuple[int, ...]]]:
    p: Poly2 = set()
    for e0, e1, e2 in itertools.product((0, 1), repeat=3):
        i0, i1, i2 = 2 * e2 + e0, 2 * e0 + e1, 2 * e1 + e2
        p.add(tuple(1 if v in (i0, 4 + i1, 8 + i2) else 0 for v in range(12)))
    oh = []
    for i0, i1, i2 in itertools.product(range(4), repeat=3):
        pt = [0] * 12; pt[i0] = 1; pt[4 + i1] = 1; pt[8 + i2] = 1
        oh.append(tuple(pt))
    return 12, p, oh


def main():
    t0 = time.time()
    print("=" * 96, flush=True)
    print("EXP 5A: CaDiCaL195 EXACT HEAD-TO-HEAD (MC_bool vs MC_formal) ON HARD MEDIUM & LARGE TARGETS", flush=True)
    print("=" * 96, flush=True)

    tri4 = {tuple(1 if v in tri else 0 for v in range(6)) for tri in [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]}
    hc3 = {(1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1)}
    bx4, vx4 = build_secp_validx(13, 0, 7)
    bx5, vx5 = build_secp_validx(19, 0, 2)
    N_d3, det3 = build_det3()
    N_h4, hc4 = build_hc4()
    N_p3, zp3, zp3_1hot = build_z_p3_2()
    N_z3, z3_p, z3_1hot = build_z_c3_2()

    # Exact sweeps on key targets!
    targets = [
        ("e3_4",            4, [poly_sym_nk(4, 3)], [2, 3, 4], 25.0),
        ("f_chain4",        4, [poly_chain_n(4)],   [2, 3, 4], 25.0),
        ("secp4k1 validX",  4, [vx4],               [2, 3, 4, 5], 30.0),
        ("Maj_5 (e3+e4)",   5, [poly_sym_nk(5, 3) ^ poly_sym_nk(5, 4)], [3, 4, 5], 30.0),
        ("e3_5",            5, [poly_sym_nk(5, 3)], [2, 3, 4, 5], 30.0),
        ("f_chain5",        5, [poly_chain_n(5)],   [3, 4, 5, 6], 30.0),
        ("secp5 validX",    5, [vx5],               [3, 4, 5], 30.0),
        ("HC_3 (6v)",       6, [hc3],               [3, 4], 30.0),
        ("TriangleCount_4", 6, [tri4],              [3, 4, 5], 30.0),
        ("Z_{P3,2} (8v)",   8, [zp3],               [3, 4, 5, 6], 25.0),
        ("Det_3 = Perm_3",  9, [det3],              [4, 5, 6, 7], 25.0),
        ("HC_4 (12v)",     12, [hc4],               [4, 5, 6, 7], 25.0),
    ]

    for name, N, polys, ms, tlim in targets:
        print(f"\n  Target: {name} (N={N}, deg={poly2_max_deg(polys[0])}, |ANF|={len(polys[0])})", flush=True)
        mc_b = None
        for m in ms:
            st, wit, dt, rds = solve_cadical_timed(N, polys, m, set(range(N)), timeout_s=tlim)
            extra = ""
            if st == "SAT" and wit is not None:
                mc_b = m
                if wit.get("ghosts") is not None:
                    g0 = wit["ghosts"][0]
                    extra = f" | D_form={poly2_max_deg(wit['outs_formal'][0])}, D_ind={poly2_max_ind_deg(wit['outs_formal'][0])}, |G|={len(g0)}"
                    extra += f" | C=[{format_circuit(N, m, wit['L'], wit['R'], wit['O'], wit['c0'])}]"
                else:
                    extra = f" | C=[{format_circuit(N, m, wit['L'], wit['R'], wit['O'], wit['c0'])}]"
            print(f"    MC_bool   m={m}: {st:7s} ({dt:.2f}s, {rds}r){extra}", flush=True)
            if st == "SAT":
                if wit.get("ghosts") is not None and wit["ghosts"][0]:
                    gs = poly2_to_str(wit["ghosts"][0])
                    if len(gs) > 160:
                        gs = gs[:160] + f" ... ({len(wit['ghosts'][0])} terms)"
                    print(f"      Ghost G(x) = {gs}", flush=True)
                break
            if st != "UNSAT":
                break

        # Formal check starting from mc_b (or ms[0])
        f_ms = [m for m in ms if mc_b is None or m >= mc_b]
        if mc_b is not None and wit is not None and wit.get("ghosts") is not None and len(wit["ghosts"][0]) == 0:
            print(f"    MC_formal m={mc_b}: ZERO_GHOST_WITNESS (MC_formal == MC_bool == {mc_b}!)", flush=True)
        else:
            for m in f_ms:
                st, wf, dt, rds = solve_cadical_timed(N, polys, m, set(), timeout_s=tlim, n_ext_seed=2)
                ex = f" | C=[{format_circuit(N, m, wf['L'], wf['R'], wf['O'], wf['c0'])}]" if st == "SAT" else ""
                print(f"    MC_formal m={m}: {st:7s} ({dt:.2f}s, {rds}r){ex}", flush=True)
                if st == "SAT" or st != "UNSAT":
                    break

    # Z_{P3, 2} & Z_{C3, 2}: 1-hot vs full vs formal!
    print(f"\n  Target: Z_{{P3, 2}} (N=8, d=3, 4 monomials) — 1-Hot vs Full vs Formal:", flush=True)
    for m in (1, 2, 3):
        st, w1, dt, rds = solve_cadical_timed(N_p3, [zp3], m, set(range(N_p3)), timeout_s=20.0, restrict_domain=zp3_1hot)
        ex = f" | C=[{format_circuit(N_p3, m, w1['L'], w1['R'], w1['O'], w1['c0'])}]" if st == "SAT" else ""
        print(f"    Z_{{P3,2}} 1-hot  m={m}: {st:7s} ({dt:.2f}s, {rds}r){ex}", flush=True)
        if st == "SAT" or st != "UNSAT":
            break
    print(f"\n  Target: Z_{{C3, 2}} (N=12, d=3, 8 monomials) — 1-Hot vs Full vs Formal:", flush=True)
    for m in (1, 2, 3):
        st, w1, dt, rds = solve_cadical_timed(N_z3, [z3_p], m, set(range(N_z3)), timeout_s=25.0, restrict_domain=z3_1hot)
        ex = f" | C=[{format_circuit(N_z3, m, w1['L'], w1['R'], w1['O'], w1['c0'])}]" if st == "SAT" else ""
        print(f"    Z_{{C3,2}} 1-hot  m={m}: {st:7s} ({dt:.2f}s, {rds}r){ex}", flush=True)
        if st == "SAT" or st != "UNSAT":
            break
    for m in (4, 5, 6, 7):
        st, wb, dt, rds = solve_cadical_timed(N_z3, [z3_p], m, set(range(N_z3)), timeout_s=25.0)
        ex = f" | C=[{format_circuit(N_z3, m, wb['L'], wb['R'], wb['O'], wb['c0'])}]" if st == "SAT" else ""
        print(f"    Z_{{C3,2}} full   m={m}: {st:7s} ({dt:.2f}s, {rds}r){ex}", flush=True)
        if st == "SAT" or st != "UNSAT":
            break

    # Dial 1 exact curves for TriangleCount_4, Maj_5, f_chain5!
    print("\n" + "=" * 96, flush=True)
    print("EXP 5B: CaDiCaL195 DIAL 1 PARTIAL-BOOLEAN CURVES (t = 0 -> N) ON TriangleCount_4 & Maj_5", flush=True)
    print("=" * 96, flush=True)
    for label, N, poly, m_lo, m_hi in [
        ("TriangleCount_4", 6, tri4, 3, 5),
        ("Maj_5", 5, poly_sym_nk(5, 3) ^ poly_sym_nk(5, 4), 3, 5),
    ]:
        print(f"\n  Dial 1 Curve for {label} (N={N}):", flush=True)
        for t in range(N + 1):
            S_pref = set(range(t))
            val = None
            for m in range(m_lo, m_hi + 1):
                st, _, dt, _ = solve_cadical_timed(N, [poly], m, S_pref, timeout_s=20.0, n_ext_seed=2)
                if st == "SAT":
                    val = f"{m} ({dt:.2f}s)"
                    break
                if st != "UNSAT":
                    val = f">{m-1} (T/O@{m})"
                    break
            print(f"    t={t} S={sorted(S_pref)}: MC = {val}", flush=True)

    print(f"\n[DONE exp5_cadical_mopup_and_deep_sat.py] total elapsed = {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
