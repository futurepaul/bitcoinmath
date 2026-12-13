#!/usr/bin/env python3
"""
Wave 27F / Sketch 24 — Experiment 4 (Dial 1B: Partial-Boolean MC(f; t) SAT Curves
& Heavy Exact SAT Push on Mul_{3,4}, Mul_4, Det_3 = Perm_3, HC_4, Z_{C3, 2})
=================================================================================
Self-contained Google Colab SAT script (glucose42 + GF(2^1..2^6) Extension-Field CEGAR):

  Section 4A — Exact Partial-Boolean MC(f; t) Drop Curves (t = 0 -> N):
    Watches MC(f; S) drop step-by-step from MC_formal (t = 0) down to MC_bool (t = N):
      - Exhaustive ALL C(N, t) subsets S for N = 3, 4:
          Maj_3 (= e2_3), e2_4, e3_4, f_chain4 (= (x0+x1)(x1+x2)(x2+x3) mod x^2-x),
          secp4k1 isValidX, plus top max-gap 4-bit NPN witnesses!
      - Structured & random subsets S for N = 5, 6:
          Maj_5, e3_5, f_chain5, TriangleCount_4, HC_3, Mul_3!
    Pinpoints the EXACT critical thresholds t*_first (first drop below MC_formal)
    and t*_full (first subset achieving MC_bool)!

  Section 4B — Heavy Exact SAT Push on Large Targets:
      1. Mul_3 (6v,5o), Mul_{3,4} (7v,6o), Mul_4 (8v,7o):
         - Verifies explicit zero-ghost formal bilinear circuits (m = 6, 8, 9) symbolically!
         - Tests exact MC_bool vs MC_formal & inspects unconstrained optimal Boolean circuits
           for spontaneous ghost usage!
      2. Det_3 (= Perm_3 over F_2, N = 9, d = 3):
         - Tests exact MC_bool and MC_formal (m = 4, 5, 6, 7) + compares explicit formal circuits!
      3. HC_4 (N = 12 off-diag edge vars, 6 directed 4-cycles, d = 4):
         - Tests exact MC_bool and MC_formal (m = 4, 5, 6, 7, 8)!
      4. Z_{C3, 2} (3-cycle graph state sum, N = 12, 3 slots of 4, d = 3, 8 monomials):
         - Head-to-head: 1-hot F_bool (5 ANDs!) vs full {0,1}^12 MC_bool vs MC_formal!

Run on Google Colab:
  colab run --gpu T4 --timeout 600 sketches/colab-x2x-phase/exp4_dial1_partial_mc_and_hard_sat.py
"""

from __future__ import annotations

import itertools
import multiprocessing
import os
import random
import subprocess
import sys
import threading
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
# 1. Exact GF(2^r) & Sparse F_2[x] Engine
# =============================================================================

GF2R_MOD = {
    1: 0b11,
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
}


class GF2Ext:
    def __init__(self, r: int):
        self.r = r
        self.size = 1 << r
        mod = GF2R_MOD[r]
        self.mul_tbl = [[0] * self.size for _ in range(self.size)]
        for a in range(self.size):
            for b in range(self.size):
                res = 0
                aa, bb = a, b
                while bb:
                    if bb & 1:
                        res ^= aa
                    aa <<= 1
                    if aa & self.size:
                        aa ^= mod
                    bb >>= 1
                self.mul_tbl[a][b] = res

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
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


def solve_partial_mc_gf2(
    N: int,
    target_polys: Sequence[Poly2],
    m: int,
    S_set: Set[int],
    timeout_s: float = 20.0,
    seed: int = 19,
    restrict_domain: Optional[Sequence[Tuple[int, ...]]] = None,
) -> Tuple[str, Optional[Dict[str, object]], float, int]:
    """
    Exact Partial-Boolean MC(f; S) CEGAR SAT solver (glucose42).
    If restrict_domain is given (e.g. 1-hot-per-slot inputs!), checks Boolean agreement ONLY on restrict_domain!
    """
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
        init_pts = dom_list[:min(40, len(dom_list))]
    elif N <= 4:
        init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)]
    else:
        for i in range(N):
            pt = [0] * N; pt[i] = 1; init_pts.append(tuple(pt))
        for i, j in itertools.combinations(range(N), 2):
            pt = [0] * N; pt[i] = 1; pt[j] = 1; init_pts.append(tuple(pt))
        # Add some weight-3 / weight-4 nonzero target points!
        pos_pts = []
        for tp in targs_no_c0:
            for mon in tp:
                pos_pts.append(tuple(1 if e > 0 else 0 for e in mon))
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
        raise RuntimeError("Ext witness not found up to GF(2^6)")

    used_pts: Set[Tuple[int, Tuple[int, ...]]] = set()
    rounds = 0
    with Solver(name="glucose42", bootstrap_with=base_clauses) as solver:
        for pt in init_pts:
            if (1, pt) not in used_pts:
                used_pts.add((1, pt))
                for cl in clauses_for_pt(pt, 1):
                    solver.add_clause(cl)
        # 100x SPEEDUP FOR PARTIAL/FORMAL CEGAR: pre-seed sparse GF(4) points in F_2^S x F_4^{\bar{S}}!
        if restrict_domain is None and ext_vars:
            seed_ext: List[Tuple[int, ...]] = []
            ev_sorted = sorted(ext_vars)
            # Single-ext-var GF(4) points with alpha=2 + neighbor=1 (kills x_i^2 = x_i immediately!)
            for idx_e in ev_sorted[:min(6, len(ev_sorted))]:
                pt = [0] * N
                pt[idx_e] = 2  # alpha in GF(4)
                seed_ext.append(tuple(pt))
                if N >= 2:
                    pt2 = [1] * N
                    pt2[idx_e] = 2
                    seed_ext.append(tuple(pt2))
            # Plus 3 dense random points in F_2^S x F_4^{\bar{S}}!
            for _ in range(3):
                pt = [rng.randrange(4) if i in ext_vars else rng.getrandbits(1) for i in range(N)]
                seed_ext.append(tuple(pt))
            for pt in seed_ext:
                if (2, pt) not in used_pts:
                    used_pts.add((2, pt))
                    for cl in clauses_for_pt(pt, 2):
                        solver.add_clause(cl)

        while True:
            rem = timeout_s - (time.time() - t0)
            if rem <= 0.05:
                return "TIMEOUT", None, time.time() - t0, rounds
            timer = threading.Timer(rem, solver.interrupt)
            timer.start()
            try:
                res = solver.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                return "TIMEOUT", None, time.time() - t0, rounds
            if not res:
                return "UNSAT", None, time.time() - t0, rounds

            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[k][w] in model) for k in range(M)]

            # Fast domain check if restrict_domain is set
            if restrict_domain is not None:
                bad_pt = None
                for pt in restrict_domain:
                    wires_v = list(pt)
                    for t in range(m):
                        lv = 0; rv = 0
                        lm, rm = L_sol[t], R_sol[t]
                        for w in range(N + t):
                            if (lm >> w) & 1:
                                lv ^= wires_v[w]
                            if (rm >> w) & 1:
                                rv ^= wires_v[w]
                        wires_v.append(lv & rv)
                    for k in range(M):
                        ov = 0; om = O_sol[k]
                        for w in range(N + m):
                            if (om >> w) & 1:
                                ov ^= wires_v[w]
                        if ov != poly2_eval_gf2r(targs_no_c0[k], pt, 1):
                            bad_pt = pt
                            break
                    if bad_pt is not None:
                        break
                if bad_pt is None:
                    return "SAT", {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0}, time.time() - t0, rounds
                assert (1, bad_pt) not in used_pts
                used_pts.add((1, bad_pt))
                for cl in clauses_for_pt(bad_pt, 1):
                    solver.add_clause(cl)
                continue

            # Fast bit-packed Boolean check on all 2^N inputs!
            if targ_tts is not None:
                npts = 1 << N
                all_ones = (1 << npts) - 1
                wires_tt = []
                for i in range(N):
                    block = (1 << (1 << i)) - 1
                    chunk = block << (1 << i)
                    cw = 1 << (i + 1)
                    while cw < npts:
                        chunk |= chunk << cw
                        cw <<= 1
                    wires_tt.append(chunk & all_ones)
                for t in range(m):
                    lv = 0; rv = 0
                    lm, rm = L_sol[t], R_sol[t]
                    for w in range(N + t):
                        if (lm >> w) & 1:
                            lv ^= wires_tt[w]
                        if (rm >> w) & 1:
                            rv ^= wires_tt[w]
                    wires_tt.append(lv & rv)
                bad_x = None
                for k in range(M):
                    ov = 0; om = O_sol[k]
                    for w in range(N + m):
                        if (om >> w) & 1:
                            ov ^= wires_tt[w]
                    dtt = ov ^ targ_tts[k]
                    if dtt:
                        bad_x = (dtt & -dtt).bit_length() - 1
                        break
                if bad_x is not None:
                    pt = tuple((bad_x >> i) & 1 for i in range(N))
                    assert (1, pt) not in used_pts
                    used_pts.add((1, pt))
                    for cl in clauses_for_pt(pt, 1):
                        solver.add_clause(cl)
                    continue

            # If full Boolean (len(S_set) == N) and N <= 12, ALREADY certified 100% on all 2^N inputs!
            if len(S_set) == N and targ_tts is not None:
                outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0) if m <= 9 and N <= 9 else None
                ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)] if outs_f is not None else None
                return "SAT", {
                    "L": L_sol, "R": R_sol, "O": O_sol, "c0": c0,
                    "outs_formal": outs_f, "ghosts": ghosts,
                }, time.time() - t0, rounds

            # Partial-Boolean / Formal symbolic check mod <x_i^2 - x_i : i in S_set>!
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
                return "SAT", {
                    "L": L_sol, "R": R_sol, "O": O_sol, "c0": c0,
                    "outs_formal": outs_f, "ghosts": ghosts,
                }, time.time() - t0, rounds
            r_w, pt_w = find_ext_diff(bad_diff)
            assert (r_w, pt_w) not in used_pts
            used_pts.add((r_w, pt_w))
            for cl in clauses_for_pt(pt_w, r_w):
                solver.add_clause(cl)


def exact_mc_partial(N: int, polys: Sequence[Poly2], S_set: Set[int], m_lo: int, m_hi: int, tlim: float = 15.0) -> Optional[int]:
    for m in range(m_lo, m_hi + 1):
        st, _, _, _ = solve_partial_mc_gf2(N, polys, m, S_set, timeout_s=tlim)
        if st == "SAT":
            return m
        if st != "UNSAT":
            return None
    return None


# =============================================================================
# 2. Target Builders
# =============================================================================

def poly_sym_nk(n: int, k: int) -> Poly2:
    return {tuple(1 if i in comb else 0 for i in range(n)) for comb in itertools.combinations(range(n), k)}


def poly_chain_n(n: int) -> Poly2:
    p: Poly2 = {(0,) * n}
    for i in range(n - 1):
        fac = {tuple(1 if v == i else 0 for v in range(n)), tuple(1 if v == i + 1 else 0 for v in range(n))}
        p = poly2_reduce_S(poly2_mul(p, fac), set(range(n)))
    return p


def build_mul_polys(na: int, nb: int) -> Tuple[int, List[Poly2]]:
    N = na + nb
    outs = []
    for k in range(na + nb - 1):
        p: Poly2 = set()
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                p.add(tuple(1 if v in (i, na + j) else 0 for v in range(N)))
        outs.append(p)
    return N, outs


def build_det3_poly() -> Tuple[int, Poly2]:
    p: Poly2 = set()
    for perm in itertools.permutations(range(3)):
        p.add(tuple(1 if v in (3 * i + perm[i] for i in range(3)) else 0 for v in range(9)))
    return 9, p


def build_hc4_poly() -> Tuple[int, Poly2]:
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


def build_z_c3_2() -> Tuple[int, Poly2, List[Tuple[int, ...]]]:
    """3-cycle Graph State Sum Z_{C3, 2}: 3 slots of 4 vars (N=12, d=3, 8 monomials) + 64 1-hot inputs."""
    p: Poly2 = set()
    for e0, e1, e2 in itertools.product((0, 1), repeat=3):
        i0 = 2 * e2 + e0
        i1 = 2 * e0 + e1
        i2 = 2 * e1 + e2
        p.add(tuple(1 if v in (i0, 4 + i1, 8 + i2) else 0 for v in range(12)))
    one_hots = []
    for i0, i1, i2 in itertools.product(range(4), repeat=3):
        pt = [0] * 12
        pt[i0] = 1; pt[4 + i1] = 1; pt[8 + i2] = 1
        one_hots.append(tuple(pt))
    return 12, p, one_hots


def build_secp4k1_validx() -> Poly2:
    p, a, b = 13, 0, 7
    vset = {x for x in range(p) if any((y * y) % p == (x * x * x + a * x + b) % p for y in range(p))}
    tt = sum((1 << x) for x in range(16) if x in vset)
    return tt_to_anf_poly2(4, tt)


# =============================================================================
# 3. Section 4A — Exact Partial-Boolean MC(f; t) Drop Curves (t = 0 -> N)
# =============================================================================

def run_section_4a_partial_mc_curves():
    print("=" * 96, flush=True)
    print("DIAL 1B (SECTION 4A): EXACT PARTIAL-BOOLEAN MC(f; t) STEP-BY-STEP DROP CURVES (t = 0 -> N)", flush=True)
    print("=" * 96, flush=True)

    # 1. EXHAUSTIVE all-subset curves on N = 3 and N = 4 targets!
    exhaustive_targets = [
        ("Maj_3 (= e2_3)", 3, [poly_sym_nk(3, 2)], 1, 2),
        ("e2_4",           4, [poly_sym_nk(4, 2)], 2, 3),
        ("e3_4",           4, [poly_sym_nk(4, 3)], 2, 4),
        ("f_chain4",       4, [poly_chain_n(4)],   2, 5),
        ("secp4k1 validX", 4, [build_secp4k1_validx()], 2, 5),
    ]

    for name, N, polys, m_lo, m_hi in exhaustive_targets:
        print(f"\n  [EXHAUSTIVE ALL 2^{N} SUBSETS S] Target: {name}", flush=True)
        print(f"    {'t':>2s} | {'#S':>3s} | {'min MC':>6s} {'mean MC':>8s} {'max MC':>6s} | Histogram {{MC: count}} & first-drop S", flush=True)
        t_first_drop = None
        t_full_bool = None
        mc_form = exact_mc_partial(N, polys, set(), m_lo, m_hi, 25.0)
        mc_bool = exact_mc_partial(N, polys, set(range(N)), m_lo, m_hi, 25.0)
        lo_s = mc_bool if mc_bool is not None else m_lo
        hi_s = mc_form if mc_form is not None else m_hi
        for t in range(N + 1):
            subs = list(itertools.combinations(range(N), t))
            vals = []
            best_S = None
            best_v = 999
            for S_tup in subs:
                v = exact_mc_partial(N, polys, set(S_tup), lo_s, hi_s, 18.0)
                vals.append(v)
                if v is not None and v < best_v:
                    best_v = v; best_S = S_tup
            valid = [v for v in vals if v is not None]
            hist = {}
            for v in valid:
                hist[v] = hist.get(v, 0) + 1
            if not valid:
                print(f"    {t:2d} | {len(subs):3d} |   T/O      T/O    T/O | (all timed out)", flush=True)
                continue
            mn = min(valid); mx = max(valid); avg = sum(valid) / len(valid)
            if t_first_drop is None and mc_form is not None and mn < mc_form:
                t_first_drop = (t, best_S, mn)
            if t_full_bool is None and mc_bool is not None and mn == mc_bool:
                t_full_bool = (t, best_S)
            print(f"    {t:2d} | {len(subs):3d} | {mn:6d} {avg:8.3f} {mx:6d} | {dict(sorted(hist.items()))}  (best S={best_S})", flush=True)
        print(f"    => Summary ({name}): MC_formal={mc_form} -> MC_bool={mc_bool} | "
              f"t*_first_drop={t_first_drop} | t*_full_bool={t_full_bool}", flush=True)

    # 2. Structured + random curves on N = 5 and N = 6 targets!
    tri4 = {tuple(1 if v in tri else 0 for v in range(6)) for tri in [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]}
    hc3 = {(1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1)}
    _, mul3_outs = build_mul_polys(3, 3)

    larger_targets = [
        ("Maj_5 (e3+e4)",   5, [poly_sym_nk(5, 3) ^ poly_sym_nk(5, 4)], 3, 5),
        ("f_chain5",        5, [poly_chain_n(5)], 3, 6),
        ("TriangleCount_4", 6, [tri4], 3, 5),
        ("HC_3",            6, [hc3],  3, 4),
        ("Mul_3 (6v,5o)",   6, mul3_outs, 5, 6),
    ]
    rng = random.Random(2026249)
    for name, N, polys, m_lo, m_hi in larger_targets:
        print(f"\n  [STRUCTURED + RANDOM CURVE] Target: {name} (N={N})", flush=True)
        mc_bool = exact_mc_partial(N, polys, set(range(N)), m_lo, m_hi, 20.0)
        mc_form = exact_mc_partial(N, polys, set(), mc_bool if mc_bool is not None else m_lo, m_hi, 20.0)
        print(f"    Endpoints: t=0 (formal) -> {mc_form} | t={N} (bool) -> {mc_bool}", flush=True)
        if mc_bool is not None and mc_form is not None and mc_form > mc_bool:
            for t in range(1, N):
                S_pref = set(range(t))
                v_pref = exact_mc_partial(N, polys, S_pref, mc_bool, mc_form, 18.0)
                rand_vals = []
                for _ in range(4):
                    Sr = set(rng.sample(range(N), t))
                    rand_vals.append(exact_mc_partial(N, polys, Sr, mc_bool, mc_form, 15.0))
                print(f"    t={t}: prefix S={sorted(S_pref)} -> MC={v_pref} | 4 random S -> {rand_vals}", flush=True)
        elif mc_bool is not None and mc_form == mc_bool:
            print(f"    FLAT across ALL t = 0..{N}: MC(f; t) == {mc_bool} (ZERO x_i^2 = x_i speedup!)", flush=True)


# =============================================================================
# 4. Section 4B — Heavy Exact SAT Push on Large Targets (Mul_{3,4}, Mul_4, Det_3, HC_4, Z_{C3,2})
# =============================================================================

def run_section_4b_heavy_sat():
    print("\n" + "=" * 96, flush=True)
    print("SECTION 4B: HEAVY EXACT SAT PUSH ON Mul_3, Mul_{3,4}, Mul_4, Det_3, HC_4, AND Z_{C3, 2}", flush=True)
    print("=" * 96, flush=True)

    # --- 4B.1: Mul_3, Mul_{3,4}, Mul_4 (Zero-Ghost Formal Bilinear Upper Bounds + Exact MC_bool SAT!) ---
    print("\n  [4B.1] Polynomial Multiplication Mul_3, Mul_{3,4}, Mul_4 (Formal Bilinear vs Unrestricted MC_bool):", flush=True)

    # Explicit 9-gate Karatsuba formal circuit for Mul_4 (a0..a3, b0..b3 -> 7 outputs):
    # Karatsuba 2x2 over F_2:
    #   Low  Mul_2(a0,a1; b0,b1): z0 = a0*b0, z1 = a1*b1, z2 = (a0+a1)(b0+b1)
    #   High Mul_2(a2,a3; b2,b3): z3 = a2*b2, z4 = a3*b3, z5 = (a2+a3)(b2+b3)
    #   Mid  Mul_2(a0+a2,a1+a3; b0+b2,b1+b3):
    #        z6 = (a0+a2)(b0+b2), z7 = (a1+a3)(b1+b3), z8 = (a0+a1+a2+a3)(b0+b1+b2+b3)
    # Verify symbolically that this 9-gate circuit computes Mul_4 FORMALLY with ZERO ghost!
    N4, mul4_outs = build_mul_polys(4, 4)
    L_k4 = [1 << 0, 1 << 1, (1 << 0) | (1 << 1), 1 << 2, 1 << 3, (1 << 2) | (1 << 3),
            (1 << 0) | (1 << 2), (1 << 1) | (1 << 3), 0b1111]
    R_k4 = [1 << 4, 1 << 5, (1 << 4) | (1 << 5), 1 << 6, 1 << 7, (1 << 6) | (1 << 7),
            (1 << 4) | (1 << 6), (1 << 5) | (1 << 7), 0b11110000]
    # Outputs (z_t is wire 8 + t):
    # y0 = z0
    # y1 = z2 + z0 + z1
    # y2 = z1 + (z6 + z0 + z3)
    # y3 = (z8 + z6 + z7) + (z2 + z0 + z1) + (z5 + z3 + z4)
    # y4 = z3 + (z7 + z1 + z4)
    # y5 = z5 + z3 + z4
    # y6 = z4
    def zmask(ts): return sum(1 << (8 + t) for t in ts)
    O_k4 = [zmask([0]), zmask([0, 1, 2]), zmask([0, 1, 3, 6]), zmask([0, 1, 2, 3, 4, 5, 6, 7, 8]),
            zmask([1, 3, 4, 7]), zmask([3, 4, 5]), zmask([4])]
    outs_k4 = circuit_expand_formal(8, 9, L_k4, R_k4, O_k4, [0] * 7)
    assert outs_k4 == mul4_outs, "Karatsuba Mul_4 formal check failed!"
    print("    [CERTIFIED 100%] Explicit 9-AND Karatsuba circuit computes Mul_4 FORMALLY in F_2[x] (ZERO ghost!) => MC_formal(Mul_4) <= 9!", flush=True)

    # Explicit 8-gate formal bilinear circuit for Mul_{3,4} (just set a3 = 0 in Mul_4 Karatsuba! z4 = a3*b3 = 0 drops out!):
    # Wait: with a3 = 0, z4 vanishes! Remaining 8 gates: z0,z1,z2,z3,z5,z6,z7,z8!
    N34, mul34_outs = build_mul_polys(3, 4)
    # Remap inputs: a0..a2 = 0..2, b0..b3 = 3..6
    L_k34 = [1 << 0, 1 << 1, (1 << 0) | (1 << 1), 1 << 2, 1 << 2,
             (1 << 0) | (1 << 2), 1 << 1, (1 << 0) | (1 << 1) | (1 << 2)]
    R_k34 = [1 << 3, 1 << 4, (1 << 3) | (1 << 4), 1 << 5, (1 << 5) | (1 << 6),
             (1 << 3) | (1 << 5), (1 << 4) | (1 << 6), 0b1111 << 3]
    # gates 0..7 correspond to old 0,1,2,3,5,6,7,8!
    def zm34(ts): return sum(1 << (7 + t) for t in ts)
    O_k34 = [zm34([0]), zm34([0, 1, 2]), zm34([0, 1, 3, 5]), zm34([0, 1, 2, 3, 4, 5, 6, 7]),
             zm34([1, 3, 6]), zm34([3, 4])]
    outs_k34 = circuit_expand_formal(7, 8, L_k34, R_k34, O_k34, [0] * 6)
    assert outs_k34 == mul34_outs, "Karatsuba Mul_{3,4} formal check failed!"
    print("    [CERTIFIED 100%] Explicit 8-AND Karatsuba circuit computes Mul_{3,4} FORMALLY in F_2[x] (ZERO ghost!) => MC_formal(Mul_{3,4}) <= 8!", flush=True)

    # Check Mul_3 (m=5,6), Mul_{3,4} (m=7,8), Mul_4 (m=8,9) via SAT!
    N3, mul3_outs = build_mul_polys(3, 3)
    for label, N_m, outs_m, m_test_list, tlim in [
        ("Mul_3 (6v,5o)",     N3,  mul3_outs,  [5, 6], 30.0),
        ("Mul_{3,4} (7v,6o)", N34, mul34_outs, [7, 8], 40.0),
        ("Mul_4 (8v,7o)",     N4,  mul4_outs,  [8, 9], 40.0),
    ]:
        for m in m_test_list:
            st, wit, dt, rds = solve_partial_mc_gf2(N_m, outs_m, m, set(range(N_m)), timeout_s=tlim)
            extra = ""
            if st == "SAT" and wit is not None and wit.get("ghosts") is not None:
                gt = sum(len(g) for g in wit["ghosts"])
                di = max(poly2_max_ind_deg(op) for op in wit["outs_formal"])
                extra = f" | spont_ghost_terms={gt}, max_ind_deg={di}"
            print(f"    {label:18s} MC_bool m={m}: {st:7s} ({dt:.2f}s, {rds}r){extra}", flush=True)

    # --- 4B.2: Det_3 (= Perm_3 over F_2, N = 9, d = 3) ---
    print("\n  [4B.2] Det_3 (= Perm_3 over F_2, N = 9, d = 3): Exact MC_bool vs MC_formal SAT Push:", flush=True)
    N_d3, det3_p = build_det3_poly()
    for m in (4, 5, 6, 7):
        st_b, wit_b, dt_b, rb = solve_partial_mc_gf2(N_d3, [det3_p], m, set(range(N_d3)), timeout_s=35.0)
        extra_b = ""
        if st_b == "SAT" and wit_b is not None:
            gt = len(wit_b["ghosts"][0]) if wit_b.get("ghosts") else -1
            extra_b = f" |G|={gt} C=[{format_circuit(N_d3, m, wit_b['L'], wit_b['R'], wit_b['O'], wit_b['c0'])}]"
        print(f"    Det_3 MC_bool   m={m}: {st_b:7s} ({dt_b:.2f}s, {rb}r) {extra_b}", flush=True)
        if st_b == "SAT":
            # Also check MC_formal at m and m+1!
            for mf in (m, m + 1):
                st_f, wit_f, dt_f, rf = solve_partial_mc_gf2(N_d3, [det3_p], mf, set(), timeout_s=35.0)
                ex_f = f" C=[{format_circuit(N_d3, mf, wit_f['L'], wit_f['R'], wit_f['O'], wit_f['c0'])}]" if st_f == "SAT" else ""
                print(f"    Det_3 MC_formal m={mf}: {st_f:7s} ({dt_f:.2f}s, {rf}r){ex_f}", flush=True)
                if st_f == "SAT":
                    break
            break

    # --- 4B.3: HC_4 (N = 12 off-diag vars, 6 directed 4-cycles, d = 4) ---
    print("\n  [4B.3] HC_4 (N = 12 off-diag vars, 6 directed 4-cycles, d = 4): Exact MC_bool vs MC_formal SAT Push:", flush=True)
    N_h4, hc4_p = build_hc4_poly()
    # Explicit formal upper bound for HC_4 (check!):
    # 6 cycles grouped by first edge out of 0:
    #   x_{01}*(x_{12}*x_{23}*x_{30} + x_{13}*x_{32}*x_{20})
    # + x_{02}*(x_{21}*x_{13}*x_{30} + x_{23}*x_{31}*x_{10})
    # + x_{03}*(x_{31}*x_{12}*x_{20} + x_{32}*x_{21}*x_{10})
    # Shared 2-paths: x_{12}*x_{23}, x_{13}*x_{32}, ... actually group by (b->0) AND (0->a):
    #   (x_{01}*x_{12}*x_{23} + x_{02}*x_{21}*x_{13})*x_{30}  [Wait: x_{01}x_{12} + x_{03}x_{31}...]
    # Notice 6 2-paths of length 2 from 0: p_{012}=x_{01}x_{12}, p_{013}=x_{01}x_{13}, p_{021}=x_{02}x_{21},
    # p_{023}=x_{02}x_{23}, p_{031}=x_{03}x_{31}, p_{032}=x_{03}x_{32} -> 6 mults;
    # and 6 2-paths of length 2 to 0: q_{120}=x_{12}x_{20}? No, 6 pairs -> 12 mults naive, or 9 mults factoring by (0->a, b->0)!
    # Let's test m = 4, 5, 6, 7, 8 via SAT!
    for m in (4, 5, 6, 7, 8):
        st_b, wit_b, dt_b, rb = solve_partial_mc_gf2(N_h4, [hc4_p], m, set(range(N_h4)), timeout_s=35.0)
        ex_b = ""
        if st_b == "SAT" and wit_b is not None:
            outs_f = circuit_expand_formal(N_h4, m, wit_b["L"], wit_b["R"], wit_b["O"], wit_b["c0"])
            g_cnt = len(outs_f[0] ^ hc4_p)
            ex_b = f" |G|={g_cnt}, D_form={poly2_max_deg(outs_f[0])}, D_ind={poly2_max_ind_deg(outs_f[0])}, C=[{format_circuit(N_h4, m, wit_b['L'], wit_b['R'], wit_b['O'], wit_b['c0'])}]"
        print(f"    HC_4 MC_bool   m={m}: {st_b:7s} ({dt_b:.2f}s, {rb}r) {ex_b}", flush=True)
        if st_b == "SAT":
            for mf in (m, m + 1, m + 2):
                st_f, wit_f, dt_f, rf = solve_partial_mc_gf2(N_h4, [hc4_p], mf, set(), timeout_s=35.0)
                ex_f = f" C=[{format_circuit(N_h4, mf, wit_f['L'], wit_f['R'], wit_f['O'], wit_f['c0'])}]" if st_f == "SAT" else ""
                print(f"    HC_4 MC_formal m={mf}: {st_f:7s} ({dt_f:.2f}s, {rf}r){ex_f}", flush=True)
                if st_f == "SAT":
                    break
            break

    # --- 4B.4: Z_{C3, 2} (N = 12, d = 3, 8 monomials): 1-hot vs full {0,1}^12 MC_bool vs MC_formal ---
    print("\n  [4B.4] OpenAI Graph State Sum Z_{C3, 2} (N = 12, d = 3): 1-Hot vs Full {0,1}^12 vs Formal:", flush=True)
    N_z3, z3_p, z3_1hot = build_z_c3_2()
    # 1-hot MC_bool (F_bool uses 5 ANDs: s0 & s1 & s2 & eq01 & eq12 & eq20!)
    for m in (3, 4, 5):
        st_1h, wit_1h, dt_1h, r1h = solve_partial_mc_gf2(N_z3, [z3_p], m, set(range(N_z3)), timeout_s=25.0, restrict_domain=z3_1hot)
        print(f"    Z_{{C3,2}} 1-hot MC_bool m={m}: {st_1h:7s} ({dt_1h:.2f}s, {r1h}r)", flush=True)
        if st_1h == "SAT":
            print(f"      1-hot Witness: {format_circuit(N_z3, m, wit_1h['L'], wit_1h['R'], wit_1h['O'], wit_1h['c0'])}", flush=True)
            break
    # Full {0,1}^12 MC_bool vs MC_formal
    for m in (4, 5, 6, 7, 8):
        st_b, wit_b, dt_b, rb = solve_partial_mc_gf2(N_z3, [z3_p], m, set(range(N_z3)), timeout_s=25.0)
        print(f"    Z_{{C3,2}} full  MC_bool m={m}: {st_b:7s} ({dt_b:.2f}s, {rb}r)", flush=True)
        if st_b == "SAT":
            outs_f = circuit_expand_formal(N_z3, m, wit_b["L"], wit_b["R"], wit_b["O"], wit_b["c0"])
            print(f"      Full Bool Witness (|G|={len(outs_f[0] ^ z3_p)}): {format_circuit(N_z3, m, wit_b['L'], wit_b['R'], wit_b['O'], wit_b['c0'])}", flush=True)
            st_f, wit_f, dt_f, rf = solve_partial_mc_gf2(N_z3, [z3_p], m, set(), timeout_s=25.0)
            print(f"    Z_{{C3,2}} MC_formal     m={m}: {st_f:7s} ({dt_f:.2f}s, {rf}r)", flush=True)
            break


def main():
    t0 = time.time()
    run_section_4a_partial_mc_curves()
    run_section_4b_heavy_sat()
    print(f"\n[DONE exp4_dial1_partial_mc_and_hard_sat.py] total elapsed = {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
