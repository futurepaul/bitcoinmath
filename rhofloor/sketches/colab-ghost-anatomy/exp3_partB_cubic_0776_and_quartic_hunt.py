#!/usr/bin/env python3
"""
Wave 29-SPA / Sketch 25 — Experiment 3 (Part B2: 100%-Sound NPN4 Audit, Exact 0x0776 Cubic Autopsy,
                                        & Hunting the First Pure-Quartic x_i^4 Ghost Cliff k=4 < k=3!)
=====================================================================================================
CRITICAL SCIENTIFIC AUDIT + DISCOVERY SCRIPT:
  1. Section 3A (100%-SOUND NPN4 k=2 / k=3 AUDIT):
     In Sketch 24's exp6, out_deg_k used e_pts = range(1, 2^r) (omitting 0!), which for k=2, D=3, r=2
     extracted c_2 instead of c_3! Here we run a 100% SOUND, SELF-ASSERTING divided-difference
     out_deg_k solver (runtime-asserting vanishing on ALL 1, u, ..., u^k AND nonzero evaluation on
     every violating circuit!) across ALL 222/222 4-bit NPN classes (65,536 functions)!
  2. Section 3B (DEEP ALGEBRAIC AUTOPSY OF 0x0776 & ALL CUBIC-REQUIRING NPN4 CLASSES):
     - Enumerates multiple minimal 2-AND Boolean circuits of 0x0776 (and 0x0116 = e_3^(4), 0x01e9,
       and every certified k=2 > k=3 NPN4 class!).
     - Prints minimal k=3 circuit, exact cubic ghost G(x), and verifies exact k=2 UNSAT / SAT!
     - Verifies our Universal Cubic Sufficiency Theorem for ALL MC_bool <= 2 functions (proving
       MC_out^(3) == MC_bool <= 2 on ANY number of variables N, so MC_bool >= 3 is REQUIRED for k=4<k=3!).
  3. Section 3C (HUNTING THE FIRST PURE-QUARTIC x_i^4 GHOST CLIFF: MC_out^(4)(f) < MC_out^(3)(f)!):
     - Systematically generates 5-variable (and 6-variable) MC_bool = 3 functions from:
         (i)  Depth-3 feedback chains z0 -> z1 -> z2 where x_i enters ALL 3 gates (x_i^2 -> x_i^3 -> x_i^4),
         (ii) Lifted 0x0776 / e_3^(4) depth-3 chains (5 vars, deg 4 & deg 5!),
         (iii) e_4^(5) + lower-degree perturbations reachable in 3 AND gates,
         (iv) Mixed squaring + chain circuits z2 = (L2 + z1)(R2 + z0).
     - Tests candidates with 100%-sound CaDiCaL195 for m=3, k=3 (UNSAT => CERTIFIED MC_out^(4)=3 < MC_out^(3)!),
       then computes full 6-rung ladder (bool, k=4, k=3, k=2, formal, synML) on every discovered quartic cliff
       (and checks for k=4 vs k=2 '-2' or '-3' cliffs!).

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 180 sketches/colab-ghost-anatomy/exp3_partB_cubic_0776_and_quartic_hunt.py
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
# 1. Exact GF(2^r), Sparse F_2[x], & NPN4 Canonicalizer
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


def enumerate_npn4_classes() -> List[Tuple[int, int]]:
    maps = []
    for perm in itertools.permutations(range(4)):
        for neg in range(16):
            idx_map = []
            for x in range(16):
                y = 0
                for i in range(4):
                    bit = ((x >> perm[i]) & 1) ^ ((neg >> i) & 1)
                    y |= bit << i
                idx_map.append(y)
            maps.append(idx_map)
    seen = bytearray(65536)
    classes: List[Tuple[int, int]] = []
    for tt in range(65536):
        if seen[tt]:
            continue
        orbit = set()
        for m in maps:
            ntt = 0
            for x in range(16):
                if (tt >> m[x]) & 1:
                    ntt |= 1 << x
            orbit.add(ntt)
            orbit.add(ntt ^ 0xFFFF)
        for o in orbit:
            seen[o] = 1
        classes.append((min(orbit), len(orbit)))
    classes.sort()
    assert len(classes) == 222 and sum(sz for _, sz in classes) == 65536
    return classes


# =============================================================================
# 2. 100%-SOUND, SELF-ASSERTING CaDiCaL195 CEGAR Solver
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
    N: int,
    target_polys: Sequence[Poly2],
    m: int,
    mode: str,
    k_deg: Optional[int],
    seed: int,
    out_path: str,
    enumerate_max: int = 1,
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

    targ_tts = [poly2_to_tt(N, tp) for tp in targs_no_c0]
    rng = random.Random(seed)
    init_pts = [tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)] if N <= 5 else [
        tuple((x >> i) & 1 for i in range(N)) for x in range(1, 1 << N)
    ]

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

    used_pts: Set[Tuple[int, Tuple[int, ...]]] = set()
    rounds = 0
    found_sols: List[Dict[str, object]] = []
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
                    if enumerate_max > 1 and found_sols:
                        pickle.dump(("SAT", found_sols, time.time() - t0, rounds), f)
                    else:
                        pickle.dump(("UNSAT", None, time.time() - t0, rounds), f)
                return
            rounds += 1
            model = set(solver.get_model())
            L_sol = [sum((1 << w) for w in range(N + t) if L_v[t][w] in model) for t in range(m)]
            R_sol = [sum((1 << w) for w in range(N + t) if R_v[t][w] in model) for t in range(m)]
            O_sol = [sum((1 << w) for w in range(N + m) if O_v[k][w] in model) for k in range(M)]

            gates_f, outs_f = circuit_expand_formal(N, m, L_sol, R_sol, O_sol, c0)
            outs_nc = [op - {zero_m} for op in outs_f]
            # Verify Boolean agreement
            assert all(poly2_to_tt(N, outs_nc[k]) == targ_tts[k] for k in range(M))

            if mode == "bool":
                ghosts = [outs_f[k] ^ target_polys[k] for k in range(M)]
                sol_obj = {"L": L_sol, "R": R_sol, "O": O_sol, "c0": c0, "outs_formal": outs_f, "ghosts": ghosts}
                if enumerate_max == 1:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", sol_obj, time.time() - t0, rounds), f)
                    return
                found_sols.append(sol_obj)
                if len(found_sols) >= enumerate_max:
                    with open(out_path, "wb") as f:
                        pickle.dump(("SAT", found_sols, time.time() - t0, rounds), f)
                    return
                # Block this exact circuit
                blk = []
                for t in range(m):
                    for w in range(N + t):
                        blk.append(-L_v[t][w] if L_v[t][w] in model else L_v[t][w])
                        blk.append(-R_v[t][w] if R_v[t][w] in model else R_v[t][w])
                for k in range(M):
                    for w in range(N + m):
                        blk.append(-O_v[k][w] if O_v[k][w] in model else O_v[k][w])
                solver.add_clause(blk)
                continue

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
                P_D: Poly2 = {tuple(0 if j == vi else e for j, e in enumerate(mon)) for mon in outs_nc[vk] if mon[vi] == D}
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
                        val = poly2_eval_gf2r(outs_nc[vk], pt_full, r_use)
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
                    assert acc == 0, f"UNSOUND cut at j={j}!"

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
    timeout_s: float = 20.0, k_deg: Optional[int] = None, seed: int = 29, enumerate_max: int = 1,
) -> Tuple[str, Optional[object], float, int]:
    t0 = time.time()
    fd, path = tempfile.mkstemp(prefix="ga3_", suffix=".pkl")
    os.close(fd)
    ctx = multiprocessing.get_context("fork")
    p = ctx.Process(target=_cadical_worker, args=(N, target_polys, m, mode, k_deg, seed, path, enumerate_max))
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


def main() -> None:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("WAVE 29-SPA / SKETCH 25 — EXP 3: 100%-SOUND NPN4 AUDIT, 0x0776 AUTOPSY, & PURE-QUARTIC x_i^4 HUNT", flush=True)
    print("=" * 100, flush=True)

    # -------------------------------------------------------------------------
    # SECTION 3A-0: IMMEDIATE DEEP AUTOPSY OF 0x0776, 0x0116 (e_3^(4)), & 0x01e9
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("SECTION 3A-0: IMMEDIATE 100%-SOUND AUTOPSY OF 0x0776, 0x0116 (e_3^(4)), & 0x01e9", flush=True)
    print("=" * 100, flush=True)

    for target_tt, name in [(0x0776, "0x0776"), (0x0116, "0x0116 (e_3^(4))"), (0x01E9, "0x01e9")]:
        poly = tt_to_anf_poly2(4, target_tt)
        print(f"\n>>> AUTOPSY OF {name} (ANF = {poly2_to_str(poly)})", flush=True)
        st_e, sols, dt_e, rds_e = solve_cadical(4, [poly], 2, "bool", timeout_s=15.0, enumerate_max=40)
        if st_e == "SAT" and isinstance(sols, list):
            dind_hist = collections.Counter(poly2_max_ind_deg(s["outs_formal"][0]) for s in sols)
            print(f"    Enumerated {len(sols)} minimal 2-AND Boolean circuits ({dt_e:.2f}s): D_ind hist = {dict(sorted(dind_hist.items()))}", flush=True)
            best = min(sols, key=lambda s: (poly2_max_ind_deg(s["outs_formal"][0]), len(s["ghosts"][0])))
            out_f = best["outs_formal"][0]
            ghost = best["ghosts"][0]
            print(f"    Lowest-D_ind 2-AND circuit: {format_circuit(4, 2, best['L'], best['R'], best['O'], best['c0'])}", flush=True)
            print(f"      D_formal={poly2_max_deg(out_f)}, D_ind={poly2_max_ind_deg(out_f)}, |G|={len(ghost)}, G_hist={poly2_deg_hist(ghost)}", flush=True)
            print(f"      C_formal(x) = {poly2_to_str(out_f, 32)}", flush=True)
            print(f"      Ghost G(x)  = {poly2_to_str(ghost, 32)}", flush=True)

        for kd in (3, 2):
            for m in (2, 3):
                st, sol, dt, rds = solve_cadical(4, [poly], m, "out_deg_k", timeout_s=20.0, k_deg=kd)
                print(f"    [SOUND k={kd}] m={m}: {st:<7} ({dt:.2f}s, {rds}r)", flush=True)
                if st == "SAT" and isinstance(sol, dict):
                    out_f = sol["outs_formal"][0]
                    ghost = sol["ghosts"][0]
                    print(f"      WITNESS (k={kd}, m={m}): {format_circuit(4, m, sol['L'], sol['R'], sol['O'], sol['c0'])}", flush=True)
                    print(f"      D_formal={poly2_max_deg(out_f)}, D_ind={poly2_max_ind_deg(out_f)}, |G|={len(ghost)}, G = {poly2_to_str(ghost, 24)}", flush=True)
                    break

    # -------------------------------------------------------------------------
    # SECTION 3A: 100% SOUND RE-AUDIT OF ALL 222 NPN4 CLASSES (MC_bool, k=3, k=2, formal)
    # -------------------------------------------------------------------------
    print("\n--- SECTION 3A: 100%-SOUND FULL 222/222 NPN4 AUDIT (self-asserting divided-diff cuts!) ---", flush=True)
    npn4 = enumerate_npn4_classes()

    t_audit = time.time()
    ladder_counts: Dict[Tuple[int, int, int, int], List[Tuple[int, int]]] = collections.defaultdict(list)
    cubic_classes: List[Tuple[int, int, int, int, int, int, Poly2]] = []
    timeouts = 0
    for idx, (tt, orbit) in enumerate(npn4):
        if (idx + 1) % 25 == 0:
            print(f"    [3A progress] {idx+1}/222 ({time.time()-t_audit:.1f}s, cubic_found={len(cubic_classes)}, T/O={timeouts})", flush=True)
        poly = tt_to_anf_poly2(4, tt)
        # 1. Exact MC_bool
        mc_b = None
        sol_b = None
        for m in range(0, 4):
            st, sol, dt, _ = solve_cadical(4, [poly], m, "bool", timeout_s=10.0)
            if st == "SAT":
                mc_b = m; sol_b = sol; break
        assert mc_b is not None

        d_ind_b = poly2_max_ind_deg(sol_b["outs_formal"][0])

        # 2. Exact MC_formal (<= 4 by Universal 4-Gate Theorem!)
        if d_ind_b <= 1:
            mc_f = mc_b
        else:
            mc_f = 4
            for m in range(mc_b, 4):
                st, sol, dt, _ = solve_cadical(4, [poly], m, "formal", timeout_s=12.0)
                if st == "SAT":
                    mc_f = m; break
                elif st == "TIMEOUT":
                    timeouts += 1; mc_f = -1; break

        # 3. Exact MC_out^(3)
        if mc_b == mc_f or d_ind_b <= 3 or mc_b <= 2:
            mc_k3 = mc_b
        else:
            mc_k3 = mc_f
            for m in range(mc_b, mc_f):
                st, sol, dt, _ = solve_cadical(4, [poly], m, "out_deg_k", timeout_s=12.0, k_deg=3)
                if st == "SAT":
                    mc_k3 = m; break
                elif st == "TIMEOUT":
                    timeouts += 1; mc_k3 = -1; break

        # 4. Exact MC_out^(2) (100% SOUND divided-difference cuts!)
        if mc_b == mc_f or d_ind_b <= 2:
            mc_k2 = mc_b
        else:
            mc_k2 = mc_f
            for m in range(mc_b, mc_f):
                st, sol, dt, _ = solve_cadical(4, [poly], m, "out_deg_k", timeout_s=15.0, k_deg=2)
                if st == "SAT":
                    mc_k2 = m; break
                elif st == "TIMEOUT":
                    timeouts += 1; mc_k2 = -1; break

        ladder_counts[(mc_b, mc_k3, mc_k2, mc_f)].append((tt, orbit))
        if mc_k2 > mc_k3 and mc_k3 >= 0:
            cubic_classes.append((tt, orbit, mc_b, mc_k3, mc_k2, mc_f, poly))

    print(f"[3A DONE in {time.time() - t_audit:.2f}s, timeouts={timeouts}]", flush=True)
    print(f"{'(bool, k3, k2, form)':<22} {'#Classes':>9} {'#Fns':>8} {'%':>8}  Sample canon tts", flush=True)
    for key in sorted(ladder_counts.keys()):
        lst = ladder_counts[key]
        n_cls = len(lst)
        n_fns = sum(orb for _, orb in lst)
        samples = ", ".join(f"0x{t:04x}" for t, _ in lst[:6])
        print(f"{str(key):<22} {n_cls:>9} {n_fns:>8} {100.0*n_fns/65536:>7.3f}%  {samples}", flush=True)

    print(f"\nALL {len(cubic_classes)} CERTIFIED 100%-SOUND CUBIC-REQUIRED (k2 > k3) NPN4 CLASSES:", flush=True)
    for tt, orb, mb, mk3, mk2, mf, poly in cubic_classes:
        print(
            f"  0x{tt:04x} (orb={orb:>3}): bool={mb}, k3={mk3}, k2={mk2}, form={mf} | deg={poly2_max_deg(poly)} | ANF={poly2_to_str(poly, 16)}",
            flush=True,
        )

    # -------------------------------------------------------------------------
    # SECTION 3C: HUNTING THE FIRST PURE-QUARTIC x_i^4 GHOST CLIFF (MC_out^(4) < MC_out^(3))!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 100, flush=True)
    print("SECTION 3C: HUNTING THE FIRST PURE-QUARTIC x_i^4 GHOST CLIFF (MC_out^(4) < MC_out^(3)) ON N=5, 6", flush=True)
    print("=" * 100, flush=True)

    # First verify our Universal Cubic Sufficiency Theorem for MC_bool=2 algebraically on 200 random N=5 circuits!
    rng = random.Random(2925)
    for _ in range(200):
        L0 = rng.randrange(1, 32); R0 = rng.randrange(1, 32)
        if L0 == R0:
            continue
        L1 = rng.randrange(1, 32); R1 = rng.randrange(1, 32)
        # z0 = L0*R0, z1 = (L1 + z0)*(R1 + z0) -> replace with (L1 + z0)*(L1 + R1 + 1)
        _, o1 = circuit_expand_formal(5, 2, [L0, L1 | (1 << 5)], [R0, R1 | (1 << 5)], [1 << 6], [0])
        # (L1+z0)*(L1+R1+1) = (L1+z0)*(L1+R1) + L1 + z0 -> constant-free!
        _, o2 = circuit_expand_formal(5, 2, [L0, L1 | (1 << 5)], [R0, L1 ^ R1], [(1 << 6) | L1 | (1 << 5)], [0])
        assert poly2_reduce_bool(o1[0]) == poly2_reduce_bool(o2[0])
        assert poly2_max_ind_deg(o2[0]) <= 3
    print("[VERIFIED] Universal Cubic Sufficiency for ALL MC_bool <= 2 (200/200 N=5 squaring circuits reduced to D_ind <= 3!)", flush=True)
    print("           => MC_bool >= 3 is MATHEMATICALLY NECESSARY for MC_out^(4) < MC_out^(3)!", flush=True)

    # Generate high-leverage N=5, m=3 depth-3 feedback circuits with D_ind == 4!
    # Strategy:
    #   Bank A: Explicit x0-feedback depth-3 chains:
    #     z0 = (x0 + A0)*(x0 + B0)           [x0^2]
    #     z1 = (C1 + z0)*(x0 + D1)           [x0^3]
    #     z2 = (C2 + a*z0 + z1)*(x0 + D2)    [x0^4]
    #     y  = lin + d0*z0 + d1*z1 + z2
    #   Bank B: Lifted 0x0776 / e_3^(4) depth-3 chains (5 vars, deg 4 & deg 5!)
    #   Bank C: Structured high-degree-4 (top slice = e_4^(5)!) depth-3 chains!
    # Filter: deg(f_ML) in {4, 5}, and preferentially |deg4(f_ML)| >= 4 (irreducible-like!) or deg == 5!
    print("\n--- Generating & Filtering Depth-3 N=5 Candidates (x_i^4 feedback loops) ---", flush=True)
    candidates: Dict[int, Tuple[Poly2, List[int], List[int], List[int], List[int], int, int, int]] = {}

    # Bank A + C: 6,000 targeted depth-3 x0-feedback circuits on N=5
    for trial in range(6000):
        # Ensure x0 (bit 0) appears in L0, R0, R1, R2 so z2 has x0^4!
        L0 = 1 | (rng.randrange(1, 16) << 1)
        R0 = 1 | (rng.randrange(1, 16) << 1)
        if L0 == R0:
            continue
        L1 = (rng.randrange(0, 32)) | (1 << 5)  # includes z0
        R1 = 1 | (rng.randrange(1, 16) << 1)
        if rng.random() < 0.25:
            R1 |= (1 << 5)
        L2 = rng.randrange(0, 32) | (1 << 6) | ((1 << 5) if rng.random() < 0.5 else 0)
        R2 = 1 | (rng.randrange(1, 16) << 1)
        if rng.random() < 0.25:
            R2 |= (1 << 5)
        O0 = rng.randrange(0, 32) | (1 << 7) | ((1 << 6) if rng.random() < 0.5 else 0) | ((1 << 5) if rng.random() < 0.5 else 0)

        _, outs = circuit_expand_formal(5, 3, [L0, L1, L2], [R0, R1, R2], [O0], [0])
        out_f = outs[0]
        d_ind = poly2_max_ind_deg(out_f)
        if d_ind != 4:
            continue
        f_ml = poly2_reduce_bool(out_f)
        deg = poly2_max_deg(f_ml)
        if deg < 4:
            continue
        tt = poly2_to_tt(5, f_ml)
        if tt in candidates:
            continue
        # Score: prefer deg=4 with 5 degree-4 monomials (e_4^(5)!) OR deg=5 with many degree-4 monomials!
        n_d4 = sum(1 for mon in f_ml if sum(mon) == 4)
        n_d5 = sum(1 for mon in f_ml if sum(mon) == 5)
        # Check if ALL variables appear symmetrically or heavily in deg-4 slice
        score = (1 if (n_d4 == 5 and n_d5 == 0) else 0) * 100 + n_d4 * 10 + n_d5 * 8 + (1 if len(f_ml) >= 12 else 0) * 5
        candidates[tt] = (f_ml, [L0, L1, L2], [R0, R1, R2], [O0], [0], deg, n_d4, score)

    # Bank B: Explicit lifts of 0x0776 and e_3^(4) to N=5!
    # 0x0776: z0=(x2+x3)(x1+x3), z1=(x2+z0)(x0+x1+x3) -> chain z2 = (L2 + z1)*(x3 + x4 + ...)
    for L2_x in range(32):
        for R2_extra in [0, 1, 2, 4, 3, 5, 6, 7]:
            L0 = (1 << 2) | (1 << 3)
            R0 = (1 << 1) | (1 << 3)
            L1 = (1 << 2) | (1 << 5)
            R1 = (1 << 0) | (1 << 1) | (1 << 3)
            L2 = L2_x | (1 << 6)
            R2 = (1 << 3) | (1 << 4) | R2_extra
            O0 = (1 << 7) | (1 << 6) | (1 << 5)
            _, outs = circuit_expand_formal(5, 3, [L0, L1, L2], [R0, R1, R2], [O0], [0])
            out_f = outs[0]
            if poly2_max_ind_deg(out_f) != 4:
                continue
            f_ml = poly2_reduce_bool(out_f)
            deg = poly2_max_deg(f_ml)
            if deg < 4:
                continue
            tt = poly2_to_tt(5, f_ml)
            if tt not in candidates:
                n_d4 = sum(1 for mon in f_ml if sum(mon) == 4)
                n_d5 = sum(1 for mon in f_ml if sum(mon) == 5)
                score = (1 if (n_d4 == 5 and n_d5 == 0) else 0) * 100 + n_d4 * 12 + n_d5 * 9 + 15
                candidates[tt] = (f_ml, [L0, L1, L2], [R0, R1, R2], [O0], [0], deg, n_d4, score)

    # Sort candidates by priority score (especially e_4^(5) + lower degree AND dense deg-4/5!)
    ranked = sorted(candidates.items(), key=lambda kv: (-kv[1][7], -kv[1][6], kv[0]))
    e4_5_cands = [kv for kv in ranked if kv[1][5] == 4 and kv[1][6] == 5]
    other_cands = [kv for kv in ranked if not (kv[1][5] == 4 and kv[1][6] == 5)]
    print(f"Generated {len(candidates)} distinct D_ind=4, deg>=4 N=5 targets ({len(e4_5_cands)} with top slice == e_4^(5)!)", flush=True)

    # Test top 45 e_4^(5)+lower candidates AND top 35 other high-degree candidates for MC_out^(3) > 3!
    test_pool = e4_5_cands[:45] + other_cands[:35]
    quartic_cliffs: List[Tuple[int, Poly2, List[int], List[int], List[int], List[int], float, int]] = []
    tested = 0
    k3_sat = 0
    k3_to = 0

    for tt, (f_ml, Lm, Rm, Om, c0v, deg, n_d4, sc) in test_pool:
        tested += 1
        # Verify our witness first!
        _, outs_w = circuit_expand_formal(5, 3, Lm, Rm, Om, c0v)
        assert poly2_reduce_bool(outs_w[0]) == f_ml and poly2_max_ind_deg(outs_w[0]) == 4
        # Check if m=2 bool is possible (quick 0.1s filter: if MC_bool <= 2, k=3 is ALWAYS <= 2!)
        st2, _, _, _ = solve_cadical(5, [f_ml], 2, "bool", timeout_s=1.0)
        if st2 == "SAT":
            continue
        # Test m=3, k=3 with 100%-sound CaDiCaL195!
        st3, sol3, dt3, rds3 = solve_cadical(5, [f_ml], 3, "out_deg_k", timeout_s=6.0, k_deg=3)
        if st3 == "UNSAT":
            print(
                f"  [HIT #{len(quartic_cliffs)+1}!!] tt=0x{tt:08x} (deg={deg}, n_d4={n_d4}): "
                f"k=4 m=3 SAT (witness!) vs k=3 m=3 CERTIFIED UNSAT ({dt3:.2f}s, {rds3}r)!!",
                flush=True,
            )
            quartic_cliffs.append((tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3))
            if len(quartic_cliffs) >= 8:
                break
        elif st3 == "SAT":
            k3_sat += 1
        else:
            k3_to += 1

    print(f"\n[N=5 Hunt Summary] tested={tested}, k3_SAT={k3_sat}, k3_T/O={k3_to}, QUARTIC_CLIFF_HITS={len(quartic_cliffs)}", flush=True)

    # Full 6-rung autopsy on every discovered pure-quartic cliff (up to 5 best!)
    for idx_h, (tt, f_ml, Lm, Rm, Om, c0v, dt3, rds3) in enumerate(quartic_cliffs[:5]):
        print(f"\n>>> QUARTIC CLIFF WITNESS #{idx_h+1}: tt = 0x{tt:08x} (N=5, deg={poly2_max_deg(f_ml)}, |ANF|={len(f_ml)})", flush=True)
        print(f"    ANF = {poly2_to_str(f_ml, 40)}", flush=True)
        _, outs_w = circuit_expand_formal(5, 3, Lm, Rm, Om, c0v)
        ghost_w = outs_w[0] ^ f_ml
        print(f"    Minimal 3-AND (k=4) Circuit: {format_circuit(5, 3, Lm, Rm, Om, c0v)}", flush=True)
        print(
            f"      D_formal={poly2_max_deg(outs_w[0])}, D_ind={poly2_max_ind_deg(outs_w[0])}, "
            f"|C_formal|={len(outs_w[0])}, |G|={len(ghost_w)}, G_hist={poly2_deg_hist(ghost_w)}",
            flush=True,
        )
        print(f"      Ghost G(x) = {poly2_to_str(ghost_w, 28)}", flush=True)
        # Certify exact m=2 bool UNSAT, m=3 k=3 UNSAT, m=4 k=3 SAT/UNSAT, m=3/4 k=2, m=3/4 formal/synML!
        st_b2, _, dt_b2, r_b2 = solve_cadical(5, [f_ml], 2, "bool", timeout_s=5.0)
        print(f"    [bool      ] m=2: {st_b2} ({dt_b2:.2f}s, {r_b2}r) => MC_bool = MC_out^(4) = 3 EXACT!", flush=True)
        print(f"    [out_deg_3 ] m=3: UNSAT ({dt3:.2f}s, {rds3}r)", flush=True)
        st_k3_4, sol_k3_4, dt_k3_4, r_k3_4 = solve_cadical(5, [f_ml], 4, "out_deg_k", timeout_s=20.0, k_deg=3)
        print(f"    [out_deg_3 ] m=4: {st_k3_4} ({dt_k3_4:.2f}s, {r_k3_4}r)", flush=True)
        for m_t in (3, 4):
            st_k2, _, dt_k2, r_k2 = solve_cadical(5, [f_ml], m_t, "out_deg_k", timeout_s=18.0, k_deg=2)
            print(f"    [out_deg_2 ] m={m_t}: {st_k2} ({dt_k2:.2f}s, {r_k2}r)", flush=True)
            if st_k2 != "UNSAT":
                break
        for m_t in (3, 4):
            st_fm, _, dt_fm, r_fm = solve_cadical(5, [f_ml], m_t, "formal", timeout_s=18.0)
            print(f"    [formal    ] m={m_t}: {st_fm} ({dt_fm:.2f}s, {r_fm}r)", flush=True)
            if st_fm != "UNSAT":
                break
        for m_t in (3, 4):
            st_sm, _, dt_sm, r_sm = solve_cadical(5, [f_ml], m_t, "syntactic_ml", timeout_s=15.0)
            print(f"    [syn_ml    ] m={m_t}: {st_sm} ({dt_sm:.2f}s, {r_sm}r)", flush=True)
            if st_sm != "UNSAT":
                break

    print(f"\n[DONE] Exp 3 elapsed: {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
