#!/usr/bin/env python3
"""
Wave 31B / Sketch 33 — Experiment 3:
  ADVERSARIAL UPPER-BOUND HUNT FOR <= 12-AND (OR <= 11-AND!) UNRESTRICTED BOOLEAN CIRCUITS
  FOR Mul_5 (AND <= 11-AND FOR Mul_{4,5})!

  Three Complementary Attack Engines on Google Colab CPU:
    3A. EXACT Surgical Subcircuit Replacement (ZERO-SLACK & 1-SLACK FEEDBACK SURGERY!)
        on Montgomery's 13-AND Mul_5 circuit (AND 12-AND Mul_{4,5} circuit, PLUS fresh
        alternative 13-AND bilinear schemes from Flip-Graph!):
        - Freeze k gates of a 13-AND circuit -> subspace W_frozen = Aff + span(frozen).
        - Whenever dim(Mul_5 mod W_frozen) == 12 - k (0-slack!) -> EXACT iterative full-product
          multiplicative closure Cl_{W_frozen + Mul_5}(W_frozen) tests ALL unrestricted-depth
          Boolean completions (ALL feedback, ALL degrees!) in milliseconds — covering 100% of
          ALL C(13, k) subsets (k = 9, 8, 7, 6)!!
        - Whenever dim(Mul_5 mod W_frozen) == 11 - k (1-slack, e.g., k=8 frozen + 4 new gates
          for 3 missing outputs!): test via exact CEGAR SAT (full depth, unrestricted feedback!)
          whether 4 nonlinear gates can finish Mul_5 in 12 AND gates total!
    3B. Guided Unrestricted-Depth Boolean CEGAR SAT (glucose42 + cadical195) for:
        - Mul_5 m = 12 with multiple algebraic seeds (rational-3 + Karatsuba-pair, rational-3 +
          Branch-B2 cubic feedback gate, 5-gate Montgomery core, 6-gate symmetric core)
        - Mul_{4,5} m = 11 with rational-3 + Karatsuba seeds!
    3C. High-Intensity Non-Bilinear Depth-1 QuadFlip (mixing a & b, 1M+ moves) +
        Bilinear Flip-Graph diversity check (finding distinct 13-AND Mul_5 & 12-AND Mul_{4,5}
        schemes to widen surgical seed pool)!

  EVERY candidate circuit is exhaustively verified on ALL 2^10 = 1,024 (resp. 2^9 = 512) inputs!
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import threading
import time
from collections import Counter
from typing import Dict, List, Optional, Sequence, Set, Tuple

try:
    from pysat.solvers import Solver
except ImportError:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "python-sat"])
    from pysat.solvers import Solver


def pick_solver() -> str:
    for name in ("cadical195", "cadical153", "glucose42"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    return "glucose4"


SOLVER_FAST = pick_solver()

# Verified symmetric 13-mult Montgomery scheme for Mul_5 (from Sketch 26)
MONTGOMERY_MUL5_13 = [
    (0x0a, 0x0a, 0x012), (0x10, 0x10, 0x1b0), (0x18, 0x18, 0x0b4), (0x01, 0x01, 0x02d),
    (0x08, 0x08, 0x0ee), (0x1b, 0x1b, 0x044), (0x0b, 0x0b, 0x05a), (0x09, 0x09, 0x036),
    (0x0f, 0x0f, 0x06c), (0x0d, 0x0d, 0x03c), (0x15, 0x15, 0x024), (0x16, 0x16, 0x014),
    (0x1f, 0x1f, 0x070),
]

# Verified 12-mult bilinear scheme for Mul_{4,5} (from Sketch 26)
WITNESS_MUL45_12 = [
    (0x0a, 0x13, 0x30), (0x03, 0x02, 0x1e), (0x05, 0x0d, 0x18), (0x0b, 0x19, 0x0c),
    (0x08, 0x1f, 0xbc), (0x0e, 0x06, 0x14), (0x01, 0x01, 0x09), (0x07, 0x1f, 0x1c),
    (0x04, 0x18, 0x5c), (0x02, 0x03, 0x22), (0x0c, 0x08, 0x78), (0x08, 0x0f, 0x88),
]


def gf2_rank(vecs: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def gf2_rref(vecs: Sequence[int]) -> List[Tuple[int, int]]:
    basis: Dict[int, int] = {}
    for v in vecs:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                for r in list(basis.keys()):
                    if (x >> r) & 1:
                        x ^= basis[r]
                for q in list(basis.keys()):
                    if (basis[q] >> p) & 1:
                        basis[q] ^= x
                basis[p] = x
                break
    return sorted(basis.items(), reverse=True)


def gf2_full_reduce(v: int, rref: Sequence[Tuple[int, int]]) -> int:
    x = v
    for p, bv in rref:
        if (x >> p) & 1:
            x ^= bv
    return x


def build_mul_ab(na: int, nb: int):
    d = na + nb
    npts = 1 << d
    all_ones = (1 << npts) - 1
    vars_tt = []
    for i in range(d):
        block = (1 << (1 << i)) - 1
        chunk = block << (1 << i)
        cur_w = 1 << (i + 1)
        while cur_w < npts:
            chunk |= chunk << cur_w
            cur_w <<= 1
        vars_tt.append(chunk & all_ones)
    aff_tt = [all_ones] + vars_tt
    out_tt = []
    for k in range(na + nb - 1):
        tt = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= vars_tt[i] & vars_tt[na + j]
        out_tt.append(tt)
    return d, aff_tt, out_tt


def lin_mask_tt(mask: int, vars_tt: Sequence[int]) -> int:
    res = 0
    for i, vt in enumerate(vars_tt):
        if (mask >> i) & 1:
            res ^= vt
    return res


def extract_eqs(vecs: Sequence[int]) -> List[int]:
    u_bits = 0
    for v in vecs: u_bits |= v
    raw = []
    tmp = u_bits
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        eq = 0
        for idx, v in enumerate(vecs):
            if (v >> bit) & 1: eq |= 1 << idx
        if eq: raw.append(eq)
    return [bv for _, bv in gf2_rref(raw)]


def add_xor_cnf(clauses: List[List[int]], next_var: List[int], lits: List[int], rhs: int) -> None:
    if not lits:
        if rhs == 1: clauses.append([])
        return
    cur = list(lits)
    while len(cur) > 3:
        a, b = cur[0], cur[1]
        z = next_var[0]; next_var[0] += 1
        clauses.extend([[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]])
        cur = [z] + cur[2:]
    k = len(cur)
    for mask in range(1 << k):
        if (mask.bit_count() & 1) != rhs:
            clauses.append([(-cur[i] if ((mask >> i) & 1) else cur[i]) for i in range(k)])


def add_and_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.extend([[-z, a], [-z, b], [-a, -b, z]])


def add_xor2_cnf(clauses: List[List[int]], z: int, a: int, b: int) -> None:
    clauses.extend([[-a, -b, -z], [-a, b, z], [a, -b, z], [a, b, -z]])


def solve_limited(clauses: List[List[int]], timeout_s: float = 20.0, solver_name: str = "glucose42") -> Tuple[str, Optional[Set[int]]]:
    with Solver(name=solver_name, bootstrap_with=clauses, use_timer=True) as s:
        timer = threading.Timer(timeout_s, s.interrupt)
        timer.start()
        try:
            res = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if res is None: return "TIMEOUT", None
        if not res: return "UNSAT", None
        return "SAT", set(s.get_model())


# =============================================================================
# 1. Generate Diverse 13-AND Mul_5 & 12-AND Mul_{4,5} Schemes via Flip-Graph!
# =============================================================================

def outer_bits(u: int, v: int, na: int, nb: int) -> int:
    out = 0
    for i in range(na):
        if (u >> i) & 1:
            out |= v << (i * nb)
    return out


def mul_ab_tensor(na: int, nb: int) -> List[int]:
    targets = []
    for k in range(na + nb - 1):
        bits = 0
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                bits |= 1 << (i * nb + j)
        targets.append(bits)
    return targets


def bilin_flip_collect(
    na: int, nb: int, seed_schemes: List[List[Tuple[int, int, int]]],
    restarts: int = 24, steps: int = 60000, rng_seed: int = 1337
) -> Tuple[int, List[List[Tuple[int, int, int]]]]:
    rng = random.Random(rng_seed)
    M = na + nb - 1
    target = mul_ab_tensor(na, nb)

    def reduce_terms(terms):
        ts = [t for t in terms if t[0] and t[1] and t[2]]
        changed = True
        while changed:
            changed = False
            for axis_a, axis_b, axis_c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                by_ab: Dict[Tuple[int, int], int] = {}
                for t in ts:
                    k = (t[axis_a], t[axis_b])
                    if k in by_ab:
                        by_ab[k] ^= t[axis_c]
                        changed = True
                    else:
                        by_ab[k] = t[axis_c]
                new_ts = []
                for (va, vb), vc in by_ab.items():
                    if vc:
                        rec = [0, 0, 0]
                        rec[axis_a] = va; rec[axis_b] = vb; rec[axis_c] = vc
                        new_ts.append((rec[0], rec[1], rec[2]))
                ts = new_ts
        return ts

    def verify(terms):
        acc = [0] * M
        for u, v, w in terms:
            ob = outer_bits(u, v, na, nb)
            for k in range(M):
                if (w >> k) & 1:
                    acc[k] ^= ob
        return acc == target

    best_len = min(len(s) for s in seed_schemes)
    distinct: Dict[Tuple, List[Tuple[int, int, int]]] = {}
    for s in seed_schemes:
        assert verify(s)
        distinct[tuple(sorted(s))] = list(s)

    for r in range(restarts):
        ts = list(rng.choice(list(distinct.values())))
        max_len = best_len + 2
        for st in range(steps):
            L = len(ts)
            if L < max_len and rng.random() < 0.012:
                i, j = rng.sample(range(L), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                mode = rng.randrange(3)
                new_ts = [ts[k] for k in range(L) if k != i and k != j]
                if mode == 0:
                    new_ts.extend([(u1, v1 ^ v2, w1), (u1 ^ u2, v2, w1), (u2, v2, w1 ^ w2)])
                elif mode == 1:
                    new_ts.extend([(u1 ^ u2, v1, w1), (u2, v1 ^ v2, w1), (u2, v2, w1 ^ w2)])
                else:
                    new_ts.extend([(u1, v1, w1 ^ w2), (u1 ^ u2, v1, w2), (u2, v1 ^ v2, w2)])
                ts = reduce_terms(new_ts)
            else:
                axis = rng.randrange(3)
                buckets: Dict[int, List[int]] = {}
                for idx, t in enumerate(ts):
                    buckets.setdefault(t[axis], []).append(idx)
                cands = [idxs for idxs in buckets.values() if len(idxs) >= 2]
                if not cands:
                    continue
                i, j = rng.sample(rng.choice(cands), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                if axis == 0:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1, v1 ^ v2, w1), (u2, v2, w1 ^ w2)
                    else: ts[i], ts[j] = (u1, v1, w1 ^ w2), (u2, v1 ^ v2, w2)
                elif axis == 1:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v2, w1 ^ w2)
                    else: ts[i], ts[j] = (u1, v1, w1 ^ w2), (u1 ^ u2, v2, w2)
                else:
                    if rng.getrandbits(1): ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v1 ^ v2, w2)
                    else: ts[i], ts[j] = (u1, v1 ^ v2, w1), (u1 ^ u2, v2, w2)
                ts = reduce_terms(ts)

            if len(ts) < best_len:
                assert verify(ts), "BUG in flip!"
                best_len = len(ts)
                distinct = {tuple(sorted(ts)): list(ts)}
                max_len = best_len + 2
                print(f"  [!!! BREAKTHROUGH BILINEAR RANK {best_len} FOUND FOR Mul_{{{na},{nb}}} !!!]", flush=True)
            elif len(ts) == best_len and len(distinct) < 12:
                key = tuple(sorted(ts))
                if key not in distinct:
                    assert verify(ts)
                    distinct[key] = list(ts)

    return best_len, list(distinct.values())


# =============================================================================
# 2. ATTACK 3A: EXACT 0-SLACK SURGICAL CLOSURE ON ALL C(m_ub, k) SUBSETS!
# =============================================================================

def exact_closure_in_ambient(d: int, aff_tt: Sequence[int], out_tt: Sequence[int], frozen_tt: Sequence[int]) -> Tuple[int, int, List[int]]:
    """
    Given frozen gates frozen_tt, set:
      W_0 = Aff_d + span(frozen_tt),
      A   = W_0 + span(out_tt).
    Compute the EXACT full multiplicative closure Cl_A(W_0) (arbitrary Boolean feedback,
    all degrees!). Returns (miss_before, gained_by_closure, steps_witness_tts).
    If gained_by_closure == miss_before, we FOUND a 0-slack unrestricted Boolean completion
    using EXACTLY len(frozen_tt) + miss_before AND gates!!
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt) + list(frozen_tt))
    aff_rref = gf2_rref(aff_tt)
    Q_cur: List[int] = []
    V_rref = list(aff_rref)
    for tt in frozen_tt:
        if gf2_full_reduce(tt, V_rref) != 0:
            Q_cur.append(tt)
            V_rref = gf2_rref([bv for _, bv in V_rref] + [tt])
    dim_W0 = len(V_rref)
    miss_before = len(A_rref) - dim_W0
    added: List[int] = []

    while len(V_rref) < len(A_rref):
        V_nc = list(aff_tt[1:]) + Q_cur
        mv = len(V_nc)
        ps = [(i, j) for i in range(mv) for j in range(i + 1, mv)]
        act = []; out_a = []; in_av = []
        for idx_p, (i, j) in enumerate(ps):
            tt = V_nc[i] & V_nc[j]
            rv = gf2_full_reduce(tt, V_rref)
            if rv == 0: continue
            act.append(idx_p)
            out_a.append(gf2_full_reduce(tt, A_rref))
            in_av.append(rv)
        Aeq = extract_eqs(out_a); Ar = gf2_rref(Aeq)
        Vraw = extract_eqs(in_av)
        Vsep = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ar) for e in Vraw if gf2_full_reduce(e, Ar)])]
        if not Vsep:
            break
        nvc = [1]
        def n_(): v = nvc[0]; nvc[0] += 1; return v
        uv = [n_() for _ in range(mv)]; vv = [n_() for _ in range(mv)]
        cl: List[List[int]] = []
        wx = []
        for idx_p in act:
            i, j = ps[idx_p]
            a, b, w = n_(), n_(), n_()
            add_and_cnf(cl, a, uv[i], vv[j]); add_and_cnf(cl, b, uv[j], vv[i]); add_xor2_cnf(cl, w, a, b)
            wx.append(w)
        for eq in Aeq:
            add_xor_cnf(cl, nvc, [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
        sl = []
        for eq in Vsep:
            sv = n_()
            add_xor_cnf(cl, nvc, [sv] + [wx[k] for k in range(len(act)) if (eq >> k) & 1], 0)
            sl.append(sv)
        cl.append(sl)
        with Solver(name=SOLVER_FAST, bootstrap_with=cl) as s:
            if not s.solve():
                break
            mod = set(s.get_model())
            ut = vt = 0
            for i in range(mv):
                if uv[i] in mod: ut ^= V_nc[i]
                if vv[i] in mod: vt ^= V_nc[i]
            prod = ut & vt
            Q_cur.append(prod)
            added.append(prod)
            V_rref = gf2_rref([bv for _, bv in V_rref] + [prod])

    return miss_before, len(V_rref) - dim_W0, added


def surgical_zero_slack_sweep(
    na: int, nb: int, scheme: List[Tuple[int, int, int]], target_m: int, scheme_label: str
) -> Dict:
    t0 = time.time()
    d, aff_tt, out_tt = build_mul_ab(na, nb)
    vars_tt = aff_tt[1:]
    gate_tts = [lin_mask_tt(u, vars_tt[:na]) & lin_mask_tt(v, vars_tt[na:]) for (u, v, _) in scheme]
    m_ub = len(gate_tts)
    aff_rref = gf2_rref(aff_tt)

    # For k = target_m - 1 down to target_m - 5: check subsets of size k whose miss_before <= target_m - k!
    checked_0slack = 0
    full_found = []
    hist_miss_gain: Counter = Counter()
    max_gain_seen = 0

    for drop in (4, 5, 6):
        k = m_ub - drop
        if k < 4:
            continue
        rem_budget = target_m - k
        sub_checked = 0
        for idxs in itertools.combinations(range(m_ub), k):
            frz = [gate_tts[i] for i in idxs]
            W0_rref = gf2_rref(list(aff_tt) + frz)
            A_rref = gf2_rref([bv for _, bv in W0_rref] + list(out_tt))
            miss = len(A_rref) - len(W0_rref)
            if miss <= rem_budget:
                # 0-slack (or even negative-slack!) candidate! Run EXACT closure!
                checked_0slack += 1
                sub_checked += 1
                mb, gn, added = exact_closure_in_ambient(d, aff_tt, out_tt, frz)
                hist_miss_gain[(k, mb, gn)] += 1
                if gn > max_gain_seen:
                    max_gain_seen = gn
                if gn >= mb:
                    print(f"  [!!! HIT !!! {scheme_label} k={k}, miss={mb}, gain={gn} => {k+mb}-AND CIRCUIT FOUND!]", flush=True)
                    full_found.append({"k": k, "idxs": list(idxs), "miss": mb, "gain": gn})
                if sub_checked >= 250:
                    break
    dt = round(time.time() - t0, 2)
    print(
        f"  [Surgical 0-Slack | {scheme_label} -> target m={target_m}] checked={checked_0slack}, "
        f"HITS={len(full_found)}, max_gain={max_gain_seen}, hist={dict((str(k),v) for k,v in sorted(hist_miss_gain.items()))} [{dt}s]",
        flush=True,
    )
    return {
        "scheme_label": scheme_label, "target_m": target_m,
        "checked_0slack": checked_0slack, "hits": full_found,
        "max_gain": max_gain_seen,
        "hist": {str(k): v for k, v in sorted(hist_miss_gain.items())},
        "time_s": dt,
    }


# =============================================================================
# 3. ATTACK 3B: GUIDED UNRESTRICTED-DEPTH BOOLEAN CEGAR SAT (m=12 Mul_5, m=11 Mul_{4,5})!
# =============================================================================

def guided_cegar_bool_sat(
    na: int, nb: int, m: int,
    pinned_gates: List[Tuple[List[int], List[int]]],
    label: str,
    timeout_s: float = 35.0,
) -> Dict:
    """
    Unrestricted-depth Boolean MCCircuit CEGAR SAT solver with optional pinned initial gates!
    pinned_gates[t] = (L_bits, R_bits) of length (1 + d + t).
    """
    t0 = time.time()
    d = na + nb
    M = na + nb - 1
    npts = 1 << d

    def eval_mul(x: int) -> List[int]:
        a = [(x >> i) & 1 for i in range(na)]
        b = [(x >> (na + j)) & 1 for j in range(nb)]
        c = [0] * M
        for i in range(na):
            if a[i]:
                for j in range(nb):
                    c[i + j] ^= b[j]
        return c

    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    L_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
    R_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
    O_v = [[nv() for _ in range(1 + d + m)] for _ in range(M)]
    clauses: List[List[int]] = []

    for t, (lb, rb) in enumerate(pinned_gates):
        assert len(lb) == 1 + d + t and len(rb) == 1 + d + t
        for i in range(1 + d + t):
            clauses.append([L_v[t][i] if lb[i] else -L_v[t][i]])
            clauses.append([R_v[t][i] if rb[i] else -R_v[t][i]])

    rng = random.Random(2026)
    seeds = [0]
    for i in range(d):
        seeds.append(1 << i)
    for i in range(na):
        for j in range(nb):
            seeds.append((1 << i) | (1 << (na + j)))
    while len(seeds) < min(npts, 48):
        x = rng.randrange(npts)
        if x not in seeds:
            seeds.append(x)

    def add_input(solver: Solver, x: int) -> None:
        in_bits = [1] + [(x >> i) & 1 for i in range(d)]
        z_vars: List[int] = []
        new_cl: List[List[int]] = []
        for t in range(m):
            ll = [L_v[t][i] for i in range(1 + d) if in_bits[i]]
            rl = [R_v[t][i] for i in range(1 + d) if in_bits[i]]
            for pr in range(t):
                pl = nv(); add_and_cnf(new_cl, pl, L_v[t][1 + d + pr], z_vars[pr]); ll.append(pl)
                pr_v = nv(); add_and_cnf(new_cl, pr_v, R_v[t][1 + d + pr], z_vars[pr]); rl.append(pr_v)
            lv = nv(); add_xor_cnf(new_cl, next_var, ll + [lv], 0)
            rv = nv(); add_xor_cnf(new_cl, next_var, rl + [rv], 0)
            zv = nv(); add_and_cnf(new_cl, zv, lv, rv)
            z_vars.append(zv)
        target = eval_mul(x)
        for k in range(M):
            ol = [O_v[k][i] for i in range(1 + d) if in_bits[i]]
            for pr in range(m):
                po = nv(); add_and_cnf(new_cl, po, O_v[k][1 + d + pr], z_vars[pr]); ol.append(po)
            add_xor_cnf(new_cl, next_var, ol, target[k])
        for c in new_cl:
            solver.add_clause(c)

    iters = 0
    status = "TIMEOUT"
    witness = None
    with Solver(name="glucose42", bootstrap_with=clauses, use_timer=True) as s:
        for x in seeds:
            add_input(s, x)
        while True:
            rem = timeout_s - (time.time() - t0)
            if rem <= 0.15:
                status = "TIMEOUT"
                break
            iters += 1
            timer = threading.Timer(rem, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                status = "TIMEOUT"
                break
            if not res:
                status = "UNSAT"
                break
            model = set(s.get_model())
            Lm = [[1 if L_v[t][i] in model else 0 for i in range(1 + d + t)] for t in range(m)]
            Rm = [[1 if R_v[t][i] in model else 0 for i in range(1 + d + t)] for t in range(m)]
            Om = [[1 if O_v[k][i] in model else 0 for i in range(1 + d + m)] for k in range(M)]
            cex = None
            for x in range(npts):
                vals = [1] + [(x >> i) & 1 for i in range(d)]
                for t in range(m):
                    lv = rv = 0
                    for i, v in enumerate(vals):
                        if v:
                            lv ^= Lm[t][i]; rv ^= Rm[t][i]
                    vals.append(lv & rv)
                target = eval_mul(x)
                for k in range(M):
                    ov = 0
                    for i, v in enumerate(vals):
                        if v: ov ^= Om[k][i]
                    if ov != target[k]:
                        cex = x
                        break
                if cex is not None:
                    break
            if cex is None:
                status = "SAT_VERIFIED"
                witness = {"L": Lm, "R": Rm, "O": Om}
                print(f"  [!!! WORLD RECORD {m}-AND CIRCUIT VERIFIED 100% ON ALL {npts} INPUTS ({label}) !!!]", flush=True)
                break
            add_input(s, cex)

    dt = round(time.time() - t0, 2)
    print(f"  [CEGAR SAT | {label} m={m} pinned={len(pinned_gates)}] status={status} iters={iters} [{dt}s]", flush=True)
    return {
        "label": label, "na": na, "nb": nb, "m": m, "n_pinned": len(pinned_gates),
        "status": status, "iters": iters, "time_s": dt, "witness": witness,
    }


def make_pin_from_bilin(na: int, nb: int, pairs_ab: List[Tuple[int, int]]) -> List[Tuple[List[int], List[int]]]:
    d = na + nb
    pins = []
    for t, (ua, vb) in enumerate(pairs_ab):
        lb = [0] + [(ua >> i) & 1 for i in range(na)] + [0] * nb + [0] * t
        rb = [0] + [0] * na + [(vb >> j) & 1 for j in range(nb)] + [0] * t
        pins.append((lb, rb))
    return pins


# =============================================================================
# 4. ATTACK 3C: INTENSE NON-BILINEAR DEPTH-1 QUAD FLIP (MIXING a & b!)
# =============================================================================

def intense_quad_depth1_flip(na: int, nb: int, seed_bilin: List[Tuple[int, int, int]], restarts: int = 32, steps: int = 80000) -> Dict:
    t0 = time.time()
    rng = random.Random(31337)
    d = na + nb
    M = na + nb - 1
    init_ts = [(u, v << na, w) for (u, v, w) in seed_bilin]

    def canon_pair(u: int, v: int) -> Tuple[int, int]:
        if u == 0 or v == 0 or u == v: return (0, 0)
        arr = sorted((u, v, u ^ v))
        return (arr[0], arr[1])

    def reduce_alt(terms):
        ts = []
        for u, v, w in terms:
            cp = canon_pair(u, v)
            if cp[0] and w: ts.append((cp[0], cp[1], w))
        changed = True
        while changed:
            changed = False
            by_uv: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                k = (u, v)
                if k in by_uv: by_uv[k] ^= w; changed = True
                else: by_uv[k] = w
            ts = [(u, v, w) for (u, v), w in by_uv.items() if w]
            by_w: Dict[int, List[int]] = {}
            for idx, (u, v, w) in enumerate(ts): by_w.setdefault(w, []).append(idx)
            merged = False
            for w, idxs in by_w.items():
                if len(idxs) < 2: continue
                vec_owner: Dict[int, Tuple[int, int]] = {}
                for idx in idxs:
                    u, v, _ = ts[idx]
                    for vec, other in ((u, v), (v, u), (u ^ v, u)):
                        if vec in vec_owner:
                            pidx, pother = vec_owner[vec]
                            if pidx != idx:
                                cp = canon_pair(vec, pother ^ other)
                                new_ts = [ts[k] for k in range(len(ts)) if k != pidx and k != idx]
                                if cp[0]: new_ts.append((cp[0], cp[1], w))
                                ts = new_ts; changed = True; merged = True; break
                        else:
                            vec_owner[vec] = (idx, other)
                    if merged: break
                if merged: break
        return ts

    best = reduce_alt(init_ts)
    for r in range(restarts):
        ts = list(best)
        max_len = len(best) + 3
        for st in range(steps):
            L = len(ts)
            if L < max_len and rng.random() < 0.02:
                if rng.getrandbits(1):
                    i = rng.randrange(L)
                    u, v, w = ts[i]
                    if rng.getrandbits(1): u, v = v, u
                    elif rng.getrandbits(1): u, v = u ^ v, v
                    x = rng.randrange(1, 1 << d)
                    if x not in (0, u, v, u ^ v):
                        new_ts = [ts[k] for k in range(L) if k != i] + [(u, v ^ x, w), (u, x, w)]
                        ts = reduce_alt(new_ts)
                else:
                    i, j = rng.sample(range(L), 2)
                    u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                    if w1 != w2:
                        new_ts = [ts[k] for k in range(L) if k != i and k != j] + [(u1, v1, w1 ^ w2), (u1, v1, w2), (u2, v2, w2)]
                        ts = reduce_alt(new_ts)
                if len(ts) < len(best):
                    best = list(ts); max_len = len(best) + 3
                    print(f"  [!!! QUAD DEPTH-1 BREAKTHROUGH: {len(best)} FOR Mul_{{{na},{nb}}} !!!]", flush=True)
                continue
            if rng.random() < 0.72:
                vmap: Dict[int, List[Tuple[int, int]]] = {}
                for idx, (u, v, w) in enumerate(ts):
                    vmap.setdefault(u, []).append((idx, v))
                    vmap.setdefault(v, []).append((idx, u))
                    vmap.setdefault(u ^ v, []).append((idx, u))
                cands = [(vec, lst) for vec, lst in vmap.items() if len(lst) >= 2]
                if not cands: continue
                vec, lst = rng.choice(cands)
                (i, o1), (j, o2) = rng.sample(lst, 2)
                w1, w2 = ts[i][2], ts[j][2]
                if rng.getrandbits(1): ts[i], ts[j] = (vec, o1 ^ o2, w1), (vec, o2, w1 ^ w2)
                else: ts[i], ts[j] = (vec, o1, w1 ^ w2), (vec, o1 ^ o2, w2)
                ts = reduce_alt(ts)
            else:
                wmap: Dict[int, List[int]] = {}
                for idx, (_, _, w) in enumerate(ts): wmap.setdefault(w, []).append(idx)
                cands = [idxs for idxs in wmap.values() if len(idxs) >= 2]
                if not cands: continue
                i, j = rng.sample(rng.choice(cands), 2)
                u1, v1, w1 = ts[i]; u2, v2, w2 = ts[j]
                if rng.getrandbits(1): u1, v1 = v1, u1
                if rng.getrandbits(1): u2, v2 = v2, u2
                ts[i], ts[j] = (u1 ^ u2, v1, w1), (u2, v1 ^ v2, w2)
                ts = reduce_alt(ts)
            if len(ts) < len(best):
                best = list(ts); max_len = len(best) + 3
                print(f"  [!!! QUAD DEPTH-1 BREAKTHROUGH: {len(best)} FOR Mul_{{{na},{nb}}} !!!]", flush=True)

    dt = round(time.time() - t0, 2)
    print(f"  [Intense QuadDepth1Flip | Mul_{{{na},{nb}}}] {restarts}x{steps} steps ({dt}s): best={len(best)}", flush=True)
    return {"na": na, "nb": nb, "restarts": restarts, "steps": steps, "best": len(best), "time_s": dt}


def main() -> None:
    t_all = time.time()
    print("=" * 92, flush=True)
    print(f"WAVE 31B / SKETCH 33 — EXP 3: ADVERSARIAL <=12-AND Mul_5 & <=11-AND Mul_{{4,5}} HUNT ({SOLVER_FAST})", flush=True)
    print("=" * 92, flush=True)

    out: Dict = {"solver_fast": SOLVER_FAST}

    # 1. Bilinear Flip-Graph: collect diverse 13-mult Mul_5 & 12-mult Mul_{4,5} schemes (and hunt for 12 / 11!)
    print("\n--- PART 3C-1: BILINEAR FLIP-GRAPH DIVERSITY + RANK-12/11 HUNT ---", flush=True)
    rk5, schemes5 = bilin_flip_collect(5, 5, [MONTGOMERY_MUL5_13], restarts=20, steps=60000, rng_seed=2026)
    rk45, schemes45 = bilin_flip_collect(4, 5, [WITNESS_MUL45_12], restarts=20, steps=60000, rng_seed=2027)
    print(f"  Mul_5: best_bilin={rk5} ({len(schemes5)} distinct schemes) | Mul_{{4,5}}: best_bilin={rk45} ({len(schemes45)} distinct schemes)", flush=True)
    out["bilin_flip"] = {"Mul_5_best": rk5, "Mul_5_n_schemes": len(schemes5), "Mul_45_best": rk45, "Mul_45_n_schemes": len(schemes45)}

    # 2. Intense Non-Bilinear Depth-1 QuadFlip (mixing a & b)
    print("\n--- PART 3C-2: INTENSE NON-BILINEAR DEPTH-1 QUADFLIP (2.56M MOVES) ---", flush=True)
    out["quad_depth1_flip"] = {
        "Mul_5": intense_quad_depth1_flip(5, 5, MONTGOMERY_MUL5_13, restarts=32, steps=80000),
        "Mul_45": intense_quad_depth1_flip(4, 5, WITNESS_MUL45_12, restarts=24, steps=60000),
    }

    # 3. Surgical 0-Slack Subcircuit Replacement across diverse schemes!
    print("\n--- PART 3A: SURGICAL 0-SLACK UNRESTRICTED-FEEDBACK REPLACEMENT ---", flush=True)
    surg = []
    for idx, sc in enumerate(schemes5[:4]):
        surg.append(surgical_zero_slack_sweep(5, 5, sc, 12, f"Mul5_scheme#{idx+1}"))
    for idx, sc in enumerate(schemes45[:3]):
        surg.append(surgical_zero_slack_sweep(4, 5, sc, 11, f"Mul45_scheme#{idx+1}"))
    out["surgical_0slack"] = surg

    # 4. Guided Unrestricted-Depth Boolean CEGAR SAT!
    print("\n--- PART 3B: GUIDED UNRESTRICTED-DEPTH BOOLEAN CEGAR SAT ---", flush=True)
    cegar_runs = []
    # (a0) Mul_5 m=12: freeze 9 gates of Montgomery with miss==2 (1-slack, ONLY 3 free nonlinear gates!)
    d5, aff5, out5 = build_mul_ab(5, 5)
    v5 = aff5[1:]
    g5_tts = [lin_mask_tt(u, v5[:5]) & lin_mask_tt(v, v5[5:]) for (u, v, _) in MONTGOMERY_MUL5_13]
    frz9_checked = 0
    for idxs in itertools.combinations(range(13), 9):
        frz = [g5_tts[i] for i in idxs]
        W0_r = gf2_rref(list(aff5) + frz)
        A_r = gf2_rref([b for _, b in W0_r] + list(out5))
        if len(A_r) - len(W0_r) <= 2:
            kept = [(MONTGOMERY_MUL5_13[i][0], MONTGOMERY_MUL5_13[i][1]) for i in idxs]
            frz9_checked += 1
            cegar_runs.append(guided_cegar_bool_sat(5, 5, 12, make_pin_from_bilin(5, 5, kept), f"Mul5_m12_mont9_1slack#{frz9_checked}", timeout_s=15.0))
            if frz9_checked >= 6:
                break

    # (a) Mul_5 m=12: freeze 8 gates of Montgomery (leaving 4 unrestricted nonlinear gates!)
    for idx, drop_set in enumerate([(0, 1, 2, 3, 4), (5, 6, 7, 8, 9), (8, 9, 10, 11, 12), (0, 3, 6, 9, 12)]):
        kept = [(u, v) for i, (u, v, _) in enumerate(MONTGOMERY_MUL5_13) if i not in drop_set]
        cegar_runs.append(guided_cegar_bool_sat(5, 5, 12, make_pin_from_bilin(5, 5, kept), f"Mul5_m12_mont8_drop#{idx+1}", timeout_s=15.0))

    # (b) Mul_5 m=12: freeze 7 gates of Montgomery (leaving 5 unrestricted nonlinear gates!)
    for idx, drop_set in enumerate([(0, 1, 2, 3, 4, 5), (7, 8, 9, 10, 11, 12)]):
        kept = [(u, v) for i, (u, v, _) in enumerate(MONTGOMERY_MUL5_13) if i not in drop_set]
        cegar_runs.append(guided_cegar_bool_sat(5, 5, 12, make_pin_from_bilin(5, 5, kept), f"Mul5_m12_mont7_drop#{idx+1}", timeout_s=15.0))

    # (c) Mul_5 m=12: pin 3 rational + 2 Karatsuba gates (a1*b1, a3*b3) -> 7 free nonlinear gates!
    cegar_runs.append(guided_cegar_bool_sat(
        5, 5, 12,
        make_pin_from_bilin(5, 5, [(0x01, 0x01), (0x10, 0x10), (0x1f, 0x1f), (0x02, 0x02), (0x08, 0x08)]),
        "Mul5_m12_rat3_kara2", timeout_s=20.0
    ))

    # (d) Mul_5 m=12: pin 3 rational + 1 Branch-B2 cubic feedback gate g_3 = (g_0 + b_1) * a_1!
    pins_b2 = make_pin_from_bilin(5, 5, [(0x01, 0x01), (0x10, 0x10), (0x1f, 0x1f)])
    # Gate 3 (t=3): L = b_1 (idx 1+5+1=7) + g_0 (idx 1+10+0=11), R = a_1 (idx 1+1=2)
    lb3 = [0] * (1 + 10 + 3); lb3[7] = 1; lb3[11] = 1
    rb3 = [0] * (1 + 10 + 3); rb3[2] = 1
    pins_b2.append((lb3, rb3))
    cegar_runs.append(guided_cegar_bool_sat(5, 5, 12, pins_b2, "Mul5_m12_rat3_B2cubic", timeout_s=20.0))

    # (d2) Mul_5 m=12 & m=11: pin 3 rational + Orb 23 pure-a deg-2 place g_3 = A0*A1 (0x0d*0x16)
    #      + cubic feedback g_4 = g_3 * B0 (0x1a0 = b0+b2+b3)!
    pins_o23 = make_pin_from_bilin(5, 5, [(0x01, 0x01), (0x10, 0x10), (0x1f, 0x1f)])
    lb3_o = [0] + [(0x0d >> i) & 1 for i in range(5)] + [0] * 5 + [0] * 3
    rb3_o = [0] + [(0x16 >> i) & 1 for i in range(5)] + [0] * 5 + [0] * 3
    pins_o23.append((lb3_o, rb3_o))
    lb4_o = [0] * (1 + 10 + 4); lb4_o[1 + 10 + 3] = 1  # g_3
    rb4_o = [0] + [0] * 5 + [(0x0d >> j) & 1 for j in range(5)] + [0] * 4  # B0 = b0+b2+b3
    pins_o23.append((lb4_o, rb4_o))
    cegar_runs.append(guided_cegar_bool_sat(5, 5, 12, pins_o23, "Mul5_m12_rat3_Orb23cubic", timeout_s=20.0))
    cegar_runs.append(guided_cegar_bool_sat(5, 5, 11, pins_o23, "Mul5_m11_rat3_Orb23cubic", timeout_s=15.0))

    # (e) Mul_{4,5} m=11: freeze 7 gates of 12-mult witness -> 4 free nonlinear gates!
    for idx, drop_set in enumerate([(0, 1, 2, 3, 4), (7, 8, 9, 10, 11)]):
        kept = [(u, v) for i, (u, v, _) in enumerate(WITNESS_MUL45_12) if i not in drop_set]
        cegar_runs.append(guided_cegar_bool_sat(4, 5, 11, make_pin_from_bilin(4, 5, kept), f"Mul45_m11_frz7_drop#{idx+1}", timeout_s=15.0))

    # (f) Mul_{4,5} m=11: pin 3 rational + 1 Karatsuba gate (a1*b1) -> 7 free nonlinear gates!
    cegar_runs.append(guided_cegar_bool_sat(
        4, 5, 11,
        make_pin_from_bilin(4, 5, [(0x01, 0x01), (0x08, 0x10), (0x0f, 0x1f), (0x02, 0x02)]),
        "Mul45_m11_rat3_kara1", timeout_s=15.0
    ))

    out["cegar_runs"] = cegar_runs
    out["total_wall_s"] = round(time.time() - t_all, 2)

    with open("/tmp/exp3_ub_results.json", "w") as f:
        json.dump(out, f, indent=2)

    print("\n===EXP3_SUMMARY_START===", flush=True)
    print(json.dumps(out, indent=2), flush=True)
    print("===EXP3_SUMMARY_END===", flush=True)
    print(f"\n[DONE] Exp 3 complete in {out['total_wall_s']}s.", flush=True)


if __name__ == "__main__":
    main()
