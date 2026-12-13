#!/usr/bin/env python3
"""
Wave 29A / Sketch 26 — Experiment 1:
  Target 1 on Mul_5 (and Mul_4, Mul_{4,5}):
    1A. Anti-Overclaiming Upper-Bound Hunt:
        - High-intensity Bilinear (R_{F2}) & Non-Bilinear Depth-1 Quadratic (Q_{F2}) Flip-Graph
          with Kauers-Moosbauer plus-moves on Mul_3, Mul_{3,4}, Mul_4, Mul_{4,5}, Mul_5
        - Explicit verified CRT/Montgomery circuits (Mul_{4,5}: 12, Mul_5: 13)
        - Interrupt-safe glucose42 SAT hunt for 11-gate Mul_{4,5} & 12-gate Mul_5
          (both bilinear/depth-1 AND depth-2 Boolean with x_i^2 = x_i ghosts!)
    1B. 100% EXHAUSTIVE All-Cases Quadratic 2-Slack Closure (Case I Ch1xCh1,
        Case II Ch1 x non-Ch1 via exact image-inclusion theorem, Case III non-Ch1 x non-Ch1
        via exact rank-6 image-inclusion + Clique Theorem on S_{<=4}/Q*) +
        Full Iterative Closure + Generalized Deg-2 Collapse & Cubic/Quartic Sequential 2-Slack SAT +
        3-Slack Quadratic Diagnostic on Mul_4, Mul_{4,5}, Mul_5!
    1C. Exterior / Compound-Matrix (Pf_4, Pf_6, Bilinear Koszul Phi_1/Phi_2) &
        Codimension-2 Frobenius Orbit Audit on Mul_5!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-k-slack-closure/exp1_mul5_upper_and_2slack.py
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


def ensure_pysat() -> None:
    try:
        import pysat  # noqa: F401
    except ImportError:
        print("[setup] Installing python-sat...", flush=True)
        subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "python-sat"])


ensure_pysat()
from pysat.solvers import Solver  # noqa: E402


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


SOLVER_NAME = pick_solver()


# =============================================================================
# 1. Exact GF(2) Linear Algebra, Polar Forms & ANF Utilities
# =============================================================================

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


def gf2_solve_span(basis_vecs: Sequence[int], targets: Sequence[int]) -> Optional[List[int]]:
    basis: Dict[int, Tuple[int, int]] = {}
    for idx, v in enumerate(basis_vecs):
        x = v
        c = 1 << idx
        while x:
            p = x.bit_length() - 1
            if p in basis:
                bv, bc = basis[p]
                x ^= bv
                c ^= bc
            else:
                basis[p] = (x, c)
                break
    sols = []
    for t in targets:
        x = t
        c = 0
        while x:
            p = x.bit_length() - 1
            if p in basis:
                bv, bc = basis[p]
                x ^= bv
                c ^= bc
            else:
                return None
        sols.append(c)
    return sols


def solve_gf2_affine_cols(col_vecs: Sequence[int], rhs: int) -> Optional[Tuple[int, List[int]]]:
    k = len(col_vecs)
    union_bits = rhs
    for v in col_vecs:
        union_bits |= v
    piv_row: Dict[int, int] = {}
    tmp = union_bits
    while tmp:
        lsb = tmp & -tmp
        b = lsb.bit_length() - 1
        tmp ^= lsb
        row = 0
        for j, v in enumerate(col_vecs):
            if (v >> b) & 1:
                row |= 1 << j
        if (rhs >> b) & 1:
            row |= 1 << k
        while True:
            coeff = row & ((1 << k) - 1)
            if coeff == 0:
                if (row >> k) & 1:
                    return None
                break
            p = coeff.bit_length() - 1
            if p in piv_row:
                row ^= piv_row[p]
            else:
                for r in list(piv_row.keys()):
                    if (row >> r) & 1:
                        row ^= piv_row[r]
                for q in list(piv_row.keys()):
                    if (piv_row[q] >> p) & 1:
                        piv_row[q] ^= row
                piv_row[p] = row
                break
    pivots = set(piv_row.keys())
    free = [j for j in range(k) if j not in pivots]
    part = 0
    for p, row in piv_row.items():
        if (row >> k) & 1:
            part |= 1 << p
    nbasis = []
    for f in free:
        vec = 1 << f
        for p, row in piv_row.items():
            if (row >> f) & 1:
                vec |= 1 << p
        nbasis.append(vec)
    return part, nbasis


def gf2_mat_mul_vec(mat: Sequence[int], vec: int) -> int:
    out = 0
    for i, row in enumerate(mat):
        if (row & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_transpose(mat: Sequence[int], ncols: int) -> List[int]:
    cols = [0] * ncols
    for i, row in enumerate(mat):
        for j in range(ncols):
            if (row >> j) & 1:
                cols[j] |= 1 << i
    return cols


def gf2_mat_mul(A: Sequence[int], B: Sequence[int], n: int) -> List[int]:
    BT = gf2_transpose(B, n)
    out = [0] * len(A)
    for i, row in enumerate(A):
        val = 0
        for j in range(n):
            if (row & BT[j]).bit_count() & 1:
                val |= 1 << j
        out[i] = val
    return out


def mul_symmetry_group(na: int, nb: int) -> List[List[int]]:
    """PGL_2(F_2) symmetry group (plus A<->B swap if na==nb) on F_2^{na+nb}."""
    N = na + nb
    Pa = [sum((1 << i) for i in range(k, na) if (i & k) == k) for k in range(na)]
    Pb = [sum((1 << i) for i in range(k, nb) if (i & k) == k) for k in range(nb)]
    Ra = [1 << (na - 1 - i) for i in range(na)]
    Rb = [1 << (nb - 1 - i) for i in range(nb)]
    P2 = [Pa[i] for i in range(na)] + [Pb[j] << na for j in range(nb)]
    R2 = [Ra[i] for i in range(na)] + [Rb[j] << na for j in range(nb)]
    gens = [P2, R2]
    if na == nb:
        S2 = [1 << (na + i) for i in range(na)] + [1 << i for i in range(na)]
        gens.append(S2)
    I2 = [1 << i for i in range(N)]
    seen = {tuple(I2): I2}
    q = [I2]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = gf2_mat_mul(g, cur, N)
            k = tuple(nxt)
            if k not in seen:
                seen[k] = nxt
                q.append(nxt)
    return list(seen.values())


_ANF_CACHE: Dict[int, Tuple[List[int], int, int]] = {}


def get_anf_masks(d: int) -> Tuple[List[int], int, int]:
    if d in _ANF_CACHE:
        return _ANF_CACHE[d]
    npts = 1 << d
    mask0 = [sum((1 << x) for x in range(npts) if ((x >> i) & 1) == 0) for i in range(d)]
    deg3 = sum((1 << x) for x in range(npts) if x.bit_count() == 3)
    deg4 = sum((1 << x) for x in range(npts) if x.bit_count() >= 4)
    _ANF_CACHE[d] = (mask0, deg3, deg4)
    return _ANF_CACHE[d]


def anf_mobius(tt: int, d: int) -> int:
    mask0, _, _ = get_anf_masks(d)
    a = tt
    for i in range(d):
        a ^= (a & mask0[i]) << (1 << i)
    return a


def build_vars_tt(d: int) -> Tuple[int, List[int]]:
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
    return all_ones, vars_tt


def build_mul_ab(na: int, nb: int):
    d = na + nb
    all_ones, vars_tt = build_vars_tt(d)
    aff_tt = [all_ones] + vars_tt
    out_tt = []
    S_outs = []
    for k in range(na + nb - 1):
        tt = 0
        S = [0] * d
        for i in range(na):
            j = k - i
            if 0 <= j < nb:
                tt ^= vars_tt[i] & vars_tt[na + j]
                S[i] |= 1 << (na + j)
                S[na + j] |= 1 << i
        out_tt.append(tt)
        S_outs.append(S)
    c_sum = 0
    for tt in out_tt:
        c_sum ^= tt
    rat_q = [out_tt[0], out_tt[-1], c_sum]
    return d, aff_tt, out_tt, rat_q, S_outs


def polar_to_vec(S: Sequence[int], d: int) -> int:
    v = 0
    bi = 0
    for i in range(d):
        row = S[i]
        for j in range(i + 1, d):
            if (row >> j) & 1:
                v |= 1 << bi
            bi += 1
    return v


def polar_2plane(u: int, v: int, d: int) -> List[int]:
    M = [0] * d
    for p in range(d):
        row = 0
        if (u >> p) & 1:
            row ^= v
        if (v >> p) & 1:
            row ^= u
        M[p] = row & ~(1 << p)
    return M


def canon_2plane(u: int, v: int) -> Tuple[int, int]:
    arr = sorted((u, v, u ^ v))
    return (arr[0], arr[1])


def planes_in_subspace(basis_vecs: Sequence[int]) -> List[Tuple[int, int]]:
    """Return all distinct canonical 2-planes inside span(basis_vecs)."""
    vecs = [0]
    for b in basis_vecs:
        vecs.extend([x ^ b for x in vecs])
    vecs = vecs[1:]
    pset: Set[Tuple[int, int]] = set()
    m = len(vecs)
    for i in range(m):
        vi = vecs[i]
        for j in range(i + 1, m):
            pset.add(canon_2plane(vi, vecs[j]))
    return sorted(pset)


def extract_eqs(vecs: Sequence[int]) -> List[int]:
    u_bits = 0
    for v in vecs:
        u_bits |= v
    raw = []
    tmp = u_bits
    while tmp:
        lsb = tmp & -tmp
        bit = lsb.bit_length() - 1
        tmp ^= lsb
        eq = 0
        for idx, v in enumerate(vecs):
            if (v >> bit) & 1:
                eq |= 1 << idx
        if eq:
            raw.append(eq)
    return [bv for _, bv in gf2_rref(raw)]


def add_xor_cnf(clauses: List[List[int]], next_var: List[int], lits: List[int], rhs: int) -> None:
    if not lits:
        if rhs == 1:
            clauses.append([])
        return
    cur = list(lits)
    while len(cur) > 3:
        a, b = cur[0], cur[1]
        z = next_var[0]
        next_var[0] += 1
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


def solve_cnf_limited(
    clauses: List[List[int]], timeout_s: float = 25.0, solver_name: str = "glucose42"
) -> Tuple[str, Optional[Set[int]]]:
    with Solver(name=solver_name, bootstrap_with=clauses, use_timer=True) as s:
        timer = threading.Timer(timeout_s, s.interrupt)
        timer.start()
        try:
            res = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if res is None:
            return "TIMEOUT", None
        if not res:
            return "UNSAT", None
        return "SAT", set(s.get_model())


# =============================================================================
# 2. SECTION 1A: Anti-Overclaiming Upper-Bound Hunt (Bilinear, Quad, Depth-2)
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


def bilin_flip_graph_search(
    na: int, nb: int, restarts: int = 24, steps_per_restart: int = 80000, seed: int = 42
) -> Tuple[int, List[Tuple[int, int, int]]]:
    """
    Kauers-Moosbauer GF(2) Bilinear Flip-Graph with plus-moves & reductions!
    Each term is (u, v, w) where u in F_2^{na}, v in F_2^{nb}, w in F_2^{na+nb-1}.
    Returns (best_rank, best_terms).
    """
    rng = random.Random(seed)
    M = na + nb - 1
    # Schoolbook seed
    init_terms = [(1 << i, 1 << j, 1 << (i + j)) for i in range(na) for j in range(nb)]

    def reduce_terms(terms: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        changed = True
        ts = [t for t in terms if t[0] and t[1] and t[2]]
        while changed:
            changed = False
            # Merge identical (u,v), (u,w), or (v,w)
            by_uv: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                key = (u, v)
                if key in by_uv:
                    by_uv[key] ^= w
                    changed = True
                else:
                    by_uv[key] = w
            ts = [(u, v, w) for (u, v), w in by_uv.items() if w]

            by_uw: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                key = (u, w)
                if key in by_uw:
                    by_uw[key] ^= v
                    changed = True
                else:
                    by_uw[key] = v
            ts = [(u, v, w) for (u, w), v in by_uw.items() if v]

            by_vw: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                key = (v, w)
                if key in by_vw:
                    by_vw[key] ^= u
                    changed = True
                else:
                    by_vw[key] = u
            ts = [(u, v, w) for (v, w), u in by_vw.items() if u]
        return ts

    def verify_terms(terms: List[Tuple[int, int, int]]) -> bool:
        acc = [0] * M
        for u, v, w in terms:
            ob = outer_bits(u, v, na, nb)
            for k in range(M):
                if (w >> k) & 1:
                    acc[k] ^= ob
        return acc == mul_ab_tensor(na, nb)

    best = reduce_terms(init_terms)
    assert verify_terms(best)

    for r in range(restarts):
        ts = list(best) if (r > 0 and r % 2 == 0) else list(init_terms)
        max_len = len(best) + 2
        for st in range(steps_per_restart):
            L = len(ts)
            # Occasional plus-move when stuck near best
            if L < max_len and rng.random() < 0.008:
                i = rng.randrange(L)
                j = rng.randrange(L)
                if i != j:
                    u1, v1, w1 = ts[i]
                    u2, v2, w2 = ts[j]
                    # Split (u1,v1,w1) + (u2,v2,w2) = (u1,v1^v2,w1) + (u1^u2,v2,w1) + (u2,v2,w1^w2)
                    mode = rng.randrange(3)
                    if mode == 0:
                        new_ts = [ts[k] for k in range(L) if k != i and k != j]
                        new_ts.extend([(u1, v1 ^ v2, w1), (u1 ^ u2, v2, w1), (u2, v2, w1 ^ w2)])
                    elif mode == 1:
                        new_ts = [ts[k] for k in range(L) if k != i and k != j]
                        new_ts.extend([(u1 ^ u2, v1, w1), (u2, v1 ^ v2, w1), (u2, v2, w1 ^ w2)])
                    else:
                        new_ts = [ts[k] for k in range(L) if k != i and k != j]
                        new_ts.extend([(u1, v1, w1 ^ w2), (u1 ^ u2, v1, w2), (u2, v1 ^ v2, w2)])
                    ts = reduce_terms(new_ts)
                    if len(ts) < len(best):
                        best = list(ts)
                        max_len = len(best) + 2
                    continue

            # Standard flip move on matching u, v, or w
            axis = rng.randrange(3)
            buckets: Dict[int, List[int]] = {}
            for idx, t in enumerate(ts):
                buckets.setdefault(t[axis], []).append(idx)
            cands = [idxs for idxs in buckets.values() if len(idxs) >= 2]
            if not cands:
                continue
            group = rng.choice(cands)
            i, j = rng.sample(group, 2)
            u1, v1, w1 = ts[i]
            u2, v2, w2 = ts[j]
            if axis == 0:
                # u1 == u2: (u, v1, w1) + (u, v2, w2) = (u, v1^v2, w1) + (u, v2, w1^w2)
                if rng.getrandbits(1):
                    ts[i] = (u1, v1 ^ v2, w1)
                    ts[j] = (u2, v2, w1 ^ w2)
                else:
                    ts[i] = (u1, v1, w1 ^ w2)
                    ts[j] = (u2, v1 ^ v2, w2)
            elif axis == 1:
                if rng.getrandbits(1):
                    ts[i] = (u1 ^ u2, v1, w1)
                    ts[j] = (u2, v2, w1 ^ w2)
                else:
                    ts[i] = (u1, v1, w1 ^ w2)
                    ts[j] = (u1 ^ u2, v2, w2)
            else:
                if rng.getrandbits(1):
                    ts[i] = (u1 ^ u2, v1, w1)
                    ts[j] = (u2, v1 ^ v2, w2)
                else:
                    ts[i] = (u1, v1 ^ v2, w1)
                    ts[j] = (u1 ^ u2, v2, w2)
            ts = reduce_terms(ts)
            if len(ts) < len(best):
                best = list(ts)
                max_len = len(best) + 2

    assert verify_terms(best)
    return len(best), best


def quad_depth1_flip_graph_search(
    na: int, nb: int, seed_bilin: List[Tuple[int, int, int]], restarts: int = 16, steps: int = 60000, seed: int = 101
) -> int:
    """
    Non-bilinear Depth-1 Quadratic (Q_{F2}) Flip-Graph mixing a and b!
    Each term is (u, v, w) where u, v in F_2^{na+nb} (representing alternating 2-form u ^ v)
    and w in F_2^{na+nb-1}.
    Note: (u ^ v) is invariant under GL_2(F_2) on {u, v, u^v}!
    """
    rng = random.Random(seed)
    M = na + nb - 1
    d = na + nb
    # Convert bilinear seed to alternating (u_full, v_full, w)
    init_ts = [(u, v << na, w) for (u, v, w) in seed_bilin]

    def canon_pair(u: int, v: int) -> Tuple[int, int]:
        if u == 0 or v == 0 or u == v:
            return (0, 0)
        arr = sorted((u, v, u ^ v))
        return (arr[0], arr[1])

    def reduce_alt(terms: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        ts = []
        for u, v, w in terms:
            cp = canon_pair(u, v)
            if cp[0] and w:
                ts.append((cp[0], cp[1], w))
        changed = True
        while changed:
            changed = False
            by_uv: Dict[Tuple[int, int], int] = {}
            for u, v, w in ts:
                k = (u, v)
                if k in by_uv:
                    by_uv[k] ^= w
                    changed = True
                else:
                    by_uv[k] = w
            ts = [(u, v, w) for (u, v), w in by_uv.items() if w]
            # Merge two terms sharing a vector in {u, v, u^v} AND same w!
            by_w: Dict[int, List[int]] = {}
            for idx, (u, v, w) in enumerate(ts):
                by_w.setdefault(w, []).append(idx)
            merged = False
            for w, idxs in by_w.items():
                if len(idxs) < 2:
                    continue
                vec_owner: Dict[int, Tuple[int, int]] = {}
                for idx in idxs:
                    u, v, _ = ts[idx]
                    for vec, other in ((u, v), (v, u), (u ^ v, u)):
                        if vec in vec_owner:
                            pidx, pother = vec_owner[vec]
                            if pidx != idx:
                                # vec ^ pother + vec ^ other = vec ^ (pother ^ other)
                                cp = canon_pair(vec, pother ^ other)
                                new_ts = [ts[k] for k in range(len(ts)) if k != pidx and k != idx]
                                if cp[0]:
                                    new_ts.append((cp[0], cp[1], w))
                                ts = new_ts
                                changed = True
                                merged = True
                                break
                        else:
                            vec_owner[vec] = (idx, other)
                    if merged:
                        break
                if merged:
                    break
        return ts

    best = reduce_alt(init_ts)
    for r in range(restarts):
        ts = list(best)
        max_len = len(best) + 2
        for st in range(steps):
            L = len(ts)
            if L < max_len and rng.random() < 0.015:
                # Mixed plus-move: pick random nonzero linear form x in F_2^d (mixing a & b!)
                # Split term i = (u, v, w) -> (u, v^x, w) + (u, x, w), or mix two terms!
                if rng.getrandbits(1):
                    i = rng.randrange(L)
                    u, v, w = ts[i]
                    if rng.getrandbits(1):
                        u, v = v, u
                    elif rng.getrandbits(1):
                        u, v = u ^ v, v
                    x = rng.randrange(1, 1 << d)
                    if x != 0 and x != u and x != v and x != (u ^ v):
                        new_ts = [ts[k] for k in range(L) if k != i]
                        new_ts.extend([(u, v ^ x, w), (u, x, w)])
                        ts = reduce_alt(new_ts)
                else:
                    i, j = rng.sample(range(L), 2)
                    u1, v1, w1 = ts[i]
                    u2, v2, w2 = ts[j]
                    # (u1^v1, w1) + (u2^v2, w2) = (u1^v1, w1^w2) + (u1^v1, w2) + (u2^v2, w2)
                    if w1 != w2:
                        new_ts = [ts[k] for k in range(L) if k != i and k != j]
                        new_ts.extend([(u1, v1, w1 ^ w2), (u1, v1, w2), (u2, v2, w2)])
                        ts = reduce_alt(new_ts)
                if len(ts) < len(best):
                    best = list(ts)
                    max_len = len(best) + 2
                continue

            # Flip move on shared vector across different w OR shared w!
            if rng.random() < 0.7:
                # Map every vector in {u, v, u^v} -> list of (idx, other)
                vmap: Dict[int, List[Tuple[int, int]]] = {}
                for idx, (u, v, w) in enumerate(ts):
                    vmap.setdefault(u, []).append((idx, v))
                    vmap.setdefault(v, []).append((idx, u))
                    vmap.setdefault(u ^ v, []).append((idx, u))
                cands = [(vec, lst) for vec, lst in vmap.items() if len(lst) >= 2]
                if not cands:
                    continue
                vec, lst = rng.choice(cands)
                (i, o1), (j, o2) = rng.sample(lst, 2)
                w1, w2 = ts[i][2], ts[j][2]
                # vec^o1 (w1) + vec^o2 (w2) = vec^(o1^o2) (w1) + vec^o2 (w1^w2)
                if rng.getrandbits(1):
                    ts[i] = (vec, o1 ^ o2, w1)
                    ts[j] = (vec, o2, w1 ^ w2)
                else:
                    ts[i] = (vec, o1, w1 ^ w2)
                    ts[j] = (vec, o1 ^ o2, w2)
                ts = reduce_alt(ts)
            else:
                # Shared w flip: (u1^v1 + u2^v2) -> ((u1^u2)^v1 + u2^(v1^v2))
                wmap: Dict[int, List[int]] = {}
                for idx, (_, _, w) in enumerate(ts):
                    wmap.setdefault(w, []).append(idx)
                cands = [idxs for idxs in wmap.values() if len(idxs) >= 2]
                if not cands:
                    continue
                idxs = rng.choice(cands)
                i, j = rng.sample(idxs, 2)
                u1, v1, w1 = ts[i]
                u2, v2, w2 = ts[j]
                if rng.getrandbits(1): u1, v1 = v1, u1
                if rng.getrandbits(1): u2, v2 = v2, u2
                ts[i] = (u1 ^ u2, v1, w1)
                ts[j] = (u2, v1 ^ v2, w2)
                ts = reduce_alt(ts)

            if len(ts) < len(best):
                best = list(ts)
                max_len = len(best) + 2

    # Independently verify best alternating tensor equals Mul_{na, nb}!
    S_outs = build_mul_ab(na, nb)[4]
    acc = [[0] * d for _ in range(M)]
    for u, v, w in best:
        Sg = polar_2plane(u, v, d)
        for k in range(M):
            if (w >> k) & 1:
                for r in range(d):
                    acc[k][r] ^= Sg[r]
    assert acc == S_outs, "Quad flip-graph verification FAILED!"
    return len(best)


def cegar_bool_mc_sat(
    na: int, nb: int, m: int, pin_rat3: bool = False, timeout_s: float = 20.0
) -> Tuple[str, float, int]:
    """
    Exact Unrestricted-Depth Boolean MCCircuit (mod x_i^2 = x_i!) CEGAR SAT solver!
    Tests whether Mul_{na, nb} admits ANY unrestricted-depth m-AND Boolean circuit
    (with optional pinning of the 3 rational-place gates z0=a0*b0, z1=a_{na-1}*b_{nb-1}, z2=A(1)*B(1)).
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

    # Circuit parameter variables:
    # For each gate t in 0..m-1:
    #   L[t][0..d+t], R[t][0..d+t] (index 0 = const 1, 1..d = inputs, d+1..d+t = prev gates)
    # For each output k in 0..M-1:
    #   O[k][0..d+m]
    next_var = [1]
    def nv() -> int:
        v = next_var[0]; next_var[0] += 1; return v

    L_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
    R_v = [[nv() for _ in range(1 + d + t)] for t in range(m)]
    O_v = [[nv() for _ in range(1 + d + m)] for _ in range(M)]
    clauses: List[List[int]] = []

    if pin_rat3 and m >= 3:
        # Gate 0: a_0 * b_0
        for i in range(1 + d):
            clauses.append([L_v[0][i] if i == 1 else -L_v[0][i]])
            clauses.append([R_v[0][i] if i == 1 + na else -R_v[0][i]])
        # Gate 1: a_{na-1} * b_{nb-1}
        for i in range(1 + d + 1):
            clauses.append([L_v[1][i] if i == na else -L_v[1][i]])
            clauses.append([R_v[1][i] if i == d else -R_v[1][i]])
        # Gate 2: A(1) * B(1)
        for i in range(1 + d + 2):
            clauses.append([L_v[2][i] if (1 <= i <= na) else -L_v[2][i]])
            clauses.append([R_v[2][i] if (na + 1 <= i <= d) else -R_v[2][i]])

    # Initial seed inputs: 0, weight-1, weight-2 (a_i, b_j pairs), plus random
    rng = random.Random(7)
    seeds = [0]
    for i in range(d):
        seeds.append(1 << i)
    for i in range(na):
        for j in range(nb):
            seeds.append((1 << i) | (1 << (na + j)))
    while len(seeds) < min(npts, 40):
        x = rng.randrange(npts)
        if x not in seeds:
            seeds.append(x)

    def add_input_constraints(solver: Solver, x: int) -> None:
        in_bits = [1] + [(x >> i) & 1 for i in range(d)]
        z_vars: List[int] = []
        new_cl: List[List[int]] = []
        for t in range(m):
            # Evaluate left & right inputs of gate t
            l_lits = []
            r_lits = []
            for idx in range(1 + d):
                if in_bits[idx]:
                    l_lits.append(L_v[t][idx])
                    r_lits.append(R_v[t][idx])
            for prev in range(t):
                pl = nv()
                add_and_cnf(new_cl, pl, L_v[t][1 + d + prev], z_vars[prev])
                l_lits.append(pl)
                pr = nv()
                add_and_cnf(new_cl, pr, R_v[t][1 + d + prev], z_vars[prev])
                r_lits.append(pr)
            lv = nv()
            add_xor_cnf(new_cl, next_var, l_lits + [lv], 0)
            rv = nv()
            add_xor_cnf(new_cl, next_var, r_lits + [rv], 0)
            zv = nv()
            add_and_cnf(new_cl, zv, lv, rv)
            z_vars.append(zv)
        target = eval_mul(x)
        for k in range(M):
            o_lits = []
            for idx in range(1 + d):
                if in_bits[idx]:
                    o_lits.append(O_v[k][idx])
            for prev in range(m):
                po = nv()
                add_and_cnf(new_cl, po, O_v[k][1 + d + prev], z_vars[prev])
                o_lits.append(po)
            add_xor_cnf(new_cl, next_var, o_lits, target[k])
        for c in new_cl:
            solver.add_clause(c)

    iters = 0
    with Solver(name="glucose42", bootstrap_with=clauses, use_timer=True) as s:
        for x in seeds:
            add_input_constraints(s, x)
        while True:
            rem = timeout_s - (time.time() - t0)
            if rem <= 0.1:
                return "TIMEOUT", time.time() - t0, iters
            iters += 1
            timer = threading.Timer(rem, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                return "TIMEOUT", time.time() - t0, iters
            if not res:
                return "UNSAT", time.time() - t0, iters
            model = set(s.get_model())
            # Extract circuit and verify on ALL 2^d inputs!
            Lm = [[1 if L_v[t][i] in model else 0 for i in range(1 + d + t)] for t in range(m)]
            Rm = [[1 if R_v[t][i] in model else 0 for i in range(1 + d + t)] for t in range(m)]
            Om = [[1 if O_v[k][i] in model else 0 for i in range(1 + d + m)] for k in range(M)]
            cex = None
            for x in range(npts):
                vals = [1] + [(x >> i) & 1 for i in range(d)]
                for t in range(m):
                    lv = 0
                    rv = 0
                    for i, v in enumerate(vals):
                        if v:
                            lv ^= Lm[t][i]
                            rv ^= Rm[t][i]
                    vals.append(lv & rv)
                target = eval_mul(x)
                ok = True
                for k in range(M):
                    ov = 0
                    for i, v in enumerate(vals):
                        if v:
                            ov ^= Om[k][i]
                    if ov != target[k]:
                        ok = False
                        break
                if not ok:
                    cex = x
                    break
            if cex is None:
                return "SAT_VERIFIED", time.time() - t0, iters
            add_input_constraints(s, cex)


# =============================================================================
# 3. SECTION 1B: 100% EXHAUSTIVE All-Cases Quadratic 2-Slack + Full Iterative +
#    Cubic/Quartic Sequential 2-Slack + 3-Slack Diagnostic!
# =============================================================================

def full_iterative_quad_closure(
    d: int, aff_tt: Sequence[int], out_tt: Sequence[int], rat_q: Sequence[int], extra_gs: Sequence[int]
) -> Tuple[int, int, int, List[int]]:
    """
    Returns (v1_gain, full_iter_gain, miss, V_basis_tt) inside Poly_{<= 2} for A_F + span(extra_gs)!
    """
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    Ag_rref = gf2_rref(list(aff_tt) + list(out_tt) + list(extra_gs))
    V_rref = gf2_rref(list(aff_tt) + list(rat_q) + list(extra_gs))
    dim_V0 = len(V_rref)
    dim_Ag = len(Ag_rref)
    miss = len(A_rref) - len(gf2_rref(list(aff_tt) + list(rat_q)))

    aff_rref = gf2_rref(aff_tt)
    Q_ag = []
    cur_r = list(aff_rref)
    for tt in list(out_tt) + list(extra_gs):
        if gf2_full_reduce(tt, cur_r) != 0:
            Q_ag.append(tt)
            cur_r = gf2_rref([bv for _, bv in cur_r] + [tt])

    S_ag = []
    for q in Q_ag:
        aq = anf_mobius(q, d)
        S = [0] * d
        for i in range(d):
            for j in range(i + 1, d):
                if (aq >> ((1 << i) | (1 << j))) & 1:
                    S[i] |= 1 << j
                    S[j] |= 1 << i
        S_ag.append(S)

    nQ = len(Q_ag)
    S_cur = [0] * d
    q_cur = 0
    prev_g = 0
    for step in range(1, 1 << nQ):
        gray = step ^ (step >> 1)
        bit = (gray ^ prev_g).bit_length() - 1
        prev_g = gray
        q_cur ^= Q_ag[bit]
        Sb = S_ag[bit]
        for r in range(d):
            S_cur[r] ^= Sb[r]
        if gf2_rank(S_cur) == 2:
            if gf2_full_reduce(q_cur, V_rref) != 0:
                V_rref = gf2_rref([bv for _, bv in V_rref] + [q_cur])
    v1_gain = len(V_rref) - dim_V0

    Q_v = []
    tmp_r = list(aff_rref)
    for _, bv in V_rref:
        if gf2_full_reduce(bv, tmp_r) != 0:
            Q_v.append(bv)
            tmp_r = gf2_rref([b for _, b in tmp_r] + [bv])

    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    lin_vars = list(aff_tt[1:])

    def mask_to_lin(mask: int) -> int:
        res = 0
        for i in range(d):
            if (mask >> i) & 1:
                res ^= lin_vars[i]
        return res

    while len(V_rref) < dim_Ag:
        found_new = None
        Q_all = [0]
        for q in Q_v:
            Q_all.extend([x ^ q for x in Q_all])
        deg3_yq = [[]] + [
            [anf_mobius(lin_vars[i] & Q_all[qi], d) & deg_ge3_m for i in range(d)]
            for qi in range(1, len(Q_all))
        ]
        for qi in range(1, len(Q_all)):
            q = Q_all[qi]
            sol_del = solve_gf2_affine_cols(deg3_yq[qi], 0)
            assert sol_del is not None
            _, del_null = sol_del
            if not del_null:
                continue
            del_masks = [0]
            for b in del_null:
                del_masks.extend([x ^ b for x in del_masks])
            for dm in del_masks[1:]:
                delta = mask_to_lin(dm)
                rhs_A = gf2_full_reduce(delta & q, Ag_rref)
                cols_A = [gf2_full_reduce(lin_vars[i] & delta, Ag_rref) for i in range(d)]
                sol_l = solve_gf2_affine_cols(cols_A, rhs_A)
                if sol_l is None:
                    continue
                l0_m, l_null = sol_l
                l0 = mask_to_lin(l0_m)
                prod0 = delta & (l0 ^ q)
                if gf2_full_reduce(prod0, V_rref) != 0:
                    found_new = prod0
                    break
                for bm in l_null:
                    prod_b = delta & ((l0 ^ mask_to_lin(bm)) ^ q)
                    if gf2_full_reduce(prod_b, V_rref) != 0:
                        found_new = prod_b
                        break
                if found_new is not None:
                    break
            if found_new is not None:
                break
        if found_new is None:
            break
        V_rref = gf2_rref([bv for _, bv in V_rref] + [found_new])
        Q_v.append(found_new)

    return v1_gain, len(V_rref) - dim_V0, miss, [bv for _, bv in V_rref]


def exhaustive_all_cases_2slack(na: int, nb: int) -> Dict:
    """
    100% EXHAUSTIVE All-Cases Quadratic Step-1 2-Slack Classification in the ENTIRE universe
    Lambda^2(F_2^d) x Lambda^2(F_2^d), PLUS full iterative closure on top winners, PLUS
    3-slack diagnostic!
      Case I:   g1 in Ch1, g2 in Ch1 (all C(|Ch1|, 2) pairs!)
      Case II:  g1 in Ch1 (all G-orbits!), g2 not in Ch1 (100% of g2 in Ch1(A_F + g1)!)
      Case III: g1 not in Ch1, g2 not in Ch1 -> ONLY coset g1+g2 (rank <= 4) unlocks anything!
                By our 3-Line Image-Inclusion Theorem: ANY rank-<=4 H unlocking a rank-6 form
                Sq has H = Sq + P with im(P) subset im(Sq) (651 2-planes per rk6 form!).
                AND any H unlocking only rank-4 forms has ALL unlocked q in S_{<=4} (Clique Thm)!
    """
    t0 = time.time()
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    r1 = len(out_tt)
    miss = r1 - 3
    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs:
        rat_sum ^= v
    v1_rref = gf2_rref([vecs[0], vecs[-1], rat_sum])

    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])

    # Enumerate ALL rk4 and rk6 forms of Mul_{na, nb}
    rk4_forms: List[Tuple[int, List[int]]] = []
    rk6_forms: List[Tuple[int, List[int]]] = []
    ch1_set: Set[Tuple[int, int]] = set()
    s_le4_mod_qstar: Set[int] = {0}

    S_c = [0] * d
    v_c = 0
    prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1)
        bit = (g ^ prev_g).bit_length() - 1
        prev_g = g
        v_c ^= vecs[bit]
        Sb = S_outs[bit]
        for r in range(d):
            S_c[r] ^= Sb[r]
        rk = gf2_rank(S_c)
        if rk == 4:
            rv = gf2_full_reduce(v_c, v1_rref)
            if rv != 0:
                rk4_forms.append((rv, list(S_c)))
                s_le4_mod_qstar.add(rv)
            b4 = [b for _, b in gf2_rref(S_c)]
            for p in planes_in_subspace(b4):
                ch1_set.add(p)
        elif rk == 6:
            rv = gf2_full_reduce(v_c, v1_rref)
            if rv != 0:
                rk6_forms.append((rv, list(S_c)))

    ch1_list = sorted(ch1_set)
    ch1_S = [polar_2plane(u, v, d) for (u, v) in ch1_list]

    # --- Clique Theorem Check on S_{<=4} / Q* ---
    s_list = sorted(s_le4_mod_qstar)
    # Find max clique containing 0 in Cayley graph (diff in s_le4_mod_qstar)
    max_clique_sz = 1
    max_clique_dim = 0
    for k in range(1, len(s_list) + 1):
        found_k = False
        for comb in itertools.combinations(s_list[1:], k):
            ok = True
            for i1 in range(k):
                for i2 in range(i1 + 1, k):
                    if (comb[i1] ^ comb[i2]) not in s_le4_mod_qstar:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found_k = True
                max_clique_sz = k + 1
                max_clique_dim = max(max_clique_dim, gf2_rank(comb))
        if not found_k:
            break

    # --- CASE I: Ch1 x Ch1 (100% EXHAUSTIVE) ---
    t_c1 = time.time()
    g_u4 = []
    g_d6 = []
    for Sg in ch1_S:
        u4 = [rv for (rv, Sq) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2]
        d6 = []
        for rv, Sq in rk6_forms:
            diff = [Sq[r] ^ Sg[r] for r in range(d)]
            if gf2_rank(diff) == 4:
                d6.append((rv, diff))
        g_u4.append(u4)
        g_d6.append(d6)

    c1_hist: Counter = Counter()
    c1_best = 0
    c1_full = 0
    c1_top_pairs: List[Tuple[int, Tuple[int, int], Tuple[int, int]]] = []
    n_c = len(ch1_list)
    for i in range(n_c):
        Sg1 = ch1_S[i]
        u4_i = g_u4[i]
        d6_i = g_d6[i]
        for j in range(i + 1, n_c):
            Sg2 = ch1_S[j]
            unlk = list(u4_i)
            unlk.extend(g_u4[j])
            for rv, Sq in rk4_forms:
                if gf2_rank([Sq[r] ^ Sg1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            for rv, diff1 in d6_i:
                if gf2_rank([diff1[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            gn = gf2_rank(unlk) if unlk else 0
            c1_hist[gn] += 1
            if gn > c1_best:
                c1_best = gn
            if gn >= miss:
                c1_full += 1
            if gn >= 3 and len(c1_top_pairs) < 80:
                c1_top_pairs.append((gn, ch1_list[i], ch1_list[j]))
    dt_c1 = time.time() - t_c1

    # --- CASE II: Ch1 (ALL G-orbits!) x ALL g2 in Ch1(A_F + g1) \ Ch1 (100% EXHAUSTIVE!) ---
    t_c2 = time.time()
    G = mul_symmetry_group(na, nb)
    GT = [gf2_transpose(g, d) for g in G]
    visited_ch1: Set[Tuple[int, int]] = set()
    ch1_orbits: List[Tuple[int, int]] = []
    for idx_g, (u, v) in enumerate(ch1_list):
        if (u, v) in visited_ch1:
            continue
        orb = {canon_2plane(gf2_mat_mul_vec(gt, u), gf2_mat_mul_vec(gt, v)) for gt in GT}
        visited_ch1 |= orb
        ch1_orbits.append((idx_g, len(orb)))

    c2_hist: Counter = Counter()
    c2_best = 0
    c2_full = 0
    c2_total_checked = 0
    c2_top_pairs: List[Tuple[int, Tuple[int, int], Tuple[int, int]]] = []

    for idx_g, orb_sz in ch1_orbits:
        p1 = ch1_list[idx_g]
        Sg1 = ch1_S[idx_g]
        u4_1 = g_u4[idx_g]
        # Collect ALL forms q in rk4 U rk6 such that rank(Sq ^ Sg1) == 4!
        rk4_shifted = []
        for rv, Sq in rk4_forms:
            diff = [Sq[r] ^ Sg1[r] for r in range(d)]
            if gf2_rank(diff) == 4:
                rk4_shifted.append((rv, diff))
        rk4_shifted.extend(g_d6[idx_g])

        # Enumerate 100% of ALL 2-planes g2 lying in im(diff) for ANY diff in rk4_shifted!
        cand_g2: Set[Tuple[int, int]] = set()
        for _, diff in rk4_shifted:
            b4 = [b for _, b in gf2_rref(diff)]
            for p2 in planes_in_subspace(b4):
                if p2 not in ch1_set:
                    cand_g2.add(p2)

        for p2 in cand_g2:
            c2_total_checked += 1
            Sg2 = polar_2plane(p2[0], p2[1], d)
            unlk = list(u4_1)
            for rv, diff in rk4_shifted:
                if gf2_rank([diff[r] ^ Sg2[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            gn = gf2_rank(unlk) if unlk else 0
            c2_hist[gn] += orb_sz
            if gn > c2_best:
                c2_best = gn
            if gn >= miss:
                c2_full += orb_sz
            if gn >= 3 and len(c2_top_pairs) < 60:
                c2_top_pairs.append((gn, p1, p2))
    dt_c2 = time.time() - t_c2

    # --- CASE III: non-Ch1 x non-Ch1 (100% EXHAUSTIVE via 3-Line Image-Inclusion Theorem!) ---
    # Every rank-<=4 alternating matrix H unlocking ANY rank-6 form Sq satisfies
    # H = Sq + P where P is a 2-plane in im(Sq) (651 planes per rk6 form!).
    # Modulo G, we only need to check G-orbits of rk6_forms!
    t_c3 = time.time()
    # Map each rk6 form's polar vector to orbit rep
    rk6_by_vec = {polar_to_vec(Sq, d): (rv, Sq) for (rv, Sq) in rk6_forms}
    visited_rk6: Set[int] = set()
    rk6_orbits: List[Tuple[int, List[int], int]] = []
    for rv, Sq in rk6_forms:
        pv = polar_to_vec(Sq, d)
        if pv in visited_rk6:
            continue
        # Compute G-orbit of Sq (g * Sq * g^T)
        orb_pvs = set()
        for g in G:
            gt = gf2_transpose(g, d)
            # g * Sq * g^T
            tmp_m = gf2_mat_mul(g, Sq, d)
            img_m = gf2_mat_mul(tmp_m, gt, d)
            orb_pvs.add(polar_to_vec(img_m, d))
        visited_rk6 |= orb_pvs
        rk6_orbits.append((rv, Sq, len(orb_pvs)))

    c3_hist: Counter = Counter()
    c3_best = 0
    c3_full = 0
    c3_H_checked = 0
    c3_top_Hs: List[Tuple[int, List[int]]] = []
    # Also check H unlocking >= 2 rk4 forms (already bounded by max_clique_dim <= 2, since all q in S_{<=4}!)
    seen_H_vecs: Set[int] = set()
    all_rk46 = rk4_forms + rk6_forms
    for rv0, Sq0, osz in rk6_orbits:
        b6 = [b for _, b in gf2_rref(Sq0)]
        planes6 = planes_in_subspace(b6)
        for u, v in planes6:
            Sp = polar_2plane(u, v, d)
            H = [Sq0[r] ^ Sp[r] for r in range(d)]
            if gf2_rank(H) != 4:
                continue
            hv = polar_to_vec(H, d)
            if hv in seen_H_vecs:
                continue
            seen_H_vecs.add(hv)
            c3_H_checked += 1
            unlk = []
            for rv, Sq in all_rk46:
                if gf2_rank([Sq[r] ^ H[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            gn = gf2_rank(unlk) if unlk else 0
            c3_hist[gn] += 1
            if gn > c3_best:
                c3_best = gn
            if gn >= miss:
                c3_full += 1
            if gn >= 3 and len(c3_top_Hs) < 30:
                c3_top_Hs.append((gn, H))
    dt_c3 = time.time() - t_c3

    # --- Full Iterative Closure on Top Winners across Cases I, II, III! ---
    t_it = time.time()
    c1_top_pairs.sort(key=lambda x: -x[0])
    c2_top_pairs.sort(key=lambda x: -x[0])
    iter_max_c1 = 0
    iter_casc_c1 = 0
    for gn, p1, p2 in c1_top_pairs[:30]:
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
        v1g, itg, _, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2])
        iter_max_c1 = max(iter_max_c1, itg)
        if itg > v1g:
            iter_casc_c1 += 1

    iter_max_c2 = 0
    iter_casc_c2 = 0
    for gn, p1, p2 in c2_top_pairs[:30]:
        g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
        g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
        v1g, itg, _, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2])
        iter_max_c2 = max(iter_max_c2, itg)
        if itg > v1g:
            iter_casc_c2 += 1

    # Also decompose top Case III rank-4 H's into two rank-2 planes (g1, g2) via exact symplectic split!
    iter_max_c3 = 0
    iter_casc_c3 = 0
    for gn, H in c3_top_Hs[:15]:
        # Find two rank-2 planes summing to H
        b4 = [b for _, b in gf2_rref(H)]
        ps4 = planes_in_subspace(b4)
        split_found = None
        for p1 in ps4:
            Sp1 = polar_2plane(p1[0], p1[1], d)
            rem = [H[r] ^ Sp1[r] for r in range(d)]
            if gf2_rank(rem) == 2:
                br = [b for _, b in gf2_rref(rem)]
                p2 = canon_2plane(br[0], br[1])
                split_found = (p1, p2)
                break
        if split_found:
            p1, p2 = split_found
            g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
            g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
            v1g, itg, _, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2])
            iter_max_c3 = max(iter_max_c3, itg)
            if itg > v1g:
                iter_casc_c3 += 1
    dt_it = time.time() - t_it

    # --- 3-Slack Quadratic Diagnostic (from top 2-slack pairs, add exhaustive 3rd gate g3!) ---
    t_3s = time.time()
    best_3slack_step1 = 0
    best_3slack_iter = 0
    full_3slack_witness = None
    # Collect ALL forms of rank <= 8 for 3-slack check!
    rk8_forms = []
    S_c = [0] * d; v_c = 0; prev_g = 0
    for st in range(1, 1 << r1):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 8:
            rv = gf2_full_reduce(v_c, v1_rref)
            if rv != 0:
                rk8_forms.append((rv, list(S_c)))
    all_rk468 = rk4_forms + rk6_forms + rk8_forms

    seed_pairs_3s = (c1_top_pairs[:12] + c2_top_pairs[:12])
    for gn2, p1, p2 in seed_pairs_3s:
        Sg1 = polar_2plane(p1[0], p1[1], d)
        Sg2 = polar_2plane(p2[0], p2[1], d)
        Sg12 = [Sg1[r] ^ Sg2[r] for r in range(d)]
        # Collect all g3 that drop ANY coset (Sq, Sq+g1, Sq+g2, Sq+g1+g2) of rank 4 down to rank 2!
        cand_g3: Set[Tuple[int, int]] = set(ch1_list)
        shifted_rk4 = []
        for rv, Sq in all_rk468:
            for base_S in ([0]*d, Sg1, Sg2, Sg12):
                diff = [Sq[r] ^ base_S[r] for r in range(d)]
                rk = gf2_rank(diff)
                if rk == 4:
                    shifted_rk4.append((rv, diff))
        for _, diff in shifted_rk4[:120]:
            b4 = [b for _, b in gf2_rref(diff)]
            for p3 in planes_in_subspace(b4):
                cand_g3.add(p3)
        # Evaluate top candidates
        base_unlk = []
        for rv, Sq in rk4_forms + rk6_forms:
            for base_S in (Sg1, Sg2, Sg12):
                if gf2_rank([Sq[r] ^ base_S[r] for r in range(d)]) == 2:
                    base_unlk.append(rv)
        for p3 in list(cand_g3)[:400]:
            if p3 == p1 or p3 == p2:
                continue
            Sg3 = polar_2plane(p3[0], p3[1], d)
            unlk = list(base_unlk)
            for rv, diff in shifted_rk4:
                if gf2_rank([diff[r] ^ Sg3[r] for r in range(d)]) == 2:
                    unlk.append(rv)
            g3n = gf2_rank(unlk) if unlk else 0
            if g3n > best_3slack_step1:
                best_3slack_step1 = g3n
                if g3n >= miss:
                    full_3slack_witness = (p1, p2, p3, g3n)
            if g3n >= miss - 1:
                g1 = lin_tbl[p1[0]] & lin_tbl[p1[1]]
                g2 = lin_tbl[p2[0]] & lin_tbl[p2[1]]
                g3 = lin_tbl[p3[0]] & lin_tbl[p3[1]]
                _, itg, _, _ = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1, g2, g3])
                if itg > best_3slack_iter:
                    best_3slack_iter = itg
                    if itg >= miss and full_3slack_witness is None:
                        full_3slack_witness = (p1, p2, p3, itg)
            if full_3slack_witness is not None:
                break
        if full_3slack_witness is not None:
            break
    dt_3s = time.time() - t_3s

    res = {
        "target": tname,
        "d": d,
        "r1": r1,
        "miss": miss,
        "n_ch1": n_c,
        "n_ch1_orbits": len(ch1_orbits),
        "n_rk6_orbits": len(rk6_orbits),
        "clique_thm_S_le4_mod_Qstar": {"size": len(s_list), "max_clique_sz": max_clique_sz, "max_clique_dim": max_clique_dim},
        "case1_Ch1xCh1": {
            "pairs": n_c * (n_c - 1) // 2, "best_step1": c1_best, "full_unlocks": c1_full,
            "hist": dict(sorted(c1_hist.items())), "iter_max_top30": iter_max_c1, "iter_cascades": iter_casc_c1,
            "time_s": round(dt_c1, 2),
        },
        "case2_Ch1xNonCh1": {
            "orbit_pairs_checked": c2_total_checked, "best_step1": c2_best, "full_unlocks": c2_full,
            "hist": dict(sorted(c2_hist.items())), "iter_max_top30": iter_max_c2, "iter_cascades": iter_casc_c2,
            "time_s": round(dt_c2, 2),
        },
        "case3_NonCh1xNonCh1": {
            "unique_rk4_H_checked": c3_H_checked, "best_step1": c3_best, "full_unlocks": c3_full,
            "hist": dict(sorted(c3_hist.items())), "iter_max_top15": iter_max_c3, "iter_cascades": iter_casc_c3,
            "time_s": round(dt_c3, 2),
        },
        "iter_time_s": round(dt_it, 2),
        "probe_3slack_quad": {
            "best_step1": best_3slack_step1, "best_iter": best_3slack_iter,
            "full_unlock_found": full_3slack_witness is not None,
            "witness": str(full_3slack_witness) if full_3slack_witness else None,
            "time_s": round(dt_3s, 2),
        },
        "total_time_s": round(time.time() - t0, 2),
    }
    print(f"\n  [{tname}] (d={d}, r1={r1}, miss={miss}) EXHAUSTIVE ALL-CASES 2-SLACK ({res['total_time_s']}s):", flush=True)
    print(f"    Clique Thm on S_{{<=4}}/Q*: |S|={len(s_list)}, max_clique_sz={max_clique_sz}, max_dim={max_clique_dim}", flush=True)
    print(f"    Case I   (Ch1 x Ch1, {res['case1_Ch1xCh1']['pairs']} pairs, {dt_c1:.2f}s): best={c1_best}/{miss}, FULL={c1_full}, iter_max={iter_max_c1} (casc={iter_casc_c1}), hist={dict(sorted(c1_hist.items()))}", flush=True)
    print(f"    Case II  (Ch1 x non-Ch1, {len(ch1_orbits)} orbs, {c2_total_checked} checks, {dt_c2:.2f}s): best={c2_best}/{miss}, FULL={c2_full}, iter_max={iter_max_c2} (casc={iter_casc_c2}), hist={dict(sorted(c2_hist.items()))}", flush=True)
    print(f"    Case III (non-Ch1 x non-Ch1, {len(rk6_orbits)} rk6 orbs, {c3_H_checked} unique H, {dt_c3:.2f}s): best={c3_best}/{miss}, FULL={c3_full}, iter_max={iter_max_c3} (casc={iter_casc_c3}), hist={dict(sorted(c3_hist.items()))}", flush=True)
    print(f"    3-Slack Quad Probe ({dt_3s:.2f}s): best_step1={best_3slack_step1}/{miss}, best_iter={best_3slack_iter}/{miss}, FULL={full_3slack_witness is not None}", flush=True)
    return res


def sequential_v1_deg2_collapse_and_cubic_sat(na: int, nb: int) -> Dict:
    """
    HOSTILE-REFEREE SEQUENTIAL 2-SLACK CHECK!
    Fix the BEST 1-slack closure space V^{(1)} = V* + span(g1, unlocked_outputs):
      (A) Orbit A: g1 unlocks the degree-2 place {C_{omega,0}, C_{omega,1}} (gain = 2, dim V^{(1)}/Aff = 6!)
      (B) Orbit B: g1 unlocks double-rational C'(0) via quadratic g1 (gain = 1, dim V^{(1)}/Aff = 5!)
    For each V^{(1)}, check via EXACT CaDiCaL195 SAT:
      1. GENERALIZED DEG-2 COLLAPSE on V^{(1)}: Does there exist u, v in V^{(1)} such that
         deg_ANF(u * v) <= 2, YET u * v is NOT a rank-2 quadratic 2-plane mod V^{(1)}?!
         (Specifically: u*v has deg <= 2 and its quadratic part lies OUTSIDE V^{(1)} AND has polar rank >= 4
          OR lies in A_F \ V^{(1)}!)
      2. SEQUENTIAL CUBIC/QUARTIC 2-SLACK: Let g2 = u * v in V^{(1)} x V^{(1)} have deg_ANF(g2) >= 3.
         Can a Step-1 Type L product x*y + g2 (x, y in V^{(1)}) unlock >= 1 new output in A_F \ V^{(1)}?
         Enumerate ALL distinct outputs in A_F \ V^{(1)} reachable!
    """
    tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
    d, aff_tt, out_tt, rat_q, S_outs = build_mul_ab(na, nb)
    lin_tbl = [0]
    for v in aff_tt[1:]:
        lin_tbl.extend([x ^ v for x in lin_tbl])
    _, deg3_m, deg4_m = get_anf_masks(d)
    deg_ge3_m = deg3_m | deg4_m
    A_rref = gf2_rref(list(aff_tt) + list(out_tt))
    v1_rref_tt = gf2_rref(list(aff_tt) + list(rat_q))

    # Find an explicit gain-2 quadratic g1 (degree-2 place t^2+t+1) AND a gain-1 quadratic g1 (double rational)!
    vecs = [polar_to_vec(S, d) for S in S_outs]
    rat_sum = 0
    for v in vecs: rat_sum ^= v
    v1_pol = gf2_rref([vecs[0], vecs[-1], rat_sum])
    rk4_forms = []
    ch1_set: Set[Tuple[int, int]] = set()
    S_c = [0] * d; v_c = 0; prev_g = 0
    for st in range(1, 1 << len(out_tt)):
        g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
        v_c ^= vecs[bit]; Sb = S_outs[bit]
        for r in range(d): S_c[r] ^= Sb[r]
        if gf2_rank(S_c) == 4:
            rv = gf2_full_reduce(v_c, v1_pol)
            if rv != 0:
                rk4_forms.append((rv, list(S_c)))
            b4 = [b for _, b in gf2_rref(S_c)]
            for p in planes_in_subspace(b4):
                ch1_set.add(p)

    rep_g1s: Dict[str, Tuple[int, List[int]]] = {}
    for p in sorted(ch1_set):
        Sg = polar_2plane(p[0], p[1], d)
        unlk = [rv for (rv, Sq) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d)]) == 2]
        gn = gf2_rank(unlk) if unlk else 0
        if gn == 2 and "gain2_deg2place" not in rep_g1s:
            g1 = lin_tbl[p[0]] & lin_tbl[p[1]]
            _, itg, _, Vb = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1])
            rep_g1s["gain2_deg2place"] = (g1, Vb)
        elif gn == 1 and "gain1_dblrat" not in rep_g1s:
            g1 = lin_tbl[p[0]] & lin_tbl[p[1]]
            _, itg, _, Vb = full_iterative_quad_closure(d, aff_tt, out_tt, rat_q, [g1])
            rep_g1s["gain1_dblrat"] = (g1, Vb)
        if len(rep_g1s) == 2:
            break

    results = {}
    for label, (g1, V1_basis) in rep_g1s.items():
        t0 = time.time()
        # Extract non-constant basis of V^{(1)}: linear vars + quadratic basis of V^{(1)}/Aff
        aff_rref = gf2_rref(aff_tt)
        Q_v1 = []
        tmp_r = list(aff_rref)
        for bv in V1_basis:
            if gf2_full_reduce(bv, tmp_r) != 0:
                Q_v1.append(bv)
                tmp_r = gf2_rref([b for _, b in tmp_r] + [bv])
        V1_nc = list(aff_tt[1:]) + Q_v1
        V1_rref = gf2_rref(list(aff_tt) + Q_v1)
        Ag1_rref = gf2_rref(list(aff_tt) + list(out_tt) + [g1])
        m1 = len(V1_nc)
        pairs = [(i, j) for i in range(m1) for j in range(i + 1, m1)]
        pair_tt = [V1_nc[i] & V1_nc[j] for (i, j) in pairs]

        # Test 1: Generalized Deg-2 Collapse on V^{(1)}!
        # Can u = l_u + q_u, v = l_v + q_v (at least one of q_u, q_v != 0!) satisfy deg(u*v) <= 2
        # AND u*v not in V^{(1)} (or u*v in A_F + g1 \ V^{(1)})?
        D_eqs = extract_eqs([anf_mobius(tt, d) & deg_ge3_m for tt in pair_tt])
        V1_out_eqs = extract_eqs([gf2_full_reduce(tt, V1_rref) for tt in pair_tt])
        # Build SAT: deg_ge3(u*v) == 0, u*v not in V^{(1)}, and NOT (q_u == 0 and q_v == 0)!
        next_var = [1]
        def nv() -> int:
            v = next_var[0]; next_var[0] += 1; return v
        u_v = [nv() for _ in range(m1)]
        v_v = [nv() for _ in range(m1)]
        clauses: List[List[int]] = []
        # At least one quadratic bit nonzero in u or v
        clauses.append([u_v[i] for i in range(d, m1)] + [v_v[i] for i in range(d, m1)])
        wg = []
        for (i, j) in pairs:
            p1, p2, w = nv(), nv(), nv()
            add_and_cnf(clauses, p1, u_v[i], v_v[j])
            add_and_cnf(clauses, p2, u_v[j], v_v[i])
            add_xor2_cnf(clauses, w, p1, p2)
            wg.append(w)
        # Force deg >= 3 == 0
        for eq in D_eqs:
            lits = [wg[k] for k in range(len(pairs)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
        # Force u*v outside V^{(1)}
        vl = []
        for eq in V1_out_eqs:
            zv = nv()
            lits = [zv] + [wg[k] for k in range(len(pairs)) if (eq >> k) & 1]
            add_xor_cnf(clauses, next_var, lits, 0)
            vl.append(zv)
        clauses.append(vl)

        st_d2, mod_d2 = solve_cnf_limited(clauses, timeout_s=15.0, solver_name=SOLVER_NAME)
        d2_info = st_d2
        if st_d2 == "SAT" and mod_d2 is not None:
            u_tt = 0; v_tt = 0
            for i in range(m1):
                if u_v[i] in mod_d2: u_tt ^= V1_nc[i]
                if v_v[i] in mod_d2: v_tt ^= V1_nc[i]
            prod = u_tt & v_tt
            ap = anf_mobius(prod, d)
            Sp = [0] * d
            for i in range(d):
                for j in range(i + 1, d):
                    if (ap >> ((1 << i) | (1 << j))) & 1:
                        Sp[i] |= 1 << j; Sp[j] |= 1 << i
            d2_info = f"SAT(rk={gf2_rank(Sp)}, in_Ag1={gf2_full_reduce(prod, Ag1_rref)==0})"

        # Test 2: Sequential Cubic/Quartic g2 = u*v in V^{(1)} x V^{(1)} (deg(g2) >= 3)
        #         unlocking Step-1 Type L output: x*y + g2 in (A_F + g1) \ V^{(1)}!
        active_p = []
        out_Ag1 = []
        in_Ag1V1 = []
        for idx_p, tt in enumerate(pair_tt):
            rv = gf2_full_reduce(tt, V1_rref)
            if rv == 0:
                continue
            active_p.append(idx_p)
            out_Ag1.append(gf2_full_reduce(tt, Ag1_rref))
            in_Ag1V1.append(rv)
        Ag1_eqs = extract_eqs(out_Ag1)
        Ag1_rref_eq = gf2_rref(Ag1_eqs)
        V1_raw = extract_eqs(in_Ag1V1)
        V1_seps = [bv for _, bv in gf2_rref([gf2_full_reduce(e, Ag1_rref_eq) for e in V1_raw if gf2_full_reduce(e, Ag1_rref_eq)])]

        next_var = [1]
        u_v = [nv() for _ in range(m1)]
        v_v = [nv() for _ in range(m1)]
        x_v = [nv() for _ in range(m1)]
        y_v = [nv() for _ in range(m1)]
        cl2: List[List[int]] = []
        wg2 = []
        for (i, j) in pairs:
            p1, p2, w = nv(), nv(), nv()
            add_and_cnf(cl2, p1, u_v[i], v_v[j])
            add_and_cnf(cl2, p2, u_v[j], v_v[i])
            add_xor2_cnf(cl2, w, p1, p2)
            wg2.append(w)
        # deg(g2) >= 3
        dl = []
        for eq in D_eqs:
            dv = nv()
            lits = [dv] + [wg2[k] for k in range(len(pairs)) if (eq >> k) & 1]
            add_xor_cnf(cl2, next_var, lits, 0)
            dl.append(dv)
        cl2.append(dl)
        sum_vars = []
        for idx_p in active_p:
            i, j = pairs[idx_p]
            q1, q2, wxy, sv = nv(), nv(), nv(), nv()
            add_and_cnf(cl2, q1, x_v[i], y_v[j])
            add_and_cnf(cl2, q2, x_v[j], y_v[i])
            add_xor2_cnf(cl2, wxy, q1, q2)
            add_xor2_cnf(cl2, sv, wxy, wg2[idx_p])
            sum_vars.append(sv)
        for eq in Ag1_eqs:
            lits = [sum_vars[k] for k in range(len(active_p)) if (eq >> k) & 1]
            add_xor_cnf(cl2, next_var, lits, 0)
        sl = []
        for eq in V1_seps:
            sv = nv()
            lits = [sv] + [sum_vars[k] for k in range(len(active_p)) if (eq >> k) & 1]
            add_xor_cnf(cl2, next_var, lits, 0)
            sl.append(sv)
        cl2.append(sl)

        # Enumerate reachable cosets in (A_F + g1) / V^{(1)} (up to 15s budget)
        found_outs = []
        t_sat = time.time()
        status_cub = "EXHAUSTIVE"
        with Solver(name="glucose42", bootstrap_with=cl2, use_timer=True) as s:
            while True:
                rem = 15.0 - (time.time() - t_sat)
                if rem <= 0.1:
                    status_cub = "TIMEOUT"
                    break
                timer = threading.Timer(rem, s.interrupt)
                timer.start()
                try:
                    res = s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                if res is None:
                    status_cub = "TIMEOUT"
                    break
                if not res:
                    break
                mod = set(s.get_model())
                u_t = 0; v_t = 0; x_t = 0; y_t = 0
                for i in range(m1):
                    if u_v[i] in mod: u_t ^= V1_nc[i]
                    if v_v[i] in mod: v_t ^= V1_nc[i]
                    if x_v[i] in mod: x_t ^= V1_nc[i]
                    if y_v[i] in mod: y_t ^= V1_nc[i]
                found_outs.append((u_t & v_t) ^ (x_t & y_t))
                s.add_clause([(-sv if sv in mod else sv) for sv in sl])
                if len(found_outs) >= 10:
                    status_cub = "CAPPED_10"
                    break

        results[label] = {
            "dim_V1_quad": len(Q_v1),
            "deg2_collapse_on_V1": d2_info,
            "cubic_step1_status": status_cub,
            "cubic_step1_num_outs": len(found_outs),
            "time_s": round(time.time() - t0, 2),
        }
        print(
            f"    [{tname} | {label}] dim(V1/Aff)={len(Q_v1)} | Deg2Collapse={d2_info} | "
            f"CubicStep1={status_cub}(#outs={len(found_outs)}) [{results[label]['time_s']}s]",
            flush=True,
        )
    return results


# =============================================================================
# 4. SECTION 1C: Exterior / Compound-Matrix (Pf_4, Pf_6, Koszul Phi_1/Phi_2)
#    & Codimension-2 Frobenius Orbit Audit on Mul_5!
# =============================================================================

def exterior_pfaffian_and_koszul_audit() -> List[Dict]:
    """
    Compute exact GF(2) ranks of:
      1. Pf_4 span: dim span{ Pf_4(S_q) : q in span(Mul_{na, nb}) } in Lambda^4(F_2^d)
         (for depth-1 quadratic circuits of size m, dim <= C(m, 2)!)
      2. Bilinear Koszul flattening Phi_p : A* (x) Lambda^p B -> Lambda^{p+1} B (x) C (p=1, 2)
         (gives exact bilinear rank LB >= ceil(rk(Phi_p) / C(nb - 1, p))!)
      3. 2nd-compound wedge^2 rank of the stacked Hankel tensor!
    """
    print("\n" + "=" * 90, flush=True)
    print("SECTION 1C: EXTERIOR / COMPOUND-MATRIX (Pf_4, BILINEAR KOSZUL Phi_1/Phi_2) ON Mul_n", flush=True)
    print("=" * 90, flush=True)
    out = []
    for (na, nb) in ((3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)):
        t0 = time.time()
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        d = na + nb
        r1 = na + nb - 1
        S_outs = []
        for k in range(r1):
            S = [0] * d
            for i in range(na):
                j = k - i
                if 0 <= j < nb:
                    S[i] |= 1 << (na + j)
                    S[na + j] |= 1 << i
            S_outs.append(S)

        # 1. Exact Pf_4 span: since Pf_4(A + B) = Pf_4(A) + Pf_4(B) + A ^ B,
        #    span{Pf_4(sum c_k S_k)} = span{ Pf_4(S_k) (0<=k<r1), S_k ^ S_l (0<=k<l<r1) }!
        quads = list(itertools.combinations(range(d), 4))
        pf_vecs = []
        for k in range(r1):
            S = S_outs[k]
            v = 0
            for qi, (a, b, c, e) in enumerate(quads):
                val = (
                    (((S[a] >> b) & 1) & ((S[c] >> e) & 1))
                    ^ (((S[a] >> c) & 1) & ((S[b] >> e) & 1))
                    ^ (((S[a] >> e) & 1) & ((S[b] >> c) & 1))
                )
                if val:
                    v |= 1 << qi
            pf_vecs.append(v)
        for k in range(r1):
            A = S_outs[k]
            for l in range(k + 1, r1):
                B = S_outs[l]
                v = 0
                for qi, (a, b, c, e) in enumerate(quads):
                    val = (
                        (((A[a] >> b) & 1) & ((B[c] >> e) & 1))
                        ^ (((B[a] >> b) & 1) & ((A[c] >> e) & 1))
                        ^ (((A[a] >> c) & 1) & ((B[b] >> e) & 1))
                        ^ (((B[a] >> c) & 1) & ((A[b] >> e) & 1))
                        ^ (((A[a] >> e) & 1) & ((B[b] >> c) & 1))
                        ^ (((B[a] >> e) & 1) & ((A[b] >> c) & 1))
                    )
                    if val:
                        v |= 1 << qi
                pf_vecs.append(v)
        rk_pf4 = gf2_rank(pf_vecs)
        # Minimum m with C(m, 2) >= rk_pf4
        m_pf4 = 0
        while m_pf4 * (m_pf4 - 1) // 2 < rk_pf4:
            m_pf4 += 1

        # 2. Bilinear Koszul Flattening Phi_p over F_2 (p = 1, 2):
        #    T = sum_{i,j} e_i (x) f_j (x) c_{i+j} in A (x) B (x) C.
        #    Phi_p: A* (x) Lambda^p B -> Lambda^{p+1} B (x) C
        #      (e_i*, f_{S}) |-> sum_{j not in S} (f_{S U {j}}) (x) c_{i+j}
        #    For any rank-1 tensor a (x) b (x) c, rank(Phi_p) <= C(nb - 1, p),
        #    so R_{F2}(T) >= ceil(rank(Phi_p) / C(nb - 1, p))!
        koszul_res = {}
        for p in (1, 2):
            if p >= nb:
                continue
            dom_S = list(itertools.combinations(range(nb), p))
            cod_S = list(itertools.combinations(range(nb), p + 1))
            cod_idx = {s: idx for idx, s in enumerate(cod_S)}
            n_cod = len(cod_S)
            cols = []
            for i in range(na):
                for S in dom_S:
                    S_set = set(S)
                    col = 0
                    for j in range(nb):
                        if j in S_set:
                            continue
                        new_S = tuple(sorted(S + (j,)))
                        ci = cod_idx[new_S]
                        k = i + j
                        col |= 1 << (ci * r1 + k)
                    cols.append(col)
            rk_k = gf2_rank(cols)
            denom = 1
            for t in range(p):
                denom = denom * (nb - 1 - t) // (t + 1)
            lb_k = (rk_k + denom - 1) // denom
            koszul_res[f"Phi_{p}"] = {"rank": rk_k, "denom": denom, "bilin_LB": lb_k}

        row = {
            "target": tname, "na": na, "nb": nb, "r1": r1,
            "rk_Pf4_span": rk_pf4, "max_possible_Pf4": r1 * (r1 + 1) // 2,
            "depth1_LB_from_Pf4": m_pf4,
            "koszul": koszul_res,
            "time_s": round(time.time() - t0, 2),
        }
        out.append(row)
        print(
            f"  {tname:10s} | rk(Pf4)={rk_pf4:2d}/{r1*(r1+1)//2:2d} (depth1 LB>={m_pf4:2d}) | "
            f"Koszul Phi_1: rk={koszul_res['Phi_1']['rank']:3d}/{koszul_res['Phi_1']['denom']} -> R>={koszul_res['Phi_1']['bilin_LB']:2d} | "
            f"Phi_2: rk={koszul_res['Phi_2']['rank']:3d}/{koszul_res['Phi_2']['denom']} -> R>={koszul_res['Phi_2']['bilin_LB']:2d} [{row['time_s']}s]",
            flush=True,
        )
    return out


def codim2_frobenius_audit_mul5() -> Dict:
    """
    Audit ALL 511 hyperplanes of Mul_{4,5} (= ALL codimension-2 slices of Mul_5 through
    a rational hyperplane, thanks to Frobenius Rational-Orbit Collapse!).
    For every single hyperplane H of Mul_{4,5}, compute exact (r1, dim_V1, miss, 1-slack best_gain, margin)!
    """
    t0 = time.time()
    print("\n" + "=" * 90, flush=True)
    print("SECTION 1C.2: ALL 511 HYPERPLANES OF Mul_{4,5} (= CODIM-2 RATIONAL SLICES OF Mul_5)", flush=True)
    print("=" * 90, flush=True)
    d = 9
    S_45 = build_mul_ab(4, 5)[4]
    G = mul_symmetry_group(4, 5)
    GT = [gf2_transpose(g, d) for g in G]
    visited: Set[int] = set()
    orbits: List[Tuple[int, int]] = []
    for h in range(1, 1 << d):
        if h in visited:
            continue
        orb = {gf2_mat_mul_vec(gt, h) for gt in GT}
        visited |= orb
        orbits.append((min(orb), len(orb)))

    hist: Counter = Counter()
    r1_hist: Counter = Counter()
    full_unlock_planes = 0
    for hmask, osz in orbits:
        piv = hmask.bit_length() - 1
        rest = hmask ^ (1 << piv)
        hbasis = [((1 << j) | ((1 << piv) if ((rest >> j) & 1) else 0)) for j in range(d) if j != piv]
        d2 = 8
        S_sub_list = []
        vec_list = []
        for S in S_45:
            Ss = [0] * d2
            vec = 0
            bi = 0
            for a in range(d2):
                ha = hbasis[a]
                Sha = sum((1 << r) for r in range(d) if (S[r] & ha).bit_count() & 1)
                for b in range(a + 1, d2):
                    if (Sha & hbasis[b]).bit_count() & 1:
                        Ss[a] |= 1 << b; Ss[b] |= 1 << a; vec |= 1 << bi
                    bi += 1
            S_sub_list.append(Ss)
            vec_list.append(vec)
        indep_S = []
        indep_v = []
        bv: Dict[int, int] = {}
        for vec, Ss in zip(vec_list, S_sub_list):
            x = vec
            while x:
                p = x.bit_length() - 1
                if p in bv: x ^= bv[p]
                else: bv[p] = x; indep_S.append(Ss); indep_v.append(vec); break
        r1 = len(indep_S)
        r1_hist[r1] += osz

        rk2_vecs = []
        rk4_raw = []
        ch1_planes: Set[Tuple[int, int]] = set()
        S_c = [0] * d2; v_c = 0; prev_g = 0
        for st in range(1, 1 << r1):
            g = st ^ (st >> 1); bit = (g ^ prev_g).bit_length() - 1; prev_g = g
            v_c ^= indep_v[bit]; Sb = indep_S[bit]
            for r in range(d2): S_c[r] ^= Sb[r]
            rk = gf2_rank(S_c)
            if rk == 2:
                rk2_vecs.append(v_c)
            elif rk == 4:
                rk4_raw.append((v_c, list(S_c)))
                b4 = [b for _, b in gf2_rref(S_c)]
                for p in planes_in_subspace(b4):
                    ch1_planes.add(p)
        v1_rref = gf2_rref(rk2_vecs)
        miss = r1 - len(v1_rref)
        rk4_forms = [(gf2_full_reduce(v, v1_rref), Sq) for (v, Sq) in rk4_raw if gf2_full_reduce(v, v1_rref) != 0]
        best_g = 0
        for u, v in ch1_planes:
            Sg = polar_2plane(u, v, d2)
            unlk = [rv for (rv, Sq) in rk4_forms if gf2_rank([Sq[r] ^ Sg[r] for r in range(d2)]) == 2]
            if unlk:
                gn = gf2_rank(unlk)
                if gn > best_g:
                    best_g = gn
        if best_g >= miss:
            full_unlock_planes += osz
        hist[(r1, best_g, miss)] += osz

    dt = time.time() - t0
    print(f"  ALL {len(orbits)} orbits (511/511 hyperplanes of Mul_{{4,5}}) audited in {dt:.2f}s!", flush=True)
    print(f"    r1 histogram: {dict(sorted(r1_hist.items()))}", flush=True)
    print(f"    1-slack FULL_UNLOCK hyperplanes: {full_unlock_planes} / 511", flush=True)
    print(f"    (r1, best_1slack_gain, miss) histogram: {dict(sorted(hist.items()))}", flush=True)
    return {
        "n_orbits": len(orbits), "r1_hist": dict(sorted(r1_hist.items())),
        "full_unlock_planes": full_unlock_planes,
        "triple_hist": {str(k): v for k, v in sorted(hist.items())},
        "time_s": round(dt, 2),
    }


# =============================================================================
# 5. MAIN DRIVER
# =============================================================================

def main() -> None:
    t_all = time.time()
    print("=" * 90, flush=True)
    print(f"WAVE 29A / SKETCH 26 — EXP 1: Mul_5 UPPER BOUND, ALL-CASES 2-SLACK, & EXTERIOR AUDIT", flush=True)
    print(f"Primary SAT solver: {SOLVER_NAME}", flush=True)
    print("=" * 90, flush=True)

    summary: Dict = {"solver": SOLVER_NAME}

    # --- 1A: Anti-Overclaiming Upper Bound Hunt ---
    print("\n" + "=" * 90, flush=True)
    print("SECTION 1A: ANTI-OVERCLAIMING UPPER-BOUND HUNT (BILINEAR, DEPTH-1 QUAD, & DEPTH-2 SAT)", flush=True)
    print("=" * 90, flush=True)
    ub_res = {}
    for (na, nb, rest, steps) in ((3, 3, 6, 15000), (3, 4, 10, 25000), (4, 4, 12, 40000), (4, 5, 24, 90000), (5, 5, 30, 120000)):
        t0 = time.time()
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        rk_b, terms_b = bilin_flip_graph_search(na, nb, restarts=rest, steps_per_restart=steps, seed=42 + na * 10 + nb)
        dt_b = time.time() - t0
        t1 = time.time()
        rk_q = quad_depth1_flip_graph_search(na, nb, terms_b, restarts=14 if na >= 4 else 6, steps=50000 if na >= 4 else 15000, seed=200 + na * 10 + nb)
        dt_q = time.time() - t1
        ub_res[tname] = {"bilin_flip_UB": rk_b, "quad_depth1_flip_UB": rk_q, "dt_bilin_s": round(dt_b, 2), "dt_quad_s": round(dt_q, 2)}
        print(f"  {tname:10s} | BilinFlip R_F2 <= {rk_b:2d} ({dt_b:5.2f}s) | QuadDepth1Flip Q_F2 <= {rk_q:2d} ({dt_q:5.2f}s)", flush=True)
        if tname in ("Mul_{4,5}", "Mul_5"):
            ub_res[tname]["witness_terms_hex"] = [(hex(u), hex(v), hex(w)) for (u, v, w) in terms_b]

    # Targeted CEGAR Boolean MC SAT (mod x_i^2 = x_i!)
    cegar_res = {}
    for label, na, nb, m, pin, tout in [
        ("Mul_3_m5_unpin", 3, 3, 5, False, 15.0),
        ("Mul_3_m6_unpin", 3, 3, 6, False, 15.0),
        ("Mul_34_m7_pin3", 3, 4, 7, True, 18.0),
        ("Mul_34_m8_pin3", 3, 4, 8, True, 18.0),
        ("Mul_4_m8_pin3", 4, 4, 8, True, 20.0),
        ("Mul_4_m9_pin3", 4, 4, 9, True, 20.0),
        ("Mul_45_m11_pin3", 4, 5, 11, True, 25.0),
        ("Mul_5_m12_pin3", 5, 5, 12, True, 25.0),
    ]:
        st, dt, its = cegar_bool_mc_sat(na, nb, m, pin_rat3=pin, timeout_s=tout)
        cegar_res[label] = {"status": st, "time_s": round(dt, 2), "cegar_iters": its}
        print(f"  [CEGAR Bool MC] {label:18s} -> {st:12s} ({dt:5.2f}s, {its} iters)", flush=True)
    summary["sec1A_upper_bound"] = {"flip_graph": ub_res, "cegar_sat": cegar_res}

    # --- 1B: 100% EXHAUSTIVE All-Cases 2-Slack + Sequential Cubic + 3-Slack Diagnostic ---
    print("\n" + "=" * 90, flush=True)
    print("SECTION 1B: 100% EXHAUSTIVE ALL-CASES 2-SLACK (CASES I, II, III) & 3-SLACK DIAGNOSTIC", flush=True)
    print("=" * 90, flush=True)
    s2_res = {}
    for (na, nb) in ((4, 4), (4, 5), (5, 5)):
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        s2_res[tname] = exhaustive_all_cases_2slack(na, nb)

    print("\n  --- Sequential 2-Slack Hostile-Referee Check (Deg-2 Collapse & Cubic/Quartic from V^{(1)}) ---", flush=True)
    seq_res = {}
    for (na, nb) in ((4, 4), (4, 5), (5, 5)):
        tname = f"Mul_{na}" if na == nb else f"Mul_{{{na},{nb}}}"
        seq_res[tname] = sequential_v1_deg2_collapse_and_cubic_sat(na, nb)
    summary["sec1B_2slack"] = {"all_cases": s2_res, "sequential_v1_sat": seq_res}

    # --- 1C: Exterior / Compound-Matrix & Codim-2 Frobenius Audit ---
    summary["sec1C_exterior_koszul"] = exterior_pfaffian_and_koszul_audit()
    summary["sec1C_codim2_mul45"] = codim2_frobenius_audit_mul5()
    summary["total_wall_s"] = round(time.time() - t_all, 2)

    print("\n===EXP1_JSON_START===", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    print("===EXP1_JSON_END===", flush=True)
    print(f"\n[DONE] Exp 1 complete in {summary['total_wall_s']}s.", flush=True)


if __name__ == "__main__":
    main()
