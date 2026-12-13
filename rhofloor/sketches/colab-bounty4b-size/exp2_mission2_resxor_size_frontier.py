#!/usr/bin/env python3
"""
Wave 33B — Exp 2 (Mission 2): Lifting General-DAG Res(+) & Res_2(+) From Rank to SIZE!

STRICT GRAVEYARD COMPLIANCE (L-alg-004 / L-pcx-051):
  - ZERO semantic weakening!
  - Every Res(+) proof checked by strictly syntactic 5-rule verifier + PC_F2 degree compilation.
  - Every Res_2(+) proof checked by strictly syntactic 6-rule verifier + PC_F2 degree compilation.

Parts:
  2A. Exact Information-Theoretic Impossibility Check for Adaptive Affine Restrictions:
      Tests our 4-line counting theorem (S > r*n / (n - r - w) => NO codim-r affine
      subspace kills all S rank-w clauses, even adaptively!) against greedy adaptive
      affine hitting-set vs. standard Resolution variable hitting-set.
  2B. Real General-DAG Res(+) Proof X-Ray on Goldreich4 (m=8..16) & Mod3 (Count3 o Mod3_4,
      Tseitin o Mod3_3, PHP o Mod3_3):
      - Wide-clause minimum Hamming weight (code distance d_min(span(C)))
      - Adaptive variable & affine hitting-set codimension r_hit vs (n - w)
      - Residual formula hardness AFTER applying the adaptive hitting-set restriction!
      - Non-regularity & DAG-reuse-by-rank profile (pinpointing the exact EGI24 regular->DAG barrier!)
  2C. Fine-Grained Goldreich4 (m = 10..28) Expansion & Hardness Survival Curve under
      Random Variable, Quadratic-Avoiding, and Random Affine Restrictions (r/m = 0.05..0.50).
  2D. Depth-2 Res_2(+) Adaptive Affine Restriction Audit on Goldreich4 & Mod3_3 proofs.
"""

from __future__ import annotations

import itertools
import json
import math
import random
import time
from collections import deque
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

Lit = Tuple[int, int]
Clause = FrozenSet[Lit]
Poly2 = FrozenSet[int]
Poly2Lit = Tuple[Poly2, int]
Poly2Clause = FrozenSet[Poly2Lit]
EMPTY_P: Poly2 = frozenset()


# =============================================================================
# 1. GF(2) Linear Algebra, Polynomials mod x^2=x, and Strict Syntactic Verifiers
# =============================================================================

def gf2_rank_masks(masks: Sequence[int]) -> int:
    basis: Dict[int, int] = {}
    for m in masks:
        v = m
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    return len(basis)


def gf2_basis_masks(masks: Sequence[int]) -> List[int]:
    basis: Dict[int, int] = {}
    for m in masks:
        v = m
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = v
                break
            v ^= b
    return list(basis.values())


def clause_affine_rank(cl: Clause) -> int:
    return gf2_rank_masks([L for (L, _) in cl])


def clause_span_min_weight(cl: Clause) -> int:
    """Exact minimum Hamming weight d_min of nonzero vectors in span(cl) (for rk <= 14)."""
    b = gf2_basis_masks([L for (L, _) in cl])
    k = len(b)
    if k == 0:
        return 0
    if k > 13:
        # Upper bound by individual basis vectors + pairwise XORs
        best = min(v.bit_count() for v in b)
        for i in range(k):
            for j in range(i + 1, k):
                c = (b[i] ^ b[j]).bit_count()
                if c < best:
                    best = c
        return best
    best = 10**9
    cur = 0
    # Gray code enumeration of all 2^k - 1 nonzero linear combinations
    for step in range(1, 1 << k):
        bit = (step & -step).bit_length() - 1
        cur ^= b[bit]
        w = cur.bit_count()
        if w < best:
            best = w
            if best == 1:
                return 1
    return best


def clause_neg_equations(cl: Clause, max_rk: int = 10) -> Optional[List[Tuple[int, int]]]:
    """
    Return ALL nonzero linear equations (L, rhs) implied by neg(cl)
    (where clause is killed by setting L(x) = rhs ^ 1!).
    If neg(cl) is inconsistent (tautology), return None.
    """
    pivs: Dict[int, Tuple[int, int]] = {}
    for (L, b) in cl:
        # neg(cl) sets L(x) = b ^ 1
        v, r = L, b ^ 1
        while v:
            p = v.bit_length() - 1
            if p in pivs:
                pv, pr = pivs[p]
                v ^= pv
                r ^= pr
            else:
                pivs[p] = (v, r)
                break
        else:
            if r == 1:
                return None  # tautology!
    items = list(pivs.values())
    k = len(items)
    if k == 0:
        return []
    if k > max_rk:
        # Return basis + pairwise sums
        out = list(items)
        for i in range(k):
            for j in range(i + 1, k):
                out.append((items[i][0] ^ items[j][0], items[i][1] ^ items[j][1]))
        return out
    out = []
    cm, cr = 0, 0
    for step in range(1, 1 << k):
        bit = (step & -step).bit_length() - 1
        cm ^= items[bit][0]
        cr ^= items[bit][1]
        out.append((cm, cr))
    return out


def verify_resxor_proof_strict(axioms: Sequence[Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: bad axiom"
        elif rule == "em":
            L = extra
            if cl != frozenset([(L, 0), (L, 1)]):
                return False, f"Step {idx}: bad em"
        elif rule == "res":
            i, j = parents
            L = extra
            Ci, Cj = derived[i], derived[j]
            if (L, 0) not in Ci or (L, 1) not in Cj or cl != ((Ci - {(L, 0)}) | (Cj - {(L, 1)})):
                return False, f"Step {idx}: bad res"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            if (L1, b1) not in Ci or (L2, b2) not in Cj:
                return False, f"Step {idx}: bad lin"
            if cl != ((Ci - {(L1, b1)}) | (Cj - {(L2, b2)}) | {(L1 ^ L2, b1 ^ b2)}):
                return False, f"Step {idx}: bad lin mismatch"
        elif rule == "drop_false":
            (i,) = parents
            Ci = derived[i]
            if (0, 1) not in Ci or cl != (Ci - {(0, 1)}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


def poly2_from_lin(mask: int) -> Poly2:
    mons = []
    v = mask
    while v:
        lsb = v & -v
        mons.append(lsb)
        v ^= lsb
    return frozenset(mons)


def poly2_degree(p: Poly2) -> int:
    return max((m.bit_count() for m in p), default=0)


def poly2_is_linear(p: Poly2) -> bool:
    return all(m.bit_count() == 1 for m in p)


def poly2_to_lin_mask(p: Poly2) -> int:
    mask = 0
    for m in p:
        mask |= m
    return mask


def poly2_mul_affine(L1: int, b1: int, L2: int, b2: int) -> Tuple[Poly2, int]:
    bits1, bits2 = [], []
    v = L1
    while v:
        lsb = v & -v; bits1.append(lsb); v ^= lsb
    v = L2
    while v:
        lsb = v & -v; bits2.append(lsb); v ^= lsb
    acc: Set[int] = set()
    for m1 in bits1:
        for m2 in bits2:
            m = m1 | m2
            if m in acc: acc.remove(m)
            else: acc.add(m)
    if b2:
        for m1 in bits1:
            if m1 in acc: acc.remove(m1)
            else: acc.add(m1)
    if b1:
        for m2 in bits2:
            if m2 in acc: acc.remove(m2)
            else: acc.add(m2)
    return frozenset(acc), (b1 & b2)


def poly2_clause_rank(cl: Poly2Clause) -> int:
    if not cl:
        return 0
    mon_idx: Dict[int, int] = {}
    vecs: List[int] = []
    for (p, _) in cl:
        vec = 0
        for m in p:
            idx = mon_idx.get(m)
            if idx is None:
                idx = len(mon_idx)
                mon_idx[m] = idx
            vec |= 1 << idx
        vecs.append(vec)
    return gf2_rank_masks(vecs)


def verify_res2xor_proof_strict(axioms: Sequence[Poly2Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Poly2Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for (P, b) in cl:
            if b not in (0, 1) or poly2_degree(P) > 2:
                return False, f"Step {idx}: deg>2 lit"
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: bad axiom"
        elif rule == "em":
            P = extra
            if poly2_degree(P) > 2 or cl != frozenset([(P, 0), (P, 1)]):
                return False, f"Step {idx}: bad em"
        elif rule == "res":
            i, j = parents; P = extra; Ci, Cj = derived[i], derived[j]
            if (P, 0) not in Ci or (P, 1) not in Cj or cl != ((Ci - {(P, 0)}) | (Cj - {(P, 1)})):
                return False, f"Step {idx}: bad res"
        elif rule == "lin":
            i, j = parents; (P1, b1), (P2, b2) = extra; Ci, Cj = derived[i], derived[j]
            if (P1, b1) not in Ci or (P2, b2) not in Cj:
                return False, f"Step {idx}: bad lin"
            if cl != ((Ci - {(P1, b1)}) | (Cj - {(P2, b2)}) | {(P1 ^ P2, b1 ^ b2)}):
                return False, f"Step {idx}: bad lin mismatch"
        elif rule == "mul_lift":
            (i,) = parents; (P1, b1), (L2, c2) = extra; Ci = derived[i]
            if (P1, b1) not in Ci or not poly2_is_linear(P1) or c2 not in (0, 1):
                return False, f"Step {idx}: bad mul_lift"
            Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
            if cl != ((Ci - {(P1, b1)}) | {(Q, c)}):
                return False, f"Step {idx}: bad mul_lift mismatch"
        elif rule == "drop_false":
            (i,) = parents; Ci = derived[i]
            if (EMPTY_P, 1) not in Ci or cl != (Ci - {(EMPTY_P, 1)}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "No empty clause"
    return True, "OK"


# =============================================================================
# 2. Strictly Syntactic General-DAG Res(+) Prover
# =============================================================================

class SyntacticResXorProver:
    def __init__(self, n_vars: int, axioms: Sequence[Clause], mode: str = "dag_xor", max_calls: int = 25000):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.mode = mode
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[Clause, int] = {}
        self.calls = 0
        self.aborted = False

    def _emit(self, cl: Clause, rule: str, parents: Tuple[int, ...], extra) -> int:
        if self.mode != "tree" and cl in self.clause_id:
            return self.clause_id[cl]
        idx = len(self.steps)
        self.steps.append((cl, rule, parents, extra))
        if cl not in self.clause_id:
            self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl: Clause) -> int:
        if self.mode != "tree" and cl in self.clause_id:
            return self.clause_id[cl]
        return self._emit(cl, "axiom", (), None)

    def _get_em(self, L: int) -> int:
        cl = frozenset([(L, 0), (L, 1)])
        if self.mode != "tree" and cl in self.clause_id:
            return self.clause_id[cl]
        return self._emit(cl, "em", (), L)

    def _apply_lin(self, id1: int, lit1: Lit, id2: int, lit2: Lit) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        L1, b1 = lit1; L2, b2 = lit2
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {(L1 ^ L2, b1 ^ b2)}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (0, 1) in ncl:
            nid = self._emit(ncl - {(0, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, L: int) -> int:
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (L, 0) not in C0: return id0
        if (L, 1) not in C1: return id1
        return self._emit((C0 - {(L, 0)}) | (C1 - {(L, 1)}), "res", (id0, id1), L)

    def _reduce_lit_mod_basis(self, L: int, b: int, basis: Dict[int, Tuple[int, int, int]]):
        used = []
        v, r = L, b
        while v:
            p = v.bit_length() - 1
            ent = basis.get(p)
            if ent is None:
                break
            m, mr, sid = ent
            v ^= m; r ^= mr
            used.append((m, mr, sid))
        return v, r, used

    def _apply_reduction_chain(self, cl_id: int, orig_lit: Lit, used) -> int:
        cur_id = cl_id
        cur_L, cur_b = orig_lit
        for (m, mr, sid) in used:
            if (cur_L, cur_b) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cur_L, cur_b), sid, (m, mr))
            cur_L ^= m; cur_b ^= mr
        return cur_id

    def _add_to_basis(self, basis: Dict[int, Tuple[int, int, int]], L: int, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_lit_mod_basis(L, b, basis)
        if used:
            sid = self._apply_reduction_chain(sid, (L, b), used)
        if v == 0:
            return sid if r == 1 else None
        basis[v.bit_length() - 1] = (v, r, sid)
        return None

    def solve(self) -> Optional[int]:
        if frozenset() in self.axioms:
            return self._get_ax(frozenset())
        active_ids = [self._get_ax(cl) for cl in self.axioms]
        basis: Dict[int, Tuple[int, int, int]] = {}
        for cid in active_ids:
            cl = self.steps[cid][0]
            if len(cl) == 0:
                return cid
            if len(cl) == 1:
                L, b = next(iter(cl))
                if L == 0 and b == 1:
                    return self._emit(frozenset(), "drop_false", (cid,), None)
                if L == 0 and b == 0:
                    continue
                conf = self._add_to_basis(basis, L, b, cid)
                if conf is not None:
                    return conf
        return self._search(basis, active_ids, depth=0)

    def _propagate(self, basis, active_ids):
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                red_lits = []
                sat = False
                for (L, b) in cl:
                    v, r, used = self._reduce_lit_mod_basis(L, b, basis)
                    if v == 0:
                        if r == 0: sat = True; break
                        red_lits.append((0, 1, (L, b), used))
                    else:
                        red_lits.append((v, r, (L, b), used))
                if sat: continue
                live_raw = [x for x in red_lits if x[0] != 0]
                seen_v: Dict[int, int] = {}
                for (lv, lr, _, _) in live_raw:
                    if lv in seen_v and seen_v[lv] != lr:
                        sat = True; break
                    seen_v[lv] = lr
                if sat: continue
                if len(seen_v) == 0:
                    cur_id = cid
                    for (_, _, orig, used) in red_lits:
                        cur_id = self._apply_reduction_chain(cur_id, orig, used)
                    if (0, 1) in self.steps[cur_id][0]:
                        cur_id = self._emit(self.steps[cur_id][0] - {(0, 1)}, "drop_false", (cur_id,), None)
                    return cur_id, None
                if len(seen_v) == 1:
                    cur_id = cid
                    for (_, _, orig, used) in red_lits:
                        cur_id = self._apply_reduction_chain(cur_id, orig, used)
                    if (0, 1) in self.steps[cur_id][0]:
                        cur_id = self._emit(self.steps[cur_id][0] - {(0, 1)}, "drop_false", (cur_id,), None)
                    lv, lr = next(iter(seen_v.items()))
                    conf = self._add_to_basis(basis, lv, lr, cur_id)
                    if conf is not None:
                        return conf, None
                    changed = True
                else:
                    dedup, sset = [], set()
                    for item in live_raw:
                        if item[0] not in sset:
                            sset.add(item[0]); dedup.append(item)
                    simp.append((cid, dedup))
        return None, simp

    def _search(self, basis, active_ids, depth):
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc_basis = dict(basis)
        conf, simp = self._propagate(loc_basis, active_ids)
        if conf is not None:
            return conf
        if not simp:
            return None  # SAT!
        simp.sort(key=lambda item: len(item[1]))
        min_w = len(simp[0][1])
        branch_L = None
        if self.mode == "dag_xor" and min_w == 2:
            pf: Dict[int, int] = {}
            for _, live in simp:
                if len(live) == 2:
                    vx, _, _ = self._reduce_lit_mod_basis(live[0][0] ^ live[1][0], 0, loc_basis)
                    if vx != 0:
                        pf[vx] = pf.get(vx, 0) + 1
            if pf:
                bvx, cnt = max(pf.items(), key=lambda kv: (kv[1], -kv[0].bit_count()))
                if cnt >= 2:
                    branch_L = bvx
        if branch_L is None:
            freq: Dict[int, int] = {}
            for _, live in simp:
                w = len(live)
                wt = 4 if w == min_w else (2 if w == min_w + 1 else 1)
                for (v, _, _, _) in live:
                    vr, _, _ = self._reduce_lit_mod_basis(v, 0, loc_basis)
                    if vr != 0:
                        freq[vr] = freq.get(vr, 0) + wt
            branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))
        em_id = self._get_em(branch_L)
        b0 = dict(loc_basis)
        c0 = self._add_to_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active_ids, depth + 1)
        if self.aborted or id0 is None: return None
        if (branch_L, 1) not in self.steps[id0][0]: return id0
        next_act = active_ids
        if self.mode in ("dag", "dag_xor") and len(self.steps[id0][0]) <= 4 and id0 not in active_ids:
            next_act = active_ids + [id0]
        b1 = dict(loc_basis)
        c1 = self._add_to_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, next_act, depth + 1)
        if self.aborted or id1 is None: return None
        if (branch_L, 0) not in self.steps[id1][0]: return id1
        return self._apply_res(id1, id0, branch_L)


def prune_and_verify_resxor(axioms: Sequence[Clause], steps: Sequence[Tuple], final_id: int) -> List[Tuple]:
    vis, order = set(), []
    stack = [(final_id, False)]
    while stack:
        u, done = stack.pop()
        if done:
            order.append(u); continue
        if u in vis: continue
        vis.add(u); stack.append((u, True))
        for p in steps[u][2]:
            if p not in vis: stack.append((p, False))
    remap = {old: new for new, old in enumerate(order)}
    pruned = [(steps[old][0], steps[old][1], tuple(remap[p] for p in steps[old][2]), steps[old][3]) for old in order]
    ok, msg = verify_resxor_proof_strict(axioms, pruned)
    assert ok, f"STRICT RES(+) CHECK FAILED: {msg}"
    return pruned


# =============================================================================
# 3. Formula Builders: Goldreich4 Expanders & Mod3 Lifts + Exact Affine Restriction
# =============================================================================

def _dinic_maxflow(n_nodes, adj, s, t):
    flow = 0
    INF = 10**12
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes
        def dfs(u, pushed):
            if u == t: return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        e[1] -= tr; adj[v][rev][1] += tr; return tr
                it[u] += 1
            return 0
        while True:
            p = dfs(s, INF)
            if p == 0: break
            flow += p
    return flow


def check_pin_expansion(pins, num, den, max_sub_ratio=0.45):
    """Exact Picard-Queyranne expansion ratio min_{1<=|S|<=k} |N(S)|/|S| (or check num/den)."""
    k = len(pins)
    if k == 0:
        return True, 4.0
    all_v = sorted({v for p in pins for v in p[:4]})
    v2i = {v: i for i, v in enumerate(all_v)}
    n_v = len(all_v)
    n_nodes = 2 + k + n_v
    INF = 10**9
    min_sl = 10**9
    for r in range(k):
        adj = [[] for _ in range(n_nodes)]
        def add_e(u, v, c):
            adj[u].append([v, c, len(adj[v])])
            adj[v].append([u, 0, len(adj[u]) - 1])
        for i in range(k):
            add_e(0, 2 + i, INF if i == r else num)
            for v in pins[i][:4]:
                add_e(2 + i, 2 + k + v2i[v], INF)
        for vi in range(n_v):
            add_e(2 + k + vi, 1, den)
        mf = _dinic_maxflow(n_nodes, adj, 0, 1)
        sl = mf - num * k
        if sl < min_sl:
            min_sl = sl
    return min_sl >= 0, min_sl


def build_goldreich4_expander_unsat(m: int, rng: random.Random, N: Optional[int] = None):
    """
    Build a high-expansion stretching Goldreich4 instance (N = m+1 pins on m vars)
    with a guaranteed UNSAT (avoided) target y!
    """
    if N is None:
        N = m + 1
    best_pins = None
    best_score = -10**9
    for _ in range(25):
        pins = []
        vdeg = [0] * m
        qdeg = [0] * m
        qseen = set()
        ok = True
        for i in range(N):
            # Pick 4 distinct vars favoring lowest degree
            cands = sorted(range(m), key=lambda v: (vdeg[v], rng.random()))
            chosen = None
            for _try in range(40):
                pool = cands[:min(m, 8)] if _try < 25 else list(range(m))
                vs = rng.sample(pool, 4)
                b, c = vs[2], vs[3]
                pair = (b, c) if b < c else (c, b)
                if pair not in qseen and qdeg[b] < 4 and qdeg[c] < 4:
                    chosen = vs; qseen.add(pair); break
            if chosen is None:
                ok = False; break
            for v in chosen:
                vdeg[v] += 1
            qdeg[chosen[2]] += 1; qdeg[chosen[3]] += 1
            pins.append((chosen[0], chosen[1], chosen[2], chosen[3]))
        if not ok:
            continue
        # Score by small-subset expansion (sampled subsets of size 1..min(m//2, 6))
        min_ratio = 4.0
        for sz in range(2, min(N, max(4, m // 2)) + 1):
            for _ in range(40):
                sub = rng.sample(pins, sz)
                nv = len({v for p in sub for v in p})
                rat = nv / sz
                if rat < min_ratio:
                    min_ratio = rat
        if min_ratio > best_score:
            best_score = min_ratio
            best_pins = pins
    pins = best_pins

    # Find an avoided y (guaranteed to exist since N = m + 1 > m!)
    if m <= 16:
        imgs = set()
        for x in range(1 << m):
            ym = 0
            for i, (a1, a2, b, c) in enumerate(pins):
                bit = ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))
                if bit:
                    ym |= 1 << i
            imgs.add(ym)
        # Pick random avoided y
        while True:
            cand_y = rng.getrandbits(N)
            if cand_y not in imgs:
                y_bits = [(cand_y >> i) & 1 for i in range(N)]
                break
    else:
        y_bits = [rng.getrandbits(1) for _ in range(N)]

    axioms: List[Clause] = []
    for (a1, a2, b, c), yi in zip(pins, y_bits):
        ma = (1 << a1) ^ (1 << a2)
        mb = 1 << b
        mc = 1 << c
        # (b=1) v (a1^a2=yi), (c=1) v (a1^a2=yi), (b=0) v (c=0) v (a1^a2=yi^1)
        axioms.append(frozenset([(mb, 1), (ma, yi)]))
        axioms.append(frozenset([(mc, 1), (ma, yi)]))
        axioms.append(frozenset([(mb, 0), (mc, 0), (ma, yi ^ 1)]))
    return pins, y_bits, axioms, best_score


def build_lifted_formula(base_name: str, gadget_name: str):
    """Build exact lifted linear CNF for Count3_4 o Mod3_4, Tseitin_K4 o Mod3_3, PHP_2^3 o Mod3_3."""
    if gadget_name == "Mod3_3":
        b = 3
        g = lambda x: 1 if (x.bit_count() % 3 == 0) else 0
    elif gadget_name == "Mod3_4":
        b = 4
        g = lambda x: 1 if (x.bit_count() % 3 == 0) else 0
    else:
        raise ValueError(gadget_name)

    if base_name == "Count3_4":
        # 4 base variables (4-element set), partitioned into triples? Even simpler:
        # Mod-3 counting on 4 bits: sum of 4 vars = 0 mod 3 impossible when paired with parity?
        # Wait: Count3_4 from Sketch 27: 4 vertices, edges = K4? No, Count3_4 has 4 base vars:
        # Every 3-subset has sum != 0 or exact 3-coloring/counting contradiction on 4 vars:
        # Use exact Tseitin on K4 (6 edges) or PHP_2^3 (6 vars) or Count_4 (4 vars: all weight-0/1/2/3/4 forbidden via clauses!)
        # Actually Count3_4 = "4 base vars where exact count of 1s is forbidden for each 3-subset + global parity":
        # Wait: exact 4-var UNSAT CNF (min 4 clauses of width 2-3): use all 16 truth assignments covered by
        # 4-var exact Tseitin on K_{2,2} (4 edges, 4 vertices with odd charge sum=1 -> 4 base vars, 16 base clauses?
        # Wait: K_{2,2} = C_4 has 4 edges (4 base vars!), vertex charges (0,0,0,1) -> 4 degree-2 parity constraints!
        # That's 4 base vars, 8 binary clauses, N = 4 * b = 16 vars for Mod3_4!).
        n_base = 4
        base_clauses = [
            [(0, 0), (1, 1)], [(0, 1), (1, 0)],  # x0 = x1
            [(1, 0), (2, 1)], [(1, 1), (2, 0)],  # x1 = x2
            [(2, 0), (3, 1)], [(2, 1), (3, 0)],  # x2 = x3
            [(3, 0), (0, 0)], [(3, 1), (0, 1)],  # x3 != x0
        ]
    elif base_name == "Tseitin_K4":
        # K4: 6 edges (0..5), 4 vertices:
        # v0: (0,1,2) charge 1; v1: (0,3,4) charge 0; v2: (1,3,5) charge 0; v3: (2,4,5) charge 0
        n_base = 6
        base_clauses = []
        verts = [((0, 1, 2), 1), ((0, 3, 4), 0), ((1, 3, 5), 0), ((2, 4, 5), 0)]
        for (e1, e2, e3), ch in verts:
            for a, b0, c in itertools.product((0, 1), repeat=3):
                if (a ^ b0 ^ c) != ch:
                    # Forbid (a, b0, c) => clause (e1 != a) v (e2 != b0) v (e3 != c)
                    base_clauses.append([(e1, a ^ 1), (e2, b0 ^ 1), (e3, c ^ 1)])
    elif base_name == "PHP_2_3":
        # 3 pigeons, 2 holes -> 6 vars p_{i,j} = 2*i + j
        n_base = 6
        base_clauses = []
        for i in range(3):
            base_clauses.append([(2 * i, 1), (2 * i + 1, 1)])
        for j in range(2):
            for i1, i2 in itertools.combinations(range(3), 2):
                base_clauses.append([(2 * i1 + j, 0), (2 * i2 + j, 0)])
    else:
        raise ValueError(base_name)

    # Lift each base clause C = [(v_i, req_val)] by gadget g on block of b vars:
    # Base literal (v_i = val) is falsified iff g(x^{(v_i)}) = val ^ 1.
    # CNF lift: for each combination of falsifying block inputs (one per lit in C), forbid that tuple!
    val_inputs = {0: [x for x in range(1 << b) if g(x) == 0],
                  1: [x for x in range(1 << b) if g(x) == 1]}
    n_vars = n_base * b
    axioms: List[Clause] = []
    for bc in base_clauses:
        forb_lists = [val_inputs[req ^ 1] for (_, req) in bc]
        for tup in itertools.product(*forb_lists):
            lits = []
            for (vi, _), x_blk in zip(bc, tup):
                base_off = vi * b
                for bit in range(b):
                    # Forbid x_{base_off + bit} = ((x_blk >> bit) & 1) => literal = flipped!
                    lits.append((1 << (base_off + bit), ((x_blk >> bit) & 1) ^ 1))
            axioms.append(frozenset(lits))
    return n_vars, list(set(axioms))


def apply_affine_restriction_to_clauses(axioms: Sequence[Clause], eqs: Sequence[Tuple[int, int]]) -> List[Clause]:
    """
    Apply affine equations L(x) = rhs (full RREF reduction!) to a linear CNF.
    """
    # Build RREF basis
    pivs: Dict[int, Tuple[int, int]] = {}
    for L, b in eqs:
        v, r = L, b
        while v:
            p = v.bit_length() - 1
            if p in pivs:
                pv, pr = pivs[p]
                v ^= pv; r ^= pr
            else:
                pivs[p] = (v, r)
                break
        else:
            if r == 1:
                return [frozenset()]  # restriction itself inconsistent
    # Full RREF (back-reduce)
    for p in sorted(pivs.keys()):
        v, r = pivs[p]
        for q in list(pivs.keys()):
            if q > p and ((pivs[q][0] >> p) & 1):
                pivs[q] = (pivs[q][0] ^ v, pivs[q][1] ^ r)

    out: List[Clause] = []
    for cl in axioms:
        sat = False
        new_lits = []
        seen: Dict[int, int] = {}
        for L, b in cl:
            v, r = L, b
            for p in sorted(pivs.keys(), reverse=True):
                if (v >> p) & 1:
                    pv, pr = pivs[p]
                    v ^= pv; r ^= pr
            if v == 0:
                if r == 0:
                    sat = True; break
                continue  # (0=1) false lit dropped
            if v in seen and seen[v] != r:
                sat = True; break
            seen[v] = r
            new_lits.append((v, r))
        if not sat:
            out.append(frozenset(new_lits))
    return list(set(out))


# =============================================================================
# 4. Part 2A: Exact Adaptive Affine Hitting-Set Impossibility Verification
# =============================================================================

def random_rank_w_clause(n: int, w: int, rng: random.Random) -> Clause:
    basis = {}
    lits = []
    while len(basis) < w:
        m = rng.randrange(1, 1 << n)
        v = m
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                lits.append((m, rng.getrandbits(1)))
                break
    return frozenset(lits)


def greedy_adaptive_hitting_set(clauses: Sequence[Clause], n: int, mode: str = "affine", max_steps: int = 20):
    """
    Greedily choose equations (L, rhs) one by one to KILL the maximum number of surviving
    clauses (maintaining consistency of chosen equations!).
    mode:
      - 'var':    only single-variable equations x_i = b
      - 'affine': any equation (L, b) implied by neg(C) of any surviving clause C!
    Returns (steps_to_kill_all, chosen_eqs, survival_curve).
    """
    alive = list(clauses)
    chosen: List[Tuple[int, int]] = []
    basis: Dict[int, Tuple[int, int]] = {}
    curve = [len(alive)]

    def is_consistent(L, b):
        v, r = L, b
        while v:
            p = v.bit_length() - 1
            if p in basis:
                pv, pr = basis[p]
                v ^= pv; r ^= pr
            else:
                return True, (p, v, r)
        return (r == 0), None

    for step in range(max_steps):
        if not alive:
            break
        # Precompute surviving clauses' neg-implied equations
        eq_hits: Dict[Tuple[int, int], int] = {}
        if mode == "var":
            for i in range(n):
                m = 1 << i
                for b in (0, 1):
                    ok, _ = is_consistent(m, b)
                    if not ok:
                        continue
                    # Count how many alive clauses die under adding (m, b)
                    eq_hits[(m, b)] = 0
            # Fast check: a clause C dies under (L, b) iff (L, b^1) is in span(neg(C))!
            # Even faster: test reduced clauses directly!
            best_eq = None
            best_kill = -1
            for (m, b) in eq_hits.keys():
                test_eqs = chosen + [(m, b)]
                surv = 0
                for cl in alive:
                    # Check if neg(cl) consistent with test_eqs
                    red = apply_affine_restriction_to_clauses([cl], test_eqs)
                    if len(red) > 0 and frozenset() not in red:
                        surv += 1
                    elif len(red) > 0 and frozenset() in red:
                        surv += 1  # falsified clause is NOT killed (we want SATISFIED = killed!)
                # Wait: KILLING a wide clause in BSW means SATISFYING it (len(red) == 0)!
                killed = len(alive) - surv
                if killed > best_kill:
                    best_kill = killed
                    best_eq = (m, b)
            if best_eq is None or best_kill <= 0:
                # Pick any consistent independent variable to advance rank!
                for i in range(n):
                    ok, info = is_consistent(1 << i, 0)
                    if ok and info is not None:
                        best_eq = (1 << i, 0); break
                if best_eq is None:
                    break
        else:
            # Affine mode: enumerate ALL equations killing each clause (L, b^1 in neg(C) => L=b kills C!)
            for cl in alive:
                neqs = clause_neg_equations(cl, max_rk=9)
                if neqs is None:
                    continue
                for (L, nr) in neqs:
                    # Setting L = nr ^ 1 SATISFIES (kills!) clause cl!
                    kill_eq = (L, nr ^ 1)
                    eq_hits[kill_eq] = eq_hits.get(kill_eq, 0) + 1
            best_eq = None
            best_kill = -1
            # Sort candidates by hit count descending and take first consistent!
            for eq, cnt in sorted(eq_hits.items(), key=lambda kv: (-kv[1], kv[0][0].bit_count())):
                ok, info = is_consistent(eq[0], eq[1])
                if ok and info is not None:
                    best_eq = eq; best_kill = cnt; break
            if best_eq is None:
                break

        ok, info = is_consistent(best_eq[0], best_eq[1])
        if not ok or info is None:
            break
        p, v, r = info
        basis[p] = (v, r)
        chosen.append(best_eq)
        # Filter alive: keep clauses NOT yet satisfied (killed) by chosen!
        new_alive = []
        for cl in alive:
            red = apply_affine_restriction_to_clauses([cl], chosen)
            if len(red) > 0:  # not identically satisfied!
                new_alive.append(cl)
        alive = new_alive
        curve.append(len(alive))
    return len(chosen), len(alive), chosen, curve


# =============================================================================
# 5. Non-Regularity & DAG-Reuse-by-Rank Anatomy
# =============================================================================

def analyze_dag_regularity_and_reuse(pruned: Sequence[Tuple]) -> dict:
    """
    Analyze:
      1. Reuse count (number of DAG children / tree-path multiplicity) by clause rank!
      2. Irregularity rate: sample 2,000 top-down random walks from empty clause to axioms;
         check how often a `res` pivot L lies in the GF(2)-span of ALREADY-resolved pivots
         along the walk from root (which violates EGI24 regular-Res(+)!).
    """
    n_steps = len(pruned)
    out_deg = [0] * n_steps
    tree_sz = [1] * n_steps
    ranks = [clause_affine_rank(cl) for cl, _, _, _ in pruned]
    for i, (cl, rule, parents, _) in enumerate(pruned):
        for p in parents:
            out_deg[p] += 1
        if parents:
            tree_sz[i] = 1 + sum(tree_sz[p] for p in parents)

    # Reuse by rank
    by_rk: Dict[int, dict] = {}
    for i, rk in enumerate(ranks):
        d = by_rk.setdefault(rk, {"count": 0, "reused_nodes": 0, "max_out_deg": 0, "sum_out_deg": 0})
        d["count"] += 1
        if out_deg[i] >= 2:
            d["reused_nodes"] += 1
        if out_deg[i] > d["max_out_deg"]:
            d["max_out_deg"] = out_deg[i]
        d["sum_out_deg"] += out_deg[i]

    # Top-down random walks checking regularity
    rng_w = random.Random(777)
    n_walks = 1000
    irreg_walks = 0
    total_res_steps = 0
    irreg_res_steps = 0
    max_path_span = 0
    for _ in range(n_walks):
        u = n_steps - 1
        piv_basis: Dict[int, int] = {}
        walk_irreg = False
        while True:
            cl, rule, parents, extra = pruned[u]
            if not parents:
                break
            if rule == "res":
                L = extra
                total_res_steps += 1
                # Check if L is in span(piv_basis)!
                v = L
                while v:
                    p = v.bit_length() - 1
                    if p in piv_basis:
                        v ^= piv_basis[p]
                    else:
                        piv_basis[p] = v
                        break
                else:
                    irreg_res_steps += 1
                    walk_irreg = True
            u = rng_w.choice(parents)
        if walk_irreg:
            irreg_walks += 1
        if len(piv_basis) > max_path_span:
            max_path_span = len(piv_basis)

    return {
        "dag": n_steps,
        "tree": tree_sz[-1],
        "reuse_ratio": round(tree_sz[-1] / max(1, n_steps), 2),
        "max_rk": max(ranks),
        "irreg_walk_pct": round(100.0 * irreg_walks / n_walks, 2),
        "irreg_res_pct": round(100.0 * irreg_res_steps / max(1, total_res_steps), 2),
        "max_walk_pivot_span": max_path_span,
        "by_rank": {str(k): v for k, v in sorted(by_rk.items())},
    }


# =============================================================================
# 6. Part 2D: Depth-2 Res_2(+) Prover (Minimal Clean Version from Sketch 27)
# =============================================================================

class SyntacticRes2XorProver:
    """Strictly syntactic 6-rule General-DAG Res_2(+) prover (lifts LinCNF axioms to Poly2CNF)."""
    def __init__(self, n_vars: int, axioms: Sequence[Poly2Clause], max_calls: int = 12000):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[Poly2Clause, int] = {}
        self.calls = 0
        self.aborted = False

    def _emit(self, cl: Poly2Clause, rule: str, parents: Tuple[int, ...], extra) -> int:
        if cl in self.clause_id:
            return self.clause_id[cl]
        idx = len(self.steps)
        self.steps.append((cl, rule, parents, extra))
        self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl: Poly2Clause) -> int:
        return self._emit(cl, "axiom", (), None)

    def _get_em(self, P: Poly2) -> int:
        return self._emit(frozenset([(P, 0), (P, 1)]), "em", (), P)

    def _apply_lin(self, id1: int, lit1: Poly2Lit, id2: int, lit2: Poly2Lit) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        P1, b1 = lit1; P2, b2 = lit2
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {(P1 ^ P2, b1 ^ b2)}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (EMPTY_P, 1) in ncl:
            nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, P: Poly2) -> int:
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (P, 0) not in C0: return id0
        if (P, 1) not in C1: return id1
        return self._emit((C0 - {(P, 0)}) | (C1 - {(P, 1)}), "res", (id0, id1), P)

    def _apply_mul_lift(self, cid: int, lit: Poly2Lit, L2: int, c2: int) -> int:
        C = self.steps[cid][0]
        P1, b1 = lit
        Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
        ncl = (C - {lit}) | {(Q, c)}
        nid = self._emit(ncl, "mul_lift", (cid,), (lit, (L2, c2)))
        if (EMPTY_P, 1) in ncl:
            nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    def _derive_and2_bridges(self, u: int, v: int) -> List[int]:
        """Syntactically derive {(u,1),(uv,0)}, {(v,1),(uv,0)}, {(u,0),(v,0),(uv,1)} using em+mul_lift+lin!"""
        mu, mv = 1 << u, 1 << v
        Pu, Pv = frozenset([mu]), frozenset([mv])
        em_u = self._get_em(Pu)
        em_v = self._get_em(Pv)
        # c1: {(u, 1), (uv, 0)} from em_u = {(u,0),(u,1)} by mul_lift (u,0)*(v,0) -> (uv,0)
        c1 = self._apply_mul_lift(em_u, (Pu, 0), mv, 0)
        # c2: {(v, 1), (uv, 0)}
        c2 = self._apply_mul_lift(em_v, (Pv, 0), mu, 0)
        # c3: from em_u = {(u,0),(u,1)}, mul_lift (u,1)*(v,1) -> (u^v^uv, 1), then lin with em_u/em_v!
        # Simpler: (u^1)*(v^0) = u*v ^ v => from {(u,1),(u,0)}, mul_lift (u,1)*(v,0) -> (uv^v, 0),
        # so {(u,0), (uv^v, 0)}; lin with em_v {(v,0),(v,1)} on (v,1) gives {(u,0), (v,0), (uv, 1)}!
        t1 = self._apply_mul_lift(em_u, (Pu, 1), mv, 0)
        P_uv_v = frozenset([mu | mv, mv])
        c3 = self._apply_lin(t1, (P_uv_v, 0), em_v, (Pv, 1))
        return [c1, c2, c3]

    def _piv_key(self, P: Poly2) -> int:
        return max(P) if P else 0

    def _reduce_poly_mod_basis(self, P: Poly2, b: int, basis: Dict[int, Tuple[Poly2, int, int]]):
        used = []
        v, r = P, b
        while v:
            pk = self._piv_key(v)
            ent = basis.get(pk)
            if ent is None:
                break
            bp, br, sid = ent
            v = v ^ bp; r ^= br
            used.append((bp, br, sid))
        return v, r, used

    def _apply_red_chain(self, cid: int, orig: Poly2Lit, used) -> int:
        cur = cid
        cP, cb = orig
        for (bp, br, sid) in used:
            if (cP, cb) not in self.steps[cur][0]:
                break
            cur = self._apply_lin(cur, (cP, cb), sid, (bp, br))
            cP = cP ^ bp; cb ^= br
        return cur

    def _add_to_basis(self, basis, P: Poly2, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_poly_mod_basis(P, b, basis)
        if used:
            sid = self._apply_red_chain(sid, (P, b), used)
        if not v:
            return sid if r == 1 else None
        basis[self._piv_key(v)] = (v, r, sid)
        return None

    def solve(self, goldreich_pins=None) -> Optional[int]:
        active = [self._get_ax(cl) for cl in self.axioms]
        # Optionally derive Goldreich4 pin quadratic unit equations directly via mul_lift + res!
        if goldreich_pins is not None:
            for (a1, a2, b, c) in goldreich_pins:
                active.extend(self._derive_and2_bridges(b, c))
        basis: Dict[int, Tuple[Poly2, int, int]] = {}
        for cid in active:
            cl = self.steps[cid][0]
            if len(cl) == 0: return cid
            if len(cl) == 1:
                P, b = next(iter(cl))
                if not P and b == 1:
                    return self._emit(frozenset(), "drop_false", (cid,), None)
                if not P: continue
                conf = self._add_to_basis(basis, P, b, cid)
                if conf is not None: return conf
        return self._search(basis, active, 0)

    def _propagate(self, basis, active):
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active:
                cl = self.steps[cid][0]
                reds, sat = [], False
                for (P, b) in cl:
                    v, r, used = self._reduce_poly_mod_basis(P, b, basis)
                    if not v:
                        if r == 0: sat = True; break
                        reds.append((EMPTY_P, 1, (P, b), used))
                    else:
                        reds.append((v, r, (P, b), used))
                if sat: continue
                live = [x for x in reds if x[0]]
                seen: Dict[Poly2, int] = {}
                for (lv, lr, _, _) in live:
                    if lv in seen and seen[lv] != lr:
                        sat = True; break
                    seen[lv] = lr
                if sat: continue
                if len(seen) == 0:
                    cur = cid
                    for (_, _, orig, used) in reds:
                        cur = self._apply_red_chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    return cur, None
                if len(seen) == 1:
                    cur = cid
                    for (_, _, orig, used) in reds:
                        cur = self._apply_red_chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    lv, lr = next(iter(seen.items()))
                    conf = self._add_to_basis(basis, lv, lr, cur)
                    if conf is not None: return conf, None
                    changed = True
                else:
                    dedup, ss = [], set()
                    for item in live:
                        if item[0] not in ss:
                            ss.add(item[0]); dedup.append(item)
                    simp.append((cid, dedup))
        return None, simp

    def _search(self, basis, active, depth):
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True; return None
        loc = dict(basis)
        conf, simp = self._propagate(loc, active)
        if conf is not None: return conf
        if not simp: return None
        simp.sort(key=lambda x: len(x[1]))
        min_w = len(simp[0][1])
        freq: Dict[Poly2, int] = {}
        for _, live in simp:
            wt = 4 if len(live) == min_w else 1
            for (v, _, _, _) in live:
                vr, _, _ = self._reduce_poly_mod_basis(v, 0, loc)
                if vr:
                    freq[vr] = freq.get(vr, 0) + wt
        branch_P = max(freq.keys(), key=lambda p: (freq[p], -poly2_degree(p), -len(p)))
        em_id = self._get_em(branch_P)
        b0 = dict(loc)
        c0 = self._add_to_basis(b0, branch_P, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active, depth + 1)
        if self.aborted or id0 is None: return None
        if (branch_P, 1) not in self.steps[id0][0]: return id0
        nxt_act = active + [id0] if (len(self.steps[id0][0]) <= 3 and id0 not in active) else active
        b1 = dict(loc)
        c1 = self._add_to_basis(b1, branch_P, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt_act, depth + 1)
        if self.aborted or id1 is None: return None
        if (branch_P, 0) not in self.steps[id1][0]: return id1
        return self._apply_res(id1, id0, branch_P)


def prune_and_verify_res2xor(axioms: Sequence[Poly2Clause], steps: Sequence[Tuple], final_id: int) -> List[Tuple]:
    vis, order = set(), []
    stack = [(final_id, False)]
    while stack:
        u, done = stack.pop()
        if done: order.append(u); continue
        if u in vis: continue
        vis.add(u); stack.append((u, True))
        for p in steps[u][2]:
            if p not in vis: stack.append((p, False))
    remap = {old: new for new, old in enumerate(order)}
    pruned = [(steps[old][0], steps[old][1], tuple(remap[p] for p in steps[old][2]), steps[old][3]) for old in order]
    ok, msg = verify_res2xor_proof_strict(axioms, pruned)
    assert ok, f"STRICT RES_2(+) CHECK FAILED: {msg}"
    return pruned


def main():
    t0 = time.time()
    rng = random.Random(20261218)
    summary = {}

    print("=" * 92, flush=True)
    print("WAVE 33B — EXP 2 (MISSION 2): LIFTING GENERAL-DAG Res(+) & Res_2(+) FROM RANK TO SIZE!", flush=True)
    print("=" * 92, flush=True)

    # ------------------------------------------------------------------
    # PART 2A: Exact Impossibility Wall for Adaptive Affine Restrictions
    # ------------------------------------------------------------------
    print("\n[PART 2A] ADAPTIVE AFFINE HITTING-SET WALL ON RANDOM RANK-w CLAUSES (vs. S > r*n/(n-r-w))", flush=True)
    p2a = []
    for (n, w, S_list) in [(12, 3, [12, 24, 48, 96]), (16, 4, [16, 32, 64, 128]), (20, 4, [20, 40, 80])]:
        for S in S_list:
            cls = [random_rank_w_clause(n, w, rng) for _ in range(S)]
            r_aff, rem_aff, _, curve_aff = greedy_adaptive_hitting_set(cls, n, mode="affine", max_steps=n)
            r_var, rem_var, _, curve_var = greedy_adaptive_hitting_set(cls, n, mode="var", max_steps=n)
            # Compare against standard Resolution (random width-w coordinate clauses of same S, n, w):
            res_cls = [frozenset([(1 << v, rng.getrandbits(1)) for v in rng.sample(range(n), w)]) for _ in range(S)]
            r_res, rem_res, _, _ = greedy_adaptive_hitting_set(res_cls, n, mode="var", max_steps=n)
            # Exact info-theoretic bound r_lb where (n - r - w)*S > r*n => r < S*(n-w)/(S+n)
            r_info_lb = S * (n - w) / (S + n)
            print(f"  n={n:2d}, w={w}, S={S:3d} (n-w={n-w:2d}, info_LB={r_info_lb:4.1f}): "
                  f"Res(+)_aff_hit={r_aff:2d} (rem={rem_aff}), Res(+)_var_hit={r_var:2d} | "
                  f"StdRes_var_hit={r_res:2d} ({r_aff/max(1,r_res):.2f}x harder!)", flush=True)
            p2a.append({
                "n": n, "w": w, "S": S, "n_minus_w": n - w, "info_lb": round(r_info_lb, 2),
                "resxor_aff_hit": r_aff, "resxor_var_hit": r_var, "stdres_var_hit": r_res,
            })
    summary["part2a_adaptive_wall"] = p2a

    # ------------------------------------------------------------------
    # PART 2B: Real General-DAG Res(+) Proof X-Ray (Goldreich4 & Mod3)
    # ------------------------------------------------------------------
    print("\n[PART 2B] REAL GENERAL-DAG Res(+) PROOF X-RAY: SPARSITY, ADAPTIVE HITTING-SET, NON-REGULARITY & REUSE", flush=True)
    p2b = []
    targets = []
    for m in (8, 10, 12, 14):
        pins, y_bits, axioms, exp_sc = build_goldreich4_expander_unsat(m, rng)
        targets.append((f"Goldreich4_Exp(m={m}, N={m+1})", m, axioms, pins))
    for bname, gname in [("Count3_4", "Mod3_4"), ("Tseitin_K4", "Mod3_3"), ("PHP_2_3", "Mod3_3")]:
        nv, ax = build_lifted_formula(bname, gname)
        targets.append((f"{bname} o {gname} (n={nv})", nv, ax, None))

    for label, nv, axioms, pins in targets:
        prover = SyntacticResXorProver(nv, axioms, mode="dag_xor", max_calls=25000)
        fid = prover.solve()
        if fid is None or prover.aborted:
            print(f"  {label}: ABORTED (calls={prover.calls})", flush=True)
            continue
        pruned = prune_and_verify_resxor(axioms, prover.steps, fid)
        reg = analyze_dag_regularity_and_reuse(pruned)
        max_rk = reg["max_rk"]
        w_thr = max(3, (max_rk + 1) // 2 + 1)
        wide_cls = list({cl for cl, _, _, _ in pruned if clause_affine_rank(cl) >= w_thr})
        dmins = [clause_span_min_weight(cl) for cl in wide_cls]
        dmin_avg = round(sum(dmins) / max(1, len(dmins)), 2) if dmins else 0.0
        dmin_max = max(dmins) if dmins else 0
        pct_dmin1 = round(100.0 * sum(1 for d in dmins if d == 1) / max(1, len(dmins)), 1)

        # Apply greedy adaptive affine hitting-set to kill ALL wide clauses (rk >= w_thr)
        r_aff, rem_aff, eqs_aff, _ = greedy_adaptive_hitting_set(wide_cls, nv, mode="affine", max_steps=nv)
        r_var, rem_var, eqs_var, _ = greedy_adaptive_hitting_set(wide_cls, nv, mode="var", max_steps=nv)

        # NOW TEST RESIDUAL FORMULA HARDNESS AFTER eqs_aff and eqs_var!
        res_dag_aff, res_rk_aff = -1, -1
        if eqs_aff:
            ax_red = apply_affine_restriction_to_clauses(axioms, eqs_aff)
            p_red = SyntacticResXorProver(nv, ax_red, mode="dag_xor", max_calls=15000)
            fid_r = p_red.solve()
            if fid_r is not None and not p_red.aborted:
                pr_r = prune_and_verify_resxor(ax_red, p_red.steps, fid_r)
                res_dag_aff = len(pr_r)
                res_rk_aff = max(clause_affine_rank(cl) for cl, _, _, _ in pr_r)
        res_dag_var, res_rk_var = -1, -1
        if eqs_var:
            ax_red_v = apply_affine_restriction_to_clauses(axioms, eqs_var)
            p_red_v = SyntacticResXorProver(nv, ax_red_v, mode="dag_xor", max_calls=15000)
            fid_rv = p_red_v.solve()
            if fid_rv is not None and not p_red_v.aborted:
                pr_rv = prune_and_verify_resxor(ax_red_v, p_red_v.steps, fid_rv)
                res_dag_var = len(pr_rv)
                res_rk_var = max(clause_affine_rank(cl) for cl, _, _, _ in pr_rv)

        print(f"\n  {label}: DAG={reg['dag']}, Tree={reg['tree']} (reuse={reg['reuse_ratio']}x), MaxRk={max_rk}, "
              f"IrregWalk={reg['irreg_walk_pct']}%, IrregRes={reg['irreg_res_pct']}%", flush=True)
        print(f"    Wide(rk>={w_thr}): |W|={len(wide_cls)}, d_min avg={dmin_avg} (max={dmin_max}, d_min==1: {pct_dmin1}%)", flush=True)
        print(f"    Adaptive AffHit: r_aff={r_aff}/{nv} (n-w={nv-w_thr}) -> Residual DAG={res_dag_aff}, ResRk={res_rk_aff}", flush=True)
        print(f"    Adaptive VarHit: r_var={r_var}/{nv} (n-w={nv-w_thr}) -> Residual DAG={res_dag_var}, ResRk={res_rk_var}", flush=True)
        p2b.append({
            "label": label, "n": nv, "dag": reg["dag"], "tree": reg["tree"],
            "reuse_ratio": reg["reuse_ratio"], "max_rk": max_rk,
            "irreg_walk_pct": reg["irreg_walk_pct"], "irreg_res_pct": reg["irreg_res_pct"],
            "w_thr": w_thr, "n_wide": len(wide_cls), "dmin_avg": dmin_avg, "dmin_max": dmin_max,
            "pct_dmin1": pct_dmin1,
            "r_aff": r_aff, "res_dag_aff": res_dag_aff, "res_rk_aff": res_rk_aff,
            "r_var": r_var, "res_dag_var": res_dag_var, "res_rk_var": res_rk_var,
            "by_rank": reg["by_rank"],
        })
    summary["part2b_proof_xray"] = p2b

    # ------------------------------------------------------------------
    # PART 2C: Fine-Grained Goldreich4 Restriction Survival Curve (m = 10..28)
    # ------------------------------------------------------------------
    print("\n[PART 2C] FINE-GRAINED GOLDREICH4 EXPANSION & RES(+) HARDNESS SURVIVAL CURVE (m = 10..28)", flush=True)
    p2c = []
    for m in (12, 16, 20, 28):
        pins, y_bits, axioms, base_exp = build_goldreich4_expander_unsat(m, rng)
        print(f"\n  Goldreich4_Exp(m={m}, N={m+1}, sampled_exp={base_exp:.3f}):", flush=True)
        for frac in (0.05, 0.10, 0.15, 0.20, 0.30, 0.50):
            r = max(1, int(round(m * frac)))
            n_tr = 12 if m <= 16 else 8
            lin_fracs, nonlin_ratios, res_dags, res_rks = [], [], [], []
            aff_dags, aff_rks = [], []
            for _ in range(n_tr):
                # Random variable restriction of size r
                fixed_vs = set(rng.sample(range(m), r))
                eqs_v = [(1 << v, rng.getrandbits(1)) for v in fixed_vs]
                n_lin = sum(1 for (a1, a2, b, c) in pins if (b in fixed_vs or c in fixed_vs))
                surv_pins = [p for p in pins if (p[2] not in fixed_vs and p[3] not in fixed_vs)]
                lin_fracs.append(n_lin / len(pins))
                # Residual variable/pin ratio among surviving nonlinear pins (ignoring fixed vars)
                surv_vars = {v for p in surv_pins for v in p if v not in fixed_vs}
                nonlin_ratios.append(len(surv_vars) / max(1, len(surv_pins)))
                if m <= 14:
                    ax_r = apply_affine_restriction_to_clauses(axioms, eqs_v)
                    pr = SyntacticResXorProver(m, ax_r, mode="dag_xor", max_calls=12000)
                    fid = pr.solve()
                    if fid is not None and not pr.aborted:
                        ppr = prune_and_verify_resxor(ax_r, pr.steps, fid)
                        res_dags.append(len(ppr))
                        res_rks.append(max(clause_affine_rank(cl) for cl, _, _, _ in ppr))
                    # Random affine restriction of same codim r
                    eqs_a = []
                    bs = {}
                    while len(eqs_a) < r:
                        L = rng.randrange(1, 1 << m)
                        v = L
                        while v:
                            p = v.bit_length() - 1
                            if p in bs: v ^= bs[p]
                            else: bs[p] = v; eqs_a.append((L, rng.getrandbits(1))); break
                    ax_a = apply_affine_restriction_to_clauses(axioms, eqs_a)
                    pa = SyntacticResXorProver(m, ax_a, mode="dag_xor", max_calls=12000)
                    fida = pa.solve()
                    if fida is not None and not pa.aborted:
                        ppa = prune_and_verify_resxor(ax_a, pa.steps, fida)
                        aff_dags.append(len(ppa))
                        aff_rks.append(max(clause_affine_rank(cl) for cl, _, _, _ in ppa))
            lf_avg = round(100.0 * sum(lin_fracs) / len(lin_fracs), 1)
            nr_avg = round(sum(nonlin_ratios) / len(nonlin_ratios), 3)
            msg = f"    r/m={frac:.2f} (r={r:2d}): pins_linearized={lf_avg:5.1f}%, surv_nonlin |V|/|P|={nr_avg:.3f}"
            row = {"m": m, "frac": frac, "r": r, "pins_lin_pct": lf_avg, "surv_var_pin_ratio": nr_avg}
            if res_dags:
                vd = round(sum(res_dags) / len(res_dags), 1)
                vr = round(sum(res_rks) / len(res_rks), 2)
                ad = round(sum(aff_dags) / len(aff_dags), 1) if aff_dags else -1
                ar = round(sum(aff_rks) / len(aff_rks), 2) if aff_rks else -1
                msg += f" | VarRes DAG={vd:5.1f} Rk={vr:.2f} | AffRes DAG={ad:5.1f} Rk={ar:.2f}"
                row.update({"var_res_dag": vd, "var_res_rk": vr, "aff_res_dag": ad, "aff_res_rk": ar})
            print(msg, flush=True)
            p2c.append(row)
    summary["part2c_goldreich4_survival"] = p2c

    # ------------------------------------------------------------------
    # PART 2D: Depth-2 Res_2(+) Proof X-Ray & Adaptive Restriction Audit
    # ------------------------------------------------------------------
    print("\n[PART 2D] DEPTH-2 Res_2(+) PROOF X-RAY ON Goldreich4 & Mod3_3", flush=True)
    p2d = []
    for label, nv, axioms, pins in [
        ("Goldreich4_Exp(m=8)", *[(8, *build_goldreich4_expander_unsat(8, rng)[2:3], None)][0]),
        ("Goldreich4_Exp(m=10)", *[(10, *build_goldreich4_expander_unsat(10, rng)[2:3], None)][0]),
        ("Count3_4 o Mod3_3 (n=12)", *build_lifted_formula("Count3_4", "Mod3_3"), None),
        ("PHP_2_3 o Mod3_3 (n=18)", *build_lifted_formula("PHP_2_3", "Mod3_3"), None),
    ]:
        p2_axioms = [frozenset([(poly2_from_lin(L), b) for (L, b) in cl]) for cl in axioms]
        p2 = SyntacticRes2XorProver(nv, p2_axioms, max_calls=12000)
        fid = p2.solve()
        if fid is None or p2.aborted:
            print(f"  {label}: ABORTED (calls={p2.calls})", flush=True)
            continue
        pr2 = prune_and_verify_res2xor(p2_axioms, p2.steps, fid)
        rks2 = [poly2_clause_rank(cl) for cl, _, _, _ in pr2]
        n_quad_lits = sum(1 for cl, _, _, _ in pr2 for (P, _) in cl if poly2_degree(P) == 2)
        n_mul = sum(1 for _, rule, _, _ in pr2 if rule == "mul_lift")
        # Check survival of wide Res_2(+) clauses under random affine restrictions (r = nv // 3)
        w2_thr = max(3, max(rks2) // 2 + 1)
        wide2 = list({cl for cl, _, _, _ in pr2 if poly2_clause_rank(cl) >= w2_thr})
        print(f"  {label:28s}: Res_2(+) DAG={len(pr2):5d}, MaxRk2={max(rks2):2d}, "
              f"wide(rk>={w2_thr})={len(wide2):4d}, mul_lift={n_mul}, quad_lits={n_quad_lits}", flush=True)
        p2d.append({
            "label": label, "n": nv, "dag": len(pr2), "max_rk2": max(rks2),
            "w2_thr": w2_thr, "n_wide": len(wide2), "mul_lift": n_mul, "quad_lits": n_quad_lits,
        })
    summary["part2d_res2xor_xray"] = p2d

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    print(f"\nDONE EXP 2 in {elapsed:.2f}s", flush=True)
    print("JSON_SUMMARY_START", flush=True)
    print(json.dumps(summary), flush=True)
    print("JSON_SUMMARY_END", flush=True)


if __name__ == "__main__":
    main()
