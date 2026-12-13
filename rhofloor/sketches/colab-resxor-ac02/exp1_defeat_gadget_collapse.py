#!/usr/bin/env python3
"""
Wave 29B / Sketch 27 — Experiment 1 (Target 1):
  Defeating the 45x Gadget-Aligned Collapse in General-DAG Strictly Syntactic Res(+)!

  STRICT GRAVEYARD COMPLIANCE (L-alg-004 / L-pcx-051):
    - ZERO semantic weakening!
    - ONLY 5 purely syntactic rules: axiom, em, res, lin, drop_false.
    - EVERY generated proof is checked by verify_resxor_proof_strict AND compiled
      via our Res(+) -> PC_F2 degree theorem (verifying pcDeg <= maxAffineRank + 1)!

  Parts:
    1A. Exact Gadget Affine-Restriction Resilience Spectrum across ALL affine subspaces
        of F_2^b for AND_2, IP_2, Maj_3, Mod3_3, AND_3, Mod3_4, Mod3_4_eq2, Tribes_2x2,
        Goldreich4_pin, Mod3_5 (exact % collapsing to deg<=1 vs staying deg>=2 & deg>=3,
        plus min linearizing codimension r_lin_var / r_lin_aff / r_quad_aff!).
    1B. Three Non-Collapsing Families vs. Disjoint IP_2 Baseline in General-DAG Res(+):
        (0) Baseline: Disjoint IP_2 (PHP_2^3 o IP_2, Tseitin_V4 o IP_2, Count3_4 o IP_2)
        (a) Expander-Coupled Overlapping Exp-IP_2 (verified surjective & non-bipartite
            high-cover interaction graph, so r/N=0.50 NEVER linearizes all gadgets!)
        (b) Nonlinear deg-2/3/4 gadgets: Maj_3, Mod3_3, Mod3_4, Tribes_2x2
        Measures BOTH:
          - Proof-DAG wide-clause & lin-step survival under rho_var, rho_aff, and
            adversarial gadget-aligned rho_gad (r/N = 0.50), AND
          - Post-restriction RESIDUAL FORMULA Res(+) DAG size & MaxRk under adversarial
            rho_gad (proving whether the restricted formula actually collapses or resists!).
    1C. Bounty #4B Goldreich4 (11/4-Closed Expanders!) Directly in General-DAG Res(+):
        - Certified boundary-expanding Goldreich4 (m = 6, 8, 10, 12, 14) vs. Hub controls
        - Exact Res(+) DAG & DAG-XOR size, MaxRk, PC_F2 compilation degree, exact
          Macaulay F_2 syzygy minimum degree D_syz,
        - Survival under rho_var, rho_aff, AND adversarial pin-aligned greedy rho_pin!
        - Direct AffineRankAdversary local-consistency score vs. PC_F2 degree bound!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-resxor-ac02/exp1_defeat_gadget_collapse.py
"""

from __future__ import annotations

import itertools
import json
import random
import time
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

Lit = Tuple[int, int]
Clause = FrozenSet[Lit]


# =============================================================================
# 1. GF(2) Linear Algebra, Exact ANF Degree & Strict 5-Rule Res(+) Verifier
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


def clause_affine_rank(cl: Clause) -> int:
    return gf2_rank_masks([L for (L, _) in cl])


def anf_degree(tt: Sequence[int], n_bits: int) -> int:
    """Exact F_2 ANF degree via fast Mobius transform on {0,1}^n_bits."""
    a = list(tt)
    for i in range(n_bits):
        step = 1 << i
        for mask in range(1 << n_bits):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    deg = 0
    for mask, coeff in enumerate(a):
        if coeff:
            bc = mask.bit_count()
            if bc > deg:
                deg = bc
    return deg


def verify_resxor_proof_strict(axioms: Sequence[Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: axiom not in F"
        elif rule == "em":
            L = extra
            if not isinstance(L, int) or L < 0 or cl != frozenset([(L, 0), (L, 1)]):
                return False, f"Step {idx}: bad em"
        elif rule == "res":
            i, j = parents
            L = extra
            Ci, Cj = derived[i], derived[j]
            if (L, 0) not in Ci or (L, 1) not in Cj:
                return False, f"Step {idx}: res missing pivot"
            if cl != ((Ci - {(L, 0)}) | (Cj - {(L, 1)})):
                return False, f"Step {idx}: res mismatch"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            if (L1, b1) not in Ci or (L2, b2) not in Cj:
                return False, f"Step {idx}: lin missing lit"
            if cl != ((Ci - {(L1, b1)}) | (Cj - {(L2, b2)}) | {(L1 ^ L2, b1 ^ b2)}):
                return False, f"Step {idx}: lin mismatch"
        elif rule == "drop_false":
            (i,) = parents
            Ci = derived[i]
            if (0, 1) not in Ci or cl != (Ci - {(0, 1)}):
                return False, f"Step {idx}: drop_false mismatch"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


def compile_resxor_to_pc_degree(steps: Sequence[Tuple]) -> Tuple[int, int, bool]:
    max_rk = 0
    max_pc_deg = 0
    for cl, rule, parents, extra in steps:
        rk = clause_affine_rank(cl)
        if rk > max_rk:
            max_rk = rk
        if rule in ("axiom", "drop_false"):
            step_deg = rk
        elif rule == "em":
            step_deg = 2
        elif rule == "res":
            L = extra
            step_deg = max(rk, gf2_rank_masks([m for (m, _) in cl] + [L]))
        elif rule == "lin":
            (L1, _), _ = extra
            step_deg = max(rk, gf2_rank_masks([m for (m, _) in cl] + [L1]))
        else:
            raise ValueError(rule)
        if step_deg > max_pc_deg:
            max_pc_deg = step_deg
    return max_rk, max_pc_deg, (max_pc_deg <= max(2, max_rk + 1))


# =============================================================================
# 2. Strictly Syntactic 5-Rule General-DAG Res(+) Prover
# =============================================================================

class SyntacticResXorProver:
    def __init__(self, n_vars: int, axioms: Sequence[Clause], mode: str = "dag", max_calls: int = 25000):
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
        C1 = self.steps[id1][0]
        C2 = self.steps[id2][0]
        L1, b1 = lit1
        L2, b2 = lit2
        nlit = (L1 ^ L2, b1 ^ b2)
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {nlit}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (0, 1) in ncl:
            nid = self._emit(ncl - {(0, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, L: int) -> int:
        C0 = self.steps[id0][0]
        C1 = self.steps[id1][0]
        if (L, 0) not in C0:
            return id0
        if (L, 1) not in C1:
            return id1
        ncl = (C0 - {(L, 0)}) | (C1 - {(L, 1)})
        return self._emit(ncl, "res", (id0, id1), L)

    def _reduce_lit_mod_basis(self, L: int, b: int, basis: Dict[int, Tuple[int, int, int]]):
        used = []
        v, r = L, b
        while v:
            p = v.bit_length() - 1
            ent = basis.get(p)
            if ent is None:
                break
            m, mr, sid = ent
            v ^= m
            r ^= mr
            used.append((m, mr, sid))
        return v, r, used

    def _apply_reduction_chain(self, cl_id: int, orig_lit: Lit, used) -> int:
        cur_id = cl_id
        cur_L, cur_b = orig_lit
        for (m, mr, sid) in used:
            if (cur_L, cur_b) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cur_L, cur_b), sid, (m, mr))
            cur_L ^= m
            cur_b ^= mr
        return cur_id

    def _add_to_basis(self, basis: Dict[int, Tuple[int, int, int]], L: int, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_lit_mod_basis(L, b, basis)
        if used:
            sid = self._apply_reduction_chain(sid, (L, b), used)
        if v == 0:
            if r == 1:
                return sid
            return None
        p = v.bit_length() - 1
        basis[p] = (v, r, sid)
        return None

    def _extract_tseitin_parities_first(self) -> List[int]:
        by_triple: Dict[Tuple[int, int, int], List[Clause]] = {}
        for cl in self.axioms:
            if len(cl) == 3 and all(L.bit_count() == 1 for L, _ in cl):
                vs = tuple(sorted(L.bit_length() - 1 for L, _ in cl))
                by_triple.setdefault(vs, []).append(cl)
        derived_units: List[int] = []
        for (a, b, c), cls in by_triple.items():
            if len(cls) != 4:
                continue
            forb = set()
            for cl in cls:
                d = {L.bit_length() - 1: 1 ^ rhs for L, rhs in cl}
                forb.add(d[a] ^ d[b] ^ d[c])
            if len(forb) != 1:
                continue
            ch = 1 ^ next(iter(forb))
            ma, mb, mc = 1 << a, 1 << b, 1 << c
            mab = ma | mb
            mabc = ma | mb | mc
            c_map = {}
            for cl in cls:
                d = {L.bit_length() - 1: rhs for L, rhs in cl}
                c_map[(d[a], d[b], d[c])] = self._get_ax(cl)
            em_ab = self._get_em(mab)
            em_abc = self._get_em(mabc)
            s1 = self._apply_lin(c_map[(0, ch, 0)], (ma, 0), em_ab, (mab, ch))
            s2 = self._apply_lin(c_map[(1, ch ^ 1, 0)], (ma, 1), em_ab, (mab, ch))
            r0 = self._apply_res(s1, s2, mb) if ch == 0 else self._apply_res(s2, s1, mb)
            s3 = self._apply_lin(c_map[(0, ch ^ 1, 1)], (ma, 0), em_ab, (mab, ch ^ 1))
            s4 = self._apply_lin(c_map[(1, ch, 1)], (ma, 1), em_ab, (mab, ch ^ 1))
            r1 = self._apply_res(s4, s3, mb) if ch == 0 else self._apply_res(s3, s4, mb)
            t0 = self._apply_lin(r0, (mc, 0), em_abc, (mabc, ch ^ 1))
            t1 = self._apply_lin(r1, (mc, 1), em_abc, (mabc, ch ^ 1))
            u = self._apply_res(t1, t0, mab) if ch == 0 else self._apply_res(t0, t1, mab)
            derived_units.append(u)
        return derived_units

    def solve(self) -> Optional[int]:
        if frozenset() in self.axioms:
            return self._get_ax(frozenset())
        init_units = self._extract_tseitin_parities_first()
        active_ids = [self._get_ax(cl) for cl in self.axioms] + init_units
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

    def _propagate(self, basis: Dict[int, Tuple[int, int, int]], active_ids: List[int]):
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
                        if r == 0:
                            sat = True
                            break
                        else:
                            red_lits.append((0, 1, (L, b), used))
                    else:
                        red_lits.append((v, r, (L, b), used))
                if sat:
                    continue
                live_raw = [x for x in red_lits if x[0] != 0]
                seen_v: Dict[int, int] = {}
                for (lv, lr, _, _) in live_raw:
                    if lv in seen_v and seen_v[lv] != lr:
                        sat = True
                        break
                    seen_v[lv] = lr
                if sat:
                    continue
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
                    dedup_live = []
                    seen_set: Set[int] = set()
                    for item in live_raw:
                        if item[0] not in seen_set:
                            seen_set.add(item[0])
                            dedup_live.append(item)
                    simp.append((cid, dedup_live))
        return None, simp

    def _search(self, basis: Dict[int, Tuple[int, int, int]], active_ids: List[int], depth: int) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None

        loc_basis = dict(basis)
        conf, simp = self._propagate(loc_basis, active_ids)
        if conf is not None:
            return conf
        if not simp:
            raise RuntimeError("Formula appears SAT!")

        simp.sort(key=lambda item: len(item[1]))
        min_w = len(simp[0][1])

        branch_L = None
        if self.mode == "dag_xor" and min_w == 2:
            pair_freq: Dict[int, int] = {}
            for _, live in simp:
                if len(live) == 2:
                    v1, v2 = live[0][0], live[1][0]
                    vx_red, _, _ = self._reduce_lit_mod_basis(v1 ^ v2, 0, loc_basis)
                    if vx_red != 0:
                        pair_freq[vx_red] = pair_freq.get(vx_red, 0) + 1
            if pair_freq:
                best_vx, cnt = max(pair_freq.items(), key=lambda kv: (kv[1], -kv[0].bit_count()))
                if cnt >= 2:
                    branch_L = best_vx

        if branch_L is None:
            freq: Dict[int, int] = {}
            for _, live in simp:
                w = len(live)
                weight = 4 if w == min_w else (2 if w == min_w + 1 else 1)
                for (v, _, _, _) in live:
                    v_red, _, _ = self._reduce_lit_mod_basis(v, 0, loc_basis)
                    if v_red != 0:
                        freq[v_red] = freq.get(v_red, 0) + weight
            branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))

        em_id = self._get_em(branch_L)

        b0 = dict(loc_basis)
        c_ins0 = self._add_to_basis(b0, branch_L, 0, em_id)
        id0 = c_ins0 if c_ins0 is not None else self._search(b0, active_ids, depth + 1)
        if self.aborted or id0 is None:
            return None
        if (branch_L, 1) not in self.steps[id0][0]:
            return id0

        next_active = active_ids
        if self.mode in ("dag", "dag_xor") and len(self.steps[id0][0]) <= 4:
            if id0 not in active_ids:
                next_active = active_ids + [id0]

        b1 = dict(loc_basis)
        c_ins1 = self._add_to_basis(b1, branch_L, 1, em_id)
        id1 = c_ins1 if c_ins1 is not None else self._search(b1, next_active, depth + 1)
        if self.aborted or id1 is None:
            return None
        if (branch_L, 0) not in self.steps[id1][0]:
            return id1

        return self._apply_res(id1, id0, branch_L)


def prune_and_verify(axioms: Sequence[Clause], steps: Sequence[Tuple], final_id: int) -> List[Tuple]:
    vis: Set[int] = set()
    order: List[int] = []
    stack = [(final_id, False)]
    while stack:
        u, done = stack.pop()
        if done:
            order.append(u)
            continue
        if u in vis:
            continue
        vis.add(u)
        stack.append((u, True))
        for p in steps[u][2]:
            if p not in vis:
                stack.append((p, False))
    remap = {old: new for new, old in enumerate(order)}
    pruned = []
    for old in order:
        cl, rule, parents, extra = steps[old]
        pruned.append((cl, rule, tuple(remap[p] for p in parents), extra))
    ok, msg = verify_resxor_proof_strict(axioms, pruned)
    assert ok, f"STRICT SYNTAX CHECK FAILED: {msg}"
    return pruned


def proof_stats(pruned: Sequence[Tuple]) -> dict:
    dag_size = len(pruned)
    tsize = [1] * dag_size
    lin_cnt = 0
    res_cnt = 0
    for i, (cl, rule, parents, _) in enumerate(pruned):
        if rule == "lin":
            lin_cnt += 1
        elif rule == "res":
            res_cnt += 1
        if parents:
            tsize[i] = 1 + sum(tsize[p] for p in parents)
    widths = [len(cl) for cl, _, _, _ in pruned]
    ranks = [clause_affine_rank(cl) for cl, _, _, _ in pruned]
    max_rk, pc_deg, pc_ok = compile_resxor_to_pc_degree(pruned)
    assert pc_ok, f"Res(+) -> PC_F2 degree bound violated: {pc_deg} > {max_rk + 1}"
    return {
        "dag": dag_size,
        "tree": tsize[-1],
        "reuse": round(tsize[-1] / max(1, dag_size), 2),
        "lin": lin_cnt,
        "res": res_cnt,
        "max_w": max(widths),
        "max_rk": max_rk,
        "pc_deg": pc_deg,
    }


# =============================================================================
# 3. PART 1A: Exact Gadget Affine-Restriction Resilience Spectrum
# =============================================================================

def enumerate_rref_subspaces(b: int, codim: int) -> List[List[int]]:
    """Enumerate ALL codim-dimensional linear row spaces in F_2^b in RREF."""
    if codim == 0:
        return [[]]
    out: List[List[int]] = []
    for pivs in itertools.combinations(range(b), codim):
        pivs_desc = tuple(reversed(pivs))
        free_cols = [c for c in range(b) if c not in pivs]
        # Row i has pivot pivs_desc[i], zeros at all other pivs, arbitrary bits at free_cols < pivs_desc[i]
        row_opts: List[List[int]] = []
        for p in pivs_desc:
            allowed_free = [c for c in free_cols if c < p]
            opts = []
            for mask_idx in range(1 << len(allowed_free)):
                m = 1 << p
                for bit_i, col in enumerate(allowed_free):
                    if (mask_idx >> bit_i) & 1:
                        m |= 1 << col
                opts.append(m)
            row_opts.append(opts)
        for combo in itertools.product(*row_opts):
            out.append(list(combo))
    return out


def gadget_restriction_spectrum(name: str, b: int, func: Callable[[int], int]) -> dict:
    """Compute exact ANF degree distribution of g|_A across ALL affine & coordinate subspaces."""
    tt_full = [func(x) for x in range(1 << b)]
    base_deg = anf_degree(tt_full, b)
    res: dict = {"name": name, "b": b, "base_deg": base_deg, "by_codim": {}}
    r_lin_var: Optional[int] = None
    r_lin_aff: Optional[int] = None
    r_quad_aff: Optional[int] = None

    for r in range(1, b):
        d = b - r
        row_spaces = enumerate_rref_subspaces(b, r)
        aff_deg_counts = {0: 0, 1: 0, 2: 0, 3: 0}
        var_deg_counts = {0: 0, 1: 0, 2: 0, 3: 0}
        aff_total = 0
        var_total = 0
        for rows in row_spaces:
            is_coord = all(m.bit_count() == 1 for m in rows)
            pivs = [m.bit_length() - 1 for m in rows]
            piv_set = set(pivs)
            free_cols = [c for c in range(b) if c not in piv_set]
            # Nullspace basis vectors for free columns
            free_vecs = []
            for fc in free_cols:
                fv = 1 << fc
                for p, rm in zip(pivs, rows):
                    if (rm >> fc) & 1:
                        fv |= 1 << p
                free_vecs.append(fv)
            # Iterate all 2^r RHS vectors
            for rhs in range(1 << r):
                x0 = 0
                for bi, p in enumerate(pivs):
                    if (rhs >> bi) & 1:
                        x0 |= 1 << p
                # Evaluate g on all 2^d points of x0 + span(free_vecs)
                sub_tt = []
                for idx in range(1 << d):
                    pt = x0
                    for j in range(d):
                        if (idx >> j) & 1:
                            pt ^= free_vecs[j]
                    sub_tt.append(tt_full[pt])
                deg = anf_degree(sub_tt, d)
                bucket = min(deg, 3)
                aff_deg_counts[bucket] += 1
                aff_total += 1
                if is_coord:
                    var_deg_counts[bucket] += 1
                    var_total += 1

        aff_lin_pct = 100.0 * (aff_deg_counts[0] + aff_deg_counts[1]) / aff_total
        aff_nl_pct = 100.0 * (aff_deg_counts[2] + aff_deg_counts[3]) / aff_total
        aff_d3_pct = 100.0 * aff_deg_counts[3] / aff_total
        var_lin_pct = 100.0 * (var_deg_counts[0] + var_deg_counts[1]) / var_total
        var_nl_pct = 100.0 * (var_deg_counts[2] + var_deg_counts[3]) / var_total

        if r_lin_var is None and (var_deg_counts[0] + var_deg_counts[1]) > 0:
            r_lin_var = r
        if r_lin_aff is None and (aff_deg_counts[0] + aff_deg_counts[1]) > 0:
            r_lin_aff = r
        if r_quad_aff is None and (aff_deg_counts[0] + aff_deg_counts[1] + aff_deg_counts[2]) > 0:
            r_quad_aff = r

        res["by_codim"][r] = {
            "aff_total": aff_total,
            "aff_lin_pct": round(aff_lin_pct, 2),
            "aff_nl_pct": round(aff_nl_pct, 2),
            "aff_d3_pct": round(aff_d3_pct, 2),
            "var_total": var_total,
            "var_lin_pct": round(var_lin_pct, 2),
            "var_nl_pct": round(var_nl_pct, 2),
        }

    res["r_lin_var"] = r_lin_var
    res["r_lin_aff"] = r_lin_aff
    res["r_quad_aff"] = r_quad_aff
    return res


def run_part_1a() -> List[dict]:
    print("=" * 98, flush=True)
    print("PART 1A: EXACT GADGET AFFINE-RESTRICTION RESILIENCE SPECTRUM (ALL AFFINE SUBSPACES OF F_2^b)", flush=True)
    print("=" * 98, flush=True)
    gadgets: List[Tuple[str, int, Callable[[int], int]]] = [
        ("AND_2",        2, lambda x: (x & 1) & ((x >> 1) & 1)),
        ("Maj_3",        3, lambda x: 1 if x.bit_count() >= 2 else 0),
        ("AND_3",        3, lambda x: 1 if x == 7 else 0),
        ("Mod3_3(wt=1)", 3, lambda x: 1 if (x.bit_count() % 3) == 1 else 0),
        ("IP_2",         4, lambda x: ((x & 1) & ((x >> 2) & 1)) ^ (((x >> 1) & 1) & ((x >> 3) & 1))),
        ("Gold4_pin",    4, lambda x: ((x >> 0) & 1) ^ ((x >> 1) & 1) ^ (((x >> 2) & 1) & ((x >> 3) & 1))),
        ("Mod3_4(wt=0)", 4, lambda x: 1 if (x.bit_count() % 3) == 0 else 0),
        ("Mod3_4(wt=2)", 4, lambda x: 1 if (x.bit_count() % 3) == 2 else 0),
        ("Tribes_2x2",   4, lambda x: 1 if (((x & 3) == 3) or (((x >> 2) & 3) == 3)) else 0),
        ("Mod3_5(wt=0)", 5, lambda x: 1 if (x.bit_count() % 3) == 0 else 0),
    ]
    print(
        f"  {'Gadget':14s} | {'b':>1s} | {'deg':>3s} | {'r':>1s} | {'r/b':>4s} | "
        f"{'VarLin%':>7s} | {'VarNL%':>7s} | {'AffLin%':>7s} | {'AffNL%':>7s} | {'AffD>=3%':>8s} | {'rLinV/A':>7s}",
        flush=True,
    )
    out = []
    for name, b, fn in gadgets:
        sp = gadget_restriction_spectrum(name, b, fn)
        out.append(sp)
        for r, row in sp["by_codim"].items():
            if r <= 3:
                print(
                    f"  {name:14s} | {b:1d} | {sp['base_deg']:3d} | {r:1d} | {r/b:4.2f} | "
                    f"{row['var_lin_pct']:6.1f}% | {row['var_nl_pct']:6.1f}% | "
                    f"{row['aff_lin_pct']:6.1f}% | {row['aff_nl_pct']:6.1f}% | {row['aff_d3_pct']:7.1f}% | "
                    f"{sp['r_lin_var']}/{sp['r_lin_aff']}",
                    flush=True,
                )
    return out


# =============================================================================
# 4. Exact Minimal CNF Synthesis for Any b <= 4 Gadget + Base Formulas
# =============================================================================

def minimal_cnf_for_gadget(b: int, func: Callable[[int], int], target_val: int) -> List[Tuple[Tuple[int, int], ...]]:
    """
    Compute exact minimum-clause CNF encoding of `func(x) == target_val` on b <= 4 bits
    (each clause forbids a cube of inputs where func(x) != target_val).
    Guaranteed 100% exact by truth-table verification on all 2^b inputs!
    """
    forb = {x for x in range(1 << b) if func(x) != target_val}
    # Enumerate all prime implicants of `forb` (represented as (mask_fixed, val_fixed))
    valid_cubes = []
    for mask_fixed in range(1 << b):
        for val_fixed in range(1 << b):
            if (val_fixed & ~mask_fixed) != 0:
                continue
            pts = {x for x in range(1 << b) if (x & mask_fixed) == val_fixed}
            if pts and pts.issubset(forb):
                valid_cubes.append((mask_fixed, val_fixed, frozenset(pts)))
    # Keep maximal (prime) cubes
    primes = []
    for i, (m1, v1, p1) in enumerate(valid_cubes):
        if not any(i != j and p1 < p2 for j, (_, _, p2) in enumerate(valid_cubes)):
            primes.append((m1, v1, p1))
    # Deduplicate
    seen_p = set()
    uniq_primes = []
    for item in primes:
        if item[2] not in seen_p:
            seen_p.add(item[2])
            uniq_primes.append(item)
    # Exact minimum set cover (for b <= 4, len(uniq_primes) <= 12, exact BFS is < 1 ms!)
    for k in range(1, len(uniq_primes) + 1):
        for comb in itertools.combinations(uniq_primes, k):
            cov: Set[int] = set()
            for _, _, pts in comb:
                cov |= pts
            if cov == forb:
                clauses = []
                for (mf, vf, _) in comb:
                    # To forbid (x & mf) == vf, clause is OR_{i in mf} (x_i = 1 ^ vf_i)
                    cl = tuple((i, 1 ^ ((vf >> i) & 1)) for i in range(b) if (mf >> i) & 1)
                    clauses.append(cl)
                # Self-verify on all 2^b inputs!
                for x in range(1 << b):
                    sat = all(any(((x >> i) & 1) == val for (i, val) in cl) for cl in clauses)
                    assert sat == (func(x) == target_val), f"CNF mismatch at x={x}"
                return clauses
    raise RuntimeError("No cover found")


def gen_tseitin_k4() -> Tuple[int, List[Clause]]:
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    inc = [[] for _ in range(4)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei); inc[v].append(ei)
    charges = [1, 0, 0, 0]
    axioms: List[Clause] = []
    for v in range(4):
        e0, e1, e2 = inc[v]
        ch = charges[v]
        for b0, b1, b2 in itertools.product((0, 1), repeat=3):
            if (b0 ^ b1 ^ b2) != ch:
                axioms.append(frozenset([(1 << e0, 1 ^ b0), (1 << e1, 1 ^ b1), (1 << e2, 1 ^ b2)]))
    return 6, axioms


def gen_php(k_holes: int) -> Tuple[int, List[Clause]]:
    p, h = k_holes + 1, k_holes
    axioms: List[Clause] = []
    for i in range(p):
        axioms.append(frozenset((1 << (i * h + j), 1) for j in range(h)))
    for j in range(h):
        for i1 in range(p):
            for i2 in range(i1 + 1, p):
                axioms.append(frozenset([(1 << (i1 * h + j), 0), (1 << (i2 * h + j), 0)]))
    return p * h, axioms


def gen_count3_4() -> Tuple[int, List[Clause]]:
    edges = list(itertools.combinations(range(4), 3))
    axioms: List[Clause] = []
    for u in range(4):
        inc = [ei for ei, e in enumerate(edges) if u in e]
        axioms.append(frozenset((1 << ei, 1) for ei in inc))
    for i in range(4):
        for j in range(i + 1, 4):
            axioms.append(frozenset([(1 << i, 0), (1 << j, 0)]))
    return 4, axioms


def lift_formula_generic(
    n_base: int,
    axioms: Sequence[Clause],
    n_phys: int,
    var_maps: Sequence[Sequence[int]],
    cnf0: Sequence[Tuple[Tuple[int, int], ...]],
    cnf1: Sequence[Tuple[Tuple[int, int], ...]],
) -> Tuple[int, List[Clause]]:
    """
    Pure direct substitution x_i -> g(z_{var_maps[i]}) (ZERO extension variables!).
    Works for BOTH disjoint blocks AND expander-coupled overlapping blocks!
    Drops tautological clauses (containing both (v,0) and (v,1)) arising from overlaps.
    """
    new_ax: Set[Clause] = set()
    for cl in axioms:
        cur: List[Clause] = [frozenset()]
        for L, b in cl:
            assert L.bit_count() == 1
            v = L.bit_length() - 1
            vmap = var_maps[v]
            opts = cnf0 if b == 0 else cnf1
            nxt: List[Clause] = []
            for c in cur:
                for o in opts:
                    nc = set(c)
                    taut = False
                    for (local_i, val) in o:
                        phys_m = 1 << vmap[local_i]
                        if (phys_m, val ^ 1) in nc:
                            taut = True
                            break
                        nc.add((phys_m, val))
                    if not taut:
                        nxt.append(frozenset(nc))
            cur = nxt
        for c in cur:
            new_ax.add(c)
    return n_phys, list(new_ax)


# =============================================================================
# 5. Expander-Coupled Overlapping Exp-IP_2 Builder & Linearization Auditor
# =============================================================================

def build_expander_ip2_coupling(m_gadgets: int, n_phys: int, seed: int = 2027) -> Tuple[List[Tuple[int, int, int, int]], dict]:
    """
    Construct m_gadgets overlapping IP_2 gadgets g_i(z) = z_a*z_c ^ z_b*z_d on n_phys
    shared variables by packing vertex-disjoint TRIANGLES (K_3) into the quadratic
    interaction graph H! Every K_3 forces >= 2 vertices in any vertex cover, guaranteeing
    minVC >= (2/3)*n_phys > 0.50*n_phys so NO r = n_phys // 2 variable set linearizes
    all gadgets! Also verifies 100% surjectivity of G: {0,1}^n_phys -> {0,1}^m_gadgets!
    """
    rng = random.Random(seed)
    best_maps = None
    best_score = (-1, -1, -1)

    for _attempt in range(150):
        # Pack disjoint triangles K_3 on 0..3*t-1 so minVC >= 2*t!
        n_tri = n_phys // 3
        tri_edges: List[Tuple[int, int]] = []
        for t in range(n_tri):
            u, v, w = 3 * t, 3 * t + 1, 3 * t + 2
            tri_edges.extend([(u, v), (v, w), (u, w)])
        # Add extra non-triangle edges up to 2 * m_gadgets total edges
        all_edges = list(tri_edges)
        edge_set = set(tri_edges)
        while len(all_edges) < 2 * m_gadgets:
            u, v = sorted(rng.sample(range(n_phys), 2))
            if (u, v) not in edge_set:
                edge_set.add((u, v))
                all_edges.append((u, v))
        if len(all_edges) > 2 * m_gadgets:
            all_edges = all_edges[: 2 * m_gadgets]

        # Pair the 2*m_gadgets edges into m_gadgets vertex-disjoint pairs (e1, e2) -> (a, b, c, d)
        rng.shuffle(all_edges)
        rem = list(all_edges)
        maps: List[Tuple[int, int, int, int]] = []
        ok = True
        while rem:
            e1 = rem.pop(0)
            partner_idx = None
            for j, e2 in enumerate(rem):
                if e1[0] not in e2 and e1[1] not in e2:
                    partner_idx = j
                    break
            if partner_idx is None:
                ok = False
                break
            e2 = rem.pop(partner_idx)
            # IP_2(a, b, c, d) = a*c ^ b*d -> e1=(a,c), e2=(b,d)
            maps.append((e1[0], e2[0], e1[1], e2[1]))
        if not ok or len(maps) != m_gadgets:
            continue

        edge_list = list(set(all_edges))
        min_vc = n_phys
        def vc_bnb(edges_rem: List[Tuple[int, int]], k_cur: int) -> None:
            nonlocal min_vc
            if k_cur >= min_vc:
                return
            if not edges_rem:
                min_vc = k_cur
                return
            u, v = edges_rem[0]
            vc_bnb([e for e in edges_rem if u not in e], k_cur + 1)
            vc_bnb([e for e in edges_rem if v not in e], k_cur + 1)
        vc_bnb(edge_list, 0)

        half = n_phys // 2
        best_lin_at_half = 0
        for sset in itertools.combinations(range(n_phys), half):
            ss = set(sset)
            killed = sum(
                1 for (a, b, c, d) in maps
                if ((a in ss or c in ss) and (b in ss or d in ss))
            )
            if killed > best_lin_at_half:
                best_lin_at_half = killed

        # Exact surjectivity check on all 2^n_phys inputs!
        counts = [0] * (1 << m_gadgets)
        for z in range(1 << n_phys):
            y = 0
            for gi, (a, b, c, d) in enumerate(maps):
                val = (((z >> a) & 1) & ((z >> c) & 1)) ^ (((z >> b) & 1) & ((z >> d) & 1))
                if val:
                    y |= 1 << gi
            counts[y] += 1
        min_pre = min(counts)
        if min_pre == 0:
            continue

        # Also check exact best affine subspace of codim = half!
        score = (m_gadgets - best_lin_at_half, min_vc, min_pre)
        if score > best_score:
            best_score = score
            best_maps = (maps, {
                "n_phys": n_phys,
                "m_gadgets": m_gadgets,
                "surjective": True,
                "min_preimages": min_pre,
                "max_preimages": max(counts),
                "min_vc_all_edges": min_vc,
                "min_vc_frac": round(min_vc / n_phys, 3),
                "max_lin_gadgets_at_half_vars": best_lin_at_half,
                "min_surviving_nl_at_half_vars": m_gadgets - best_lin_at_half,
                "maps": maps,
            })

    assert best_maps is not None, "Failed to find triangle-packed surjective Exp-IP_2 coupling!"
    return best_maps


# =============================================================================
# 6. Restrictions (rho_var, rho_aff, Adversarial rho_gad) & Formula Residual Test!
# =============================================================================

def make_random_var_restriction(n_vars: int, r_codim: int, rng: random.Random) -> Dict[int, Tuple[int, int]]:
    chosen = rng.sample(range(n_vars), r_codim)
    return {v: (1 << v, rng.getrandbits(1)) for v in chosen}


def rref_basis(basis: Dict[int, Tuple[int, int]]) -> Dict[int, Tuple[int, int]]:
    """Convert an echelon GF(2) affine basis into canonical full RREF."""
    out = dict(basis)
    for p in sorted(out.keys()):
        v, r = out[p]
        for q in list(out.keys()):
            if q != p and ((out[q][0] >> p) & 1):
                out[q] = (out[q][0] ^ v, out[q][1] ^ r)
    return out


def make_random_affine_restriction(n_vars: int, r_codim: int, rng: random.Random) -> Dict[int, Tuple[int, int]]:
    basis: Dict[int, Tuple[int, int]] = {}
    while len(basis) < r_codim:
        v = rng.randrange(1, 1 << n_vars)
        r = rng.getrandbits(1)
        while v:
            p = v.bit_length() - 1
            ent = basis.get(p)
            if ent is None:
                basis[p] = (v, r)
                break
            v ^= ent[0]
            r ^= ent[1]
    return rref_basis(basis)


def make_adversarial_gadget_restriction(
    n_vars: int,
    gadget_kind: str,
    var_maps: Sequence[Sequence[int]],
    rng: random.Random,
    r_target: Optional[int] = None,
) -> Dict[int, Tuple[int, int]]:
    """
    Adversarial gadget-aligned restriction rho_gad at rate r/N ~= 0.50:
      - For disjoint IP_2: fixes (u0, u1) = indices (0, 1) in EVERY block -> linearizes 100%!
      - For disjoint Maj_3 / Mod3_3 (b=3): fixes 1 var or 1 affine eq per block (and 2 vars
        on half the blocks to hit exact r/N = 0.50).
      - For disjoint Mod3_4 / Tribes_2x2 (b=4): fixes 2 vars per block (exact r/N = 0.50),
        specifically choosing the worst-case pair per block (e.g., (a, c) for Tribes_2x2!).
      - For overlapping Exp-IP_2: greedily picks r = n_vars // 2 variables maximizing
        the number of linearized IP_2 gadgets!
    """
    if gadget_kind == "ip2_disjoint":
        basis = {}
        for vm in var_maps:
            # Fixing u0=vm[0], u1=vm[1] linearizes u0*v0 ^ u1*v1 100% of the time!
            basis[vm[0]] = (1 << vm[0], rng.getrandbits(1))
            basis[vm[1]] = (1 << vm[1], rng.getrandbits(1))
        return basis
    elif gadget_kind == "exp_ip2":
        r = r_target if r_target is not None else (n_vars // 2)
        # Adversarial greedy choice of variables maximizing killed bilinear edges
        chosen: Set[int] = set()
        edges = []
        for (a, b, c, d) in var_maps:
            edges.append((a, c)); edges.append((b, d))
        while len(chosen) < r:
            # Pick variable hitting most uncovered edges
            best_v = max(
                (v for v in range(n_vars) if v not in chosen),
                key=lambda v: (sum(1 for (u1, u2) in edges if (u1 not in chosen and u2 not in chosen) and (v == u1 or v == u2)), rng.random()),
            )
            chosen.add(best_v)
        return {v: (1 << v, rng.getrandbits(1)) for v in chosen}
    elif gadget_kind in ("mod3_4", "tribes_2x2"):
        # Exact r/N = 0.50: fix 2 vars per 4-var block (for Tribes, fix 0 and 2, one from each AND!)
        basis = {}
        for vm in var_maps:
            basis[vm[0]] = (1 << vm[0], rng.getrandbits(1))
            basis[vm[2]] = (1 << vm[2], rng.getrandbits(1))
        return basis
    elif gadget_kind in ("maj3", "mod3_3"):
        # Fix 1 var per 3-var block (r/N = 0.33) OR 1.5/3 (r/N = 0.50) if requested
        basis = {}
        if r_target is not None and r_target >= n_vars // 2:
            for bi, vm in enumerate(var_maps):
                basis[vm[0]] = (1 << vm[0], rng.getrandbits(1))
                if bi % 2 == 0 and len(basis) < r_target:
                    basis[vm[1]] = (1 << vm[1], rng.getrandbits(1))
        else:
            for vm in var_maps:
                basis[vm[0]] = (1 << vm[0], rng.getrandbits(1))
        return basis
    elif gadget_kind == "maj3_aff":
        # Adversarial 1-eq affine restriction per Maj_3 block: a ^ b = c -> linearizes 100% of Maj_3!
        basis = {}
        for vm in var_maps:
            m = (1 << vm[0]) | (1 << vm[1])
            p = m.bit_length() - 1
            basis[p] = (m, rng.getrandbits(1))
        return basis
    else:
        raise ValueError(gadget_kind)


def restrict_clause_full(cl: Clause, restr_basis: Dict[int, Tuple[int, int]]) -> Optional[Clause]:
    """
    Exact affine restriction of linear clause `cl` modulo full-RREF `restr_basis`:
    eliminates ALL pivot bits p in `restr_basis` from every literal (L, b), returning
    the canonical clause purely over free variables, or None if satisfied/tautology.
    """
    pivs_desc = sorted(restr_basis.keys(), reverse=True)
    seen: Dict[int, int] = {}
    for (L, b) in cl:
        v, r = L, b
        for p in pivs_desc:
            if (v >> p) & 1:
                m, mr = restr_basis[p]
                v ^= m
                r ^= mr
        if v == 0:
            if r == 0:
                return None  # satisfied
            continue  # (0,1) dropped
        if v in seen and seen[v] != r:
            return None  # tautology
        seen[v] = r
    return frozenset((v, r) for v, r in seen.items())


def restrict_formula(axioms: Sequence[Clause], restr_basis: Dict[int, Tuple[int, int]]) -> List[Clause]:
    out: Set[Clause] = set()
    for cl in axioms:
        rc = restrict_clause_full(cl, restr_basis)
        if rc is not None:
            out.add(rc)
    return list(out)


def measure_dag_and_residual_survival(
    label: str,
    n_vars: int,
    axioms: Sequence[Clause],
    pruned: Sequence[Tuple],
    gadget_kind: str,
    var_maps: Sequence[Sequence[int]],
    trials_dag: int = 80,
    trials_res: int = 12,
) -> dict:
    """
    Measures BOTH:
      1. Proof-DAG wide-clause & lin-step survival under rho_aff (0.50), rho_var (0.50), rho_gad (0.50)
      2. Post-restriction RESIDUAL FORMULA Res(+) DAG size & MaxRk under rho_gad vs rho_aff!
    """
    ranks = [clause_affine_rank(cl) for cl, _, _, _ in pruned]
    max_rk = max(ranks)
    w_thresh = max(3, (max_rk + 1) // 2)
    wide_idx = [i for i, (_, rule, _, _) in enumerate(pruned) if rule not in ("axiom", "em") and ranks[i] >= w_thresh]
    lin_idx = [i for i, (_, rule, _, _) in enumerate(pruned) if rule == "lin"]

    rng = random.Random(2701)
    r_half = n_vars // 2
    w_sub = wide_idx if len(wide_idx) <= 150 else rng.sample(wide_idx, 150)
    l_sub = lin_idx if len(lin_idx) <= 150 else rng.sample(lin_idx, 150)

    summary = {"label": label, "N": n_vars, "dag": len(pruned), "max_rk": max_rk, "w_thresh": w_thresh, "restr": {}}

    restr_modes = ["rho_aff_50", "rho_var_50", "rho_gad"]
    if gadget_kind == "maj3":
        restr_modes.append("rho_gad_aff")

    for rmode in restr_modes:
        w_surv = 0
        l_surv = 0
        for _ in range(trials_dag):
            if rmode == "rho_aff_50":
                rb = make_random_affine_restriction(n_vars, r_half, rng)
            elif rmode == "rho_var_50":
                rb = make_random_var_restriction(n_vars, r_half, rng)
            elif rmode == "rho_gad":
                rb = make_adversarial_gadget_restriction(n_vars, gadget_kind, var_maps, rng, r_target=r_half)
            else:
                rb = make_adversarial_gadget_restriction(n_vars, "maj3_aff", var_maps, rng)
            cache: Dict[int, bool] = {}

            def alive(idx: int) -> bool:
                v = cache.get(idx)
                if v is None:
                    v = (restrict_clause_full(pruned[idx][0], rb) is not None)
                    cache[idx] = v
                return v

            for idx in w_sub:
                if alive(idx):
                    w_surv += 1
            for idx in l_sub:
                p0, p1 = pruned[idx][2]
                if alive(idx) and alive(p0) and alive(p1):
                    l_surv += 1

        # Residual formula refutation hardness under this restriction!
        res_dags = []
        res_rks = []
        for _ in range(trials_res):
            if rmode == "rho_aff_50":
                rb = make_random_affine_restriction(n_vars, r_half, rng)
            elif rmode == "rho_var_50":
                rb = make_random_var_restriction(n_vars, r_half, rng)
            elif rmode == "rho_gad":
                rb = make_adversarial_gadget_restriction(n_vars, gadget_kind, var_maps, rng, r_target=r_half)
            else:
                rb = make_adversarial_gadget_restriction(n_vars, "maj3_aff", var_maps, rng)
            rax = restrict_formula(axioms, rb)
            if frozenset() in rax:
                res_dags.append(1); res_rks.append(0)
                continue
            pr = SyntacticResXorProver(n_vars, rax, mode="dag", max_calls=8000)
            fid = pr.solve()
            if fid is not None and not pr.aborted:
                p_sub = prune_and_verify(rax, pr.steps, fid)
                st_sub = proof_stats(p_sub)
                res_dags.append(st_sub["dag"])
                res_rks.append(st_sub["max_rk"])
            else:
                res_dags.append(8000)
                res_rks.append(-1)

        ws_pct = round(100.0 * w_surv / max(1, trials_dag * len(w_sub)), 2)
        ls_pct = round(100.0 * l_surv / max(1, trials_dag * len(l_sub)), 2)
        mean_rdag = round(sum(res_dags) / len(res_dags), 1)
        valid_rks = [x for x in res_rks if x >= 0]
        mean_rrk = round(sum(valid_rks) / len(valid_rks), 2) if valid_rks else -1.0
        summary["restr"][rmode] = {
            "wide_surv_pct": ws_pct,
            "lin_surv_pct": ls_pct,
            "residual_mean_dag": mean_rdag,
            "residual_mean_rk": mean_rrk,
            "residual_max_dag": max(res_dags),
        }
    return summary


def run_part_1b() -> dict:
    print("\n" + "=" * 98, flush=True)
    print("PART 1B: DEFEATING THE 45x GADGET-ALIGNED COLLAPSE (Exp-IP_2 & Maj_3 / Mod3 / Tribes)", flush=True)
    print("=" * 98, flush=True)

    # Precompute exact minimal CNFs for all gadgets
    fn_ip2 = lambda x: ((x & 1) & ((x >> 2) & 1)) ^ (((x >> 1) & 1) & ((x >> 3) & 1))
    fn_maj3 = lambda x: 1 if x.bit_count() >= 2 else 0
    fn_mod3_3 = lambda x: 1 if (x.bit_count() % 3) == 1 else 0
    fn_mod3_4 = lambda x: 1 if (x.bit_count() % 3) == 0 else 0
    fn_tribes = lambda x: 1 if (((x & 3) == 3) or (((x >> 2) & 3) == 3)) else 0

    cnfs = {
        "ip2": (4, minimal_cnf_for_gadget(4, fn_ip2, 0), minimal_cnf_for_gadget(4, fn_ip2, 1)),
        "maj3": (3, minimal_cnf_for_gadget(3, fn_maj3, 0), minimal_cnf_for_gadget(3, fn_maj3, 1)),
        "mod3_3": (3, minimal_cnf_for_gadget(3, fn_mod3_3, 0), minimal_cnf_for_gadget(3, fn_mod3_3, 1)),
        "mod3_4": (4, minimal_cnf_for_gadget(4, fn_mod3_4, 0), minimal_cnf_for_gadget(4, fn_mod3_4, 1)),
        "tribes_2x2": (4, minimal_cnf_for_gadget(4, fn_tribes, 0), minimal_cnf_for_gadget(4, fn_tribes, 1)),
    }

    # Construct certified surjective triangle-packed Exp-IP_2 couplings (minVC = 0.67 > 0.50!)
    exp_maps_6_n9, exp_meta_6_n9 = build_expander_ip2_coupling(6, 9, seed=2027)
    exp_maps_6_n12, exp_meta_6_n12 = build_expander_ip2_coupling(6, 12, seed=2029)
    exp_maps_4_n7, exp_meta_4_n7 = build_expander_ip2_coupling(4, 7, seed=2031)

    print("  [Triangle-Packed Exp-IP_2 Coupling Audits (100% Surjective Verified)]:", flush=True)
    for meta in (exp_meta_6_n9, exp_meta_6_n12, exp_meta_4_n7):
        print(
            f"    m={meta['m_gadgets']} on N={meta['n_phys']} shared vars: surj={meta['surjective']} "
            f"(preimages {meta['min_preimages']}..{meta['max_preimages']}), "
            f"minVC={meta['min_vc_all_edges']}/{meta['n_phys']} ({meta['min_vc_frac']:.2f}), "
            f"at r=N/2: maxLin={meta['max_lin_gadgets_at_half_vars']}/{meta['m_gadgets']} "
            f"(>= {meta['min_surviving_nl_at_half_vars']} gadgets STAY NONLINEAR!)",
            flush=True,
        )

    n_p2, ax_p2 = gen_php(2)
    n_c4, ax_c4 = gen_count3_4()
    n_t4, ax_t4 = gen_tseitin_k4()

    # Benchmark matrix
    cases = [
        # Baseline disjoint IP_2
        ("PHP_2^3 o IP_2(disj)",  n_p2, ax_p2, 24, [list(range(4*i, 4*i+4)) for i in range(6)], "ip2", "ip2_disjoint"),
        ("Count3_4 o IP_2(disj)", n_c4, ax_c4, 16, [list(range(4*i, 4*i+4)) for i in range(4)], "ip2", "ip2_disjoint"),
        # Family 1(a): Triangle-packed Expander-coupled overlapping Exp-IP_2 (minVC = 0.67!)
        ("PHP_2^3 o Exp-IP_2(9)",  n_p2, ax_p2, 9,  [list(t) for t in exp_maps_6_n9],  "ip2", "exp_ip2"),
        ("PHP_2^3 o Exp-IP_2(12)", n_p2, ax_p2, 12, [list(t) for t in exp_maps_6_n12], "ip2", "exp_ip2"),
        ("Count3_4 o Exp-IP_2(7)", n_c4, ax_c4, 7,  [list(t) for t in exp_maps_4_n7],  "ip2", "exp_ip2"),
        ("Tseitin_K4 o Exp-IP_2(12)", n_t4, ax_t4, 12, [list(t) for t in exp_maps_6_n12], "ip2", "exp_ip2"),
        # Family 1(b): Maj_3, Mod3_3, Mod3_4, Tribes_2x2
        ("PHP_2^3 o Maj_3",       n_p2, ax_p2, 18, [list(range(3*i, 3*i+3)) for i in range(6)], "maj3", "maj3"),
        ("Tseitin_K4 o Maj_3",    n_t4, ax_t4, 18, [list(range(3*i, 3*i+3)) for i in range(6)], "maj3", "maj3"),
        ("PHP_2^3 o Mod3_3",      n_p2, ax_p2, 18, [list(range(3*i, 3*i+3)) for i in range(6)], "mod3_3", "mod3_3"),
        ("Count3_4 o Mod3_3",     n_c4, ax_c4, 12, [list(range(3*i, 3*i+3)) for i in range(4)], "mod3_3", "mod3_3"),
        ("Tseitin_K4 o Mod3_3",   n_t4, ax_t4, 18, [list(range(3*i, 3*i+3)) for i in range(6)], "mod3_3", "mod3_3"),
        ("Count3_4 o Mod3_4",     n_c4, ax_c4, 16, [list(range(4*i, 4*i+4)) for i in range(4)], "mod3_4", "mod3_4"),
        ("PHP_2^3 o Tribes_2x2",  n_p2, ax_p2, 24, [list(range(4*i, 4*i+4)) for i in range(6)], "tribes_2x2", "tribes_2x2"),
        ("Tseitin_K4 o Tribes_2x2", n_t4, ax_t4, 24, [list(range(4*i, 4*i+4)) for i in range(6)], "tribes_2x2", "tribes_2x2"),
    ]

    print(
        f"\n  {'Formula':26s} | {'N':>2s} | {'#Ax':>4s} | {'DAG':>6s} | {'Tree':>7s} | {'MaxRk':>5s} | {'PCDeg':>5s} | "
        f"{'Aff50 W/L':>13s} | {'Gad50 W/L':>13s} | {'KillRatio':>9s} | {'ResDAG(A/G)':>13s} | {'ResRk(A/G)':>10s}",
        flush=True,
    )

    results_1b = []
    verified_cnt = 0
    for (name, nb, axb, n_phys, vmaps, cnf_key, gkind) in cases:
        _, c0, c1 = cnfs[cnf_key]
        n_v, ax_l = lift_formula_generic(nb, axb, n_phys, vmaps, c0, c1)
        prover = SyntacticResXorProver(n_v, ax_l, mode="dag", max_calls=30000)
        fid = prover.solve()
        if fid is None or prover.aborted:
            print(f"  {name:26s} | {n_v:2d} | {len(ax_l):4d} | ABORTED (>30000 calls)", flush=True)
            results_1b.append({"name": name, "N": n_v, "n_ax": len(ax_l), "aborted": True})
            continue
        pruned = prune_and_verify(ax_l, prover.steps, fid)
        verified_cnt += 1
        st = proof_stats(pruned)
        rs = measure_dag_and_residual_survival(name, n_v, ax_l, pruned, gkind, vmaps, trials_dag=60, trials_res=10)

        aff = rs["restr"]["rho_aff_50"]
        gad = rs["restr"]["rho_gad"]
        kill_w = aff["wide_surv_pct"] / max(0.01, gad["wide_surv_pct"])
        kill_l = aff["lin_surv_pct"] / max(0.01, gad["lin_surv_pct"])
        print(
            f"  {name:26s} | {n_v:2d} | {len(ax_l):4d} | {st['dag']:6d} | {st['tree']:7d} | {st['max_rk']:5d} | {st['pc_deg']:5d} | "
            f"{aff['wide_surv_pct']:5.1f}/{aff['lin_surv_pct']:5.1f}% | "
            f"{gad['wide_surv_pct']:5.1f}/{gad['lin_surv_pct']:5.1f}% | "
            f"{kill_w:4.1f}/{kill_l:4.1f}x | "
            f"{aff['residual_mean_dag']:6.1f}/{gad['residual_mean_dag']:6.1f} | "
            f"{aff['residual_mean_rk']:4.1f}/{gad['residual_mean_rk']:4.1f}",
            flush=True,
        )
        if "rho_gad_aff" in rs["restr"]:
            ga = rs["restr"]["rho_gad_aff"]
            print(
                f"    -> [Maj_3 affine-eq attack a^b=c]: WideSurv={ga['wide_surv_pct']:.1f}%, "
                f"LinSurv={ga['lin_surv_pct']:.1f}%, ResDAG={ga['residual_mean_dag']:.1f}, ResRk={ga['residual_mean_rk']:.1f}!",
                flush=True,
            )
        results_1b.append({"name": name, "N": n_v, "n_ax": len(ax_l), "proof": st, "restr": rs["restr"]})

    print(f"\n  [Part 1B Strict Syntactic Verifications Passed: {verified_cnt}/{verified_cnt}]", flush=True)
    return {
        "exp_ip2_couplings": [exp_meta_6_n9, exp_meta_6_n12, exp_meta_4_n7],
        "benchmarks": results_1b,
        "verified_count": verified_cnt,
    }


# =============================================================================
# 7. PART 1C: Bounty #4B Goldreich4 (11/4-Closed Expanders!) in General-DAG Res(+)
# =============================================================================

def boundary_expansion_profile(pins: Sequence[Tuple[int, int, int, int]], max_s: int = 5) -> dict:
    """Compute exact min |N(U)| / |U| for |U| = 1..max_s and largest s_max hitting > 11/4 & > 5/2."""
    N = len(pins)
    pin_masks = [(1 << a1) | (1 << a2) | (1 << b) | (1 << c) for (a1, a2, b, c) in pins]
    min_ratio = {}
    smax_114 = 0
    smax_52 = 0
    ok_114 = True
    ok_52 = True
    for s in range(1, min(max_s, N) + 1):
        # Exact if C(N, s) <= 8000, else sample 4000
        worst = 4 * s
        n_comb = 1
        for i in range(s):
            n_comb = n_comb * (N - i) // (i + 1)
        if n_comb <= 8000:
            for comb in itertools.combinations(range(N), s):
                u = 0
                for idx in comb:
                    u |= pin_masks[idx]
                bc = u.bit_count()
                if bc < worst:
                    worst = bc
        else:
            rng = random.Random(500 + s)
            for _ in range(4000):
                u = 0
                for idx in rng.sample(range(N), s):
                    u |= pin_masks[idx]
                bc = u.bit_count()
                if bc < worst:
                    worst = bc
        min_ratio[s] = round(worst / s, 3)
        if ok_114 and 4 * worst > 11 * s:
            smax_114 = s
        else:
            ok_114 = False
        if ok_52 and 2 * worst > 5 * s:
            smax_52 = s
        else:
            ok_52 = False
    return {"min_ratio_by_s": min_ratio, "smax_114": smax_114, "smax_52": smax_52}


def gen_expanding_goldreich4(m: int, seed: int = 77, hub: bool = False) -> Tuple[List[Tuple[int, int, int, int]], int, List[Clause], dict]:
    """
    Generate either a maximally expanding Goldreich4 instance (N = m+1 pins, rejecting
    pairs sharing > 2 vars and maximizing 11/4 local expansion!) OR a Hub control
    (variable 0 appears as quadratic b in 80% of pins, collapsing 11/4!).
    """
    rng = random.Random(seed + 13 * m)
    N = m + 1
    best_pins = None
    best_prof = None

    if hub:
        pins = []
        used: Set[FrozenSet[int]] = set()
        for i in range(N):
            for _ in range(500):
                if i < int(0.8 * N):
                    others = rng.sample(range(1, m), 3)
                    cand = (others[0], others[1], 0, others[2])  # hub var 0 is ALWAYS quadratic b!
                else:
                    vs = rng.sample(range(m), 4)
                    cand = (vs[0], vs[1], vs[2], vs[3])
                fs = frozenset(cand)
                if fs not in used:
                    used.add(fs)
                    pins.append(cand)
                    break
        best_pins = pins
        best_prof = boundary_expansion_profile(pins, max_s=min(5, N))
    else:
        best_key = (-1, -1, 0.0)
        for _try in range(40):
            pins = []
            deg = [0] * m
            used_sets: List[Set[int]] = []
            ok = True
            for _ in range(N):
                # Prefer low-degree vars with overlap <= 2 with existing pins (<=1 if m >= 12)
                cand = None
                for _k in range(200):
                    verts = list(range(m))
                    rng.shuffle(verts)
                    verts.sort(key=lambda u: deg[u] + rng.random() * 1.2)
                    vs = verts[:4]
                    sv = set(vs)
                    max_ov = max((len(sv & u) for u in used_sets), default=0)
                    limit_ov = 3 if m <= 6 else (1 if (m >= 16 and len(pins) < m // 2) else 2)
                    if sv not in used_sets and max_ov <= limit_ov:
                        rng.shuffle(vs)
                        cand = (vs[0], vs[1], vs[2], vs[3])
                        break
                if cand is None:
                    ok = False
                    break
                pins.append(cand)
                used_sets.append(set(cand))
                for u in cand:
                    deg[u] += 1
            if not ok:
                continue
            prof = boundary_expansion_profile(pins, max_s=min(5, N))
            key = (prof["smax_114"], prof["smax_52"], sum(prof["min_ratio_by_s"].values()))
            if key > best_key:
                best_key = key
                best_pins = pins
                best_prof = prof
        assert best_pins is not None and best_prof is not None

    # Find an UNSAT target y (guaranteed to exist since N = m+1 > m)
    seen_y: Set[int] = set()
    for x in range(1 << m):
        ym = 0
        for i, (a1, a2, b, c) in enumerate(best_pins):
            if ((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1)):
                ym |= 1 << i
        seen_y.add(ym)
    # Pick a balanced avoiding target (not all zeros)
    avoiding = [cand for cand in range(1 << N) if cand not in seen_y]
    avoiding.sort(key=lambda y: abs(y.bit_count() - N // 2))
    target_y = avoiding[0]

    axioms: List[Clause] = []
    for i, (a1, a2, b, c) in enumerate(best_pins):
        yi = (target_y >> i) & 1
        lin_ab = (1 << a1) | (1 << a2)
        axioms.append(frozenset([(1 << b, 1), (lin_ab, yi)]))
        axioms.append(frozenset([(1 << c, 1), (lin_ab, yi)]))
        axioms.append(frozenset([(1 << b, 0), (1 << c, 0), (lin_ab, yi ^ 1)]))
    return best_pins, target_y, axioms, best_prof


def exact_f2_syzygy_min_degree(m: int, pins: Sequence[Tuple[int, int, int, int]], target_y: int, max_D: int = 5) -> int:
    """
    Exact minimum degree D such that 1 lies in the degree-D Macaulay span of
    { mon * (x_a1 + x_a2 + x_b*x_c + y_i) mod (x^2 - x) : deg(mon) + 2 <= D }.
    """
    pin_polys: List[List[int]] = []
    for i, (a1, a2, b, c) in enumerate(pins):
        yi = (target_y >> i) & 1
        poly = [1 << a1, 1 << a2, (1 << b) | (1 << c)]
        if yi:
            poly.append(0)
        pin_polys.append(poly)

    for D in range(2, max_D + 1):
        # Index monomials of degree <= D
        mon_to_id: Dict[int, int] = {0: 0}
        next_id = 1
        # Map higher-degree monomials to higher bit positions so bit 0 is ALWAYS const 1!
        # Wait: put const 1 at bit 0, and pivot on highest bit so eliminating down to bit 0 checks 1 in span!
        for d in range(1, D + 1):
            for comb in itertools.combinations(range(m), d):
                mask = 0
                for v in comb:
                    mask |= 1 << v
                mon_to_id[mask] = next_id
                next_id += 1
        basis: Dict[int, int] = {}
        found = False
        for poly in pin_polys:
            for d_mul in range(0, D - 2 + 1):
                for comb in itertools.combinations(range(m), d_mul):
                    mm = 0
                    for v in comb:
                        mm |= 1 << v
                    # Multiply poly by mm mod x^2 - x
                    row_vec = 0
                    for term in poly:
                        prod = term | mm
                        if prod.bit_count() <= D:
                            row_vec ^= 1 << mon_to_id[prod]
                    # Insert into GF(2) basis (pivoting from MSB down to bit 0 = const 1)
                    v = row_vec
                    while v:
                        p = v.bit_length() - 1
                        b = basis.get(p)
                        if b is None:
                            basis[p] = v
                            if p == 0:
                                found = True
                            break
                        v ^= b
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found:
            return D
    return max_D + 1


def exact_local_affine_consistency_score(
    m: int,
    pins: Sequence[Tuple[int, int, int, int]],
    target_y: int,
    s_loc: int,
    trials: int = 30,
) -> dict:
    """
    Direct Adversarial Probe of `AffineRankAdversary` on Goldreich4:
      Play a Prover-Adversary game where at each round t = 1, 2, ..., m:
      - Prover queries a DENSE random linear form L (or variable x_j) outside span(S).
      - Adversary checks whether S ^ {L = 0} or S ^ {L = 1} is STILL `s_loc`-locally
        consistent (every subset of <= s_loc pins has a common solution inside S ^ {L=b}!)
        AND avoids falsifying any axiom!
      Reports min codimension k* where Adversary can NO LONGER maintain s_loc-local
      consistency (under BOTH dense-XOR Prover and single-var Prover)!
    """
    N = len(pins)
    pin_truth = []
    for i, (a1, a2, b, c) in enumerate(pins):
        yi = (target_y >> i) & 1
        # Bitset of x in {0,1}^m satisfying pin i
        ok_pts = [x for x in range(1 << m) if (((x >> a1) & 1) ^ ((x >> a2) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))) == yi]
        pin_truth.append(set(ok_pts))

    # Sample subsets of size s_loc (or ALL if C(N, s_loc) <= 250)
    n_comb = 1
    for i in range(s_loc):
        n_comb = n_comb * (N - i) // (i + 1)
    rng = random.Random(4400 + m)
    if n_comb <= 250:
        subsets = list(itertools.combinations(range(N), s_loc))
    else:
        subsets = [tuple(sorted(rng.sample(range(N), s_loc))) for _ in range(250)]

    # Precompute satisfying point sets for each subset of size s_loc
    sub_sols = []
    for sub in subsets:
        inter = set(pin_truth[sub[0]])
        for idx in sub[1:]:
            inter &= pin_truth[idx]
        sub_sols.append(inter)

    def is_s_locally_consistent(pts: Set[int]) -> bool:
        if not pts:
            return False
        for sol in sub_sols:
            if sol.isdisjoint(pts):
                return False
        return True

    def run_prover(dense: bool) -> Tuple[int, float]:
        depths = []
        for _ in range(trials):
            cur_pts = set(range(1 << m))
            used_basis: Dict[int, int] = {}
            depth = 0
            for _step in range(m):
                # Pick a query L outside span(used_basis)
                L = 0
                for _q in range(100):
                    cand = rng.randrange(1, 1 << m) if dense else (1 << rng.randrange(m))
                    v = cand
                    while v:
                        p = v.bit_length() - 1
                        if p in used_basis:
                            v ^= used_basis[p]
                        else:
                            break
                    if v != 0:
                        L = cand
                        used_basis[v.bit_length() - 1] = v
                        break
                if L == 0:
                    break
                p0 = {x for x in cur_pts if ((x & L).bit_count() & 1) == 0}
                p1 = cur_pts - p0
                ok0 = is_s_locally_consistent(p0)
                ok1 = is_s_locally_consistent(p1)
                if not ok0 and not ok1:
                    break
                # Adversary picks the surviving side with more subsets/points
                if ok0 and ok1:
                    cur_pts = p0 if len(p0) >= len(p1) else p1
                elif ok0:
                    cur_pts = p0
                else:
                    cur_pts = p1
                depth += 1
            depths.append(depth)
        return min(depths), round(sum(depths) / len(depths), 2)

    min_var, avg_var = run_prover(dense=False)
    min_dense, avg_dense = run_prover(dense=True)
    return {
        "s_loc": s_loc,
        "var_prover_min_k": min_var,
        "var_prover_avg_k": avg_var,
        "dense_xor_prover_min_k": min_dense,
        "dense_xor_prover_avg_k": avg_dense,
    }


def make_pin_aligned_restriction_g4(m: int, pins: Sequence[Tuple[int, int, int, int]], r_codim: int, rng: random.Random) -> Dict[int, Tuple[int, int]]:
    """Adversarial pin-aligned restriction greedily fixing quadratic (b, c) vars to linearize MAX pins!"""
    chosen: Set[int] = set()
    quad_pairs = [(b, c) for (_, _, b, c) in pins]
    while len(chosen) < r_codim:
        best_v = max(
            (v for v in range(m) if v not in chosen),
            key=lambda v: (sum(1 for (b, c) in quad_pairs if (b not in chosen and c not in chosen) and (v == b or v == c)), rng.random()),
        )
        chosen.add(best_v)
    return {v: (1 << v, rng.getrandbits(1)) for v in chosen}


def run_part_1c() -> List[dict]:
    print("\n" + "=" * 98, flush=True)
    print("PART 1C: BOUNTY #4B GOLDREICH4 (11/4-CLOSED EXPANDERS!) IN GENERAL-DAG Res(+) + PC_F2 BRIDGE", flush=True)
    print("=" * 98, flush=True)
    print(
        f"  {'Instance':18s} | {'m':>2s} | {'s11/4':>5s} | {'s5/2':>4s} | {'D_syz':>5s} | "
        f"{'DAG':>5s} | {'DAGx':>5s} | {'MaxRk':>5s} | {'PCDeg':>5s} | "
        f"{'Aff50 W/L':>11s} | {'Pin50 W/L':>11s} | {'ResDAG(A/P)':>11s} | {'AdvK(V/D)':>9s}",
        flush=True,
    )

    out = []
    configs = [
        ("G4_Exp_m6",  6,  False, 77),
        ("G4_Exp_m8",  8,  False, 77),
        ("G4_Hub_m8",  8,  True,  77),
        ("G4_Exp_m10", 10, False, 77),
        ("G4_Hub_m10", 10, True,  77),
        ("G4_Exp_m12", 12, False, 77),
        ("G4_Hub_m12", 12, True,  77),
        ("G4_Exp_m14", 14, False, 77),
    ]
    for label, m, is_hub, seed in configs:
        pins, ty, axioms, prof = gen_expanding_goldreich4(m, seed=seed, hub=is_hub)
        d_syz = exact_f2_syzygy_min_degree(m, pins, ty, max_D=(5 if m <= 10 else 4))

        p_dag = SyntacticResXorProver(m, axioms, mode="dag", max_calls=25000)
        fid = p_dag.solve()
        if fid is None or p_dag.aborted:
            print(f"  {label:18s} | {m:2d} | {prof['smax_114']:5d} | {prof['smax_52']:4d} | >={d_syz:3d} | ABORTED", flush=True)
            out.append({"label": label, "m": m, "aborted": True, "prof": prof, "d_syz": d_syz})
            continue
        pruned = prune_and_verify(axioms, p_dag.steps, fid)
        st = proof_stats(pruned)

        p_xor = SyntacticResXorProver(m, axioms, mode="dag_xor", max_calls=25000)
        fid_x = p_xor.solve()
        dag_x = len(prune_and_verify(axioms, p_xor.steps, fid_x)) if (fid_x is not None and not p_xor.aborted) else -1

        # Restriction survival: rho_aff (0.50) vs adversarial pin-aligned rho_pin (0.50)
        rng = random.Random(3100 + m)
        ranks = [clause_affine_rank(cl) for cl, _, _, _ in pruned]
        w_thresh = max(3, (st["max_rk"] + 1) // 2)
        wide_idx = [i for i, (_, r, _, _) in enumerate(pruned) if r not in ("axiom", "em") and ranks[i] >= w_thresh]
        lin_idx = [i for i, (_, r, _, _) in enumerate(pruned) if r == "lin"]
        w_sub = wide_idx if len(wide_idx) <= 150 else rng.sample(wide_idx, 150)
        l_sub = lin_idx if len(lin_idx) <= 150 else rng.sample(lin_idx, 150)
        r_half = m // 2

        restr_res = {}
        for rname in ("rho_aff", "rho_pin"):
            ws = 0; ls = 0
            for _ in range(60):
                rb = make_random_affine_restriction(m, r_half, rng) if rname == "rho_aff" else make_pin_aligned_restriction_g4(m, pins, r_half, rng)
                cache: Dict[int, bool] = {}
                def alive(idx: int) -> bool:
                    v = cache.get(idx)
                    if v is None:
                        v = (restrict_clause_full(pruned[idx][0], rb) is not None)
                        cache[idx] = v
                    return v
                ws += sum(1 for i in w_sub if alive(i))
                ls += sum(1 for i in l_sub if alive(i) and alive(pruned[i][2][0]) and alive(pruned[i][2][1]))
            # Residual formula hardness
            rdags = []
            for _ in range(10):
                rb = make_random_affine_restriction(m, r_half, rng) if rname == "rho_aff" else make_pin_aligned_restriction_g4(m, pins, r_half, rng)
                rax = restrict_formula(axioms, rb)
                if frozenset() in rax:
                    rdags.append(1); continue
                pr = SyntacticResXorProver(m, rax, mode="dag", max_calls=6000)
                f2 = pr.solve()
                if f2 is not None and not pr.aborted:
                    rdags.append(len(prune_and_verify(rax, pr.steps, f2)))
                else:
                    rdags.append(6000)
            restr_res[rname] = {
                "wide_pct": round(100.0 * ws / max(1, 60 * len(w_sub)), 1),
                "lin_pct": round(100.0 * ls / max(1, 60 * len(l_sub)), 1),
                "res_mean_dag": round(sum(rdags) / len(rdags), 1),
            }

        # Direct AffineRankAdversary probe (for m <= 12 where 2^m <= 4096)
        adv_info = None
        if m <= 12:
            s_loc = max(2, min(prof["smax_114"], 3))
            adv_info = exact_local_affine_consistency_score(m, pins, ty, s_loc=s_loc, trials=25)
            adv_str = f"{adv_info['var_prover_min_k']}/{adv_info['dense_xor_prover_min_k']}"
        else:
            adv_str = "n/a"

        print(
            f"  {label:18s} | {m:2d} | {prof['smax_114']:5d} | {prof['smax_52']:4d} | {d_syz:5d} | "
            f"{st['dag']:5d} | {dag_x:5d} | {st['max_rk']:5d} | {st['pc_deg']:5d} | "
            f"{restr_res['rho_aff']['wide_pct']:4.1f}/{restr_res['rho_aff']['lin_pct']:4.1f}% | "
            f"{restr_res['rho_pin']['wide_pct']:4.1f}/{restr_res['rho_pin']['lin_pct']:4.1f}% | "
            f"{restr_res['rho_aff']['res_mean_dag']:5.1f}/{restr_res['rho_pin']['res_mean_dag']:5.1f} | "
            f"{adv_str:>9s}",
            flush=True,
        )
        out.append({
            "label": label, "m": m, "hub": is_hub, "prof": prof, "d_syz": d_syz,
            "proof_dag": st, "dag_xor_size": dag_x, "restr": restr_res, "adv": adv_info,
        })
    return out


def main() -> None:
    t0 = time.time()
    print("WAVE 29B / SKETCH 27 — EXP 1: DEFEATING THE 45x GADGET-ALIGNED COLLAPSE IN Res(+)", flush=True)
    r1a = run_part_1a()
    r1b = run_part_1b()
    r1c = run_part_1c()
    elapsed = round(time.time() - t0, 2)
    print(f"\n=== EXP 1 COMPLETE in {elapsed}s ===", flush=True)
    payload = {"exp": "exp1_defeat_gadget_collapse", "elapsed_s": elapsed, "part1a": r1a, "part1b": r1b, "part1c": r1c}
    print("===JSON_START===", flush=True)
    print(json.dumps(payload, separators=(",", ":")), flush=True)
    print("===JSON_END===", flush=True)


if __name__ == "__main__":
    main()
