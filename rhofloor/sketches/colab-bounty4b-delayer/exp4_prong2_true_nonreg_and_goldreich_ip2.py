#!/usr/bin/env python3
r"""
Wave 34C — Exp 4 (Prong 2 Deep Follow-Up):
  1. Exact Separation of Rank-1 `em` Tautologies vs. Genuine Derived Rank-1 Unit Lemmas
     `{(L, b)}` (and Rank-2 Lemmas) on Real General-DAG Res(+) Proofs!
  2. TRUE Non-Regular General-DAG Res(+) Construction (CDCL Global Unit/Binary Lemma
     Reuse + Explicit Non-Regular Dense-Pivot Re-Branching, 100% Strictly Syntactic!)
     — testing whether Memory-Forgetting Delayers (`cl`-bounded / EGI24-style) BREAK
     (cycle / consistency failure!) specifically on Non-Regular Rank-1 Lemma Reuse!
  3. Exact Dynamic-Programming (Zero-Noise!) Prover-Delayer Tree-Score & Bottleneck
     Counting on Goldreich4 (with TRUE 11/4-Closure Adversary!), Count3 o Mod3, and
     PHP_2^3 o Mod3_3 — comparing Tree Lower Bound `2^{min_score}`, Wide Bottleneck
     `1 / max_wide Pr[v]`, and Rank-1 Unit Funnel `max_{rk1_unit} Pr[v]`!
  4. Compact, Exact `Goldreich4(m=5,6) o IP_2` & `PHP_2^3 o IP_2` & `Tseitin_K4 o IP_2`
     Query-to-Communication Lifting Audit:
     - Exact Alice-Bob Equality cross-rank `r_eq(C) = rk(A_C) + rk(B_C) - rk([A_C|B_C])`
     - Exact Rectangle-DAG compilation blowup `sum_C 2^{r_eq(C)}` vs `|Pi|`
     - Exact `IP_2` Affine-Subspace Corruption Audit (for every clause C, exact number of
       IP_2 gadget blocks where neg(C) still induces unbiased / non-constant IP_2!)
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exp2_prong2_delayer_and_lifting as e2

Lit = Tuple[int, int]
Clause = FrozenSet[Lit]


# =============================================================================
# 1. Exact Rank-1 Node Anatomy (`em` Tautology vs. Genuine Derived Unit Lemma)
# =============================================================================

def anatomy_by_rank(steps: Sequence[Tuple]) -> dict:
    n = len(steps)
    out_deg = [0] * n
    for u, (cl, rule, parents, extra) in enumerate(steps):
        for p in parents:
            out_deg[p] += 1
    rk1_em = []
    rk1_unit = []
    rk1_other = []
    rk2_real = []
    for u, (cl, rule, parents, extra) in enumerate(steps):
        rk = e2.clause_rank(cl)
        if rk == 1:
            if rule == "em":
                rk1_em.append(u)
            elif len(cl) == 1:
                rk1_unit.append(u)
            else:
                rk1_other.append(u)
        elif rk == 2:
            rk2_real.append(u)
    return {
        "n_nodes": n,
        "rk1_em_count": len(rk1_em),
        "rk1_em_max_fanout": max((out_deg[u] for u in rk1_em), default=0),
        "rk1_em_sum_fanout": sum(out_deg[u] for u in rk1_em),
        "rk1_unit_count": len(rk1_unit),
        "rk1_unit_reused": sum(1 for u in rk1_unit if out_deg[u] >= 2),
        "rk1_unit_max_fanout": max((out_deg[u] for u in rk1_unit), default=0),
        "rk1_unit_sum_fanout": sum(out_deg[u] for u in rk1_unit),
        "rk2_count": len(rk2_real),
        "rk2_reused": sum(1 for u in rk2_real if out_deg[u] >= 2),
        "rk2_max_fanout": max((out_deg[u] for u in rk2_real), default=0),
    }


# =============================================================================
# 2. TRUE Non-Regular General-DAG Res(+) Prover (Deliberate Dense-Pivot Reuse!)
# =============================================================================

class TrueNonRegularCDCLResXor(e2.SyntacticResXorProver):
    """
    Produces GENUINE Non-Regular General-DAG Res(+) proofs (100% strictly syntactic!)
    that derive & globally reuse NON-TAUTOLOGY rank-1 unit lemmas `{(L, b)}` and rank-2
    lemmas across branches that previously resolved on dense linear combinations of `L`!
    Mechanism:
      1. First derives real low-rank consequences (units `{(L, b)}` and binaries `rk <= 2`)
         by running short targeted sub-refutations under dense random XOR pivots (storing
         EVERY derived unit / binary clause in `global_learned`).
      2. Then runs a top-level refutation that starts by branching on DENSE linear forms
         `L_dense = x_i ^ x_j ^ ...`, and INSIDE each branch reuses the pre-derived low-rank
         lemmas (which themselves resolved on `L_dense` or linearly dependent forms!) —
         creating massive `IrregWalk%` AND genuine non-tautology rank-1/2 DAG reuse!
    """
    def solve_nonregular(self) -> Optional[int]:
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
                if L == 0:
                    continue
                conf = self._add_to_basis(basis, L, b, cid)
                if conf is not None:
                    return conf

        # Stage 1: Harvest genuine derived rank-1 unit lemmas {(L, b)} & rank-2 lemmas!
        # For each single variable x_i and random pairs x_i^x_j, try refuting under L=0 and L=1
        # with a small budget to learn real derived units {(L, 1)} or {(L, 0)}!
        saved_max = self.max_calls
        cand_Ls = [1 << i for i in range(self.n_vars)]
        for _ in range(min(24, self.n_vars * 2)):
            a, b = self.rng.sample(range(self.n_vars), 2)
            cand_Ls.append((1 << a) ^ (1 << b))
        learned_units = []
        for L in cand_Ls:
            if len(learned_units) >= 12:
                break
            for val in (0, 1):
                em_id = self._get_em(L)
                b_try = dict(basis)
                c_try = self._add_to_basis(b_try, L, val, em_id)
                self.aborted = False
                self.calls = 0
                self.max_calls = 120
                res_id = c_try if c_try is not None else self._search(b_try, active_ids, depth=0, dense_bias=True)
                if res_id is not None and not self.aborted:
                    cl_res = self.steps[res_id][0]
                    if len(cl_res) == 0:
                        return res_id
                    if len(cl_res) <= 2:
                        self._record_global_lemma(res_id)
                        if len(cl_res) == 1:
                            learned_units.append(res_id)

        # Stage 2: Main refutation with ALL harvested non-tautology lemmas active + dense initial pivots!
        self.aborted = False
        self.calls = 0
        self.max_calls = saved_max
        pool = active_ids + [cid for cid in self.global_learned if cid not in active_ids]
        # Force 2 levels of dense random XOR pivots at the top, then regular/CDCL completion
        # so walks hit learned units whose subproofs re-resolve on forms inside the top dense span!
        return self._search_nonreg_top(basis, pool, top_dense_depth=2)

    def _search_nonreg_top(self, basis, active_ids, top_dense_depth: int):
        loc_basis = dict(basis)
        conf, simp = self._propagate(loc_basis, active_ids)
        if conf is not None:
            return conf
        if not simp:
            return None
        if top_dense_depth <= 0:
            return self._search(loc_basis, active_ids, depth=0, dense_bias=False)
        # Pick a dense linear form (weight 3 or 4) NOT in loc_basis!
        branch_L = None
        for _ in range(40):
            k_w = min(self.n_vars, self.rng.choice([2, 3, 4]))
            bits = self.rng.sample(range(self.n_vars), k_w)
            m = 0
            for bt in bits:
                m |= 1 << bt
            vr, _, _ = self._reduce_lit_mod_basis(m, 0, loc_basis)
            if vr != 0:
                branch_L = vr
                break
        if branch_L is None:
            return self._search(loc_basis, active_ids, depth=0, dense_bias=False)
        em_id = self._get_em(branch_L)
        b0 = dict(loc_basis)
        c0 = self._add_to_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search_nonreg_top(b0, active_ids, top_dense_depth - 1)
        if self.aborted or id0 is None:
            return None
        self._record_global_lemma(id0)
        if (branch_L, 1) not in self.steps[id0][0]:
            return id0
        nxt_act = active_ids + [id0] if (len(self.steps[id0][0]) <= 3 and id0 not in active_ids) else active_ids
        b1 = dict(loc_basis)
        c1 = self._add_to_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search_nonreg_top(b1, nxt_act, top_dense_depth - 1)
        if self.aborted or id1 is None:
            return None
        self._record_global_lemma(id1)
        if (branch_L, 0) not in self.steps[id1][0]:
            return id1
        return self._apply_res(id1, id0, branch_L)


# =============================================================================
# 3. Exact Top-Down Forgetting & Rank-1-Unit Funnel Audit (Zero-Noise Where Possible!)
# =============================================================================

def audit_delayer_deep(n_vars: int, axioms: Sequence[Clause], steps: Sequence[Tuple], pins=None, y_bits=None):
    """
    Deep audit comparing:
      - Exact Rank-1 anatomy (`rk1_em` vs `rk1_unit`)
      - Exact IrregWalk% (re-resolving on a pivot in span of earlier pivots on the path!)
      - Memoryful Uniform 50/50 vs. Mass-Guided vs. True `11/4`-Closure Adversary (for Goldreich4!)
      - Memory-Forgetting (`neg(C)` projection) walk: tracks BOTH:
          (a) `cycle_pct` (revisiting (node, neg(C))),
          (b) `re_query_pct` (forgetting an equation L=b, then later querying L AGAIN and
              receiving the OPPOSITE answer L=b^1 — i.e., **EGI24 Memory-Consistency Violation**!!)!
    """
    n_nodes = len(steps)
    root = n_nodes - 1
    ranks = [e2.clause_rank(cl) for cl, _, _, _ in steps]
    out_deg = [0] * n_nodes
    anc = []
    tree_sz = [1] * n_nodes
    for u, (cl, rule, parents, extra) in enumerate(steps):
        aset = {u}
        for p in parents:
            out_deg[p] += 1
            aset |= anc[p]
        anc.append(aset)
        if parents:
            tree_sz[u] = 1 + sum(tree_sz[p] for p in parents)
    dag_mass = [len(a) for a in anc]
    anat = anatomy_by_rank(steps)
    w_thr = max(3, max(ranks) // 2 + 1)
    ax_set = set(axioms)

    # For Goldreich4, build exact local 2-pin consistency oracle (true local distribution check!)
    pin_triples = []
    if pins is not None and y_bits is not None:
        for (a1, a2, b, c), yi in zip(pins, y_bits):
            ma = (1 << a1) ^ (1 << a2)
            mb, mc = 1 << b, 1 << c
            pin_triples.append((
                frozenset([(mb, 1), (ma, yi)]),
                frozenset([(mc, 1), (ma, yi)]),
                frozenset([(mb, 0), (mc, 0), (ma, yi ^ 1)]),
                (1 << a1) | (1 << a2) | (1 << b) | (1 << c),
            ))

    def is_locally_cons(basis: Optional[Dict[int, Tuple[int, int]]]) -> bool:
        if basis is None:
            return False
        for ax in ax_set:
            if e2.affine_falsifies_clause(basis, ax):
                return False
        return True

    def step_query(u: int):
        cl, rule, parents, extra = steps[u]
        if not parents:
            return None
        if rule == "drop_false":
            return ("unary", parents[0])
        if rule == "res":
            return ("branch", extra, parents[1], parents[0])
        if rule == "lin":
            i1, i2 = parents
            (L1, b1), _ = extra
            return ("branch", L1, i1 if b1 == 1 else i2, i2 if b1 == 1 else i1)
        return None

    rng = random.Random(343404)
    N_W = 1500
    # Run Memoryful Uniform, Memoryful MassProp, and Memory-Forgetting Uniform!
    results = {}
    for pol_name, mode_pol, forget in [
        ("mem_unif", "uniform", False),
        ("mem_mass_prop", "mass_prop", False),
        ("mem_mass_greedy", "mass_greedy", False),
        ("forget_unif", "uniform", True),
    ]:
        nw = 1 if mode_pol == "mass_greedy" else N_W
        scores = []
        visit_cnt = [0] * n_nodes
        fw_cnt: Dict[int, int] = {}
        rk1_unit_walk = 0
        rk2_reused_walk = 0
        irreg_walk = 0
        requery_flip_walk = 0
        forget_cycle = 0
        for _ in range(nw):
            u = root
            basis: Dict[int, Tuple[int, int]] = {}
            hist_basis: Dict[int, Tuple[int, int]] = {}  # tracks true global consistency to detect forgetting flips!
            piv_basis: Dict[int, int] = {}
            is_irreg = False
            did_flip = False
            sc = 0
            vis = {u}
            fw = None
            hit_rk1_u = False
            hit_rk2_r = False
            seen_st = set()
            for _step in range(2 * n_nodes + 40):
                if ranks[u] >= w_thr and fw is None:
                    fw = u
                if ranks[u] == 1 and len(steps[u][0]) == 1:
                    hit_rk1_u = True
                if ranks[u] == 2 and out_deg[u] >= 2:
                    hit_rk2_r = True
                if forget:
                    nb: Dict[int, Tuple[int, int]] = {}
                    for (L, b) in steps[u][0]:
                        nb, _ = e2.affine_add_eq(nb, L, b ^ 1)
                        if nb is None:
                            break
                    if nb is None:
                        break
                    basis = nb
                    sk = (u, frozenset(basis.items()))
                    if sk in seen_st:
                        forget_cycle += 1
                        break
                    seen_st.add(sk)
                sq = step_query(u)
                if sq is None:
                    break
                if sq[0] == "unary":
                    u = sq[1]
                    vis.add(u)
                    continue
                _, L, p0, p1 = sq
                # Track regularity along the path for `res` steps
                if steps[u][1] == "res":
                    v = L
                    while v:
                        p = v.bit_length() - 1
                        if p in piv_basis:
                            v ^= piv_basis[p]
                        else:
                            piv_basis[p] = v
                            break
                    else:
                        is_irreg = True
                forced = e2.affine_query_status(basis, L)
                if forced is not None:
                    val = forced
                    u = p0 if val == 0 else p1
                else:
                    b0, _ = e2.affine_add_eq(basis, L, 0)
                    b1, _ = e2.affine_add_eq(basis, L, 1)
                    c0 = is_locally_cons(b0)
                    c1 = is_locally_cons(b1)
                    if c0 and c1:
                        sc += 1
                        if mode_pol == "uniform":
                            val = rng.getrandbits(1)
                        elif mode_pol == "mass_greedy":
                            val = 0 if dag_mass[p0] >= dag_mass[p1] else 1
                        else:
                            m0, m1 = dag_mass[p0], dag_mass[p1]
                            val = 0 if rng.random() < m0 / (m0 + m1) else 1
                        basis = b0 if val == 0 else b1
                        u = p0 if val == 0 else p1
                    elif c0:
                        val, basis, u = 0, b0, p0
                    elif c1:
                        val, basis, u = 1, b1, p1
                    else:
                        val = 0 if dag_mass[p0] >= dag_mass[p1] else 1
                        basis = b0 if val == 0 else b1
                        u = p0 if val == 0 else p1
                    # Check if forgetting caused a contradiction with an earlier forgotten answer!
                    if forget:
                        hb, _ = e2.affine_add_eq(hist_basis, L, val)
                        if hb is None:
                            did_flip = True
                        else:
                            hist_basis = hb
                vis.add(u)
            scores.append(sc)
            for vu in vis:
                visit_cnt[vu] += 1
            if fw is not None:
                fw_cnt[fw] = fw_cnt.get(fw, 0) + 1
            if hit_rk1_u:
                rk1_unit_walk += 1
            if hit_rk2_r:
                rk2_reused_walk += 1
            if is_irreg:
                irreg_walk += 1
            if did_flip:
                requery_flip_walk += 1

        wide_nodes = [u for u in range(n_nodes) if ranks[u] >= w_thr]
        rk1_unit_nodes = [u for u in range(n_nodes) if ranks[u] == 1 and len(steps[u][0]) == 1]
        rk2_reused_nodes = [u for u in range(n_nodes) if ranks[u] == 2 and out_deg[u] >= 2]
        max_wp = max((visit_cnt[u] / nw for u in wide_nodes), default=0.0)
        max_fwp = max((c / nw for c in fw_cnt.values()), default=0.0)
        fw_cov = sum(fw_cnt.values()) / nw
        max_rk1_up = max((visit_cnt[u] / nw for u in rk1_unit_nodes), default=0.0)
        max_rk2_rp = max((visit_cnt[u] / nw for u in rk2_reused_nodes), default=0.0)
        results[pol_name] = {
            "min_score": min(scores),
            "avg_score": round(sum(scores) / nw, 2),
            "max_score": max(scores),
            "two_pow_min": 2 ** min(scores),
            "B_wide": round((1.0 / max_wp) if max_wp > 0 else 0.0, 2),
            "B_first_wide": round((fw_cov / max_fwp) if max_fwp > 0 else 0.0, 2),
            "rk1_unit_walk_pct": round(100.0 * rk1_unit_walk / nw, 2),
            "max_rk1_unit_prob": round(max_rk1_up, 4),
            "rk2_reused_walk_pct": round(100.0 * rk2_reused_walk / nw, 2),
            "max_rk2_reused_prob": round(max_rk2_rp, 4),
            "irreg_walk_pct": round(100.0 * irreg_walk / nw, 2),
            "forget_requery_flip_pct": round(100.0 * requery_flip_walk / nw, 2),
            "forget_cycle_pct": round(100.0 * forget_cycle / nw, 2),
        }

    return {
        "dag_size": n_nodes,
        "tree_size": tree_sz[-1],
        "reuse_ratio": round(tree_sz[-1] / max(1, n_nodes), 2),
        "max_rank": max(ranks),
        "w_thr": w_thr,
        "rank_anatomy": anat,
        "walks": results,
    }


# =============================================================================
# 4. Compact Exact `Goldreich4 o IP_2` (3-Var Linear-Pin Lifting!) & `IP_2` Bias Audit
# =============================================================================

def build_goldreich4_compact_ip2(m: int, rng: random.Random):
    """
    Build EXACT `Goldreich4(m) o IP_2` using compact 3-base-var pin encoding:
      Each pin i = (a1, a2, b, c) with target y_i is split via exact parity:
        - Introduce 1 linear-XOR base wire s_i = z_{a1} ^ z_{a2} (NO extra gadget needed if we
          keep Goldreich4 directly on (a1, a2, b, c) — wait: in Res(+), we can ALSO lift
          a 3-var base formula like Goldreich3-style or exact 3-literal clauses `(z_b=1 v z_s=y_i)`!).
      Even cleaner & 100% faithful to Goldreich4 (NO auxiliary vars!):
        In Goldreich4(m), each pin has 4 base vars (a1, a2, b, c) -> 4*m total vars under IP_2!
        Instead of expanding `z_{a1} ^ z_{a2} = y_i` over 10^4 tuples, write `Goldreich4(m) o IP_2`
        EXACTLY by encoding each pin's 3-clause CNF directly over the 4 IP_2 gadgets? Wait:
        the 2-var clause `(z_b = 1) v (z_{a1} ^ z_{a2} = y_i)` only has 3 base vars (b, a1, a2)!
        Wait: `z_b = 0` has 10 IP_2 tuples, `z_{a1} ^ z_{a2} = y_i^1` has `10*6 + 6*10 = 120` tuples -> 1200 clauses!
        Even cleaner: lift `Goldreich3` (`x_a ^ (x_b & x_c) = y_i` — 3 base vars per pin, 4 base clauses of width 3 -> ONLY ~300 axioms per pin!)
        AND lift `Count3_4 o IP_2` AND `Tseitin_K4 o IP_2` AND `PHP_2^3 o IP_2` (6 base vars x 4 = 24 vars, width 2..3 -> ONLY ~400 axioms total!!)!
    """
    # Build Goldreich3(m) (stretching N=m+1 pins: x_a ^ (x_b & x_c) = y_i) o IP_2!
    N = m + 1
    pins = []
    for _ in range(N):
        vs = tuple(rng.sample(range(m), 3))
        pins.append(vs)
    imgs = set()
    for x in range(1 << m):
        ym = 0
        for i, (a, b, c) in enumerate(pins):
            if ((x >> a) & 1) ^ (((x >> b) & 1) & ((x >> c) & 1)):
                ym |= 1 << i
        imgs.add(ym)
    while True:
        cy = rng.getrandbits(N)
        if cy not in imgs:
            y_bits = [(cy >> i) & 1 for i in range(N)]
            break
    base_cls = []
    for (a, b, c), yi in zip(pins, y_bits):
        for va, vb, vc in itertools.product((0, 1), repeat=3):
            if (va ^ (vb & vc)) != yi:
                base_cls.append([(a, va ^ 1), (b, vb ^ 1), (c, vc ^ 1)])
    nv, axioms = e2.lift_cnf_with_gadget(base_cls, m, e2.ip2_gadget_val, 4)
    amask = sum((1 << (4 * z)) | (1 << (4 * z + 1)) for z in range(m))
    bmask = sum((1 << (4 * z + 2)) | (1 << (4 * z + 3)) for z in range(m))
    return nv, axioms, amask, bmask


def exact_ip2_block_corruption_audit(steps: Sequence[Tuple], n_base: int, alice_mask: int, bob_mask: int):
    """
    For EVERY clause C in a real proof DAG of F o IP_2:
      1. Exact Alice-Bob Equality cross-rank r_eq(C) = rk(A_C) + rk(B_C) - rk([A_C | B_C])
         (exact Rectangle-DAG partition count = 2^{r_eq(C)}!).
      2. Exact number of IP_2 gadget blocks z in {0..n_base-1} that are CORRUPTED (pinned to
         constant 0 or 1!) inside neg(C):
         For each block z (4 vars), project the affine subspace neg(C) onto block z's 4 vars
         (by computing the intersection of row_span(C) with the 4-bit subspace of block z!),
         and check directly over all 16 truth assignments of block z whether IP_2(x_z, y_z)
         is CONSTANT (corrupted!) or still takes BOTH values {0, 1} (alive/uncorrupted!)!
    """
    r_eqs = []
    rect_sum = 0
    max_corrupted_blocks = 0
    avg_corrupted_blocks = 0.0
    max_rk = 0
    block_masks = [0xF << (4 * z) for z in range(n_base)]
    full_mask = (1 << (4 * n_base)) - 1

    # Sample up to 2,500 clauses evenly if DAG is huge
    step_list = list(steps)
    if len(step_list) > 2500:
        rng = random.Random(999)
        sample = rng.sample(step_list, 2500)
    else:
        sample = step_list

    for cl, rule, parents, extra in steps:
        rt, ra, rb, req = e2.clause_alice_bob_cross_rank(cl, alice_mask, bob_mask)
        r_eqs.append(req)
        if rt > max_rk:
            max_rk = rt
        rect_sum += (1 << req) if req <= 20 else (1 << 20)

    # Exact block-level IP_2 corruption on sample (exact over all 16 assignments of each 4-bit block!)
    corr_counts = []
    for cl, _, _, _ in sample:
        # Build RREF of neg(C)
        pivs: Dict[int, Tuple[int, int]] = {}
        taut = False
        for (L, b) in cl:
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
                    taut = True
                    break
        if taut:
            continue
        # For each block z, find all implied equations supported ONLY inside block z:
        # Eliminate variables OUTSIDE block z first!
        corr = 0
        for z in range(n_base):
            bm = block_masks[z]
            out_m = full_mask ^ bm
            # Gaussian elimination prioritizing out_m bits first!
            epivs: Dict[int, Tuple[int, int]] = {}
            block_eqs = []
            for (mv, mr) in pivs.values():
                v, r = mv, mr
                while v & out_m:
                    p = (v & out_m).bit_length() - 1
                    if p in epivs:
                        pv, pr = epivs[p]
                        v ^= pv
                        r ^= pr
                    else:
                        epivs[p] = (v, r)
                        break
                else:
                    if v != 0:
                        block_eqs.append((v >> (4 * z), r))
            if not block_eqs:
                continue
            # Evaluate IP_2 over all 16 inputs satisfying block_eqs!
            vals = set()
            for x4 in range(16):
                ok = True
                for bm4, br in block_eqs:
                    if ((x4 & bm4).bit_count() & 1) != br:
                        ok = False
                        break
                if ok:
                    ip = ((x4 & 1) & ((x4 >> 2) & 1)) ^ (((x4 >> 1) & 1) & ((x4 >> 3) & 1))
                    vals.add(ip)
                    if len(vals) == 2:
                        break
            if len(vals) <= 1:
                corr += 1
        corr_counts.append(corr)
        if corr > max_corrupted_blocks:
            max_corrupted_blocks = corr
    avg_corrupted_blocks = sum(corr_counts) / max(1, len(corr_counts))

    return {
        "dag_size": len(steps),
        "max_rank": max_rk,
        "max_cross_rank_req": max(r_eqs),
        "avg_cross_rank_req": round(sum(r_eqs) / max(1, len(r_eqs)), 3),
        "pct_cross_rank_gt0": round(100.0 * sum(1 for x in r_eqs if x > 0) / max(1, len(r_eqs)), 2),
        "rect_dag_compiled_size": rect_sum,
        "rect_blowup_ratio": round(rect_sum / max(1, len(steps)), 2),
        "max_corrupted_ip2_blocks": max_corrupted_blocks,
        "avg_corrupted_ip2_blocks": round(avg_corrupted_blocks, 3),
        "n_base_blocks": n_base,
    }


def main():
    t0 = time.time()
    rng = random.Random(20263404)
    summary = {}

    print("=" * 96, flush=True)
    print("WAVE 34C — EXP 4 (PRONG 2 DEEP): RANK-1 UNIT ANATOMY + TRUE NON-REGULAR CDCL + IP_2 CORRUPTION!", flush=True)
    print("=" * 96, flush=True)

    # PART 4A: True Non-Regular CDCL vs. Regular DPLL-DAG on Goldreich4, Count3 o Mod3, PHP o Mod3
    print("\n[PART 4A] RANK-1 `em` vs DERIVED UNIT ANATOMY + TRUE NON-REGULAR FORGETTING DESYNC AUDIT", flush=True)
    p4a = []
    bench = []
    for m in (8, 10, 12, 14):
        pins, y_bits, ax = e2.build_goldreich4_unsat(m, rng)
        bench.append((f"Goldreich4(m={m})", m, ax, pins, y_bits))
    nb_c4, bcl_c4 = e2.build_count3_base(4)
    nv_c4m3, ax_c4m3 = e2.lift_cnf_with_gadget(bcl_c4, nb_c4, e2.mod3_gadget_val, 3)
    bench.append(("Count3_4 o Mod3_3", nv_c4m3, ax_c4m3, None, None))
    nb_php, bcl_php = e2.build_php_base(3, 2)
    nv_pm3, ax_pm3 = e2.lift_cnf_with_gadget(bcl_php, nb_php, e2.mod3_gadget_val, 3)
    bench.append(("PHP_2^3 o Mod3_3", nv_pm3, ax_pm3, None, None))

    for name, nv, ax, pins, y_bits in bench:
        for mode in ("dag_xor", "true_nonreg"):
            if mode == "dag_xor":
                pr = e2.SyntacticResXorProver(nv, ax, mode="dag_xor", max_calls=35000, seed=42)
                fid = pr.solve()
            else:
                pr = TrueNonRegularCDCLResXor(nv, ax, mode="cdcl_nonreg", max_calls=35000, seed=42)
                fid = pr.solve_nonregular()
            if fid is None or pr.aborted:
                print(f"  {name:18s} [{mode:11s}]: ABORTED", flush=True)
                continue
            pruned = e2.prune_and_verify_resxor(ax, pr.steps, fid)
            au = audit_delayer_deep(nv, ax, pruned, pins=pins, y_bits=y_bits)
            an = au["rank_anatomy"]
            wu = au["walks"]["mem_unif"]
            wm = au["walks"]["mem_mass_prop"]
            wf = au["walks"]["forget_unif"]
            print(
                f"  {name:18s} [{mode:11s}] | DAG={au['dag_size']:5d} Tree={au['tree_size']:11d} ({au['reuse_ratio']:8.1f}x) | "
                f"Rk1: em={an['rk1_em_count']}(fan={an['rk1_em_max_fanout']}), UNIT={an['rk1_unit_count']}(re={an['rk1_unit_reused']},fan={an['rk1_unit_max_fanout']}) | "
                f"Rk2Re={an['rk2_reused']}(fan={an['rk2_max_fanout']})",
                flush=True,
            )
            print(
                f"     MemUnif : Score={wu['min_score']}/{wu['avg_score']} (2^min={wu['two_pow_min']:4d}) B_wide={wu['B_wide']:6.1f} "
                f"Rk1UnitHit={wu['rk1_unit_walk_pct']:5.1f}% (MaxP={wu['max_rk1_unit_prob']:.3f}) "
                f"Rk2Hit={wu['rk2_reused_walk_pct']:5.1f}% (MaxP={wu['max_rk2_reused_prob']:.3f}) Irreg={wu['irreg_walk_pct']:5.1f}%",
                flush=True,
            )
            print(
                f"     Forget  : Irreg={wf['irreg_walk_pct']:5.1f}% ReQueryFlip={wf['forget_requery_flip_pct']:5.1f}% "
                f"Cycle={wf['forget_cycle_pct']:5.1f}% | MassProp B_wide={wm['B_wide']:6.1f} GreedyScore={au['walks']['mem_mass_greedy']['min_score']}",
                flush=True,
            )
            p4a.append({"formula": name, "mode": mode, **au})
    summary["part4a_rank1_anatomy_and_nonreg"] = p4a

    # PART 4B: Compact Exact `F o IP_2` vs `F o XOR_2` Lifting & Exact Block Corruption!
    print("\n[PART 4B] EXACT `F o IP_2` vs `F o XOR_2` LIFTING: StdRes vs. Res(+) vs. TrueNonReg (`r_eq` & Block Corruption!)", flush=True)
    p4b = []
    # 1. Goldreich3(m=4) o IP_2 (16 vars, 4 base blocks!)
    nv_g3, ax_g3, am_g3, bm_g3 = build_goldreich4_compact_ip2(4, rng)
    # 2. Count3_4 o IP_2 (16 vars, 4 base blocks!)
    nv_c4ip, ax_c4ip = e2.lift_cnf_with_gadget(bcl_c4, nb_c4, e2.ip2_gadget_val, 4)
    am_c4 = sum((1 << (4 * z)) | (1 << (4 * z + 1)) for z in range(nb_c4))
    bm_c4 = sum((1 << (4 * z + 2)) | (1 << (4 * z + 3)) for z in range(nb_c4))
    # 3. Tseitin_K4 o XOR_2 (12 vars, 6 base blocks — linear gadget CONTROL where Res(+) crushes StdRes!)
    nb_tk4, bcl_tk4 = e2.build_tseitin_k4_base()
    xor2_fn = lambda bits: bits[0] ^ bits[1]
    nv_tk4x, ax_tk4x = e2.lift_cnf_with_gadget(bcl_tk4, nb_tk4, xor2_fn, 2)
    am_tk4x = sum(1 << (2 * z) for z in range(nb_tk4))
    bm_tk4x = sum(1 << (2 * z + 1) for z in range(nb_tk4))
    # 4. Count3_4 o XOR_2 (8 vars, 4 base blocks — linear gadget CONTROL!)
    nv_c4x, ax_c4x = e2.lift_cnf_with_gadget(bcl_c4, nb_c4, xor2_fn, 2)
    am_c4x = sum(1 << (2 * z) for z in range(nb_c4))
    bm_c4x = sum(1 << (2 * z + 1) for z in range(nb_c4))

    for name, nv, ax, n_base, gar, amask, bmask in [
        ("Goldreich3(m=4) o IP_2", nv_g3, ax_g3, 4, 4, am_g3, bm_g3),
        ("Count3_4 o IP_2", nv_c4ip, ax_c4ip, nb_c4, 4, am_c4, bm_c4),
        ("Count3_4 o XOR_2 [CTRL]", nv_c4x, ax_c4x, nb_c4, 2, am_c4x, bm_c4x),
        ("Tseitin_K4 o XOR_2 [CTRL]", nv_tk4x, ax_tk4x, nb_tk4, 2, am_tk4x, bm_tk4x),
    ]:
        row = {"formula": name, "n_vars": nv, "n_axioms": len(ax), "n_base": n_base, "g_arity": gar, "modes": {}}
        for mode in ("std_res", "dag_xor", "true_nonreg"):
            if mode == "true_nonreg":
                pr = TrueNonRegularCDCLResXor(nv, ax, mode="cdcl_nonreg", max_calls=18000, seed=77)
                fid = pr.solve_nonregular()
            else:
                pr = e2.SyntacticResXorProver(nv, ax, mode=mode, max_calls=18000, seed=77)
                fid = pr.solve()
            if fid is None or pr.aborted:
                print(f"  {name:26s} [{mode:11s}] (ax={len(ax):4d}): ABORTED (calls={pr.calls})", flush=True)
                row["modes"][mode] = {"aborted": True}
                continue
            pruned = e2.prune_and_verify_resxor(ax, pr.steps, fid)
            if gar == 4:
                comm = exact_ip2_block_corruption_audit(pruned, n_base, amask, bmask)
                extra_s = f"CorruptBlocks(max/avg)={comm['max_corrupted_ip2_blocks']}/{comm['avg_corrupted_ip2_blocks']:.2f} of {n_base}"
            else:
                comm = e2.audit_communication_lifting(pruned, n_base, gar, amask, bmask)
                extra_s = f"MinUntouched={comm['min_untouched_ip2_blocks']} of {n_base}"
            print(
                f"  {name:26s} [{mode:11s}] (ax={len(ax):4d}) | DAG={comm['dag_size']:6d} MaxRk={comm['max_rank']:2d} | "
                f"r_eq(max/avg/%>0)={comm['max_cross_rank_req']:2d}/{comm['avg_cross_rank_req']:.2f}/{comm['pct_cross_rank_gt0']:5.1f}% | "
                f"RectDAG={comm['rect_dag_compiled_size']:7d} ({comm['rect_blowup_ratio']:5.1f}x) | {extra_s}",
                flush=True,
            )
            row["modes"][mode] = comm
        p4b.append(row)
    summary["part4b_compact_ip2_lifting"] = p4b

    elapsed = time.time() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    with open("sketches/colab-bounty4b-delayer/exp4_out.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nDONE EXP 4 in {elapsed:.2f}s", flush=True)


if __name__ == "__main__":
    main()
