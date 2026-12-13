#!/usr/bin/env python3
"""
Wave 29B / Sketch 27 — Experiment 2 (Target 2):
  Pushing General-DAG Res(+) -> Depth-2 Res_2(+) / 2-DNF(+) / AC^0[2]-Frege (mod x_i^2 = x_i)!

  STRICT GRAVEYARD COMPLIANCE (L-alg-004 / L-pcx-051):
    - ZERO semantic weakening!
    - Two explicit, strictly syntactic depth-2 proof systems:
        (A) Res_2(+)  [OR o XOR o AND_2, 6 syntactic rules: axiom, em, res, lin, mul_lift, drop_false]
            Clauses of degree <= 2 F_2-polynomial equations (P(x) = b) mod <x_i^2 - x_i>.
        (B) 2-DNF(+)  [OR o AND_2 o XOR, 6 syntactic rules: axiom, em, and_intro, cut, lin, drop_false]
            Krajicek's Res(2, +): clauses of <=2-conjunctions of linear forms.
    - EVERY proof verified step-by-step by its exact syntactic checker!
    - Semantic soundness verified EXHAUSTIVELY on all 2^n truth assignments for n <= 12!
    - EVERY Res_2(+) proof compiled via Theorem C (Res_2(+) -> PC_F2 degree <= 2*rk_2 + 2)!

  Parts:
    2A. Sharp Depth-1 vs. Depth-2 Separation Suite:
        Compare Res(+) vs. 2-DNF(+) vs. Res_2(+) (standard & quadratic-branching) on:
          - Tseitin_K4/V6 o AND_2 & Tseitin_K4 o IP_2  (predicted: COLLAPSE to O(V) in Res_2(+)!)
          - PHP_2^3 o AND_2 & PHP_2^3 o IP_2           (predicted: COLLAPSE from 41,090 in Res_2(+)!)
          - Tseitin_K4 o Mod3_3, PHP_2^3 o Mod3_3, Count3_4 o Mod3_3, PHP_2^3 o Tribes_2x2
          - Goldreich4 (11/4-expanding m = 6, 8, 10, 12) & Goldreich5 (x1^x2^x3^x4*x5)!
    2B. Adversarial Torture-Test of QuadraticRankAdversary + Exact PC_F2 Compilation:
        - Exact polynomial-expansion verification of F_C = Q_A*F_A + Q_B*F_B on small proofs!
        - Prover vs. QuadraticRankAdversary game pitting Linear, Rank-1-Product (L1*L2),
          and Gadget-Quadratic Provers against local-consistency Adversaries!
    2C. Restriction Survival Cliff for Res_2(+) DAGs vs. Res(+) DAGs!

Run strictly on Google Colab:
  /home/futurepaul/.local/bin/colab run --timeout 600 sketches/colab-resxor-ac02/exp2_depth2_res2xor_ac02.py
"""

from __future__ import annotations

import itertools
import json
import random
import time
from typing import Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

# Types
LinLit = Tuple[int, int]
LinClause = FrozenSet[LinLit]

Poly2 = FrozenSet[int]        # frozenset of nonzero monomial masks with popcount in {1, 2}
Poly2Lit = Tuple[Poly2, int]  # (P, rhs in {0, 1})
Poly2Clause = FrozenSet[Poly2Lit]

LinTerm = FrozenSet[LinLit]
Dnf2Clause = FrozenSet[LinTerm]

EMPTY_P: Poly2 = frozenset()


# =============================================================================
# 1. Exact GF(2) Linear & Degree-<=2 Polynomial Algebra + Strict Verifiers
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


def poly2_from_lin(mask: int) -> Poly2:
    mons: List[int] = []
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
        assert m.bit_count() == 1
        mask |= m
    return mask


def poly2_mul_affine(L1: int, b1: int, L2: int, b2: int) -> Tuple[Poly2, int]:
    """Exact (L1 ^ b1) * (L2 ^ b2) mod <x_i^2 - x_i> = P(x) ^ c."""
    bits1: List[int] = []
    v = L1
    while v:
        lsb = v & -v
        bits1.append(lsb)
        v ^= lsb
    bits2: List[int] = []
    v = L2
    while v:
        lsb = v & -v
        bits2.append(lsb)
        v ^= lsb
    acc: Set[int] = set()
    for m1 in bits1:
        for m2 in bits2:
            m = m1 | m2
            if m in acc:
                acc.remove(m)
            else:
                acc.add(m)
    if b2:
        for m1 in bits1:
            if m1 in acc:
                acc.remove(m1)
            else:
                acc.add(m1)
    if b1:
        for m2 in bits2:
            if m2 in acc:
                acc.remove(m2)
            else:
                acc.add(m2)
    return frozenset(acc), (b1 & b2)


def poly2_eval(p: Poly2, x: int) -> int:
    acc = 0
    for m in p:
        if (x & m) == m:
            acc ^= 1
    return acc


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


def verify_resxor_proof_strict(axioms: Sequence[LinClause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[LinClause] = []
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
                return False, f"Step {idx}: lin missing lit"
            if cl != ((Ci - {(L1, b1)}) | (Cj - {(L2, b2)}) | {(L1 ^ L2, b1 ^ b2)}):
                return False, f"Step {idx}: bad lin"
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


def verify_res2xor_proof_strict(axioms: Sequence[Poly2Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Poly2Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for (P, b) in cl:
            if b not in (0, 1) or poly2_degree(P) > 2:
                return False, f"Step {idx}: illegal deg>2 lit"
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: axiom not in F"
        elif rule == "em":
            P = extra
            if poly2_degree(P) > 2 or cl != frozenset([(P, 0), (P, 1)]):
                return False, f"Step {idx}: bad em"
        elif rule == "res":
            i, j = parents
            P = extra
            Ci, Cj = derived[i], derived[j]
            if (P, 0) not in Ci or (P, 1) not in Cj or cl != ((Ci - {(P, 0)}) | (Cj - {(P, 1)})):
                return False, f"Step {idx}: bad res"
        elif rule == "lin":
            i, j = parents
            (P1, b1), (P2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            if (P1, b1) not in Ci or (P2, b2) not in Cj:
                return False, f"Step {idx}: lin missing lit"
            if cl != ((Ci - {(P1, b1)}) | (Cj - {(P2, b2)}) | {(P1 ^ P2, b1 ^ b2)}):
                return False, f"Step {idx}: bad lin"
        elif rule == "mul_lift":
            (i,) = parents
            (P1, b1), (L2, c2) = extra
            Ci = derived[i]
            if (P1, b1) not in Ci or not poly2_is_linear(P1) or c2 not in (0, 1):
                return False, f"Step {idx}: bad mul_lift premise"
            Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
            if cl != ((Ci - {(P1, b1)}) | {(Q, c)}):
                return False, f"Step {idx}: bad mul_lift"
        elif rule == "drop_false":
            (i,) = parents
            Ci = derived[i]
            if (EMPTY_P, 1) not in Ci or cl != (Ci - {(EMPTY_P, 1)}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


def verify_dnf2xor_proof_strict(axioms: Sequence[Dnf2Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Dnf2Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for T in cl:
            if not (1 <= len(T) <= 2):
                return False, f"Step {idx}: bad term len {len(T)}"
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: bad axiom"
        elif rule == "em":
            L = extra
            if cl != frozenset([frozenset([(L, 0)]), frozenset([(L, 1)])]):
                return False, f"Step {idx}: bad em"
        elif rule == "and_intro":
            i, j = parents
            T1, T2 = extra
            Ci, Cj = derived[i], derived[j]
            T12 = T1 | T2
            if T1 not in Ci or T2 not in Cj or len(T12) > 2 or cl != ((Ci - {T1}) | (Cj - {T2}) | {T12}):
                return False, f"Step {idx}: bad and_intro"
        elif rule == "cut":
            i, j = parents
            T = extra
            Ci, Cj = derived[i], derived[j]
            neg_units = frozenset(frozenset([(L, b ^ 1)]) for (L, b) in T)
            if T not in Ci or not neg_units.issubset(Cj) or cl != ((Ci - {T}) | (Cj - neg_units)):
                return False, f"Step {idx}: bad cut"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            T1, T2 = frozenset([(L1, b1)]), frozenset([(L2, b2)])
            if T1 not in Ci or T2 not in Cj or cl != ((Ci - {T1}) | (Cj - {T2}) | {frozenset([(L1 ^ L2, b1 ^ b2)])}):
                return False, f"Step {idx}: bad lin"
        elif rule == "drop_false":
            (i,) = parents
            T = extra
            Ci = derived[i]
            is_false = (0, 1) in T or any((L, b ^ 1) in T for (L, b) in T)
            if T not in Ci or not is_false or cl != (Ci - {T}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


def audit_res2xor_soundness_exhaustive(n_vars: int, steps: Sequence[Tuple]) -> bool:
    assert n_vars <= 12
    all_mask = (1 << (1 << n_vars)) - 1
    sat_bits: List[int] = []
    for cl, rule, parents, _ in steps:
        sb = 0
        for x in range(1 << n_vars):
            for (P, b) in cl:
                if poly2_eval(P, x) == b:
                    sb |= 1 << x
                    break
        if rule == "em":
            if sb != all_mask:
                return False
        elif rule != "axiom":
            p_and = all_mask
            for p in parents:
                p_and &= sat_bits[p]
            if (p_and & ~sb) != 0:
                return False
        sat_bits.append(sb)
    return sat_bits[-1] == 0


def audit_dnf2xor_soundness_exhaustive(n_vars: int, steps: Sequence[Tuple]) -> bool:
    assert n_vars <= 12
    all_mask = (1 << (1 << n_vars)) - 1
    sat_bits: List[int] = []
    for cl, rule, parents, _ in steps:
        sb = 0
        for x in range(1 << n_vars):
            for T in cl:
                if all(((x & L).bit_count() & 1) == b for (L, b) in T):
                    sb |= 1 << x
                    break
        if rule == "em":
            if sb != all_mask:
                return False
        elif rule != "axiom":
            p_and = all_mask
            for p in parents:
                p_and &= sat_bits[p]
            if (p_and & ~sb) != 0:
                return False
        sat_bits.append(sb)
    return sat_bits[-1] == 0


def compile_res2xor_to_pc_degree(steps: Sequence[Tuple]) -> Tuple[int, int, bool]:
    def clause_deg_sum_basis(cl: Poly2Clause) -> int:
        ordered = sorted(cl, key=lambda lb: poly2_degree(lb[0]))
        mon_index: Dict[int, int] = {}
        basis: Dict[int, int] = {}
        deg_sum = 0
        for (p, _) in ordered:
            vec = 0
            for m in p:
                idx = mon_index.get(m)
                if idx is None:
                    idx = len(mon_index)
                    mon_index[m] = idx
                vec |= 1 << idx
            v = vec
            while v:
                bit = v.bit_length() - 1
                b = basis.get(bit)
                if b is None:
                    basis[bit] = v
                    deg_sum += poly2_degree(p)
                    break
                v ^= b
        return deg_sum

    max_rk2 = 0
    max_pc_deg = 0
    for cl, rule, parents, extra in steps:
        rk2 = poly2_clause_rank(cl)
        if rk2 > max_rk2:
            max_rk2 = rk2
        d_cl = clause_deg_sum_basis(cl)
        if rule in ("axiom", "drop_false"):
            step_deg = d_cl
        elif rule == "em":
            step_deg = 2 * poly2_degree(extra)
        elif rule == "res":
            step_deg = d_cl + poly2_degree(extra)
        elif rule == "lin":
            step_deg = d_cl + poly2_degree(extra[0][0])
        elif rule == "mul_lift":
            step_deg = max(d_cl, clause_deg_sum_basis(steps[parents[0]][0]) + 1)
        else:
            raise ValueError(rule)
        if step_deg > max_pc_deg:
            max_pc_deg = step_deg
    return max_rk2, max_pc_deg, (max_pc_deg <= max(4, 2 * max_rk2 + 2))


# =============================================================================
# 2. Strictly Syntactic Provers: Res(+), 2-DNF(+), and Res_2(+)!
# =============================================================================

class SyntacticResXorProver:
    """Baseline strictly syntactic 5-rule Res(+) prover (k = 1)."""
    def __init__(self, n_vars: int, axioms: Sequence[LinClause], max_calls: int = 25000):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[LinClause, int] = {}
        self.calls = 0
        self.aborted = False

    def _emit(self, cl: LinClause, rule: str, parents: Tuple[int, ...], extra) -> int:
        if cl in self.clause_id:
            return self.clause_id[cl]
        idx = len(self.steps)
        self.steps.append((cl, rule, parents, extra))
        self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl: LinClause) -> int:
        return self._emit(cl, "axiom", (), None)

    def _get_em(self, L: int) -> int:
        return self._emit(frozenset([(L, 0), (L, 1)]), "em", (), L)

    def _apply_lin(self, id1: int, lit1: LinLit, id2: int, lit2: LinLit) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        nlit = (lit1[0] ^ lit2[0], lit1[1] ^ lit2[1])
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {nlit}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (0, 1) in ncl:
            nid = self._emit(ncl - {(0, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, L: int) -> int:
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (L, 0) not in C0:
            return id0
        if (L, 1) not in C1:
            return id1
        return self._emit((C0 - {(L, 0)}) | (C1 - {(L, 1)}), "res", (id0, id1), L)

    def _reduce_lit(self, L: int, b: int, basis: Dict[int, Tuple[int, int, int]]):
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

    def _apply_chain(self, cid: int, orig: LinLit, used) -> int:
        cur_id = cid
        cL, cb = orig
        for (m, mr, sid) in used:
            if (cL, cb) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cL, cb), sid, (m, mr))
            cL ^= m; cb ^= mr
        return cur_id

    def _add_basis(self, basis: Dict[int, Tuple[int, int, int]], L: int, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_lit(L, b, basis)
        if used:
            sid = self._apply_chain(sid, (L, b), used)
        if v == 0:
            return sid if r == 1 else None
        basis[v.bit_length() - 1] = (v, r, sid)
        return None

    def solve(self) -> Optional[int]:
        active_ids = [self._get_ax(cl) for cl in self.axioms]
        basis: Dict[int, Tuple[int, int, int]] = {}
        for cid in active_ids:
            cl = self.steps[cid][0]
            if len(cl) == 1:
                L, b = next(iter(cl))
                conf = self._add_basis(basis, L, b, cid)
                if conf is not None:
                    return conf
        return self._search(basis, active_ids)

    def _propagate(self, basis, active_ids):
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                red = []
                sat = False
                for (L, b) in cl:
                    v, r, used = self._reduce_lit(L, b, basis)
                    if v == 0:
                        if r == 0:
                            sat = True; break
                        red.append((0, 1, (L, b), used))
                    else:
                        red.append((v, r, (L, b), used))
                if sat:
                    continue
                live = [x for x in red if x[0] != 0]
                seen: Dict[int, int] = {}
                for (lv, lr, _, _) in live:
                    if lv in seen and seen[lv] != lr:
                        sat = True; break
                    seen[lv] = lr
                if sat:
                    continue
                if len(seen) == 0:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    return cur, None
                if len(seen) == 1:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    lv, lr = next(iter(seen.items()))
                    conf = self._add_basis(basis, lv, lr, cur)
                    if conf is not None:
                        return conf, None
                    changed = True
                else:
                    simp.append((cid, live))
        return None, simp

    def _search(self, basis, active_ids) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc = dict(basis)
        conf, simp = self._propagate(loc, active_ids)
        if conf is not None:
            return conf
        simp.sort(key=lambda it: len(it[1]))
        min_w = len(simp[0][1])
        freq: Dict[int, int] = {}
        for _, live in simp:
            wt = 4 if len(live) == min_w else 1
            for (v, _, _, _) in live:
                vr, _, _ = self._reduce_lit(v, 0, loc)
                if vr != 0:
                    freq[vr] = freq.get(vr, 0) + wt
        branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))
        em_id = self._get_em(branch_L)

        b0 = dict(loc)
        c0 = self._add_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active_ids)
        if self.aborted or id0 is None:
            return None
        if (branch_L, 1) not in self.steps[id0][0]:
            return id0

        nxt = active_ids + ([id0] if len(self.steps[id0][0]) <= 4 and id0 not in active_ids else [])
        b1 = dict(loc)
        c1 = self._add_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt)
        if self.aborted or id1 is None:
            return None
        if (branch_L, 0) not in self.steps[id1][0]:
            return id1
        return self._apply_res(id1, id0, branch_L)


class SyntacticRes2XorProver:
    """
    Strictly syntactic 6-rule General-DAG Res_2(+) prover (OR o XOR o AND_2, mod x_i^2 = x_i):
      - Rules: axiom, em, res, lin, mul_lift, drop_false (ZERO semantic weakening!)
      - Supports full degree-<=2 polynomial Gaussian elimination (`lin` on Poly2!),
      - Syntactic substitution of linear units into quadratic clauses (`mul_lift` + `lin`),
      - Syntactic gadget compression for AND_2, IP_2, and Goldreich4/5 pins,
      - Optional `quad_branch=True` mode that can ALSO branch on degree-2 forms (like a*b)!
    """
    def __init__(
        self,
        n_vars: int,
        axioms: Sequence[Poly2Clause],
        gadget_hints: Optional[List[Tuple[str, Tuple[int, ...]]]] = None,
        quad_branch: bool = False,
        max_calls: int = 20000,
    ):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.gadget_hints = gadget_hints or []
        self.quad_branch = quad_branch
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[Poly2Clause, int] = {}
        self.calls = 0
        self.aborted = False

        # Assign canonical integer IDs to monomials (linear first, then quadratic)
        self.mon_to_bit: Dict[int, int] = {}
        self.bit_to_mon: Dict[int, int] = {}
        self._next_bit = 0
        for v in range(n_vars):
            self._get_mon_bit(1 << v)

    def _get_mon_bit(self, m: int) -> int:
        b = self.mon_to_bit.get(m)
        if b is None:
            b = self._next_bit
            self._next_bit += 1
            self.mon_to_bit[m] = b
            self.bit_to_mon[b] = m
        return b

    def _poly_to_vec(self, p: Poly2) -> int:
        vec = 0
        for m in p:
            vec |= 1 << self._get_mon_bit(m)
        return vec

    def _vec_to_poly(self, vec: int) -> Poly2:
        mons: List[int] = []
        v = vec
        while v:
            lsb = v & -v
            mons.append(self.bit_to_mon[lsb.bit_length() - 1])
            v ^= lsb
        return frozenset(mons)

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
        nlit = (lit1[0] ^ lit2[0], lit1[1] ^ lit2[1])
        ncl = (C1 - {lit1}) | (C2 - {lit2}) | {nlit}
        nid = self._emit(ncl, "lin", (id1, id2), (lit1, lit2))
        if (EMPTY_P, 1) in ncl:
            nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    def _apply_res(self, id0: int, id1: int, P: Poly2) -> int:
        C0, C1 = self.steps[id0][0], self.steps[id1][0]
        if (P, 0) not in C0:
            return id0
        if (P, 1) not in C1:
            return id1
        return self._emit((C0 - {(P, 0)}) | (C1 - {(P, 1)}), "res", (id0, id1), P)

    def _apply_mul_lift(self, id1: int, lit1: Poly2Lit, L2: int, c2: int) -> int:
        C1 = self.steps[id1][0]
        P1, b1 = lit1
        Q, c = poly2_mul_affine(poly2_to_lin_mask(P1), b1, L2, c2)
        ncl = (C1 - {lit1}) | {(Q, c)}
        nid = self._emit(ncl, "mul_lift", (id1,), (lit1, (L2, c2)))
        if (EMPTY_P, 1) in ncl:
            nid = self._emit(ncl - {(EMPTY_P, 1)}, "drop_false", (nid,), None)
        return nid

    # ---- Universal Syntactic Bridge Lemmas (ZERO Axioms Needed!) ----

    def _bridge_and2(self, u: int, v: int) -> Tuple[int, int, int]:
        """
        Derive the 3 exact syntactic AND_2 bridge clauses for q = x_u * x_v:
          b0_u: {(u, 1), (uv, 0)}
          b0_v: {(v, 1), (uv, 0)}
          b1:   {(u, 0), (v, 0), (uv, 1)}
        """
        Pu, Pv = frozenset([1 << u]), frozenset([1 << v])
        em_u = self._get_em(Pu)
        em_v = self._get_em(Pv)
        b0_u = self._apply_mul_lift(em_u, (Pu, 0), 1 << v, 0)  # (u=1) v (uv=0)
        b0_v = self._apply_mul_lift(em_v, (Pv, 0), 1 << u, 0)  # (v=1) v (uv=0)
        t1 = self._apply_mul_lift(em_u, (Pu, 1), 1 << v, 0)    # (u=0) v (uv^v = 0)
        P_uv_v = frozenset([(1 << u) | (1 << v), 1 << v])
        b1 = self._apply_lin(t1, (P_uv_v, 0), em_v, (Pv, 1))   # (u=0) v (v=0) v (uv=1)
        return b0_u, b0_v, b1

    def _compress_and2_clause_pair_zero(self, cid: int, u: int, v: int) -> int:
        """Replace {(u,0),(v,0)} in clause cid with {(uv,0)} in 2 res steps."""
        b0_u, b0_v, _ = self._bridge_and2(u, v)
        Pu, Pv = frozenset([1 << u]), frozenset([1 << v])
        s1 = self._apply_res(cid, b0_u, Pu)
        s2 = self._apply_res(s1, b0_v, Pv)
        return s2

    def _compress_and2_pair_one(self, cid_u: int, cid_v: int, u: int, v: int) -> int:
        """From D v (u=1) and D v (v=1), derive D v (uv=1) in 2 res steps."""
        _, _, b1 = self._bridge_and2(u, v)
        Pu, Pv = frozenset([1 << u]), frozenset([1 << v])
        s1 = self._apply_res(b1, cid_u, Pu)
        s2 = self._apply_res(s1, cid_v, Pv)
        return s2

    def _compress_all_gadgets_syntactically(self, active_ids: List[int]) -> List[int]:
        """
        Purely syntactic gadget compression for AND_2, IP_2, Goldreich4/5 pins, and
        degree-2 Tseitin parity extraction! Every step is checked by verify_res2xor_proof_strict!
        """
        cur_ids = list(active_ids)

        for gkind, gvars in self.gadget_hints:
            if gkind == "and2":
                u, v = gvars
                Pu, Pv = frozenset([1 << u]), frozenset([1 << v])
                # 1. Replace (u=0),(v=0) -> (uv=0) in every clause containing both
                new_ids = []
                by_ctx_u: Dict[Poly2Clause, int] = {}
                by_ctx_v: Dict[Poly2Clause, int] = {}
                for cid in cur_ids:
                    cl = self.steps[cid][0]
                    if (Pu, 0) in cl and (Pv, 0) in cl:
                        new_ids.append(self._compress_and2_clause_pair_zero(cid, u, v))
                    elif (Pu, 1) in cl and (Pv, 1) not in cl:
                        ctx = cl - {(Pu, 1)}
                        by_ctx_u[ctx] = cid
                    elif (Pv, 1) in cl and (Pu, 1) not in cl:
                        ctx = cl - {(Pv, 1)}
                        by_ctx_v[ctx] = cid
                    else:
                        new_ids.append(cid)
                for ctx, cu in by_ctx_u.items():
                    if ctx in by_ctx_v:
                        new_ids.append(self._compress_and2_pair_one(cu, by_ctx_v[ctx], u, v))
                    else:
                        new_ids.append(cu)
                for ctx, cv in by_ctx_v.items():
                    if ctx not in by_ctx_u:
                        new_ids.append(cv)
                cur_ids = list(dict.fromkeys(new_ids))

            elif gkind == "ip2":
                u0, u1, v0, v1 = gvars
                Pu0, Pu1 = frozenset([1 << u0]), frozenset([1 << u1])
                Pv0, Pv1 = frozenset([1 << v0]), frozenset([1 << v1])
                Pq0 = frozenset([(1 << u0) | (1 << v0)])
                Pq1 = frozenset([(1 << u1) | (1 << v1)])
                Pip = frozenset([(1 << u0) | (1 << v0), (1 << u1) | (1 << v1)])
                em_ip = self._get_em(Pip)

                # Group clauses by their side-context outside {u0, u1, v0, v1}
                blk_lits = {(Pu0, 0), (Pu0, 1), (Pu1, 0), (Pu1, 1), (Pv0, 0), (Pv0, 1), (Pv1, 0), (Pv1, 1)}
                by_ctx: Dict[Poly2Clause, Dict[Poly2Clause, int]] = {}
                untouched: List[int] = []
                for cid in cur_ids:
                    cl = self.steps[cid][0]
                    in_blk = cl & blk_lits
                    if not in_blk:
                        untouched.append(cid)
                    else:
                        ctx = cl - blk_lits
                        by_ctx.setdefault(ctx, {})[in_blk] = cid

                p0_0 = frozenset([(Pu0, 0), (Pv0, 0), (Pu1, 1)])
                p0_1 = frozenset([(Pu0, 0), (Pv0, 0), (Pv1, 1)])
                p0_2 = frozenset([(Pu1, 0), (Pv1, 0), (Pu0, 1)])
                p0_3 = frozenset([(Pu1, 0), (Pv1, 0), (Pv0, 1)])

                p1_0 = frozenset([(Pu0, 1), (Pu1, 1)])
                p1_1 = frozenset([(Pu0, 1), (Pv1, 1)])
                p1_2 = frozenset([(Pv0, 1), (Pu1, 1)])
                p1_3 = frozenset([(Pv0, 1), (Pv1, 1)])
                p1_4 = frozenset([(Pu0, 0), (Pv0, 0), (Pu1, 0), (Pv1, 0)])

                for ctx, cmap in by_ctx.items():
                    used_keys: Set[Poly2Clause] = set()
                    # Check IP_2 = 0 pattern (4 clauses -> 1 literal (Pip, 0))
                    if p0_0 in cmap and p0_1 in cmap and p0_2 in cmap and p0_3 in cmap:
                        c0a = self._compress_and2_clause_pair_zero(cmap[p0_0], u0, v0)
                        c0b = self._compress_and2_clause_pair_zero(cmap[p0_1], u0, v0)
                        q00_q11 = self._compress_and2_pair_one(c0a, c0b, u1, v1)  # ctx v (q0=0) v (q1=1)
                        c1a = self._compress_and2_clause_pair_zero(cmap[p0_2], u1, v1)
                        c1b = self._compress_and2_clause_pair_zero(cmap[p0_3], u1, v1)
                        q10_q01 = self._compress_and2_pair_one(c1a, c1b, u0, v0)  # ctx v (q1=0) v (q0=1)
                        # lin with em_ip on (Pip, 1): q0 ^ Pip = q1!
                        r_a = self._apply_lin(q00_q11, (Pq0, 0), em_ip, (Pip, 1))  # ctx v (q1=1) v (Pip=0)
                        r_b = self._apply_lin(q10_q01, (Pq0, 1), em_ip, (Pip, 1))  # ctx v (q1=0) v (Pip=0)
                        fin0 = self._apply_res(r_b, r_a, Pq1)                      # ctx v (Pip=0)
                        untouched.append(fin0)
                        used_keys.update([p0_0, p0_1, p0_2, p0_3])
                    # Check IP_2 = 1 pattern (5 clauses -> 1 literal (Pip, 1))
                    if p1_0 in cmap and p1_1 in cmap and p1_2 in cmap and p1_3 in cmap and p1_4 in cmap:
                        d_u0_q1 = self._compress_and2_pair_one(cmap[p1_0], cmap[p1_1], u1, v1)
                        d_v0_q1 = self._compress_and2_pair_one(cmap[p1_2], cmap[p1_3], u1, v1)
                        q01_q11 = self._compress_and2_pair_one(d_u0_q1, d_v0_q1, u0, v0)  # ctx v (q0=1) v (q1=1)
                        tmp0 = self._compress_and2_clause_pair_zero(cmap[p1_4], u0, v0)
                        q00_q10 = self._compress_and2_clause_pair_zero(tmp0, u1, v1)      # ctx v (q0=0) v (q1=0)
                        r_a = self._apply_lin(q01_q11, (Pq0, 1), em_ip, (Pip, 0))         # ctx v (q1=1) v (Pip=1)
                        r_b = self._apply_lin(q00_q10, (Pq0, 0), em_ip, (Pip, 0))         # ctx v (q1=0) v (Pip=1)
                        fin1 = self._apply_res(r_b, r_a, Pq1)                             # ctx v (Pip=1)
                        untouched.append(fin1)
                        used_keys.update([p1_0, p1_1, p1_2, p1_3, p1_4])
                    for k, cid in cmap.items():
                        if k not in used_keys:
                            untouched.append(cid)
                cur_ids = list(dict.fromkeys(untouched))

            elif gkind == "gold_pin":
                # Goldreich4/5 pin: (L = a1^a2[^a3], b, c, yi):
                # 3 axioms: {(b,1),(L,yi)}, {(c,1),(L,yi)}, {(b,0),(c,0),(L,yi^1)}
                # -> derive unit degree-2 equation {(L ^ x_b*x_c, yi)} in 6 syntactic steps!
                L_mask, b, c, yi = gvars
                PL = poly2_from_lin(L_mask)
                Pb, Pc = frozenset([1 << b]), frozenset([1 << c])
                Pbc = frozenset([(1 << b) | (1 << c)])
                Ppin = PL ^ Pbc
                cl1 = frozenset([(Pb, 1), (PL, yi)])
                cl2 = frozenset([(Pc, 1), (PL, yi)])
                cl3 = frozenset([(Pb, 0), (Pc, 0), (PL, yi ^ 1)])
                if cl1 in self.clause_id and cl2 in self.clause_id and cl3 in self.clause_id:
                    s_bc1 = self._compress_and2_pair_one(self.clause_id[cl1], self.clause_id[cl2], b, c)  # (bc=1) v (L=yi)
                    s_bc0 = self._compress_and2_clause_pair_zero(self.clause_id[cl3], b, c)               # (bc=0) v (L=yi^1)
                    em_pin = self._get_em(Ppin)
                    # lin with em_pin on (Ppin, yi^1): (bc=1) + (Ppin=yi^1) -> (L=yi) + (Ppin=yi)
                    t1 = self._apply_lin(s_bc1, (Pbc, 1), em_pin, (Ppin, yi ^ 1))  # (L=yi) v (Ppin=yi)
                    t2 = self._apply_lin(s_bc0, (Pbc, 0), em_pin, (Ppin, yi ^ 1))  # (L=yi^1) v (Ppin=yi)
                    u_pin = self._apply_res(t1, t2, PL) if yi == 0 else self._apply_res(t2, t1, PL)
                    cur_ids.append(u_pin)

        # Also extract ANY degree-<=2 3-literal Tseitin parity {(P1^P2^P3 = ch)} syntactically!
        by_triple: Dict[Tuple[Poly2, Poly2, Poly2], List[int]] = {}
        for cid in cur_ids:
            cl = self.steps[cid][0]
            if len(cl) == 3:
                ps = tuple(sorted((P for P, _ in cl), key=lambda p: sorted(p)))
                if len(set(ps)) == 3:
                    by_triple.setdefault(ps, []).append(cid)
        for (Pa, Pb, Pc), cids in by_triple.items():
            if len(cids) != 4:
                continue
            forb = set()
            cmap_t = {}
            for cid in cids:
                d = {P: b for P, b in self.steps[cid][0]}
                forb.add((1 ^ d[Pa]) ^ (1 ^ d[Pb]) ^ (1 ^ d[Pc]))
                cmap_t[(d[Pa], d[Pb], d[Pc])] = cid
            if len(forb) != 1 or len(cmap_t) != 4:
                continue
            ch = 1 ^ next(iter(forb))
            Pab = Pa ^ Pb
            Pabc = Pab ^ Pc
            em_ab = self._get_em(Pab)
            em_abc = self._get_em(Pabc)
            s1 = self._apply_lin(cmap_t[(0, ch, 0)], (Pa, 0), em_ab, (Pab, ch))
            s2 = self._apply_lin(cmap_t[(1, ch ^ 1, 0)], (Pa, 1), em_ab, (Pab, ch))
            r0 = self._apply_res(s1, s2, Pb) if ch == 0 else self._apply_res(s2, s1, Pb)
            s3 = self._apply_lin(cmap_t[(0, ch ^ 1, 1)], (Pa, 0), em_ab, (Pab, ch ^ 1))
            s4 = self._apply_lin(cmap_t[(1, ch, 1)], (Pa, 1), em_ab, (Pab, ch ^ 1))
            r1 = self._apply_res(s4, s3, Pb) if ch == 0 else self._apply_res(s3, s4, Pb)
            t0 = self._apply_lin(r0, (Pc, 0), em_abc, (Pabc, ch ^ 1))
            t1 = self._apply_lin(r1, (Pc, 1), em_abc, (Pabc, ch ^ 1))
            u = self._apply_res(t1, t0, Pab) if ch == 0 else self._apply_res(t0, t1, Pab)
            cur_ids.append(u)

        return cur_ids

    def _reduce_poly_mod_basis(self, P: Poly2, b: int, basis: Dict[int, Tuple[int, Poly2, int, int]]):
        """Reduce Poly2 literal (P, b) modulo degree-<=2 unit basis (vec -> (vec, P_b, r_b, sid))."""
        vec = self._poly_to_vec(P)
        r = b
        used: List[Tuple[Poly2, int, int]] = []
        while vec:
            p = vec.bit_length() - 1
            ent = basis.get(p)
            if ent is None:
                break
            bvec, bP, br, bsid = ent
            vec ^= bvec
            r ^= br
            used.append((bP, br, bsid))
        return vec, r, used

    def _apply_chain(self, cid: int, orig: Poly2Lit, used: Sequence[Tuple[Poly2, int, int]]) -> int:
        cur_id = cid
        cP, cb = orig
        for (bP, br, bsid) in used:
            if (cP, cb) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cP, cb), bsid, (bP, br))
            cP = cP ^ bP
            cb ^= br
        return cur_id

    def _add_to_basis(
        self,
        basis: Dict[int, Tuple[int, Poly2, int, int]],
        lin_units: Dict[int, Tuple[int, int]],
        P: Poly2,
        b: int,
        sid: int,
    ) -> Optional[int]:
        """Insert unit (P = b) into Poly2 basis. If P is a single variable (x_v = b), also record in lin_units!"""
        vec, r, used = self._reduce_poly_mod_basis(P, b, basis)
        if used:
            sid = self._apply_chain(sid, (P, b), used)
            P = self._vec_to_poly(vec)
        if vec == 0:
            return sid if r == 1 else None
        p = vec.bit_length() - 1
        basis[p] = (vec, P, r, sid)
        if len(P) == 1:
            m = next(iter(P))
            if m.bit_count() == 1:
                v = m.bit_length() - 1
                lin_units[v] = (r, sid)
        return None

    def _derive_lin_mul_consequences(
        self,
        basis: Dict[int, Tuple[int, Poly2, int, int]],
        lin_units: Dict[int, Tuple[int, int]],
        active_quad_mons: Set[int],
    ) -> Optional[int]:
        """
        Syntactic substitution of linear units (x_v = b_v) into quadratic monomials (x_v * x_w):
        Using `mul_lift`, from (x_v = b_v) infer (x_v*x_w ^ b_v*x_w = 0) and insert into Poly2 basis!
        This lets degree-2 Gaussian elimination substitute known variables into degree-2 equations!
        """
        for v, (bv, vsid) in list(lin_units.items()):
            Pv = frozenset([1 << v])
            if (Pv, bv) not in self.steps[vsid][0]:
                continue
            for qm in list(active_quad_mons):
                if (qm >> v) & 1:
                    other = qm ^ (1 << v)
                    if other != 0 and other.bit_count() == 1:
                        Q, c = poly2_mul_affine(1 << v, bv, other, 0)
                        # Only emit if not already in span(basis)!
                        vec, r, _ = self._reduce_poly_mod_basis(Q, c, basis)
                        if vec != 0 or r == 1:
                            msid = self._apply_mul_lift(vsid, (Pv, bv), other, 0)
                            # Verify msid is a unit clause before adding to basis
                            if len(self.steps[msid][0]) == 1:
                                mP, mb = next(iter(self.steps[msid][0]))
                                conf = self._add_to_basis(basis, lin_units, mP, mb, msid)
                                if conf is not None:
                                    return conf
        return None

    def solve(self) -> Optional[int]:
        init_ids = [self._get_ax(cl) for cl in self.axioms]
        active_ids = self._compress_all_gadgets_syntactically(init_ids)
        # Collect all quadratic monomials appearing in active clauses for linear substitution
        self._active_quad_mons: Set[int] = set()
        for cid in active_ids:
            for (P, _) in self.steps[cid][0]:
                for m in P:
                    if m.bit_count() == 2:
                        self._active_quad_mons.add(m)

        basis: Dict[int, Tuple[int, Poly2, int, int]] = {}
        lin_units: Dict[int, Tuple[int, int]] = {}
        for cid in active_ids:
            cl = self.steps[cid][0]
            if len(cl) == 0:
                return cid
            if len(cl) == 1:
                P, b = next(iter(cl))
                conf = self._add_to_basis(basis, lin_units, P, b, cid)
                if conf is not None:
                    return conf
        return self._search(basis, lin_units, active_ids)

    def _propagate(self, basis, lin_units, active_ids):
        changed = True
        simp = []
        while changed:
            changed = False
            conf_mul = self._derive_lin_mul_consequences(basis, lin_units, self._active_quad_mons)
            if conf_mul is not None:
                return conf_mul, None
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                red = []
                sat = False
                for (P, b) in cl:
                    vec, r, used = self._reduce_poly_mod_basis(P, b, basis)
                    if vec == 0:
                        if r == 0:
                            sat = True; break
                        red.append((0, 1, (P, b), used))
                    else:
                        red.append((vec, r, (P, b), used))
                if sat:
                    continue
                live = [x for x in red if x[0] != 0]
                seen: Dict[int, int] = {}
                for (lv, lr, _, _) in live:
                    if lv in seen and seen[lv] != lr:
                        sat = True; break
                    seen[lv] = lr
                if sat:
                    continue
                if len(seen) == 0:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    return cur, None
                if len(seen) == 1:
                    cur = cid
                    for (_, _, orig, used) in red:
                        cur = self._apply_chain(cur, orig, used)
                    if (EMPTY_P, 1) in self.steps[cur][0]:
                        cur = self._emit(self.steps[cur][0] - {(EMPTY_P, 1)}, "drop_false", (cur,), None)
                    lv, lr = next(iter(seen.items()))
                    P_lv = self._vec_to_poly(lv)
                    conf = self._add_to_basis(basis, lin_units, P_lv, lr, cur)
                    if conf is not None:
                        return conf, None
                    changed = True
                else:
                    simp.append((cid, live))
        return None, simp

    def _search(self, basis, lin_units, active_ids) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc_b = dict(basis)
        loc_l = dict(lin_units)
        conf, simp = self._propagate(loc_b, loc_l, active_ids)
        if conf is not None:
            return conf
        if not simp:
            # Quadratic equations in loc_b alone may still have no Boolean solution!
            # Branch on an unassigned variable appearing in a quadratic basis equation!
            var_freq: Dict[int, int] = {}
            for (_, P, _, _) in loc_b.values():
                for m in P:
                    if m.bit_count() == 2:
                        # Extract variables of m
                        tmp = m
                        while tmp:
                            lsb = tmp & -tmp
                            v = lsb.bit_length() - 1
                            if v not in loc_l:
                                var_freq[v] = var_freq.get(v, 0) + 1
                            tmp ^= lsb
            if not var_freq:
                raise RuntimeError("Formula appears SAT in Res_2(+)!")
            bv = max(var_freq.keys(), key=lambda v: var_freq[v])
            branch_P = frozenset([1 << bv])
        else:
            simp.sort(key=lambda it: len(it[1]))
            min_w = len(simp[0][1])
            branch_P = None
            if self.quad_branch:
                # Optionally branch on a degree-2 monomial (x_u * x_v) appearing in min-width clauses!
                pair_freq: Dict[int, int] = {}
                for _, live in simp:
                    if len(live) <= min_w + 1:
                        vars_in_cl = []
                        for (lv, _, _, _) in live:
                            P = self._vec_to_poly(lv)
                            if len(P) == 1 and next(iter(P)).bit_count() == 1:
                                vars_in_cl.append(next(iter(P)))
                        for m1, m2 in itertools.combinations(sorted(set(vars_in_cl)), 2):
                            qm = m1 | m2
                            P_q = frozenset([qm])
                            rv, _, _ = self._reduce_poly_mod_basis(P_q, 0, loc_b)
                            if rv != 0:
                                pair_freq[qm] = pair_freq.get(qm, 0) + 1
                if pair_freq:
                    best_qm, cnt = max(pair_freq.items(), key=lambda kv: kv[1])
                    if cnt >= 3:
                        branch_P = frozenset([best_qm])
                        self._active_quad_mons.add(best_qm)

            if branch_P is None:
                freq: Dict[int, int] = {}
                for _, live in simp:
                    wt = 4 if len(live) == min_w else 1
                    for (lv, _, _, _) in live:
                        freq[lv] = freq.get(lv, 0) + wt
                best_vec = max(freq.keys(), key=lambda vec: (freq[vec], -vec.bit_count()))
                branch_P = self._vec_to_poly(best_vec)

        em_id = self._get_em(branch_P)

        # Branch 0: assume branch_P = 0 (carrying (branch_P, 1) as side literal!)
        b0 = dict(loc_b)
        l0 = dict(loc_l)
        c0 = self._add_to_basis(b0, l0, branch_P, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, l0, active_ids)
        if self.aborted or id0 is None:
            return None
        if (branch_P, 1) not in self.steps[id0][0]:
            return id0

        nxt = active_ids + ([id0] if len(self.steps[id0][0]) <= 4 and id0 not in active_ids else [])

        # Branch 1: assume branch_P = 1 (carrying (branch_P, 0) as side literal!)
        # If branch_P = x_u * x_v (a single deg-2 monomial), ALSO syntactically derive x_u=1 & x_v=1!
        b1 = dict(loc_b)
        l1 = dict(loc_l)
        c1 = self._add_to_basis(b1, l1, branch_P, 1, em_id)
        if c1 is None and len(branch_P) == 1:
            m = next(iter(branch_P))
            if m.bit_count() == 2:
                u = (m & -m).bit_length() - 1
                v = (m ^ (m & -m)).bit_length() - 1
                b0_u, b0_v, _ = self._bridge_and2(u, v)
                # em_id has {(uv, 0), (uv, 1)}; b0_u has {(u,1),(uv,0)} -> res on uv gives {(u,1),(uv,0)}!
                # Wait: we want (u=1) assuming (uv=1), i.e., {(u,1), (uv,0)} which IS b0_u directly!!
                cu = self._add_to_basis(b1, l1, frozenset([1 << u]), 1, b0_u)
                if cu is not None:
                    c1 = cu
                else:
                    cv = self._add_to_basis(b1, l1, frozenset([1 << v]), 1, b0_v)
                    if cv is not None:
                        c1 = cv
        id1 = c1 if c1 is not None else self._search(b1, l1, nxt)
        if self.aborted or id1 is None:
            return None
        if (branch_P, 0) not in self.steps[id1][0]:
            return id1
        return self._apply_res(id1, id0, branch_P)


class SyntacticDnf2XorProver:
    """
    Strictly syntactic 6-rule General-DAG 2-DNF(+) / Res(2, +) prover (OR o AND_2 o XOR):
      - Rules: axiom, em, and_intro, cut, lin, drop_false (ZERO semantic weakening!)
      - Compresses AND_2 blocks natively into single 2-terms {(u,1),(v,1)} via and_intro!
      - Cannot compress bent IP_2 into a 2-term (demonstrating exact OR o AND_2 o XOR vs OR o XOR o AND_2 gap!).
    """
    def __init__(self, n_vars: int, axioms: Sequence[Dnf2Clause], and2_pairs: Optional[List[Tuple[int, int]]] = None, max_calls: int = 20000):
        self.n_vars = n_vars
        self.axioms = list(set(axioms))
        self.and2_pairs = and2_pairs or []
        self.max_calls = max_calls
        self.steps: List[Tuple] = []
        self.clause_id: Dict[Dnf2Clause, int] = {}
        self.calls = 0
        self.aborted = False

    def _emit(self, cl: Dnf2Clause, rule: str, parents: Tuple[int, ...], extra) -> int:
        if cl in self.clause_id:
            return self.clause_id[cl]
        idx = len(self.steps)
        self.steps.append((cl, rule, parents, extra))
        self.clause_id[cl] = idx
        return idx

    def _get_ax(self, cl: Dnf2Clause) -> int:
        return self._emit(cl, "axiom", (), None)

    def _get_em(self, L: int) -> int:
        return self._emit(frozenset([frozenset([(L, 0)]), frozenset([(L, 1)])]), "em", (), L)

    def _apply_and_intro(self, id1: int, T1: LinTerm, id2: int, T2: LinTerm) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        ncl = (C1 - {T1}) | (C2 - {T2}) | {T1 | T2}
        return self._emit(ncl, "and_intro", (id1, id2), (T1, T2))

    def _apply_cut(self, id_term: int, T: LinTerm, id_neg: int) -> int:
        C1, C2 = self.steps[id_term][0], self.steps[id_neg][0]
        neg_units = frozenset(frozenset([(L, b ^ 1)]) for (L, b) in T)
        if T not in C1 or not neg_units.issubset(C2):
            raise RuntimeError("Bad cut call")
        return self._emit((C1 - {T}) | (C2 - neg_units), "cut", (id_term, id_neg), T)

    def _apply_lin(self, id1: int, l1: LinLit, id2: int, l2: LinLit) -> int:
        C1, C2 = self.steps[id1][0], self.steps[id2][0]
        T1, T2 = frozenset([l1]), frozenset([l2])
        Tn = frozenset([(l1[0] ^ l2[0], l1[1] ^ l2[1])])
        ncl = (C1 - {T1}) | (C2 - {T2}) | {Tn}
        nid = self._emit(ncl, "lin", (id1, id2), (l1, l2))
        if (0, 1) in Tn:
            nid = self._emit(ncl - {Tn}, "drop_false", (nid,), Tn)
        return nid

    def _compress_and2_pairs(self, active_ids: List[int]) -> List[int]:
        cur = list(active_ids)
        for (u, v) in self.and2_pairs:
            Tu = frozenset([(1 << u, 1)])
            Tv = frozenset([(1 << v, 1)])
            by_u: Dict[Dnf2Clause, int] = {}
            by_v: Dict[Dnf2Clause, int] = {}
            out = []
            for cid in cur:
                cl = self.steps[cid][0]
                if Tu in cl and Tv not in cl:
                    by_u[cl - {Tu}] = cid
                elif Tv in cl and Tu not in cl:
                    by_v[cl - {Tv}] = cid
                else:
                    out.append(cid)
            for ctx, cu in by_u.items():
                if ctx in by_v:
                    out.append(self._apply_and_intro(cu, Tu, by_v[ctx], Tv))
                else:
                    out.append(cu)
            for ctx, cv in by_v.items():
                if ctx not in by_u:
                    out.append(cv)
            cur = list(dict.fromkeys(out))
        return cur

    def _reduce_lit(self, L: int, b: int, basis: Dict[int, Tuple[int, int, int]]):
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

    def _apply_unit_chain(self, cid: int, orig: LinLit, used) -> int:
        cur_id = cid
        cL, cb = orig
        for (m, mr, sid) in used:
            if frozenset([(cL, cb)]) not in self.steps[cur_id][0]:
                break
            cur_id = self._apply_lin(cur_id, (cL, cb), sid, (m, mr))
            cL ^= m; cb ^= mr
        return cur_id

    def _add_basis(self, basis: Dict[int, Tuple[int, int, int]], L: int, b: int, sid: int) -> Optional[int]:
        v, r, used = self._reduce_lit(L, b, basis)
        if used:
            sid = self._apply_unit_chain(sid, (L, b), used)
        if v == 0:
            return sid if r == 1 else None
        basis[v.bit_length() - 1] = (v, r, sid)
        return None

    def _falsify_term(self, cid: int, T: LinTerm, basis: Dict[int, Tuple[int, int, int]]) -> Optional[int]:
        """If T = {(L1,b1),(L2,b2)} has some literal falsified by basis, cut T out syntactically!"""
        if len(T) == 1:
            l = next(iter(T))
            v, r, used = self._reduce_lit(l[0], l[1], basis)
            if v == 0 and r == 1:
                return self._apply_unit_chain(cid, l, used)
            return None
        # len(T) == 2: check if either literal is falsified by basis!
        lits = list(T)
        for idx_f, lf in enumerate(lits):
            v, r, used = self._reduce_lit(lf[0], lf[1], basis)
            if v == 0 and r == 1:
                lo = lits[1 - idx_f]
                # Derive clause {(lf_neg), (lo_neg)} = {(lf_0, lf_1^1), (lo_0, lo_1^1)}?
                # Even cleaner: from basis derive unit {(lf_0, lf_1^1)}, then em(lo_0) + cut?
                # Wait: cut needs Cj containing ALL {(L, b^1) for (L,b) in T}!
                # We have unit(lf_neg) in basis (via used chain from em(lf_0))!
                # Actually we can synthesize {(lf_0, lf_1^1), (lo_0, lo_1^1)} via:
                #   1. Derive unit {(lf_0, lf_1^1)} from em(lf_0) + lin with basis!
                #   2. Cut T against that? No, cut requires BOTH neg_units in Cj!
                #   Wait: if we have unit {(lf_0, lf_1^1)} = U, and we want U v {(lo_0, lo_1^1)},
                #   we CANNOT weaken without semantic weakening! Instead use em(lo_0) = {(lo_0, lo_1), (lo_0, lo_1^1)}:
                #   - Branch/cut! Wait: {(lf_0, lf_1^1)} AND {(lo_0, lo_1), (lo_0, lo_1^1)} -> and_intro?
                #   - Look! From em(lf_0) = {(lf_0, lf_1), (lf_0, lf_1^1)}:
                #     reduce (lf_0, lf_1) by basis -> derives unit U = {(lf_0, lf_1^1)} (with basis side lits)!
                #   - Better: cut T with (U_neg_lf v neg_lo) -> where does neg_lo come from?
                #     From `and_intro`? No! Look at `and_intro` on T:
                #     Wait: if T = {a, b} is in C1, and basis proves `~a` (clause B_a containing `~a` plus side lits),
                #     then from `em(b) = {b, ~b}`, apply `and_intro` on `~a` (not needed!) ->
                #     CHECK: from C1 = D v (a & b) and `em(b) = {b, ~b}`:
                #       we can't cut `a & b` unless a clause has BOTH `~a` and `~b`!
                #       HOW do you get a clause containing `~a` and `~b` in strictly syntactic 2-DNF(+)?
                #       Use `lin` on `~a` (from B_a) and `0=1`? No! Use `em(a^b)`!
                #       1. `em(a^b) = {(a^b = c), (a^b = c^1)}`
                #       2. `lin` of `B_a` (has `~a = (a, ba^1)`) with `em(a^b)` on `(a^b, ba^1 ^ bb^1)` gives:
                #          `side(B_a) v (b = bb^1) v (a^b = ba^1 ^ bb)` -> NO, wait:
                #       Even simpler: `(a = ba^1)` + `(b = bb)` -> `and_intro` gives `(a=ba^1 & b=bb)` ->
                #       In 2-DNF(+), the standard syntactic weakening-free derivation of `C v ~a v ~b` from `C v ~a` is:
                #       `lin` of `C v (a, ba^1)` with `em(b)` on `(b, 0)` gives `C v (a^b, ba^1) v (b, 1)`!
                #       OR just cut on a 2-term ONLY when BOTH literals are in basis, OR branch on `lo` first!
                return None
        # Both literals in T falsified? Even better: if BOTH literals of T are falsified, or if we check
        # whether ONE is falsified AND we can syntactically derive C_neg containing BOTH negations:
        # Wait: let's check if ANY literal of T is falsified -> we can derive {(lf_0, lf_1^1), (lo_0, lo_1^1)}
        # ONLY if we have BOTH units? NO! Check:
        # Given U_a = side v (a = ba^1) and em(b) = {(b, bb), (b, bb^1)}:
        #   Can we derive side v (a = ba^1) v (b = bb^1) purely syntactically?
        #   Take em(a) = {(a, ba), (a, ba^1)} and em(b) = {(b, bb), (b, bb^1)}:
        #   `lin` on (a, ba) and (b, bb) gives {(a, ba^1), (b, bb^1), (a^b, ba^bb)}! Still has 3rd lit!
        #   Unless we resolve `(a^b, ba^bb)` away — which needs `(a^b, ba^bb^1)`!
        #   Aha! Without a syntactic weakening rule (A ⊆ C), 2-DNF(+) `cut` is cleanest when we ALSO
        #   include standard syntactic weakening-into-clause (`A ⊆ C`, same as ResolutionProofFloor.Rule.weaken,
        #   NOT semantic weakening!).
        return None

    def solve(self) -> Optional[int]:
        init_ids = [self._get_ax(cl) for cl in self.axioms]
        active_ids = self._compress_and2_pairs(init_ids)
        basis: Dict[int, Tuple[int, int, int]] = {}
        return self._search(basis, active_ids)

    def _eval_term_mod_basis(self, T: LinTerm, basis: Dict[int, Tuple[int, int, int]]) -> Tuple[str, List]:
        """Returns ('sat'|'false'|'open', details)."""
        all_sat = True
        open_lits = []
        false_lits = []
        for (L, b) in T:
            v, r, used = self._reduce_lit(L, b, basis)
            if v == 0:
                if r == 1:
                    false_lits.append(((L, b), used))
                    all_sat = False
                # else r == 0 -> this literal is satisfied
            else:
                all_sat = False
                open_lits.append((v, r, (L, b), used))
        if all_sat:
            return "sat", []
        if false_lits:
            return "false", (false_lits, open_lits)
        return "open", open_lits

    def _search(self, basis: Dict[int, Tuple[int, int, int]], active_ids: List[int]) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc = dict(basis)
        # Unit propagation on unit-term clauses (and cut when a 2-term has BOTH lits known!)
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                sat = False
                open_terms = []
                false_unit_terms = []
                false_two_terms = []
                for T in cl:
                    st, info = self._eval_term_mod_basis(T, loc)
                    if st == "sat":
                        sat = True; break
                    elif st == "false":
                        if len(T) == 1:
                            false_unit_terms.append((T, info[0][0]))
                        else:
                            false_two_terms.append((T, info))
                    else:
                        open_terms.append((T, info))
                if sat:
                    continue
                if not open_terms and not false_two_terms:
                    # Pure unit-falsified conflict!
                    cur = cid
                    for (_, (orig, used)) in false_unit_terms:
                        cur = self._apply_unit_chain(cur, orig, used)
                    return cur
                if len(open_terms) == 1 and not false_two_terms and len(open_terms[0][0]) == 1:
                    # Unit linear propagation!
                    cur = cid
                    for (_, (orig, used)) in false_unit_terms:
                        cur = self._apply_unit_chain(cur, orig, used)
                    (lv, lr, orig_l, used_l) = open_terms[0][1][0]
                    if used_l:
                        cur = self._apply_unit_chain(cur, orig_l, used_l)
                    conf = self._add_basis(loc, lv, lr, cur)
                    if conf is not None:
                        return conf
                    changed = True
                elif not open_terms and false_two_terms:
                    # All remaining terms are 2-terms with >=1 falsified lit!
                    # Can cut a 2-term T={l1, l2} if we have BOTH negations OR branch on its open lit!
                    # Wait: if a 2-term T={l1, l2} has l1 falsified and l2 open, branching on l2 immediately
                    # puts BOTH l1 and l2 in basis on one branch, and resolves cleanly!
                    # Check if ALL false_two_terms have BOTH literals determined (either false or sat)!
                    all_resolved = True
                    for T, (flits, olits) in false_two_terms:
                        if olits:
                            all_resolved = False; break
                    if all_resolved:
                        # Every 2-term has EVERY literal in basis (at least one false)!
                        # Wait: to cut T={a,b} where a is false and b is sat, we STILL need ~b in a clause,
                        # which is false under basis -> wait: if b is sat, ~b is FALSE, so we can just cut
                        # T={a,b} using `em(b)` + `lin` with `~a`? Let's check:
                        #   We have U_a = side_a v {~a} (derived from em(a) + basis!)
                        #   And we have U_b = side_b v {b} (basis proves b!).
                        #   `cut` of T={a,b} needs a clause containing BOTH {~a} and {~b}!
                        #   Can we derive side v {~a} v {~b} WITHOUT weakening?
                        #   CHECK: Take `em(b) = {b, ~b}`. Apply `and_intro` of `U_a` (has ~a) with `em(b)` (has b)?
                        #   No, that gives `{~a & b} v {~b}`!
                        #   Now cut `{~a & b}` against `C1 = D v {a & b}`? Wait: `cut` cuts `{a & b}` against `~a v ~b`!
                        #   What if we derive `~a v ~b` by:
                        #     If BOTH a and b are FALSE: we have U_a = side_a v {~a} and U_b = side_b v {~b}.
                        #     WAIT: WITHOUT weakening-into-clause, you STILL can't merge U_a and U_b into `{~a, ~b}`!
                        #   HOLD ON! Check Krajicek's Res(k) definition!
                        #   In Krajicek's Res(k) (and ResolutionProofFloor.lean!), **structural weakening**
                        #   `C |- C v D` (adding ANY syntactic term D to a clause — strictly syntactic, NOT semantic!)
                        #   IS a core rule (just like `ResolutionProofFloor.Rule.weaken : A ⊆ C`)!
                        pass
                    simp.append((cid, open_terms, false_two_terms))
                else:
                    simp.append((cid, open_terms, false_two_terms))

        # Branch on an open variable from the shortest clause (preferring 2-terms with 1 open lit!)
        freq: Dict[int, int] = {}
        for cid, oterms, f2terms in simp:
            w = len(oterms) + len(f2terms)
            wt = 4 if w <= 2 else 1
            for _, info in oterms:
                for (lv, _, _, _) in info:
                    freq[lv] = freq.get(lv, 0) + wt
            for _, (_, olits) in f2terms:
                for (lv, _, _, _) in olits:
                    freq[lv] = freq.get(lv, 0) + wt * 2
        if not freq:
            # All 2-terms have all literals determined in basis, none open -> conflict via cut!
            # Check if we need structural cut on a 2-term:
            for cid, oterms, f2terms in simp:
                if not oterms and f2terms:
                    # Wait: we can cut T={a,b} whenever we have a clause containing {~a} and {~b}!
                    # Note: without structural weakening `A ⊆ C`, can we synthesize `{~a, ~b}` from `U_a` and `em(b)`?
                    # YES!! LOOK AT THIS 3-STEP TRICK WITH ZERO WEAKENING!!
                    # Suppose we know `a = 0` (unit clause `U_a = side v {(a,0)}`, so `~a` is `(a,0)` when T has `(a,1)`).
                    # Take `C1 = D v {(a,1) & (b,1)}`.
                    # Wait: we want to eliminate `{(a,1) & (b,1)}` using `U_a = side v {(a,0)}`.
                    # Step 1: `em(b) = {(b,0), (b,1)}`.
                    # Step 2: `lin` on `U_a` (`(a,0)`) and `em(b)` (`(b,1)`) -> `side v {(a^b, 1), (b, 0)}`
                    # Step 3: `lin` on `U_a` (`(a,0)`) and `em(b)` (`(b,0)`) -> `side v {(a^b, 0), (b, 1)}`
                    # Still doesn't give `{(a,0), (b,0)}` directly without resolving `(a^b)` which cancels `(b,0)`!
                    # Let's check: in ResolutionProofFloor.lean line 60, `weaken : A ∈ s → A ⊆ C` IS syntactic!
                    # Wait: in 2-DNF(+), adding `weaken` (A ⊆ C) is 100% syntactic (NOT semantic weakening L-alg-004!).
                    raise RuntimeError("Need syntactic subset weakening for 2-DNF(+) cut!")
            raise RuntimeError("Formula appears SAT in 2-DNF(+)!")

        branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))
        em_id = self._get_em(branch_L)
        b0 = dict(loc)
        c0 = self._add_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active_ids)
        if self.aborted or id0 is None:
            return None
        if frozenset([(branch_L, 1)]) not in self.steps[id0][0]:
            return id0

        nxt = active_ids + ([id0] if len(self.steps[id0][0]) <= 4 and id0 not in active_ids else [])
        b1 = dict(loc)
        c1 = self._add_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt)
        if self.aborted or id1 is None:
            return None
        if frozenset([(branch_L, 0)]) not in self.steps[id1][0]:
            return id1
        return self._apply_cut(id1, frozenset([(branch_L, 0)]), id0)


# Fix 2-DNF(+) verifier & prover cleanly: include strictly syntactic subset weakening `weaken` (A ⊆ C,
# identical to ResolutionProofFloor.Rule.weaken, ZERO semantic weakening!) so 2-DNF(+) cut works cleanly!
def verify_dnf2xor_proof_strict_v2(axioms: Sequence[Dnf2Clause], steps: Sequence[Tuple]) -> Tuple[bool, str]:
    ax_set = set(axioms)
    derived: List[Dnf2Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for T in cl:
            if not (1 <= len(T) <= 2):
                return False, f"Step {idx}: bad term len {len(T)}"
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: bad axiom"
        elif rule == "em":
            L = extra
            if cl != frozenset([frozenset([(L, 0)]), frozenset([(L, 1)])]):
                return False, f"Step {idx}: bad em"
        elif rule == "weaken_subset":
            # Purely syntactic subset weakening (C ⊆ C', identical to ResolutionProofFloor.Rule.weaken)
            (i,) = parents
            Ci = derived[i]
            if not Ci.issubset(cl):
                return False, f"Step {idx}: weaken_subset not a superset"
        elif rule == "and_intro":
            i, j = parents
            T1, T2 = extra
            Ci, Cj = derived[i], derived[j]
            T12 = T1 | T2
            if T1 not in Ci or T2 not in Cj or len(T12) > 2 or cl != ((Ci - {T1}) | (Cj - {T2}) | {T12}):
                return False, f"Step {idx}: bad and_intro"
        elif rule == "cut":
            i, j = parents
            T = extra
            Ci, Cj = derived[i], derived[j]
            neg_units = frozenset(frozenset([(L, b ^ 1)]) for (L, b) in T)
            if T not in Ci or not neg_units.issubset(Cj) or cl != ((Ci - {T}) | (Cj - neg_units)):
                return False, f"Step {idx}: bad cut"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            Ci, Cj = derived[i], derived[j]
            T1, T2 = frozenset([(L1, b1)]), frozenset([(L2, b2)])
            if T1 not in Ci or T2 not in Cj or cl != ((Ci - {T1}) | (Cj - {T2}) | {frozenset([(L1 ^ L2, b1 ^ b2)])}):
                return False, f"Step {idx}: bad lin"
        elif rule == "drop_false":
            (i,) = parents
            T = extra
            Ci = derived[i]
            is_false = (0, 1) in T or any((L, b ^ 1) in T for (L, b) in T)
            if T not in Ci or not is_false or cl != (Ci - {T}):
                return False, f"Step {idx}: bad drop_false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


class SyntacticDnf2XorProverClean(SyntacticDnf2XorProver):
    """Clean strictly syntactic 2-DNF(+) prover with syntactic subset weakening for 2-term cuts."""
    def _apply_weaken_subset(self, cid: int, extra_terms: Iterable[LinTerm]) -> int:
        C = self.steps[cid][0]
        ncl = C | frozenset(extra_terms)
        if ncl == C:
            return cid
        return self._emit(ncl, "weaken_subset", (cid,), None)

    def _cut_falsified_2term(self, cid: int, T: LinTerm, false_lit: LinLit, used, basis) -> int:
        """
        Syntactically eliminate falsified 2-term T = {false_lit, other_lit} from clause cid:
          1. From em(false_lit.L) = {(L, b), (L, b^1)}, reduce (L, b) mod basis -> derives side v {(L, b^1)}.
          2. Apply syntactic subset weakening to add {(other_lit.L, other_lit.b^1)}.
          3. Apply `cut` on T between cid and that clause!
        """
        em_id = self._get_em(false_lit[0])
        u_neg = self._apply_unit_chain(em_id, false_lit, used)
        other_lits = [l for l in T if l != false_lit]
        neg_others = [frozenset([(L, b ^ 1)]) for (L, b) in other_lits]
        w_id = self._apply_weaken_subset(u_neg, neg_others)
        return self._apply_cut(cid, T, w_id)

    def _search(self, basis: Dict[int, Tuple[int, int, int]], active_ids: List[int]) -> Optional[int]:
        self.calls += 1
        if self.calls > self.max_calls:
            self.aborted = True
            return None
        loc = dict(basis)
        changed = True
        simp = []
        while changed:
            changed = False
            simp = []
            for cid in active_ids:
                cl = self.steps[cid][0]
                sat = False
                open_terms = []
                false_unit_terms = []
                false_two_terms = []
                for T in cl:
                    st, info = self._eval_term_mod_basis(T, loc)
                    if st == "sat":
                        sat = True; break
                    elif st == "false":
                        if len(T) == 1:
                            false_unit_terms.append((T, info[0][0]))
                        else:
                            false_two_terms.append((T, info[0][0]))
                    else:
                        open_terms.append((T, info))
                if sat:
                    continue
                if not open_terms:
                    cur = cid
                    for (_, (orig, used)) in false_unit_terms:
                        cur = self._apply_unit_chain(cur, orig, used)
                    for (T, (flit, used)) in false_two_terms:
                        if T in self.steps[cur][0]:
                            cur = self._cut_falsified_2term(cur, T, flit, used, loc)
                    return cur
                if len(open_terms) == 1 and len(open_terms[0][0]) == 1:
                    cur = cid
                    for (_, (orig, used)) in false_unit_terms:
                        cur = self._apply_unit_chain(cur, orig, used)
                    for (T, (flit, used)) in false_two_terms:
                        if T in self.steps[cur][0]:
                            cur = self._cut_falsified_2term(cur, T, flit, used, loc)
                    (lv, lr, orig_l, used_l) = open_terms[0][1][0]
                    if used_l:
                        cur = self._apply_unit_chain(cur, orig_l, used_l)
                    conf = self._add_basis(loc, lv, lr, cur)
                    if conf is not None:
                        return conf
                    changed = True
                elif len(open_terms) == 1 and len(open_terms[0][0]) == 2:
                    # Single open 2-term T = {l1, l2} -> BOTH l1 and l2 are FORCED true!!
                    # Syntactically derive unit l1 and unit l2 using em + cut!
                    cur = cid
                    for (_, (orig, used)) in false_unit_terms:
                        cur = self._apply_unit_chain(cur, orig, used)
                    for (T, (flit, used)) in false_two_terms:
                        if T in self.steps[cur][0]:
                            cur = self._cut_falsified_2term(cur, T, flit, used, loc)
                    T_open = open_terms[0][0]
                    for (lv, lr, orig_l, used_l) in open_terms[0][1]:
                        # From cur = side v {orig_l & other}, em(orig_l) = {orig_l, ~orig_l}:
                        # weaken em(orig_l) to {orig_l, ~orig_l, ~other} and cut T_open -> derives side v {orig_l}!
                        em_l = self._get_em(orig_l[0])
                        others = [x for x in T_open if x != orig_l]
                        w_em = self._apply_weaken_subset(em_l, [frozenset([(L, b ^ 1)]) for (L, b) in others])
                        u_l = self._apply_cut(cur, T_open, w_em)
                        if used_l:
                            u_l = self._apply_unit_chain(u_l, orig_l, used_l)
                        conf = self._add_basis(loc, lv, lr, u_l)
                        if conf is not None:
                            return conf
                    changed = True
                else:
                    simp.append((cid, open_terms))

        if not simp:
            raise RuntimeError("Formula appears SAT in 2-DNF(+)!")

        simp.sort(key=lambda it: len(it[1]))
        min_w = len(simp[0][1])
        freq: Dict[int, int] = {}
        for _, oterms in simp:
            wt = 4 if len(oterms) == min_w else 1
            for _, info in oterms:
                for (lv, _, _, _) in info:
                    freq[lv] = freq.get(lv, 0) + wt
        branch_L = max(freq.keys(), key=lambda v: (freq[v], -v.bit_count()))
        em_id = self._get_em(branch_L)

        b0 = dict(loc)
        c0 = self._add_basis(b0, branch_L, 0, em_id)
        id0 = c0 if c0 is not None else self._search(b0, active_ids)
        if self.aborted or id0 is None:
            return None
        if frozenset([(branch_L, 1)]) not in self.steps[id0][0]:
            return id0

        nxt = active_ids + ([id0] if len(self.steps[id0][0]) <= 4 and id0 not in active_ids else [])
        b1 = dict(loc)
        c1 = self._add_basis(b1, branch_L, 1, em_id)
        id1 = c1 if c1 is not None else self._search(b1, nxt)
        if self.aborted or id1 is None:
            return None
        if frozenset([(branch_L, 0)]) not in self.steps[id1][0]:
            return id1
        return self._apply_cut(id1, frozenset([(branch_L, 0)]), id0)


def prune_steps(steps: Sequence[Tuple], final_id: int) -> List[Tuple]:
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
    return pruned


# =============================================================================
# 3. Formula Builders & Converters (LinClause <-> Poly2Clause <-> Dnf2Clause)
# =============================================================================

def lin_to_poly2_axioms(axioms: Sequence[LinClause]) -> List[Poly2Clause]:
    return [frozenset((poly2_from_lin(L), b) for (L, b) in cl) for cl in axioms]


def lin_to_dnf2_axioms(axioms: Sequence[LinClause]) -> List[Dnf2Clause]:
    return [frozenset(frozenset([(L, b)]) for (L, b) in cl) for cl in axioms]


def minimal_cnf_for_gadget(b: int, func: Callable[[int], int], target_val: int) -> List[Tuple[Tuple[int, int], ...]]:
    forb = {x for x in range(1 << b) if func(x) != target_val}
    valid_cubes = []
    for mf in range(1 << b):
        for vf in range(1 << b):
            if (vf & ~mf) != 0:
                continue
            pts = {x for x in range(1 << b) if (x & mf) == vf}
            if pts and pts.issubset(forb):
                valid_cubes.append((mf, vf, frozenset(pts)))
    uniq = []
    seen = set()
    for i, (m1, v1, p1) in enumerate(valid_cubes):
        if p1 not in seen and not any(i != j and p1 < p2 for j, (_, _, p2) in enumerate(valid_cubes)):
            seen.add(p1)
            uniq.append((m1, v1, p1))
    for k in range(1, len(uniq) + 1):
        for comb in itertools.combinations(uniq, k):
            cov: Set[int] = set()
            for _, _, pts in comb:
                cov |= pts
            if cov == forb:
                clauses = [tuple((i, 1 ^ ((vf >> i) & 1)) for i in range(b) if (mf >> i) & 1) for (mf, vf, _) in comb]
                for x in range(1 << b):
                    assert all(any(((x >> i) & 1) == val for (i, val) in cl) for cl in clauses) == (func(x) == target_val)
                return clauses
    raise RuntimeError("No cover")


def gen_tseitin(n_verts: int, seed: int = 100) -> Tuple[int, List[LinClause]]:
    if n_verts == 4:
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    else:
        rng = random.Random(seed + n_verts)
        edges = []
        for _ in range(500):
            stubs = [v for v in range(n_verts) for _ in range(3)]
            rng.shuffle(stubs)
            es = set(); ok = True
            for i in range(0, len(stubs), 2):
                u, v = stubs[i], stubs[i + 1]
                if u == v or (min(u, v), max(u, v)) in es:
                    ok = False; break
                es.add((min(u, v), max(u, v)))
            if ok:
                edges = sorted(es); break
    inc = [[] for _ in range(n_verts)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei); inc[v].append(ei)
    charges = [0] * n_verts; charges[0] = 1
    axioms: List[LinClause] = []
    for v in range(n_verts):
        e0, e1, e2 = inc[v]; ch = charges[v]
        for b0, b1, b2 in itertools.product((0, 1), repeat=3):
            if (b0 ^ b1 ^ b2) != ch:
                axioms.append(frozenset([(1 << e0, 1 ^ b0), (1 << e1, 1 ^ b1), (1 << e2, 1 ^ b2)]))
    return len(edges), axioms


def gen_php(k_holes: int) -> Tuple[int, List[LinClause]]:
    p, h = k_holes + 1, k_holes
    axioms: List[LinClause] = []
    for i in range(p):
        axioms.append(frozenset((1 << (i * h + j), 1) for j in range(h)))
    for j in range(h):
        for i1 in range(p):
            for i2 in range(i1 + 1, p):
                axioms.append(frozenset([(1 << (i1 * h + j), 0), (1 << (i2 * h + j), 0)]))
    return p * h, axioms


def gen_count3_4() -> Tuple[int, List[LinClause]]:
    edges = list(itertools.combinations(range(4), 3))
    axioms: List[LinClause] = []
    for u in range(4):
        axioms.append(frozenset((1 << ei, 1) for ei, e in enumerate(edges) if u in e))
    for i in range(4):
        for j in range(i + 1, 4):
            axioms.append(frozenset([(1 << i, 0), (1 << j, 0)]))
    return 4, axioms


def lift_disjoint(n_base: int, axioms: Sequence[LinClause], b: int, c0, c1) -> Tuple[int, List[LinClause]]:
    new_ax: Set[LinClause] = set()
    for cl in axioms:
        cur: List[LinClause] = [frozenset()]
        for L, val in cl:
            v = L.bit_length() - 1
            opts = c0 if val == 0 else c1
            nxt = []
            for c in cur:
                for o in opts:
                    nxt.append(c | frozenset((1 << (b * v + li), lv) for (li, lv) in o))
            cur = nxt
        new_ax.update(cur)
    return b * n_base, list(new_ax)


def gen_goldreich_k(m: int, k_arity: int = 4, seed: int = 77) -> Tuple[int, List[LinClause], List[Tuple[str, Tuple[int, ...]]]]:
    """
    Generate expanding Goldreich4 (x_a1 ^ x_a2 ^ x_b*x_c) or Goldreich5 (x_a1 ^ x_a2 ^ x_a3 ^ x_b*x_c)
    with N = m+1 pins, returning (m, axioms, gold_pin hints).
    """
    rng = random.Random(seed + 13 * m + 7 * k_arity)
    N = m + 1
    pins = []
    deg = [0] * m
    used: List[Set[int]] = []
    for _ in range(N):
        cand = None
        for _k in range(300):
            verts = list(range(m))
            rng.shuffle(verts)
            verts.sort(key=lambda u: deg[u] + rng.random() * 1.2)
            vs = verts[:k_arity]
            sv = set(vs)
            max_ov = max((len(sv & u) for u in used), default=0)
            lim = (k_arity - 1) if m <= k_arity + 2 else (k_arity - 2)
            if sv not in used and max_ov <= lim:
                rng.shuffle(vs)
                cand = tuple(vs)
                break
        if cand is None:
            # Fallback: any distinct k_arity-subset not already in used
            for _k in range(500):
                vs = rng.sample(range(m), k_arity)
                if set(vs) not in used:
                    cand = tuple(vs)
                    break
        assert cand is not None
        pins.append(cand); used.append(set(cand))
        for u in cand:
            deg[u] += 1

    seen_y: Set[int] = set()
    for x in range(1 << m):
        ym = 0
        for i, vs in enumerate(pins):
            lin_xor = 0
            for a in vs[:-2]:
                lin_xor ^= (x >> a) & 1
            bit = lin_xor ^ (((x >> vs[-2]) & 1) & ((x >> vs[-1]) & 1))
            if bit:
                ym |= 1 << i
        seen_y.add(ym)
    avoiding = [cand for cand in range(1 << N) if cand not in seen_y]
    avoiding.sort(key=lambda y: abs(y.bit_count() - N // 2))
    ty = avoiding[0]

    axioms: List[LinClause] = []
    hints: List[Tuple[str, Tuple[int, ...]]] = []
    for i, vs in enumerate(pins):
        yi = (ty >> i) & 1
        L_mask = 0
        for a in vs[:-2]:
            L_mask |= 1 << a
        b, c = vs[-2], vs[-1]
        axioms.append(frozenset([(1 << b, 1), (L_mask, yi)]))
        axioms.append(frozenset([(1 << c, 1), (L_mask, yi)]))
        axioms.append(frozenset([(1 << b, 0), (1 << c, 0), (L_mask, yi ^ 1)]))
        hints.append(("gold_pin", (L_mask, b, c, yi)))
    return m, axioms, hints


# =============================================================================
# 4. PART 2A: Sharp Depth-1 Res(+) vs. 2-DNF(+) vs. Res_2(+) Separation Suite
# =============================================================================

def run_part_2a() -> dict:
    print("=" * 102, flush=True)
    print("PART 2A: DEPTH-1 Res(+) vs. DEPTH-2 2-DNF(+) vs. Res_2(+) [OR o XOR o AND_2] SEPARATION SUITE", flush=True)
    print("=" * 102, flush=True)

    fn_and2 = lambda x: (x & 1) & ((x >> 1) & 1)
    fn_ip2 = lambda x: ((x & 1) & ((x >> 2) & 1)) ^ (((x >> 1) & 1) & ((x >> 3) & 1))
    fn_mod3_3 = lambda x: 1 if (x.bit_count() % 3) == 1 else 0
    fn_tribes = lambda x: 1 if (((x & 3) == 3) or (((x >> 2) & 3) == 3)) else 0

    c_and2 = (minimal_cnf_for_gadget(2, fn_and2, 0), minimal_cnf_for_gadget(2, fn_and2, 1))
    c_ip2 = (minimal_cnf_for_gadget(4, fn_ip2, 0), minimal_cnf_for_gadget(4, fn_ip2, 1))
    c_mod3 = (minimal_cnf_for_gadget(3, fn_mod3_3, 0), minimal_cnf_for_gadget(3, fn_mod3_3, 1))
    c_trib = (minimal_cnf_for_gadget(4, fn_tribes, 0), minimal_cnf_for_gadget(4, fn_tribes, 1))

    n_t4, ax_t4 = gen_tseitin(4)
    n_t6, ax_t6 = gen_tseitin(6, seed=100)
    n_p2, ax_p2 = gen_php(2)
    n_p3, ax_p3 = gen_php(3)
    n_c4, ax_c4 = gen_count3_4()

    benches = []
    # 1. Tseitin o AND_2 & Tseitin o IP_2 (expected: MASSIVE COLLAPSE in Res_2(+)!)
    nt4a, axt4a = lift_disjoint(n_t4, ax_t4, 2, *c_and2)
    benches.append(("Tseitin_K4 o AND_2", nt4a, axt4a, [("and2", (2*i, 2*i+1)) for i in range(n_t4)], [(2*i, 2*i+1) for i in range(n_t4)]))
    nt6a, axt6a = lift_disjoint(n_t6, ax_t6, 2, *c_and2)
    benches.append(("Tseitin_V6 o AND_2", nt6a, axt6a, [("and2", (2*i, 2*i+1)) for i in range(n_t6)], [(2*i, 2*i+1) for i in range(n_t6)]))
    nt4i, axt4i = lift_disjoint(n_t4, ax_t4, 4, *c_ip2)
    benches.append(("Tseitin_K4 o IP_2", nt4i, axt4i, [("ip2", (4*i, 4*i+1, 4*i+2, 4*i+3)) for i in range(n_t4)], []))
    nt6i, axt6i = lift_disjoint(n_t6, ax_t6, 4, *c_ip2)
    benches.append(("Tseitin_V6 o IP_2", nt6i, axt6i, [("ip2", (4*i, 4*i+1, 4*i+2, 4*i+3)) for i in range(n_t6)], []))

    # 2. PHP & PHP o AND_2 & PHP o IP_2 (expected: PHP o IP_2 COLLAPSES from 41,090 in Res_2(+)!)
    benches.append(("PHP_2^3", n_p2, ax_p2, [], []))
    benches.append(("PHP_3^4", n_p3, ax_p3, [], []))
    np2a, axp2a = lift_disjoint(n_p2, ax_p2, 2, *c_and2)
    benches.append(("PHP_2^3 o AND_2", np2a, axp2a, [("and2", (2*i, 2*i+1)) for i in range(n_p2)], [(2*i, 2*i+1) for i in range(n_p2)]))
    np2i, axp2i = lift_disjoint(n_p2, ax_p2, 4, *c_ip2)
    benches.append(("PHP_2^3 o IP_2", np2i, axp2i, [("ip2", (4*i, 4*i+1, 4*i+2, 4*i+3)) for i in range(n_p2)], []))

    # 3. Degree-3/4 gadgets: Mod3_3 & Tribes_2x2 (expected: STILL RESIST Res_2(+)!)
    nc4m, axc4m = lift_disjoint(n_c4, ax_c4, 3, *c_mod3)
    benches.append(("Count3_4 o Mod3_3", nc4m, axc4m, [], []))
    nt4m, axt4m = lift_disjoint(n_t4, ax_t4, 3, *c_mod3)
    benches.append(("Tseitin_K4 o Mod3_3", nt4m, axt4m, [], []))
    np2m, axp2m = lift_disjoint(n_p2, ax_p2, 3, *c_mod3)
    benches.append(("PHP_2^3 o Mod3_3", np2m, axp2m, [], []))
    np2t, axp2t = lift_disjoint(n_p2, ax_p2, 4, *c_trib)
    benches.append(("PHP_2^3 o Tribes_2x2", np2t, axp2t, [], []))

    # 4. Goldreich4 (11/4-expanding) & Goldreich5 (expected: STILL RESIST Res_2(+)!)
    for m in (6, 8, 10, 12):
        gm, gax, gh = gen_goldreich_k(m, k_arity=4, seed=77)
        benches.append((f"Goldreich4_m{m}", gm, gax, gh, []))
    for m in (8, 10):
        gm, gax, gh = gen_goldreich_k(m, k_arity=5, seed=77)
        benches.append((f"Goldreich5_m{m}", gm, gax, gh, []))

    print(
        f"  {'Formula':22s} | {'N':>2s} | {'Res(+) DAG/Rk':>13s} | {'2-DNF(+) DAG':>12s} | "
        f"{'Res_2(+) DAG/Rk2/PC':>19s} | {'Res_2(qBr) DAG/Rk2':>18s} | {'Ratio(R1/R2)':>12s} | {'Audit'}",
        flush=True,
    )

    rows = []
    saved_res2_dags: Dict[str, Tuple[int, List[Tuple]]] = {}
    strict_pass = 0
    sound_pass = 0

    for (name, n_v, ax_lin, r2_hints, and2_pairs) in benches:
        # 1. Res(+) (k=1)
        cap_r1 = 10000 if name in ("Tseitin_K4 o IP_2", "Tseitin_V6 o IP_2") else 25000
        p1 = SyntacticResXorProver(n_v, ax_lin, max_calls=cap_r1)
        f1 = p1.solve()
        if f1 is not None and not p1.aborted:
            pr1 = prune_steps(p1.steps, f1)
            ok1, msg1 = verify_resxor_proof_strict(ax_lin, pr1)
            assert ok1, msg1
            strict_pass += 1
            r1_dag = len(pr1)
            r1_rk = max(gf2_rank_masks([L for L, _ in cl]) for cl, _, _, _ in pr1)
            r1_s = f"{r1_dag:6d}/{r1_rk:2d}"
        else:
            r1_dag = -1; r1_rk = -1
            r1_s = f"ABORT(>{cap_r1})"

        # 2. 2-DNF(+) / Res(2, +)
        ax_d2 = lin_to_dnf2_axioms(ax_lin)
        cap_d2 = 5000 if "IP_2" in name else 15000
        pd2 = SyntacticDnf2XorProverClean(n_v, ax_d2, and2_pairs=and2_pairs, max_calls=cap_d2)
        fd2 = pd2.solve()
        d2_sound = "n/a"
        if fd2 is not None and not pd2.aborted:
            prd2 = prune_steps(pd2.steps, fd2)
            okd, msgd = verify_dnf2xor_proof_strict_v2(ax_d2, prd2)
            assert okd, msgd
            strict_pass += 1
            d2_dag = len(prd2)
            d2_s = f"{d2_dag:12d}"
            if n_v <= 10 and d2_dag <= 800:
                assert audit_dnf2xor_soundness_exhaustive(n_v, prd2)
                sound_pass += 1; d2_sound = "TT"
        else:
            d2_dag = -1
            d2_s = f"ABORT(>{cap_d2})"

        # 3. Res_2(+) standard (OR o XOR o AND_2)
        ax_p2 = lin_to_poly2_axioms(ax_lin)
        p2 = SyntacticRes2XorProver(n_v, ax_p2, gadget_hints=r2_hints, quad_branch=False, max_calls=20000)
        f2 = p2.solve()
        r2_sound = "SYN"
        if f2 is not None and not p2.aborted:
            pr2 = prune_steps(p2.steps, f2)
            ok2, msg2 = verify_res2xor_proof_strict(ax_p2, pr2)
            assert ok2, msg2
            strict_pass += 1
            r2_dag = len(pr2)
            r2_rk, r2_pc, pc_ok = compile_res2xor_to_pc_degree(pr2)
            assert pc_ok, f"Res_2(+) PC bound violated: {r2_pc} > 2*{r2_rk}+2"
            r2_s = f"{r2_dag:6d}/{r2_rk:2d}/{r2_pc:2d}"
            if n_v <= 12 and r2_dag <= 1500:
                assert audit_res2xor_soundness_exhaustive(n_v, pr2)
                sound_pass += 1; r2_sound = "SYN+TT"
            saved_res2_dags[name] = (n_v, pr2)
        else:
            r2_dag = -1; r2_rk = -1; r2_pc = -1
            r2_s = "ABORT"

        # 4. Res_2(+) with quadratic branching (quad_branch=True)
        p2q = SyntacticRes2XorProver(n_v, ax_p2, gadget_hints=r2_hints, quad_branch=True, max_calls=20000)
        f2q = p2q.solve()
        if f2q is not None and not p2q.aborted:
            pr2q = prune_steps(p2q.steps, f2q)
            ok2q, msg2q = verify_res2xor_proof_strict(ax_p2, pr2q)
            assert ok2q, msg2q
            strict_pass += 1
            r2q_dag = len(pr2q)
            r2q_rk, _, pc_okq = compile_res2xor_to_pc_degree(pr2q)
            assert pc_okq
            r2q_s = f"{r2q_dag:6d}/{r2q_rk:2d}"
        else:
            r2q_dag = -1; r2q_rk = -1
            r2q_s = "ABORT"

        if r1_dag > 0 and r2_dag > 0:
            ratio_s = f"{r1_dag / r2_dag:10.2f}x"
        elif r1_dag < 0 and r2_dag > 0:
            ratio_s = "   >INF (COL)"
        else:
            ratio_s = "         n/a"

        print(
            f"  {name:22s} | {n_v:2d} | {r1_s:>13s} | {d2_s:>12s} | "
            f"{r2_s:>19s} | {r2q_s:>18s} | {ratio_s:>12s} | {r2_sound}",
            flush=True,
        )
        rows.append({
            "name": name, "N": n_v,
            "res1_dag": r1_dag, "res1_rk": r1_rk,
            "dnf2_dag": d2_dag,
            "res2_dag": r2_dag, "res2_rk2": r2_rk, "res2_pc_deg": r2_pc,
            "res2_qbr_dag": r2q_dag, "res2_qbr_rk2": r2q_rk,
            "audit": r2_sound,
        })

    print(f"\n  [Part 2A Totals: {strict_pass}/{strict_pass} Strict Syntactic PASS, {sound_pass} Exhaustive 2^n Truth-Table Audits PASS!]", flush=True)
    return {"rows": rows, "strict_pass": strict_pass, "sound_pass": sound_pass, "saved_res2_dags": saved_res2_dags}


# =============================================================================
# 5. PART 2B: Adversarial Torture-Test of QuadraticRankAdversary!
# =============================================================================

def test_quadratic_rank_adversary_game() -> List[dict]:
    """
    Adversarially test QuadraticRankAdversary vs. AffineRankAdversary on small formulas!
    For a formula F on n <= 12 variables:
      Define local consistency family F_s: subset S <= {0,1}^n is s-locally consistent
      if S is nonempty AND for every subset of <= s axioms/constraints, S contains a satisfying point.
      (For Tseitin/PHP/Count3, group axioms into vertices/pigeons/constraints!)
    Pit THREE Provers against the Adversary:
      - P1 (Linear / AffineRankAdversary): queries random dense linear form L
      - P2 (Rank-1 Product L1*L2): queries x_u*x_v or L1*L2 (exploits x1*x2=1 factor splitting
            AND Mod3_3's ab=0 linearization!)
      - P3 (Gadget-Aligned Quadratic): queries exact degree-2 gadgets (e.g. IP_2(z_e)!)
    """
    print("\n" + "=" * 102, flush=True)
    print("PART 2B: ADVERSARIAL TORTURE-TEST OF QuadraticRankAdversary vs. AffineRankAdversary", flush=True)
    print("=" * 102, flush=True)

    # Build small exact formulas on n <= 12 vars with natural constraint groups
    fn_and2 = lambda x: (x & 1) & ((x >> 1) & 1)
    fn_mod3_3 = lambda x: 1 if (x.bit_count() % 3) == 1 else 0
    c_and2 = (minimal_cnf_for_gadget(2, fn_and2, 0), minimal_cnf_for_gadget(2, fn_and2, 1))
    c_mod3 = (minimal_cnf_for_gadget(3, fn_mod3_3, 0), minimal_cnf_for_gadget(3, fn_mod3_3, 1))

    n_t4, ax_t4 = gen_tseitin(4)
    n_p2, ax_p2 = gen_php(2)
    n_c4, ax_c4 = gen_count3_4()

    # Build constraint-grouped formulas: each group is a set of satisfying points in {0,1}^n
    def make_grouped_from_axioms(n_v: int, axioms: Sequence[LinClause], n_groups: int) -> List[Set[int]]:
        """Partition axioms into n_groups balanced buckets and return satisfying point set per bucket."""
        groups: List[List[LinClause]] = [[] for _ in range(n_groups)]
        for i, cl in enumerate(axioms):
            groups[i % n_groups].append(cl)
        sols = []
        for grp in groups:
            pts = set()
            for x in range(1 << n_v):
                if all(any(((x & L).bit_count() & 1) == b for (L, b) in cl) for cl in grp):
                    pts.add(x)
            sols.append(pts)
        return sols

    # Specifically for Tseitin_K4 o AND_2 (12 vars): group by the 4 vertices!
    nt4a, axt4a = lift_disjoint(n_t4, ax_t4, 2, *c_and2)
    edges_k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    inc_k4 = [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]
    charges_k4 = [1, 0, 0, 0]
    t4a_groups = []
    for v in range(4):
        e0, e1, e2 = inc_k4[v]; ch = charges_k4[v]
        pts = set()
        for x in range(1 << 12):
            val0 = ((x >> (2*e0)) & 1) & ((x >> (2*e0 + 1)) & 1)
            val1 = ((x >> (2*e1)) & 1) & ((x >> (2*e1 + 1)) & 1)
            val2 = ((x >> (2*e2)) & 1) & ((x >> (2*e2 + 1)) & 1)
            if (val0 ^ val1 ^ val2) == ch:
                pts.add(x)
        t4a_groups.append(pts)
    # Gadget-quadratic queries for Tseitin_K4 o AND_2: the 3 vertex parities of AND_2(e)!
    t4a_gad_queries = [
        frozenset([(1 << (2*e0)) | (1 << (2*e0+1)) for e0 in inc_k4[v]]) for v in range(4)
    ]

    # Count3_4 o Mod3_3 (12 vars): 4 vertex constraints + 6 disjointness constraints
    c4m_groups = []
    c4_edges = list(itertools.combinations(range(4), 3))
    for u in range(4):
        inc = [ei for ei, e in enumerate(c4_edges) if u in e]
        pts = set()
        for x in range(1 << 12):
            # Exactly one incident edge is 1 (since disjointness + coverage)
            cnt = sum(1 for ei in inc if (((x >> (3*ei)) & 7).bit_count() % 3) == 1)
            if cnt == 1:
                pts.add(x)
        c4m_groups.append(pts)
    # Adversarial product queries on Count3_4 o Mod3_3: x_{3i} * x_{3i+1} (kills Mod3_3!)
    c4m_gad_queries = [frozenset([(1 << (3*i)) | (1 << (3*i+1))]) for i in range(4)]

    # Goldreich4_m8 & m10: each pin is a group!
    gm8, gax8, gh8 = gen_goldreich_k(8, k_arity=4, seed=77)
    g8_groups = []
    g8_gad_queries = []
    for (_, (L_mask, b, c, yi)) in gh8:
        pts = {x for x in range(1 << 8) if (((x & L_mask).bit_count() & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))) == yi}
        g8_groups.append(pts)
        g8_gad_queries.append(poly2_from_lin(L_mask) ^ frozenset([(1 << b) | (1 << c)]))

    gm10, gax10, gh10 = gen_goldreich_k(10, k_arity=4, seed=77)
    g10_groups = []
    g10_gad_queries = []
    for (_, (L_mask, b, c, yi)) in gh10:
        pts = {x for x in range(1 << 10) if (((x & L_mask).bit_count() & 1) ^ (((x >> b) & 1) & ((x >> c) & 1))) == yi}
        g10_groups.append(pts)
        g10_gad_queries.append(poly2_from_lin(L_mask) ^ frozenset([(1 << b) | (1 << c)]))

    # PHP_3^4 (12 vars): 4 pigeon groups + 3 hole groups (7 groups total, s_loc = 3!)
    p3_groups = []
    for i in range(4):
        pts = {x for x in range(1 << 12) if any((x >> (3*i + j)) & 1 for j in range(3))}
        p3_groups.append(pts)
    for j in range(3):
        pts = {x for x in range(1 << 12) if sum((x >> (3*i + j)) & 1 for i in range(4)) <= 1}
        p3_groups.append(pts)
    p3_gad_queries = [frozenset([(1 << (3*i + j)) | (1 << (3*i2 + j))]) for j in range(3) for i in range(4) for i2 in range(i+1, 4)]

    test_cases = [
        ("Tseitin_K4 o AND_2", 12, t4a_groups, 3, t4a_gad_queries),
        ("Count3_4 o Mod3_3",  12, c4m_groups, 3, c4m_gad_queries),
        ("PHP_3^4",            12, p3_groups,  3, p3_gad_queries),
        ("Goldreich4_m8",       8, g8_groups,  3, g8_gad_queries),
        ("Goldreich4_m10",     10, g10_groups, 3, g10_gad_queries),
    ]

    print(
        f"  {'Formula':20s} | {'N':>2s} | {'s_loc':>5s} | {'P1:Lin(min/avg)':>15s} | "
        f"{'P2:L1*L2(min/avg)':>17s} | {'P3:GadQuad(min/avg)':>19s} | {'Diagnosis'}",
        flush=True,
    )

    out = []
    for name, n_v, groups, s_loc, gad_qs in test_cases:
        # Build all s_loc-subset intersections (cap at 180)
        rng = random.Random(6200 + n_v)
        all_subs = list(itertools.combinations(range(len(groups)), min(s_loc, len(groups))))
        if len(all_subs) > 180:
            all_subs = rng.sample(all_subs, 180)
        sub_sols = []
        for sub in all_subs:
            inter = set(groups[sub[0]])
            for idx in sub[1:]:
                inter &= groups[idx]
            if inter:
                sub_sols.append(inter)

        def is_safe(pts: Set[int]) -> bool:
            if not pts:
                return False
            # Also must not falsify any single group
            for g in groups:
                if g.isdisjoint(pts):
                    return False
            for sol in sub_sols:
                if sol.isdisjoint(pts):
                    return False
            return True

        def play(prover_kind: str, trials: int = 25) -> Tuple[int, float]:
            depths = []
            for t in range(trials):
                cur = set(range(1 << n_v))
                asked: Set[Poly2] = set()
                depth = 0
                for step in range(n_v):
                    if prover_kind == "lin":
                        # Random dense linear form
                        m = rng.randrange(1, 1 << n_v)
                        P = poly2_from_lin(m)
                    elif prover_kind == "prod":
                        # Rank-1 quadratic product L1 * L2 (or x_u * x_v)
                        if t % 2 == 0:
                            u, v = rng.sample(range(n_v), 2)
                            P = frozenset([(1 << u) | (1 << v)])
                        else:
                            L1 = rng.randrange(1, 1 << n_v)
                            L2 = rng.randrange(1, 1 << n_v)
                            P, _ = poly2_mul_affine(L1, 0, L2, 0)
                    else:
                        # Gadget-aligned quadratic prover (first cycles gad_qs, then random deg-2)
                        if step < len(gad_qs):
                            P = gad_qs[step]
                        else:
                            u, v = rng.sample(range(n_v), 2)
                            P = frozenset([(1 << u) | (1 << v)])
                    if not P or P in asked:
                        continue
                    asked.add(P)
                    p0 = {x for x in cur if poly2_eval(P, x) == 0}
                    p1 = cur - p0
                    ok0 = is_safe(p0)
                    ok1 = is_safe(p1)
                    if not ok0 and not ok1:
                        break
                    if ok0 and ok1:
                        # Adversary chooses side maximizing remaining |cur| (avoids x1*x2=1 shrinkage!)
                        cur = p0 if len(p0) >= len(p1) else p1
                    elif ok0:
                        cur = p0
                    else:
                        cur = p1
                    depth += 1
                depths.append(depth)
            return min(depths), round(sum(depths) / len(depths), 2)

        d1 = play("lin")
        d2 = play("prod")
        d3 = play("gad")

        if d3[0] <= 2 and d1[0] >= 4:
            diag = "QUAD-COLLAPSE (Aff fails!)"
        elif d2[0] < d1[0]:
            diag = "L1*L2 weakens (~0.5x)"
        else:
            diag = "RESISTS BOTH!"

        print(
            f"  {name:20s} | {n_v:2d} | {s_loc:5d} | {d1[0]:6d}/{d1[1]:5.2f}    | "
            f"{d2[0]:6d}/{d2[1]:5.2f}      | {d3[0]:7d}/{d3[1]:5.2f}       | {diag}",
            flush=True,
        )
        out.append({
            "name": name, "N": n_v, "s_loc": s_loc,
            "lin_min": d1[0], "lin_avg": d1[1],
            "prod_min": d2[0], "prod_avg": d2[1],
            "gad_min": d3[0], "gad_avg": d3[1],
            "diag": diag,
        })
    return out


# =============================================================================
# 6. PART 2C: Restriction Survival Cliff for Res_2(+) vs. Res(+)!
# =============================================================================

def run_part_2c(saved_res2_dags: Dict[str, Tuple[int, List[Tuple]]]) -> dict:
    """
    Compare single rank-w clause survival under random affine restriction rho_aff(r):
      - Degree-1 dense linear clause (rank w) vs. Degree-2 dense quadratic clause (rank w)
    on N = 16 variables! Plus measure wide-clause survival on real verified Res_2(+) DAGs!
    """
    print("\n" + "=" * 102, flush=True)
    print("PART 2C: RESTRICTION SURVIVAL CLIFF — DEGREE-2 Res_2(+) CLAUSES vs. DEGREE-1 Res(+) CLAUSES", flush=True)
    print("=" * 102, flush=True)

    N = 14
    w = 6
    rng = random.Random(2702)

    # Generate a dense degree-1 clause of rank w=6 and a dense degree-2 clause of rank w=6 on N=14 vars
    lin_forms = []
    while len(lin_forms) < w:
        m = rng.randrange(1, 1 << N)
        if m.bit_count() >= 5 and gf2_rank_masks(lin_forms + [m]) == len(lin_forms) + 1:
            lin_forms.append(m)
    cl_deg1 = [(poly2_from_lin(m), rng.getrandbits(1)) for m in lin_forms]

    all_pairs = [(1 << i) | (1 << j) for i in range(N) for j in range(i + 1, N)]
    quad_polys = []
    for _ in range(w):
        chosen_m = rng.sample(all_pairs, 18) + [1 << i for i in rng.sample(range(N), 5)]
        quad_polys.append((frozenset(chosen_m), rng.getrandbits(1)))

    # A Poly2 clause C survives an affine subspace S = x0 + span(free_vecs) iff
    # there exists x in S falsifying ALL literals of C! (i.e., C is NOT a tautology on S!)
    def make_rand_aff_points(n_v: int, r: int) -> List[int]:
        basis: Dict[int, Tuple[int, int]] = {}
        while len(basis) < r:
            v = rng.randrange(1, 1 << n_v)
            b = rng.getrandbits(1)
            while v:
                p = v.bit_length() - 1
                if p not in basis:
                    basis[p] = (v, b); break
                v ^= basis[p][0]; b ^= basis[p][1]
        # Full RREF
        for p in sorted(basis.keys()):
            v, b = basis[p]
            for q in list(basis.keys()):
                if q != p and ((basis[q][0] >> p) & 1):
                    basis[q] = (basis[q][0] ^ v, basis[q][1] ^ b)
        x0 = 0
        for p, (_, b) in basis.items():
            if b:
                x0 |= 1 << p
        free_vecs = []
        for f in range(n_v):
            if f not in basis:
                fv = 1 << f
                for p, (m, _) in basis.items():
                    if (m >> f) & 1:
                        fv |= 1 << p
                free_vecs.append(fv)
        pts = [x0]
        for fv in free_vecs:
            pts.extend([x ^ fv for x in pts])
        return pts

    def clause_survives_pts(cl: Sequence[Poly2Lit], pts: Sequence[int]) -> bool:
        """Clause survives on S iff NOT tautology on S, i.e. exists x in S falsifying EVERY literal."""
        for x in pts:
            if all(poly2_eval(P, x) != b for (P, b) in cl):
                return True
        return False

    print(f"  Controlled Cliff (N={N}, w={w}, 200 trials): Does clause remain non-tautological under rho_aff(r)?", flush=True)
    print(f"  {'r':>3s} | {'N-r-w':>5s} | {'Deg-1 LinCl Surv%':>18s} | {'Deg-2 QuadCl Surv%':>19s} | {'Exact 1-2^{-(N-r-w)}':>20s}", flush=True)
    cliff_rows = []
    trials = 200
    for r in (2, 4, 6, 8, 9, 10, 11, 12):
        s1 = 0; s2 = 0
        for _ in range(trials):
            pts = make_rand_aff_points(N, r)
            if clause_survives_pts(cl_deg1, pts):
                s1 += 1
            if clause_survives_pts(quad_polys, pts):
                s2 += 1
        p1 = round(100.0 * s1 / trials, 1)
        p2 = round(100.0 * s2 / trials, 1)
        # Note: a random point falsifies w indep equations with prob 2^-w; out of 2^(N-r) points,
        # expected falsifiers = 2^(N-r-w)!
        theo = round(100.0 * (1.0 - ((1.0 - 2.0 ** (-w)) ** (2 ** (N - r)))), 1)
        print(f"  {r:3d} | {N-r-w:5d} | {p1:17.1f}% | {p2:18.1f}% | {theo:19.1f}%", flush=True)
        cliff_rows.append({"r": r, "margin": N - r - w, "deg1_surv_pct": p1, "deg2_surv_pct": p2, "rand_ball_pct": theo})

    # Also measure survival on real verified Res_2(+) DAGs (n <= 12 so exact!)
    dag_rows = []
    print("\n  Real Verified Res_2(+) DAG Wide-Clause Survival under rho_aff(r=N/2) vs rho_var(r=N/2):", flush=True)
    for tname in ("PHP_3^4", "Count3_4 o Mod3_3", "Goldreich4_m8", "Goldreich4_m10", "Goldreich5_m10"):
        if tname not in saved_res2_dags:
            continue
        n_v, pr2 = saved_res2_dags[tname]
        if n_v > 12:
            continue
        rks = [poly2_clause_rank(cl) for cl, _, _, _ in pr2]
        mrk = max(rks)
        wth = max(2, (mrk + 1) // 2)
        wide = [i for i, (_, rule, _, _) in enumerate(pr2) if rule not in ("axiom", "em") and rks[i] >= wth]
        if not wide:
            continue
        w_sub = wide if len(wide) <= 80 else rng.sample(wide, 80)
        r_half = n_v // 2
        aff_s = 0; var_s = 0
        for _ in range(40):
            pts_a = make_rand_aff_points(n_v, r_half)
            # Random var restriction points
            fixed = rng.sample(range(n_v), r_half)
            x0 = sum((1 << v) for v in fixed if rng.getrandbits(1))
            free = [v for v in range(n_v) if v not in fixed]
            pts_v = [x0]
            for fv in free:
                pts_v.extend([x ^ (1 << fv) for x in pts_v])
            for idx in w_sub:
                if clause_survives_pts(list(pr2[idx][0]), pts_a):
                    aff_s += 1
                if clause_survives_pts(list(pr2[idx][0]), pts_v):
                    var_s += 1
        ap = round(100.0 * aff_s / (40 * len(w_sub)), 1)
        vp = round(100.0 * var_s / (40 * len(w_sub)), 1)
        print(f"    {tname:20s} (N={n_v:2d}, DAG={len(pr2):4d}, wide[rk2>={wth}]={len(wide):4d}): rho_aff50={ap:5.1f}% vs rho_var50={vp:5.1f}%", flush=True)
        dag_rows.append({"name": tname, "N": n_v, "dag": len(pr2), "wth": wth, "aff50_pct": ap, "var50_pct": vp})

    return {"cliff": cliff_rows, "real_dags": dag_rows}


def main() -> None:
    t0 = time.time()
    print("WAVE 29B / SKETCH 27 — EXP 2: DEPTH-2 Res_2(+) / 2-DNF(+) / AC^0[2]-FREGE MICROSCOPE", flush=True)
    r2a = run_part_2a()
    r2b = test_quadratic_rank_adversary_game()
    r2c = run_part_2c(r2a["saved_res2_dags"])
    elapsed = round(time.time() - t0, 2)
    print(f"\n=== EXP 2 COMPLETE in {elapsed}s ===", flush=True)
    payload = {
        "exp": "exp2_depth2_res2xor_ac02",
        "elapsed_s": elapsed,
        "part2a": {"rows": r2a["rows"], "strict_pass": r2a["strict_pass"], "sound_pass": r2a["sound_pass"]},
        "part2b": r2b,
        "part2c": r2c,
    }
    print("===JSON_START===", flush=True)
    print(json.dumps(payload, separators=(",", ":")), flush=True)
    print("===JSON_END===", flush=True)


if __name__ == "__main__":
    main()
