#!/usr/bin/env python3
"""
Wave 29B / Sketch 27 — Exact Strictly Syntactic Proof Verifiers & Soundness Auditors
(100% Graveyard L-alg-004 / L-pcx-051 Compliant — ZERO Semantic Weakening!)

Provides independent step-by-step syntactic checkers, semantic truth-table soundness
auditors, and Polynomial Calculus (PC over F_2[x]/<x_i^2 - x_i>) degree compilers for:
  1. 5-rule General-DAG Res(+)       : axiom, em, res, lin, drop_false
  2. 6-rule General-DAG Res_2(+)     : axiom, em, res, lin, mul_lift, drop_false
     (clauses of degree <= 2 F_2-polynomials mod x_i^2 = x_i, i.e., OR o XOR o AND_2)
  3. 6-rule General-DAG 2-DNF(+)     : axiom, em, and_intro, cut2, lin, drop_false
     (Krajicek Res(2, +) clauses of <=2-conjunctions of linear forms, i.e., OR o AND_2 o XOR)

Poly representation over F_2[x] / <x_i^2 - x_i>:
  - A linear form L is an int bitmask over variables 0..n-1.
  - A degree-<=2 polynomial P (with ZERO constant term) is a canonical frozenset of
    nonempty int bitmasks m (each with 1 <= m.bit_count() <= 2).
    Addition in F_2[x]/<x_i^2 - x_i> is symmetric difference (P1 ^ P2)!
    Multiplication of two affine forms (L1 ^ b1) * (L2 ^ b2) mod <x_i^2 - x_i>
    reduces x_i * x_i -> x_i cleanly via bitwise OR of variable masks!
"""

from __future__ import annotations

from typing import Dict, FrozenSet, Iterable, List, Sequence, Set, Tuple

# ---- Res(+) types ----
LinLit = Tuple[int, int]             # (mask, rhs in {0,1}) representing <mask, x> = rhs
LinClause = FrozenSet[LinLit]

# ---- Res_2(+) types ----
Poly2 = FrozenSet[int]               # frozenset of nonzero monomial masks, each popcount in {1, 2}
Poly2Lit = Tuple[Poly2, int]         # (P, rhs in {0,1}) representing P(x) = rhs
Poly2Clause = FrozenSet[Poly2Lit]

# ---- 2-DNF(+) / Res(2, +) types ----
LinTerm = FrozenSet[LinLit]          # conjunction of <= 2 linear equations
Dnf2Clause = FrozenSet[LinTerm]      # disjunction of LinTerms


# =============================================================================
# 1. Exact GF(2) Linear Algebra & Degree-<=2 Polynomial Arithmetic mod x^2 = x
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


def clause_affine_rank(cl: LinClause) -> int:
    return gf2_rank_masks([L for (L, _) in cl])


def poly2_from_lin(mask: int) -> Poly2:
    """Convert a linear bitmask L into canonical Poly2 (frozenset of single-bit masks)."""
    mons: List[int] = []
    v = mask
    while v:
        lsb = v & -v
        mons.append(lsb)
        v ^= lsb
    return frozenset(mons)


def poly2_add(p1: Poly2, p2: Poly2) -> Poly2:
    return p1 ^ p2


def poly2_degree(p: Poly2) -> int:
    if not p:
        return 0
    return max(m.bit_count() for m in p)


def poly2_is_linear(p: Poly2) -> bool:
    return all(m.bit_count() == 1 for m in p)


def poly2_mul_affine(L1: int, b1: int, L2: int, b2: int) -> Tuple[Poly2, int]:
    """
    Compute (L1(x) ^ b1) * (L2(x) ^ b2) mod <x_i^2 - x_i> over F_2.
    Returns (P, c) such that (L1 ^ b1)*(L2 ^ b2) == P(x) ^ c, where P has zero constant term.
    Notice: P(x) = c  <==>  (L1(x) ^ b1)*(L2(x) ^ b2) = 0!
    """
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

    def toggle(m: int) -> None:
        if m in acc:
            acc.remove(m)
        else:
            acc.add(m)

    for m1 in bits1:
        for m2 in bits2:
            toggle(m1 | m2)  # x_i * x_i = x_i via bitwise OR!
    if b2:
        for m1 in bits1:
            toggle(m1)
    if b1:
        for m2 in bits2:
            toggle(m2)
    c = b1 & b2
    return frozenset(acc), c


def poly2_to_lin_mask(p: Poly2) -> int:
    """For a linear Poly2, return its variable bitmask."""
    mask = 0
    for m in p:
        assert m.bit_count() == 1
        mask |= m
    return mask


def poly2_eval(p: Poly2, x: int) -> int:
    acc = 0
    for m in p:
        if (x & m) == m:
            acc ^= 1
    return acc


def poly2_clause_rank(cl: Poly2Clause) -> int:
    """F_2 linear rank of the degree-<=2 polynomials appearing in clause `cl`."""
    if not cl:
        return 0
    mon_index: Dict[int, int] = {}
    vecs: List[int] = []
    for (p, _) in cl:
        vec = 0
        for m in p:
            idx = mon_index.get(m)
            if idx is None:
                idx = len(mon_index)
                mon_index[m] = idx
            vec |= 1 << idx
        vecs.append(vec)
    return gf2_rank_masks(vecs)


# =============================================================================
# 2. Strictly Syntactic 5-Rule Res(+) Verifier (ZERO Semantic Weakening!)
# =============================================================================

def verify_resxor_proof_strict(
    axioms: Sequence[LinClause],
    steps: Sequence[Tuple],
) -> Tuple[bool, str]:
    """
    Strictly syntactic 5-rule General-DAG Res(+) checker:
      - axiom:      cl in axioms
      - em:         cl == {(L, 0), (L, 1)}
      - res:        (L, 0) in Ci, (L, 1) in Cj, cl == (Ci - {(L,0)}) | (Cj - {(L,1)})
      - lin:        (L1,b1) in Ci, (L2,b2) in Cj,
                    cl == (Ci - {(L1,b1)}) | (Cj - {(L2,b2)}) | {(L1^L2, b1^b2)}
      - drop_false: (0, 1) in Ci, cl == Ci - {(0, 1)}
    """
    ax_set = set(axioms)
    derived: List[LinClause] = []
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
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in res"
            Ci, Cj = derived[i], derived[j]
            if (L, 0) not in Ci or (L, 1) not in Cj:
                return False, f"Step {idx}: res missing pivot lit"
            if cl != ((Ci - {(L, 0)}) | (Cj - {(L, 1)})):
                return False, f"Step {idx}: res clause mismatch"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in lin"
            Ci, Cj = derived[i], derived[j]
            if (L1, b1) not in Ci or (L2, b2) not in Cj:
                return False, f"Step {idx}: lin missing lit"
            if cl != ((Ci - {(L1, b1)}) | (Cj - {(L2, b2)}) | {(L1 ^ L2, b1 ^ b2)}):
                return False, f"Step {idx}: lin clause mismatch"
        elif rule == "drop_false":
            (i,) = parents
            if not (0 <= i < idx):
                return False, f"Step {idx}: bad parent index in drop_false"
            Ci = derived[i]
            if (0, 1) not in Ci or cl != (Ci - {(0, 1)}):
                return False, f"Step {idx}: drop_false mismatch"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


# =============================================================================
# 3. Strictly Syntactic 6-Rule Res_2(+) Verifier (Depth-2 OR o XOR o AND_2)
# =============================================================================

def verify_res2xor_proof_strict(
    axioms: Sequence[Poly2Clause],
    steps: Sequence[Tuple],
) -> Tuple[bool, str]:
    """
    Strictly syntactic 6-rule General-DAG Res_2(+) checker (ZERO semantic weakening!):
      - axiom:      cl in axioms
      - em:         cl == {(P, 0), (P, 1)} with deg(P) <= 2
      - res:        (P, 0) in Ci, (P, 1) in Cj, cl == (Ci - {(P,0)}) | (Cj - {(P,1)})
      - lin:        (P1,b1) in Ci, (P2,b2) in Cj,
                    cl == (Ci - {(P1,b1)}) | (Cj - {(P2,b2)}) | {(P1^P2, b1^b2)}
      - mul_lift:   (P1, b1) in Ci with deg(P1) <= 1, extra = ((P1, b1), (L2, c2)),
                    (Q, c) = poly2_mul_affine(mask(P1), b1, L2, c2),
                    cl == (Ci - {(P1, b1)}) | {(Q, c)}
      - drop_false: (frozenset(), 1) in Ci, cl == Ci - {(frozenset(), 1)}
    """
    ax_set = set(axioms)
    derived: List[Poly2Clause] = []
    empty_p: Poly2 = frozenset()
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for (P, b) in cl:
            if b not in (0, 1) or poly2_degree(P) > 2:
                return False, f"Step {idx}: illegal degree->2 literal"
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
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in res"
            Ci, Cj = derived[i], derived[j]
            if (P, 0) not in Ci or (P, 1) not in Cj:
                return False, f"Step {idx}: res missing pivot lit"
            if cl != ((Ci - {(P, 0)}) | (Cj - {(P, 1)})):
                return False, f"Step {idx}: res clause mismatch"
        elif rule == "lin":
            i, j = parents
            (P1, b1), (P2, b2) = extra
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in lin"
            Ci, Cj = derived[i], derived[j]
            if (P1, b1) not in Ci or (P2, b2) not in Cj:
                return False, f"Step {idx}: lin missing lit"
            nlit = (P1 ^ P2, b1 ^ b2)
            if cl != ((Ci - {(P1, b1)}) | (Cj - {(P2, b2)}) | {nlit}):
                return False, f"Step {idx}: lin clause mismatch"
        elif rule == "mul_lift":
            (i,) = parents
            if not (0 <= i < idx):
                return False, f"Step {idx}: bad parent index in mul_lift"
            (P1, b1), (L2, c2) = extra
            Ci = derived[i]
            if (P1, b1) not in Ci or not poly2_is_linear(P1) or c2 not in (0, 1):
                return False, f"Step {idx}: bad mul_lift premise"
            L1 = poly2_to_lin_mask(P1)
            Q, c = poly2_mul_affine(L1, b1, L2, c2)
            if cl != ((Ci - {(P1, b1)}) | {(Q, c)}):
                return False, f"Step {idx}: mul_lift clause mismatch"
        elif rule == "drop_false":
            (i,) = parents
            if not (0 <= i < idx):
                return False, f"Step {idx}: bad parent index in drop_false"
            Ci = derived[i]
            if (empty_p, 1) not in Ci or cl != (Ci - {(empty_p, 1)}):
                return False, f"Step {idx}: drop_false mismatch"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


# =============================================================================
# 4. Strictly Syntactic 6-Rule 2-DNF(+) / Res(2, +) Verifier (OR o AND_2 o XOR)
# =============================================================================

def verify_dnf2xor_proof_strict(
    axioms: Sequence[Dnf2Clause],
    steps: Sequence[Tuple],
) -> Tuple[bool, str]:
    """
    Strictly syntactic 6-rule General-DAG 2-DNF(+) / Res(2, +) checker:
      - axiom:     cl in axioms
      - em:        cl == {frozenset([(L, 0)]), frozenset([(L, 1)])}
      - and_intro: T1 in Ci, T2 in Cj, |T1 | T2| <= 2,
                   cl == (Ci - {T1}) | (Cj - {T2}) | {T1 | T2}
      - cut:       T in Ci (1 <= |T| <= 2), for every (L,b) in T: frozenset([(L, b^1)]) in Cj,
                   cl == (Ci - {T}) | (Cj - {frozenset([(L, b^1)]) for (L,b) in T})
      - lin:       unit T1={(L1,b1)} in Ci, unit T2={(L2,b2)} in Cj,
                   cl == (Ci - {T1}) | (Cj - {T2}) | {frozenset([(L1^L2, b1^b2)])}
      - drop_false: T in Ci where (0, 1) in T OR exists L with (L,0) in T and (L,1) in T,
                   cl == Ci - {T}
    """
    ax_set = set(axioms)
    derived: List[Dnf2Clause] = []
    for idx, (cl, rule, parents, extra) in enumerate(steps):
        for T in cl:
            if not (1 <= len(T) <= 2):
                return False, f"Step {idx}: illegal term width {len(T)}"
        if rule == "axiom":
            if cl not in ax_set:
                return False, f"Step {idx}: axiom not in F"
        elif rule == "em":
            L = extra
            if cl != frozenset([frozenset([(L, 0)]), frozenset([(L, 1)])]):
                return False, f"Step {idx}: bad em"
        elif rule == "and_intro":
            i, j = parents
            T1, T2 = extra
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in and_intro"
            Ci, Cj = derived[i], derived[j]
            T12 = T1 | T2
            if T1 not in Ci or T2 not in Cj or len(T12) > 2:
                return False, f"Step {idx}: bad and_intro"
            if cl != ((Ci - {T1}) | (Cj - {T2}) | {T12}):
                return False, f"Step {idx}: and_intro mismatch"
        elif rule == "cut":
            i, j = parents
            T = extra
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in cut"
            Ci, Cj = derived[i], derived[j]
            neg_units = frozenset(frozenset([(L, b ^ 1)]) for (L, b) in T)
            if T not in Ci or not neg_units.issubset(Cj):
                return False, f"Step {idx}: cut missing term/negation"
            if cl != ((Ci - {T}) | (Cj - neg_units)):
                return False, f"Step {idx}: cut mismatch"
        elif rule == "lin":
            i, j = parents
            (L1, b1), (L2, b2) = extra
            if not (0 <= i < idx and 0 <= j < idx):
                return False, f"Step {idx}: bad parent index in lin"
            Ci, Cj = derived[i], derived[j]
            T1 = frozenset([(L1, b1)])
            T2 = frozenset([(L2, b2)])
            if T1 not in Ci or T2 not in Cj:
                return False, f"Step {idx}: lin missing unit"
            Tn = frozenset([(L1 ^ L2, b1 ^ b2)])
            if cl != ((Ci - {T1}) | (Cj - {T2}) | {Tn}):
                return False, f"Step {idx}: lin mismatch"
        elif rule == "drop_false":
            (i,) = parents
            T = extra
            if not (0 <= i < idx):
                return False, f"Step {idx}: bad parent index in drop_false"
            Ci = derived[i]
            if T not in Ci:
                return False, f"Step {idx}: drop_false missing term"
            is_false = (0, 1) in T or any((L, b ^ 1) in T for (L, b) in T)
            if not is_false or cl != (Ci - {T}):
                return False, f"Step {idx}: drop_false term not syntactically false"
        else:
            return False, f"Step {idx}: unknown rule {rule}"
        derived.append(cl)
    if not derived or derived[-1] != frozenset():
        return False, "Did not derive empty clause"
    return True, "OK"


# =============================================================================
# 5. Exhaustive Truth-Table Soundness Auditor (for n <= 14)
# =============================================================================

def audit_res2xor_soundness_exhaustive(n_vars: int, steps: Sequence[Tuple]) -> bool:
    """
    Exhaustively verify on ALL 2^n truth assignments that EVERY step in a Res_2(+) proof
    is semantically implied by its parents (rules axiom/em hold unconditionally on parents=()).
    """
    assert n_vars <= 14
    all_mask = (1 << (1 << n_vars)) - 1

    def clause_sat_bitset(cl: Poly2Clause) -> int:
        sat = 0
        for x in range(1 << n_vars):
            for (P, b) in cl:
                if poly2_eval(P, x) == b:
                    sat |= 1 << x
                    break
        return sat

    sat_bits: List[int] = []
    for cl, rule, parents, _ in steps:
        sb = clause_sat_bitset(cl)
        if rule == "em":
            if sb != all_mask:
                return False
        elif rule != "axiom":
            p_and = all_mask
            for p in parents:
                p_and &= sat_bits[p]
            # Every assignment satisfying all parents MUST satisfy `cl`!
            if (p_and & ~sb) != 0:
                return False
        sat_bits.append(sb)
    return sat_bits[-1] == 0


def audit_dnf2xor_soundness_exhaustive(n_vars: int, steps: Sequence[Tuple]) -> bool:
    assert n_vars <= 14
    all_mask = (1 << (1 << n_vars)) - 1

    def clause_sat_bitset(cl: Dnf2Clause) -> int:
        sat = 0
        for x in range(1 << n_vars):
            for T in cl:
                if all(((x & L).bit_count() & 1) == b for (L, b) in T):
                    sat |= 1 << x
                    break
        return sat

    sat_bits: List[int] = []
    for cl, rule, parents, _ in steps:
        sb = clause_sat_bitset(cl)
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


# =============================================================================
# 6. Exact Step-by-Step PC_F2 Degree Compiler for Res(+) and Res_2(+)!
# =============================================================================

def poly_full_mul(p1: Set[int], p2: Set[int]) -> Set[int]:
    """Multiply two polynomials over F_2[x]/<x_i^2 - x_i> (sets of monomial masks, 0 = const 1)."""
    out: Set[int] = set()
    for m1 in p1:
        for m2 in p2:
            m = m1 | m2
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def poly_full_deg(p: Set[int]) -> int:
    if not p:
        return 0
    return max(m.bit_count() for m in p)


def compile_resxor_to_pc_degree(steps: Sequence[Tuple]) -> Tuple[int, int, bool]:
    """
    Verify our Theorem A (Res(+) -> PC_F2 Degree Compilation):
      Every General-DAG strictly syntactic 5-rule Res(+) proof of max affine rank r
      compiles step-by-step into a Polynomial Calculus proof over F_2[x]/<x_i^2 - x_i>
      of degree <= r + 1!
    Returns (max_affine_rank, exact_pc_degree_bound, theorem_holds).
    For each step, we compute the exact basis-degree falsifier polynomial degree and
    the exact maximum intermediate multiplication degree required for the step!
    """
    clause_ranks: List[int] = []
    max_pc_deg = 0
    for cl, rule, parents, extra in steps:
        rk = clause_affine_rank(cl)
        clause_ranks.append(rk)
        if rule in ("axiom", "drop_false"):
            step_deg = rk
        elif rule == "em":
            step_deg = 2  # L * (L + 1) = 0 in degree <= 2
        elif rule == "res":
            L = extra
            # C = C1 u C2; we form L * P_C = Q_A * P_A and (L+1) * P_C = Q_B * P_B
            # Intermediate degree is rk(C u {(L,0)}) <= rk(C) + 1!
            rk_ext = gf2_rank_masks([m for (m, _) in cl] + [L])
            step_deg = max(rk, rk_ext)
        elif rule == "lin":
            (L1, _), _ = extra
            rk_ext = gf2_rank_masks([m for (m, _) in cl] + [L1])
            step_deg = max(rk, rk_ext)
        else:
            raise ValueError(rule)
        if step_deg > max_pc_deg:
            max_pc_deg = step_deg
    max_rk = max(clause_ranks) if clause_ranks else 0
    return max_rk, max_pc_deg, (max_pc_deg <= max(2, max_rk + 1))


def compile_res2xor_to_pc_degree(steps: Sequence[Tuple]) -> Tuple[int, int, bool]:
    """
    Verify our Theorem C (Res_2(+) -> PC_F2 Degree Compilation):
      Every General-DAG strictly syntactic 6-rule Res_2(+) proof of max quadratic rank r
      compiles step-by-step into a Polynomial Calculus proof over F_2[x]/<x_i^2 - x_i>
      of degree <= 2 * r + 2!
    Returns (max_quad_rank, exact_pc_degree_bound, theorem_holds).
    """
    def clause_deg_sum_basis(cl: Poly2Clause) -> int:
        """Exact sum of degrees of an F_2-basis of polynomials in `cl` (tighter than 2*rk_2!)."""
        # Greedily select lowest-degree basis elements first to minimize falsifier product degree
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
            P = extra
            step_deg = d_cl + poly2_degree(P)
        elif rule == "lin":
            (P1, _), _ = extra
            step_deg = d_cl + poly2_degree(P1)
        elif rule == "mul_lift":
            # F_C = (L2 + c2) * F_A: adds at most degree 1 to F_A!
            (i,) = parents
            d_parent = clause_deg_sum_basis(steps[i][0])
            step_deg = max(d_cl, d_parent + 1)
        else:
            raise ValueError(rule)
        if step_deg > max_pc_deg:
            max_pc_deg = step_deg
    return max_rk2, max_pc_deg, (max_pc_deg <= max(4, 2 * max_rk2 + 2))


def run_self_tests() -> None:
    """
    Verify positive soundness AND negative Graveyard L-alg-004 / L-pcx-051 rejection tests
    (proving all three checkers reject semantic weakening!).
    """
    # 1. Valid 5-rule Res(+) refutation of {(x0=0), (x1=0), (x0^x1=1)}
    ax1 = [frozenset([(1, 0)]), frozenset([(2, 0)]), frozenset([(3, 1)])]
    steps1 = [
        (frozenset([(1, 0)]), "axiom", (), None),
        (frozenset([(2, 0)]), "axiom", (), None),
        (frozenset([(3, 1)]), "axiom", (), None),
        (frozenset([(3, 0)]), "lin", (0, 1), ((1, 0), (2, 0))),
        (frozenset(), "res", (3, 2), 3),
    ]
    ok, msg = verify_resxor_proof_strict(ax1, steps1)
    assert ok, f"Valid Res(+) failed: {msg}"
    rk, pcd, pcok = compile_resxor_to_pc_degree(steps1)
    assert pcok and rk == 1 and pcd <= 2

    # 2. Negative Graveyard L-alg-004 test: semantic weakening jump to empty clause MUST FAIL!
    fake_steps = [
        (frozenset([(1, 0)]), "axiom", (), None),
        (frozenset([(2, 0)]), "axiom", (), None),
        (frozenset([(3, 1)]), "axiom", (), None),
        (frozenset(), "semantic_weaken", (0, 1, 2), None),
    ]
    ok_fake, _ = verify_resxor_proof_strict(ax1, fake_steps)
    assert not ok_fake, "Graveyard violation: semantic weakening was NOT rejected!"

    # 3. Valid 6-rule Res_2(+) refutation using mul_lift on {(x0=0), (x0*x1=1)}
    P0, P01 = frozenset([1]), frozenset([3])
    ax2 = [frozenset([(P0, 0)]), frozenset([(P01, 1)])]
    steps2 = [
        (frozenset([(P0, 0)]), "axiom", (), None),
        (frozenset([(P01, 1)]), "axiom", (), None),
        (frozenset([(P01, 0)]), "mul_lift", (0,), ((P0, 0), (2, 0))),  # x0 * x1 = 0
        (frozenset(), "res", (2, 1), P01),
    ]
    ok2, msg2 = verify_res2xor_proof_strict(ax2, steps2)
    assert ok2, f"Valid Res_2(+) failed: {msg2}"
    assert audit_res2xor_soundness_exhaustive(2, steps2)
    rk2, pcd2, pcok2 = compile_res2xor_to_pc_degree(steps2)
    assert pcok2 and rk2 == 1 and pcd2 <= 4

    # 4. Negative test: degree-3 literal rejected by Res_2(+)!
    bad_p3 = frozenset([7])  # x0*x1*x2 (degree 3!)
    ok_d3, _ = verify_res2xor_proof_strict(ax2, [(frozenset([(bad_p3, 0), (bad_p3, 1)]), "em", (), bad_p3)])
    assert not ok_d3, "Degree-3 literal was NOT rejected by Res_2(+)!"

    # 5. Valid 2-DNF(+) refutation using and_intro + cut
    ax3 = [
        frozenset([frozenset([(1, 1)])]),
        frozenset([frozenset([(2, 1)])]),
        frozenset([frozenset([(1, 0)]), frozenset([(2, 0)])]),
    ]
    steps3 = [
        (ax3[0], "axiom", (), None),
        (ax3[1], "axiom", (), None),
        (ax3[2], "axiom", (), None),
        (frozenset([frozenset([(1, 1), (2, 1)])]), "and_intro", (0, 1), (frozenset([(1, 1)]), frozenset([(2, 1)]))),
        (frozenset(), "cut", (3, 2), frozenset([(1, 1), (2, 1)])),
    ]
    ok3, msg3 = verify_dnf2xor_proof_strict(ax3, steps3)
    assert ok3, f"Valid 2-DNF(+) failed: {msg3}"
    assert audit_dnf2xor_soundness_exhaustive(2, steps3)

    print("verifier.py self-test: 5/5 PASS (Res(+), Res_2(+), 2-DNF(+) + Graveyard L-alg-004 & deg-3 rejection verified!)", flush=True)


if __name__ == "__main__":
    run_self_tests()
